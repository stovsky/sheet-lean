#!/bin/sh
# Plants realistic bugs, one at a time, and reports who notices: the fuzzer or the proofs.
# A failing proof only says that the proof no longer fits the code, and harmless changes do that too.
# But for a real bug, no proof can be found. Takes about a minute.
set -u
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd -P)
t=$(mktemp -d) || exit 1
trap 'rm -rf "$t"' EXIT
trap 'exit 1' INT TERM
mkdir "$t/clean" "$t/out"
(cd "$here" && lake build Sheet App fuzz unit > /dev/null 2>&1) || { echo "the project does not build"; exit 1; }
(cd "$here" && tar cf - --exclude .git --exclude .tools --exclude .DS_Store .) | tar xf - -C "$t/clean"

# bug NAME, FILE, OLD, NEW [, OLD, NEW]
bug() {
  n=$((${n:-100} + 1)); name=$1
  (
    cp -R "$t/clean" "$t/$n"; cd "$t/$n" || exit 1; shift
    python3 -I - "$@" <<'EOF' || { echo "| $name | could not plant it | | |" > "$t/out/$n"; exit; }
import sys
path, *swaps = sys.argv[1:]
text = open(path).read()
for old, new in zip(swaps[::2], swaps[1::2]):
    assert text.count(old) == 1, f"{path}: found {text.count(old)} times: {old}"
    text = text.replace(old, new)
open(path, "w").write(text)
EOF
    if ! out=$(lake build fuzz 2>&1); then
      echo "| $name | does not compile | | |" > "$t/out/$n"; echo "$out" | grep error: | head -3 >&2; exit
    fi
    # stops at the first bad sheet, and says which one it was
    out=$(.lake/build/bin/fuzz 40000 0)
    case $out in
      *ok.*) fuzz="**not noticed** in 40,000 sheets" ;;
      *FAILED*) first=
        for k in 1 10 100 1000 10000 40000; do
          if .lake/build/bin/fuzz $k 0 | grep -q FAILED; then first=$k; break; fi
        done
        [ $first = 1 ] && within="in the first sheet" || within="within $first sheets"; fuzz="$within: $(echo "$out" | sed 's/.*seed [0-9]*: //; s/;.*//; s/^update [0-9]*: //; s/:.*//')" ;;
      *) fuzz="crashed" ;;
    esac
    if lake build Sheet > "$t/$n.txt" 2>&1; then proofs="**not noticed**"
    else proofs="$(grep "^error: Sheet" "$t/$n.txt" | head -1 | sed 's/^error: Sheet\/\(Proofs\/\)*//; s/:.*//') fails"; fi
    # with the proofs intact, the other parts of the gate are the only ones left to notice
    other=
    if lake build unit bench > /dev/null 2>&1; then
      .lake/build/bin/unit > /dev/null || other="hand-computed cases"
      .lake/build/bin/bench gate > /dev/null || other="${other:+$other, }speed limit"
    fi
    echo "| $name | $fuzz | $proofs | $other |" > "$t/out/$n"
    rm -rf "${t:?}/$n"
  ) &
  [ $((n % 5)) = 0 ] && wait
}

e=Sheet/Engine.lean
bug "none (the real engine)" $e "/-- Put \`c\` in the queue. -/" "/-- Puts \`c\` in the queue. -/"
bug "No early stop: users become dirty even when the value stays the same" $e "if st.value.getD c none = some v then st" "if (st.value.getD c none).isNone && false then st"
bug "A newly shown cell isn't queued if it is dirty" $e "if st.dirty.getD c false then push st c else st" "st"
bug "A newly shown cell is always queued as dirty" $e "if st.dirty.getD c false then push st c else st" "push { st with dirty := st.dirty.setIfInBounds c true } c"
bug "A hidden cell with a changed input isn't marked dirty" $e "then { st with dirty := st.dirty.setIfInBounds c true }" "then st"
bug "Hidden cells are computed too" $e "else if st.need.getD c 0 = 0 then { st with dirty := st.dirty.setIfInBounds c true }
  else push" "else push" "if dirty.getD c false && need.getD c 0 != 0 then" "if dirty.getD c false then"
bug "Hiding a cell doesn't release its inputs" $e "if h1 : need[c] = 1 then release inputs (inputs.getD c [] ++ todo) (need.set c 0)" "if h1 : need[c] = 1 then release inputs todo (need.set c 0)"
bug "Hiding a cell that others still use drops it" $e "need := release st.plan.inputs [c] st.need }" "need := release st.plan.inputs [c] (st.need.setIfInBounds c 1) }"
bug "Levels off by one: a cell may share a level with its input" $e "(Sorting.arrive (level.getD c 0 + 1))" "(Sorting.arrive (level.getD c 0))"
bug "The level comes from the last input, not the highest" $e "level := x.level.modify c (max l)" "level := x.level.modify c fun _ => l"
bug "The queue doesn't go back for a lower level" $e "cursor := min st.cursor l" "cursor := st.cursor"
bug "Edits in a batch take effect one by one" $e "({ st with typed := st.typed.setIfInBounds c (some v) }, c :: changed)" "({ st with typed := st.typed.setIfInBounds c (some v), value := st.value.setIfInBounds c (some v), dirty := (st.plan.users.getD c []).foldl (fun a u => a.setIfInBounds u true) st.dirty }, c :: changed)"
bug "Typing into a formula cell overwrites it" $e "if (st.typed.getD c none).isSome then" "if c < st.typed.size then"
bug "A computed cell isn't marked clean" $e "assign { st with dirty := st.dirty.setIfInBounds c false } c v" "assign st c v"
bug "A cycle is loaded anyway" $e "if done = o.size then" "if done ≤ o.size then"
bug "Not a bug: the check for missing cells is loosened, but the cycle check refuses those sheets too" $e "if inputs.all fun ds => ds.all (· < o.size) then" "if inputs.all fun ds => ds.all (· < o.size + 1) then"
bug "Correct, but copies an array on every edit" $e "changed.foldl flush st" "changed.foldl flush { st with need := st.need.toList.toArray }"
bug "The spec's division rounds toward zero" Sheet/Spec.lean ".num (x.fdiv y)" ".num (x.tdiv y)"
bug "The parser reads 10-3-2 as 10-(3-2)" App/Parse.lean "expr limit (l + 1) ts" "expr limit l ts"
wait
echo "| Planted bug | Fuzzer | Proofs | Rest of the gate |"
echo "|---|---|---|---|"
cat "$t"/out/*
