#!/bin/sh
# Checks everything this project claims. Prints CHECK PASSED, or what is wrong.
#
#   scripts/check.sh            check this folder
#   scripts/check.sh FOLDER     check another copy of the project, trusting only this one
#
# Use the second form for work that nobody has reviewed. This folder supplies the spec, the scripts,
# the tests, the build settings and the Lean version. The other one supplies only the files below.
# If anything else in it differs, the check fails and says which file needs a person to look at it.
#
#   Sheet/Engine.lean   Sheet/Proofs/*.lean   web/sheet.wasm
set -u
here=$(cd "$(dirname "$0")/.." && pwd -P)
from=$here
[ $# -gt 0 ] && { from=$(cd "$1" && pwd -P) || exit 1; }
# only names that a person would use, so that nothing below needs quoting tricks
tree=$(mktemp -d) || exit 1
trap 'rm -rf "$tree"' EXIT
trap 'exit 1' INT TERM
export LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_OPTIONS LAKE LAKE_HOME ELAN_TOOLCHAIN NODE_OPTIONS NODE_PATH
stop() { echo "CHECK FAILED: $1"; exit 1; }

# ---- 1. Put together a fresh copy: everything from here, then the engine from there ----
# what is compared: every file except git's, build output and downloaded tools
list() { (cd "$1" && find . \( -name .git -o -name .lake -o -name .tools -o -name .DS_Store -o -name node_modules \) -prune -o ! -type d -print | sort); }
engine_file() { case $1 in ./Sheet/Proofs/*/*) return 1 ;; ./Sheet/Engine.lean|./Sheet/Proofs/*.lean|./web/sheet.wasm) return 0 ;; esac; return 1; }

list "$here" > "$tree/here.txt"; list "$from" > "$tree/from.txt"
mkdir "$tree/p"
bad=0
while IFS= read -r f; do
  [ -L "$here/$f" ] && stop "$f is a symbolic link"
  engine_file "$f" || { mkdir -p "$tree/p/$(dirname "$f")"; cp "$here/$f" "$tree/p/$f"; }
done < "$tree/here.txt"
while IFS= read -r f; do
  if [ -L "$from/$f" ] || [ ! -f "$from/$f" ]; then echo "files: $f is not an ordinary file"; bad=1
  elif engine_file "$f"; then mkdir -p "$tree/p/$(dirname "$f")"; cp "$from/$f" "$tree/p/$f"
  elif ! cmp -s "$from/$f" "$here/$f"; then echo "files: $f was changed, and needs a person to review it"; bad=1
  fi
done < "$tree/from.txt"
while IFS= read -r f; do
  [ -e "$from/$f" ] || case $f in ./Sheet/Proofs/*.lean) ;; *) echo "files: $f is missing"; bad=1 ;; esac
done < "$tree/here.txt"
[ $bad = 0 ] || stop "files outside the engine"
[ -f "$tree/p/Sheet/Engine.lean" ] && [ -f "$tree/p/web/sheet.wasm" ] || stop "the engine or web/sheet.wasm is missing"
for f in "$tree"/p/Sheet/Proofs/*; do
  case ${f##*/} in *[!A-Za-z0-9_.]*|*.*.*) stop "odd file name: ${f##*/}" ;; esac
done
cd "$tree/p" || exit 1
[ -d "$here/.tools" ] && ln -s "$here/.tools" .tools
lean=$(lean --print-prefix)/bin || stop "Lean is not installed"
echo "spec: Sheet/Spec.lean $(shasum -a 256 Sheet/Spec.lean | cut -c1-16)"

# ---- 2. Read the engine files before running anything in them ----
"$lean/lean" --run scripts/Scan.lean Sheet/Engine.lean Sheet/Proofs/*.lean || stop "scan"

# ---- 3. Build everything, from nothing ----
lake build Sheet App Challenge fuzz unit bench > "$tree/build.txt" 2>&1 || { grep -E "error|✖" "$tree/build.txt" | head -20; stop "build"; }
if grep -E "^(warning|error):" "$tree/build.txt" | grep -v "scripts/Challenge.lean:[0-9]*:[0-9]*: declaration uses .sorry" | grep .; then stop "build warnings"; fi

# ---- 4. Independent checks, at the same time ----
step() { # name, command: run it, keep its output, note how it ended
  name=$1; shift
  ( "$@" > "$tree/$name.txt" 2>&1; echo $? > "$tree/$name.exit" ) &
  steps="${steps:-} $name"
}

audit() { lake env "$lean/lean" scripts/Audit.lean; }

wasm() {
  [ -x .tools/wasi-sdk/bin/clang ] || { echo "wasm: run wasm/build.sh once first, to download the compiler"; return 1; }
  mv web/sheet.wasm "$tree/given.wasm"
  sh wasm/build.sh > "$tree/wasm-build.txt" 2>&1 || { tail -5 "$tree/wasm-build.txt"; return 1; }
  cmp -s web/sheet.wasm "$tree/given.wasm" || { echo "wasm: web/sheet.wasm was not built from this engine. Run wasm/build.sh"; return 1; }
  node web/test.mjs 6000 "$seed"
}

seed=$(od -An -N4 -tu4 /dev/urandom | tr -d ' ')
step audit audit
step kernels sh scripts/kernels.sh
step unit .lake/build/bin/unit
step fuzz .lake/build/bin/fuzz 40000 "$seed"
step wasm wasm
wait
# alone, so that the others don't disturb the clock
step speed .lake/build/bin/bench gate
wait

failed=
for name in $steps; do
  cat "$tree/$name.txt"
  [ "$(cat "$tree/$name.exit" 2>/dev/null)" = 0 ] || failed="$failed $name"
done
[ -z "$failed" ] || stop "$(echo $failed)"
echo "CHECK PASSED"
