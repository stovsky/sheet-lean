#!/bin/sh
# Checks the finished proof again with two checkers that share no code with Lean's own kernel.
# con-leche also confirms that it proves scripts/Challenge.lean, the claim compiled from the trusted
# spec. Run by check.sh inside a built copy of the project, or: kernels.sh CHALLENGE_EXPORT
set -u
lean=$(lean --print-prefix)/bin
t=$(mktemp -d) || exit 1
trap 'rm -rf "$t"' EXIT
if [ $# -gt 0 ]; then cp "$1" "$t/challenge.ndjson"
else lake env "$lean/leanexport" Challenge -- Sheet.verified > "$t/challenge.ndjson"
fi || { echo "kernels: could not export the challenge"; exit 1; }
lake env "$lean/leanexport" Sheet.Verified -- Sheet.verified > "$t/solution.ndjson" ||
  { echo "kernels: could not export the proof"; exit 1; }
[ "${EXPORT_TO:-}" ] && cp "$t/challenge.ndjson" "$EXPORT_TO"

"$lean/con-leche" --compare "$t/challenge.ndjson" "$t/solution.ndjson" > "$t/leche.txt" 2>&1
leche=$?
if [ $leche != 0 ]; then grep -v stats: "$t/leche.txt" | cut -c1-400 | sed 's/^/kernels: /'
elif ! grep -q "def Sheet.verified justified by the solution" "$t/leche.txt"; then
  echo "kernels: con-leche did not compare the claims"; leche=1
fi

printf '{"export_file_path":"%s","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":4}' \
  "$t/solution.ndjson" > "$t/nanoda.json"
"$lean/nanoda_bin" "$t/nanoda.json" > "$t/nanoda.txt" 2>&1
nanoda=$?
[ $nanoda = 0 ] || tail -3 "$t/nanoda.txt" | cut -c1-400 | sed 's/^/kernels: nanoda: /'
[ $leche = 0 ] && [ $nanoda = 0 ] || exit 1
echo "kernels: con-leche and nanoda accept Sheet.verified for the trusted spec"
