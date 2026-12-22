#!/usr/bin/env bash
# Verify the four comparator theorems: all four alone, three against the statement-only challenges, and the
# unconditional Hilbert 10 theorem against its reference statement comparator/Hilbert10/Challenge.lean.
# Run after dependency setup. CON_LECHE points to the checker.
# Optional: NEGATIVE=1 adds the solutions that must be rejected; LEAN4EXPORT adds a comparison of theorem-only
# exports for the three statement-only challenges.
set -euo pipefail
cd "$(dirname "$0")/../.."
here=scripts/lean
export CLOSURE_DIR="${CLOSURE_DIR:-$PWD/.lake/recheck/closure}"
logs="${REPORT_DIR:-$PWD/.lake/recheck/logs}"
mkdir -p "$CLOSURE_DIR" "$logs"
checker=${CON_LECHE:-con-leche}
exporter=${LEAN4EXPORT:-}
command -v "$checker" >/dev/null || { echo "verify.sh: con-leche not found; set CON_LECHE" >&2; exit 1; }
if [[ -n "$exporter" ]]; then
  command -v "$exporter" >/dev/null || { echo "verify.sh: lean4export not found; check LEAN4EXPORT" >&2; exit 1; }
fi
python3 -B "$here/check_source.py"
"$here/setup.sh"
lean --version | tee "$logs/lean-version.log"
lake build
for m in challenge Mazur Hilbert10Q solution Hilbert10/Solution; do
  test -s ".lake/build/lib/lean/$m.olean"
done
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
lean "$here/ComparatorTest.lean" > "$logs/tests.log" 2>&1 || { cat "$logs/tests.log" >&2; exit 1; }
echo "Checked the challenge statements, all three zero-limit cases and two sample equations." |
  tee -a "$logs/tests.log"
theorems=(ZInQ.DegreeBound.headline_bounded ZInQ.Mazur.conjecture_false ZInQ.Hilbert10.rationals_of_integers)
constants=()
for t in "${theorems[@]}"; do constants+=("--constant=$t"); done
solution=solution
challenge=Requested
# The unconditional theorem, the module that proves it (it imports `solution`), and its reference statement.
unconditional=ZInQ.Hilbert10.rationals_undecidable
entry=Hilbert10.Solution
reference=comparator/Hilbert10/Challenge.lean
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

# The reference statement holds definitions and one theorem whose proof is left open. Compile it as the module
# `Challenge`, apart from the project: only the dependencies are on its path, so it can use nothing of the proof.
# The only message allowed is the warning for the open proof.
dependencies=$(tr ':' '\n' <<< "$LEAN_PATH" | grep -F '/.lake/packages/' | paste -sd: -)
while IFS= read -r folder; do
  if [[ -e "$folder/solution.olean" || -e "$folder/Hilbert10Q.olean" || -e "$folder/OAI.olean" ]]; then
    echo "verify.sh: $folder holds modules of the proof, not only dependencies" >&2; exit 1
  fi
done < <(tr ':' '\n' <<< "$dependencies")
apart() {
  # apart FOLDER MODULE OUTPUT: compile FOLDER/MODULE.lean, which imports only Mathlib, into OUTPUT.
  LEAN_PATH="$dependencies" lean -R "$1" -o "$3/$2.olean" "$1/$2.lean"
}
mkdir "$tmp/reference"
apart "${reference%/*}" Challenge "$tmp/reference" > "$logs/reference.log" 2>&1 ||
  { cat "$logs/reference.log" >&2; exit 1; }
test "$(grep -c . "$logs/reference.log")" = 1 &&
  grep -Eq '^[^ ]+: warning: declaration uses `sorry`$' "$logs/reference.log" ||
  { echo "Unexpected messages from the reference statement" >&2; cat "$logs/reference.log" >&2; exit 1; }
LEAN_PATH="$tmp/reference:$dependencies" lean "$here/ReferenceTest.lean" > "$logs/reference-tests.log" 2>&1 ||
  { cat "$logs/reference-tests.log" >&2; exit 1; }
echo "Checked the reference statement of $unconditional." | tee -a "$logs/reference-tests.log"

# The complete solution has already compiled. In an isolated path, register exactly
# the three requested theorems with con-leche's comparison interface.
mkdir "$tmp/request"
cat > "$tmp/request/Requested.lean" <<'LEAN'
import challenge
import Mazur
import Hilbert10Q
theorem ZInQ.DegreeBound.headline_bounded : ZInQ.Bounds.target := sorry
theorem ZInQ.Mazur.conjecture_false : ZInQ.Mazur.target := sorry
theorem ZInQ.Hilbert10.rationals_of_integers : ZInQ.Hilbert10.target := sorry
LEAN
lean -R "$tmp/request" -o "$tmp/request/Requested.olean" \
  "$tmp/request/Requested.lean" > "$logs/request.log" 2>&1 || { cat "$logs/request.log" >&2; exit 1; }

verify_proof() {
  "$checker" --verified --jobs="${JOBS:-16}" --progress=60s --olean \
    --search-path="$LEAN_PATH" "${constants[@]}" "--constant=$unconditional" "$entry" > "$logs/solution.log" 2>&1 ||
      { tail -20 "$logs/solution.log" >&2; return 1; }
  grep -Eq '^con-leche: accepted [0-9]+ declarations \(--verified\)$' "$logs/solution.log" || return 1
  tail -1 "$logs/solution.log"
}
compare_proof() {
  "$checker" --verified --jobs="${JOBS:-16}" --progress=60s --olean \
    --search-path="$tmp/request:$LEAN_PATH" "${constants[@]}" \
    --compare "$challenge" solution > "$logs/compare.log" 2>&1 ||
      { tail -20 "$logs/compare.log" >&2; return 1; }
  grep -Fq " ${#theorems[@]} axioms justified by the solution solution " "$logs/compare.log" || return 1
  grep -Fq '(--verified)' "$logs/compare.log" || return 1
  for t in "${theorems[@]}"; do
    grep -Fxq "con-leche: theorem $t justified by the solution" "$logs/compare.log" || return 1
  done
  tail -$((${#theorems[@]} + 1)) "$logs/compare.log"
}
compare_reference() {
  "$checker" --verified --jobs="${JOBS:-16}" --progress=60s --olean \
    --search-path="$tmp/reference:$LEAN_PATH" "--constant=$unconditional" \
    --compare Challenge "$entry" > "$logs/compare-reference.log" 2>&1 ||
      { tail -20 "$logs/compare-reference.log" >&2; return 1; }
  grep -Fq " 1 axioms justified by the solution $entry " "$logs/compare-reference.log" || return 1
  grep -Fq '(--verified)' "$logs/compare-reference.log" || return 1
  grep -Fxq "con-leche: theorem $unconditional justified by the solution" "$logs/compare-reference.log" || return 1
  tail -2 "$logs/compare-reference.log"
}
expect_failure() {
  # expect_failure MODULE REASON: against the reference statement, the checker must turn MODULE down for REASON.
  if "$checker" --verified --jobs=3 --olean --search-path="$tmp/reference:$tmp/negative:$LEAN_PATH" \
      "--constant=$unconditional" --compare Challenge "$1" > "$logs/negative-$1.log" 2>&1; then
    echo "The checker accepted $1 as a proof of the reference statement" >&2; return 1
  fi
  grep -m1 -F "$2" "$logs/negative-$1.log" | cut -c1-200 || { tail -5 "$logs/negative-$1.log" >&2; return 1; }
}
negative_reference() {
  # Three solutions that the checker must not accept for the reference statement: the reference itself, whose
  # proof is open; a theorem of another type under the same name; the same words over other definitions.
  local failures=${reference%/*}/ExpectedFailures
  mkdir -p "$tmp/negative"
  cp "$reference" "$tmp/negative/Admitted.lean"
  apart "$tmp/negative" Admitted "$tmp/negative" > "$logs/negative-build.log" 2>&1 &&
    lean -R "$failures" -o "$tmp/negative/WeakenedStatement.olean" "$failures/WeakenedStatement.lean" \
      >> "$logs/negative-build.log" 2>&1 &&
    apart "$failures" AlteredSemantics "$tmp/negative" >> "$logs/negative-build.log" 2>&1 ||
      { cat "$logs/negative-build.log" >&2; return 1; }
  expect_failure Admitted "use of the sorryAx axiom"
  expect_failure WeakenedStatement "has another type"
  expect_failure AlteredSemantics "which the solution does not declare alike"
}
negative_control() {
  # A theorem of type True under each requested name must be rejected.
  mkdir "$tmp/negative"
  local i=0 t
  for t in "${theorems[@]}"; do
    i=$((i + 1))
    printf 'import challenge\nimport Mazur\nimport Hilbert10Q\ntheorem %s : True := trivial\n' "$t" \
      > "$tmp/negative/Wrong$i.lean"
    lean -R "$tmp/negative" -o "$tmp/negative/Wrong$i.olean" "$tmp/negative/Wrong$i.lean" \
      > "$logs/negative-build.log" 2>&1 || { cat "$logs/negative-build.log" >&2; return 1; }
    if "$checker" --verified --jobs=3 --olean --search-path="$tmp/request:$tmp/negative:$LEAN_PATH" \
        --constant="$t" --compare "$challenge" "Wrong$i" > "$logs/negative-$i.log" 2>&1; then
      echo "The checker accepted a theorem of type True under the name $t" >&2; return 1
    fi
    grep -m1 -F "is not justified by the solution" "$logs/negative-$i.log" | cut -c1-200 ||
      { tail -5 "$logs/negative-$i.log" >&2; return 1; }
  done
}
compare_exports() {
  local E
  E=${EXPORT_DIR:-"$PWD/.lake/recheck/exports"}
  mkdir -p "$E"
  # Separate processes and entry modules, the same requested names in each environment.
  LEAN_PATH="$tmp/request:$LEAN_PATH" "$exporter" "$challenge" -- "${theorems[@]}" > "$E/challenge.ndjson" 2> "$logs/export-challenge.log"
  "$exporter" "$solution" -- "${theorems[@]}" > "$E/solution.ndjson" 2> "$logs/export-solution.log"
  test -s "$E/challenge.ndjson"
  test -s "$E/solution.ndjson"
  if grep -Eiq 'panic|not found|error:' "$logs/export-challenge.log" "$logs/export-solution.log"; then return 1; fi
  # Keep working-directory paths out of the checker's acceptance line.
  local executable
  executable=$(command -v "$checker")
  if [[ "$executable" != /* ]]; then executable="$PWD/$executable"; fi
  ( cd "$E" && "$executable" --verified --jobs="${EXPORT_JOBS:-12}" --progress=60s solution.ndjson ) > "$logs/solution-only.log" 2>&1
  grep -Eq '^con-leche: accepted [0-9]+ declarations \(--verified\)$' "$logs/solution-only.log"
  tail -1 "$logs/solution-only.log"
  ( cd "$E" && "$executable" --verified --jobs="${EXPORT_JOBS:-12}" --progress=60s \
      --compare challenge.ndjson solution.ndjson ) > "$logs/exports.log" 2>&1
  grep -Fq " ${#theorems[@]} axioms justified by the solution " "$logs/exports.log"
  grep -Fq '(--verified)' "$logs/exports.log"
  for t in "${theorems[@]}"; do
    grep -Fxq "con-leche: theorem $t justified by the solution" "$logs/exports.log"
  done
  tail -$((${#theorems[@]} + 1)) "$logs/exports.log"
  ( cd "$E" && sha256sum challenge.ndjson solution.ndjson ) > "$logs/exports.sha256"
}

extract() {
  lean "$here/Extract.lean" > "$logs/extract.log" 2>&1 || { cat "$logs/extract.log" >&2; return 1; }
  cat "$logs/extract.log"
  python3 -B "$here/check_graph.py" > "$logs/graph.txt" 2>&1 || { cat "$logs/graph.txt" >&2; return 1; }
  cat "$logs/graph.txt"
  (cd "$CLOSURE_DIR" && sha256sum declarations.tsv dependencies.tsv imports.txt modules.tsv) > "$logs/graph.sha256"
  diff -u "$here/graph.sha256" "$logs/graph.sha256"
  gzip -nf "$CLOSURE_DIR/declarations.tsv" "$CLOSURE_DIR/dependencies.tsv"
}

# On a small machine leave PARALLEL unset to limit peak memory (each checker needs about 37 GiB).
if [[ ${PARALLEL:-0} == 1 ]]; then
  verify_proof & p1=$!
  compare_proof & p2=$!
  compare_reference & p3=$!
  extract & p4=$!
  rc=0
  wait "$p1" || { echo "Solution check failed" >&2; rc=1; }
  wait "$p2" || { echo "Comparison failed" >&2; rc=1; }
  wait "$p3" || { echo "Comparison with the reference statement failed" >&2; rc=1; }
  wait "$p4" || { echo "Graph extraction failed" >&2; rc=1; }
  if ((rc)); then exit 1; fi
else
  verify_proof
  compare_proof
  compare_reference
  extract
fi
if [[ ${NEGATIVE:-0} == 1 ]]; then negative_control; negative_reference; fi
if [[ -n "$exporter" ]]; then compare_exports; fi
