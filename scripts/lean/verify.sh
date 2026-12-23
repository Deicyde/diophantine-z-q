#!/usr/bin/env bash
# Verify the three theorems of comparator/: the solution alone, then each challenge file against the solution.
# A challenge file states one theorem and leaves its proof open; the checker compares that file itself.
# Run after dependency setup. CON_LECHE points to the checker.
# Optional: NEGATIVE=1 adds the solutions that must be rejected; LEAN4EXPORT adds a comparison of theorem-only
# exports.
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
for m in SolutionDefinitions/challenge SolutionDefinitions/Mazur SolutionDefinitions/Hilbert10Q solution; do
  test -s ".lake/build/lib/lean/$m.olean"
done
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
# The challenge files of comparator/ and, in the same order, the theorem that each leaves open.
challenges=(challenge Mazur Hilbert10Q)
theorems=(ZInQ.DegreeBound.headline_bounded ZInQ.Mazur.conjecture_false ZInQ.Hilbert10.rationals_undecidable)
constants=()
for t in "${theorems[@]}"; do constants+=("--constant=$t"); done
solution=solution
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

# A challenge file holds definitions and one theorem whose proof is left open. Compile each as a module of its
# own name, apart from the project: only the dependencies are on its path, so it can use nothing of the proof.
# The only message allowed is the warning for the open proof.
dependencies=$(tr ':' '\n' <<< "$LEAN_PATH" | grep -F '/.lake/packages/' | paste -sd: -)
while IFS= read -r folder; do
  if [[ -e "$folder/solution.olean" || -e "$folder/SolutionDefinitions" || -e "$folder/OAI.olean" ]]; then
    echo "verify.sh: $folder holds modules of the proof, not only dependencies" >&2; exit 1
  fi
done < <(tr ':' '\n' <<< "$dependencies")
apart() {
  # apart FOLDER MODULE OUTPUT: compile FOLDER/MODULE.lean, which imports only Mathlib, into OUTPUT.
  LEAN_PATH="$dependencies" lean -R "$1" -o "$3/$2.olean" "$1/$2.lean"
}
mkdir "$tmp/challenges"
# What the checker may read for a challenge: its compiled module, the dependencies and Lean's own library.
trusted="$tmp/challenges:$dependencies:$(lean --print-libdir)"
for c in "${challenges[@]}"; do
  apart comparator "$c" "$tmp/challenges" > "$logs/challenge-$c.log" 2>&1 ||
    { cat "$logs/challenge-$c.log" >&2; exit 1; }
  test "$(grep -c . "$logs/challenge-$c.log")" = 1 &&
    grep -Eq '^[^ ]+: warning: declaration uses `sorry`$' "$logs/challenge-$c.log" ||
    { echo "Unexpected messages from comparator/$c.lean" >&2; cat "$logs/challenge-$c.log" >&2; exit 1; }
  cat "$logs/challenge-$c.log"
done
# The tests see the three compiled challenges and the dependencies, and nothing of the proof.
LEAN_PATH="$tmp/challenges:$dependencies" lean "$here/ComparatorTest.lean" > "$logs/tests.log" 2>&1 ||
  { cat "$logs/tests.log" >&2; exit 1; }
echo "Checked the three challenge statements, all three zero-limit cases and the sample equations." |
  tee -a "$logs/tests.log"

verify_proof() {
  "$checker" --verified --jobs="${JOBS:-16}" --progress=60s --olean \
    --search-path="$LEAN_PATH" "${constants[@]}" "$solution" > "$logs/solution.log" 2>&1 ||
      { tail -20 "$logs/solution.log" >&2; return 1; }
  grep -Eq '^con-leche: accepted [0-9]+ declarations \(--verified\)$' "$logs/solution.log" || return 1
  tail -1 "$logs/solution.log"
}
compare_proof() {
  # compare_proof CHALLENGE THEOREM: the solution must prove the theorem that comparator/CHALLENGE.lean leaves
  # open, with every definition in its statement declared alike. The checker reads the challenge and what it
  # imports from the trusted directories only.
  "$checker" --verified --jobs="${JOBS:-16}" --progress=60s --olean \
    --trusted-search-path="$trusted" --search-path="$LEAN_PATH" "--constant=$2" \
    --compare "$1" "$solution" > "$logs/compare-$1.log" 2>&1 ||
      { tail -20 "$logs/compare-$1.log" >&2; return 1; }
  grep -Fq " 1 axioms justified by the solution $solution " "$logs/compare-$1.log" || return 1
  grep -Fq '(--verified)' "$logs/compare-$1.log" || return 1
  grep -Fxq "con-leche: theorem $2 justified by the solution" "$logs/compare-$1.log" || return 1
  tail -2 "$logs/compare-$1.log"
}
expect_failure() {
  # expect_failure CHALLENGE THEOREM MODULE REASON: against comparator/CHALLENGE.lean, the checker must turn
  # MODULE down for REASON.
  if "$checker" --verified --jobs=3 --olean \
      --trusted-search-path="$trusted" --search-path="$tmp/negative:$LEAN_PATH" \
      "--constant=$2" --compare "$1" "$3" > "$logs/negative-$1-$3.log" 2>&1; then
    echo "The checker accepted $3 as a proof of the theorem of comparator/$1.lean" >&2; return 1
  fi
  grep -m1 -F "$4" "$logs/negative-$1-$3.log" | cut -c1-200 || { tail -5 "$logs/negative-$1-$3.log" >&2; return 1; }
}
negative_control() {
  # Three solutions that the checker must not accept for any challenge: the challenge itself, whose proof is
  # open; a theorem of another type under the same name; the same words over other definitions.
  local failures=comparator/ExpectedFailures i c
  mkdir "$tmp/negative"
  lean -R "$failures" -o "$tmp/negative/WeakenedStatement.olean" "$failures/WeakenedStatement.lean" \
      > "$logs/negative-build.log" 2>&1 &&
    apart "$failures" AlteredSemantics "$tmp/negative" >> "$logs/negative-build.log" 2>&1 ||
      { cat "$logs/negative-build.log" >&2; return 1; }
  for i in "${!challenges[@]}"; do
    c=${challenges[$i]}
    cp "comparator/$c.lean" "$tmp/negative/Admitted.lean"
    apart "$tmp/negative" Admitted "$tmp/negative" >> "$logs/negative-build.log" 2>&1 ||
      { cat "$logs/negative-build.log" >&2; return 1; }
    expect_failure "$c" "${theorems[$i]}" Admitted "use of the sorryAx axiom"
    expect_failure "$c" "${theorems[$i]}" WeakenedStatement "has another type"
    expect_failure "$c" "${theorems[$i]}" AlteredSemantics "which the solution does not declare alike"
  done
}
compare_exports() {
  local E i
  E=${EXPORT_DIR:-"$PWD/.lake/recheck/exports"}
  mkdir -p "$E"
  # Separate processes and entry modules. Each challenge is exported with its own theorem, the solution with
  # all three.
  for i in "${!challenges[@]}"; do
    LEAN_PATH="$tmp/challenges:$dependencies" "$exporter" "${challenges[$i]}" -- "${theorems[$i]}" \
      > "$E/${challenges[$i]}.ndjson" 2> "$logs/export-${challenges[$i]}.log"
    test -s "$E/${challenges[$i]}.ndjson"
  done
  "$exporter" "$solution" -- "${theorems[@]}" > "$E/solution.ndjson" 2> "$logs/export-solution.log"
  test -s "$E/solution.ndjson"
  if grep -Eiq 'panic|not found|error:' "$logs"/export-*.log; then return 1; fi
  # Keep working-directory paths out of the checker's acceptance line.
  local executable
  executable=$(command -v "$checker")
  if [[ "$executable" != /* ]]; then executable="$PWD/$executable"; fi
  ( cd "$E" && "$executable" --verified --jobs="${EXPORT_JOBS:-12}" --progress=60s solution.ndjson ) > "$logs/solution-only.log" 2>&1
  grep -Eq '^con-leche: accepted [0-9]+ declarations \(--verified\)$' "$logs/solution-only.log"
  tail -1 "$logs/solution-only.log"
  for i in "${!challenges[@]}"; do
    ( cd "$E" && "$executable" --verified --jobs="${EXPORT_JOBS:-12}" --progress=60s \
        --compare "${challenges[$i]}.ndjson" solution.ndjson ) > "$logs/exports-${challenges[$i]}.log" 2>&1
    grep -Fq " 1 axioms justified by the solution " "$logs/exports-${challenges[$i]}.log"
    grep -Fq '(--verified)' "$logs/exports-${challenges[$i]}.log"
    grep -Fxq "con-leche: theorem ${theorems[$i]} justified by the solution" "$logs/exports-${challenges[$i]}.log"
    tail -2 "$logs/exports-${challenges[$i]}.log"
  done
  ( cd "$E" && sha256sum "${challenges[@]/%/.ndjson}" solution.ndjson ) > "$logs/exports.sha256"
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
  verify_proof & checks=($!)
  for i in "${!challenges[@]}"; do
    compare_proof "${challenges[$i]}" "${theorems[$i]}" & checks+=($!)
  done
  extract & p4=$!
  rc=0
  wait "${checks[0]}" || { echo "Solution check failed" >&2; rc=1; }
  for i in "${!challenges[@]}"; do
    wait "${checks[$((i + 1))]}" || { echo "Comparison with comparator/${challenges[$i]}.lean failed" >&2; rc=1; }
  done
  wait "$p4" || { echo "Graph extraction failed" >&2; rc=1; }
  if ((rc)); then exit 1; fi
else
  verify_proof
  for i in "${!challenges[@]}"; do compare_proof "${challenges[$i]}" "${theorems[$i]}"; done
  extract
fi
if [[ ${NEGATIVE:-0} == 1 ]]; then negative_control; fi
if [[ -n "$exporter" ]]; then compare_exports; fi
