#!/usr/bin/env bash
# Verify the same bounded theorem alone and against the statement-only challenge.
# Run after dependency setup. CON_LECHE points to the checker. Optional LEAN4EXPORT adds a third run.
set -euo pipefail
cd "$(dirname "$0")"
export CLOSURE_DIR="${CLOSURE_DIR:-$PWD/.lake/recheck/closure}"
logs="${REPORT_DIR:-$PWD/.lake/recheck/logs}"
mkdir -p "$CLOSURE_DIR" "$logs"
checker=${CON_LECHE:-con-leche}
exporter=${LEAN4EXPORT:-}
audit_dir="$PWD/audit"
command -v "$checker" >/dev/null || { echo "verify.sh: con-leche not found; set CON_LECHE" >&2; exit 1; }
if [[ -n "$exporter" ]]; then
  command -v "$exporter" >/dev/null || { echo "verify.sh: lean4export not found; check LEAN4EXPORT" >&2; exit 1; }
fi
python3 -B prepare.py
python3 -B 'audit/check_source.py'
./setup.sh
lean --version | tee "$logs/lean-version.log"
lake build
test -s .lake/build/lib/lean/challenge.olean
test -s .lake/build/lib/lean/solution.olean
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
lean 'audit/ComparatorTest.lean' > "$logs/tests.log" 2>&1 || { cat "$logs/tests.log" >&2; exit 1; }
echo "Checked the bounded proposition and all three zero-limit cases." | tee -a "$logs/tests.log"
theorem=ZInQ.DegreeBound.headline_bounded
solution=solution
challenge=RequestedBound
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

# The complete solution has already compiled. In an isolated path, register
# exactly one requested theorem with con-leche's comparison interface.
mkdir "$tmp/request"
cat > "$tmp/request/RequestedBound.lean" <<'LEAN'
import challenge
theorem ZInQ.DegreeBound.headline_bounded : ZInQ.Bounds.target := sorry
LEAN
lean -R "$tmp/request" -o "$tmp/request/RequestedBound.olean" \
  "$tmp/request/RequestedBound.lean" > "$logs/request.log" 2>&1 || { cat "$logs/request.log" >&2; exit 1; }

verify_proof() {
  "$checker" --verified --jobs="${JOBS:-16}" --progress=60s --olean \
    --search-path="$LEAN_PATH" --constant="$theorem" solution > "$logs/solution.log" 2>&1 ||
      { tail -20 "$logs/solution.log" >&2; return 1; }
  grep -Eq '^con-leche: accepted [0-9]+ declarations \(--verified\)$' "$logs/solution.log" || return 1
  tail -1 "$logs/solution.log"
}
compare_proof() {
  "$checker" --verified --jobs="${JOBS:-16}" --progress=60s --olean \
    --search-path="$tmp/request:$LEAN_PATH" --constant="$theorem" \
    --compare RequestedBound solution > "$logs/compare.log" 2>&1 ||
      { tail -20 "$logs/compare.log" >&2; return 1; }
  grep -Fq ' 1 axioms justified by the solution solution ' "$logs/compare.log" || return 1
  grep -Fq '(--verified)' "$logs/compare.log" || return 1
  grep -Fxq "con-leche: theorem $theorem justified by the solution" "$logs/compare.log" || return 1
  tail -2 "$logs/compare.log"
}
compare_exports() {
  local E
  E=${EXPORT_DIR:-"$PWD/.lake/recheck/exports"}
  mkdir -p "$E"
  # Separate processes and entry modules, one requested name in each environment.
  LEAN_PATH="$tmp/request:$LEAN_PATH" "$exporter" "$challenge" -- "$theorem" > "$E/challenge.ndjson" 2> "$logs/export-challenge.log"
  "$exporter" "$solution" -- "$theorem" > "$E/solution.ndjson" 2> "$logs/export-solution.log"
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
  grep -Fq ' 1 axioms justified by the solution ' "$logs/exports.log"
  grep -Fq '(--verified)' "$logs/exports.log"
  grep -Fxq "con-leche: theorem $theorem justified by the solution" "$logs/exports.log"
  tail -2 "$logs/exports.log"
  ( cd "$E" && sha256sum challenge.ndjson solution.ndjson ) > "$logs/exports.sha256"
}

negative_control() {
  # A theorem of another type under the requested name must be rejected.
  mkdir "$tmp/negative"
  cat > "$tmp/negative/WrongBound.lean" <<'LEAN'
import challenge
theorem ZInQ.DegreeBound.headline_bounded : True := trivial
LEAN
  lean -R "$tmp/negative" -o "$tmp/negative/WrongBound.olean" \
    "$tmp/negative/WrongBound.lean" > "$logs/negative-build.log" 2>&1 || { cat "$logs/negative-build.log" >&2; return 1; }
  if "$checker" --verified --jobs=3 --olean --search-path="$tmp/request:$tmp/negative:$LEAN_PATH" \
      --constant="$theorem" --compare RequestedBound WrongBound > "$logs/negative.log" 2>&1; then
    echo "The checker accepted a theorem of type True under the requested name" >&2; return 1
  fi
  grep -m1 -F "is not justified by the solution" "$logs/negative.log" | cut -c1-200
}

extract() {
  lean 'audit/Extract.lean' > "$logs/extract.log" 2>&1 || { cat "$logs/extract.log" >&2; return 1; }
  cat "$logs/extract.log"
  python3 -B 'audit/check_graph.py' > "$logs/graph.txt" 2>&1 || { cat "$logs/graph.txt" >&2; return 1; }
  cat "$logs/graph.txt"
  (cd "$CLOSURE_DIR" && sha256sum declarations.tsv dependencies.tsv imports.txt modules.tsv) > "$logs/graph.sha256"
  diff -u "$audit_dir/graph.sha256" "$logs/graph.sha256"
  gzip -nf "$CLOSURE_DIR/declarations.tsv" "$CLOSURE_DIR/dependencies.tsv"
}

# On a small machine leave PARALLEL unset to limit peak memory.
if [[ ${PARALLEL:-0} == 1 ]]; then
  verify_proof & p1=$!
  compare_proof & p2=$!
  extract & p3=$!
  rc=0
  wait "$p1" || { echo "Solution check failed" >&2; rc=1; }
  wait "$p2" || { echo "Comparison failed" >&2; rc=1; }
  wait "$p3" || { echo "Graph extraction failed" >&2; rc=1; }
  if ((rc)); then exit 1; fi
else
  verify_proof
  compare_proof
  extract
fi
if [[ ${NEGATIVE:-0} == 1 ]]; then negative_control; fi
if [[ -n "$exporter" ]]; then compare_exports; fi
