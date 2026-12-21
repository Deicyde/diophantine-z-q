#!/usr/bin/env bash
# Run after ./setup.sh and dependency setup. Set CON_LECHE to the checker executable.
# With LEAN4EXPORT set, also compare two theorem-only exports.
set -euo pipefail
cd "$(dirname "$0")"
export CLOSURE_DIR="${CLOSURE_DIR:-$PWD/.lake/recheck/closure}"
V="${REPORT_DIR:-$PWD/.lake/recheck/logs}"
mkdir -p "$CLOSURE_DIR" "$V"
checker=${CON_LECHE:-con-leche}
exporter=${LEAN4EXPORT:-}
audit_dir="$PWD/audit"
solution=ZInQBridge.RootNumber.Sign
theorem=ZInQ.Bridge.headline
challenge=ComparisonGoal
python3 -B prepare.py
./setup.sh
python3 -B 'audit/check_source.py'
# Bring the inputs up to date before checking, even when invoked separately.
lake build
test -s .lake/build/lib/lean/ZInQBridge/RootNumber/Sign.olean
test -s .lake/build/lib/lean/Challenge.olean
path=$(lake env printenv LEAN_PATH)
command -v "$checker" >/dev/null
if [[ -n "$exporter" ]]; then command -v "$exporter" >/dev/null; fi

# Challenge.lean defines only a proposition. In a separate temporary module,
# give con-leche exactly one theorem slot to fill. Never import it into the proof.
adapter=$(mktemp -d)
trap 'rm -rf -- "$adapter"' EXIT
cat > "$adapter/ComparisonGoal.lean" <<'LEAN'
import Challenge
theorem ZInQ.Bridge.headline : ZInQ.Headline := sorry
LEAN
LEAN_PATH="$path" lean -R "$adapter" -o "$adapter/ComparisonGoal.olean" \
  "$adapter/ComparisonGoal.lean" > "$V/adapter.log" 2>&1 || { cat "$V/adapter.log" >&2; exit 1; }
challenge_path="$adapter:$path"

check_log() {
  grep -Fq ' 1 axioms justified by the solution ' "$1"
  grep -Fq '(--verified)' "$1"
  grep -Eq '^con-leche: theorem ZInQ\.Bridge\.headline justified by the solution$' "$1"
}

compare_modules() {
  # Only the named theorem is a challenge. Walking all imported modules also asks the
  # checker to evaluate unrelated explicit-cutoff computations outside its Nat.pow limit.
  "$checker" --verified --jobs="${JOBS:-16}" --progress=60s --olean --search-path="$challenge_path" \
    --constant="$theorem" --compare "$challenge" "$solution" > "$V/modules.log" 2>&1
  check_log "$V/modules.log"
  tail -2 "$V/modules.log"
}

compare_exports() {
  local E
  E=${EXPORT_DIR:-"$PWD/.lake/recheck/exports"}
  mkdir -p "$E"
  # Separate processes and entry modules, one requested name in each environment.
  LEAN_PATH="$challenge_path" "$exporter" "$challenge" -- "$theorem" > "$E/challenge.ndjson" 2> "$V/export-challenge.log"
  LEAN_PATH="$path" "$exporter" "$solution" -- "$theorem" > "$E/solution.ndjson" 2> "$V/export-solution.log"
  test -s "$E/challenge.ndjson" && test -s "$E/solution.ndjson"
  if grep -Eiq 'panic|not found|error:' "$V/export-challenge.log" "$V/export-solution.log"; then return 1; fi
  # Keep working-directory paths out of the checker's acceptance line.
  local executable
  executable=$(command -v "$checker")
  if [[ "$executable" != /* ]]; then executable="$PWD/$executable"; fi
  ( cd "$E" && "$executable" --verified --jobs="${EXPORT_JOBS:-12}" --progress=60s solution.ndjson ) > "$V/solution-only.log" 2>&1
  grep -Eq '^con-leche: accepted [0-9]+ declarations \(--verified\)$' "$V/solution-only.log"
  tail -1 "$V/solution-only.log"
  ( cd "$E" && "$executable" --verified --jobs="${EXPORT_JOBS:-12}" --progress=60s \
      --compare challenge.ndjson solution.ndjson ) > "$V/exports.log" 2>&1
  check_log "$V/exports.log"
  tail -2 "$V/exports.log"
  ( cd "$E" && sha256sum challenge.ndjson solution.ndjson ) > "$V/exports.sha256"
  cmp "$V/exports.sha256" "$audit_dir/exports.sha256"
}

extract() {
  lake env lean 'audit/Extract.lean' > "$V/extract.log" 2>&1
  python3 -B 'audit/check_graph.py' > "$V/graph.txt" 2>&1
  cat "$V/graph.txt"
  ( cd "$CLOSURE_DIR" && sha256sum --check "$audit_dir/graph.sha256" )
  gzip -nf "$CLOSURE_DIR/declarations.tsv" "$CLOSURE_DIR/dependencies.tsv"
}

# On a small machine leave PARALLEL unset to limit peak memory.
if [[ ${PARALLEL:-0} == 1 ]]; then
  compare_modules & p1=$!
  extract & p2=$!
  if [[ -n "$exporter" ]]; then compare_exports & p3=$!; fi
  rc=0
  wait "$p1" || { echo "Module comparison failed" >&2; rc=1; }
  wait "$p2" || { echo "Graph extraction failed" >&2; rc=1; }
  if [[ -n "$exporter" ]]; then wait "$p3" || { echo "Export comparison failed" >&2; rc=1; }; fi
  exit "$rc"
fi
compare_modules
extract
if [[ -n "$exporter" ]]; then compare_exports; fi
