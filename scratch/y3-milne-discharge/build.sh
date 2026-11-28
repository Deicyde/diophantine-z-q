#!/bin/bash
# usage: build.sh Module.Name ...   (one Lean process; throttled)
here=$(pwd)
for p in $(pgrep -x lean) $(pgrep -x lake); do
  [ "$(readlink /proc/$p/cwd)" = "$here" ] && { echo "own lean running: $p"; exit 1; }
done
LEAN_NUM_THREADS=4 systemd-run --user --scope -q -p CPUQuota=1600% -p MemoryMax=60G nice lake build "$@" 2>&1 | tail -${TAILN:-60}
