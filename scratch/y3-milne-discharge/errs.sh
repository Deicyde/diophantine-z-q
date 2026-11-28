#!/bin/bash
# build and show only errors (with context) and the final status
TAILN=100000 scratch/y3-milne-discharge/build.sh "$@" > scratch/y3-milne-discharge/last.out 2>&1
grep -v "^⣿\|^info\|^trace\|^✔" scratch/y3-milne-discharge/last.out | awk '/^error|^✖/{p=1} /^warning/{p=0} p' | head -${N:-120}
grep -E "Build completed|build failed" scratch/y3-milne-discharge/last.out | tail -1
