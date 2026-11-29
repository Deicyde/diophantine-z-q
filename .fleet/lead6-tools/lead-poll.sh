#!/bin/bash
# usage: lead-poll.sh [FILE...]  waits up to 590 s for the inbox to change or any FILE to appear; prints why.
R=~/dzq-runs; m0=$(stat -c %Y $R/lead-inbox.md)
timeout 590 bash -c "while [ \$(stat -c %Y $R/lead-inbox.md) = $m0 ]; do for f in $*; do [ -e \$f ] && exit 0; done; sleep 15; done"
echo "poll: inbox-mtime $(stat -c %Y $R/lead-inbox.md) (was $m0); last entry: $(grep -E '^## ' $R/lead-inbox.md | tail -1)"
for f in "$@"; do [ -e "$f" ] && echo "present: $f"; done; true
