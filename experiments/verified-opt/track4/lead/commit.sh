#!/bin/bash
# commit.sh "msg" path... : commit given files (relative to track4 dir) if none contains sorry
cd /local/home/kmorrsn/nauty-verified.worktrees/opt-track4/experiments/verified-opt/track4 || exit 1
msg=$1; shift
for f in "$@"; do grep -lw "sorry" "$f" && { echo "SORRY in $f"; exit 1; }; done
git add "$@" && git commit -q -m "$msg" && git log --oneline -1
