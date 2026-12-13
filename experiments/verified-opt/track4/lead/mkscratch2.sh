#!/bin/bash
# Usage: mkscratch2.sh <name> -> ~/track4-scratch/<name>, a Lake project compiling the worktree's
# Track4 sources, seeded with the worktree's own build (proof/.lake/build) so that nothing
# already built in the worktree is rebuilt.
set -e
W=/local/home/kmorrsn/nauty-verified.worktrees/opt-track4/experiments/verified-opt/track4
d=$HOME/track4-scratch/$1
[ -e "$d" ] && { echo "exists: $d"; exit 0; }
mkdir -p "$d/.lake"
cp $W/lead/scratch-lakefile.toml "$d/lakefile.toml"
cp $W/proof/lean-toolchain "$d"/
sed "s|\"\.\./\.\./\.\./\.\./\.lake/kraken\"|\"/local/home/kmorrsn/nauty-verified.worktrees/opt-track4/.lake/kraken\"|" $W/proof/lake-manifest.json > "$d/lake-manifest.json"
cp -r $W/proof/.lake/packages "$d/.lake/"
cp -r $W/proof/.lake/build "$d/.lake/"
# Optionally overlay another scratch project's build (e.g. SEED=spL0, which has the sparse L0).
if [ -n "$SEED" ]; then cp -r $HOME/track4-scratch/$SEED/.lake/build/. "$d/.lake/build/"; fi
echo "created $d"
