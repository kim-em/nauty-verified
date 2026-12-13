#!/bin/bash
# Usage: mkscratch.sh <name> -> ~/track3-scratch/<name>: a Lake project that compiles the opt-track3
# worktree's sources (Track4 proof tree + NautyVerified globs) into its own .lake, which starts as a
# copy-on-write copy of the template's already-built .lake (so only changed modules rebuild).
set -e
d=$HOME/track3-scratch/$1
[ -e "$d" ] && { echo "exists: $d"; exit 0; }
t=$HOME/track3-scratch/tmpl
mkdir -p "$d"
cp $t/{lakefile.toml,lake-manifest.json,lean-toolchain} "$d"/
cp -a --reflink=always $t/.lake "$d/.lake"
echo "created $d"
