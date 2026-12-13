#!/bin/bash
# Usage: mkscratch.sh <name>  -> creates ~/track4-scratch/<name> as a Lake project compiling the
# worktree's Track4 sources into its own .lake (copied from agK4's configuration).
set -e
d=$HOME/track4-scratch/$1
[ -e "$d" ] && { echo "exists: $d"; exit 0; }
mkdir -p "$d"
cp $HOME/track4-scratch/agK4/{lakefile.toml,lake-manifest.json,lean-toolchain} "$d"/
mkdir -p "$d/.lake"
[ -d $HOME/track4-scratch/agK4/.lake/packages ] && cp -r $HOME/track4-scratch/agK4/.lake/packages "$d/.lake/"
echo "created $d"
