#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
. "$root/c/flags.sh"
"$here/build.sh" "$work"
dir="$work/O2"
clang -O2 -fno-pie -no-pie $NAUTY_FLAGS -I "$root/c/nauty-2.9.3" "$here/bench.c" \
    "$dir"/{nauty,nautil,naugraph,schreier,naurng,zalloc,io_stdio,leaf}.o -o "$work/bench"
"$work/bench"
