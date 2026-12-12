#!/usr/bin/env bash
# Exploration only (never a frame): estimate the gain of replacing C functions
# by fast native code. Links the CompCert assembly with gcc -O2 code for the
# named functions, which stands in for a hand-written routine.
# usage: proxy.sh COMPCERT_S NAUGRAPH_C OUT_ELF FUNCTION...
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
src=$1; ng=$2; out=$3; shift 3
. "$root/c/flags.sh"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
cp "$src" "$work/compcert.s"
for f in "$@"; do
  sed -i "s/^\t\.globl\t$f\$/\t.weak\t$f/; s/^\t\.globl $f\$/\t.weak $f/" "$work/compcert.s"
  grep -q "\.weak.*\b$f\$" "$work/compcert.s" || { echo "no global $f" >&2; exit 1; }
done
gcc -O2 ${PROXY_CFLAGS:-} $NAUTY_FLAGS $NAUTY_ALLOC_FLAG -I "$root/c/nauty-2.9.3" -c "$ng" -o "$work/g.o"
keep=(); for f in "$@"; do keep+=(--keep-global-symbol="$f"); done
# Every other global of the gcc object becomes local, so CompCert's copies are used.
objcopy "${keep[@]}" "$work/g.o" "$work/g2.o"
cc -c "$work/compcert.s" -o "$work/c.o"
cc -O2 -w -I "$root/c/harness" -c "$root/c/harness/io_stdio.c" -o "$work/io.o"
cc -no-pie -o "$out" "$work/c.o" "$work/g2.o" "$work/io.o" /tmp/CompCert/runtime/libcompcert.a
