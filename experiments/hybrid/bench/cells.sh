#!/usr/bin/env bash
# Exploration only (never a frame): link asm/refine_cells.S into the CompCert4Lean build of
# the cellspureg C (c/opt/naugraph.c on this branch) in place of the compiled refine_cells.
# usage: cells.sh COMPCERT OUT_DIR   (OUT_DIR/compcert is built by variant.py if missing)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
compcert=$(realpath "$1"); out=$(realpath -m "$2"); mkdir -p "$out"
[[ -f $out/compcert/dense.s ]] || python3 "$here/variant.py" "$compcert" "$out" cellspureg
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
sed 's/^\t\.globl\trefine_cells$/\t.weak\trefine_cells/; s/^\t\.globl refine_cells$/\t.weak refine_cells/' \
    "$out/compcert/dense.s" > "$w/c.s"
grep -q "weak.*refine_cells" "$w/c.s"
cc -c "$w/c.s" -o "$w/c.o"; cc -c "$here/../asm/refine_cells.S" -o "$w/rc.o"
cc -O2 -w -I "$root/c/harness" -c "$root/c/harness/io_stdio.c" -o "$w/io.o"
cc -no-pie -o "$out/asm" "$w/c.o" "$w/rc.o" "$w/io.o" "$compcert/runtime/libcompcert.a"
