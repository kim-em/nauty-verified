#!/usr/bin/env bash
# Exploration only (never a frame): link asm/refine_sg.S into the CompCert4Lean build of
# the sparse program in the sg_pure form (sg_pure.py), in place of the compiled
# refine_sg_pure.
# usage: sg_asm.sh COMPCERT OUT_DIR    (reuses OUT_DIR/compcert if it is there)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
compcert=$(realpath "$1"); out=$(realpath -m "$2")
[[ -f $out/compcert/sparse.s ]] || python3 "$here/sg_pure.py" "$compcert" "$out/compcert"
mkdir -p "$out"; w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
sed 's/^\t\.globl\trefine_sg_pure$/\t.weak\trefine_sg_pure/; s/^\t\.globl refine_sg_pure$/\t.weak refine_sg_pure/' \
    "$out/compcert/sparse.s" > "$w/c.s"
grep -q "weak.*refine_sg_pure" "$w/c.s"
cc -c "$w/c.s" -o "$w/c.o"; cc -c "$here/../asm/refine_sg.S" -o "$w/rs.o"
cc -O2 -w -I "$root/c/harness" -c "$root/c/harness/io_stdio.c" -o "$w/io.o"
cc -no-pie -o "$out/asm" "$w/c.o" "$w/rs.o" "$w/io.o" "$compcert/runtime/libcompcert.a"
