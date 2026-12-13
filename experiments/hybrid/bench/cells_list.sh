#!/usr/bin/env bash
# Exploration only (never a frame): link asm/refine_cells_list.S into the CompCert4Lean build
# of clist with its nontrivial pass outlined as cellslist (clist_variant.py --cells), in
# place of the compiled refine_cells.
# usage: cells_list.sh CLIST_NAUGRAPH_C COMPCERT OUT_DIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
src=$(realpath "$1"); compcert=$(realpath "$2"); out=$(realpath -m "$3")
[[ -f $out/compcert/dense.s ]] || python3 "$here/clist_variant.py" "$src" --cells "$compcert" "$out/compcert"
mkdir -p "$out"; w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
sed 's/^\t\.globl\trefine_cells$/\t.weak\trefine_cells/; s/^\t\.globl refine_cells$/\t.weak refine_cells/' \
    "$out/compcert/dense.s" > "$w/c.s"
grep -q "weak.*refine_cells" "$w/c.s"
cc -c "$w/c.s" -o "$w/c.o"; cc -c "$here/../asm/refine_cells_list.S" -o "$w/rc.o"
cc -O2 -w -I "$root/c/harness" -c "$root/c/harness/io_stdio.c" -o "$w/io.o"
cc -no-pie -o "$out/asm" "$w/c.o" "$w/rc.o" "$w/io.o" "$compcert/runtime/libcompcert.a"
