#!/usr/bin/env bash
# Exploration only (never a frame): the assembly draft of refine's nontrivial
# cell loop. Generates the stand-alone C (nontrivial_head.c plus the loop from
# variant.py's nontrivout), compiles it with gcc -O2 -mpopcnt as the starting
# point, and links it into the CompCert4Lean nontrivout build.
# usage: nontrivial.sh COMPCERT OUT_DIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
compcert=$(realpath "$1"); out=$(realpath -m "$2"); mkdir -p "$out"
[[ -f $out/compcert/dense.s ]] || python3 "$here/variant.py" "$compcert" "$out" nontrivout
python3 - "$root" "$out" <<'PY'
import sys; from pathlib import Path
root, out = Path(sys.argv[1]), Path(sys.argv[2])
sys.path[:0] = [str(root / "experiments/hybrid/bench"), str(root / "experiments/optimization")]
from variant import nontrivout
text = nontrivout(root / "c/nauty-2.9.3/naugraph.c")
a = text.index("long\nrefine_nontrivial"); b = text.index("\nvoid\nrefine(", a)
(out / "nt.c").write_text((root / "experiments/hybrid/bench/nontrivial_head.c").read_text() + text[a:b])
PY
# No libc calls (memset) and only Kraken-modelled instructions (cltq -> movslq).
gcc -O2 -mpopcnt -fno-tree-loop-distribute-patterns -fno-asynchronous-unwind-tables -fno-pic \
    -fcf-protection=none -S "$out/nt.c" -o "$out/nt.s"
sed -i 's/^\tcltq$/\tmovslq\t%eax, %rax/' "$out/nt.s"
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
sed 's/^\t\.globl refine_nontrivial$/\t.weak refine_nontrivial/' "$out/compcert/dense.s" > "$w/c.s"
grep -q "weak refine_nontrivial" "$w/c.s"
cc -c "$w/c.s" -o "$w/c.o"; cc -c "$out/nt.s" -o "$w/nt.o"
cc -O2 -w -I "$root/c/harness" -c "$root/c/harness/io_stdio.c" -o "$w/io.o"
cc -no-pie -o "$out/asm" "$w/c.o" "$w/nt.o" "$w/io.o" "$compcert/runtime/libcompcert.a"
