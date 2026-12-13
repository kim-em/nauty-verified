#!/bin/bash
# ia_asm.sh OUTDIR: stand-in ELFs for asm/isautom_core.S (no proofs), on check25's CompCert dense.s.
#   OUTDIR/asm:   gcc -O2 isautom wrapper (a jmp to isautom_core) + asm/isautom_core.S
#   OUTDIR/c:     the same wrapper + gcc -O2 of the C isautom_core (ia_split.py, -DIA_C)
#   OUTDIR/check: every isautom call runs the C core (gcc) and the asm on the same arguments and
#                 aborts unless the results agree; run it on every corpus input (exit 0 = agreement)
# Compare with: TMPDIR=$R/.lake/tmp python3 experiments/optimization/counters/counts.py OUT.json dense \
#   .lake/t2-check25/external/dense-hybrid OUTDIR/asm --rounds 3
set -e
R=$(cd "$(dirname "$0")/../../.." && pwd)
H=$R/experiments/hybrid/bench
O=$(mkdir -p "$1" && cd "$1" && pwd)
export TMPDIR=$R/.lake/tmp; mkdir -p $TMPDIR
python3 $H/ia_split.py $R/c/opt/naugraph.c $O/naugraph_ia.c
python3 $H/ia_split.py $R/c/opt/naugraph.c $O/naugraph_chk.c --check
cc -c $R/experiments/hybrid/asm/isautom_core.S -o $O/isautom_core.o
S=$R/.lake/t2-check25/external/dense.s
python3 $H/bc_asm_proxy.py dense $S $O/naugraph_ia.c $O/asm --obj $O/isautom_core.o isautom
python3 $H/bc_asm_proxy.py dense $S $O/naugraph_ia.c $O/c --cflags "-DIA_C" --new isautom_core isautom
python3 $H/bc_asm_proxy.py dense $S $O/naugraph_chk.c $O/check --cflags "-DIA_C" --obj $O/isautom_core.o isautom
