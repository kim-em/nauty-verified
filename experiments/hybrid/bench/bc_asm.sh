#!/bin/bash
# bc_asm.sh OUTDIR: stand-in ELFs for asm/bestcell_core.S (no proofs), on check25's CompCert dense.s.
#   OUTDIR/asm: gcc -O2 bestcell wrapper (fills struct nv_bc, calls bestcell_core) + asm/bestcell_core.S
#   OUTDIR/c:   the same wrapper + gcc -O2 of the C bestcell_core (bc_asm_split.py, -DBC_C)
#   OUTDIR/check: see the end; run it on every corpus input (exit 0 = agreement)
# Compare with: TMPDIR=$R/.lake/tmp python3 experiments/optimization/counters/counts.py OUT.json dense \
#   .lake/t2-check25/external/dense-hybrid OUTDIR/asm --rounds 3
set -e
R=$(cd "$(dirname "$0")/../../.." && pwd)
H=$R/experiments/hybrid/bench
O=$(mkdir -p "$1" && cd "$1" && pwd)
export TMPDIR=$R/.lake/tmp; mkdir -p $TMPDIR
python3 $H/bc_asm_split.py $R/c/opt/naugraph.c $O/naugraph_bc.c
cc -c $R/experiments/hybrid/asm/bestcell_core.S -o $O/bestcell_core.o
S=$R/.lake/t2-check25/external/dense.s
python3 $H/bc_asm_proxy.py dense $S $O/naugraph_bc.c $O/asm --obj $O/bestcell_core.o bestcell
python3 $H/bc_asm_proxy.py dense $S $O/naugraph_bc.c $O/c --cflags "-DBC_C" --new bestcell_core bestcell
#   OUTDIR/check: aborts on any bestcell call where asm and C core differ (result, workperm, bucket, workset)
python3 $H/bc_asm_check.py $O/naugraph_bc.c $O/naugraph_chk.c
python3 $H/bc_asm_proxy.py dense $S $O/naugraph_chk.c $O/check --cflags "-DBC_C" --obj $O/bestcell_core.o bestcell
