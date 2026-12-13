#!/bin/bash
# bcsg_asm.sh OUTDIR: stand-in ELFs for asm/bestcell_sg_core.S (no proofs), on check25's CompCert sparse.s.
#   OUTDIR/asm:   gcc -O2 bestcell_sg wrapper (fills struct nv_bcsg, calls bestcell_sg_core) + the asm
#   OUTDIR/c:     the same wrapper + gcc -O2 of the C bestcell_sg_core (bcsg_split.py, -DBCSG_C)
#   OUTDIR/check: aborts on any call where asm and C core differ (result, w1..w4); run on every input
# Compare with: TMPDIR=$R/.lake/tmp python3 experiments/optimization/counters/counts.py OUT.json sparse \
#   .lake/t2-check25/sparse-external/sparse-hybrid OUTDIR/asm --rounds 3
set -e
R=$(cd "$(dirname "$0")/../../.." && pwd)
H=$R/experiments/hybrid/bench
O=$(mkdir -p "$1" && cd "$1" && pwd)
export TMPDIR=$R/.lake/tmp; mkdir -p $TMPDIR
python3 $H/bcsg_split.py $R/c/opt/nausparse.c $O/nausparse_bcsg.c
cc -c ${BCSG_S:-$R/experiments/hybrid/asm/bestcell_sg_core.S} -o $O/bestcell_sg_core.o
S=$R/.lake/t2-check25/sparse-external/sparse.s
python3 $H/bc_asm_proxy.py sparse $S $O/nausparse_bcsg.c $O/asm --obj $O/bestcell_sg_core.o bestcell_sg
python3 $H/bc_asm_proxy.py sparse $S $O/nausparse_bcsg.c $O/c --cflags "-DBCSG_C" --new bestcell_sg_core bestcell_sg
python3 $H/bcsg_check.py $O/nausparse_bcsg.c $O/nausparse_chk.c
python3 $H/bc_asm_proxy.py sparse $S $O/nausparse_chk.c $O/check --cflags "-DBCSG_C" --obj $O/bestcell_sg_core.o bestcell_sg
