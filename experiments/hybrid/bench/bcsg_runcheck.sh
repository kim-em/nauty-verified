#!/bin/bash
# bcsg_runcheck.sh CHECK_ELF REF_ELF: run the equivalence-check ELF on all 149 sparse inputs; its exit
# status must be 0 and its output must equal REF_ELF's
R=$(cd "$(dirname "$0")/../../.." && pwd)
T=$(mktemp -d -p $R/.lake/tmp); bad=0; k=0
for f in $R/../opt-bench/.lake/verified-opt/inputs/*.sparse.in; do
  k=$((k+1))
  "$1" < "$f" > $T/a 2>/dev/null; rc=$?
  "$2" < "$f" > $T/b
  if [ "$rc" != 0 ] || ! cmp -s $T/a $T/b; then echo "FAIL $f rc=$rc"; bad=$((bad+1)); fi
done
rm -rf $T
echo "inputs $k failures $bad"
