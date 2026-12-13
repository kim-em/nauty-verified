#!/bin/bash
# summarize.sh SWEEPDIR: totals of the FILE lines; files without FILE line; record count vs trailers
D=$1; T=~/track3-scratch/traces/c3-3867c9a3
echo "logs $(ls $D/*.log | wc -l), with FILE line $(grep -l '^FILE' $D/*.log | wc -l), EXIT 0 $(grep -l '^EXIT 0' $D/*.log | wc -l)"
grep -L '^FILE' $D/*.log | sed 's/^/NO FILE LINE: /'
grep -h '^FILE' $D/*.log | awk '{r+=$6; h+=$8; ru+=$10; re+=$12; iv+=$14; d+=$16; dr+=$18; de+=$20} END {print "files", NR, "records", r, "hex-bad", h, "run-bad", ru, "runE-bad", re, "endinv-bad", iv, "direct", d, "direct-run-bad", dr, "direct-runE-bad", de}'
for l in $D/*.log; do f=$(basename $l .log); a=$(grep -h '^FILE' $l | awk '{print $6}'); b=$(tail -1 $T/$f | awk '{print $4}'); [ "$a" = "$b" ] || echo "COUNT DIFF $f: checked $a trailer $b"; done
grep -h MISMATCH $D/*.log | head -20
