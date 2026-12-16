#!/usr/bin/env bash
# Track 3's trust check, from a clean checkout:
#   1. set up Kraken at the pinned commit with track 4's patch series (unchanged);
#   2. build the proof of the end-to-end theorem: dense `lake build Track4.Final.Dense`, sparse
#      `lake build Track4.Track3.Sparse` (track 4's `Track4.Final.Sparse` plus the
#      `Track3.sparse_elf_correct` alias); on this branch Track4.Dense and Track4.Sparse are
#      generated from the track-3 ELFs;
#   3. run track 4's check_trust.lean (axiom closure of every constant, and each end-to-end
#      theorem's axioms; `sparse-final` for sparse, so every sparse theorem is required);
#   4. check that the bytes the theorem is about (`Track4.Dense.denseElf`,
#      `Track4.Sparse.sparseElf`), which check_trust.lean reads from the constant's value in the
#      imported environment (`--dump-elf`), hash to the ELF hash in track3/receipt.json
#      (`elf_sha256.dense`, `elf_sha256.sparse`); as a cross-check, that elf_from_lean.py's
#      reassembly from the proof sources has the same hash; and that the built ELF, if one is
#      given or present, has that hash and the same bytes (`cmp`).
# Usage: experiments/verified-opt/track3/check_trust.sh [--sparse | --all] [ELF]
#   no flag: dense only (ELF default .lake/verified-opt/track3/dense);
#   --sparse: sparse only (ELF default .lake/verified-opt/track3/sparse);
#   --all: dense then sparse, with the default ELFs.
set -euo pipefail
mode=dense
case "${1:-}" in --sparse) mode=sparse; shift ;; --all) mode=all; shift ;; esac
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
t4=$here/../track4
K=$root/.lake/kraken
pin=7e805ea8254e3a1e30fcb95de92c1ad9e71dbd21
if [ -d "$K/.git" ] && [ "$(git -C "$K" rev-parse HEAD)" != "$pin" ]; then
  # Already set up (a worktree, not a clean checkout): check that it is the pin plus exactly
  # track 4's patch series, with no other changes, then build it.
  [ "$(git -C "$K" rev-parse HEAD~5)" = "$pin" ] && [ -z "$(git -C "$K" status --porcelain)" ] ||
    { echo "error: $K is not the pin plus five commits, clean" >&2; exit 1; }
  a=$(git -C "$K" log -p --reverse "$pin..HEAD" | git patch-id --stable | cut -d' ' -f1 | sort)
  b=$(cat "$t4"/kraken/patches/*.patch | git patch-id --stable | cut -d' ' -f1 | sort)
  [ "$a" = "$b" ] || { echo "error: $K's commits are not track 4's patches" >&2; exit 1; }
  (cd "$K" && lake build Kraken)
else
  bash "$t4/kraken/setup.sh"
fi
cd "$t4/proof"
dumpdir=$root/.lake/verified-opt/track3/ct-dump
mkdir -p "$dumpdir"
# check KIND MODULE LEANARG ELFNAME FROMLEAN_FLAG ELF
check() {
  local kind=$1 module=$2 leanarg=$3 elfname=$4 flag=$5 elf=$6
  local dump=$dumpdir/$kind.bin
  rm -f "$dump"
  lake build "$module"
  lake env lean --run "$t4/check_trust.lean" $leanarg --dump-elf "$dump"
  local want got src built
  want=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["elf_sha256"][sys.argv[2]])' "$here/receipt.json" "$kind")
  got=$(sha256sum "$dump" | cut -d' ' -f1)
  echo "$elfname (from the kernel term): $got"
  echo "track3/receipt.json elf_sha256.$kind: $want"
  [ "$got" = "$want" ] || { echo "error: the proved $kind bytes are not the receipt's ELF" >&2; exit 1; }
  src=$(python3 -I "$t4/scripts/elf_from_lean.py" $flag "$t4/proof" | cut -d' ' -f1)
  echo "$elfname (from the proof sources): $src"
  [ "$src" = "$got" ] || { echo "error: cross-check: the $kind bytes from the proof sources differ from the kernel term's" >&2; exit 1; }
  if [ -f "$elf" ]; then
    built=$(sha256sum "$elf" | cut -d' ' -f1)
    echo "built ELF $elf:     $built"
    [ "$built" = "$want" ] && cmp "$elf" "$dump" || { echo "error: the built $kind ELF differs from the proved bytes" >&2; exit 1; }
  fi
  echo "track 3 $kind trust check passed"
}
if [ "$mode" != sparse ]; then
  delf=$root/.lake/verified-opt/track3/dense; [ "$mode" = dense ] && delf=${1:-$delf}
  check dense Track4.Final.Dense "" denseElf "" "$delf"
fi
if [ "$mode" != dense ]; then
  self=$root/.lake/verified-opt/track3/sparse; [ "$mode" = sparse ] && self=${1:-$self}
  check sparse Track4.Track3.Sparse sparse-final sparseElf --sparse "$self"
fi
