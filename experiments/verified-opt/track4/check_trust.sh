#!/usr/bin/env bash
# Track 4's reproducible trust check, from a clean checkout:
#   1. set up Kraken at the pinned commit with the patch series (kraken/setup.sh);
#   2. build the proof of the dense end-to-end theorem (`lake build Track4.Final.Dense`);
#   3. run check_trust.lean: no axiom declared under Track4, every constant depends only on
#      propext, Classical.choice and Quot.sound, and print each end-to-end theorem's axioms;
#   4. check that the bytes the theorem is about (`Track4.Dense.denseElf`) hash to the ELF hash
#      in receipt.json, and to the built ELF if one is given or present;
#   5. the same for sparse: build `Track4.Final.Sparse`, run `check_trust.lean sparse` (the sparse
#      theorems not yet proved are reported as pending until `sparse_elf_correct` exists; set
#      TRACK4_SPARSE_FINAL=1 to require them), and check `Track4.Sparse.sparseElf`'s hash against
#      receipt.json `elf_sha256.sparse` and the built sparse ELF. TRACK4_SKIP_SPARSE=1 skips step 5.
# Usage: experiments/verified-opt/track4/check_trust.sh [DENSE_ELF [SPARSE_ELF]]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
bash "$here/kraken/setup.sh"
cd "$here/proof"
lake build Track4.Final.Dense
lake env lean --run "$here/check_trust.lean"
want=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["elf_sha256"]["dense"])' "$here/receipt.json")
got=$(python3 -I "$here/scripts/elf_from_lean.py" "$here/proof" | cut -d' ' -f1)
echo "denseElf (from the proof sources): $got"
echo "receipt.json elf_sha256.dense:     $want"
[ "$got" = "$want" ] || { echo "error: the proved bytes are not the receipt's ELF" >&2; exit 1; }
elf=${1:-$root/.lake/verified-opt/track4/dense}
if [ -f "$elf" ]; then
  built=$(sha256sum "$elf" | cut -d' ' -f1)
  echo "built ELF $elf:     $built"
  [ "$built" = "$want" ] || { echo "error: the built ELF differs from the proved bytes" >&2; exit 1; }
fi
echo "track 4 dense trust check passed"
[ "${TRACK4_SKIP_SPARSE:-0}" = 1 ] && exit 0
lake build Track4.Final.Sparse
if [ "${TRACK4_SPARSE_FINAL:-0}" = 1 ]; then mode=sparse-final; else mode=sparse; fi
lake env lean --run "$here/check_trust.lean" "$mode"
want=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["elf_sha256"]["sparse"])' "$here/receipt.json")
got=$(python3 -I "$here/scripts/elf_from_lean.py" --sparse "$here/proof" | cut -d' ' -f1)
echo "sparseElf (from the proof sources): $got"
echo "receipt.json elf_sha256.sparse:     $want"
[ "$got" = "$want" ] || { echo "error: the proved sparse bytes are not the receipt's ELF" >&2; exit 1; }
selp=${2:-$root/.lake/verified-opt/track4/sparse}
if [ -f "$selp" ]; then
  built=$(sha256sum "$selp" | cut -d' ' -f1)
  echo "built ELF $selp:     $built"
  [ "$built" = "$want" ] || { echo "error: the built sparse ELF differs from the proved bytes" >&2; exit 1; }
fi
echo "track 4 sparse trust check passed"
