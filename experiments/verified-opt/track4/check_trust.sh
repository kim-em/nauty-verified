#!/usr/bin/env bash
# Track 4's reproducible trust check, from a clean checkout:
#   1. set up Kraken at the pinned commit with the patch series (kraken/setup.sh);
#   2. build the proof of the dense end-to-end theorem (`lake build Track4.Final.Dense`);
#   3. run check_trust.lean: no axiom declared under Track4, every constant depends only on
#      propext, Classical.choice and Quot.sound, and print each end-to-end theorem's axioms;
#   4. check that the bytes the theorem is about (`Track4.Dense.denseElf`) hash to the ELF hash
#      in receipt.json, and to the built ELF if one is given or present.
# Usage: experiments/verified-opt/track4/check_trust.sh [DENSE_ELF]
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
