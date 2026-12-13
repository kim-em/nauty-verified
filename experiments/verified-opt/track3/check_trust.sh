#!/usr/bin/env bash
# Track 3's trust check (dense), from a clean checkout:
#   1. set up Kraken at the pinned commit with track 4's patch series (unchanged);
#   2. build the proof of the dense end-to-end theorem (`lake build Track4.Final.Dense`; on this
#      branch Track4.Dense is generated from the track-3 ELF);
#   3. run track 4's check_trust.lean (axiom closure of every Track4 constant, and each
#      end-to-end theorem's axioms);
#   4. check that the bytes the theorem is about (`Track4.Dense.denseElf`) hash to the ELF hash
#      in track3/receipt.json, and to the built ELF if one is given or present.
# Usage: experiments/verified-opt/track3/check_trust.sh [DENSE_ELF]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
t4=$here/../track4
bash "$t4/kraken/setup.sh"
cd "$t4/proof"
lake build Track4.Final.Dense
lake env lean --run "$t4/check_trust.lean"
want=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["elf_sha256"]["dense"])' "$here/receipt.json")
got=$(python3 -I "$t4/scripts/elf_from_lean.py" "$t4/proof" | cut -d' ' -f1)
echo "denseElf (from the proof sources): $got"
echo "track3/receipt.json elf_sha256.dense: $want"
[ "$got" = "$want" ] || { echo "error: the proved bytes are not the receipt's ELF" >&2; exit 1; }
elf=${1:-$root/.lake/verified-opt/track3/dense}
if [ -f "$elf" ]; then
  built=$(sha256sum "$elf" | cut -d' ' -f1)
  echo "built ELF $elf:     $built"
  [ "$built" = "$want" ] || { echo "error: the built ELF differs from the proved bytes" >&2; exit 1; }
fi
echo "track 3 dense trust check passed"
