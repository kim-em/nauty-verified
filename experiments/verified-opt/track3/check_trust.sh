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
