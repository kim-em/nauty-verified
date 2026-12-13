#!/usr/bin/env bash
# The decoder's differential check (track4/decoder-check/run.sh) on the track-3 dense ELF:
# the whole code segment as one region, then each function chunk as its own region.
# Usage: experiments/verified-opt/track3/check_decoder.sh [ELF]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
elf=${1:-$root/.lake/verified-opt/track3/dense}
dc=$here/../track4/decoder-check
w=$root/.lake/verified-opt/track3/decoder-check; mkdir -p "$w"
cd "$dc"
lake build decodercheck
lake env lean Rejects.lean
python3 -I objdump_boundaries.py "$elf" > "$w/dense.tsv"
.lake/build/bin/decodercheck "$elf" "$w/dense.tsv"
python3 -I gen_chunks.py "$elf" "$w/dense-chunks.lean" --regions "$w/dense.regions"
.lake/build/bin/decodercheck "$elf" "$w/dense.tsv" "$w/dense.regions"
