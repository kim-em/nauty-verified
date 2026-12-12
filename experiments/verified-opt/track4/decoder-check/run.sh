#!/usr/bin/env bash
# Check the track-4 decoder against objdump on both ELFs (as one region and per function
# chunk, see gen_chunks.py), and its rejection tests.
# Usage: experiments/verified-opt/track4/decoder-check/run.sh [ELF_DIR]
#   (default ELF_DIR: .lake/verified-opt/track4)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
elfs=${1:-$root/.lake/verified-opt/track4}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cd "$here"
lake build decodercheck
lake env lean Rejects.lean
for e in dense sparse; do
  python3 -I objdump_boundaries.py "$elfs/$e" > "$tmp/$e.tsv"
  # the whole of .text as one region, then each function chunk as its own region
  .lake/build/bin/decodercheck "$elfs/$e" "$tmp/$e.tsv"
  python3 -I gen_chunks.py "$elfs/$e" "$tmp/$e-chunks.lean" --regions "$tmp/$e.regions"
  .lake/build/bin/decodercheck "$elfs/$e" "$tmp/$e.tsv" "$tmp/$e.regions"
done
