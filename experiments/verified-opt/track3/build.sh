#!/usr/bin/env bash
# Build the track-3 dense ELF from its maintained assembly sources (asm/), with no C compiler
# step: gas assembles each file and ld links them statically, with the layout pinned so that
# every byte track 3 has not changed stays at track 4's address (see ARCHITECTURE.md §2).
#
# Usage: experiments/verified-opt/track3/build.sh [OUT_DIR]
#   (default OUT_DIR: .lake/verified-opt/track3)
# Writes OUT_DIR/dense, OUT_DIR/build.json and OUT_DIR/layout.txt (the byte ranges that differ
# from track 4's ELF, by virtual address). Nothing here is trusted: the theorem is about the
# bytes this produces.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
out=${1:-$root/.lake/verified-opt/track3}
mkdir -p "$out/obj"; out=$(cd "$out" && pwd)
asm=$here/asm
# Link order is track 4's; schreier.o and naurng.o keep only their data (their code is never
# reached), and t3.s holds track 3's own routines in the code they freed.
units=(start freestanding dense_main zalloc nauty nautil naugraph schreier_data naurng_data t3)
cmds=()
run() { cmds+=("$*"); (cd "$out/obj" && "$@"); }
run gcc -c "$asm/start.S" -o start.o
for u in "${units[@]:1}"; do run as --64 "$asm/$u.s" -o "$u.o"; done
# The calls to the removed functions in nauty.s (all unreachable, see track4/STATUS.md) name
# track 4's addresses, so their bytes are unchanged.
LINK=(-static -nostdlib -no-pie -Wl,--build-id=none -Wl,-z,noexecstack
      -Wl,--section-start=.rodata=0x40d000 -Wl,-Tdata=0x410000)
# Pass 1 finds where .eh_frame ends; pass 2 pads the read-only segment to track 4's size, so that
# the program headers and every file offset are track 4's.
(cd "$out/obj" && gcc "${LINK[@]}" -o pass1 "${units[@]/%/.o}")
ehend=$(readelf -SW "$out/obj/pass1" | sed -n 's/.*\.eh_frame *PROGBITS *\([0-9a-f]*\) [0-9a-f]* \([0-9a-f]*\).*/\1 \2/p' |
  { read -r a n; echo $((0x$a + 0x$n)); })
sed "s/PADSIZE/$((0x40f168 - ehend))/" "$asm/pad.ld.in" > "$out/obj/pad.ld"
run gcc "${LINK[@]}" -Wl,-T,pad.ld -o ../dense "${units[@]/%/.o}"
python3 -I "$here/tools/layout_check.py" "$root/.lake/verified-opt/track4/dense" "$out/dense" \
  > "$out/layout.txt" || true
python3 -I - "$out" "$root" "${cmds[@]}" <<'PY'
import hashlib, json, subprocess, sys
from pathlib import Path
out, root, *cmds = sys.argv[1:]
out, root = Path(out), Path(root)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
tool = lambda *a: subprocess.check_output(a, text=True).splitlines()[0]
json.dump({
  "assembler": tool("as", "--version"), "linker": tool("ld", "--version"),
  "commands": [c.replace(str(root), "$ROOT") for c in cmds],
  "sources_sha256": {p.name: sha(p) for p in sorted((root / "experiments/verified-opt/track3/asm").iterdir())},
  "elf_sha256": {"dense": sha(out / "dense")},
}, open(out / "build.json", "w"), indent=2)
PY
sha256sum "$out/dense"
