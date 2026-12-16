#!/usr/bin/env bash
# Build the track-3 dense and sparse ELFs from their maintained assembly sources (asm/), with no C
# compiler step: gas assembles each file and ld links them statically, with the layout pinned so that
# every byte track 3 has not changed stays at track 4's address (see ARCHITECTURE.md §2).
#
# Usage: experiments/verified-opt/track3/build.sh [OUT_DIR]
#   (default OUT_DIR: .lake/verified-opt/track3)
# Track 4's ELFs (the layout reference) are read from $TRACK4_ELF_DIR (default
# .lake/verified-opt/track4, written by track 4's build); the build fails if either is missing or
# does not match track 4's receipt.json.
# Writes OUT_DIR/{dense,sparse}, OUT_DIR/build.json and OUT_DIR/layout-{dense,sparse}.txt (the byte
# ranges that differ from track 4's ELFs, by virtual address; layout.txt is the dense one).
# Nothing here is trusted: the theorems are about the bytes this produces.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
out=${1:-$root/.lake/verified-opt/track3}
mkdir -p "$out/obj"; out=$(cd "$out" && pwd)
asm=$here/asm
t4=${TRACK4_ELF_DIR:-$root/.lake/verified-opt/track4}
for n in dense sparse; do
  [ -f "$t4/$n" ] || { echo "build.sh: track 4's $n ELF not found at $t4/$n (set TRACK4_ELF_DIR)" >&2; exit 1; }
  want=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["elf_sha256"][sys.argv[2]])' \
    "$root/experiments/verified-opt/track4/receipt.json" "$n")
  got=$(sha256sum "$t4/$n" | cut -d' ' -f1)
  [ "$got" = "$want" ] || { echo "build.sh: $t4/$n has sha256 $got, track 4's receipt says $want" >&2; exit 1; }
done
LINK0=(-static -nostdlib -no-pie -Wl,--build-id=none -Wl,-z,noexecstack)
declare -A cmdlog
# build_elf NAME RODATA DATA ROEND ASFLAGS UNIT...: assemble the units (start.S with gcc -c, the
# rest with as), link them in the given order with .rodata and .data pinned at track 4's
# addresses, and pad the read-only segment after .eh_frame up to ROEND (track 4's end of it): pass
# 1 finds where .eh_frame ends, pass 2 links with the padding, so that the program headers and
# every file offset are track 4's. Writes OUT_DIR/NAME and OUT_DIR/layout-NAME.txt.
build_elf() {
  local name=$1 rodata=$2 data=$3 roend=$4 asflags=$5; shift 5
  local units=("$@") cmds=() o=$out/obj/$name
  mkdir -p "$o"
  run() { cmds+=("$*"); (cd "$o" && "$@"); }
  run gcc -c "$asm/start.S" -o start.o
  for u in "${units[@]:1}"; do run as --64 $asflags "$asm/$u.s" -o "$u.o"; done
  local LINK=("${LINK0[@]}" -Wl,--section-start=.rodata=$rodata -Wl,-Tdata=$data)
  (cd "$o" && gcc "${LINK[@]}" -o pass1 "${units[@]/%/.o}")
  local ehend
  ehend=$(readelf -SW "$o/pass1" | sed -n 's/.*\.eh_frame *PROGBITS *\([0-9a-f]*\) [0-9a-f]* \([0-9a-f]*\).*/\1 \2/p' |
    { read -r a n; echo $((0x$a + 0x$n)); })
  sed "s/PADSIZE/$((roend - ehend))/" "$asm/pad.ld.in" > "$o/pad.ld"
  run gcc "${LINK[@]}" -Wl,-T,pad.ld -o ../../$name "${units[@]/%/.o}"
  python3 -I "$here/tools/layout_check.py" "$t4/$name" "$out/$name" > "$out/layout-$name.txt"
  cmdlog[$name]=$(printf '%s\n' "${cmds[@]}")
}
# Dense. Link order is track 4's; schreier.o and naurng.o keep only their data (their code is
# never reached), and t3.s holds track 3's own routines in the code they freed. The calls to the
# removed functions in nauty.s (all unreachable, see track4/STATUS.md) name track 4's
# addresses, so their bytes are unchanged.
build_elf dense 0x40d000 0x410000 0x40f168 "" \
  start freestanding dense_main zalloc nauty nautil naugraph schreier_data naurng_data t3
cp "$out/layout-dense.txt" "$out/layout.txt"
# Sparse: track 4's sparse link order, the same shared units; nauty.s is assembled with
# .Lt3_sparse defined, which selects the sparse ELF's addresses of the removed schreier.o
# functions in its unreachable calls. t3s.s holds track 3's sparse routines in the freed code.
build_elf sparse 0x411000 0x414000 0x4135b0 "--defsym .Lt3_sparse=1" \
  start freestanding sparse_main zalloc nauty nautil nausparse schreier_data naurng_data t3s
python3 -I - "$out" "$root" "${cmdlog[dense]}" "${cmdlog[sparse]}" <<'PY2'
import hashlib, json, subprocess, sys
from pathlib import Path
out, root, cd, cs = sys.argv[1:]
out, root = Path(out), Path(root)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
tool = lambda *a: subprocess.check_output(a, text=True).splitlines()[0]
fix = lambda c: [l.replace(str(root), "$ROOT") for l in c.splitlines()]
json.dump({
  "assembler": tool("as", "--version"), "linker": tool("ld", "--version"),
  "commands": fix(cd),
  "commands_sparse": fix(cs),
  "sources_sha256": {p.name: sha(p) for p in sorted((root / "experiments/verified-opt/track3/asm").iterdir())},
  "elf_sha256": {"dense": sha(out / "dense"), "sparse": sha(out / "sparse")},
}, open(out / "build.json", "w"), indent=2)
PY2
sha256sum "$out/dense" "$out/sparse"
