#!/usr/bin/env bash
# Build any track 1 commit's C (or the stock nauty C at db9180c5) with gcc,
# G1's flags and G1's static freestanding link, so that a curve of track 1
# versions varies only in the verified C. (build.sh is the frame-40 builder
# for blk 5a02aae0 with track 4's flags; it is left unchanged.)
#
# Compile, as scripts/build_gcc.py at opt/track1-g1 38e4a8fd (milestone G1)
# compiles its preprocessed text:
#   program units: gcc $GCC_FLAGS (c/gcc_flags.sh at 38e4a8fd)
#     -O4 -mpopcnt -funroll-loops -fwrapv -fwrapv-pointer -fno-strict-aliasing -ffp-contract=off
#   nauty units and the mains also get c/flags.sh's NAUTY_FLAGS and
#   NAUTY_ALLOC_FLAG plus -U__POPCNT__ (as c_guard.py / build_gcc.py);
#   zalloc and nv_io get no macros. A unit's source is c/opt/U.c when the commit
#   has it, else c/nauty-2.9.3/U.c (c/harness/U.c for the harness units).
# Runtime (trusted), always G1's start.S and nv_rt.c from 38e4a8fd, compiled
# with GCC_RT_FLAGS; link GCC_STATIC_LINK, objects in G1's order.
# The trusted I/O depends on the commit's shim interface:
#   block shim (nv_sysread/nv_syswrite; 5a02aae0 and later): nv_rt.c as is (G1);
#   byte shim (nv_getc/nv_putc; 7028b25..ecf5808): rt_getc.c, a freestanding port
#     of 7028b25's io_stdio.c; nv_rt.c's exit, nv_start and nv_fail renamed away;
#   nv_read/nv_write (db9180c5..d6e28e9): rt_nvrw.c, a freestanding port of
#     2ff48d2's buffered io_stdio.c; nv_rt.c's exit and nv_start renamed away.
# Sources come from `git archive` (the track 1 worktree is never written).
#
# Usage: build_any.sh OUT_DIR COMMIT   (writes OUT_DIR/{dense,sparse,build.json})
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=/local/home/kmorrsn/nauty-verified.worktrees/opt-track1
g1=38e4a8fd
out=$1; commit=$2
mkdir -p "$out"; out=$(cd "$out" && pwd)
rm -rf "$out/src" "$out/rt" "$out/obj"; mkdir -p "$out/src" "$out/rt" "$out/obj"
git -C "$repo" archive "$commit" c/nauty-2.9.3 c/harness c/flags.sh $(git -C "$repo" ls-tree --name-only "$commit" c/opt) | tar -x -C "$out/src"
git -C "$repo" archive "$g1" c/harness/start.S c/harness/nv_rt.c c/harness/nv_sys.h c/gcc_flags.sh | tar -x -C "$out/rt"
S=$out/src/c
. "$out/rt/c/gcc_flags.sh"            # GCC_FLAGS, GCC_RT_FLAGS, GCC_STATIC_LINK (G1)
. "$S/flags.sh"                       # NAUTY_FLAGS, NAUTY_ALLOC_FLAG (the commit's)
CC=gcc
MACROS="$NAUTY_FLAGS $NAUTY_ALLOC_FLAG -U__POPCNT__"
if grep -q nv_sysread "$S/harness/nv_sys.h" 2>/dev/null; then gen=block
elif grep -q nv_getc "$S/harness/nv_sys.h" 2>/dev/null; then gen=byte
else gen=nvrw; fi
cmds=()
run() { cmds+=("$*"); (cd "$out/obj" && "$@"); }
src_of() {
  case $1 in
    dense_main|sparse_main|zalloc|nv_io) echo "$S/harness/$1.c" ;;
    *) if [ -f "$S/opt/$1.c" ]; then echo "$S/opt/$1.c"; else echo "$S/nauty-2.9.3/$1.c"; fi ;;
  esac
}
units="dense_main sparse_main nauty nautil naugraph nausparse schreier naurng zalloc"
[ -f "$S/harness/nv_io.c" ] && units="$units nv_io"
for u in $units; do
  case $u in zalloc|nv_io) m="" ;; *) m=$MACROS ;; esac
  run $CC $GCC_FLAGS $m -I"$S/nauty-2.9.3" -I"$S/harness" -c "$(src_of $u)" -o $u.o
done
R=$out/rt/c/harness
run $CC -c "$R/start.S" -o start.o
case $gen in
  block) run $CC $GCC_RT_FLAGS -I"$R" -c "$R/nv_rt.c" -o nv_rt.o; rt="start.o nv_rt.o" ;;
  byte)  run $CC $GCC_RT_FLAGS -Dexit=nv_rt_exit -Dnv_start=nv_rt_start -Dnv_fail=nv_rt_fail -I"$R" -c "$R/nv_rt.c" -o nv_rt.o
         run $CC $GCC_RT_FLAGS -c "$here/rt_getc.c" -o rt_io.o; rt="start.o nv_rt.o rt_io.o" ;;
  nvrw)  run $CC $GCC_RT_FLAGS -Dexit=nv_rt_exit -Dnv_start=nv_rt_start -I"$R" -c "$R/nv_rt.c" -o nv_rt.o
         run $CC $GCC_RT_FLAGS -c "$here/rt_nvrw.c" -o rt_io.o; rt="start.o nv_rt.o rt_io.o" ;;
esac
tail=zalloc.o; [ -f "$out/obj/nv_io.o" ] && tail="zalloc.o nv_io.o"
run $CC $GCC_STATIC_LINK -o ../dense $rt dense_main.o nauty.o nautil.o naugraph.o schreier.o naurng.o $tail
run $CC $GCC_STATIC_LINK -o ../sparse $rt sparse_main.o nauty.o nautil.o nausparse.o schreier.o naurng.o $tail
for v in dense sparse; do
  if readelf -lW "$out/$v" | grep -q 'INTERP\|TLS'; then echo "build_any: $v has PT_INTERP or PT_TLS" >&2; exit 1; fi
done
python3 - "$out" "$commit" "$gen" "${cmds[@]}" <<'PY'
import hashlib, json, subprocess, sys
from pathlib import Path
out, commit, gen, *cmds = sys.argv[1:]; out = Path(out)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
srcs = {}
for base in ("src", "rt"):
    for p in sorted((out / base).rglob("*")):
        if p.is_file():
            srcs[f"{base}/{p.relative_to(out / base)}"] = sha(p)
json.dump({"track1_commit": commit, "runtime_commit": "38e4a8fd", "io_generation": gen,
  "gcc": subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
  "commands": [c.replace(str(out), "$OUT") for c in cmds],
  "sources_sha256": srcs,
  "elf_sha256": {v: sha(out / v) for v in ("dense", "sparse")}},
  open(out / "build.json", "w"), indent=1)
print(commit, gen, json.load(open(out / "build.json"))["elf_sha256"])
PY
