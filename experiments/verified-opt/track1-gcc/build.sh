#!/usr/bin/env bash
# Track 1 "gcc runtime" entrant (frame 40): track 1 blk's C (opt/track1
# 5a02aae0) compiled with track 4's compiler, flags and link mode
# (opt/track4 experiments/verified-opt/track4/build.sh and receipt.json:
# gcc -O4 -mpopcnt, -DWORDSIZE=64 -Dmalloc=nauty_zalloc, static -nostdlib
# -no-pie with track 4's start.S and freestanding layer), plus EXTRA_CFLAGS
# on track 1's units. Trust (user ruling, frame 40): the C is proved through
# CompCert4Lean's C semantics; gcc is trusted at runtime. The primary build
# uses EXTRA_CFLAGS="-fwrapv -fno-strict-aliasing" (CompCert's C semantics:
# signed overflow wraps, no type-based aliasing). The track 1 lead owns the
# flag list from frame 40 on.
#
# Usage: [EXTRA_CFLAGS=...] build.sh OUT_DIR [TRACK1_COMMIT]
#   (writes OUT_DIR/{dense,sparse,build.json})
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
t1=/local/home/kmorrsn/nauty-verified.worktrees/opt-track1
t4=/local/home/kmorrsn/nauty-verified.worktrees/opt-track4/experiments/verified-opt/track4
out=$1; commit=${2:-5a02aae0}
mkdir -p "$out"; out=$(cd "$out" && pwd)
rm -rf "$out/src" "$out/obj"; mkdir -p "$out/src" "$out/obj"
# Track 1's sources at the given commit, from git (not the live worktree).
git -C "$t1" archive "$commit" c/nauty-2.9.3 c/opt c/harness | tar -x -C "$out/src"
cp "$t4/start.S" "$out/src/start.S"; cp "$here/freestanding_blk.c" "$out/src/freestanding_blk.c"
S=$out/src/c
CC=gcc; CFLAGS="-O4 -mpopcnt ${EXTRA_CFLAGS:-}"; WS=-DWORDSIZE=64; ALLOC=-Dmalloc=nauty_zalloc
FREE="-ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns -fno-strict-aliasing"
LINK="-static -nostdlib -no-pie -Wl,--build-id=none -Wl,-z,noexecstack"
cmds=()
run() { cmds+=("$*"); (cd "$out/obj" && "$@"); }
for u in nauty nautil schreier naurng; do
  run $CC $CFLAGS -c $WS $ALLOC -I"$S/nauty-2.9.3" "$S/nauty-2.9.3/$u.c" -o $u.o
done
for u in naugraph nausparse; do   # track 1's optimized units
  run $CC $CFLAGS -c $WS $ALLOC -I"$S/nauty-2.9.3" -I"$S/harness" "$S/opt/$u.c" -o $u.o
done
for u in dense_main sparse_main; do
  run $CC $CFLAGS -c $WS $ALLOC -I"$S/nauty-2.9.3" -I"$S/harness" "$S/harness/$u.c" -o $u.o
done
for u in zalloc nv_io io_stdio; do  # as track 4 compiles zalloc.c
  run $CC $CFLAGS -c $WS -I"$S/harness" "$S/harness/$u.c" -o $u.o
done
run $CC -O4 -mpopcnt $FREE -c "$out/src/freestanding_blk.c" -o freestanding.o
run $CC -c "$out/src/start.S" -o start.o
H="start.o freestanding.o zalloc.o nv_io.o io_stdio.o nauty.o nautil.o schreier.o naurng.o"
run $CC $LINK -o ../dense $H dense_main.o naugraph.o
run $CC $LINK -o ../sparse $H sparse_main.o nausparse.o
python3 - "$out" "$commit" "${cmds[@]}" <<'PY'
import hashlib, json, subprocess, sys
from pathlib import Path
out, commit, *cmds = sys.argv[1:]; out = Path(out)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
json.dump({"track1_commit": commit, "extra_cflags": __import__("os").environ.get("EXTRA_CFLAGS", ""),
  "gcc": subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0],
  "commands": [c.replace(str(out), "$OUT") for c in cmds],
  "sources_sha256": {str(p.relative_to(out / "src")): sha(p) for p in sorted((out / "src").rglob("*")) if p.is_file()},
  "elf_sha256": {v: sha(out / v) for v in ("dense", "sparse")}},
  open(out / "build.json", "w"), indent=1)
print(json.load(open(out / "build.json"))["elf_sha256"])
PY
