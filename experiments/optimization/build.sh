#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
cd "$root"
"$root/experiments/threeway/build.sh"
. c/flags.sh
out=.lake/optimization
mkdir -p "$out"
src=c/nauty-2.9.3
obj=.lake/threeway/O2
# Only naugraph.c changes for the C trial. All other objects are shared.
flags=(-O2 -fno-pie $NAUTY_FLAGS $NAUTY_ALLOC_FLAG -I "$src")
python3 "$here/c_source.py" "$src/naugraph.c" "$out/naugraph.c"
clang "${flags[@]}" -c "$out/naugraph.c" -o "$out/naugraph.o"
python3 - "$out/naugraph.c" "$out/without-isautom.c" <<'PY'
from pathlib import Path
import sys
src, dest = map(Path, sys.argv[1:])
s = src.read_text()
start = s.index("boolean\nisautom(")
end = s.index("\n}", start) + 2
dest.write_text(s[:start] + s[end:])
PY
clang "${flags[@]}" -c "$out/without-isautom.c" -o "$out/rewrite.o"
nm -u "$out/rewrite.o" | grep -w isautom >/dev/null
clang -c "$here/isautom.S" -o "$out/isautom.o"
clang -DKRAKEN_OPS -c "$here/isautom.S" -o "$out/kraken-isautom.o"
common=("$obj"/{nauty,schreier,naurng,dense_main,zalloc,io_stdio,timer}.o)
link=(clang -no-pie -Wl,--wrap=densenauty)
"${link[@]}" -o "$out/c" "${common[@]}" "$out/naugraph.o" "$obj/original.o"
"${link[@]}" -o "$out/hybrid" "${common[@]}" "$out/naugraph.o" "$obj"/{nautil,leaf}.o
"${link[@]}" -o "$out/asm-kernel" "${common[@]}" "$out"/{rewrite,isautom}.o "$obj"/{nautil,leaf}.o
"${link[@]}" -o "$out/kraken-kernel" "${common[@]}" "$out"/{rewrite,kraken-isautom}.o "$obj"/{nautil,leaf}.o
clang $NAUTY_FLAGS -I "$src" "$here/offsets.c" -o "$out/offsets"
"$out/offsets" > "$out/stats-offsets.h"
clang -I "$out" -c "$here/discrete.S" -o "$out/discrete.o"
# The fixed harness stores this pointer in options. The assembly search has no dispatch table.
"${link[@]}" -Wl,--defsym=dispatch_graph=0 -o "$out/discrete" "$obj"/{dense_main,zalloc,io_stdio,timer}.o "$out/discrete.o"
clang -DKRAKEN_OPS -I "$out" -c "$here/discrete.S" -o "$out/discrete-kraken.o"
"${link[@]}" -Wl,--defsym=dispatch_graph=0 -o "$out/discrete-kraken" "$obj"/{dense_main,zalloc,io_stdio,timer}.o "$out/discrete-kraken.o"
# Deployment-oriented comparison with the same zero-filling allocator, harness,
# and timer; allow the vendored code to select the host's bit instructions.
tuned="$out/tuned-objects"
mkdir -p "$tuned"
for unit in $NAUTY_SOURCES; do
    clang -O3 -march=native -fno-pie -DWORDSIZE=64 $NAUTY_ALLOC_FLAG -I "$src" \
        -c "$src/$unit.c" -o "$tuned/$unit.o"
done
"${link[@]}" -o "$out/tuned" "$tuned"/*.o "$obj"/{dense_main,zalloc,io_stdio,timer}.o
