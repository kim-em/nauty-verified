#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
cd "$root"
out="$root/.lake/threeway"
lake build nvDenseBench
"$root/experiments/kraken/build.sh" "$out"
. c/flags.sh
# Keep every object except nautil and the new leaf identical across entrants.
for opt in O2 Os; do
    dir="$out/$opt"
    extra=()
    if [[ $opt = Os ]]; then extra=(-fno-omit-frame-pointer); fi
    clang -"$opt" "${extra[@]}" -fno-pie $NAUTY_FLAGS -I c/nauty-2.9.3 -I c/harness \
        -c "$here/timer.c" -o "$dir/timer.o"
    common=("$dir"/{nauty,naugraph,schreier,naurng,dense_main,zalloc,io_stdio,timer}.o)
    clang -no-pie -Wl,--wrap=densenauty -o "$dir/dense" "${common[@]}" "$dir"/{nautil,leaf}.o
    if [[ $opt = O2 ]]; then
        clang -O2 -fno-pie $NAUTY_FLAGS $NAUTY_ALLOC_FLAG -I c/nauty-2.9.3 \
            -c c/nauty-2.9.3/nautil.c -o "$dir/original.o"
        clang -no-pie -Wl,--wrap=densenauty -o "$dir/baseline" "${common[@]}" "$dir/original.o"
    fi
done
