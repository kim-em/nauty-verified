#!/usr/bin/env bash
# Build both linked dense harnesses for disassembly and replay.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
. "$root/c/flags.sh"
out=${1:?usage: build.sh OUTPUT_DIRECTORY}
for opt in O2 Os; do
    extra=()
    if [[ $opt = Os ]]; then extra=(-fno-omit-frame-pointer); fi
    dir="$out/$opt"
    mkdir -p "$dir"
    for unit in $NAUTY_SOURCES dense_main; do
        source="$root/c/nauty-2.9.3/$unit.c"
        if [[ $unit = dense_main ]]; then source="$root/c/harness/$unit.c"; fi
        rename=()
        if [[ $unit = nautil ]]; then rename=(-Dnextelement=nauty_c_nextelement); fi
        clang -"$opt" "${extra[@]}" -fno-pie $NAUTY_FLAGS $NAUTY_ALLOC_FLAG "${rename[@]}" \
            -I "$root/c/nauty-2.9.3" -c "$source" -o "$dir/$unit.o"
    done
    for unit in zalloc io_stdio; do
        clang -"$opt" -fno-pie -c "$root/c/harness/$unit.c" -o "$dir/$unit.o"
    done
    clang -c "$here/nextelement.S" -o "$dir/leaf.o"
    clang -no-pie -o "$dir/dense" "$dir"/{nauty,nautil,naugraph,schreier,naurng,dense_main,zalloc,io_stdio,leaf}.o
done
