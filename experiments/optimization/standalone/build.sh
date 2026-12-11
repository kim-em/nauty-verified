#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
out=${1:-"$root/.lake/guard-work/standalone-dense"}
mkdir -p -- "$(dirname -- "$out")"
. "$root/c/flags.sh"

# Only the harness and adapter redirect malloc to the zero-filling allocator.
objdir=$(mktemp -d)
trap 'rm -rf -- "$objdir"' EXIT
for source in "$root/c/harness/dense_main.c" "$here/densenauty.c"; do
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Wno-unused-parameter \
        $NAUTY_FLAGS $NAUTY_ALLOC_FLAG -I"$root/c/nauty-2.9.3" \
        -c "$source" -o "$objdir/$(basename -- "${source%.c}").o"
done

"${CC:-cc}" -DKRAKEN_OPS -O2 "$objdir/dense_main.o" "$objdir/densenauty.o" \
    "$root/c/harness/zalloc.c" "$root/c/harness/io_stdio.c" \
    "$here/policy.S" "$here/search.S" "$here/partition.S" "$here/refine.S" \
    "$here/../isautom.S" -o "$out"
