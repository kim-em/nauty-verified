#!/usr/bin/env bash
# Test scaffolding for NautyVerified/Proofs/Sparse/RefineSg/Model.lean: checks
# RefineSg.onBytes against real calls of refine_sg_pure.
#
# Builds the sparse program with gcc from a scratch copy of c/opt/nausparse.c in which
# refine_sg calls refine_sg_pure through the tracer sg_trace.inc (sg_trace.py), runs it on
# the given inputs (sparse_main's format), and checks every dumped call with the compiled
# Lean checker SgModelCheck.lean: decode, Dom, run, encode, compared byte for byte with
# the after-state and the returned longcode.
#
# usage: sg_model_test.sh WORK_DIR INPUT...
# env: NV_CFLAGS (e.g. -DNV_FIRST=...), NV_NOBUILD=1 (reuse WORK_DIR's build), NV_TIMEOUT.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
work=$(realpath -m "$1"); shift
mkdir -p "$work/obj" "$work/traces"
. "$root/c/flags.sh"
if [ -z "${NV_NOBUILD:-}" ]; then
python3 "$here/sg_trace.py" "$work/nausparse.c" > "$work/cov.txt"
cc=${CC:-cc}
for f in $NAUTY_SPARSE_SOURCES sparse_main; do
  src="$root/c/nauty-2.9.3/$f.c"; [ -f "$src" ] || src="$root/c/harness/$f.c"
  [ "$f" = nausparse ] && src="$work/nausparse.c"
  # shellcheck disable=SC2086
  $cc -O1 -w $NAUTY_FLAGS $NAUTY_ALLOC_FLAG ${NV_CFLAGS:-} -I "$root/c/nauty-2.9.3" -I "$root/c/harness" \
    -c "$src" -o "$work/obj/$f.o"
done
$cc -O2 -w -c "$root/c/harness/zalloc.c" -o "$work/obj/zalloc.o"
$cc -O2 -w -I "$root/c/harness" -c "$root/c/harness/io_stdio.c" -o "$work/obj/io_stdio.o"
$cc -o "$work/sparse" "$work/obj"/{nauty,nautil,nausparse,schreier,naurng,sparse_main,zalloc,io_stdio}.o
# The checker: Model.lean has no imports, so both compile standalone.
if [ ! -x "$work/check" ] || [ "$root/NautyVerified/Proofs/Sparse/RefineSg/Model.lean" -nt "$work/check" ] ||
   [ "$here/SgModelCheck.lean" -nt "$work/check" ]; then
  (cd "$root" && lake env lean --root=. -o "$work/obj/Model.olean" -c "$work/obj/Model.c" \
     NautyVerified/Proofs/Sparse/RefineSg/Model.lean)
  mkdir -p "$work/lp/NautyVerified/Proofs/Sparse/RefineSg"
  cp "$work/obj/Model.olean" "$work/lp/NautyVerified/Proofs/Sparse/RefineSg/Model.olean"
  (cd "$root" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean -c "$0/obj/Check.c" "$1"' \
     "$work" "$here/SgModelCheck.lean")
  (cd "$root" && lake env leanc -O2 -o "$work/check" "$work/obj/Model.c" "$work/obj/Check.c")
fi
fi
status=0
for g in "$@"; do
  name=$(basename "$g")
  NV_TRACE="$work/traces/$name.trace" timeout "${NV_TIMEOUT:-1200}" "$work/sparse" < "$g" > "$work/traces/$name.out"
  if "$work/check" "$work/traces/$name.trace" > "$work/traces/$name.check"; then
    echo "ok   $name $(tail -n 1 "$work/traces/$name.check")"
  else
    echo "FAIL $name $(tail -n 1 "$work/traces/$name.check")"; status=1
  fi
done
exit $status
