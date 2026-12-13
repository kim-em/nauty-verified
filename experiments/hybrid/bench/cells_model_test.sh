#!/usr/bin/env bash
# Test scaffolding for NautyVerified/Proofs/RefineCells/Model.lean: checks
# RefineCells.onBytes against real calls of refine_cells.
#
# Builds the dense program with gcc from a scratch copy of c/opt/naugraph.c in which refine
# calls refine_cells through the tracer cells_trace.inc (cells_trace.py), runs it on the
# given inputs (dense_main's format), and checks every dumped call with the compiled Lean
# checker CellsModelCheck.lean: decode, Dom, run, encode, compared byte for byte with the
# after-state of all eleven regions and the returned longcode.
#
# usage: cells_model_test.sh WORK_DIR INPUT...
# env: NV_CFLAGS (e.g. -DNV_FIRST=...), NV_NOBUILD=1 (reuse WORK_DIR's build), NV_TIMEOUT.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
work=$(realpath -m "$1"); shift
mkdir -p "$work/obj" "$work/traces"
. "$root/c/flags.sh"
if [ -z "${NV_NOBUILD:-}" ]; then
python3 "$here/cells_trace.py" "$work/naugraph.c" > "$work/cov.txt"
cc=${CC:-cc}
for f in $NAUTY_SOURCES dense_main nv_io; do
  src="$root/c/nauty-2.9.3/$f.c"; [ -f "$src" ] || src="$root/c/harness/$f.c"
  [ "$f" = naugraph ] && src="$work/naugraph.c"
  # shellcheck disable=SC2086
  $cc -O1 -w $NAUTY_FLAGS $NAUTY_ALLOC_FLAG ${NV_CFLAGS:-} -I "$root/c/nauty-2.9.3" -I "$root/c/harness" \
    -c "$src" -o "$work/obj/$f.o"
done
$cc -O2 -w -c "$root/c/harness/zalloc.c" -o "$work/obj/zalloc.o"
$cc -O2 -w -I "$root/c/harness" -c "$root/c/harness/io_stdio.c" -o "$work/obj/io_stdio.o"
$cc -o "$work/dense" "$work/obj"/{nauty,nautil,naugraph,schreier,naurng,dense_main,nv_io,zalloc,io_stdio}.o
# The checker: the model imports nothing else, so it compiles standalone.
cm="$root/NautyVerified/Proofs/RefineCells/Model.lean"
if [ ! -x "$work/check" ] || [ "$cm" -nt "$work/check" ] || [ "$here/CellsModelCheck.lean" -nt "$work/check" ]; then
  mkdir -p "$work/lp/NautyVerified/Proofs/RefineCells"
  (cd "$root" && lake env lean --root=. -o "$work/lp/NautyVerified/Proofs/RefineCells/Model.olean" \
     -c "$work/obj/CModel.c" "$cm")
  (cd "$root" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean -c "$0/obj/Check.c" "$1"' \
     "$work" "$here/CellsModelCheck.lean")
  (cd "$root" && lake env leanc -O2 -o "$work/check" "$work/obj/CModel.c" "$work/obj/Check.c")
fi
fi
status=0
for g in "$@"; do
  name=$(basename "$g")
  NV_TRACE="$work/traces/$name.trace" timeout "${NV_TIMEOUT:-1200}" "$work/dense" < "$g" > "$work/traces/$name.out"
  if "$work/check" "$work/traces/$name.trace" > "$work/traces/$name.check"; then
    echo "ok   $name $(tail -n 1 "$work/traces/$name.check")"
  else
    echo "FAIL $name $(tail -n 1 "$work/traces/$name.check")"; status=1
  fi
done
exit $status
