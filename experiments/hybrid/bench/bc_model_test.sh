#!/usr/bin/env bash
# Test scaffolding for NautyVerified/Proofs/BestcellCore/Model.lean: checks
# BestcellCore.onBytes against real calls of bestcell_core.
#
# Builds the dense program with gcc from a scratch copy of c/opt/naugraph.c in which bestcell
# calls bestcell_core through the tracer bc_trace.inc (bc_trace.py), runs it on the given
# inputs (dense_main's format), and checks every dumped call with the compiled Lean checker
# BcModelCheck.lean: decode, Dom, run, encode, compared byte for byte with the after-state and
# the returned value.
#
# usage: bc_model_test.sh WORK_DIR INPUT...
# env: NV_CFLAGS (e.g. -DNV_FIRST=...), NV_NOBUILD=1 (reuse WORK_DIR's build), NV_TIMEOUT.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
work=$(realpath -m "$1"); shift
mkdir -p "$work/obj" "$work/traces"
. "$root/c/flags.sh"
if [ -z "${NV_NOBUILD:-}" ]; then
python3 "$here/bc_trace.py" "$work/naugraph.c" > "$work/cov.txt"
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
# The checker: the two models import nothing else, so all compile standalone.
cm="$root/NautyVerified/Proofs/RefineCells/Model.lean"; bm="$root/NautyVerified/Proofs/BestcellCore/Model.lean"
if [ ! -x "$work/check" ] || [ "$bm" -nt "$work/check" ] || [ "$cm" -nt "$work/check" ] ||
   [ "$here/BcModelCheck.lean" -nt "$work/check" ]; then
  mkdir -p "$work/lp/NautyVerified/Proofs/RefineCells" "$work/lp/NautyVerified/Proofs/BestcellCore"
  (cd "$root" && lake env lean --root=. -o "$work/lp/NautyVerified/Proofs/RefineCells/Model.olean" \
     -c "$work/obj/CModel.c" "$cm")
  (cd "$root" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean --root=. -o "$0/lp/NautyVerified/Proofs/BestcellCore/Model.olean" -c "$0/obj/BModel.c" "$1"' \
     "$work" "$bm")
  (cd "$root" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean -c "$0/obj/Check.c" "$1"' \
     "$work" "$here/BcModelCheck.lean")
  (cd "$root" && lake env leanc -O2 -o "$work/check" "$work/obj/CModel.c" "$work/obj/BModel.c" "$work/obj/Check.c")
fi
fi
status=0
for g in "$@"; do
  name=$(basename "$g")
  NV_TRACE="$work/traces/$name.trace" timeout "${NV_TIMEOUT:-1200}" "$work/dense" < "$g" > "$work/traces/$name.out"
  # bestcell runs only on a partition with a nonsingleton cell after refinement: some inputs
  # never call it, and the tracer then writes no file.
  if [ ! -f "$work/traces/$name.trace" ]; then echo "ok   $name no calls"; continue; fi
  if "$work/check" "$work/traces/$name.trace" > "$work/traces/$name.check"; then
    echo "ok   $name $(tail -n 1 "$work/traces/$name.check")"
  else
    echo "FAIL $name $(tail -n 1 "$work/traces/$name.check")"; status=1
  fi
done
exit $status
