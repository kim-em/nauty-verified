#!/usr/bin/env bash
# Test scaffolding for NautyVerified/Proofs/IsautomCore/Model.lean: checks
# IsautomCore.onBytes against real calls of isautom_core.
#
# Builds the dense program with gcc from a scratch copy of c/opt/naugraph.c in which isautom
# calls isautom_core through the tracer ia_trace.inc (ia_trace.py), runs it on the given
# inputs (dense_main's format), and checks every dumped call with the compiled Lean checker
# IaModelCheck.lean: decode, Dom, run, encode, compared byte for byte with the after-state and
# the returned value.
#
# usage: ia_model_test.sh WORK_DIR INPUT...
# env: NV_CFLAGS (e.g. -DNV_FIRST=...), NV_NOBUILD=1 (reuse WORK_DIR's build), NV_TIMEOUT.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
work=$(realpath -m "$1"); shift
mkdir -p "$work/obj" "$work/traces"
. "$root/c/flags.sh"
if [ -z "${NV_NOBUILD:-}" ]; then
python3 "$here/ia_trace.py" "$work/naugraph.c" > "$work/cov.txt"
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
# The checker: the models import only each other, so all compile standalone.
cm="$root/NautyVerified/Proofs/RefineCells/Model.lean"; zm="$root/NautyVerified/Proofs/Isautom/Clz.lean"
im="$root/NautyVerified/Proofs/IsautomCore/Model.lean"
if [ ! -x "$work/check" ] || [ "$im" -nt "$work/check" ] || [ "$cm" -nt "$work/check" ] ||
   [ "$zm" -nt "$work/check" ] || [ "$here/IaModelCheck.lean" -nt "$work/check" ]; then
  d="$work/lp/NautyVerified/Proofs"
  mkdir -p "$d/RefineCells" "$d/Isautom" "$d/IsautomCore"
  (cd "$root" && lake env lean --root=. -o "$d/RefineCells/Model.olean" -c "$work/obj/CModel.c" "$cm")
  (cd "$root" && lake env lean --root=. -o "$d/Isautom/Clz.olean" -c "$work/obj/Clz.c" "$zm")
  (cd "$root" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean --root=. -o "$0/lp/NautyVerified/Proofs/IsautomCore/Model.olean" -c "$0/obj/IModel.c" "$1"' \
     "$work" "$im")
  (cd "$root" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean -c "$0/obj/Check.c" "$1"' \
     "$work" "$here/IaModelCheck.lean")
  (cd "$root" && lake env leanc -O2 -o "$work/check" "$work/obj/CModel.c" "$work/obj/Clz.c" "$work/obj/IModel.c" "$work/obj/Check.c")
fi
fi
status=0
for g in "$@"; do
  name=$(basename "$g")
  NV_TRACE="$work/traces/$name.trace" timeout "${NV_TIMEOUT:-1200}" "$work/dense" < "$g" > "$work/traces/$name.out"
  # isautom runs only when a leaf is compared with the first one: some inputs never call it,
  # and the tracer then writes no file.
  if [ ! -f "$work/traces/$name.trace" ]; then echo "ok   $name no calls"; continue; fi
  if "$work/check" "$work/traces/$name.trace" > "$work/traces/$name.check"; then
    echo "ok   $name $(tail -n 1 "$work/traces/$name.check")"
  else
    echo "FAIL $name $(tail -n 1 "$work/traces/$name.check")"; status=1
  fi
done
exit $status
