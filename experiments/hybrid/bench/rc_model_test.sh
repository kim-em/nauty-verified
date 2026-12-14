#!/usr/bin/env bash
# Test scaffolding for NautyVerified/Proofs/RefineCore/Model.lean: checks RefineCore.onBytes
# against real calls of refine's body (refine_core's part).
#
# Builds the dense program with gcc from a scratch copy of c/opt/naugraph.c in which refine's
# body is bracketed by the tracer rc_trace.inc (rc_trace.py), runs it on the given inputs
# (dense_main's format, or tests/fixtures *.json graphs, converted by scripts/graph_input.py),
# and checks every dumped call with the compiled Lean checker RcModelCheck.lean: decode, Dom,
# run, encode, compared byte for byte with the after-state and the returned code.
#
# usage: rc_model_test.sh WORK_DIR INPUT...
# env: NV_CFLAGS (e.g. -DNV_FIRST=...), NV_NOBUILD=1 (reuse WORK_DIR's build), NV_TIMEOUT,
#      NV_LAKE_ROOT (a worktree with a built .lake whose `lake env` to use; default this one).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
lroot=${NV_LAKE_ROOT:-$root}
work=$(realpath -m "$1"); shift
mkdir -p "$work/obj" "$work/traces" "$work/inputs"
. "$root/c/flags.sh"
if [ -z "${NV_NOBUILD:-}" ]; then
python3 "$here/rc_trace.py" "$work/naugraph.c" > "$work/cov.txt"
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
# The checker: the three models import nothing else, so all compile standalone.
cm="$root/NautyVerified/Proofs/RefineCells/Model.lean"; tm="$root/NautyVerified/Proofs/RefineTrivial/Model.lean"
rm_="$root/NautyVerified/Proofs/RefineCore/Model.lean"
if [ ! -x "$work/check" ] || [ "$rm_" -nt "$work/check" ] || [ "$here/RcModelCheck.lean" -nt "$work/check" ]; then
  lp="$work/lp/NautyVerified/Proofs"
  mkdir -p "$lp/RefineCells" "$lp/RefineTrivial" "$lp/RefineCore"
  (cd "$lroot" && lake env lean --root="$root" -o "$lp/RefineCells/Model.olean" -c "$work/obj/CModel.c" "$cm")
  (cd "$lroot" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean --root="$2" -o "$0/lp/NautyVerified/Proofs/RefineTrivial/Model.olean" -c "$0/obj/TModel.c" "$1"' \
     "$work" "$tm" "$root")
  (cd "$lroot" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean --root="$2" -o "$0/lp/NautyVerified/Proofs/RefineCore/Model.olean" -c "$0/obj/RModel.c" "$1"' \
     "$work" "$rm_" "$root")
  (cd "$lroot" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean --root="$(dirname "$1")" -c "$0/obj/Check.c" "$1"' \
     "$work" "$here/RcModelCheck.lean")
  (cd "$lroot" && lake env leanc -O2 -o "$work/check" "$work/obj/CModel.c" "$work/obj/TModel.c" \
     "$work/obj/RModel.c" "$work/obj/Check.c")
fi
fi
status=0
for g in "$@"; do
  name=$(basename "$g")
  in="$g"
  case "$g" in
    *.json) in="$work/inputs/$name.in"; python3 "$root/scripts/graph_input.py" "$g" > "$in" ;;
  esac
  NV_TRACE="$work/traces/$name.trace" timeout "${NV_TIMEOUT:-1200}" "$work/dense" < "$in" > "$work/traces/$name.out"
  # refine (m > 1) runs only for n > 64: other inputs never call it, and the tracer then
  # writes no file.
  if [ ! -f "$work/traces/$name.trace" ]; then echo "ok   $name no calls"; continue; fi
  if timeout "${NV_TIMEOUT:-1200}" "$work/check" "$work/traces/$name.trace" > "$work/traces/$name.check"; then
    echo "ok   $name $(tail -n 1 "$work/traces/$name.check")"
  else
    echo "FAIL $name $(tail -n 1 "$work/traces/$name.check")"; status=1
  fi
done
exit $status
