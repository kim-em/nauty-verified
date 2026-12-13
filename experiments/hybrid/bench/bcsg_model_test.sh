#!/usr/bin/env bash
# Test scaffolding for NautyVerified/Proofs/Sparse/BestcellSgCore/Model.lean: checks
# BestcellSgCore.onBytes against real calls of bestcell_sg_core.
#
# Builds the sparse program with gcc from a scratch copy of c/opt/nausparse.c split by
# bcsg_split.py, in which bestcell_sg calls the C bestcell_sg_core (-DBCSG_C) through the
# tracer bcsg_trace.inc (bcsg_trace.py), runs it on the given inputs (sparse_main's format),
# and checks every dumped call with the compiled Lean checker BcsgModelCheck.lean: decode,
# Dom, run, encode, compared byte for byte with the after-state and the returned value.
#
# usage: bcsg_model_test.sh WORK_DIR INPUT...   (sparse_main inputs, or tests/fixtures *.json graphs,
#   converted with sorted rows)
# env: NV_CFLAGS (e.g. -DNV_FIRST=...), NV_NOBUILD=1 (reuse WORK_DIR's build), NV_TIMEOUT.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../.." && pwd)
work=$(realpath -m "$1"); shift
mkdir -p "$work/obj" "$work/traces"
. "$root/c/flags.sh"
if [ -z "${NV_NOBUILD:-}" ]; then
python3 "$here/bcsg_trace.py" "$work/nausparse.c" > "$work/cov.txt"
cc=${CC:-cc}
for f in $NAUTY_SPARSE_SOURCES sparse_main nv_io; do
  src="$root/c/nauty-2.9.3/$f.c"; [ -f "$src" ] || src="$root/c/harness/$f.c"
  [ "$f" = nausparse ] && src="$work/nausparse.c"
  # shellcheck disable=SC2086
  $cc -O1 -w $NAUTY_FLAGS $NAUTY_ALLOC_FLAG -DBCSG_C ${NV_CFLAGS:-} -I "$root/c/nauty-2.9.3" \
    -I "$root/c/harness" -c "$src" -o "$work/obj/$f.o"
done
$cc -O2 -w -c "$root/c/harness/zalloc.c" -o "$work/obj/zalloc.o"
$cc -O2 -w -I "$root/c/harness" -c "$root/c/harness/io_stdio.c" -o "$work/obj/io_stdio.o"
$cc -o "$work/sparse" "$work/obj"/{nauty,nautil,nausparse,schreier,naurng,sparse_main,nv_io,zalloc,io_stdio}.o
# The checker: the two models import nothing else, so all compile standalone.
rm="$root/NautyVerified/Proofs/Sparse/RefineSg/Model.lean"
bm="$root/NautyVerified/Proofs/Sparse/BestcellSgCore/Model.lean"
if [ ! -x "$work/check" ] || [ "$bm" -nt "$work/check" ] || [ "$rm" -nt "$work/check" ] ||
   [ "$here/BcsgModelCheck.lean" -nt "$work/check" ]; then
  mkdir -p "$work/lp/NautyVerified/Proofs/Sparse/RefineSg" "$work/lp/NautyVerified/Proofs/Sparse/BestcellSgCore"
  (cd "$root" && lake env lean --root=. -o "$work/lp/NautyVerified/Proofs/Sparse/RefineSg/Model.olean" \
     -c "$work/obj/RModel.c" "$rm")
  (cd "$root" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean --root=. -o "$0/lp/NautyVerified/Proofs/Sparse/BestcellSgCore/Model.olean" -c "$0/obj/BModel.c" "$1"' \
     "$work" "$bm")
  (cd "$root" && lake env sh -c 'LEAN_PATH="$0/lp:$LEAN_PATH" lean -c "$0/obj/Check.c" "$1"' \
     "$work" "$here/BcsgModelCheck.lean")
  (cd "$root" && lake env leanc -O2 -o "$work/check" "$work/obj/RModel.c" "$work/obj/BModel.c" "$work/obj/Check.c")
fi
fi
status=0
for g in "$@"; do
  name=$(basename "$g")
  if [ "${g%.json}" != "$g" ]; then
    python3 -c 'import json, sys
d = json.load(open(sys.argv[1])); n = d["n"]; adj = [[] for _ in range(n)]
for a, b in d["edges"]:
    adj[a].append(b); adj[b].append(a)
print(n); print(*d["colors"]); print(*[len(r) for r in adj]); print(*[x for r in adj for x in sorted(r)])' \
      "$g" > "$work/traces/$name.in"
    g="$work/traces/$name.in"
  fi
  NV_TRACE="$work/traces/$name.trace" timeout "${NV_TIMEOUT:-1200}" "$work/sparse" < "$g" > "$work/traces/$name.out"
  # bestcell_sg runs only on a partition with a nonsingleton cell after refinement: some
  # inputs never call it, and the tracer then writes no file.
  if [ ! -f "$work/traces/$name.trace" ]; then echo "ok   $name no calls"; continue; fi
  if "$work/check" "$work/traces/$name.trace" > "$work/traces/$name.check"; then
    echo "ok   $name $(tail -n 1 "$work/traces/$name.check")"
  else
    echo "FAIL $name $(tail -n 1 "$work/traces/$name.check")"; status=1
  fi
  rm -f "$work/traces/$name.trace"
done
exit $status
