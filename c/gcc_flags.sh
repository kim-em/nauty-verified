# gcc configuration of track 1's gcc-runtime build (scripts/build_gcc.py).
#
# gcc compiles the preprocessed text that CompCert4Lean's frontend parsed
# (see scripts/build_gcc.py). These flags make gcc's semantics at least as
# defined as CompCert's C semantics, wherever ISO C leaves behaviour
# undefined but CompCert defines it:
#
# -fwrapv                 signed integer arithmetic wraps, as in CompCert (Int.add, Int.mul, ...).
# -fwrapv-pointer         pointer arithmetic wraps; CompCert defines any offset arithmetic and
#                         checks bounds only when memory is accessed.
# -fno-strict-aliasing    CompCert's memory is untyped bytes: an object may be read
#                         through an lvalue of another type.
# Not used: -fno-delete-null-pointer-checks. gcc deletes a null check only after a
# dereference that would be undefined if the pointer were null, and dereferencing a null
# pointer is undefined in CompCert's semantics too (a load or store at Vint 0 is stuck), so a
# behaviour of the program never reaches it. It cost 1.0% cycles on sparse (0.0% dense).
# -ffp-contract=off       no fused multiply-add: CompCert rounds every operation.
#
# The remaining flags are optimisation flags: track 4's (nauty's recommended)
# -O4 (same as -O3 in gcc) -mpopcnt, plus -funroll-loops (track 1 only, approved by the
# coordinator: 1.037x sparse cycles, dense even). Like -O4, it is covered by trusting gcc
# at these flags; it does not change the semantic flags above.
GCC=${GCC:-gcc}
GCC_SEMANTIC_FLAGS="-fwrapv -fwrapv-pointer -fno-strict-aliasing -ffp-contract=off"
GCC_OPT_FLAGS="-O4 -mpopcnt -funroll-loops"
GCC_FLAGS="$GCC_OPT_FLAGS $GCC_SEMANTIC_FLAGS"
# The trusted shim is ordinary C, compiled from its source.
GCC_SHIM_FLAGS="-O2"
# The static variant (milestone G1). The same objects are linked a second time, with
# the freestanding runtime (c/harness/start.S, c/harness/nv_rt.c) in place of glibc and
# io_stdio.c: no libc, libgcc, dynamic loader or start files. The runtime is compiled
# so that gcc does not turn its loops into calls to memset or memcpy (itself) and
# emits no stack-protector reads of TLS (the static ELF has no TLS).
GCC_RT_FLAGS="-O2 -ffreestanding -fno-builtin -fno-tree-loop-distribute-patterns -fno-strict-aliasing -fno-stack-protector"
GCC_STATIC_LINK="-static -nostdlib -no-pie -Wl,--build-id=none -Wl,-z,noexecstack"
