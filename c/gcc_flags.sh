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
# -fno-delete-null-pointer-checks
#                         not needed for soundness (CompCert also makes a null dereference
#                         undefined), kept as a margin.
# -ffp-contract=off       no fused multiply-add: CompCert rounds every operation.
#
# The remaining flags are track 4's (nauty's recommended) optimisation flags:
# -O4 (same as -O3 in gcc) -mpopcnt.
GCC=${GCC:-gcc}
GCC_SEMANTIC_FLAGS="-fwrapv -fwrapv-pointer -fno-strict-aliasing -fno-delete-null-pointer-checks -ffp-contract=off"
GCC_OPT_FLAGS="-O4 -mpopcnt"
GCC_FLAGS="$GCC_OPT_FLAGS $GCC_SEMANTIC_FLAGS"
# The trusted shim is ordinary C, compiled from its source.
GCC_SHIM_FLAGS="-O2"
