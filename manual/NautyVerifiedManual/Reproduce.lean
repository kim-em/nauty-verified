import VersoManual

open Verso.Genre Manual

set_option pp.rawOnError true
-- The manual is rendered only as HTML, whose code blocks fit 80 columns.
set_option verso.code.warnLineLength 80

#doc (Manual) "Reproducing the results" =>
%%%
tag := "reproduce"
file := "reproduce"
%%%

The [repository](https://github.com/kim-em/nauty-verified) builds with Lake.

```
lake build                # the Lean development
scripts/check_trust.sh    # only the three standard axioms
scripts/run_native.sh     # native harnesses against the fixtures
scripts/run_interp.sh     # the pinned Clight, interpreted, against the fixtures
scripts/run_expected.sh   # HexGraphIso's sparse search against the fixtures
```

The headline theorems are in these files:

* [`Statement/Final.lean`](https://github.com/kim-em/nauty-verified/blob/main/NautyVerified/Statement/Final.lean)
  and [`Statement/SparseFinal.lean`](https://github.com/kim-em/nauty-verified/blob/main/NautyVerified/Statement/SparseFinal.lean)
  contain the end-to-end refinement theorems;
* [`Statement/Isomorphism.lean`](https://github.com/kim-em/nauty-verified/blob/main/NautyVerified/Statement/Isomorphism.lean)
  shows that the compiled binary decides isomorphism;
* [`Statement/Dense.lean`](https://github.com/kim-em/nauty-verified/blob/main/NautyVerified/Statement/Dense.lean)
  and [`Statement/SparseCorollaries.lean`](https://github.com/kim-em/nauty-verified/blob/main/NautyVerified/Statement/SparseCorollaries.lean)
  explain what the output means;
* [`Build/DenseBackendRun.lean`](https://github.com/kim-em/nauty-verified/blob/main/NautyVerified/Build/DenseBackendRun.lean)
  and [`Build/SparseBackendRun.lean`](https://github.com/kim-em/nauty-verified/blob/main/NautyVerified/Build/SparseBackendRun.lean)
  contain the compiler runs.

To regenerate the `Csyntax` exports and build a native executable from the
verified assembly, you need a prepared CompCert checkout and OCaml:

```
scripts/export_csyntax.sh COMPCERT4LEAN_CHECKOUT COMPCERT_CHECKOUT
scripts/build_binary.sh COMPCERT4LEAN_CHECKOUT COMPCERT_CHECKOUT \
  OUT_DIR [--sparse] --check
```

This manual is built with [Verso](https://github.com/leanprover/verso):

```
lake build NautyVerifiedManual NautyVerifiedManual.Theme
lake env lean --run manual/Main.lean --output _out   # site in _out/html-multi
```

The original development is described in the
[plan](https://github.com/kim-em/nauty-verified/blob/main/docs/PLAN.md) and
the [feasibility study](https://github.com/kim-em/nauty-verified/blob/main/docs/feasibility-2026-11.md).
The original work is licensed under Apache 2.0. The end-to-end theorems depend
on CompCert4Lean's compiler passes, which are under the INRIA Non-Commercial
License Agreement.
