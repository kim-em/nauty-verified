import NautyVerified.Statement.DenseOf
import NautyVerified.Statement.SparseOf
import NautyVerified.Proofs.Top.Nauty
import NautyVerified.Proofs.SparseHarness.Main

/-!
# The end-to-end theorems at the source level

The theorems in `Final.lean` and `SparseFinal.lean` are about the x86-64 program that
CompCert4Lean compiles from the linked `Csyntax` programs `Source.dense.program` and
`Source.sparse.program`. These are their counterparts before the compiler. They make no
mention of any compiler pass after `SimplLocals`.

The program is the Clight that CompCert4Lean's own front-end passes produce from the
linked `Csyntax` program:
* `SimplExpr.transl_program`, which pulls side effects out of expressions;
* then `SimplLocals.transf_program`, under any configuration with debug information off,
  which turns locals whose address is never taken into temporaries.

The semantics is Clight's `semantics2`, with the shim's calls modelled by `xi`
(`Statement/IOModel.lean`).

For every valid encoding `ins` of a graph `G` within the harness bounds, every behaviour
of that program that is consistent with `ins` terminates with 0 and writes
`render (expected G)` (`render (expectedSparse G)` for the sparse program). Every such
behaviour calls the shim only as the shim accepts (`SysOK`). And for every input text of
`ins` and every chunking of it, the program has such a behaviour (non-vacuity).
`Consistent`, `writes`, `InputText`, `Chunks` and `SysOK` are those of the binary
theorems (`Statement/Harness.lean`).

These are the theorems that the gcc-runtime build of track 1 rests on
(`scripts/build_gcc.py`). That build trusts gcc to compile the bytes the CompCert frontend
parsed so that every behaviour of the gcc binary is a behaviour of this Clight program,
or improves one that goes wrong. `SimplExpr` fixes one evaluation order for unsequenced
operands, so this trust includes gcc's choice of order agreeing in effect. See
`experiments/optimization/TRACK1.md`, section "gcc runtime".
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Behaviors
open CompCert4Lean.Common.Smallstep
open CompCert4Lean.Lib.Integers

open Hex.GraphIso

/-- A configuration with debug information off is its own debug-off update, so
`SimplLocals` under it gives the pinned `locals`. -/
private theorem cfg_debug_off (cfg : Config.CompilerConfig) (h : cfg.options.debug = false) :
    cfg = ⟨{ cfg.options with debug := false }, cfg.x86_64ABI, cfg.relocation⟩ := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, d⟩, _, _⟩ := cfg
  cases h
  rfl

private theorem dense_c2 {c1 c2 : Cfrontend.Clight.program}
    (h1 : Cfrontend.SimplExpr.transl_program (Source.freshContext Source.dense.fresh)
      Source.dense.program = .OK c1)
    {cfg : Config.CompilerConfig} (hd : cfg.options.debug = false)
    (h2 : Cfrontend.SimplLocals.transf_program cfg c1 = .OK c2) : c2 = Source.dense.locals := by
  rw [Source.dense.clight_eq] at h1
  cases h1
  rw [cfg_debug_off cfg hd, Source.dense.locals_eq] at h2
  cases h2
  rfl

private theorem sparse_c2 {c1 c2 : Cfrontend.Clight.program}
    (h1 : Cfrontend.SimplExpr.transl_program (Source.freshContext Source.sparse.fresh)
      Source.sparse.program = .OK c1)
    {cfg : Config.CompilerConfig} (hd : cfg.options.debug = false)
    (h2 : Cfrontend.SimplLocals.transf_program cfg c1 = .OK c2) : c2 = Source.sparse.locals := by
  rw [Source.sparse.clight_eq] at h1
  cases h1
  rw [cfg_debug_off cfg hd, Source.sparse.locals_eq] at h2
  cases h2
  rfl

/-- A reference execution is a terminating behaviour consistent with its input. -/
private theorem reference_of_refRuns {P : Cfrontend.Clight.program} {ib ob : Common.AST.ident}
    {ins : List Int} {out : List Nat}
    (hex : RefRuns (LP P) ib ob ins (Lib.Integers.Int.repr .Z0) out) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (Cfrontend.Clight.semantics2 xi P) (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧
      Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      writes t = out := by
  intro s cs hs hc
  obtain ⟨s₀, sF, t₀, hinit, hstar, hfin, hr₀, -, hw⟩ := hex s cs hs hc
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hr₀
  have hr : (inRun ⟨Cells.none, cs⟩ t₀).isSome := by rw [inRunS_inRun hσ]; rfl
  exact ⟨t₀, .program_runs s₀ _ hinit (.state_terminates t₀ sF _ hstar hfin), hr,
    ⟨s, cs, hs, hc, hr⟩, hw⟩

/-! ## Dense -/

/-- Every behaviour of the dense program's Clight, consistent with `ins`, terminates
with 0 and writes `render (expected G)`. -/
theorem densenauty_source_correct {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN)
    (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins) {c1 c2 : Cfrontend.Clight.program}
    (h1 : Cfrontend.SimplExpr.transl_program (Source.freshContext Source.dense.fresh)
      Source.dense.program = .OK c1)
    {cfg : Config.CompilerConfig} (hd : cfg.options.debug = false)
    (h2 : Cfrontend.SimplLocals.transf_program cfg c1 = .OK c2) :
    ∀ beh, program_behaves (Cfrontend.Clight.semantics2 xi c2) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) := by
  obtain rfl := dense_c2 h1 hd h2
  intro beh hbeh hcons
  obtain ⟨t, h, hw, -⟩ := behaves_unique (refRuns_of_main Proofs.Top.main_ok G hn hmax hk hins) hbeh hcons
  exact ⟨t, h, hw⟩

/-- Every behaviour of the dense program's Clight, consistent with `ins`, terminates
with 0 and calls the shim only as it accepts. -/
theorem densenauty_source_shim_calls_ok {n k : Nat} (G : Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins)
    {c1 c2 : Cfrontend.Clight.program}
    (h1 : Cfrontend.SimplExpr.transl_program (Source.freshContext Source.dense.fresh)
      Source.dense.program = .OK c1)
    {cfg : Config.CompilerConfig} (hd : cfg.options.debug = false)
    (h2 : Cfrontend.SimplLocals.transf_program cfg c1 = .OK c2) :
    ∀ beh, program_behaves (Cfrontend.Clight.semantics2 xi c2) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧
        SysOK Source.dense.id.nv_inbuf Source.dense.id.nv_outbuf t := by
  obtain rfl := dense_c2 h1 hd h2
  intro beh hbeh hcons
  obtain ⟨t, h, -, hok⟩ := behaves_unique (refRuns_of_main Proofs.Top.main_ok G hn hmax hk hins) hbeh hcons
  exact ⟨t, h, hok⟩

/-- Non-vacuity: for every input text `s` of `ins` and every chunking `cs` of it, the
dense program's Clight has a behaviour that terminates with 0, agrees with `cs`, and
writes `render (expected G)`. -/
theorem densenauty_source_reference_exists {n k : Nat} (G : Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins)
    {c1 c2 : Cfrontend.Clight.program}
    (h1 : Cfrontend.SimplExpr.transl_program (Source.freshContext Source.dense.fresh)
      Source.dense.program = .OK c1)
    {cfg : Config.CompilerConfig} (hd : cfg.options.debug = false)
    (h2 : Cfrontend.SimplLocals.transf_program cfg c1 = .OK c2) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (Cfrontend.Clight.semantics2 xi c2) (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧
      Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      writes t = render (expected G) := by
  obtain rfl := dense_c2 h1 hd h2
  exact reference_of_refRuns (refRuns_of_main Proofs.Top.main_ok G hn hmax hk hins)

/-! ## Sparse -/

/-- Every behaviour of the sparse program's Clight, consistent with `ins`, terminates
with 0 and writes `render (expectedSparse G)`. -/
theorem sparsenauty_source_correct {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : SparseEncodes G ins)
    {c1 c2 : Cfrontend.Clight.program}
    (h1 : Cfrontend.SimplExpr.transl_program (Source.freshContext Source.sparse.fresh)
      Source.sparse.program = .OK c1)
    {cfg : Config.CompilerConfig} (hd : cfg.options.debug = false)
    (h2 : Cfrontend.SimplLocals.transf_program cfg c1 = .OK c2) :
    ∀ beh, program_behaves (Cfrontend.Clight.semantics2 xi c2) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧
        writes t = render (expectedSparse G) := by
  obtain rfl := sparse_c2 h1 hd h2
  intro beh hbeh hcons
  obtain ⟨t, h, hw, -⟩ := behaves_unique
    (refRuns_of_sparse_main Proofs.SparseHarness.sparse_main_ok G hn hmax hk hins) hbeh hcons
  exact ⟨t, h, hw⟩

/-- Every behaviour of the sparse program's Clight, consistent with `ins`, terminates
with 0 and calls the shim only as it accepts. -/
theorem sparsenauty_source_shim_calls_ok {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : SparseEncodes G ins)
    {c1 c2 : Cfrontend.Clight.program}
    (h1 : Cfrontend.SimplExpr.transl_program (Source.freshContext Source.sparse.fresh)
      Source.sparse.program = .OK c1)
    {cfg : Config.CompilerConfig} (hd : cfg.options.debug = false)
    (h2 : Cfrontend.SimplLocals.transf_program cfg c1 = .OK c2) :
    ∀ beh, program_behaves (Cfrontend.Clight.semantics2 xi c2) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧
        SysOK Source.sparse.id.nv_inbuf Source.sparse.id.nv_outbuf t := by
  obtain rfl := sparse_c2 h1 hd h2
  intro beh hbeh hcons
  obtain ⟨t, h, -, hok⟩ := behaves_unique
    (refRuns_of_sparse_main Proofs.SparseHarness.sparse_main_ok G hn hmax hk hins) hbeh hcons
  exact ⟨t, h, hok⟩

/-- Non-vacuity for the sparse program's Clight. -/
theorem sparsenauty_source_reference_exists {n k : Nat} (G : Sparse.Colored n k) (hn : 0 < n)
    (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : SparseEncodes G ins)
    {c1 c2 : Cfrontend.Clight.program}
    (h1 : Cfrontend.SimplExpr.transl_program (Source.freshContext Source.sparse.fresh)
      Source.sparse.program = .OK c1)
    {cfg : Config.CompilerConfig} (hd : cfg.options.debug = false)
    (h2 : Cfrontend.SimplLocals.transf_program cfg c1 = .OK c2) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (Cfrontend.Clight.semantics2 xi c2) (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧
      Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      writes t = render (expectedSparse G) := by
  obtain rfl := sparse_c2 h1 hd h2
  exact reference_of_refRuns (refRuns_of_sparse_main Proofs.SparseHarness.sparse_main_ok G hn hmax hk hins)

end NautyVerified.Statement
