import NautyVerified.Statement.DenseOf
import NautyVerified.Statement.Sparse
import NautyVerified.Program.Sparse

/-!
# The end-to-end theorem for sparse nauty, from `main`'s specification

The sparse counterparts of `Statement/DenseOf.lean`:

- `sparseMainSpecB ib ob G cs`: from the sparse program's initial memory,
  `main` returns 0, its trace passes the strict input check `inRunS` from
  `⟨Cells.none, cs⟩`, calls the shim only as it accepts (`SysOK ib ob`) and
  writes `render (expectedSparse G)`. `SparseMainOK ib ob`: `main` meets it
  for every graph within the bounds, its encoding, every input text of the
  encoding and every chunking of that text. This is the interface to the
  proof of the sparse `main`.
- `init_mem_some_sparse`: the linked sparse program has an initial memory
  (`initOk` evaluated by the kernel on it, `initOk_sparse`).
- `exec_of_main_sparse`: a specification `main` satisfies from the initial
  memory gives an execution of the sparse program from its initial state to
  `main`'s return.
- `sparsenauty_binary_correct_of`, `sparsenauty_shim_calls_ok_of`,
  `sparsenauty_reference_exists_of`: the sparse end-to-end theorems from
  `SparseMainOK`.
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Behaviors
open CompCert4Lean.Common.Smallstep CompCert4Lean.Common.Values CompCert4Lean.Common.AST
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Memory
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic
open NautyVerified.Proofs.IO (inRunS SysOK)
open Hex.GraphIso

/-! ## The initial memory exists -/

/-- The linked sparse program, as `Genv.init_mem` takes it. -/
abbrev sparseProg := Cfrontend.Ctypes.program_of_program Source.sparse.locals

kernel_rfl initOk_sparse : initOk sparseProg = true

/-- The linked sparse program has an initial memory. -/
theorem init_mem_some_sparse : ∃ m, Genv.init_mem sparseProg = some m := init_mem_of initOk_sparse

/-! ## An execution from a specification of `main` -/

/-- The pinned Clight of the linked sparse program, under `xi`. -/
abbrev LS : semantics := LP Source.sparse.locals

kernel_rfl prog_main_sparse : Source.sparse.locals.prog_main = Source.sparse.id.main

kernel_rfl main_lookup_sparse :
  (Genv.find_symbol Program.sparseGe.genv_genv Source.sparse.id.main).bind
    (Genv.find_funct_ptr Program.sparseGe.genv_genv) = some (.Internal Source.sparse.fn.main)

kernel_rfl sparse_ge_eq : Program.sparseGe.genv_genv = Genv.globalenv sparseProg

theorem type_main_sparse :
    type_of_fundef (.Internal Source.sparse.fn.main : fundef) =
      .Tfunction [] Cfrontend.Ctypes.type_int32s cc_default := rfl

theorem star_of_steps_sparse {s s' : state} {t : trace} (h : Steps xi Program.sparseGe s t s') :
    LPStar Source.sparse.locals s t s' := by
  exact h.toStar

/-- The initial state of the linked sparse program: a call of `main` in the initial memory. -/
theorem initial_main_sparse {m₀ : mem} (hm : Genv.init_mem sparseProg = some m₀) :
    LS.initial_state (.Callstate (.Internal Source.sparse.fn.main) [] .Kstop m₀) := by
  obtain ⟨b, hb, hf⟩ := Option.bind_eq_some_iff.1 main_lookup_sparse
  refine .intro b _ m₀ hm ?_ ?_ type_main_sparse
  · rw [prog_main_sparse, ← sparse_ge_eq]; exact hb
  · rw [← sparse_ge_eq]; exact hf

/-- A specification that the sparse `main` satisfies from the initial memory
describes an execution of the program from its initial state to `main`'s
return. -/
theorem exec_of_main_sparse {S : FunSpec}
    (h : Satisfies xi Program.sparseGe (.Internal Source.sparse.fn.main) S)
    (hpre : ∀ m, Genv.init_mem sparseProg = some m → S.pre [] m) :
    ∃ m₀ t v m', LS.initial_state (.Callstate (.Internal Source.sparse.fn.main) [] .Kstop m₀) ∧
      LPStar Source.sparse.locals (.Callstate (.Internal Source.sparse.fn.main) [] .Kstop m₀) t
        (.Returnstate v .Kstop m') ∧
      S.post [] m₀ t v m' := by
  obtain ⟨m₀, hm⟩ := init_mem_some_sparse
  obtain ⟨t, v, m', hs, hq⟩ := h [] m₀ (hpre m₀ hm) .Kstop trivial
  exact ⟨m₀, t, v, m', initial_main_sparse hm, star_of_steps_sparse hs, hq⟩

/-! ## What the proof of `main` provides -/

/-- The sparse `main` from the program's initial memory, the input delivered
in the chunks `cs`: as `mainSpecB`, writing `render (expectedSparse G)`. -/
def sparseMainSpecB (ib ob : ident) {n k : Nat} (G : Sparse.Colored n k) (cs : List (List Nat)) :
    FunSpec where
  pre args m := args = [] ∧ Genv.init_mem sparseProg = some m
  post _ _ t v _ := v = .Vint (Lib.Integers.Int.repr .Z0) ∧ (∃ σ, inRunS ⟨Cells.none, cs⟩ t = some σ) ∧
    SysOK ib ob t ∧ writes t = render (expectedSparse G)

/-- The interface to the proof of the sparse `main`. -/
def SparseMainOK (ib ob : ident) : Prop :=
  ∀ {n k : Nat} (G : Sparse.Colored n k) (ins : List Int) (s : List Nat) (cs : List (List Nat)),
    SparseEncodes G ins → 0 < n → n ≤ maxN → k ≤ maxN → InputText ins s → Chunks s cs →
      Satisfies xi Program.sparseGe (.Internal Source.sparse.fn.main) (sparseMainSpecB ib ob G cs)

/-- `SparseMainOK` gives the reference executions. -/
theorem refRuns_of_sparse_main {ib ob : ident} (hmain : SparseMainOK ib ob) {n k : Nat}
    (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int}
    (hins : SparseEncodes G ins) :
    RefRuns LS ib ob ins (Lib.Integers.Int.repr .Z0) (render (expectedSparse G)) := by
  intro s cs hs hc
  obtain ⟨m₀, t, v, m', hinit, hstar, hv, ⟨σ, hσ⟩, hok, hw⟩ :=
    exec_of_main_sparse (hmain G ins s cs hins hn hmax hk hs hc) fun _ hm => ⟨rfl, hm⟩
  subst hv
  exact ⟨_, _, t, hinit, hstar, .intro _ m', by rw [hσ]; rfl, hok, hw⟩

/-- The sparse binary forward-simulates the pinned Clight. -/
theorem sparse_forward (tp : X86.Asm.program) (hc : SparseCompiled tp) :
    forward_simulation LS (X86.Asm.semantics Build.config xi tp) := by
  have hcomp : Driver.Compiler.transf_c_program Build.config (Prototype.selectionFor Build.config)
      Build.inlining (Allocator.regalloc Build.config .empty) Prototype.enumeration
      (Source.freshContext Source.sparse.fresh) Source.sparse.program = .OK tp := by
    have hc : Build.compile Source.sparse.fresh Source.sparse.program = .ok tp := hc
    unfold Build.compile at hc
    split at hc
    · cases hc; assumption
    · cases hc
  have hlocals := Source.sparse.locals_eq Build.config.options Build.config.x86_64ABI
    Build.config.relocation
  have heq := Driver.Compiler.transf_c_program_eq_clight2 Build.config
    (Prototype.selectionFor Build.config) Build.inlining (Allocator.regalloc Build.config .empty)
    Prototype.enumeration (Source.freshContext Source.sparse.fresh) Source.sparse.program _ _
    Source.sparse.clight_eq hlocals
  exact Driver.Compiler.transf_clight2_program_forward Build.config _ _ _ _ xi _ tp
    (heq.symm.trans hcomp)

/-! ## The end-to-end theorems -/

/-- `sparsenauty_binary_correct`, from `SparseMainOK`. -/
theorem sparsenauty_binary_correct_of {ib ob : ident} (hmain : SparseMainOK ib ob) {n k : Nat}
    (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int}
    (hins : SparseEncodes G ins) {tp : X86.Asm.program} (hc : SparseCompiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expectedSparse G) := by
  intro beh hbeh hcons
  obtain ⟨t, h1, h2, -⟩ := binary_of_backward (sparse_backward tp hc xi)
    (refRuns_of_sparse_main hmain G hn hmax hk hins) beh hbeh hcons
  exact ⟨t, h1, h2⟩

/-- `sparsenauty_shim_calls_ok`, from `SparseMainOK`. -/
theorem sparsenauty_shim_calls_ok_of {ib ob : ident} (hmain : SparseMainOK ib ob) {n k : Nat}
    (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int}
    (hins : SparseEncodes G ins) {tp : X86.Asm.program} (hc : SparseCompiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ SysOK ib ob t := by
  intro beh hbeh hcons
  obtain ⟨t, h1, -, h3⟩ := binary_of_backward (sparse_backward tp hc xi)
    (refRuns_of_sparse_main hmain G hn hmax hk hins) beh hbeh hcons
  exact ⟨t, h1, h3⟩

/-- `sparsenauty_reference_exists`, from `SparseMainOK` (non-vacuity). -/
theorem sparsenauty_reference_exists_of {ib ob : ident} (hmain : SparseMainOK ib ob) {n k : Nat}
    (G : Sparse.Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int}
    (hins : SparseEncodes G ins) {tp : X86.Asm.program} (hc : SparseCompiled tp) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (X86.Asm.semantics Build.config xi tp) (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧
      Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      writes t = render (expectedSparse G) := by
  intro s cs hs hc'
  obtain ⟨t, h1, h2, h3, -, h5⟩ :=
    reference_behaves (sparse_forward tp hc) (refRuns_of_sparse_main hmain G hn hmax hk hins) s cs hs hc'
  exact ⟨t, h1, h2, h3, h5⟩

end NautyVerified.Statement
