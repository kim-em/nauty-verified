import NautyVerified.Proofs.Sparse.RefineSg.C.Entry

/-!
# `CELLSTART` and the main loop

`wp_init`: `if (a->init) { CELLSTART }` runs `initSt`. `wp_main`: the main loop runs
`mainLoop` to its end (one `step` per iteration, `wp_step` in `C/Step.lean`).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame fofs)

variable {xi : ExternalCalls}

/-- The temporaries `CELLSTART` sets. -/
abbrev initIds : List ident := [sparse.id.«i», sparse.id.«j», idOf 703]

theorem wp_init {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s)
    (hinit : ∃ i : Lib.Integers.int, Mem.loadv .Mint32 m (.Vptr C.bs (fofs 144)) = some (.Vint i) ∧
      (C.P.init = !(Lib.Integers.Int.eq i Lib.Integers.Int.zero)))
    (hQ : ∀ le' m', Frame initIds le le' → MemOk C m' (initSt C.P s) → Inv C.P (initSt C.P s) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f (sk (.Sifthenelse (fld sparse.id.«init» tint)
      (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) startsLoop) .Sskip)) Q empty_env le m := by
  sorry

theorem wp_main {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s s2 : St} {k : Nat}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    (hrun : Sparse.RefineSg.mainLoop C.P k s = some s2)
    (hQ : ∀ le' m', Fix C le' → MemOk C m' s2 → StT le' s2 → Inv C.P s2 → Q.normal E0 empty_env le' m') :
    Wp xi sge f mainLoop Q empty_env le m := by
  sorry

theorem StT.init {le : temp_env} {P : Par} {s : St} (h : StT le s) : StT le (initSt P s) := by
  unfold initSt; split
  · exact ⟨h.1, h.2, h.3, h.4, h.5⟩
  · exact h

end NautyVerified.Proofs.RefineSg
