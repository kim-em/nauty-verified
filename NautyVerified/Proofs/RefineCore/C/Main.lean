import NautyVerified.Proofs.RefineCore.C.Nontrivial

/-!
# `refine_core`'s main loop

`wp_mainLoopC`: `refine_core`'s main loop is HexGraphIso's `refineLoop` with fuel `4n + 8`
(`wp_mainLoopK` in `refine`'s dialect, with the passes `wp_trivialC`, `wp_nontrivialC`),
keeping the loop invariant `XC` (`xc_okP`) and `r = &bR[0]`, writing only `L.writesAt bR`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty

variable {xi : ExternalCalls}

theorem mainLoopC_eq : mainLoopC = mainLoopG D0 (idOf 703) (idOf 704) (idOf 705) (idOf 706)
    (idOf 707) (idOf 708) trivialC nontrivialC := rfl

/-- `DELELEMENT(active, …)` keeps `XC`. -/
theorem xc_okP {n : Nat} {L : Loc} {bR : block} (hok : Ok n L) (hA : L.Apart bR) :
    XOkP (n := n) L (XC n L bR) := by
  refine ⟨fun {m m' st st'} hx hu hpl hp => ?_⟩
  have d := hok.distinct
  have aR : L.ba ≠ bR := hA 5 (by decide)
  obtain ⟨⟨bv, hbv⟩, ⟨pv, hpv⟩⟩ := hx.bk
  obtain ⟨wv, hwv⟩ := hx.wp
  exact ⟨(cntList_xok hok).act hx.cnt hu hp,
    ⟨⟨bv, hbv.unch hu (Ne.symm (pw_ne d 5 9 (by decide) (by simp [Loc.blocks])))⟩,
      ⟨pv, hpv.unch hu (Ne.symm (pw_ne d 5 9 (by decide) (by simp [Loc.blocks])))⟩⟩,
    ⟨wv, hwv.unch hu (Ne.symm (pw_ne d 5 7 (by decide) (by simp [Loc.blocks])))⟩,
    hx.sT.unch hu (Ne.symm aR), hx.sC.unch hu (Ne.symm aR), hpl _ _ hx.act,
    hx.fields.unch hu (Ne.symm aR)⟩

theorem kR_stab {bR : block} (xs : List Common.AST.ident) (hx : dense.id.«r» ∉ xs) :
    KStab (KR bR) xs :=
  fun _ _ hk ho => (ho _ hx).trans hk

/-- `refine_core`'s main loop is HexGraphIso's `refineLoop` with fuel `4n + 8`. -/
theorem wp_mainLoopC {n : Nat} {L : Loc} {ctx : Ctx n} {bR : block} {Q : Post} {le : temp_env}
    {m : mem} {st₀ : RefineSt n} (hok : Ok n L) (hA : L.Apart bR) (hcS : L.M ≤ L.capS)
    (hd : DoneK (KR bR) le m L ctx st₀) (hx : XC n L bR m st₀)
    (hQ : ∀ le' m', DoneK (KR bR) le' m' L ctx (refineLoop ctx L.level (4 * n + 8) st₀) →
      XC n L bR m' (refineLoop ctx L.level (4 * n + 8) st₀) →
      Unch m m' (L.writesAt bR) → Alloc.KeepA m m' → Q.normal E0 empty_env le' m') :
    Wp xi ge dense.fn.refine_core mainLoopC Q empty_env le m := by
  rw [mainLoopC_eq]
  exact wp_mainLoopK D0_sem D0_delP (by decide) True.intro hok (xc_okP hok hA)
    (kR_stab _ (by decide)) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (wp_trivialC hok hA)
    (wp_nontrivialC hok hA hcS) hd hx hQ

end NautyVerified.Proofs.Refine
