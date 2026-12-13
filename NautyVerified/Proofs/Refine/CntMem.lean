import NautyVerified.Proofs.Refine.Step
import NautyVerified.Proofs.Refine.Frame
import NautyVerified.Proofs.Refine.Arr

/-!
# `count` as the list of cells

`dec_upd`: a store of a link into `count` is `CellList.upd` of the decoded list.
`Mem.setCnt`: a change of `count` alone keeps `Mem`. Both the entry's link walk
(`Refine/LinkLoop.lean`) and the passes' proofs use them.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source NautyVerified.Spec
open Hex.GraphIso.Nauty

theorem dec_upd {v : Nat → val} {c k : Nat} (hk : k < 2147483648) :
    (fun j => dec (upd v c (.Vint (ir (k : Int))) j)) = CellList.upd (fun j => dec (v j)) c k := by
  funext j
  by_cases h : j = c
  · subst h; simp [upd, CellList.upd, dec_ir hk]
  · simp [upd, CellList.upd, h]

/-- Only `count` changed. -/
theorem Mem.setCnt {n : Nat} {m m' : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {v : Nat → val} (hok : Ok n L) (hm : Mem m L ctx st aw)
    (hu : Unch m m' (· = L.bc)) (hc : ArrayAt m' .Mint32 L.bc L.cb v n) : Mem m' L ctx st aw := by
  have d := hok.distinct
  have nb : ∀ k : Nat, (hk : k < L.blocks.length) → k ≠ 4 → L.blocks[k] ≠ L.bc := fun k hk h4 => by
    rcases Nat.lt_or_gt_of_ne h4 with h | h
    · exact pw_ne d k 4 h (by simp [Loc.blocks])
    · exact (pw_ne d 4 k h hk).symm
  exact Mem.frame hok hm (hu.mono fun _ h => .inr (.inr (.inr (.inl h))))
    (Alloc.Keep.unch hu (nb 7 (by simp [Loc.blocks]) (by decide)))
    (Alloc.Keep.unch hu (nb 8 (by simp [Loc.blocks]) (by decide)))
    (Alloc.Keep.unch hu (nb 9 (by simp [Loc.blocks]) (by decide)))
    (hm.lab.unch hu (nb 1 (by simp [Loc.blocks]) (by decide)))
    (hm.ptn.unch hu (nb 2 (by simp [Loc.blocks]) (by decide)))
    (hm.nc.unch hu (nb 3 (by simp [Loc.blocks]) (by decide)))
    (hm.act.unch hu (nb 5 (by simp [Loc.blocks]) (by decide))) hm.actRep ⟨v, hc⟩


end NautyVerified.Proofs.Refine
