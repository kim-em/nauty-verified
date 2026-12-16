import HexGraphIso.Nauty.Invariant.OrbitComplete
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.Setwords
import Track4.Shared.Lib.NautyState

/-! Declarations of `Track4.Fn.T3Refine.Plumb` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.T3Refine.Plumb` imports this module. -/

namespace Track3.Refine

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Track4 Track4.NautyState

open Hex.GraphIso.Nauty (VSet)

open Std.ExtHashMap

theorem pr_foc' {C F : Mem 64 → Prop} {m : Mem 64} {G : Prop} (h : m =⋆ C ⋆ F)
    (k : (m =⋆ C ⋆ F) → G) : G := k h

theorem toBytes8_ofInt (x : Int) : Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8 x, ← Int.toBytes_emod 8 (BitVec.ofInt 64 x).toInt]
  congr 1
  simp only [Int.take, BitVec.toInt_ofInt, show (8 * 8 : Nat) = 64 from rfl]
  exact Int.bmod_emod

theorem toInt_emod_toNat (x : BitVec 64) : x.toInt % 2 ^ 64 = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem sx_toNat (n : Nat) (hn : n < 2 ^ 31) (v : BitVec 64)
    (hv : v.setWidth 32 = BitVec.ofInt 32 (n : Int)) :
    (BitVec.signExtend 64 (v.setWidth 32)).toNat = n := by
  rw [hv, BitVec.ofInt_natCast]
  have h1 : (BitVec.signExtend 64 (BitVec.ofNat 32 n)).toInt = n := by
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat]; split <;> omega
  rw [BitVec.toInt_eq_toNat_cond] at h1
  split at h1 <;> omega

theorem ofInt_toNat_of (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) :
    ((BitVec.ofInt 64 x).toNat : Int) = x := by
  rw [BitVec.toNat_ofInt]; omega

theorem dyn_cap {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock k cap p m) (hk : 0 < k) :
    0 ≤ cap ∧ cap < 2 ^ 64 := by
  obtain ⟨h0, h1, -⟩ := h
  refine ⟨h0, ?_⟩
  rcases h1 with h1 | ⟨h2, h3⟩
  · omega
  · have : cap.toNat ≤ k * cap.toNat := Nat.le_mul_of_pos_left _ hk
    omega

theorem load8 {m : Mem 64} {x : BitVec 64} {a : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq ((Int.toBytes 8 x.toInt).At a) ⋆ F) : m.loadInt a 8 = some (x.toNat : Int) := by
  rw [Mem.loadInt_sep _ _ _ _ m h (Int.toBytes_length _ _) (by decide), ofBytes_toBytes]
  simp only [Int.take, show (8 * 8 : Nat) = 64 from rfl, toInt_emod_toNat]

end Track3.Refine
