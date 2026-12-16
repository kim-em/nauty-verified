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

/-! Declarations of `Track4.Fn.T3Refine.Entry` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.T3Refine.Entry` imports this module. -/

namespace Track3.Refine

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap

open Track4 (cell cellAddr CellsAt arrInt words Heap cell_of_owned owned_of_cell)

open Track4.NautyState (Region setF sepList DynBlock ptr)


open NautyVerified.Spec (SetRep)

open Hex.GraphIso.Nauty (VSet RefineSt)

theorem cell_mod {k : Nat} {a : BitVec 64} {x y : Int} (h : x % 2 ^ (8 * k) = y % 2 ^ (8 * k)) :
    cell k a x = cell k a y := by
  unfold cell
  rw [← Int.toBytes_emod k x, ← Int.toBytes_emod k y]
  simp only [Int.take, h]

theorem cell8_nat (a : BitVec 64) (v : Int) :
    cell 8 a ((BitVec.ofInt 64 v).toNat : Int) = cell 8 a v :=
  cell_mod (by rw [BitVec.toNat_ofInt]; omega)

/-- A block of at least `need` cells: the first `need` cells and the rest owned. -/
theorem dyn_split {k need : Nat} {cap p : Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ DynBlock k cap p ⋆ F) (hn0 : 0 < need) (hc : (need : Int) ≤ cap) :
    ∃ vs, m =⋆ CellsAt k (BitVec.ofInt 64 p) vs need ⋆
      (Owned (k * (cap.toNat - need)) (cellAddr k (BitVec.ofInt 64 p) need) ⋆ F) := by
  obtain ⟨m1, m2, hu, hd, hb, h2⟩ := h
  have hbd := hb.bound (by omega)
  have ho := hb.owned
  rw [show k * cap.toNat = k * need + k * (cap.toNat - need) by
    rw [← Nat.mul_add]; congr 1; omega, Owned.split _ _ _ (by
      rw [← Nat.mul_add]
      have : k * (need + (cap.toNat - need)) = k * cap.toNat := by congr 1; omega
      omega)] at ho
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := ho
  obtain ⟨vs, h3⟩ := Track4.CellsAt.of_owned k _ need m3 (by
    have : k * need ≤ k * cap.toNat := Nat.mul_le_mul_left _ (by omega)
    omega) h3
  refine ⟨vs, ?_⟩
  have h5 : m =⋆ (CellsAt k (BitVec.ofInt 64 p) vs need ⋆
      Owned (k * (cap.toNat - need)) (cellAddr k (BitVec.ofInt 64 p) need)) ⋆ F :=
    ⟨m1, m2, hu, hd, ⟨m3, m4, hu', hd', h3, h4⟩, h2⟩
  rw [sep_assoc] at h5
  exact h5

/-- The first `need` cells and the rest, back to the block. -/
theorem dyn_join {k need : Nat} {cap p : Int} {vs : Nat → Int} {m : Mem 64}
    (hc : (need : Int) ≤ cap) (h0 : 0 ≤ p) (hb : p + k * cap.toNat ≤ 2 ^ 47)
    (h : (CellsAt k (BitVec.ofInt 64 p) vs need ⋆
      Owned (k * (cap.toNat - need)) (cellAddr k (BitVec.ofInt 64 p) need)) m) :
    DynBlock k cap p m := by
  have hle : k * need ≤ k * cap.toNat := Nat.mul_le_mul_left _ (by omega)
  refine Track4.NautyState.DynBlock.intro (by omega) (Or.inr ⟨h0, hb⟩) ?_
  rw [show k * cap.toNat = k * need + k * (cap.toNat - need) by
    rw [← Nat.mul_add]; congr 1; omega, Owned.split _ _ _ (by
      rw [← Nat.mul_add]
      have : k * (need + (cap.toNat - need)) = k * cap.toNat := by congr 1; omega
      omega)]
  exact sep_mono (fun m' h => Track4.CellsAt.owned k _ vs need m' (by omega) h) (fun _ h => h) h

end Track3.Refine
