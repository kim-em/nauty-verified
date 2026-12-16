import HexGraphIso.Nauty.Invariant.OrbitComplete
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.CountWin
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.NtcPlace
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.Setwords
import Track4.Lib.Heap
import Track4.Shared.Lib.Nauty

/-! Declarations of `Track4.Fn.Refine1.PlaceQuad` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.Refine1.PlaceQuad` imports this module. -/

open Kraken (Layout WellFormedLayout require_access)

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap

namespace Track4.Fn.Refine1.Place

/-- Cells `i, …, i + 3` of `4`-byte cells, as bytes. -/
def quadB (vs : Nat → Int) (i : Nat) : List UInt8 :=
  Int.toBytes 4 (vs i) ++ (Int.toBytes 4 (vs (i + 1)) ++ (Int.toBytes 4 (vs (i + 2)) ++
    Int.toBytes 4 (vs (i + 3))))

theorem quadB_length (vs : Nat → Int) (i : Nat) : (quadB vs i).length = 16 := by
  simp [quadB, Int.toBytes_length]

/-- The cells other than `i, …, i + 3`. -/
def quadF (a : BitVec 64) (vs : Nat → Int) (N i : Nat) : Mem 64 → Prop :=
  CellsAt 4 a vs i ⋆ CellsAt 4 (cellAddr 4 a (i + 4)) (fun x => vs (i + 4 + x)) (N - (i + 4))

theorem cells4 (c : BitVec 64) (g : Nat → Int) :
    CellsAt 4 c g 4 = Eq ((quadB g 0).At c) := by
  rw [quadB, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length])]
  simp only [Int.toBytes_length]
  show (((emp ⋆ cell 4 (cellAddr 4 c 0) (g 0)) ⋆ cell 4 (cellAddr 4 c 1) (g 1)) ⋆
    cell 4 (cellAddr 4 c 2) (g 2)) ⋆ cell 4 (cellAddr 4 c 3) (g 3) = _
  have e1 : c + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = cellAddr 4 c 2 := by
    rw [cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e2 : c + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = cellAddr 4 c 3 := by
    rw [cellAddr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  rw [e2, e1, show c + BitVec.ofNat 64 4 = cellAddr 4 c 1 by rw [cellAddr],
    show cellAddr 4 c 0 = c by simp [cellAddr]]
  simp only [Nat.zero_add, cell]
  rw [sep_comm emp, sep_emp, sep_assoc, sep_assoc]

theorem cells_quad (a : BitVec 64) (vs : Nat → Int) {N i : Nat} (h : i + 4 ≤ N) :
    CellsAt 4 a vs N = Eq ((quadB vs i).At (cellAddr 4 a i)) ⋆ quadF a vs N i := by
  obtain ⟨r, rfl⟩ : ∃ r, N = i + (4 + r) := ⟨N - (i + 4), by omega⟩
  rw [CellsAt.append 4 a vs i (4 + r), CellsAt.append 4 (cellAddr 4 a i) _ 4 r, cells4,
    quadF, cellAddr_add, show i + (4 + r) - (i + 4) = r by omega, sep_comm_l]
  simp only [quadB, Nat.add_zero, Nat.add_assoc, Nat.zero_add]

theorem quadF_congr {a : BitVec 64} {vs ws : Nat → Int} {N i : Nat}
    (h : ∀ x, ¬(i ≤ x ∧ x < i + 4) → vs x = ws x) : quadF a vs N i = quadF a ws N i := by
  rw [quadF, quadF, CellsAt.congr (fun x hx => h x (by omega)),
    CellsAt.congr (n := N - (i + 4)) (fun x _ => h (i + 4 + x) (by omega))]

/-- Four cells written at once. -/
theorem store_quad {m : Mem 64} {a : BitVec 64} {vs : Nat → Int} {N i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt 4 a vs N ⋆ R) (hi : i + 4 ≤ N) (wF : Nat → Int)
    (v : Int) (hv : Int.toBytes 16 v = quadB wF i) :
    m.storeInt (cellAddr 4 a i) 16 v =⋆
      CellsAt 4 a (fun q => if i ≤ q ∧ q < i + 4 then wF q else vs q) N ⋆ R := by
  rw [cells_quad a vs hi, sep_assoc] at h
  have hs := Mem.storeInt_sep _ 16 _ _ m ⟨h, quadB_length vs i⟩ v
  rw [hv] at hs
  rw [cells_quad a _ hi, sep_assoc, quadF_congr (ws := vs) (fun x hx => by simp only [if_neg hx])]
  have e : quadB (fun q => if i ≤ q ∧ q < i + 4 then wF q else vs q) i = quadB wF i := by
    simp only [quadB]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  rw [e]; exact hs

theorem app_low {k : Nat} (A : BitVec k) (v : BitVec 128) :
    (A.append v).toNat % 2 ^ 128 = v.toNat := by
  show (A ++ v).toNat % _ = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt v.isLt, Nat.shiftLeft_eq]
  have := v.isLt
  omega

theorem store_quad' {m : Mem 64} {a : BitVec 64} {vs : Nat → Int} {N i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt 4 a vs N ⋆ R) (hi : i + 4 ≤ N) (wF : Nat → Int)
    {addr : BitVec 64} (e : addr = cellAddr 4 a i) {k : Nat} (hk : k = 16)
    (v : Int) (hv : Int.toBytes 16 v = quadB wF i) :
    m.storeInt addr k v =⋆
      CellsAt 4 a (fun q => if i ≤ q ∧ q < i + 4 then wF q else vs q) N ⋆ R := by
  subst e hk; exact store_quad h hi wF v hv

theorem qtoBytes_ofInt_ofBytes (k : Nat) (w : List UInt8) (hw : w.length = k) :
    Int.toBytes k (BitVec.ofInt (8 * k) (Int.ofBytes w)).toInt = w := by
  rw [toBytes_toInt]
  have h0 := Int.ofBytes_ge_zero w
  have h1 := Int.ofBytes_lt w
  have hp : (256 : Int) ^ w.length = 2 ^ (8 * k) := by
    rw [hw, show (256 : Int) = 2 ^ 8 by rfl, ← Int.pow_mul]
  rw [hp] at h1
  have : ((BitVec.ofInt (8 * k) (Int.ofBytes w)).toNat : Int) = Int.ofBytes w := by
    have hpos : ((2 ^ (8 * k) : Nat) : Int) ≠ 0 := by
      have := Nat.two_pow_pos (8 * k); omega
    rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos)]
    exact Int.emod_eq_of_lt h0 (by push_cast; exact h1)
  rw [this]
  conv => lhs; arg 1; rw [← hw]
  rw [Int.toBytes_ofBytes_all]

/-- The 16 bytes `movdqu` loads and `movups` stores back. -/
theorem qx_val (z : ZmmValue) (w : List UInt8) (hw : w.length = 16) :
    Int.toBytes 16 (BitVec.ofNat 128 (BitVec.replaceLow z
      (BitVec.ofInt 128 (Int.ofBytes w))).toNat).toInt = w := by
  have e : ∀ v : BitVec 128, BitVec.setWidth 128 (BitVec.replaceLow z v) = v := by
    intro v
    simp only [BitVec.replaceLow]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth]
    exact app_low _ v
  rw [BitVec.ofNat_toNat, e]
  exact qtoBytes_ofInt_ofBytes 16 w hw

end Track4.Fn.Refine1.Place
