import Track4.Sp.Fn.Sortindirect.Part

/-!
# `sortindirect`'s partition block: the pivot (`PivB`, idx 18 → 50)

Work in progress (no `sorry`): the median-of-3 block `med3` (idx 35 → 42), the final median of the
median-of-9 `med_fin` (idx 407 → 42) and the tail `piv_tail` (idx 42 → 50, `PHead` of the first
pass). Missing: the entry (idx 18 → 35 / 372) and the three loading median blocks of the
median-of-9 (idx 372 → 384, 384 → 395, 395 → 406), then `piv_b`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortindirect.Part

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath Track4.Sp.Fn.Sortindirect
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC

/-- The registers and memory the median blocks keep. -/
def Fx (s st : MachineData) : Prop :=
  st.regs.rcx = s.regs.rcx ∧ st.regs.rdi = s.regs.rdi ∧ st.regs.rsp = s.regs.rsp ∧ st.df = s.df ∧
    st.regs.r12 = s.regs.r12 ∧ st.dmem = s.dmem ∧ st.regs.r13 = s.regs.r13 ∧
    st.regs.r15 = s.regs.r15 ∧ st.regs.r9 = s.regs.r9 ∧ st.regs.r14 = s.regs.r14

theorem e32 {u : UInt64} {k : Nat} (h : u.toBitVec.setWidth 32 = BitVec.ofNat 32 k) :
    BitVec.ofNat 32 u.toNat = BitVec.ofNat 32 k := by
  rw [← h, UInt64.toNat, BitVec.ofNat_toNat]

theorem sw2 (x : BitVec 64) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = BitVec.setWidth 32 x :=
  BitVec.setWidth_setWidth_of_le _ (by decide)

theorem cm_l {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (X Y : BitVec 32) :
    (if ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb != ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt)) = true then X else Y) =
      if a < b then X else Y := by
  rw [Track4.cond_l32, Track4.Search.Othernode.toInt32_ofNat ha, Track4.Search.Othernode.toInt32_ofNat hb]
  by_cases c : a < b <;> simp [c]

theorem cm_ge {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (X Y : BitVec 32) :
    (if ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb == ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt)) = true then X else Y) =
      if b ≤ a then X else Y := by
  rw [Track4.cond_ge32, Track4.Search.Othernode.toInt32_ofNat ha, Track4.Search.Othernode.toInt32_ofNat hb]
  by_cases c : b ≤ a <;> simp [c]

theorem cm_le {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (X Y : BitVec 32) :
    (if (((BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb != ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt)) ||
      BitVec.ofNat 32 a - BitVec.ofNat 32 b == BitVec.zero 32) = true then X else Y) =
      if a ≤ b then X else Y := by
  rw [Track4.cond_le32, Track4.Search.Othernode.toInt32_ofNat ha, Track4.Search.Othernode.toInt32_ofNat hb]
  by_cases c : a ≤ b <;> simp [c]

theorem cm_g {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (X Y : BitVec 32) :
    (if (!(BitVec.ofNat 32 a - BitVec.ofNat 32 b == BitVec.zero 32) &&
      ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb == ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt))) = true then X else Y) =
      if b < a then X else Y := by
  rw [Track4.cond_g32, Track4.Search.Othernode.toInt32_ofNat ha, Track4.Search.Othernode.toInt32_ofNat hb]
  by_cases c : b < a <;> simp [c]

theorem ite32 (c : Prop) [Decidable c] (a b : Nat) :
    (if c then BitVec.ofNat 32 a else BitVec.ofNat 32 b) = BitVec.ofNat 32 (if c then a else b) := by
  split <;> rfl

theorem lt31_ite (c : Prop) [Decidable c] {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (if c then a else b) < 2 ^ 31 := by split <;> assumption

theorem rdw (x : BitVec 32) : BitVec.ofNat 32 (BitVec.setWidth 64 x).toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp; exact x.isLt

theorem rdw' (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 2000000 in
/-- idx 35 (`nn < 320`): `r10d := median k0 kM kL`. -/
theorem med3 (s : MachineData) (k0 kM kL : Nat) (h0 : k0 < 2 ^ 31) (hM : kM < 2 ^ 31) (hL : kL < 2 ^ 31)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k0)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 kM)
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 kL) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 42 ∧
        st.data.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (median k0 kM kL) ∧ Fx s st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 35⟩ := by
  have ecx := e32 hcx
  have eax := e32 hax
  have esi := e32 hsi
  sym => kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 kM := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hcx, hax]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [ecx, eax, esi]
  rw [Track4.cond_g32, Track4.Search.Othernode.toInt32_ofNat h0, Track4.Search.Othernode.toInt32_ofNat hM]
  by_cases c1 : kM < k0
  · simp only [Int.ofNat_lt, c1, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kM - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hsi, hax]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kM < kL then kL else kM) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hsi, hax, eax, esi]
      rw [cm_l hM hL, ite32]
    clear_value w; subst hw
    have hw31 := lt31_ite (kM < kL) hL hM
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hsi, hcx]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if k0 ≤ kL then k0 else (if kM < kL then kL else kM)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hsi, hcx, ecx, esi,
        rdw, rdw']
      rw [cm_le h0 hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind
  · simp only [Int.ofNat_lt, c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hsi, hcx]
    clear_value v; subst hv
    sym => kstep 1; kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kL ≤ k0 then k0 else kL) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hsi, hcx, ecx, esi,
        rdw, rdw']
      rw [cm_ge h0 hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kM - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hsi, hax]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kM ≤ kL then kM else (if kL ≤ k0 then k0 else kL)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hsi, hax, eax, esi,
        rdw, rdw']
      rw [cm_le hM hL, ite32]
    clear_value w; subst hw
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind

set_option maxHeartbeats 2000000 in
/-- idx 407 (`L407e7b`): `r10d := median m1 m2 m3` (`edx = m1`, `r10d = m2`, `eax = m3`). -/
theorem med_fin (s : MachineData) (m1 m2 m3 : Nat) (h1 : m1 < 2 ^ 31) (h2 : m2 < 2 ^ 31) (h3 : m3 < 2 ^ 31)
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m1)
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 m2)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 m3) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 42 ∧
        st.data.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (median m1 m2 m3) ∧ Fx s st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 407⟩ := by
  have edx := e32 hdx
  have e10 := e32 h10
  have eax := e32 hax
  sym => kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 m1 - BitVec.ofNat 32 m2 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hdx, h10]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [edx, e10, eax]
  rw [Track4.cond_g32, Track4.Search.Othernode.toInt32_ofNat h1, Track4.Search.Othernode.toInt32_ofNat h2]
  by_cases c1 : m2 < m1
  · simp only [Int.ofNat_lt, c1, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 m2 - BitVec.ofNat 32 m3 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h10, hax]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if m2 < m3 then m3 else m2) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h10, hax, e10, eax]
      rw [cm_l h2 h3, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 m1 - BitVec.ofNat 32 m3 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hdx, hax]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if m1 ≤ m3 then m1 else (if m2 < m3 then m3 else m2)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hdx, hax, edx, eax,
        rdw, rdw']
      rw [cm_le h1 h3, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind
  · simp only [Int.ofNat_lt, c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 m1 - BitVec.ofNat 32 m3 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hdx, hax]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if m1 < m3 then m3 else m1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hdx, hax, edx, eax]
      rw [cm_l h1 h3, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 m2 - BitVec.ofNat 32 m3 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h10, hax]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if m3 < m2 then (if m1 < m3 then m3 else m1) else m2) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h10, hax, e10, eax,
        rdw, rdw']
      rw [cm_g h2 h3, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind

set_option maxHeartbeats 2000000 in
/-- idx 42 (`L407990`): `x0 ≤ xc`, so no early exit; the cursors of the first pass. -/
theorem piv_tail (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hn : 10 < nn) (hseg : s0 + nn ≤ P.X.size) (hps : PS P s0 nn rest a s)
    (hdi : s.regs.rdi.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * (s0 + nn)))
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[a[s0]!]!)
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 50 ∧
        PHead P a s0 nn rest (nn + 1) nn a s0 s0 (s0 + nn) (s0 + nn) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 42⟩ := by
  have hp4 := hok.2.2.2.2.2.1
  have hpN := hok.2.2.2.2.2.2.1
  have h13 : s.regs.r13.toBitVec = P.p + BitVec.ofNat 64 (4 * s0) := by
    obtain ⟨_, _, _, _, _, hcm, _⟩ := hps; exact hcm.2.2.1
  sym => kstep 0; kstep 1; tactic =>
  rename_i v0 st0
  have hv0 : v0 = s.regs.r13.toBitVec - s.regs.rdi.toBitVec := by
    simp (config := { zetaDelta := true })
  clear_value v0; subst hv0
  sym => kstep 1; tactic =>
  have e2 := tn_m4 _ _ _ hdi (by omega) (by omega)
  rw [cond_a64, h13, tn_add _ _ (by omega)]
  have hn' : ¬ (s.regs.rdi.toBitVec.toNat < P.p.toNat + 4 * s0) := by omega
  simp only [hn', decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 0; tactic =>
  refine .done _ ⟨rfl, ps_of hps rfl rfl rfl rfl rfl rfl rfl rfl, passes_unfold _ _ _ _ _ _ _ _ _,
    ⟨Nat.le_refl _, Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _⟩, by omega, by omega, by omega,
    ?_, ?_, hdi, hdi, ?_, hcx, h10⟩
  · simp only [Nat.add_zero]; exact h13
  · simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
      Int64.reduceToInt, add_ofInt0, h13]
    rfl
  · exact h13

end Blocks

end Track4.Sp.Fn.Sortindirect.Part
