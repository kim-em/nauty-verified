import Track4.Sp.Fn.Sortindirect.PartPush

/-!
# `sortindirect`'s partition block: the pivot (`PivB`, idx 18 → 50)

`piv_entry` (idx 18 → 35 / 372: spill `nn`, load `y[x[s0]]`, `y[x[s0+nn/2]]`, `y[x[s0+nn-1]]`),
then for `nn < 320` the median of 3 `med3` (idx 35 → 42), otherwise the median of 9: three loading
blocks `ld9a`/`ld9b`/`ld9c` each followed by a median block `med9a`/`med9b`/`med9c`
(idx 372 → 384 → 395 → 406), and `med_fin` (idx 406 → 42); finally `piv_tail` (idx 42 → 50,
`PHead` of the first pass). `piv_b` chains them.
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

/-- After the pivot loads (idx 35 / 372). -/
def PE (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) : Prop :=
  PS P s0 nn rest a s ∧ s.regs.rdi.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * (s0 + nn)) ∧
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[a[s0]!]! ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[a[s0 + nn / 2]!]! ∧
    s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[a[s0 + nn - 1]!]! ∧
    s.regs.r8.toBitVec = BitVec.ofNat 64 (4 * nn) ∧ s.regs.r11.toBitVec = BitVec.ofNat 64 (4 * (nn / 2))

theorem l4nn (n : Nat) (h : n < 2 ^ 31) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((n : Int) * ((4 : Nat) : Int)) + BitVec.ofInt 64 0 =
      BitVec.ofNat 64 (4 * n) := by
  rw [show (n : Int) * ((4 : Nat) : Int) = ((4 * n : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]
  simp

theorem dlea (r13 p : BitVec 64) (s0 nn : Nat) (h : r13 = p + BitVec.ofNat 64 (4 * s0)) (hn : 1 ≤ nn)
    (hb : p.toNat + 4 * (s0 + nn) < 2 ^ 64) :
    r13 + BitVec.ofInt 64 (((4 * nn : Nat) : Int) * ((1 : Nat) : Int)) + BitVec.ofInt 64 (-4) =
      p + BitVec.ofNat 64 (4 * (s0 + nn - 1)) := by
  subst h
  rw [show (((4 * nn : Nat) : Int) * ((1 : Nat) : Int)) = ((4 * nn : Nat) : Int) by push_cast; omega,
    BitVec.ofInt_natCast, show BitVec.ofInt 64 (-4) = -4#64 from rfl]
  have e : BitVec.ofNat 64 (4 * s0) + BitVec.ofNat 64 (4 * nn) = BitVec.ofNat 64 (4 * (s0 + nn - 1)) + 4#64 := by
    rw [← BitVec.ofNat_add, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  rw [BitVec.add_assoc p, e]
  generalize BitVec.ofNat 64 (4 * (s0 + nn - 1)) = z
  bv_omega

theorem sar1 (n : Nat) (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).sshiftRight 1 = BitVec.ofNat 32 (n / 2) := by
  rw [BitVec.sshiftRight_eq_of_msb_false (by simp [BitVec.msb_eq_decide]; omega)]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem addrJ (p : BitVec 64) (s0 j : Nat) :
    p + BitVec.ofNat 64 (4 * s0) + BitVec.ofInt 64 ((j : Int) * ((4 : Nat) : Int)) + BitVec.ofInt 64 0 =
      p + BitVec.ofNat 64 (4 * (s0 + j)) := by
  rw [show (j : Int) * ((4 : Nat) : Int) = ((4 * j : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast,
    add_ofInt0, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

theorem cond_g319 (n : Nat) (h : n < 2 ^ 31) :
    (!(BitVec.ofNat 32 n - 319#32 == BitVec.zero 32) && ((BitVec.ofNat 32 n - 319#32).msb ==
      ((BitVec.ofNat 32 n - 319#32).toInt != (BitVec.ofNat 32 n).toInt - 319))) = decide (319 < n) := by
  have := Track4.cond_g32 (BitVec.ofNat 32 n) 319#32
  rw [Track4.Search.Othernode.toInt32_ofNat h, show (319#32).toInt = 319 from rfl] at this
  simp only [Track4.Search.Othernode.toInt32_ofNat h] at this ⊢
  rw [this]; simp only [decide_eq_decide]; omega

theorem addrR (p : BitVec 64) (s0 m j : Nat) (d : Int) (h : 4 * (s0 : Int) + 4 * m + d = 4 * j) :
    p + BitVec.ofNat 64 (4 * s0) + BitVec.ofInt 64 (((4 * m : Nat) : Int) * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 d = p + BitVec.ofNat 64 (4 * j) := by
  rw [← BitVec.ofInt_natCast 64 (4 * s0), ← BitVec.ofInt_natCast 64 (4 * j), BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 2; push_cast; omega

theorem Fx.trans {s t u : MachineData} (h1 : Fx s t) (h2 : Fx t u) : Fx s u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10⟩

theorem ps_fx {P : Par} {s0 nn : Nat} {rest : List (Nat × Nat)} {x : Array Nat} {s t : MachineData}
    (h : PS P s0 nn rest x s) (f : Fx s t) : PS P s0 nn rest x t :=
  ps_of h f.2.2.1 f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2.1 f.2.2.2.2.2.2.1 f.2.2.2.2.2.2.2.1 f.2.2.2.2.2.2.2.2.1
    f.2.2.2.2.2.2.2.2.2

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 2000000 in
/-- idx 18 (`L407930`): spill `nn`, load the three keys, branch on `nn < 320`. -/
theorem piv_entry (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hd : AtDisp P a s0 nn rest s) (hn : 10 < nn) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      ((nn < 320 ∧ st.pc = sortindirectProg.toExecutable.addrOf 35) ∨
        (320 ≤ nn ∧ st.pc = sortindirectProg.toExecutable.addrOf 372)) ∧ PE P a s0 nn rest st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 18⟩ := by
  obtain ⟨hout, A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, hA0, h13, h15, h9, h14⟩ := hd
  have hob := outer_bounds hout
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  have hvals := out_vals hok hout
  have hvb : VB P s0 nn a := ⟨hob.1, fun j h1 h2 => hvals j (by omega) (by omega)⟩
  have hY31 := hok.2.2.2.1
  have hp4 := hok.2.2.2.2.2.1
  have hpN := hok.2.2.2.2.2.2.1
  have hnn : nn < 2 ^ 31 := by have := hok.2.1; omega
  have hxs := hob.1
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0) (by omega)
  have hv0 : a[s0]! < P.Y.size := hvb.2 s0 (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h13, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sext32 _ (by omega : a[s0]! < 2 ^ 31)]
  have e15 : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 nn := by
    rw [← h15, UInt64.toNat, BitVec.ofNat_toNat]
  sym => kstep 1; tactic =>
  simp only [e15, sext32n _ hnn]
  obtain ⟨Fl, hll⟩ := l0_load hmem
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hll (by simp (config := { zetaDelta := true }); rw [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, toInt64_ofNat (show nn < 2 ^ 63 by omega)]
  rw [show s.regs.rsp.toBitVec + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-120) = r - 0x2c8 by
    rw [hrsp]; bv_omega, l4nn nn hnn]
  have hm1 := l0_store hmem (nn : Int)
  obtain ⟨Fy, hy⟩ := y_load hm1 (j := a[s0]!) hv0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, toInt64_ofNat (show 4 * nn < 2 ^ 63 by omega), arrInt, ld32, e15]
  rw [dlea _ _ s0 nn h13 (by omega) (by omega)]
  obtain ⟨F1, hl1⟩ := x_load hm1 (j := s0 + nn - 1) (by omega)
  have hv1 : a[s0 + nn - 1]! < P.Y.size := hvb.2 _ (by omega) (by omega)
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 1 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; tactic =>
  simp only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, rdw', sar1 nn hnn]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, address_size, Int64.reduceToInt]
      simp only [add_ofInt0, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  tactic =>
  rename_i _ w
  have hw : w = BitVec.setWidth 64 (BitVec.ofNat 32 (nn / 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, rdw', sar1 nn hnn]
  clear_value w; subst hw
  simp only [arrInt, sext32 _ (by omega : a[s0 + nn - 1]! < 2 ^ 31), BitVec.ofNat_toNat, BitVec.setWidth_eq,
    rdw', sext32n _ (by omega : nn / 2 < 2 ^ 31), toInt64_ofNat (show nn / 2 < 2 ^ 63 by omega),
    Int64.reduceToInt, l4nn _ (by omega : nn / 2 < 2 ^ 31)]
  obtain ⟨F2, hl2⟩ := x_load hm1 (j := s0 + nn / 2) (by omega)
  have hv2 : a[s0 + nn / 2]! < P.Y.size := hvb.2 _ (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, address_size, Int64.reduceToInt, h13,
        toInt64_ofNat (show nn / 2 < 2 ^ 63 by omega)]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, toInt64_ofNat (show nn / 2 < 2 ^ 63 by omega)]
      exact (addrJ _ _ _).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sext32 _ (by omega : a[s0 + nn / 2]! < 2 ^ 31)]
  obtain ⟨Fy1, hy1⟩ := y_load hm1 (j := a[s0 + nn - 1]!) hv1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨Fy2, hy2⟩ := y_load hm1 (j := a[s0 + nn / 2]!) hv2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 nn - 319#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h15]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [e15, cond_g319 nn hnn]
  have hfin : ∀ st : MachineData, st.regs.rsp = s.regs.rsp → st.df = s.df → st.regs.r12 = s.regs.r12 →
      st.dmem = Mem.storeInt s.dmem (r - 712) 8 ↑nn → st.regs.r13 = s.regs.r13 →
      st.regs.r15 = s.regs.r15 → st.regs.r9 = s.regs.r9 → st.regs.r14 = s.regs.r14 →
      st.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + nn - 1)) →
      st.regs.rcx.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 P.Y[a[s0]!]!) →
      st.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt P.Y a[s0 + nn / 2]!)))) →
      st.regs.rsi.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt P.Y a[s0 + nn - 1]!)))) →
      st.regs.r8.toBitVec = BitVec.ofNat 64 (4 * nn) → st.regs.r11.toBitVec = BitVec.ofNat 64 (4 * (nn / 2)) →
      PE P a s0 nn rest st := by
    intro st e1 e2 e3 e4 e5 e6 e7 e8 edi ecx eax esi e8' e11
    refine ⟨⟨A, L, l1, l2, ⟨vs, hsav, by rw [e1, hrsp, hr], by rw [e2, hdf], by rw [e3, hr12],
      by rw [e4, hr]; exact hm1⟩, ⟨hstk, hA0, by rw [e5, h13], by rw [e6, h15], by rw [e7, h9], by rw [e8, h14]⟩,
      hvb⟩, ?_, ?_, ?_, ?_, e8', e11⟩
    · rw [edi, m4_of, show s0 + nn - 1 + 1 = s0 + nn by omega]
    · rw [ecx, rdw']
    · rw [eax, arrInt, ld32, rdw']
    · rw [esi, arrInt, ld32, rdw']
  by_cases hc : 319 < nn
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨Or.inr ⟨by omega, rfl⟩, hfin _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, hfin _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

set_option maxHeartbeats 2000000 in
/-- idx 372 (`L407e04`): `edx = y[x[s0+1]]`, `r10d = y[x[s0+2]]`. -/
theorem ld9a (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hn : 10 < nn) (hseg : s0 + nn ≤ P.X.size) (hps : PS P s0 nn rest a s) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 377 ∧
        st.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[a[s0 + 1]!]! ∧
        st.data.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[a[s0 + 2]!]! ∧ Fx s st.data ∧
        st.data.regs.rax = s.regs.rax ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r11 = s.regs.r11)
      ⟨s, sortindirectProg.toExecutable.addrOf 372⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, ⟨_, _, h13, _⟩, hvb⟩ := hps'
  have hY31 := hok.2.2.2.1
  have hxs := hvb.1
  obtain ⟨F1, hl1⟩ := x_load hmem (j := s0 + 1) (by omega)
  obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + 2) (by omega)
  have hv1 : a[s0 + 1]! < P.Y.size := hvb.2 _ (by omega) (by omega)
  have hv2 : a[s0 + 2]! < P.Y.size := hvb.2 _ (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h13, address_size, Int64.reduceToInt]
      exact addrD _ _ _ _ (by push_cast; omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h13, address_size, Int64.reduceToInt]
      exact addrD _ _ _ _ (by push_cast; omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sext32 _ (by omega : a[s0 + 1]! < 2 ^ 31), sext32 _ (by omega : a[s0 + 2]! < 2 ^ 31)]
  obtain ⟨Fy1, hy1⟩ := y_load hmem (j := a[s0 + 1]!) hv1
  obtain ⟨Fy2, hy2⟩ := y_load hmem (j := a[s0 + 2]!) hv2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  · simp only [arrInt, ld32, rdw']
  · simp only [arrInt, ld32, rdw']

set_option maxHeartbeats 2000000 in
/-- idx 384 (`L407e2b`): `r10d = y[x[s0+nn/2-1]]`, `r11d = y[x[s0+nn/2+1]]`. -/
theorem ld9b (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hn : 10 < nn) (hseg : s0 + nn ≤ P.X.size) (hps : PS P s0 nn rest a s)
    (h11 : s.regs.r11.toBitVec = BitVec.ofNat 64 (4 * (nn / 2))) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 389 ∧
        st.data.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[a[s0 + nn / 2 - 1]!]! ∧
        st.data.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[a[s0 + nn / 2 + 1]!]! ∧ Fx s st.data ∧
        st.data.regs.rax = s.regs.rax ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rdx = s.regs.rdx)
      ⟨s, sortindirectProg.toExecutable.addrOf 384⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, ⟨_, _, h13, _⟩, hvb⟩ := hps'
  have hY31 := hok.2.2.2.1
  have hxs := hvb.1
  have hpN := hok.2.2.2.2.2.2.1
  obtain ⟨F1, hl1⟩ := x_load hmem (j := s0 + nn / 2 - 1) (by omega)
  obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + nn / 2 + 1) (by omega)
  have hv1 : a[s0 + nn / 2 - 1]! < P.Y.size := hvb.2 _ (by omega) (by omega)
  have hv2 : a[s0 + nn / 2 + 1]! < P.Y.size := hvb.2 _ (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h13, h11, address_size, Int64.reduceToInt,
        BitVec.ofNat_toNat, toInt64_ofNat (show 4 * (nn / 2) < 2 ^ 63 by omega)]
      exact (addrR _ _ _ _ _ (by push_cast; omega)).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h13, h11, address_size, Int64.reduceToInt,
        BitVec.ofNat_toNat, toInt64_ofNat (show 4 * (nn / 2) < 2 ^ 63 by omega)]
      exact (addrR _ _ _ _ _ (by push_cast; omega)).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sext32 _ (by omega : a[s0 + nn / 2 - 1]! < 2 ^ 31), sext32 _ (by omega : a[s0 + nn / 2 + 1]! < 2 ^ 31)]
  obtain ⟨Fy1, hy1⟩ := y_load hmem (j := a[s0 + nn / 2 - 1]!) hv1
  obtain ⟨Fy2, hy2⟩ := y_load hmem (j := a[s0 + nn / 2 + 1]!) hv2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  · simp only [arrInt, ld32, rdw']
  · simp only [arrInt, ld32, rdw']

set_option maxHeartbeats 2000000 in
/-- idx 395 (`L407e54`): `eax = y[x[s0+nn-3]]`, `r8d = y[x[s0+nn-2]]`. -/
theorem ld9c (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hn : 10 < nn) (hseg : s0 + nn ≤ P.X.size) (hps : PS P s0 nn rest a s)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (4 * nn)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 400 ∧
        st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[a[s0 + nn - 3]!]! ∧
        st.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.Y[a[s0 + nn - 2]!]! ∧ Fx s st.data ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r10 = s.regs.r10)
      ⟨s, sortindirectProg.toExecutable.addrOf 395⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, ⟨_, _, h13, _⟩, hvb⟩ := hps'
  have hY31 := hok.2.2.2.1
  have hxs := hvb.1
  have hpN := hok.2.2.2.2.2.2.1
  obtain ⟨F1, hl1⟩ := x_load hmem (j := s0 + nn - 3) (by omega)
  obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + nn - 2) (by omega)
  have hv1 : a[s0 + nn - 3]! < P.Y.size := hvb.2 _ (by omega) (by omega)
  have hv2 : a[s0 + nn - 2]! < P.Y.size := hvb.2 _ (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h13, h8, address_size, Int64.reduceToInt,
        BitVec.ofNat_toNat, toInt64_ofNat (show 4 * nn < 2 ^ 63 by omega)]
      exact (addrR _ _ _ _ _ (by push_cast; omega)).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h13, h8, address_size, Int64.reduceToInt,
        BitVec.ofNat_toNat, toInt64_ofNat (show 4 * nn < 2 ^ 63 by omega)]
      exact (addrR _ _ _ _ _ (by push_cast; omega)).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sext32 _ (by omega : a[s0 + nn - 3]! < 2 ^ 31), sext32 _ (by omega : a[s0 + nn - 2]! < 2 ^ 31)]
  obtain ⟨Fy1, hy1⟩ := y_load hmem (j := a[s0 + nn - 3]!) hv1
  obtain ⟨Fy2, hy2⟩ := y_load hmem (j := a[s0 + nn - 2]!) hv2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · simp only [arrInt, ld32, rdw']
  · simp only [arrInt, ld32, rdw']

set_option maxHeartbeats 2000000 in
/-- idx 377: `edx := median k0 k1 k2` (`ecx = k0`, `edx = k1`, `r10d = k2`). -/
theorem med9a (s : MachineData) (k0 k1 k2 : Nat) (h0 : k0 < 2 ^ 31) (h1 : k1 < 2 ^ 31) (h2 : k2 < 2 ^ 31)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k0)
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 k1)
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 k2) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 384 ∧
        st.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (median k0 k1 k2) ∧ Fx s st.data ∧
        st.data.regs.rax = s.regs.rax ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r11 = s.regs.r11)
      ⟨s, sortindirectProg.toExecutable.addrOf 377⟩ := by
  have ecx := e32 hcx
  have edx := e32 hdx
  have e10 := e32 h10
  sym => kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 k1 - BitVec.ofNat 32 k0 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hcx, hdx]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [ecx, edx, e10]
  rw [Track4.cond_l32, Track4.Search.Othernode.toInt32_ofNat h1, Track4.Search.Othernode.toInt32_ofNat h0]
  by_cases c1 : k1 < k0
  · simp only [Int.ofNat_lt, c1, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k1 - BitVec.ofNat 32 k2 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hdx, h10]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if k1 < k2 then k2 else k1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hdx, h10, edx, e10]
      rw [cm_l h1 h2, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k2 - BitVec.ofNat 32 k0 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hcx, h10]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if k0 ≤ k2 then k0 else (if k1 < k2 then k2 else k1)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hcx, h10, ecx, e10,
        rdw, rdw']
      rw [cm_ge h2 h0, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind
  · simp only [Int.ofNat_lt, c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k2 - BitVec.ofNat 32 k0 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hcx, h10]
    clear_value v; subst hv
    sym => kstep 1; kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if k0 ≤ k2 then k2 else k0) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hcx, h10, ecx, e10,
        rdw, rdw']
      rw [cm_ge h2 h0, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k1 - BitVec.ofNat 32 k2 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hdx, h10]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if k2 < k1 then (if k0 ≤ k2 then k2 else k0) else k1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hdx, h10, edx, e10,
        rdw, rdw']
      rw [cm_g h1 h2, ite32]
    clear_value w; subst hw
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind

set_option maxHeartbeats 2000000 in
/-- idx 389: `r10d := median kA kM kB` (`r10d = kA`, `eax = kM`, `r11d = kB`). -/
theorem med9b (s : MachineData) (kA kM kB : Nat) (hA : kA < 2 ^ 31) (hM : kM < 2 ^ 31) (hB : kB < 2 ^ 31)
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 kA)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 kM)
    (h11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 kB) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 395 ∧
        st.data.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (median kA kM kB) ∧ Fx s st.data ∧
        st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8)
      ⟨s, sortindirectProg.toExecutable.addrOf 389⟩ := by
  have e10 := e32 h10
  have eax := e32 hax
  have e11 := e32 h11
  sym => kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 kA - BitVec.ofNat 32 kM := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h10, hax]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [e10, eax, e11]
  rw [Track4.cond_g32, Track4.Search.Othernode.toInt32_ofNat hA, Track4.Search.Othernode.toInt32_ofNat hM]
  by_cases c1 : kM < kA
  · simp only [Int.ofNat_lt, c1, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kB - BitVec.ofNat 32 kM := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hax, h11]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kM ≤ kB then kB else kM) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hax, h11, eax, e11]
      rw [cm_ge hB hM, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kA - BitVec.ofNat 32 kB := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h10, h11]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kB < kA then (if kM ≤ kB then kB else kM) else kA) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h10, h11, e10, e11,
        rdw, rdw']
      rw [cm_g hA hB, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind
  · simp only [Int.ofNat_lt, c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kA - BitVec.ofNat 32 kB := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h10, h11]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kA < kB then kB else kA) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h10, h11, e10, e11]
      rw [cm_l hA hB, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kB - BitVec.ofNat 32 kM := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hax, h11]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kM ≤ kB then kM else (if kA < kB then kB else kA)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hax, h11, eax, e11,
        rdw, rdw']
      rw [cm_ge hB hM, ite32]
    clear_value w; subst hw
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind

set_option maxHeartbeats 2000000 in
/-- idx 400: `eax := median kC kD kL` (`eax = kC`, `r8d = kD`, `esi = kL`). -/
theorem med9c (s : MachineData) (kC kD kL : Nat) (hC : kC < 2 ^ 31) (hD : kD < 2 ^ 31) (hL : kL < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 kC)
    (h8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 kD)
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 kL) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 406 ∧
        st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (median kC kD kL) ∧ Fx s st.data ∧
        st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r10 = s.regs.r10)
      ⟨s, sortindirectProg.toExecutable.addrOf 400⟩ := by
  have eax := e32 hax
  have e8 := e32 h8
  have esi := e32 hsi
  sym => kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 kC - BitVec.ofNat 32 kD := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hax, h8]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [eax, e8, esi]
  rw [Track4.cond_g32, Track4.Search.Othernode.toInt32_ofNat hC, Track4.Search.Othernode.toInt32_ofNat hD]
  by_cases c1 : kD < kC
  · simp only [Int.ofNat_lt, c1, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kD - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h8, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kD < kL then kL else kD) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h8, hsi, e8, esi]
      rw [cm_l hD hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kC - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hax, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kL < kC then (if kD < kL then kL else kD) else kC) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hax, hsi, eax, esi,
        rdw, rdw']
      rw [cm_g hC hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind
  · simp only [Int.ofNat_lt, c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kC - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hax, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kC < kL then kL else kC) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, hax, hsi, eax, esi]
      rw [cm_l hC hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kD - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h8, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kD ≤ kL then kD else (if kC < kL then kL else kC)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, h8, hsi, e8, esi,
        rdw, rdw']
      rw [cm_le hD hL, ite32]
    clear_value w; subst hw
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind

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
/-- idx 406 (`L407e7b`): `r10d := median m1 m2 m3` (`edx = m1`, `r10d = m2`, `eax = m3`). -/
theorem med_fin (s : MachineData) (m1 m2 m3 : Nat) (h1 : m1 < 2 ^ 31) (h2 : m2 < 2 ^ 31) (h3 : m3 < 2 ^ 31)
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m1)
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 m2)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 m3) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 42 ∧
        st.data.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (median m1 m2 m3) ∧ Fx s st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 406⟩ := by
  have edx := e32 hdx
  have e10 := e32 h10
  have eax := e32 hax
  sym => kstep 0; kstep 1; tactic =>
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

set_option maxHeartbeats 2000000 in
theorem piv_b (P : Par) (hok : P.Ok) : PivB P := by
  intro a s0 nn rest s hd hn
  have hob := outer_bounds hd.1
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  have y := y31 hok
  refine eventually_trans _ _ _ _ (piv_entry P hok a s0 nn rest s hd hn) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hps, hdi, hcx, hax, hsi, h8, h11⟩
  rcases hpc with ⟨hlt, hpc⟩ | ⟨hge, hpc⟩ <;> simp only at hpc <;> subst hpc
  · refine eventually_trans _ _ _ _ (med3 d1 _ _ _ (y _) (y _) (y _) hcx hax hsi) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc, h10, f2⟩
    simp only at hpc; subst hpc
    have hpv : PV P a s0 nn = median P.Y[a[s0]!]! P.Y[a[s0 + nn / 2]!]! P.Y[a[s0 + nn - 1]!]! := by
      unfold PV pivot
      simp only [if_pos hlt, Nat.add_zero]
      rw [show s0 + (nn - 1) = s0 + nn - 1 by omega]
    exact piv_tail P hok a s0 nn rest d2 hn hseg (ps_fx hps f2) (by rw [f2.2.1]; exact hdi)
      (by rw [f2.1]; exact hcx) (by rw [h10, hpv])
  · refine eventually_trans _ _ _ _ (ld9a P hok a s0 nn rest d1 hn hseg hps) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc, hdx2, h102, f2, ax2, si2, r82, r112⟩
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (med9a d2 _ _ _ (y _) (y _) (y _) (by rw [f2.1]; exact hcx) hdx2 h102) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc, hdx3, f3, ax3, si3, r83, r113⟩
    simp only at hpc; subst hpc
    have f13 := f2.trans f3
    refine eventually_trans _ _ _ _ (ld9b P hok a s0 nn rest d3 hn hseg (ps_fx hps f13)
      (by rw [r113, r112]; exact h11)) ?_
    rintro ⟨d4, pc4⟩ ⟨hpc, h104, h114, f4, ax4, si4, r84, dx4⟩
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (med9b d4 _ _ _ (y _) (y _) (y _) h104
      (by rw [ax4, ax3, ax2]; exact hax) h114) ?_
    rintro ⟨d5, pc5⟩ ⟨hpc, h105, f5, dx5, si5, r85⟩
    simp only at hpc; subst hpc
    have f15 := (f13.trans f4).trans f5
    refine eventually_trans _ _ _ _ (ld9c P hok a s0 nn rest d5 hn hseg (ps_fx hps f15)
      (by rw [r85, r84, r83, r82]; exact h8)) ?_
    rintro ⟨d6, pc6⟩ ⟨hpc, hax6, h86, f6, si6, dx6, r106⟩
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (med9c d6 _ _ _ (y _) (y _) (y _) hax6 h86
      (by rw [si6, si5, si4, si3, si2]; exact hsi)) ?_
    rintro ⟨d7, pc7⟩ ⟨hpc, hax7, f7, dx7, r107⟩
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (med_fin d7 _ _ _ (median_lt (y _) (y _) (y _))
      (median_lt (y _) (y _) (y _)) (median_lt (y _) (y _) (y _))
      (by rw [dx7, dx6, dx5, dx4]; exact hdx3) (by rw [r107, r106]; exact h105) hax7) ?_
    rintro ⟨d8, pc8⟩ ⟨hpc, h108, f8⟩
    simp only at hpc; subst hpc
    have f18 := ((f15.trans f6).trans f7).trans f8
    have hpv : PV P a s0 nn = median (median P.Y[a[s0]!]! P.Y[a[s0 + 1]!]! P.Y[a[s0 + 2]!]!)
        (median P.Y[a[s0 + nn / 2 - 1]!]! P.Y[a[s0 + nn / 2]!]! P.Y[a[s0 + nn / 2 + 1]!]!)
        (median P.Y[a[s0 + nn - 3]!]! P.Y[a[s0 + nn - 2]!]! P.Y[a[s0 + nn - 1]!]!) := by
      unfold PV pivot
      simp only [if_neg (show ¬ nn < 320 by omega), Nat.add_zero]
      rw [show s0 + (nn - 1) = s0 + nn - 1 by omega, show s0 + (nn - 2) = s0 + nn - 2 by omega,
        show s0 + (nn - 3) = s0 + nn - 3 by omega, show s0 + (nn / 2 - 1) = s0 + nn / 2 - 1 by omega,
        show s0 + (nn / 2 + 1) = s0 + nn / 2 + 1 by omega]
    exact piv_tail P hok a s0 nn rest d8 hn hseg (ps_fx hps f18) (by rw [f18.2.1]; exact hdi)
      (by rw [f18.1]; exact hcx) (by rw [h108, hpv])

end Blocks

end Track4.Sp.Fn.Sortindirect.Part
