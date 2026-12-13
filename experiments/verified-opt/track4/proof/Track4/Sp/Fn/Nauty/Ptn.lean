import Track4.Sp.Fn.Nauty.OptLem
import Track4.Sp.Fn.Nauty.PtnPure

/-!
# `nauty()`: indices 403 to 768

`f403` (403 → 744): `n` is loaded, `rsi = &ptn[n-1]`; `defaultptn = 0`, so `je 404a20` is taken
(the vectorised `lab`/`ptn` initialisation at `0x4044e5..0x40459b` is not reached).
`ptn_init` (744 → 760): `ptn[n-1] = 0`; `n > 0`, so the `jle 404a5d` arm is not taken; `numcells = 0`.
`ptn_loop` (760 → 768): `for (i = 0; i < n; ++i) if (ptn[i] != 0) ptn[i] = NAUTY_INFINITY;
else ++numcells;`, by induction, with `PtnPure`'s `nb_normP`/`nb_zeros`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse
open NautyVerified.Spec.SearchInf (nautyInfinity)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The registers the `ptn` code keeps. -/
structure PtnK (s d : MachineData) : Prop where
  rsp : d.regs.rsp = s.regs.rsp
  df : d.df = s.df
  rbx : d.regs.rbx = s.regs.rbx
  rbp : d.regs.rbp = s.regs.rbp
  r13 : d.regs.r13 = s.regs.r13
  r14 : d.regs.r14 = s.regs.r14
  r15 : d.regs.r15 = s.regs.r15
  rcx : d.regs.rcx = s.regs.rcx
  r8 : d.regs.r8 = s.regs.r8
  rom : d.rom = s.rom

theorem PtnK.trans {s d e : MachineData} (h1 : PtnK s d) (h2 : PtnK d e) : PtnK s e :=
  ⟨h2.rsp.trans h1.rsp, h2.df.trans h1.df, h2.rbx.trans h1.rbx, h2.rbp.trans h1.rbp,
    h2.r13.trans h1.r13, h2.r14.trans h1.r14, h2.r15.trans h1.r15, h2.rcx.trans h1.rcx,
    h2.r8.trans h1.r8, h2.rom.trans h1.rom⟩

theorem PtnK.rfl' (s : MachineData) : PtnK s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem nb_storeInt_congr {m : Mem 64} {a a' : BitVec 64} {k : Nat} {v v' : Int} (h1 : a = a')
    (h2 : v = v') : Mem.storeInt m a k v = Mem.storeInt m a' k v' := by subst h1 h2; rfl

theorem nb_ptn_lo32 (x : Nat) (hx : x < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (x : Int)))) =
      BitVec.ofNat 64 x := lo32_val x hx

/-- The loop's state at the head (`0x404a9f`, index 760) for entry `i`. -/
structure PtnLoopAt (h : Array Nat) (pp : BitVec 64) (n : Nat) (F : Mem 64 → Prop) (i : Nat)
    (s : MachineData) : Prop where
  rax : s.regs.rax.toBitVec = cellAddr 4 pp i
  rdx : s.regs.rdx.toBitVec = cellAddr 4 pp n
  r12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 (nb_zeros h i)
  mem : s.dmem =⋆ CellsAt 4 pp (arrInt (nb_normP h i)) n ⋆ F

/-- The loop's post at index 768. -/
def PtnLoopDone (h : Array Nat) (pp : BitVec 64) (n : Nat) (F : Mem 64 → Prop) (s0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = A 768 ∧ PtnK s0 st.data ∧
    st.data.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 (nb_zeros h n) ∧
    (st.data.dmem =⋆ CellsAt 4 pp (arrInt (nb_normP h n)) n ⋆ F)

theorem nb_arrInt_set (o : Array Nat) {i : Nat} (hi : i < o.size) (v : Nat) :
    arrInt (o.set! i v) = upd (arrInt o) i (v : Int) := by
  funext j
  simp only [arrInt, upd]
  by_cases h : j = i
  · subst h; rw [Array.getElem!_set!_self _ _ _ hi]; simp
  · rw [if_neg h, Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]

theorem nb_ofInt_mul4 (n : Nat) (hn : n < 2 ^ 31) :
    BitVec.ofInt 64 ((n : Int) * ((4 : Nat) : Int)) = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega

theorem nb_lea_val (n : Nat) (hn0 : 0 < n) (hn : n < 2 ^ 31) {pp : BitVec 64} :
    pp + BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (-4 : Int64).toInt = cellAddr 4 pp (n - 1) := by
  have e1 : (BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toInt = n := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  have e2 : BitVec.ofInt 64 ((n : Int) * ((4 : Nat) : Int)) = BitVec.ofNat 64 (4 * n) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
  rw [e1, e2, show BitVec.ofInt 64 (-4 : Int64).toInt = -4#64 by decide]
  simp only [cellAddr]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 4 * (k + 1) = 4 * k + 4 by omega, Nat.add_sub_cancel]
  rw [show BitVec.ofNat 64 (4 * k + 4) = BitVec.ofNat 64 (4 * k) + 4 by
    apply BitVec.eq_of_toNat_eq; simp <;> omega]
  bv_omega

theorem nb_cell_inj {pp : BitVec 64} {n a b : Nat} (hpp : pp.toNat + 4 * n ≤ 2 ^ 47) (ha : a ≤ n)
    (hb : b ≤ n) (e : cellAddr 4 pp a = cellAddr 4 pp b) : a = b := by
  have := congrArg BitVec.toNat e
  simp only [cellAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (a := 4 * a) (by omega), Nat.mod_eq_of_lt (a := 4 * b) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- **Indices 403 to 744.** -/
theorem f403 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (outf : Int)
    (fr : OptF → Int) (Q : Mem 64 → Prop) (sp pp : BitVec 64) (n : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ Q)))
    (hbn : b .n = n) (hn0 : 0 < n) (hn : n < 2 ^ 31)
    (hr14 : s.regs.r14.toBitVec = optA) (hrbx : s.regs.rbx.toBitVec = pp) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 744 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.dmem = s.dmem ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 n ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 n ∧
      st.data.regs.rcx.toBitVec = 0#64 ∧
      st.data.regs.rsi.toBitVec = cellAddr 4 pp (n - 1)) ⟨s, A 403⟩ := by
  have h1 := nautyR.load hm .n
  rw [hbn] at h1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.n = 4 from rfl, sx_val n hn]
  have ho := optR.load (pull3 hm) .defaultptn
  rw [show optVals outf fr OptF.defaultptn = 0 from rfl] at ho
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (optR.width OptF.defaultptn) 0)))
    = 0#64 by decide]
  sym =>
  kstep 4
  tactic =>
  rename_i vt _
  have hvt : vt = 0#32 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
    try decide
  clear_value vt; subst hvt
  simp only [show ((0#32) == BitVec.zero 32) = true from rfl, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · apply BitVec.eq_of_toNat_eq; simp
  · show s.regs.rbx.toBitVec + BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (-4 : Int64).toInt = _
    rw [hrbx, nb_lea_val n hn0 hn]

set_option maxHeartbeats 1000000 in
/-- **Indices 744 to 760**: `ptn[n-1] = 0`; `n > 0`; `numcells = 0`, `i = 0`. -/
theorem ptn_init (s : MachineData) (h : Array Nat) (pp : BitVec 64) (n : Nat) (F : Mem 64 → Prop)
    (hsz : h.size = n) (hn0 : 0 < n) (hn : n < 2 ^ 31) (hpp : pp.toNat + 4 * n ≤ 2 ^ 47)
    (hm : s.dmem =⋆ CellsAt 4 pp (arrInt h) n ⋆ F)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 n) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n)
    (hrbx : s.regs.rbx.toBitVec = pp) (hrsi : s.regs.rsi.toBitVec = cellAddr 4 pp (n - 1)) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 760 ∧ PtnK s st.data ∧
      PtnLoopAt (h.set! (n - 1) 0) pp n F 0 st.data) ⟨s, A 744⟩ := by
  have hi : n - 1 < n := by omega
  have hc := CellsAt.load hm hi
  obtain ⟨F1, hc⟩ := hc
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hc ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, BitVec.ofNat_toNat, hrsi]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 4 pp (n - 1)) 4 ((0 : Nat) : Int) := by
    rw [← hdm]
    refine nb_storeInt_congr ?_ ?_
    · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
        BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, BitVec.ofNat_toNat, hrsi]
    · decide
  subst hdm'
  have hm2 := CellsAt.store hm hi ((0 : Nat) : Int)
  rw [← nb_arrInt_set h (by omega) 0] at hm2
  generalize Mem.storeInt _ _ _ _ = dm at hm2 ⊢
  clear hm hc F1 hsz
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e
    have := congrArg BitVec.toNat e; simp [BitVec.zero] at this; omega
  have hms : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrax]
    apply BitVec.eq_of_toNat_eq; simp
  clear_value vt; subst hvt
  simp only [hz, hms]
  sym =>
  kstep 1
  tactic =>
  simp only [hz, hms, Bool.false_eq_true, Bool.or_false, Bool.false_or, bne_self_eq_false,
    Bool.bne_false, ↓reduceIte, Bool.not_false, ite_false]
  sym =>
  kstep 5
  tactic =>
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, hm2⟩
  · simp [cellAddr, hrbx]
  · have e8 : (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r8.toNat)).toInt = (n : Int) := by
      have : s.regs.r8.toNat = n := by
        rw [← UInt64.toNat_toBitVec, hr8]; simp; omega
      rw [this, BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
    simp only [address_size, ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, e8, nb_ofInt_mul4 n hn, ofInt_disp_zero, BitVec.add_zero, hrbx, cellAddr]
  · simp (config := { zetaDelta := true }) [nb_zeros]

set_option maxHeartbeats 1000000 in
/-- The loop tail at index 756 (`0x404a96`): `++i`, `i == n` exits to index 768. -/
theorem ptn_tail (h : Array Nat) (pp : BitVec 64) (n : Nat) (F : Mem 64 → Prop) (s0 s : MachineData)
    (i : Nat) (hi : i < n) (hn : n < 2 ^ 31) (hpp : pp.toNat + 4 * n ≤ 2 ^ 47) (hk : PtnK s0 s)
    (hrax : s.regs.rax.toBitVec = cellAddr 4 pp i) (hrdx : s.regs.rdx.toBitVec = cellAddr 4 pp n)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 (nb_zeros h (i + 1)))
    (hm : s.dmem =⋆ CellsAt 4 pp (arrInt (nb_normP h (i + 1))) n ⋆ F)
    (K : ∀ s', i + 1 < n → PtnK s0 s' → PtnLoopAt h pp n F (i + 1) s' →
      Eventually (step1 chunk025.toExecutable) (PtnLoopDone h pp n F s0) ⟨s', A 760⟩) :
    Eventually (step1 chunk025.toExecutable) (PtnLoopDone h pp n F s0) ⟨s, A 756⟩ := by
  sym =>
  kstep 4
  tactic =>
  rename_i vax _ vz _
  have hvax : vax = cellAddr 4 pp (i + 1) := by
    simp (config := { zetaDelta := true }) only [hrax, cellAddr]; bv_omega
  have hvz : vz = cellAddr 4 pp n - cellAddr 4 pp (i + 1) := by
    simp (config := { zetaDelta := true }) only [vz, hvax, hrdx, BitVec.setWidth_eq,
      Nat.shiftRight_zero, BitVec.ofNat_toNat]
  clear_value vz vax; subst hvz hvax
  by_cases he : i + 1 = n
  · have hc : (cellAddr 4 pp n - cellAddr 4 pp (i + 1) == BitVec.zero 64) = true := by
      rw [he]; simp [BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine .done _ ⟨rfl, hk.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    all_goals first | (rw [← he]; exact hr12) | (rw [← he]; exact hm) | (subst he; assumption)
  · have hc : (cellAddr 4 pp n - cellAddr 4 pp (i + 1) == BitVec.zero 64) = false := by
      rw [cond_z64, decide_eq_false_iff_not]; intro e
      exact he (nb_cell_inj hpp (by omega) (by omega) e).symm
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine K _ (by omega) ?_ ?_
    · exact hk.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, hrdx, hr12, hm⟩

set_option maxHeartbeats 1000000 in
/-- One pass of the loop body from the head (index 760). -/
theorem ptn_body (h : Array Nat) (pp : BitVec 64) (n : Nat) (F : Mem 64 → Prop) (s0 s : MachineData)
    (i : Nat) (hi : i < n) (hn : n < 2 ^ 31) (hpp : pp.toNat + 4 * n ≤ 2 ^ 47) (hsz : h.size = n)
    (hsm : ∀ j < n, h[j]! < 2 ^ 31) (hk : PtnK s0 s) (hL : PtnLoopAt h pp n F i s)
    (K : ∀ s', i + 1 < n → PtnK s0 s' → PtnLoopAt h pp n F (i + 1) s' →
      Eventually (step1 chunk025.toExecutable) (PtnLoopDone h pp n F s0) ⟨s', A 760⟩) :
    Eventually (step1 chunk025.toExecutable) (PtnLoopDone h pp n F s0) ⟨s, A 760⟩ := by
  obtain ⟨hrax, hrdx, hr12, hm⟩ := hL
  have hv : arrInt (nb_normP h i) i = ((h[i]! : Nat) : Int) := by
    simp only [arrInt]; rw [nb_normP_at h (by omega)]
  obtain ⟨F1, hc⟩ := CellsAt.load hm hi
  rw [hv] at hc
  have hhi := hsm i hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hc ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, BitVec.ofNat_toNat, hrax]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [nb_ptn_lo32 _ hhi]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 h[i]! := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  clear_value vt; subst hvt
  by_cases hz : h[i]! = 0
  · have hc0 : (BitVec.ofNat 32 h[i]! == BitVec.zero 32) = true := by rw [hz]; rfl
    simp only [hc0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i v12 _
    refine ptn_tail h pp n F s0 _ i hi hn hpp (hk.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      hrax hrdx ?_ ?_ K
    · show (BitVec.setWidth 64 v12).setWidth 32 = _
      simp (config := { zetaDelta := true }) only [v12, BitVec.setWidth_eq, nb_zeros_succ, hz,
        ↓reduceIte, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le]
      rw [hr12]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    · rw [nb_normP_eq h hz]; exact hm
  · have hc0 : (BitVec.ofNat 32 h[i]! == BitVec.zero 32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e
      have := congrArg BitVec.toNat e; simp [BitVec.zero] at this; omega
    simp only [hc0, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine sep_at_eq hc ?_
      simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
        BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, BitVec.ofNat_toNat, hrax]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
    have hdm' : dm = Mem.storeInt s.dmem (cellAddr 4 pp i) 4 (nautyInfinity : Int) := by
      rw [← hdm]
      refine nb_storeInt_congr ?_ ?_
      · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
          BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, BitVec.ofNat_toNat, hrax]
      · decide
    subst hdm'
    have hm2 := CellsAt.store hm hi (nautyInfinity : Int)
    rw [nb_arrInt_normP_ne h (by omega) hz] at hm2
    generalize Mem.storeInt _ _ _ _ = dm at hm2 ⊢
    refine ptn_tail h pp n F s0 _ i hi hn hpp (hk.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      hrax hrdx ?_ hm2 K
    rw [nb_zeros_succ, if_neg hz, Nat.add_zero]; exact hr12

theorem ptn_loop (h : Array Nat) (pp : BitVec 64) (n : Nat) (F : Mem 64 → Prop) (s0 : MachineData)
    (hn : n < 2 ^ 31) (hpp : pp.toNat + 4 * n ≤ 2 ^ 47) (hsz : h.size = n)
    (hsm : ∀ j < n, h[j]! < 2 ^ 31) :
    ∀ d i (s : MachineData), n - i = d → i < n → PtnK s0 s → PtnLoopAt h pp n F i s →
      Eventually (step1 chunk025.toExecutable) (PtnLoopDone h pp n F s0) ⟨s, A 760⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro i s hd hi hk hL
  exact ptn_body h pp n F s0 s i hi hn hpp hsz hsm hk hL
    (fun s' hi' hk' hL' => ih (n - (i + 1)) (by omega) (i + 1) s' rfl hi' hk' hL')

/-- **Indices 744 to 768** on the harness's `ptn`: afterwards `ptn = initPtn n NAUTY_INFINITY ends`
and `numcells = |ends|` (`r12d`). -/
theorem ptn_seg (s : MachineData) (ends : List Nat) (pp : BitVec 64) (n : Nat) (F : Mem 64 → Prop)
    (hn0 : 0 < n) (hn : n < 2 ^ 31) (hpp : pp.toNat + 4 * n ≤ 2 ^ 47)
    (hsort : ends.Pairwise (· < ·)) (hlt : ∀ e ∈ ends, e < n) (hlast : n - 1 ∈ ends)
    (hm : s.dmem =⋆ CellsAt 4 pp (arrInt (harnessPtn n ends)) n ⋆ F)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 n) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n)
    (hrbx : s.regs.rbx.toBitVec = pp) (hrsi : s.regs.rsi.toBitVec = cellAddr 4 pp (n - 1)) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 768 ∧ PtnK s st.data ∧
      st.data.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 ends.length ∧
      (st.data.dmem =⋆ CellsAt 4 pp (arrInt (Hex.GraphIso.Nauty.initPtn n nautyInfinity ends)) n ⋆ F))
      ⟨s, A 744⟩ := by
  have hsz : (harnessPtn n ends).size = n := by simp [harnessPtn]
  refine eventually_trans _ _ _ _ (ptn_init s _ pp n F hsz hn0 hn hpp hm hrax hr8 hrbx hrsi) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hk1, hL1⟩
  simp only at hpc1; subst hpc1
  have hsm : ∀ j < n, (nb_ptn1 n ends)[j]! < 2 ^ 31 := by
    intro j hj; rw [nb_ptn1_get hlast hj]; split <;> omega
  refine eventually_weaken _ _ _ _ ?_
    (ptn_loop (nb_ptn1 n ends) pp n F s1 hn hpp (nb_ptn1_size n ends) hsm (n - 0) 0 s1 rfl hn0
      (PtnK.rfl' s1) hL1)
  rintro ⟨s2, pc2⟩ ⟨hpc2, hk2, hr12, hm2⟩
  refine ⟨hpc2, hk1.trans hk2, ?_, ?_⟩
  · rw [hr12, nb_zeros_ptn1 hsort hlt hlast]
  · rw [nb_normP_ptn1 hlast] at hm2; exact hm2

end

end Track4.Sp.Fn.NautyBody
