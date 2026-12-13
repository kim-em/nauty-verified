import Track4.Sp.Fn.Sortindirect.PartRunL

/-!
# `sortindirect`'s right block swap: `RunRB` (idx 147 → 223)

The swap of `[b, b + right)` with `[s0 + nn - right, s0 + nn)`, `right = min dc (s0 + nn - d)`: the scalar loop
`L407f88` (`rr_sc_entry`), the 16-byte loop `L407b70` (`rr_q_loop`, `rr_q_tail`), the 2-wide step `L407bb2`
(`rr_two`, 64-bit GPR moves) and the last cell `L407be1` (`rr_one1`); the prefix `rr_pre*`, the dispatch `rr_sw`,
and `runr_b : RunRB P`. Same structure as `PartRunL`; `Kq` lists the registers kept.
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

/-- The registers kept by the right block swap (idx 147 → 223). -/
def Kq (s st : MachineData) : Prop :=
  st.regs.rsp = s.regs.rsp ∧ st.df = s.df ∧ st.regs.r12 = s.regs.r12 ∧ st.regs.r13 = s.regs.r13 ∧
    st.regs.r15 = s.regs.r15 ∧ st.regs.r9 = s.regs.r9 ∧ st.regs.r14 = s.regs.r14 ∧
    st.regs.r10 = s.regs.r10 ∧ st.regs.r11 = s.regs.r11

theorem Kq.trans {s t u : MachineData} (h1 : Kq s t) (h2 : Kq t u) : Kq s u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9⟩

def SwQ (s0 : MachineData) (p : BitVec 64) (N : Nat) (R : Mem 64 → Prop) (y : Array Nat)
    (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R) ∧ Kq s0 st

/-- The scalar swap loop's head `L407f90` after `t` swaps. -/
def RScI (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop) (i j k t : Nat)
    (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j t x)) N ⋆ R) ∧ Kq s0 st ∧
    st.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * (i + t)) ∧
    st.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * (j + t)) ∧
    st.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * (i + k))

section Blocks
variable [WellFormedLayout sortindirectProg]

theorem leaR2 (a : UInt64) (p : BitVec 64) (i k : Nat) (ha : a.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hk : k < 2 ^ 31) :
    BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
        BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 k).toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = p + BitVec.ofNat 64 (4 * (i + k)) :=
  leaR a ⟨BitVec.ofNat 64 k⟩ p i k ha rfl hk

set_option maxHeartbeats 2000000 in
theorem rr_sc_body (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k t : Nat) (hij : i + k ≤ j) (hjN : j + k ≤ N) (htk : t < k) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j t x)) N ⋆ R) (hkp : Kq s0 s)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * (i + t)))
    (hax : s.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * (j + t)))
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * (i + k))) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      (st.pc = sortindirectProg.toExecutable.addrOf 491 ∧ t + 1 < k ∧ RScI s0 p x N R i j k (t + 1) st.data) ∨
      (st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ SwQ s0 p N R (swapRun i j k x) st.data))
      ⟨s, sortindirectProg.toExecutable.addrOf 491⟩ := by
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := j + t) (k := 1) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := i + t) (k := 1) (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      exact hax.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      exact hdx.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  kstep 1
  tactic =>
  rename_i vdx ssi vax scx
  have hvdx : vdx = p + BitVec.ofNat 64 (4 * (i + t + 1)) := by
    simp (config := { zetaDelta := true }) only [hdx, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]; exact m4_of p (i + t)
  have hvax : vax = p + BitVec.ofNat 64 (4 * (j + t + 1)) := by
    simp (config := { zetaDelta := true }) only [hax, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]; exact m4_of p (j + t)
  clear_value vdx vax; subst hvdx hvax
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (addrM4 p (i + t)).symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, addrM4, rdw']
  have hy := swapRun_size i j t x
  have m1 := blk_store hmem (i := i + t) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt (swapRun i j t x)) (j + t)
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + t) (k := 1) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      exact (addrM4 p (j + t)).symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, addrM4, rdw']
  have m2 := blk_store m1 (i := j + t) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt (swapRun i j t x)) (i + t)
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  rw [ovl_swap _ (i + t) (j + t) 1 (by omega) (by omega) (by omega), ← swapRun_add] at m2
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : (vz == BitVec.zero 64) = decide (k = t + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdi]
    rw [z64c p (i + k) (i + t + 1) (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases hk1 : k = t + 1
  · simp only [hk1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    subst hk1
    exact .done _ (Or.inr ⟨rfl, m2, hkp⟩)
  · simp only [hk1, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, m2, hkp, rfl, rfl, hdi⟩)

theorem rr_sc_loop (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k : Nat) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) : ∀ n t s, k = t + n + 1 → RScI s0 p x N R i j k t s →
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ SwQ s0 p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 491⟩ := by
  intro n
  induction n with
  | zero =>
    intro t s hk ⟨hm, hkp, hdx, hax, hdi⟩
    refine eventually_weaken _ _ _ _ ?_ (rr_sc_body s0 s p x N R i j k t hij hjN (by omega) hN hpN hm hkp hdx hax hdi)
    rintro st (⟨_, hlt, _⟩ | h)
    · omega
    · exact h
  | succ n ih =>
    intro t s hk ⟨hm, hkp, hdx, hax, hdi⟩
    refine eventually_trans _ _ _ _ (rr_sc_body s0 s p x N R i j k t hij hjN (by omega) hN hpN hm hkp hdx hax hdi) ?_
    rintro ⟨d, pc⟩ (⟨hpc, _, hI⟩ | ⟨hpc, hP⟩)
    · simp only at hpc; subst hpc
      exact ih (t + 1) d (by omega) hI
    · exact .done _ ⟨hpc, hP⟩

theorem rr_one1 (s : MachineData) (p : BitVec 64) (y : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (u v : Nat) (huv : u + 1 ≤ v) (hvN : v + 1 ≤ N) (hN : y.size = N)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R)
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * u))
    (hax : s.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * v)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ SwQ s p N R (swapRun u v 1 y) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 218⟩ := by
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := u) (k := 1) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := v) (k := 1) (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      exact hsi.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      exact hax.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      exact hsi.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, rdw', hsi, hax]
  have m1 := blk_store hmem (i := u) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt y) v
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := v) (k := 1) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      exact hax.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, rdw', hax]
  have m2 := blk_store m1 (i := v) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt y) u
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  rw [ovl_swap _ u v 1 (by omega) (by omega) (by omega)] at m2
  exact .done _ ⟨rfl, m2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

set_option maxHeartbeats 2000000 in
/-- `L407f88` (idx 488): the scalar block swap. -/
theorem rr_sc_entry (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hax : s.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 k) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ SwQ s p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 488⟩ := by
  sym => kstep 0; kstep 1; tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  rw [leaR _ _ p i k hdx hbx hk31]
  sym => kstep 1; tactic =>
  exact rr_sc_loop s p x N R i j k hij hjN hN hpN (k - 1) 0 _ (by omega)
    ⟨hmem, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [hdx, Nat.add_zero], by rw [hax, Nat.add_zero], rfl⟩

set_option maxHeartbeats 2000000 in
/-- `L407bb2` (idx 202): the 2-wide swap of cells `i + q`, `j + q` (64-bit GPR moves), then maybe one more. -/
theorem rr_two (s : MachineData) (p : BitVec 64) (y : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k q z : Nat) (hq : q + 2 ≤ k) (hk3 : k ≤ q + 3) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : y.size = N)
    (hk31 : k < 2 ^ 31) (hzj : z ≤ j) (hjz : j - z + q < 2 ^ 31) (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 q) (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (j - z))
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * z))
    (h8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (k - q))
    (hax : s.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * (j + q)))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * (i + q))) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ SwQ s p N R (swapRun (i + q) (j + q) (k - q) y) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 202⟩ := by
  sym => kstep 0; kstep 1; tactic =>
  rename_i vd _
  have hvd : vd = BitVec.ofNat 64 (j - z + q) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdi, hbx]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  clear_value vd; subst hvd
  sym => kstep 1; kstep 1; tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  rw [leaR _ _ p i q hdx hbx (by omega), leaR2 _ p z (j - z + q) h13 hjz, show z + (j - z + q) = j + q by omega]
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := i + q) (k := 2) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := j + q) (k := 2) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  try simp only [movq_int]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, add_ofInt0,
    BitVec.ofNat_toNat]
  have m1 := blk_store hmem (i := i + q) (k := 2) (by omega) (by omega) 8 rfl _ (arrInt y) (j + q)
    (Memcpy.toBytes_ofInt_ofBytes 8 _ (blk_length (arrInt y) (j + q) 2))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + q) (k := 2) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0]
  have m2 := blk_store m1 (i := j + q) (k := 2) (by omega) (by omega) 8 rfl _ (arrInt y) (i + q)
    (Memcpy.toBytes_ofInt_ofBytes 8 _ (blk_length (arrInt y) (i + q) 2))
  rw [ovl_swap _ (i + q) (j + q) 2 (by omega) (by omega) (by omega)] at m2
  sym => kstep 1; kstep 1; tactic =>
  rename_i va _
  have hva : va = 2#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw', e32 h8]
    rcases (show k - q = 2 ∨ k - q = 3 by omega) with h | h <;> rw [h] <;> decide
  clear_value va; subst hva
  sym => kstep 1; kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False']
  sym => kstep 0; tactic =>
  simp only [BitVec.ofNat_toNat, ite_True', ↓reduceIte, show (2#64 <<< 2 : BitVec 64) = 8#64 by decide]
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i vc sc vd sd
  have hvc : vc = p + BitVec.ofNat 64 (4 * (j + q + 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hax]
    first | exact add8 p (j + q) | (rw [BitVec.add_comm]; exact add8 p (j + q))
  have hvd : vd = p + BitVec.ofNat 64 (4 * (i + q + 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hsi]
    first | exact add8 p (i + q) | (rw [BitVec.add_comm]; exact add8 p (i + q))
  clear_value vc vd; subst hvc hvd
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : (vz == BitVec.zero 32) = decide (k - q = 2) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      e32 h8]
    rw [Track4.cond_z32, h8]
    rcases (show k - q = 2 ∨ k - q = 3 by omega) with h | h <;> rw [h] <;> decide
  clear_value vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases h2 : k - q = 2
  · simp only [h2, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, m2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h3 : k - q = 3 := by omega
    refine eventually_weaken _ _ _ _ ?_ (rr_one1 _ p _ N R (i + q + 2) (j + q + 2) (by omega) (by omega)
      (by rw [swapRun_size]; exact hN) m2 rfl rfl)
    rintro st ⟨hpc, hm, hkp⟩
    refine ⟨hpc, ?_, Kq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp⟩
    rw [h3, show 3 = 2 + 1 from rfl, swapRun_add]; exact hm


end Blocks

/-- The right 16-byte loop's head `L407b70` after `t` chunks. -/
def RQI (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop) (i j m t : Nat)
    (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j (4 * t) x)) N ⋆ R) ∧ Kq s0 st ∧
    st.regs.r8.toBitVec = BitVec.ofNat 64 (16 * t) ∧ st.regs.rbx.toBitVec = BitVec.ofNat 64 (16 * m) ∧
    st.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * i) ∧ st.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j) ∧
    st.regs.rcx = s0.regs.rcx ∧ st.regs.rax = s0.regs.rax ∧ st.regs.rdi = s0.regs.rdi

section Blocks
variable [WellFormedLayout sortindirectProg]
use_sort_avx

set_option maxHeartbeats 2000000 in
theorem rr_q_body (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j m t : Nat) (hij : i + 4 * m ≤ j) (hjN : j + 4 * m ≤ N) (htm : t < m) (hm : m < 2 ^ 30) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (hI : RQI s0 p x N R i j m t s) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      (st.pc = sortindirectProg.toExecutable.addrOf 182 ∧ t + 1 < m ∧ RQI s0 p x N R i j m (t + 1) st.data) ∨
      (st.pc = sortindirectProg.toExecutable.addrOf 190 ∧ t + 1 = m ∧ RQI s0 p x N R i j m (t + 1) st.data))
      ⟨s, sortindirectProg.toExecutable.addrOf 182⟩ := by
  obtain ⟨hmem, hkp, h8, hbx, hdx, hsi, hcx, hax, hdi⟩ := hI
  have hy := swapRun_size i j (4 * t) x
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := i + 4 * t) (k := 4) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := j + 4 * t) (k := 4) (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      rw [hdx, h8, idx16 p i t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      rw [hsi, h8, idx16 p j t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rw [hdx, h8, idx16 p i t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [xmm_int]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, add_ofInt0,
    BitVec.ofNat_toNat, hdx, h8, hsi, idx16 p i t (by omega), idx16 p j t (by omega)]
  have m1 := blk_store hmem (i := i + 4 * t) (k := 4) (by omega) (by omega) 16 rfl _ (arrInt (swapRun i j (4 * t) x))
    (j + 4 * t) (Memcpy.toBytes_ofInt_ofBytes 16 _ (blk_length (arrInt (swapRun i j (4 * t) x)) (j + 4 * t) 4))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + 4 * t) (k := 4) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rw [hsi, h8, idx16 p j t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [xmm_int]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, hsi, h8, idx16 p j t (by omega)]
  have m2 := blk_store m1 (i := j + 4 * t) (k := 4) (by omega) (by omega) 16 rfl _ (arrInt (swapRun i j (4 * t) x))
    (i + 4 * t) (Memcpy.toBytes_ofInt_ofBytes 16 _ (blk_length (arrInt (swapRun i j (4 * t) x)) (i + 4 * t) 4))
  rw [ovl_swap _ (i + 4 * t) (j + 4 * t) 4 (by omega) (by omega) (by omega), ← swapRun_add,
    show 4 * t + 4 = 4 * (t + 1) by omega] at m2
  sym => kstep 1; kstep 1; tactic =>
  rename_i vd sd vz sz
  have hvd : vd = BitVec.ofNat 64 (16 * (t + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h8]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hz : (vz == BitVec.zero 64) = decide (m = t + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hbx, hvd]
    rw [Track4.cond_z64]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value vz; clear_value vd; subst hvd
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases hm1 : m = t + 1
  · simp only [decide_eq_true hm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, hm1.symm, m2, hkp, rfl, hbx, hdx, hsi, hcx, hax, hdi⟩)
  · simp only [decide_eq_false hm1, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, m2, hkp, rfl, hbx, hdx, hsi, hcx, hax, hdi⟩)


theorem rr_q_loop (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j m : Nat) (hij : i + 4 * m ≤ j) (hjN : j + 4 * m ≤ N) (hm : m < 2 ^ 30) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) :
    ∀ n t s, m = t + n + 1 → RQI s0 p x N R i j m t s →
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 190 ∧ RQI s0 p x N R i j m m st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 182⟩ := by
  intro n
  induction n with
  | zero =>
    intro t s hk hI
    refine eventually_weaken _ _ _ _ ?_ (rr_q_body s0 s p x N R i j m t hij hjN (by omega) hm hN hpN hI)
    rintro st (⟨_, hlt, _⟩ | ⟨hpc, he, hI'⟩)
    · omega
    · rw [he] at hI'; exact ⟨hpc, hI'⟩
  | succ n ih =>
    intro t s hk hI
    refine eventually_trans _ _ _ _ (rr_q_body s0 s p x N R i j m t hij hjN (by omega) hm hN hpN hI) ?_
    rintro ⟨d, pc⟩ (⟨hpc, _, hI'⟩ | ⟨hpc, he, hI'⟩)
    · simp only at hpc; subst hpc
      exact ih (t + 1) d (by omega) hI'
    · omega


set_option maxHeartbeats 2000000 in
/-- idx 190 → 223: after `m = k / 4` chunks, the remaining `k - 4 m` cells. -/
theorem rr_q_tail (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k m z : Nat) (hm : m = k / 4) (h4 : 4 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N)
    (hN : x.size = N) (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hzj : z ≤ j) (hjz : j - z + k < 2 ^ 31)
    (hcx0 : s0.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hax0 : s0.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hdi0 : s0.regs.rdi.toBitVec = BitVec.ofNat 64 (j - z))
    (h130 : s0.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * z))
    (hI : RQI s0 p x N R i j m m s) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ SwQ s0 p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 190⟩ := by
  obtain ⟨hmem, hkp, h8, hbx, hdx, hsi, hcx', hax', hdi'⟩ := hI
  have hsis : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k := by rw [hcx', hcx0]
  have hcx : s.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * j) := by rw [hax', hax0]
  have h13' : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * i) := hdx
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (4 * m) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw', e32 hsis, rdw]
    rw [hm]; exact andm4c k (by omega)
  clear_value va; subst hva
  sym => kstep 1; kstep 1; tactic =>
  have h4m : 4 * m < 2 ^ 31 := by omega
  simp only [address_size, Int64.reduceToInt, BitVec.ofNat_toNat, BitVec.setWidth_eq, zx64 _ (show 4 * m < 2 ^ 32 by omega),
    tw32, toInt64_ofNat (show 4 * m < 2 ^ 63 by omega)]
  rw [l4nn _ h4m]
  sym => kstep 1; kstep 1; tactic =>
  rename_i vc sc vd sd
  have hvc : vc = p + BitVec.ofNat 64 (4 * (j + 4 * m)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hcx]
    first | exact addq p j m | (rw [BitVec.add_comm]; exact addq p j m)
  have hvd : vd = p + BitVec.ofNat 64 (4 * (i + 4 * m)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h13']
    first | exact addq p i m | (rw [BitVec.add_comm]; exact addq p i m)
  clear_value vc vd; subst hvc hvd
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : (vz == BitVec.zero 32) = decide (4 * m = k) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      e32 hsis, hsis]
    rw [Track4.cond_z32]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; subst h; simp
  clear_value vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases he : 4 * m = k
  · simp only [decide_eq_true he, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [← he]
    exact .done _ ⟨rfl, hmem, Kq.trans hkp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; kstep 1; kstep 1; tactic =>
    rename_i vs ss vo so
    have hvs : vs = BitVec.ofNat 32 (k - 4 * m) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        e32 hsis, hsis]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    clear_value vs; subst hvs
    have ho : (vo == BitVec.zero 32) = decide (k - 4 * m = 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        rdw]
      rw [Track4.cond_z32]; simp only [decide_eq_decide]
      constructor
      · intro h; have := congrArg BitVec.toNat h; simp at this; omega
      · intro h; rw [h]
    clear_value vo
    sym => kstep 1; tactic =>
    simp only [ho]
    have hy := swapRun_size i j (4 * m) x
    by_cases h1 : k - 4 * m = 1
    · simp only [decide_eq_true h1, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (rr_one1 _ p _ N R (i + 4 * m) (j + 4 * m) (by omega) (by omega)
        (by rw [hy]; exact hN) hmem rfl rfl)
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, Kq.trans hkp (Kq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp')⟩
      rw [show k = 4 * m + 1 by omega, swapRun_add]; exact hm'
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (rr_two _ p _ N R i j k (4 * m) z (by omega) (by omega) hij hjN
        (by rw [hy]; exact hN) hk31 hzj (by omega) hpN hmem rfl h13' (by rw [hdi', hdi0]) (by rw [hkp.2.2.2.1, h130])
        (by simp only [rdw', BitVec.ofNat_toNat, BitVec.setWidth_eq, zx64 _ (show k - 4 * m < 2 ^ 32 by omega), tw32]) rfl rfl)
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, Kq.trans hkp (Kq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp')⟩
      rw [show k = 4 * m + (k - 4 * m) by omega, swapRun_add]; exact hm'



set_option maxHeartbeats 2000000 in
/-- idx 172 → 223 (alias test passed): `right = 1` → scalar loop, `right ≤ 3` → `L407fe7`, else the 16-byte loop. -/
theorem rr_sw172 (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k z : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hzj : z ≤ j) (hjz : j - z + k < 2 ^ 31)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hax : s.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 k) (hdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (j - z))
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * z)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ SwQ s p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 172⟩ := by
  sym => kstep 1; tactic =>
  rename_i vo so
  have ho : (vo == BitVec.zero 32) = decide (k = 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      rdw, e32 hcx, hcx]
    rw [Track4.cond_z32]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value vo
  sym => kstep 1; tactic =>
  simp only [ho]
  by_cases h1 : k = 1
  · simp only [decide_eq_true h1, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rr_sc_entry _ p x N R i j k hk hk31 hij hjN hN hpN hmem hdx hax hbx)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', Kq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
  · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; kstep 1; tactic =>
    rename_i vt st
    have hle : ((st.sf != st.of) || st.zf) = decide (k ≤ 3) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        rdw, e32 hcx, hcx]
      exact cond_le3 k hk31
    clear_value st vt
    sym => kstep 1; tactic =>
    simp only [hle]
    by_cases h3 : k ≤ 3
    · simp only [decide_eq_true h3, ↓reduceIte]
      sym => kstep 0; kstep 1; kstep 1; kstep 1; tactic =>
      rename_i vx _
      have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
      clear_value vx; subst hvx
      refine eventually_weaken _ _ _ _ ?_ (rr_two _ p x N R i j k 0 z (by omega) (by omega) hij hjN hN hk31 hzj
        (by omega) hpN hmem rfl hdx hdi h13 (by simp only [rdw', e32 hcx, Nat.sub_zero]) (by rw [hax, Nat.add_zero])
        (by rw [hdx, Nat.add_zero]))
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, Kq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
      simpa using hm'
    · simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; kstep 1; kstep 1; tactic =>
      rename_i vx _ cnt
      have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False', ite_True']
      sym => kstep 0; tactic =>
      have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
      clear_value vx; subst hvx
      simp only [e32 hcx, zx64 _ (show k < 2 ^ 32 by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq, tw32,
        ushr2 k (by omega), zx64 _ (show k / 4 < 2 ^ 32 by omega)]
      sym => kstep 1; tactic =>
      rename_i cnt
      have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False']
      sym => kstep 0; tactic =>
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, shl4q (k / 4) (by omega), ↓reduceIte]
      sym => kstep 0; kstep 1; tactic =>
      refine eventually_trans _ _ _ _ (rr_q_loop _ p x N R i j (k / 4) (by omega) (by omega) (by omega) hN hpN
        (k / 4 - 1) 0 _ (by omega) ⟨by rw [Nat.mul_zero, swapRun_zero]; exact hmem,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hdx, hsi, rfl, rfl, rfl⟩) ?_
      rintro ⟨d, pc⟩ ⟨hpc, hI⟩
      simp only at hpc; subst hpc
      refine eventually_weaken _ _ _ _ ?_ (rr_q_tail _ d p x N R i j k (k / 4) z rfl (by omega) hk31 hij hjN hN hpN
        hzj hjz hcx hax hdi h13 hI)
      rintro st ⟨hpc, hm', hkp'⟩
      exact ⟨hpc, hm', Kq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩

end Blocks
/-! ## The prefix (idx 147 → 165), the dispatch at idx 165, and `runr_b` -/

theorem rr_lea32m1 (X : BitVec 64) (n : Nat) (hX : X.setWidth 32 = BitVec.ofNat 32 n) (hn : 1 ≤ n) (hn' : n < 2 ^ 32) :
    BitVec.setWidth 32 (X + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-1)) = BitVec.ofNat 32 (n - 1) := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (-1) = -1#64 from rfl, BitVec.add_zero,
    ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  have := X.isLt
  have h2 := congrArg BitVec.toNat hX
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_sub] at h2 ⊢
  omega

theorem sarm1 (X : BitVec 64) (w : Nat) (hX : X + 4 = BitVec.ofNat 64 (4 * w)) (hw : 4 * w < 2 ^ 62) :
    X.sshiftRight 2 = BitVec.ofNat 64 w - 1 := by
  generalize hY : BitVec.ofNat 64 (4 * w) = Y at hX
  have e : X = Y - 4 := by bv_omega
  subst e
  by_cases h0 : w = 0
  · subst h0
    rw [← hY]; decide
  · have e : Y - 4 = BitVec.ofNat 64 (4 * (w - 1)) := by
      rw [← hY]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    rw [e, sar2 _ (by omega)]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem subw32 (n w : Nat) (hw : w ≤ n) (hn : n < 2 ^ 31) (hn1 : 1 ≤ n) :
    BitVec.ofNat 32 (n - 1) - BitVec.setWidth 32 (BitVec.ofNat 64 w - 1) = BitVec.ofNat 32 (n - w) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_setWidth]
  omega

theorem part_of_pt (P : Par) (a : Array Nat) (s0 nn : Nat) (x : Array Nat) (aa b c d : Nat)
    (hpt : PT P a s0 nn = (x, aa, b, c, d)) :
    partition a P.Y s0 nn =
      (swapRun b (s0 + nn - min (d - c) (s0 + nn - d)) (min (d - c) (s0 + nn - d))
        (swapRun s0 (b - min (aa - s0) (b - aa)) (min (aa - s0) (b - aa)) x), b - aa, d - c) := by
  rw [partition_eq]
  show partFinish s0 nn (PT P a s0 nn) = _
  rw [hpt]; rfl

theorem psb_kq {P : Par} {s0 nn : Nat} {rest : List (Nat × Nat)} {y : Array Nat} {ba dc : Nat}
    {s st : MachineData} (h : PSb P s0 nn rest y ba dc s) (hk : Kq s st) (hm : st.dmem = s.dmem) :
    PSb P s0 nn rest y ba dc st :=
  psb_of h hk.1 hk.2.1 hk.2.2.1 hm hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 2000000 in
theorem rr_pre1 (s : MachineData) (p : BitVec 64) (s0 nn d : Nat) (hnn : nn < 2 ^ 31) (hn1 : 1 ≤ nn) (hd1 : s0 ≤ d)
    (hpN : p.toNat + 4 * d < 2 ^ 64)
    (hax : s.regs.rax.toBitVec + 4 = p + BitVec.ofNat 64 (4 * d))
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * s0))
    (h15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 nn) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 150 ∧ st.data.dmem = s.dmem ∧ Kq s st.data ∧
        st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (nn - 1) ∧
        st.data.regs.rax.toBitVec + 4 = BitVec.ofNat 64 (4 * (d - s0)))
      ⟨s, sortindirectProg.toExecutable.addrOf 147⟩ := by
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i va sa
  have hva : va + 4 = BitVec.ofNat 64 (4 * (d - s0)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show s.regs.rax.toBitVec - s.regs.r13.toBitVec + 4 = (s.regs.rax.toBitVec + 4) - s.regs.r13.toBitVec by
      bv_omega, hax, h13]
    exact subP p s0 d hd1 hpN
  clear_value va sa
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
  rw [rr_lea32m1 _ nn h15 hn1 (by omega), zx64 _ (by omega)]
  exact .done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, tw32 _, hva⟩

set_option maxHeartbeats 2000000 in
theorem rr_pre2 (s : MachineData) (p : BitVec 64) (s0 nn w dc : Nat) (hnn : nn < 2 ^ 31) (hn1 : 1 ≤ nn) (hw : w ≤ nn)
    (hdc : dc ≤ nn)
    (hax : s.regs.rax.toBitVec + 4 = BitVec.ofNat 64 (4 * w))
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (nn - 1))
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * s0))
    (h15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 nn)
    (h11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 dc) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 159 ∧ st.data.dmem = s.dmem ∧ Kq s st.data ∧
        st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (min dc (nn - w)) ∧
        st.data.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * (s0 + (nn - min dc (nn - w)))) ∧
        (st.data.status.sf != st.data.status.of || st.data.status.zf) = decide (min dc (nn - w) = 0))
      ⟨s, sortindirectProg.toExecutable.addrOf 150⟩ := by
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sarm1 _ w hax (by omega)]
  sym => kstep 1; tactic =>
  rename_i vc sc
  have hvc : vc = BitVec.ofNat 32 (nn - w) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw2, hcx]
    exact subw32 nn w hw hnn hn1
  clear_value vc sc; subst hvc
  sym => kstep 1; kstep 1; tactic =>
  rename_i vq sq
  have hvq : vq = BitVec.ofNat 32 (nn - w) - BitVec.ofNat 32 dc := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw2, rdw',
      h11, sw32_ofNat]
  clear_value vq; subst hvq
  sym => kstep 1; tactic =>
  rename_i wv
  have hwv : wv = BitVec.ofNat 32 (min dc (nn - w)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', BitVec.setWidth_eq,
      sw32_ofNat, h11]
    rw [cm_g (show nn - w < 2 ^ 31 by omega) (show dc < 2 ^ 31 by omega), ite32]
    congr 1; rw [Nat.min_def]; split <;> split <;> omega
  clear_value wv; subst hwv
  have hrt : min dc (nn - w) ≤ nn := by omega
  sym => kstep 1; tactic =>
  rename_i vs ss
  have hvs : vs = BitVec.ofNat 32 (nn - min dc (nn - w)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw2, rdw',
      rdw, e32 h15]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  clear_value vs ss; subst hvs
  sym => kstep 1; tactic =>
  rename_i ax
  have hsx : BitVec.signExtend 64 (BitVec.setWidth 32 ax) = BitVec.ofNat 64 (nn - min dc (nn - w)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw2,
      sx2 _ (show nn - min dc (nn - w) < 2 ^ 31 by omega)]
  simp only [hsx]
  sym => kstep 1; tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  first
  | rw [leaR2 _ p s0 (nn - min dc (nn - w)) h13 (by omega)]
  | rw [leaR _ ⟨BitVec.ofNat 64 (nn - min dc (nn - w))⟩ p s0 (nn - min dc (nn - w)) h13 rfl (by omega)]
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 (min dc (nn - w)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, rdw, rdw',
      BitVec.and_self]
  clear_value vt
  exact .done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rdw' _, rfl,
    by show ((vt.msb != false) || (vt == BitVec.zero 32)) = _; rw [hvt]; exact tz32 _ (by omega)⟩

/-- The `jle` at idx 159. -/
theorem rr_jle (s : MachineData) (rt : Nat)
    (hf : (s.status.sf != s.status.of || s.status.zf) = decide (rt = 0)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st => st.data = s ∧
      ((st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ rt = 0) ∨
        (st.pc = sortindirectProg.toExecutable.addrOf 160 ∧ rt ≠ 0)))
      ⟨s, sortindirectProg.toExecutable.addrOf 159⟩ := by
  sym => kstep 1; tactic =>
  simp only [hf]
  by_cases h0 : rt = 0
  · simp only [decide_eq_true h0, ↓reduceIte]
    exact .done _ ⟨rfl, Or.inl ⟨rfl, h0⟩⟩
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, Or.inr ⟨rfl, h0⟩⟩

set_option maxHeartbeats 2000000 in
theorem rr_mid (s : MachineData) (p r : BitVec 64) (vs : Nat → Int) (l1 l2 : Int) (A L : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) (s0 nn rt : Nat) (hnn : nn < 2 ^ 31) (hrt : rt ≤ nn)
    (hmem : s.dmem =⋆ SortFrame.Fr r vs (nn : Int) l1 l2 A L ra Rest)
    (hrsp : s.regs.rsp.toBitVec = r - 0x250)
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * s0))
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 rt) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 165 ∧ st.data.dmem = s.dmem ∧ Kq s st.data ∧
        st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rax = s.regs.rax ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (nn - rt) ∧ st.data.regs.rbx.toBitVec = BitVec.ofNat 64 rt ∧
        st.data.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * (s0 + (nn - rt))))
      ⟨s, sortindirectProg.toExecutable.addrOf 160⟩ := by
  obtain ⟨Fl, hll⟩ := l0_load hmem
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hll (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      rw [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  sym => kstep 1; tactic =>
  simp only [e32 hcx, sext32n _ (show rt < 2 ^ 31 by omega), ofNat32_toNat, hcx]
  sym => kstep 1; kstep 1; tactic =>
  rename_i vd sd
  have hvd : vd = BitVec.ofNat 64 (nn - rt) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  clear_value vd sd; subst hvd
  sym => kstep 1; tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  first
  | rw [leaR2 _ p s0 (nn - rt) h13 (by omega)]
  | rw [leaR _ ⟨BitVec.ofNat 64 (nn - rt)⟩ p s0 (nn - rt) h13 rfl (by omega)]
  exact .done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem rr_alias (s : MachineData) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 171 ∧ st.data.dmem = s.dmem ∧ Kq s st.data ∧
        st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rdi = s.regs.rdi)
      ⟨s, sortindirectProg.toExecutable.addrOf 165⟩ := by
  sym => kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; tactic =>
  exact .done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem rr_sw171 (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k z : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hzj : z ≤ j) (hjz : j - z + k < 2 ^ 31)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hax : s.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 k) (hdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (j - z))
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * z)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ SwQ s p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 171⟩ := by
  sym => kstep 1; tactic =>
  by_cases hz : s.status.zf = true
  · simp only [hz, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rr_sc_entry _ p x N R i j k hk hk31 hij hjN hN hpN hmem hdx hax hbx)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', Kq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rr_sw172 _ p x N R i j k z hk hk31 hij hjN hN hpN hzj hjz hmem hdx hsi hax
      hcx hbx hdi h13)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', Kq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩

/-- idx 165 → 223: the block swap of `[i, i + k)` with `[j, j + k)`, `1 ≤ k`. -/
theorem rr_sw (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k z : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hzj : z ≤ j) (hjz : j - z + k < 2 ^ 31)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hax : s.regs.rax.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 k) (hdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (j - z))
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * z)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 223 ∧ SwQ s p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 165⟩ := by
  refine eventually_trans _ _ _ _ (rr_alias s) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hdm, hkp, e1, e2, e3, e4, e5, e6⟩
  simp only at hpc hdm hkp e1 e2 e3 e4 e5 e6; subst hpc
  refine eventually_weaken _ _ _ _ ?_ (rr_sw171 d p x N R i j k z hk hk31 hij hjN hN hpN hzj hjz
    (by rw [hdm]; exact hmem) (by rw [e1, hdx]) (by rw [e2, hsi]) (by rw [e3, hax]) (by rw [e4, hcx])
    (by rw [e5, hbx]) (by rw [e6, hdi]) (by rw [hkp.2.2.2.1, h13]))
  rintro st ⟨hpc, hm', hkp'⟩
  exact ⟨hpc, hm', Kq.trans hkp hkp'⟩

theorem runr_b (P : Par) (hok : P.Ok) : RunRB P := by
  intro a s0 nn rest s hout hn hrl
  obtain ⟨x, aa, b, c, d, hpt, hcb, hbd, hpsb, hdx, hax, h10, h11⟩ := hrl
  have hob := outer_bounds hout
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  have hnn : nn < 2 ^ 31 := by have := hok.2.1; omega
  have hpN := hok.2.2.2.2.2.2.1
  have hpart := part_of_pt P a s0 nn x aa b c d hpt
  obtain ⟨y, hy⟩ : ∃ y, y = swapRun s0 (b - min (aa - s0) (b - aa)) (min (aa - s0) (b - aa)) x := ⟨_, rfl⟩
  rw [← hy] at hpsb hpart
  obtain ⟨rt, hrt⟩ : ∃ rt, rt = min (d - c) (s0 + nn - d) := ⟨_, rfl⟩
  rw [← hrt] at hpart
  have hpsb0 := hpsb
  obtain ⟨A, L, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, ⟨c1, c2, c3, c4, c5, c6⟩, hvb⟩ := hpsb0
  unfold Bd at hbd
  refine eventually_trans _ _ _ _ (rr_pre1 s P.p s0 nn d hnn (by omega) (by omega) (by omega) hax c3 c4) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hm1, kq1, hdx1, hcx1, hax1⟩
  simp only at hpc hm1 kq1 hdx1 hcx1 hax1; subst hpc
  refine eventually_trans _ _ _ _ (rr_pre2 d1 P.p s0 nn (d - s0) (d - c) hnn (by omega) (by omega) (by omega) hax1
    hcx1 (by rw [kq1.2.2.2.1]; exact c3) (by rw [kq1.2.2.2.2.1]; exact c4)
    (by rw [kq1.2.2.2.2.2.2.2.2]; exact h11)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, hm2, kq2, hdx2, hcx2, hax2, hfl⟩
  simp only at hpc hm2 kq2 hdx2 hcx2 hax2 hfl; subst hpc
  rw [show nn - (d - s0) = s0 + nn - d by omega, ← hrt] at hcx2 hax2 hfl
  have kq12 := Kq.trans kq1 kq2
  refine eventually_trans _ _ _ _ (rr_jle d2 rt hfl) ?_
  rintro ⟨d3, pc3⟩ ⟨hd3, (⟨hpc, h0⟩ | ⟨hpc, h0⟩)⟩
  all_goals simp only at hd3 hpc; subst d3; subst hpc
  · refine .done _ ⟨rfl, ?_, by rw [hpart, kq12.2.2.2.2.2.2.2.1]; exact h10,
      by rw [hpart, kq12.2.2.2.2.2.2.2.2]; exact h11⟩
    rw [hpart, h0]
    exact psb_kq hpsb kq12 (by rw [hm2, hm1])
  · have hrt1 : rt ≤ d - c := by rw [hrt]; exact Nat.min_le_left _ _
    have hrt2 : rt ≤ s0 + nn - d := by rw [hrt]; exact Nat.min_le_right _ _
    have hmemR := hmem
    rw [fr_rest] at hmemR
    refine eventually_trans _ _ _ _ (rr_mid d2 P.p _ vs (b - aa : Nat) (d - c : Nat) A L P.ra _ s0 nn rt hnn
      (by omega) (by rw [hm2, hm1]; exact hmem) (by rw [kq12.1, hrsp])
      (by rw [kq12.2.2.2.1]; exact c3) hcx2) ?_
    rintro ⟨d4, pc4⟩ ⟨hpc, hm4, kq4, hdx4, hax4, hcx4, hdi4, hbx4, hsi4⟩
    simp only at hpc hm4 kq4 hdx4 hax4 hcx4 hdi4 hbx4 hsi4; subst hpc
    have hyN : y.size = P.X.size := hvb.1
    refine eventually_weaken _ _ _ _ ?_ (rr_sw d4 P.p y P.X.size _ b (s0 + nn - rt) rt s0 (by omega) (by omega)
      (by omega) (by omega) hyN hpN (by omega) (by omega) (by rw [hm4, hm2, hm1]; exact hmemR)
      (by rw [hdx4, hdx2, hdx1, hdx]) (by rw [hsi4]; congr 3; omega) (by rw [hax4, hax2]; congr 3; omega)
      (by rw [hcx4]; exact hcx2) hbx4 (by rw [hdi4]; congr 1; omega) (by rw [kq4.2.2.2.1, kq12.2.2.2.1]; exact c3))
    rintro st ⟨hpc, hm', kq5⟩
    have kq := Kq.trans (Kq.trans kq12 kq4) kq5
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := kq
    rw [← fr_rest] at hm'
    refine ⟨hpc, ?_, by rw [hpart, k8]; exact h10, by rw [hpart, k9]; exact h11⟩
    rw [hpart]
    exact ⟨A, L, ⟨vs, hsav, by rw [k1, hrsp], by rw [k2, hdf], by rw [k3, hr12], hm'⟩,
      ⟨c1, c2, by rw [k4, c3], by rw [k5, c4], by rw [k6, c5], by rw [k7, c6]⟩,
      vb_swapRun hvb _ _ _ (by omega) (by omega) (by omega) (by omega) hseg⟩

end Blocks

end Track4.Sp.Fn.Sortindirect.Part
