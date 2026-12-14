import Track4.Sp.Fn.Sortints.PartRunLV
import Track4.Sp.Fn.Sortindirect.PartRunR

/-!
# `sortints`'s right block copy: `runr_b : RunRB P` (idx 143 → 219)

`right = min dc (s0 + nn - d)`; the copy of `[b, b + right)` to `[s0 + nn - right, s0 + nn)` with `v`
written back, equal to `swapRun (s0 + nn - right) b right` because those cells hold `v`
(`exit_cuts.right_eq`; the left run did not touch them), turned into the model's
`swapRun b (s0 + nn - right) right` by `swapRun_comm`; `part_of_pt` gives `partition`.
Same structure as `PartRunLV` (the copy side `i` now lies above the source `j`):
`rr_one` (215), `rr_two` (199), `rr_sc_*` (465/467), `rr_q_body`/`rr_q_loop` (180), `rr_q_tail` (187),
`rr_sw169`, `rr_alias`/`rr_sw168` (162 → 168), `rr_pre` (143 → 156), `rr_jle`, `rr_mid` (157 → 162).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortints.Part

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath Track4.Sp.Fn.Sortints
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC
open Track4.Sp.Fn.Sortindirect.Part (ld32 ofNat64_toNat add_ofInt0 sw2 rdw rdw' blk blk_length blk_load
  blk_store ovl_swap toInt64_ofNat xmm_int idx16 e32 zx64 tw32 andm4c addq cond_le3 ushr2 shl4q l4nn
  l0_load sext32n cm_g cm_le ite32 sar2 tz32 sarm1 subw32 rr_lea32m1 subP)

/-- The registers kept by the right block copy (idx 143 → 219). -/
def KR (s st : MachineData) : Prop :=
  st.regs.rsp = s.regs.rsp ∧ st.df = s.df ∧ st.regs.r15 = s.regs.r15 ∧ st.regs.r9 = s.regs.r9 ∧
    st.regs.r14 = s.regs.r14 ∧ st.regs.r11 = s.regs.r11 ∧ st.regs.r10 = s.regs.r10 ∧
    st.regs.r13 = s.regs.r13 ∧ st.regs.rax = s.regs.rax

theorem KR.trans {s t u : MachineData} (h1 : KR s t) (h2 : KR t u) : KR s u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9⟩

/-- Memory holds `y`, registers kept. -/
def SwR (s0 : MachineData) (p : BitVec 64) (N : Nat) (R : Mem 64 → Prop) (y : Array Nat)
    (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R) ∧ KR s0 st

/-- The scalar copy loop's head `L408620` (idx 467) after `t` copies. -/
def RScI (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop) (i j k t : Nat)
    (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j t x)) N ⋆ R) ∧ KR s0 st ∧
    st.regs.rdx.toBitVec = BitVec.ofNat 64 t ∧
    st.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j) ∧
    st.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * i) ∧
    st.regs.r8.toBitVec = BitVec.ofNat 64 k

/-- Outside both blocks a run leaves the entry alone (second block first). -/
theorem swapRun_out' (i j t : Nat) (x : Array Nat) (hd : j + t ≤ i) (hi : i + t ≤ x.size) (q : Nat)
    (hq : ¬ (i ≤ q ∧ q < i + t)) (hq' : ¬ (j ≤ q ∧ q < j + t)) : (swapRun i j t x)[q]! = x[q]! := by
  rw [swapRun_get i j t x (Or.inr hd) hi (by omega) q, if_neg hq, if_neg hq']

theorem swapRun_comm (i j : Nat) (x : Array Nat) (hd : i + 0 ≤ j ∨ j + 0 ≤ i) :
    ∀ k, i + k ≤ x.size → j + k ≤ x.size → swapRun i j k x = swapRun j i k x
  | 0, _, _ => rfl
  | k + 1, hi, hj => by
    rw [swapRun_succ, swapRun_succ, swapRun_comm i j x hd k (by omega) (by omega)]
    exact swap_comm _ _ _ (by rw [swapRun_size]; omega) (by rw [swapRun_size]; omega)

theorem leaR2 (a : UInt64) (p : BitVec 64) (i k : Nat) (ha : a.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hk : k < 2 ^ 31) :
    BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
        BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 k).toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = p + BitVec.ofNat 64 (4 * (i + k)) :=
  leaR a ⟨BitVec.ofNat 64 k⟩ p i k ha rfl hk

section Blocks
variable [WellFormedLayout sortintsProg]
use_sort_avx

set_option maxHeartbeats 2000000 in
/-- `L4082d8` (idx 215): the last single copy `x[u] := x[w]; x[w] := v`. -/
theorem rr_one (s : MachineData) (p : BitVec 64) (y : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (u w v : Nat) (hwu : w + 1 ≤ u) (huN : u + 1 ≤ N) (hN : y.size = N) (hyu : y[u]! = v) (hv31 : v < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R)
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * u))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * w)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 219 ∧ SwR s p N R (swapRun u w 1 y) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 215⟩ := by
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := w) (k := 1) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := u) (k := 1) (by omega) (by omega)
  have eax : (BitVec.setWidth 32 s.regs.rax.toBitVec).toInt = (v : Int) := by
    rw [hax, Track4.Search.Othernode.toInt32_ofNat hv31]
  have eax' : (BitVec.ofNat 32 s.regs.rax.toNat).toInt = (v : Int) := by
    rw [← eax, UInt64.toNat, BitVec.ofNat_toNat]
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
      exact hdi.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, rdw', hdi]
  have m1 := blk_store hmem (i := u) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt y) w
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := w) (k := 1) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      exact hsi.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, eax, eax', hsi]
  have m2 := blk_store m1 (i := w) (k := 1) (by omega) (by omega) 4 rfl (v : Int) (arrInt y) u (blk1 _ _ _ hyu)
  rw [ovl_swap _ u w 1 (by omega) (by omega) (by omega)] at m2
  exact .done _ ⟨rfl, m2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

set_option maxHeartbeats 2000000 in
/-- `L4082a8` (idx 199): the 8-byte copy of cells `j + q, j + q + 1` to `i + q, i + q + 1` with `v`
written back, then maybe one more cell; `i = z + e` with `r15 = x0 + 4 z`, `rbx = e`. -/
theorem rr_two (s : MachineData) (p : BitVec 64) (y : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k q z e v : Nat) (hq : q + 2 ≤ k) (hk3 : k ≤ q + 3) (hji : j + k ≤ i) (hiN : i + k ≤ N) (hN : y.size = N)
    (hk31 : k < 2 ^ 31) (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31) (hiz : i = z + e) (he : e + k < 2 ^ 31)
    (hv : ∀ u, u < k - q → y[i + q + u]! = v)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 q) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 e)
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * z))
    (hbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (k - q))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * (j + q)))
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * (i + q))) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 219 ∧ SwR s p N R (swapRun (i + q) (j + q) (k - q) y) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 199⟩ := by
  sym => kstep 0; kstep 1; tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  rw [leaR _ _ p j q hcx h8 (by omega)]
  sym => kstep 1; tactic =>
  rename_i v8 s8
  have hv8 : v8 = BitVec.ofNat 64 (q + e) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h8, hbx]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  clear_value v8 s8; subst hv8
  sym => kstep 1; tactic =>
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := j + q) (k := 2) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := i + q) (k := 2) (by omega) (by omega)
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
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq]
      rw [leaR2 _ p z (q + e) h15 (by omega), show z + (q + e) = i + q by omega]; rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  rw [leaR2 _ p z (q + e) h15 (by omega), show z + (q + e) = i + q by omega,
    show p + BitVec.ofNat 64 (4 * (i + q)) = cellAddr 4 p (i + q) from rfl]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, add_ofInt0,
    BitVec.ofNat_toNat]
  have m1 := blk_store hmem (i := i + q) (k := 2) (by omega) (by omega) 8 rfl _ (arrInt y) (j + q)
    (Memcpy.toBytes_ofInt_ofBytes 8 _ (blk_length (arrInt y) (j + q) 2))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + q) (k := 2) (by omega) (by omega)
  sym => kstep 1; kstep 1; tactic =>
  rename_i va _
  have hva : va = 2#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw', e32 hbp]
    rcases (show k - q = 2 ∨ k - q = 3 by omega) with h | h <;> rw [h] <;> decide
  clear_value va; subst hva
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
    add_ofInt0, rl128, BitVec.ofNat_toNat, rl128']
  rw [show p + BitVec.ofNat 64 (4 * (j + q)) = cellAddr 4 p (j + q) from rfl]
  have m2 := blk_store m1 (i := j + q) (k := 2) (by omega) (by omega) 8 rfl _ (arrInt y) (i + q)
    (bc2 (BitVec.setWidth 128 (BitVec.ofNat 32 s.regs.rax.toNat)) v hv31 (eaxW2 s.regs.rax v hax) (arrInt y) (i + q) (fun u hu => by
      show (y[i + q + u]! : Int) = v; rw [hv u (by omega)]))
  rw [ovl_swap _ (i + q) (j + q) 2 (by omega) (by omega) (by omega)] at m2
  sym => kstep 1; kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False']
  sym => kstep 0; tactic =>
  simp only [BitVec.ofNat_toNat, ite_True', ↓reduceIte, show (2#64 <<< 2 : BitVec 64) = 8#64 by decide]
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i vd sd vc sc
  have hvc : vc = p + BitVec.ofNat 64 (4 * (j + q + 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hsi]
    first | exact add8 p (j + q) | (rw [BitVec.add_comm]; exact add8 p (j + q))
  have hvd : vd = p + BitVec.ofNat 64 (4 * (i + q + 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdi]
    first | exact add8 p (i + q) | (rw [BitVec.add_comm]; exact add8 p (i + q))
  clear_value sc sd vc vd; subst hvc hvd
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : sz.zf = decide (k - q = 2) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      e32 hbp]
    rw [Track4.cond_z32, hbp]
    rcases (show k - q = 2 ∨ k - q = 3 by omega) with h | h <;> rw [h] <;> decide
  clear_value sz vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases h2 : k - q = 2
  · simp only [h2, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, m2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h3 : k - q = 3 := by omega
    have hy2 : (swapRun (i + q) (j + q) 2 y)[i + q + 2]! = v := by
      rw [swapRun_out' _ _ _ y (by omega) (by omega) _ (by omega) (by omega)]
      exact hv 2 (by omega)
    refine eventually_weaken _ _ _ _ ?_ (rr_one _ p _ N R (i + q + 2) (j + q + 2) v (by omega) (by omega)
      (by rw [swapRun_size]; exact hN) hy2 hv31 hax m2 rfl rfl)
    rintro st ⟨hpc, hm, hkp⟩
    refine ⟨hpc, ?_, KR.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp⟩
    rw [h3, show 3 = 2 + 1 from rfl, swapRun_add]; exact hm

set_option maxHeartbeats 2000000 in
/-- `L408620` (idx 467): one copy `x[i+t] := x[j+t]; x[j+t] := v` (a swap, as `x[i+t] = v`). -/
theorem rr_sc_body (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k t v : Nat) (hji : j + k ≤ i) (hiN : i + k ≤ N) (htk : t < k) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hk31 : k < 2 ^ 31) (hv : ∀ u, u < k → x[i + u]! = v) (hv31 : v < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j t x)) N ⋆ R) (hkp : KR s0 s)
    (hdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 t)
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      (st.pc = sortintsProg.toExecutable.addrOf 467 ∧ t + 1 < k ∧ RScI s0 p x N R i j k (t + 1) st.data) ∨
      (st.pc = sortintsProg.toExecutable.addrOf 219 ∧ SwR s0 p N R (swapRun i j k x) st.data))
      ⟨s, sortintsProg.toExecutable.addrOf 467⟩ := by
  have hy := swapRun_size i j t x
  have hyv : (swapRun i j t x)[i + t]! = v := by
    rw [swapRun_out' i j t x (by omega) (by omega) (i + t) (by omega) (by omega)]; exact hv t htk
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := j + t) (k := 1) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := i + t) (k := 1) (by omega) (by omega)
  have eax : (BitVec.setWidth 32 s.regs.rax.toBitVec).toInt = (v : Int) := by
    rw [hax, Track4.Search.Othernode.toInt32_ofNat hv31]
  have eax' : (BitVec.ofNat 32 s.regs.rax.toNat).toInt = (v : Int) := by
    rw [← eax, UInt64.toNat, BitVec.ofNat_toNat]
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq]
      rw [leaR _ _ p j t hcx hdx (by omega)]; rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq]
      rw [leaR _ _ p i t hdi hdx (by omega)]; rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, BitVec.setWidth_eq, BitVec.ofNat_toNat, rdw']
  rw [leaR _ _ p i t hdi hdx (by omega), show p + BitVec.ofNat 64 (4 * (i + t)) = cellAddr 4 p (i + t) from rfl]
  have m1 := blk_store hmem (i := i + t) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt (swapRun i j t x)) (j + t)
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + t) (k := 1) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq]
      rw [leaR _ _ p j t hcx hdx (by omega)]; rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, BitVec.setWidth_eq, eax, eax']
  rw [leaR _ _ p j t hcx hdx (by omega), show p + BitVec.ofNat 64 (4 * (j + t)) = cellAddr 4 p (j + t) from rfl]
  have m2 := blk_store m1 (i := j + t) (k := 1) (by omega) (by omega) 4 rfl (v : Int) (arrInt (swapRun i j t x))
    (i + t) (blk1 _ _ _ hyv)
  rw [ovl_swap _ (i + t) (j + t) 1 (by omega) (by omega) (by omega), ← swapRun_add] at m2
  sym => kstep 1; tactic =>
  rename_i vdx sdx
  have hvdx : vdx = BitVec.ofNat 64 (t + 1) := by
    simp (config := { zetaDelta := true }) only [hdx, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  clear_value vdx sdx; subst hvdx
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : sz.zf = decide (k = t + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h8]
    exact z64n _ _ (by omega) (by omega)
  clear_value sz vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases hk1 : t + 1 = k
  · simp only [hk1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    subst hk1
    exact .done _ (Or.inr ⟨rfl, m2, hkp⟩)
  · simp only [show ¬ k = t + 1 by omega, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, m2, hkp, rfl, hcx, hdi, h8⟩)

theorem rr_sc_loop (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k v : Nat) (hji : j + k ≤ i) (hiN : i + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hk31 : k < 2 ^ 31) (hv : ∀ u, u < k → x[i + u]! = v)
    (hv31 : v < 2 ^ 31) (hax : s0.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v) :
    ∀ n t s, k = t + n + 1 → RScI s0 p x N R i j k t s →
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 219 ∧ SwR s0 p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 467⟩ := by
  intro n
  induction n with
  | zero =>
    intro t s hk ⟨hm, hkp, hdx, hcx, hdi, h8⟩
    refine eventually_weaken _ _ _ _ ?_ (rr_sc_body s0 s p x N R i j k t v hji hiN (by omega) hN hpN hk31 hv
      hv31 (by rw [hkp.2.2.2.2.2.2.2.2]; exact hax) hm hkp hdx hcx hdi h8)
    rintro st (⟨_, hlt, _⟩ | h)
    · omega
    · exact h
  | succ n ih =>
    intro t s hk ⟨hm, hkp, hdx, hcx, hdi, h8⟩
    refine eventually_trans _ _ _ _ (rr_sc_body s0 s p x N R i j k t v hji hiN (by omega) hN hpN hk31 hv
      hv31 (by rw [hkp.2.2.2.2.2.2.2.2]; exact hax) hm hkp hdx hcx hdi h8) ?_
    rintro ⟨d, pc⟩ (⟨hpc, _, hI⟩ | ⟨hpc, hP⟩)
    · simp only at hpc; subst hpc
      exact ih (t + 1) d (by omega) hI
    · exact .done _ ⟨hpc, hP⟩

set_option maxHeartbeats 2000000 in
/-- `L40861e` (idx 465): the scalar block copy. -/
theorem rr_sc_entry (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k v : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hji : j + k ≤ i) (hiN : i + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv : ∀ u, u < k → x[i + u]! = v) (hv31 : v < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 219 ∧ SwR s p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 465⟩ := by
  sym => kstep 0; kstep 1; tactic =>
  rename_i vx sx
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
  clear_value vx; subst hvx
  exact rr_sc_loop s p x N R i j k v hji hiN hN hpN hk31 hv hv31 hax (k - 1) 0 _ (by omega)
    ⟨hmem, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, hcx, hdi, h8⟩

end Blocks

/-- The 16-byte loop's head `L408268` (idx 180) after `t` chunks. -/
def QR (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop) (i j m t : Nat)
    (W : BitVec 128) (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j (4 * t) x)) N ⋆ R) ∧ KR s0 st ∧
    st.regs.r8.toBitVec = BitVec.ofNat 64 (16 * t) ∧ st.regs.rbp.toBitVec = BitVec.ofNat 64 (16 * m) ∧
    st.regs.rsi = s0.regs.rsi ∧ st.regs.rdi = s0.regs.rdi ∧ st.regs.rcx = s0.regs.rcx ∧
    st.regs.rdx = s0.regs.rdx ∧ st.regs.rbx = s0.regs.rbx ∧
    BitVec.setWidth 128 st.zmms.zmm0 = W.shuffleDwords 0#8

section Blocks
variable [WellFormedLayout sortintsProg]
use_sort_avx

set_option maxHeartbeats 2000000 in
theorem rr_q_body (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j m t v : Nat) (W : BitVec 128) (hji : j + 4 * m ≤ i) (hiN : i + 4 * m ≤ N) (htm : t < m) (hm : m < 2 ^ 30)
    (hN : x.size = N) (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31)
    (hW : W.setWidth 32 = BitVec.ofNat 32 v) (hv : ∀ u, u < 4 * m → x[i + u]! = v)
    (hsi0 : s0.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hcx0 : s0.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j)) (hI : QR s0 p x N R i j m t W s) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      (st.pc = sortintsProg.toExecutable.addrOf 180 ∧ t + 1 < m ∧ QR s0 p x N R i j m (t + 1) W st.data) ∨
      (st.pc = sortintsProg.toExecutable.addrOf 187 ∧ t + 1 = m ∧ QR s0 p x N R i j m (t + 1) W st.data))
      ⟨s, sortintsProg.toExecutable.addrOf 180⟩ := by
  obtain ⟨hmem, hkp, h8, hbp, hsi, hdi, hcx, hdx, hbx, hz0⟩ := hI
  have hsi' : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * i) := by rw [hsi, hsi0]
  have hcx' : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j) := by rw [hcx, hcx0]
  have hz0' : BitVec.ofNat 128 s.zmms.zmm0.toNat = W.shuffleDwords 0#8 :=
    (BitVec.ofNat_toNat 128 (s.zmms.zmm0 : BitVec 512)).trans hz0
  have hy := swapRun_size i j (4 * t) x
  have hyv : ∀ u, u < 4 → arrInt (swapRun i j (4 * t) x) (i + 4 * t + u) = (v : Int) := by
    intro u hu
    show ((swapRun i j (4 * t) x)[i + 4 * t + u]! : Int) = v
    rw [swapRun_out' i j (4 * t) x (by omega) (by omega) _ (by omega) (by omega),
      show i + 4 * t + u = i + (4 * t + u) by omega, hv _ (by omega)]
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := j + 4 * t) (k := 4) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := i + 4 * t) (k := 4) (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      rw [hcx', h8, idx16 p j t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      rw [hsi', h8, idx16 p i t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [xmm_int]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, add_ofInt0,
    BitVec.ofNat_toNat, hsi', h8, idx16 p i t (by omega)]
  have m1 := blk_store hmem (i := i + 4 * t) (k := 4) (by omega) (by omega) 16 rfl _ (arrInt (swapRun i j (4 * t) x))
    (j + 4 * t) (Memcpy.toBytes_ofInt_ofBytes 16 _ (blk_length (arrInt (swapRun i j (4 * t) x)) (j + 4 * t) 4))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + 4 * t) (k := 4) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rw [hcx', h8, idx16 p j t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, hcx', h8, idx16 p j t (by omega), hz0, hz0']
  have m2 := blk_store m1 (i := j + 4 * t) (k := 4) (by omega) (by omega) 16 rfl _ (arrInt (swapRun i j (4 * t) x))
    (i + 4 * t) (bc4 W v hv31 hW _ _ hyv)
  rw [ovl_swap _ (i + 4 * t) (j + 4 * t) 4 (by omega) (by omega) (by omega), ← swapRun_add,
    show 4 * t + 4 = 4 * (t + 1) by omega] at m2
  sym => kstep 1; kstep 1; tactic =>
  rename_i vd sd vz sz
  have hvd : vd = BitVec.ofNat 64 (16 * (t + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h8]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hz : sz.zf = decide (m = t + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hbp, hvd]
    rw [Track4.cond_z64]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value sz vz sd; clear_value vd; subst hvd
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases hm1 : m = t + 1
  · simp only [decide_eq_true hm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, hm1.symm, m2, hkp, rfl, hbp, hsi, hdi, hcx, hdx, hbx, hz0⟩)
  · simp only [decide_eq_false hm1, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, m2, hkp, rfl, hbp, hsi, hdi, hcx, hdx, hbx, hz0⟩)

theorem rr_q_loop (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j m v : Nat) (W : BitVec 128) (hji : j + 4 * m ≤ i) (hiN : i + 4 * m ≤ N) (hm : m < 2 ^ 30)
    (hN : x.size = N) (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31)
    (hW : W.setWidth 32 = BitVec.ofNat 32 v) (hv : ∀ u, u < 4 * m → x[i + u]! = v)
    (hsi0 : s0.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hcx0 : s0.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j)) :
    ∀ n t s, m = t + n + 1 → QR s0 p x N R i j m t W s →
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 187 ∧ QR s0 p x N R i j m m W st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 180⟩ := by
  intro n
  induction n with
  | zero =>
    intro t s hk hI
    refine eventually_weaken _ _ _ _ ?_
      (rr_q_body s0 s p x N R i j m t v W hji hiN (by omega) hm hN hpN hv31 hW hv hsi0 hcx0 hI)
    rintro st (⟨_, hlt, _⟩ | ⟨hpc, he, hI'⟩)
    · omega
    · rw [he] at hI'; exact ⟨hpc, hI'⟩
  | succ n ih =>
    intro t s hk hI
    refine eventually_trans _ _ _ _
      (rr_q_body s0 s p x N R i j m t v W hji hiN (by omega) hm hN hpN hv31 hW hv hsi0 hcx0 hI) ?_
    rintro ⟨d, pc⟩ (⟨hpc, _, hI'⟩ | ⟨hpc, he, hI'⟩)
    · simp only at hpc; subst hpc
      exact ih (t + 1) d (by omega) hI'
    · omega

set_option maxHeartbeats 2000000 in
/-- idx 187 → 219: after the 16-byte loop, the remaining `k mod 4` cells. -/
theorem rr_q_tail (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k m z e v : Nat) (W : BitVec 128) (hm : m = k / 4) (h4 : 4 ≤ k) (hk31 : k < 2 ^ 31) (hji : j + k ≤ i)
    (hiN : i + k ≤ N) (hN : x.size = N) (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31)
    (hiz : i = z + e) (he : e + k < 2 ^ 31)
    (hv : ∀ u, u < k → x[i + u]! = v) (hax : s0.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (h15 : s0.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * z))
    (hsi0 : s0.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hdi0 : s0.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hcx0 : s0.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hdx0 : s0.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hbx0 : s0.regs.rbx.toBitVec = BitVec.ofNat 64 e)
    (hI : QR s0 p x N R i j m m W s) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 219 ∧ SwR s0 p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 187⟩ := by
  obtain ⟨hmem, hkp, h8, hbp, hsi', hdi', hcx', hdx', hbx', hz0⟩ := hI
  have h15' : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * z) := by rw [hkp.2.2.1, h15]
  have hdxs : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 k := by rw [hdx', hdx0]
  have hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * i) := by rw [hdi', hdi0]
  have hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j) := by rw [hcx', hcx0]
  have hax' : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v := by rw [hkp.2.2.2.2.2.2.2.2, hax]
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (4 * m) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      e32 hdxs, rdw]
    rw [hm]; exact andm4c k (by omega)
  clear_value va; subst hva
  sym => kstep 1; kstep 1; tactic =>
  have h4m : 4 * m < 2 ^ 31 := by omega
  simp only [address_size, Int64.reduceToInt, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    zx64 _ (show 4 * m < 2 ^ 32 by omega), tw32, toInt64_ofNat (show 4 * m < 2 ^ 63 by omega)]
  rw [l4nn _ h4m]
  sym => kstep 1; kstep 1; tactic =>
  rename_i vd sd vs ss
  have hvd : vd = p + BitVec.ofNat 64 (4 * (i + 4 * m)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdi]
    first | exact addq p i m | (rw [BitVec.add_comm]; exact addq p i m)
  have hvs : vs = p + BitVec.ofNat 64 (4 * (j + 4 * m)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hcx]
    first | exact addq p j m | (rw [BitVec.add_comm]; exact addq p j m)
  clear_value sd ss vd vs; subst hvd hvs
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : sz.zf = decide (4 * m = k) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      e32 hdxs, hdxs, tw32]
    rw [Track4.cond_z32]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value sz vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases hk : 4 * m = k
  · simp only [decide_eq_true hk, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [← hk]
    exact .done _ ⟨rfl, hmem, KR.trans hkp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [decide_eq_false hk, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; kstep 1; kstep 1; tactic =>
    rename_i vs ss vo so
    have hvs : vs = BitVec.ofNat 32 (k - 4 * m) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        e32 hdxs, hdxs, tw32]
      exact sub4m k m (by omega) hk31
    clear_value ss vs; subst hvs
    have ho : so.zf = decide (k - 4 * m = 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        rdw]
      rw [Track4.cond_z32]; simp only [decide_eq_decide]
      constructor
      · intro h; have := congrArg BitVec.toNat h; simp at this; omega
      · intro h; rw [h]
    clear_value so vo
    sym => kstep 1; tactic =>
    simp only [ho]
    have hy := swapRun_size i j (4 * m) x
    have hyv : ∀ u, u < k - 4 * m → (swapRun i j (4 * m) x)[i + 4 * m + u]! = v := by
      intro u hu
      rw [swapRun_out' i j (4 * m) x (by omega) (by omega) _ (by omega) (by omega),
        show i + 4 * m + u = i + (4 * m + u) by omega, hv _ (by omega)]
    by_cases h1 : k - 4 * m = 1
    · simp only [decide_eq_true h1, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (rr_one _ p _ N R (i + 4 * m) (j + 4 * m) v (by omega) (by omega)
        (by rw [hy]; exact hN) (by have := hyv 0 (by omega); simpa using this) hv31 hax' hmem rfl rfl)
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, KR.trans hkp (KR.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp')⟩
      rw [show k = 4 * m + 1 by omega, swapRun_add]; exact hm'
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (rr_two _ p _ N R i j k (4 * m) z e v (by omega) (by omega) hji hiN
        (by rw [hy]; exact hN) hk31 hpN hv31 hiz he hyv hax' hmem rfl (by rw [hbx', hbx0]) hcx h15'
        (by simp only [rdw', BitVec.ofNat_toNat, BitVec.setWidth_eq, zx64 _ (show k - 4 * m < 2 ^ 32 by omega), tw32])
        rfl rfl)
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, KR.trans hkp (KR.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp')⟩
      rw [show k = 4 * m + (k - 4 * m) by omega, swapRun_add]; exact hm'

set_option maxHeartbeats 4000000 in
/-- idx 169 → 219: `right = 1` (scalar loop), `right ≤ 3` (8-byte step), else the 16-byte loop. -/
theorem rr_sw169 (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k z e v : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hji : j + k ≤ i) (hiN : i + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31) (hiz : i = z + e) (he : e + k < 2 ^ 31)
    (hv : ∀ u, u < k → x[i + u]! = v)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * z))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 e) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 219 ∧ SwR s p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 169⟩ := by
  sym => kstep 1; tactic =>
  rename_i vo so
  have ho : so.zf = decide (k = 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      rdw, e32 hdx, hdx]
    rw [Track4.cond_z32]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value so vo
  sym => kstep 1; tactic =>
  simp only [ho]
  by_cases h1 : k = 1
  · simp only [decide_eq_true h1, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rr_sc_entry _ p x N R i j k v hk hk31 hji hiN hN hpN hv hv31 hax hmem
      hcx hdi h8)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', KR.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
  · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; kstep 1; tactic =>
    rename_i vt st
    have hle : ((st.sf != st.of) || st.zf) = decide (k ≤ 3) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        rdw, e32 hdx, hdx]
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
      refine eventually_weaken _ _ _ _ ?_ (rr_two _ p x N R i j k 0 z e v (by omega) (by omega) hji hiN hN hk31 hpN
        hv31 hiz he (by simpa using hv) hax hmem (by simp) hbx hcx h15
        (by simp only [rdw', e32 hdx, Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw2, hdx])
        (by rw [hcx, Nat.add_zero]) (by rw [hdi, Nat.add_zero]))
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, KR.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
      simpa using hm'
    · simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; kstep 1; tactic =>
      rename_i cnt
      have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False', ite_True']
      sym => kstep 0; tactic =>
      simp only [e32 hdx, zx64 _ (show k < 2 ^ 32 by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq, tw32, rdw, sw2,
        hdx, ushr2 k (by omega), zx64 _ (show k / 4 < 2 ^ 32 by omega)]
      sym => kstep 1; kstep 1; kstep 1; tactic =>
      rename_i vx _ cnt
      have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False']
      sym => kstep 0; tactic =>
      have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
      clear_value vx; subst hvx
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, shl4q (k / 4) (by omega), ↓reduceIte]
      sym => kstep 1; kstep 0; tactic =>
      simp only [rl128']
      have hW := eaxW2 s.regs.rax v hax
      generalize BitVec.setWidth 128 (BitVec.ofNat 32 s.regs.rax.toNat) = W at hW ⊢
      refine eventually_trans _ _ _ _ (rr_q_loop _ p x N R i j (k / 4) v W (by omega) (by omega) (by omega) hN hpN
        hv31 hW (fun u hu => hv u (by omega)) hsi hcx
        (k / 4 - 1) 0 _ (by omega) ⟨by rw [Nat.mul_zero, swapRun_zero]; exact hmem,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rl128' _ _⟩) ?_
      rintro ⟨d, pc⟩ ⟨hpc, hI⟩
      simp only at hpc; subst hpc
      refine eventually_weaken _ _ _ _ ?_ (rr_q_tail _ d p x N R i j k (k / 4) z e v W rfl (by omega) hk31 hji hiN hN
        hpN hv31 hiz he hv hax h15 hsi hdi hcx hdx hbx hI)
      rintro st ⟨hpc, hm', hkp'⟩
      exact ⟨hpc, hm', KR.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩

set_option maxHeartbeats 2000000 in
/-- idx 162 → 168: the alias test (only `rbp`, `r12` and the flags change). -/
theorem rr_alias (s : MachineData) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 168 ∧ st.data.dmem = s.dmem ∧ KR s st.data ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rdx = s.regs.rdx)
      ⟨s, sortintsProg.toExecutable.addrOf 162⟩ := by
  sym => kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; tactic =>
  exact .done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- idx 168: `je` to the scalar loop or on to 169. -/
theorem rr_sw168 (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k z e v : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hji : j + k ≤ i) (hiN : i + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31) (hiz : i = z + e) (he : e + k < 2 ^ 31)
    (hv : ∀ u, u < k → x[i + u]! = v)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * z))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 e) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 219 ∧ SwR s p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 168⟩ := by
  sym => kstep 1; tactic =>
  by_cases hz : s.status.zf = true
  · simp only [hz, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rr_sc_entry _ p x N R i j k v hk hk31 hji hiN hN hpN hv hv31 hax hmem
      hcx hdi h8)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', KR.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rr_sw169 _ p x N R i j k z e v hk hk31 hji hiN hN hpN hv31 hiz he hv hax
      hmem h15 hsi hdi hcx hdx h8 hbx)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', KR.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩

set_option maxHeartbeats 4000000 in
/-- idx 143 → 156: `right = min dc (s0 + nn - d)` in `edx`, `rdi = x0 + 4 (nn - right)`, and the flags of
`test %edx,%edx`. -/
theorem rr_pre (s : MachineData) (p : BitVec 64) (s0 nn d dc : Nat) (hnn : nn < 2 ^ 31) (hn1 : 1 ≤ nn)
    (hd1 : s0 ≤ d) (hd2 : d ≤ s0 + nn) (hdc : dc ≤ nn) (hpN : p.toNat + 4 * (s0 + nn) ≤ 2 ^ 47)
    (hdx : s.regs.rdx.toBitVec + 4 = p + BitVec.ofNat 64 (4 * d))
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * s0))
    (h14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 nn)
    (h13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 dc) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 156 ∧ st.data.dmem = s.dmem ∧ KR s st.data ∧
        st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (min dc (s0 + nn - d)) ∧
        st.data.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * (s0 + (nn - min dc (s0 + nn - d)))) ∧
        (st.data.status.sf != st.data.status.of || st.data.status.zf) = decide (min dc (s0 + nn - d) = 0))
      ⟨s, sortintsProg.toExecutable.addrOf 143⟩ := by
  sym => kstep 0; kstep 1; tactic =>
  rename_i va sa
  have hva : va + 4 = BitVec.ofNat 64 (4 * (d - s0)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show s.regs.rdx.toBitVec - s.regs.r15.toBitVec + 4 = (s.regs.rdx.toBitVec + 4) - s.regs.r15.toBitVec by
      bv_omega, hdx, h15]
    exact subP p s0 d hd1 (by omega)
  clear_value va sa
  sym => kstep 1; tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
  rw [rr_lea32m1 _ nn h14 hn1 (by omega), zx64 _ (by omega)]
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sarm1 _ (d - s0) hva (by omega)]
  sym => kstep 1; tactic =>
  rename_i vc sc
  have hvc : vc = BitVec.ofNat 32 (nn - (d - s0)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw2, tw32]
    exact subw32 nn (d - s0) (by omega) hnn hn1
  clear_value vc sc; subst hvc
  rw [show nn - (d - s0) = s0 + nn - d by omega]
  sym => kstep 1; kstep 1; tactic =>
  rename_i vq sq
  have hvq : vq = BitVec.ofNat 32 (s0 + nn - d) - BitVec.ofNat 32 dc := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw2, rdw',
      rdw, e32 h13, h13, tw32]
  clear_value vq; subst hvq
  sym => kstep 1; tactic =>
  rename_i wv
  obtain ⟨rt, hrt⟩ : ∃ rt, rt = min dc (s0 + nn - d) := ⟨_, rfl⟩
  have hwv : wv = BitVec.ofNat 32 rt := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw',
      BitVec.setWidth_eq, e32 h13, h13, tw32]
    rw [cm_le (show s0 + nn - d < 2 ^ 31 by omega) (show dc < 2 ^ 31 by omega), ite32]
    congr 1; rw [hrt, Nat.min_def]; split <;> split <;> omega
  clear_value wv; subst hwv
  have hrt1 : rt ≤ nn := by omega
  sym => kstep 1; kstep 1; tactic =>
  rename_i vs ss
  have hvs : vs = BitVec.ofNat 32 (nn - rt) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw2, rdw',
      rdw, e32 h14, h14, tw32]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  clear_value vs ss; subst hvs
  sym => kstep 1; tactic =>
  simp only [rdw, rdw', BitVec.ofNat_toNat, BitVec.setWidth_eq, sw2, sext32n _ (show nn - rt < 2 ^ 31 by omega)]
  sym => kstep 1; tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  first
  | rw [leaR2 _ p s0 (nn - rt) h15 (by omega)]
  | rw [leaR _ ⟨BitVec.ofNat 64 (nn - rt)⟩ p s0 (nn - rt) h15 rfl (by omega)]
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 rt := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, rdw, rdw',
      BitVec.and_self]
  clear_value vt
  subst hrt
  exact .done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rdw' _, rfl,
    by show ((vt.msb != false) || (vt == BitVec.zero 32)) = _; rw [hvt]; exact tz32 _ (by omega)⟩

set_option maxHeartbeats 2000000 in
/-- idx 157 → 162: `rbx = nn - right` (from the spilled `nn`), `r8 = right`, `rsi = x0 + 4 (nn - right)`. -/
theorem rr_mid (s : MachineData) (p r : BitVec 64) (vs : Nat → Int) (l1 l2 : Int) (A L : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) (s0 nn rt : Nat) (hnn : nn < 2 ^ 31) (hrt : rt ≤ nn)
    (hmem : s.dmem =⋆ SortFrame.Fr r vs (nn : Int) l1 l2 A L ra Rest)
    (hrsp : s.regs.rsp.toBitVec = r - 0x250)
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * s0))
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 rt) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 162 ∧ st.data.dmem = s.dmem ∧ KR s st.data ∧
        st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rdi = s.regs.rdi ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 (nn - rt) ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 rt ∧
        st.data.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * (s0 + (nn - rt))))
      ⟨s, sortintsProg.toExecutable.addrOf 157⟩ := by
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
  simp only [e32 hdx, sext32n _ (show rt < 2 ^ 31 by omega), ofNat32_toNat, hdx]
  sym => kstep 1; kstep 1; tactic =>
  rename_i vd sd
  have hvd : vd = BitVec.ofNat 64 (nn - rt) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  clear_value vd sd; subst hvd
  sym => kstep 1; tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  first
  | rw [leaR2 _ p s0 (nn - rt) h15 (by omega)]
  | rw [leaR _ ⟨BitVec.ofNat 64 (nn - rt)⟩ p s0 (nn - rt) h15 rfl (by omega)]
  exact .done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `jle` at idx 156. -/
theorem rr_jle (s : MachineData) (rt : Nat)
    (hf : (s.status.sf != s.status.of || s.status.zf) = decide (rt = 0)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st => st.data = s ∧
      ((st.pc = sortintsProg.toExecutable.addrOf 219 ∧ rt = 0) ∨
        (st.pc = sortintsProg.toExecutable.addrOf 157 ∧ rt ≠ 0)))
      ⟨s, sortintsProg.toExecutable.addrOf 156⟩ := by
  sym => kstep 1; tactic =>
  simp only [hf]
  by_cases h0 : rt = 0
  · simp only [decide_eq_true h0, ↓reduceIte]
    exact .done _ ⟨rfl, Or.inl ⟨rfl, h0⟩⟩
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, Or.inr ⟨rfl, h0⟩⟩

end Blocks

theorem part_of_pt (P : Par) (a : Array Nat) (s0 nn : Nat) (x : Array Nat) (aa b c d : Nat)
    (hpt : PT P a s0 nn = (x, aa, b, c, d)) :
    partition a Yid s0 nn =
      (swapRun b (s0 + nn - min (d - c) (s0 + nn - d)) (min (d - c) (s0 + nn - d))
        (swapRun s0 (b - min (aa - s0) (b - aa)) (min (aa - s0) (b - aa)) x), b - aa, d - c) := by
  rw [partition_eq]
  show partFinish s0 nn (PT P a s0 nn) = _
  rw [hpt]; rfl

theorem kr_psb {P : Par} {s0 nn : Nat} {rest : List (Nat × Nat)} {y : Array Nat} {ba dc : Nat}
    {s st : MachineData} (h : PSb P s0 nn rest y ba dc s) (hk : KR s st) (hm : st.dmem = s.dmem) :
    PSb P s0 nn rest y ba dc st :=
  psb_of h hk.1 hk.2.1 hm hk.2.2.1 hk.2.2.2.2.1 hk.2.2.2.1 hk.2.2.2.2.2.1

section Blocks
variable [WellFormedLayout sortintsProg]

theorem runr_b (P : Par) (hok : P.Ok) : RunRB P := by
  intro a s0 nn rest s hout hn hrl
  obtain ⟨x, aa, b, c, d, hpt, hcb, hbd, hpsb, hcx, hdx, h10, h13, hax⟩ := hrl
  have hob := outer_bounds hout
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  have hnn : nn < 2 ^ 31 := by have := hok.2.1; omega
  have hpN := hok.2.2.2.2
  have hcuts := exit_cuts P a s0 nn (by omega) hpt
  have hpart := part_of_pt P a s0 nn x aa b c d hpt
  obtain ⟨lf, hlf⟩ : ∃ lf, lf = min (aa - s0) (b - aa) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = swapRun s0 (b - lf) lf x := ⟨_, rfl⟩
  rw [← hlf, ← hy] at hpart
  rw [← hlf, ← hy] at hpsb
  obtain ⟨rt, hrt⟩ : ∃ rt, rt = min (d - c) (s0 + nn - d) := ⟨_, rfl⟩
  rw [← hrt] at hpart
  have hpsb0 := hpsb
  obtain ⟨A, L, ⟨vs, hsav, hrsp, hdf, hmem⟩, ⟨c1, c2, c3, c4, c5, c6⟩, hvb⟩ := hpsb0
  unfold Bd at hbd
  have hlf1 : lf ≤ aa - s0 := by rw [hlf]; exact Nat.min_le_left _ _
  have hlf2 : lf ≤ b - aa := by rw [hlf]; exact Nat.min_le_right _ _
  refine eventually_trans _ _ _ _ (rr_pre s P.p s0 nn d (d - c) hnn (by omega) (by omega) (by omega) (by omega)
    (by omega) hdx c3 c4 h13) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hm1, kq1, hcx1, hdx1, hdi1, hfl⟩
  simp only at hpc hm1 kq1 hcx1 hdx1 hdi1 hfl; subst hpc
  rw [← hrt] at hdx1 hdi1 hfl
  refine eventually_trans _ _ _ _ (rr_jle d1 rt hfl) ?_
  rintro ⟨d3, pc3⟩ ⟨hd3, (⟨hpc, h0⟩ | ⟨hpc, h0⟩)⟩
  all_goals simp only at hd3 hpc; subst d3; subst hpc
  · refine .done _ ⟨rfl, ?_, by rw [hpart, kq1.2.2.2.2.2.2.1]; exact h10,
      by rw [hpart, kq1.2.2.2.2.2.2.2.1]; exact h13⟩
    rw [hpart, h0]
    exact kr_psb hpsb kq1 hm1
  · have hrt1 : rt ≤ d - c := by rw [hrt]; exact Nat.min_le_left _ _
    have hrt2 : rt ≤ s0 + nn - d := by rw [hrt]; exact Nat.min_le_right _ _
    have hmemR := hmem
    rw [fr_rest] at hmemR
    refine eventually_trans _ _ _ _ (rr_mid d1 P.p _ vs (b - aa : Nat) (d - c : Nat) A L P.ra _ s0 nn rt hnn
      (by omega) (by rw [hm1]; exact hmem) (by rw [kq1.1, hrsp])
      (by rw [kq1.2.2.1]; exact c3) hdx1) ?_
    rintro ⟨d4, pc4⟩ ⟨hpc, hm4, kq4, hdx4, hcx4, hdi4, hbx4, h84, hsi4⟩
    simp only at hpc hm4 kq4 hdx4 hcx4 hdi4 hbx4 h84 hsi4; subst hpc
    refine eventually_trans _ _ _ _ (rr_alias d4) ?_
    rintro ⟨d5, pc5⟩ ⟨hpc, hm5, kq5, e1, e2, e3, e4, e5, e6⟩
    simp only at hpc hm5 kq5 e1 e2 e3 e4 e5 e6; subst hpc
    have kq := KR.trans kq1 (KR.trans kq4 kq5)
    have hyN : y.size = P.X.size := hvb.1
    have hxN : x.size = P.X.size := by rw [← hvb.1, hy, swapRun_size]
    have hv : ∀ u, u < rt → y[s0 + nn - rt + u]! = PV P a s0 nn := by
      intro u hu
      have hq : y[s0 + nn - rt + u]! = x[s0 + nn - rt + u]! := by
        rw [hy]; exact swapRun_out s0 (b - lf) lf x (by omega) (by omega) _ (by omega) (by omega)
      have h1 := hcuts.right_eq (s0 + nn - rt + u) (by omega) (by omega)
      have h2 := hvb.2 (s0 + nn - rt + u) (by omega) (by omega)
      rw [hq] at h2 ⊢
      rwa [yid_get h2] at h1
    refine eventually_weaken _ _ _ _ ?_ (rr_sw168 d5 P.p y P.X.size _ (s0 + nn - rt) b rt s0 (nn - rt)
      (PV P a s0 nn) (by omega) (by omega) (by omega) (by omega) hyN hpN (pv31 P a s0 nn) (by omega) (by omega) hv
      (by rw [kq.2.2.2.2.2.2.2.2]; exact hax) (by rw [hm5, hm4, hm1]; exact hmemR)
      (by rw [kq.2.2.1]; exact c3) (by rw [e1, hsi4]; congr 3; omega)
      (by rw [e2, hdi4, hdi1]; congr 3; omega) (by rw [e5, hcx4, hcx1, hcx])
      (by rw [e6, hdx4]; exact hdx1) (by rw [e3, h84]) (by rw [e4, hbx4]))
    rintro st ⟨hpc, hm', kq6⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := KR.trans kq kq6
    rw [← fr_rest, swapRun_comm _ _ y (by omega) rt (by omega) (by omega)] at hm'
    refine ⟨hpc, ?_, by rw [hpart, k7]; exact h10, by rw [hpart, k8]; exact h13⟩
    rw [hpart]
    exact ⟨A, L, ⟨vs, hsav, by rw [k1, hrsp], by rw [k2, hdf], hm'⟩,
      ⟨c1, c2, by rw [k3, c3], by rw [k5, c4], by rw [k4, c5], by rw [k6, c6]⟩,
      vb_swapRun hvb _ _ _ (by omega) (by omega) (by omega) (by omega) hseg⟩

end Blocks

end Track4.Sp.Fn.Sortints.Part
