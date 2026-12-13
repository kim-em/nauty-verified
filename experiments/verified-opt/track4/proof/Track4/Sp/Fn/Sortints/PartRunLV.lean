import Track4.Sp.Fn.Sortints.PartRunL
import Track4.Sp.Fn.Sortints.PartBcast

/-!
# `sortints`'s left block copy, continued: `runl_b : RunLB P` (idx 62 → 143)

After `runl_pre` (`PartRunL`), the copy of `[j, j + k)` to `[i, i + k)` with `v` written back
(`i = s0`, `j = b - left`, `k = left`), equal to `swapRun i j k` because `x[i + u] = v`
(`exit_cuts.left_eq`):
* `rl_one` (idx 139, last cell), `rl_two` (idx 123, 8 bytes: a 64-bit GPR copy and `movq` of
  `pshufd $0xe0` = two copies of `v`, `bc2`), the 16-byte loop `rl_q_body`/`rl_q_loop` (idx 104,
  `movdqu`/`movups`, `xmm0` = `pshufd $0` = four copies of `v`, `bc4`), `rl_q_tail` (111);
* the dispatch `rl_sw93` (`left = 1` → scalar loop `rl_sc_entry`, `left ≤ 3` → `rl_two`, else the
  16-byte loop), the alias test `rl_alias`/`rl_sw92` (83 → 92), `rl_sw`, `rl_jle` (82), `runl_b`.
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
  blk_store ovl_swap toInt64_ofNat xmm_int idx16 e32 zx64 tw32 andm4c addq cond_le3 ushr2 shl4q l4nn)

theorem Kp.trans {s t u : MachineData} (h1 : Kp s t) (h2 : Kp t u) : Kp s u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11⟩

theorem rl128 (z : ZmmValue) (X : BitVec 128) : BitVec.ofNat 128 (BitVec.replaceLow z X).toNat = X :=
  BitVec.toInt_inj.mp (xmm_int z X)

theorem rl128' (z : ZmmValue) (X : BitVec 128) : BitVec.setWidth 128 (BitVec.replaceLow z X) = X := by
  have h := rl128 z X
  rwa [BitVec.ofNat_toNat] at h

theorem eaxW (z : ZmmValue) (rax : UInt64) (v : Nat) (hax : rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v) :
    (BitVec.ofNat 128 (BitVec.replaceLow z (BitVec.setWidth 128 (BitVec.ofNat 32 rax.toNat))).toNat).setWidth 32 =
      BitVec.ofNat 32 v := by
  rw [rl128, BitVec.setWidth_setWidth_of_le _ (by decide), ← hax, UInt64.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem eaxW2 (rax : UInt64) (v : Nat) (hax : rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v) :
    (BitVec.setWidth 128 (BitVec.ofNat 32 rax.toNat)).setWidth 32 = BitVec.ofNat 32 v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), ← hax, UInt64.toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem shl2 (q : Nat) (hq : q < 2 ^ 31) : BitVec.ofNat 64 q <<< 2 = BitVec.ofNat 64 (4 * q) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem add8 (p : BitVec 64) (u : Nat) :
    p + BitVec.ofNat 64 (4 * u) + 8#64 = p + BitVec.ofNat 64 (4 * (u + 2)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem subK (p : BitVec 64) (j k q : Nat) (hb : p.toNat + 4 * (j + k + q) < 2 ^ 63) :
    p + BitVec.ofNat 64 (4 * (j + k + q)) - BitVec.ofNat 64 (4 * k) = p + BitVec.ofNat 64 (4 * (j + q)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section Blocks
variable [WellFormedLayout sortintsProg]
use_sort_avx

set_option maxHeartbeats 2000000 in
/-- `L4081dc` (idx 139): the last single copy `x[u] := x[w]; x[w] := v` (a swap, as `x[u] = v`). -/
theorem rl_one (s : MachineData) (p : BitVec 64) (y : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (u w v : Nat) (huw : u + 1 ≤ w) (hwN : w + 1 ≤ N) (hN : y.size = N) (hyu : y[u]! = v) (hv31 : v < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R)
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (4 * u))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * w)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 143 ∧ SwP s p N R (swapRun u w 1 y) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 139⟩ := by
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
      exact h8.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, rdw', h8]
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
  exact .done _ ⟨rfl, m2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

set_option maxHeartbeats 2000000 in
/-- `L4081ac` (idx 123): the 8-byte copy of cells `j + q, j + q + 1` to `i + q, i + q + 1` with `v`
written back, then maybe one more cell. -/
theorem rl_two (s : MachineData) (p : BitVec 64) (y : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k q v : Nat) (hq : q + 2 ≤ k) (hk3 : k ≤ q + 3) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : y.size = N)
    (hk31 : k < 2 ^ 31) (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31)
    (hv : ∀ u, u < k - q → y[i + q + u]! = v)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R)
    (h12 : s.regs.r12.toBitVec = BitVec.ofNat 64 q) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (4 * k))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * (j + k)))
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (k - q))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * (j + q)))
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (4 * (i + q))) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 143 ∧ SwP s p N R (swapRun (i + q) (j + q) (k - q) y) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 123⟩ := by
  sym => kstep 0; kstep 1; kstep 1; kstep 1; kstep 1; tactic =>
  rename_i vdi sdi
  have hvdi : vdi = p + BitVec.ofNat 64 (4 * (j + q)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hbx]
    rw [leaR _ _ p (j + k) q hcx h12 (by omega)]
    exact subK p j k q (by omega)
  clear_value vdi sdi; subst hvdi
  have hW := eaxW s.zmms.zmm3 s.regs.rax v hax
  generalize BitVec.ofNat 128 (BitVec.replaceLow s.zmms.zmm3 (BitVec.setWidth 128 (BitVec.ofNat 32 s.regs.rax.toNat))).toNat = W at hW ⊢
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
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq]
      rw [leaR _ _ p i q h15 h12 (by omega)]; rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  rw [leaR _ _ p i q h15 h12 (by omega), show p + BitVec.ofNat 64 (4 * (i + q)) = cellAddr 4 p (i + q) from rfl]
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
    (bc2 W v hv31 hW (arrInt y) (i + q) (fun u hu => by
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
  rename_i vc sc vd sd
  have hvc : vc = p + BitVec.ofNat 64 (4 * (j + q + 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hsi]
    first | exact add8 p (j + q) | (rw [BitVec.add_comm]; exact add8 p (j + q))
  have hvd : vd = p + BitVec.ofNat 64 (4 * (i + q + 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h8]
    first | exact add8 p (i + q) | (rw [BitVec.add_comm]; exact add8 p (i + q))
  clear_value vc vd; subst hvc hvd
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : sz.zf = decide (k - q = 2) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      e32 hbp]
    rw [Track4.cond_z32, hbp]
    rcases (show k - q = 2 ∨ k - q = 3 by omega) with h | h <;> rw [h] <;> decide
  clear_value sz vz sc sd
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases h2 : k - q = 2
  · simp only [h2, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, m2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h3 : k - q = 3 := by omega
    have hy2 : (swapRun (i + q) (j + q) 2 y)[i + q + 2]! = v := by
      rw [swapRun_out _ _ _ y (by omega) (by omega) _ (by omega) (by omega)]
      exact hv 2 (by omega)
    refine eventually_weaken _ _ _ _ ?_ (rl_one _ p _ N R (i + q + 2) (j + q + 2) v (by omega) (by omega)
      (by rw [swapRun_size]; exact hN) hy2 hv31 hax m2 rfl rfl)
    rintro st ⟨hpc, hm, hkp⟩
    refine ⟨hpc, ?_, Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp⟩
    rw [h3, show 3 = 2 + 1 from rfl, swapRun_add]; exact hm

end Blocks

/-- The 16-byte loop's head `L408170` (idx 104) after `t` chunks; `xmm0` holds the broadcast of `v`. -/
def QI (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop) (i j m t : Nat)
    (W : BitVec 128) (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j (4 * t) x)) N ⋆ R) ∧ Kp s0 st ∧
    st.regs.r8.toBitVec = BitVec.ofNat 64 (16 * t) ∧ st.regs.rbp.toBitVec = BitVec.ofNat 64 (16 * m) ∧
    st.regs.rsi = s0.regs.rsi ∧ st.regs.rdi = s0.regs.rdi ∧ st.regs.rbx = s0.regs.rbx ∧
    BitVec.setWidth 128 st.zmms.zmm0 = W.shuffleDwords 0#8

section Blocks
variable [WellFormedLayout sortintsProg]
use_sort_avx

set_option maxHeartbeats 2000000 in
theorem rl_q_body (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j m t v : Nat) (W : BitVec 128) (hij : i + 4 * m ≤ j) (hjN : j + 4 * m ≤ N) (htm : t < m) (hm : m < 2 ^ 30)
    (hN : x.size = N) (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31)
    (hW : W.setWidth 32 = BitVec.ofNat 32 v) (hv : ∀ u, u < 4 * m → x[i + u]! = v)
    (h15 : s0.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi0 : s0.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j)) (hI : QI s0 p x N R i j m t W s) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      (st.pc = sortintsProg.toExecutable.addrOf 104 ∧ t + 1 < m ∧ QI s0 p x N R i j m (t + 1) W st.data) ∨
      (st.pc = sortintsProg.toExecutable.addrOf 111 ∧ t + 1 = m ∧ QI s0 p x N R i j m (t + 1) W st.data))
      ⟨s, sortintsProg.toExecutable.addrOf 104⟩ := by
  obtain ⟨hmem, hkp, h8, hbp, hsi, hdi, hbx, hz0⟩ := hI
  have h15' : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i) := by rw [hkp.2.2.1, h15]
  have hsi' : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j) := by rw [hsi, hsi0]
  have hz0' : BitVec.ofNat 128 s.zmms.zmm0.toNat = W.shuffleDwords 0#8 :=
    (BitVec.ofNat_toNat 128 (s.zmms.zmm0 : BitVec 512)).trans hz0
  have hy := swapRun_size i j (4 * t) x
  have hyv : ∀ u, u < 4 → arrInt (swapRun i j (4 * t) x) (i + 4 * t + u) = (v : Int) := by
    intro u hu
    show ((swapRun i j (4 * t) x)[i + 4 * t + u]! : Int) = v
    rw [swapRun_out i j (4 * t) x (by omega) (by omega) _ (by omega) (by omega),
      show i + 4 * t + u = i + (4 * t + u) by omega, hv _ (by omega)]
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := j + 4 * t) (k := 4) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := i + 4 * t) (k := 4) (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      rw [hsi', h8, idx16 p j t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      rw [h15', h8, idx16 p i t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [xmm_int]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, add_ofInt0,
    BitVec.ofNat_toNat, h15', h8, idx16 p i t (by omega)]
  have m1 := blk_store hmem (i := i + 4 * t) (k := 4) (by omega) (by omega) 16 rfl _ (arrInt (swapRun i j (4 * t) x))
    (j + 4 * t) (Memcpy.toBytes_ofInt_ofBytes 16 _ (blk_length (arrInt (swapRun i j (4 * t) x)) (j + 4 * t) 4))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + 4 * t) (k := 4) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rw [hsi', h8, idx16 p j t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, hsi', h8, idx16 p j t (by omega), hz0, hz0']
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
    exact .done _ (Or.inr ⟨rfl, hm1.symm, m2, hkp, rfl, hbp, hsi, hdi, hbx, hz0⟩)
  · simp only [decide_eq_false hm1, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, m2, hkp, rfl, hbp, hsi, hdi, hbx, hz0⟩)

theorem rl_q_loop (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j m v : Nat) (W : BitVec 128) (hij : i + 4 * m ≤ j) (hjN : j + 4 * m ≤ N) (hm : m < 2 ^ 30)
    (hN : x.size = N) (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31)
    (hW : W.setWidth 32 = BitVec.ofNat 32 v) (hv : ∀ u, u < 4 * m → x[i + u]! = v)
    (h15 : s0.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi0 : s0.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j)) :
    ∀ n t s, m = t + n + 1 → QI s0 p x N R i j m t W s →
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 111 ∧ QI s0 p x N R i j m m W st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 104⟩ := by
  intro n
  induction n with
  | zero =>
    intro t s hk hI
    refine eventually_weaken _ _ _ _ ?_
      (rl_q_body s0 s p x N R i j m t v W hij hjN (by omega) hm hN hpN hv31 hW hv h15 hsi0 hI)
    rintro st (⟨_, hlt, _⟩ | ⟨hpc, he, hI'⟩)
    · omega
    · rw [he] at hI'; exact ⟨hpc, hI'⟩
  | succ n ih =>
    intro t s hk hI
    refine eventually_trans _ _ _ _
      (rl_q_body s0 s p x N R i j m t v W hij hjN (by omega) hm hN hpN hv31 hW hv h15 hsi0 hI) ?_
    rintro ⟨d, pc⟩ (⟨hpc, _, hI'⟩ | ⟨hpc, he, hI'⟩)
    · simp only at hpc; subst hpc
      exact ih (t + 1) d (by omega) hI'
    · omega

theorem sub4m (k m : Nat) (hm : 4 * m ≤ k) (hk : k < 2 ^ 31) :
    BitVec.ofNat 32 k - BitVec.ofNat 32 (4 * m) = BitVec.ofNat 32 (k - 4 * m) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

set_option maxHeartbeats 2000000 in
/-- idx 111 → 143: after the 16-byte loop, the remaining `k mod 4` cells. -/
theorem rl_q_tail (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k m v : Nat) (W : BitVec 128) (hm : m = k / 4) (h4 : 4 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j)
    (hjN : j + k ≤ N) (hN : x.size = N) (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31)
    (hv : ∀ u, u < k → x[i + u]! = v) (hax : s0.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (h15 : s0.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi0 : s0.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hdi0 : s0.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hbx0 : s0.regs.rbx.toBitVec = BitVec.ofNat 64 (4 * k))
    (hcx0 : s0.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * (j + k)))
    (hI : QI s0 p x N R i j m m W s) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 143 ∧ SwP s0 p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 111⟩ := by
  obtain ⟨hmem, hkp, h8, hbp, hsi', hdi', hbx', hz0⟩ := hI
  have h15' : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i) := by rw [hkp.2.2.1, h15]
  have hsis : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 k := by rw [hdi', hdi0]
  have hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j) := by rw [hsi', hsi0]
  have hax' : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v := by rw [hkp.2.2.2.2.2.2.2.2.1, hax]
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (4 * m) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      e32 hsis, rdw]
    rw [hm]; exact andm4c k (by omega)
  clear_value va; subst hva
  sym => kstep 1; kstep 1; tactic =>
  have h4m : 4 * m < 2 ^ 31 := by omega
  simp only [address_size, Int64.reduceToInt, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    zx64 _ (show 4 * m < 2 ^ 32 by omega), tw32, toInt64_ofNat (show 4 * m < 2 ^ 63 by omega)]
  rw [l4nn _ h4m]
  sym => kstep 1; kstep 1; tactic =>
  rename_i vc sc vd sd
  have hvc : vc = p + BitVec.ofNat 64 (4 * (j + 4 * m)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hsi]
    first | exact addq p j m | (rw [BitVec.add_comm]; exact addq p j m)
  have hvd : vd = p + BitVec.ofNat 64 (4 * (i + 4 * m)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h15']
    first | exact addq p i m | (rw [BitVec.add_comm]; exact addq p i m)
  clear_value sc sd vc vd; subst hvc hvd
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : sz.zf = decide (4 * m = k) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      e32 hsis, hsis, tw32]
    rw [Track4.cond_z32]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value sz vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases he : 4 * m = k
  · simp only [decide_eq_true he, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [← he]
    exact .done _ ⟨rfl, hmem, Kp.trans hkp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; kstep 1; kstep 1; tactic =>
    rename_i vs ss vo so
    have hvs : vs = BitVec.ofNat 32 (k - 4 * m) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        e32 hsis, hsis, tw32]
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
      rw [swapRun_out i j (4 * m) x (by omega) (by omega) _ (by omega) (by omega),
        show i + 4 * m + u = i + (4 * m + u) by omega, hv _ (by omega)]
    by_cases h1 : k - 4 * m = 1
    · simp only [decide_eq_true h1, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (rl_one _ p _ N R (i + 4 * m) (j + 4 * m) v (by omega) (by omega)
        (by rw [hy]; exact hN) (by have := hyv 0 (by omega); simpa using this) hv31 hax' hmem rfl rfl)
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, Kp.trans hkp (Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp')⟩
      rw [show k = 4 * m + 1 by omega, swapRun_add]; exact hm'
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (rl_two _ p _ N R i j k (4 * m) v (by omega) (by omega) hij hjN
        (by rw [hy]; exact hN) hk31 hpN hv31 hyv hax' hmem rfl (by rw [hbx', hbx0])
        (by rw [hkp.2.2.2.2.2.2.1, hcx0]) h15'
        (by simp only [rdw', BitVec.ofNat_toNat, BitVec.setWidth_eq, zx64 _ (show k - 4 * m < 2 ^ 32 by omega), tw32])
        rfl rfl)
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, Kp.trans hkp (Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp')⟩
      rw [show k = 4 * m + (k - 4 * m) by omega, swapRun_add]; exact hm'

set_option maxHeartbeats 4000000 in
/-- idx 93 → 143: `left = 1` (scalar loop), `left ≤ 3` (8-byte step), else the 16-byte loop. -/
theorem rl_sw93 (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k v : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31) (hv : ∀ u, u < k → x[i + u]! = v)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * (j + k)))
    (hdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (4 * k)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 143 ∧ SwP s p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 93⟩ := by
  sym => kstep 1; tactic =>
  rename_i vo so
  have ho : so.zf = decide (k = 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      rdw, e32 hdi, hdi]
    rw [Track4.cond_z32]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value so vo
  sym => kstep 1; tactic =>
  simp only [ho]
  by_cases h1 : k = 1
  · simp only [decide_eq_true h1, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rl_sc_entry _ p x N R i j k v hk hk31 hij hjN hN hpN hv hv31 hax hmem
      h15 hsi h8)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
  · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; kstep 1; tactic =>
    rename_i vt st
    have hle : ((st.sf != st.of) || st.zf) = decide (k ≤ 3) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        rdw, e32 hdi, hdi]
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
      refine eventually_weaken _ _ _ _ ?_ (rl_two _ p x N R i j k 0 v (by omega) (by omega) hij hjN hN hk31 hpN
        hv31 (by simpa using hv) hax hmem rfl hbx hcx h15
        (by simp only [rdw', e32 hdi, Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw2, hdi])
        (by rw [hsi, Nat.add_zero]) (by rw [h15, Nat.add_zero]))
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
      simpa using hm'
    · simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; kstep 1; tactic =>
      rename_i cnt
      have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False', ite_True']
      sym => kstep 0; tactic =>
      simp only [e32 hdi, zx64 _ (show k < 2 ^ 32 by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq, tw32, rdw, sw2,
        hdi, ushr2 k (by omega), zx64 _ (show k / 4 < 2 ^ 32 by omega)]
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
      refine eventually_trans _ _ _ _ (rl_q_loop _ p x N R i j (k / 4) v W (by omega) (by omega) (by omega) hN hpN
        hv31 hW (fun u hu => hv u (by omega)) h15 hsi
        (k / 4 - 1) 0 _ (by omega) ⟨by rw [Nat.mul_zero, swapRun_zero]; exact hmem,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, rfl, rfl, rfl, rfl, rl128' _ _⟩) ?_
      rintro ⟨d, pc⟩ ⟨hpc, hI⟩
      simp only at hpc; subst hpc
      refine eventually_weaken _ _ _ _ ?_ (rl_q_tail _ d p x N R i j k (k / 4) v W rfl (by omega) hk31 hij hjN hN
        hpN hv31 hv hax h15 hsi hdi hbx hcx hI)
      rintro st ⟨hpc, hm', hkp'⟩
      exact ⟨hpc, hm', Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩

set_option maxHeartbeats 2000000 in
/-- idx 83 → 92: the alias test (only `rbp`, `r12` and the flags change). -/
theorem rl_alias (s : MachineData) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 92 ∧ st.data.dmem = s.dmem ∧ Kp s st.data ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rbx = s.regs.rbx)
      ⟨s, sortintsProg.toExecutable.addrOf 83⟩ := by
  sym => kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; tactic =>
  exact .done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- idx 92: `je` to the scalar loop or on to 93. -/
theorem rl_sw92 (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k v : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31) (hv : ∀ u, u < k → x[i + u]! = v)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * (j + k)))
    (hdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (4 * k)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 143 ∧ SwP s p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 92⟩ := by
  sym => kstep 1; tactic =>
  by_cases hz : s.status.zf = true
  · simp only [hz, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rl_sc_entry _ p x N R i j k v hk hk31 hij hjN hN hpN hv hv31 hax hmem
      h15 hsi h8)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rl_sw93 _ p x N R i j k v hk hk31 hij hjN hN hpN hv31 hv hax hmem
      h15 hsi hcx hdi h8 hbx)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩

/-- idx 83 → 143: the block copy of `[j, j + k)` to `[i, i + k)` with `v` written back, `1 ≤ k`. -/
theorem rl_sw (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k v : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv31 : v < 2 ^ 31) (hv : ∀ u, u < k → x[i + u]! = v)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * (j + k)))
    (hdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (4 * k)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 143 ∧ SwP s p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 83⟩ := by
  refine eventually_trans _ _ _ _ (rl_alias s) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hdm, hkp, hs, hd, h8', hb⟩
  simp only at hpc hdm hkp hs hd h8' hb; subst hpc
  refine eventually_weaken _ _ _ _ ?_ (rl_sw92 d p x N R i j k v hk hk31 hij hjN hN hpN hv31 hv
    (by rw [hkp.2.2.2.2.2.2.2.2.1, hax]) (by rw [hdm]; exact hmem)
    (by rw [hkp.2.2.1, h15]) (by rw [hs, hsi]) (by rw [hkp.2.2.2.2.2.2.1, hcx]) (by rw [hd, hdi])
    (by rw [h8', h8]) (by rw [hb, hbx]))
  rintro st ⟨hpc, hm', hkp'⟩
  exact ⟨hpc, hm', Kp.trans hkp hkp'⟩

/-- The `jle` at idx 82. -/
theorem rl_jle (s : MachineData) (lf : Nat)
    (hf : (s.status.sf != s.status.of || s.status.zf) = decide (lf = 0)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st => st.data = s ∧
      ((st.pc = sortintsProg.toExecutable.addrOf 143 ∧ lf = 0) ∨
        (st.pc = sortintsProg.toExecutable.addrOf 83 ∧ lf ≠ 0)))
      ⟨s, sortintsProg.toExecutable.addrOf 82⟩ := by
  sym => kstep 1; tactic =>
  simp only [hf]
  by_cases h0 : lf = 0
  · simp only [decide_eq_true h0, ↓reduceIte]
    exact .done _ ⟨rfl, Or.inl ⟨rfl, h0⟩⟩
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, Or.inr ⟨rfl, h0⟩⟩

theorem runl_b (P : Par) (hok : P.Ok) : RunLB P := by
  intro a s0 nn rest s hout hn hex
  obtain ⟨x, aa, b, c, d, hpt, hcb, hbd, hps, hcx, hbp, hdx, h8, hax⟩ := hex
  have hob := outer_bounds hout
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  have hnn : nn < 2 ^ 31 := by have := hok.2.1; omega
  have hpN := hok.2.2.2.2
  have hcuts := exit_cuts P a s0 nn (by omega) hpt
  refine eventually_trans _ _ _ _ (runl_pre P hok s0 nn rest s hn hseg x aa b c d _ hnn hcb hbd hps hcx hbp hdx h8
    hax) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hlq, hfl⟩
  simp only at hpc; subst hpc
  obtain ⟨lf, hlf⟩ : ∃ lf, lf = min (aa - s0) (b - aa) := ⟨_, rfl⟩
  rw [← hlf] at hlq hfl
  refine eventually_trans _ _ _ _ (rl_jle d1 lf hfl) ?_
  rintro ⟨d2, pc2⟩ ⟨hd2, (⟨hpc, h0⟩ | ⟨hpc, h0⟩)⟩
  all_goals simp only at hd2 hpc; subst hd2 hpc
  · obtain ⟨hpsb, hcx', hdx', h10, h13, -, -, -, -, hax'⟩ := hlq
    refine .done _ ⟨rfl, x, aa, b, c, d, hpt, hcb, hbd, ?_, hcx', hdx', by rw [h10, tw32],
      by rw [h13, tw32], hax'⟩
    rw [← hlf, h0]; exact hpsb
  · obtain ⟨hpsb, hcx', hdx', h10, h13, hdi, h8', hbx, hsi, hax'⟩ := hlq
    obtain ⟨A, L, ⟨vs, hsav, hrsp, hdf, hmem⟩, ⟨c1, c2, c3, c4, c5, c6⟩, hvb⟩ := hpsb
    rw [fr_rest] at hmem
    unfold Bd at hbd
    have hlf1 : lf ≤ aa - s0 := by rw [hlf]; exact Nat.min_le_left _ _
    have hlf2 : lf ≤ b - aa := by rw [hlf]; exact Nat.min_le_right _ _
    have hv : ∀ u, u < lf → x[s0 + u]! = PV P a s0 nn := by
      intro u hu
      have h1 := hcuts.left_eq (s0 + u) (by omega) (by omega)
      rwa [yid_get (hvb.2 (s0 + u) (by omega) (by omega))] at h1
    refine eventually_weaken _ _ _ _ ?_ (rl_sw _ P.p x P.X.size _ s0 (b - lf) lf (PV P a s0 nn) (by omega)
      (by omega) (by omega) (by omega) hvb.1 hpN (pv31 P a s0 nn) hv hax' hmem c3 hsi
      (by rw [hcx']; congr 3; omega) hdi h8' hbx)
    rintro st ⟨hpc, hm', kp⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := kp
    subst hlf
    refine ⟨hpc, x, aa, b, c, d, hpt, hcb, ⟨hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2⟩,
      ⟨A, L, ⟨vs, hsav, by rw [k1, hrsp], by rw [k2, hdf], by rw [fr_rest]; exact hm'⟩,
        ⟨c1, c2, by rw [k3, c3], by rw [k5, c4], by rw [k4, c5], by rw [k6, c6]⟩,
        vb_swapRun hvb _ _ _ (by omega) (by omega) (by omega) (by omega) hseg⟩,
      by rw [k7, hcx'], by rw [k8, hdx'], by rw [k10, h10, tw32], by rw [k11, h13, tw32], by rw [k9, hax']⟩

end Blocks

end Track4.Sp.Fn.Sortints.Part
