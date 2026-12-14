import Track4.Sp.Fn.Search.Firstpath.LeafC

/-!
# `firstpathnode0`'s leaf path: the `canonlab := lab` loops

The second copy, `memcpy(canonlab, lab, n)`: the scalar loop `L403988` (634–639) or the 16-byte
loop `L4036d8` (458–463). The `lab` cells are at `r13`, the `canonlab` cells at `rdi`.

* `FCq`: the memory (`i` cells copied), `LK`, and `rdi`, `rsi`, `r12` kept.
* `f2s_step`, `f2s_loop`: the scalar loop; `f2q_step`, `f2q_loop`: the 16-byte loop.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Fn.Doref (sep_at store_at)
open Track4.Sp.IO (ite_True' ite_False')

/-- The `canonlab` copy's state: `i` cells done, `LK`, and `rdi`, `rsi`, `r12` kept. -/
structure FCq (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  mem : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (lcp vs wd i) n ⋆ K)
  lk : LK s0 s
  rdi : s.regs.rdi = s0.regs.rdi
  rsi : s.regs.rsi = s0.regs.rsi
  r12 : s.regs.r12 = s0.regs.r12

theorem FCq.mk' {pL pD : BitVec 64} {vs wd : Nat → Int} {K : Mem 64 → Prop} {n : Nat}
    {s0 : MachineData} {i i' : Nat} {s s' : MachineData} (h : FCq pL pD vs wd K n s0 i s)
    (hr : s'.regs = s.regs) (hd : s'.df = s.df)
    (hm : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (lcp vs wd i') n ⋆ K)) :
    FCq pL pD vs wd K n s0 i' s' :=
  ⟨hm, h.lk.of_regs hr hd, by rw [hr]; exact h.rdi, by rw [hr]; exact h.rsi,
    by rw [hr]; exact h.r12⟩

section C
attribute [local instance] chunk020_layout
use_sp_prune_avx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One scalar iteration `L403988` (634): cell `i`. -/
theorem f2s_step (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr13 : s0.regs.r13.toBitVec = pL) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hn : n < 2 ^ 31) (i : Nat) (hi : i < n) (s : MachineData) (h : FCq pL pD vs wd K n s0 i s)
    (hidx : s.regs.rdx.toBitVec = BitVec.ofNat 64 i)
    (hr11 : s.regs.r10.toBitVec = BitVec.ofNat 64 n) (Q : MachineState → Prop)
    (hk : ∀ s', FCq pL pD vs wd K n s0 (i + 1) s' →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 1) → s'.regs.r10 = s.regs.r10 →
      Eventually (step1 chunk020.toExecutable) Q
        ⟨s', chunk020.toExecutable.addrOf (if i + 1 < n then 634 else 640)⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 634⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hr13' : s.regs.r13.toBitVec = pL := by rw [h.lk.r13]; exact hr13
  have hrdi' : s.regs.rdi.toBitVec = pD := by rw [h.rdi]; exact hrdi
  obtain ⟨F1, h1⟩ := CellsAt.load h.mem (i := i) hi
  have hm' : s.dmem =⋆ CellsAt 4 pD (lcp vs wd i) n ⋆ (CellsAt 4 pL vs n ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  obtain ⟨F2, h2⟩ := CellsAt.load hm' (i := i) hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at h1 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr13', hidx]
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at h2 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', hidx]
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (lcp vs wd (i + 1)) n ⋆ K) := by
    subst hs
    rw [lcp_succ]
    refine fp_conv (by ac_rfl) (store_at (a' := cellAddr 4 pD i) ?_
      (lf_store_bytes (v' := vs i) ?_ (CellsAt.store hm' hi _)))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', hidx]
      laddr
    · rw [lf_cp_val]; exact lf_cp_bytes _
  have hr : s'.regs.rdi = s.regs.rdi ∧ s'.regs.rsi = s.regs.rsi ∧ s'.regs.r9 = s.regs.r9 ∧
      s'.regs.r10 = s.regs.r10 ∧ s'.regs.rdx = s.regs.rdx := by subst hs; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hO : FCq pL pD vs wd K n s0 (i + 1) s' := by
    subst hs
    exact ⟨hm1, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8, h.lk.r13, h.lk.r14,
      h.lk.r15, h.lk.df⟩, h.rdi, h.rsi, h.r12⟩
  have hra : s'.regs.rdx.toBitVec = BitVec.ofNat 64 i := by rw [hr.2.2.2.2]; exact hidx
  have hrs : s'.regs.r10 = s.regs.r10 := hr.2.2.2.1
  have hrs' : s'.regs.r10.toBitVec = BitVec.ofNat 64 n := by rw [hrs]; exact hr11
  clear hs hm1 hm' h1 h2 h hr
  sym =>
  kstep 1
  tactic =>
  rename_i x _
  have hx : x = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hra]
    bv_omega
  clear_value x; subst hx
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 n - BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrs',
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [cond_z64, Track4.Fn.Refine1.Place.ofN64_inj (show n < 2 ^ 64 by omega)
    (show i + 1 < 2 ^ 64 by omega)]
  by_cases hlt : i + 1 < n
  · simp only [decide_eq_false (show ¬n = i + 1 by omega), Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (634 : Nat) = if i + 1 < n then 634 else 640 from (if_pos hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdi, hO.rsi, hO.r12⟩ rfl hrs
  · simp only [decide_eq_true (show n = i + 1 by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (640 : Nat) = if i + 1 < n then 634 else 640 from (if_neg hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdi, hO.rsi, hO.r12⟩ rfl hrs

/-- The scalar loop from cell `i` to its exit at 640. -/
theorem f2s_loop (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr13 : s0.regs.r13.toBitVec = pL) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hn : n < 2 ^ 31) (Q : MachineState → Prop)
    (hK : ∀ s', FCq pL pD vs wd K n s0 n s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 640⟩) :
    ∀ k i, n - i = k → i < n → ∀ s, FCq pL pD vs wd K n s0 i s →
      s.regs.rdx.toBitVec = BitVec.ofNat 64 i → s.regs.r10.toBitVec = BitVec.ofNat 64 n →
      Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 634⟩ := by
  intro k
  induction k with
  | zero => intro i hk hi; omega
  | succ k ih =>
    intro i hk hi s h hidx hr11
    refine f2s_step pL pD vs wd K n s0 hr13 hrdi hn i hi s h hidx hr11 Q fun s' h' hra hrs => ?_
    by_cases hlt : i + 1 < n
    · rw [if_pos hlt]
      exact ih (i + 1) (by omega) hlt s' h' hra (by rw [hrs]; exact hr11)
    · rw [if_neg hlt]
      have e : i + 1 = n := by omega
      rw [e] at h'
      exact hK s' h'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One 16-byte iteration `L4036d8` (458): cells `4j .. 4j+3`. -/
theorem f2q_step (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr13 : s0.regs.r13.toBitVec = pL) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hn : n < 2 ^ 31) (j : Nat) (hj : j < n / 4) (s : MachineData)
    (h : FCq pL pD vs wd K n s0 (4 * j) s)
    (hidx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * j))
    (hr10 : s.regs.r9.toBitVec = BitVec.ofNat 64 (16 * (n / 4))) (Q : MachineState → Prop)
    (hk : ∀ s', FCq pL pD vs wd K n s0 (4 * (j + 1)) s' →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * (j + 1)) → s'.regs.r9 = s.regs.r9 →
      Eventually (step1 chunk020.toExecutable) Q
        ⟨s', chunk020.toExecutable.addrOf (if j + 1 < n / 4 then 458 else 464)⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 458⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hr13' : s.regs.r13.toBitVec = pL := by rw [h.lk.r13]; exact hr13
  have hrdi' : s.regs.rdi.toBitVec = pD := by rw [h.rdi]; exact hrdi
  have hq : 4 * j + 4 ≤ n := by omega
  have hLq := h.mem
  rw [Track4.Fn.Refine1.Place.cells_quad _ _ hq, sep_assoc] at hLq
  have hm' : s.dmem =⋆ CellsAt 4 pD (lcp vs wd (4 * j)) n ⋆ (CellsAt 4 pL vs n ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  have hDq := hm'
  rw [Track4.Fn.Refine1.Place.cells_quad _ _ hq, sep_assoc] at hDq
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at hLq ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr13', hidx]
    laddr
  case h_len => exact Track4.Fn.Refine1.Place.quadB_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at hDq ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', hidx]
    laddr
  case h_len => exact Track4.Fn.Refine1.Place.quadB_length _ _
  kstep 0
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (lcp vs wd (4 * (j + 1))) n ⋆ K) := by
    subst hs
    rw [← lcp_quad]
    refine fp_conv (by ac_rfl) (Track4.Fn.Refine1.Place.store_quad' hm' hq vs ?_ rfl _ ?_)
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', hidx]
      laddr
    · exact Track4.Fn.Refine1.Place.qx_val _ _ (Track4.Fn.Refine1.Place.quadB_length _ _)
  have hr : s'.regs = s.regs := by subst hs; rfl
  have hd : s'.df = s.df := by subst hs; rfl
  have hO := FCq.mk' h hr hd hm1
  have hra : s'.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * j) := by rw [hr]; exact hidx
  have hrc : s'.regs.r9.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) := by rw [hr]; exact hr10
  have hrc' : s'.regs.r9 = s.regs.r9 := by rw [hr]
  clear hs hm1 hLq hDq hm'
  sym =>
  kstep 3
  tactic =>
  rename_i x _ v _
  have hx : x = BitVec.ofNat 64 (16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hra]
    bv_omega
  clear_value x; subst hx
  have hv : v = BitVec.ofNat 64 (16 * (j + 1)) - BitVec.ofNat 64 (16 * (n / 4)) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrc, hr10, hr,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v; subst hv
  simp only [cond_z64, Track4.Fn.Refine1.Place.ofN64_inj (show 16 * (j + 1) < 2 ^ 64 by omega)
    (show 16 * (n / 4) < 2 ^ 64 by omega)]
  by_cases hlt : j + 1 < n / 4
  · simp only [decide_eq_false (show ¬16 * (j + 1) = 16 * (n / 4) by omega), Bool.not_false,
      ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (458 : Nat) = if j + 1 < n / 4 then 458 else 464 from (if_pos hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdi, hO.rsi, hO.r12⟩ rfl hrc'
  · simp only [decide_eq_true (show 16 * (j + 1) = 16 * (n / 4) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (464 : Nat) = if j + 1 < n / 4 then 458 else 464 from (if_neg hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdi, hO.rsi, hO.r12⟩ rfl hrc'

/-- The 16-byte loop from block `j` to its exit at 464. -/
theorem f2q_loop (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr13 : s0.regs.r13.toBitVec = pL) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hn : n < 2 ^ 31) (Q : MachineState → Prop)
    (hK : ∀ s', FCq pL pD vs wd K n s0 (4 * (n / 4)) s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 464⟩) :
    ∀ k j, n / 4 - j = k → j < n / 4 → ∀ s, FCq pL pD vs wd K n s0 (4 * j) s →
      s.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * j) →
      s.regs.r9.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) →
      Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 458⟩ := by
  intro k
  induction k with
  | zero => intro j hk hj; omega
  | succ k ih =>
    intro j hk hj s h hidx hr10
    refine f2q_step pL pD vs wd K n s0 hr13 hrdi hn j hj s h hidx hr10 Q fun s' h' hra hrc => ?_
    by_cases hlt : j + 1 < n / 4
    · rw [if_pos hlt]
      exact ih (j + 1) (by omega) hlt s' h' hra (by rw [hrc]; exact hr10)
    · rw [if_neg hlt]
      have e : j + 1 = n / 4 := by omega
      rw [e] at h'
      exact hK s' h'


end C

end Track4.Sp.Search.Firstpath
