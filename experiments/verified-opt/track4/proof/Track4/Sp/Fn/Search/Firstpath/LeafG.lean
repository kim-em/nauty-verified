import Track4.Sp.Fn.Search.Firstpath.LeafF

/-!
# `firstpathnode0`'s leaf path: the `canoncode` loops

`canoncode[0..level] := firstcode[0..level]` (`short`s) as gcc emits it: the scalar loop
`L4039a8` (645), the 16-byte loop `L403778` (501), the 8-byte step `L4037a8` (517) and the
tail `L4037be` (525).

* `FCc`: the memory (`i` cells copied) and the registers the loops keep.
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

/-- The `canoncode` copy's state: `i` cells done, `LK`, and `rdi`, `rsi` kept. -/
structure FCc (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N : Nat)
    (s0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  mem : s.dmem =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD (lcp vs wd i) N ⋆ K)
  lk : LK s0 s
  rdi : s.regs.rdi = s0.regs.rdi
  rsi : s.regs.rsi = s0.regs.rsi

theorem lf_cp_val16 (y : BitVec 16) :
    BitVec.ofNat 16 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32 y)).toNat).toNat = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have := y.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem lf_cp_bytes2 (x : Int) :
    Int.toBytes 2 (BitVec.ofInt 16 (Int.ofBytes (Int.toBytes 2 x))).toInt = Int.toBytes 2 x :=
  Track4.Fn.Refine1.Place.qtoBytes_ofInt_ofBytes 2 _ (Int.toBytes_length _ _)

section C
attribute [local instance] chunk020_layout
use_sp_prune_avx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One scalar iteration `L4039a8` (645): cell `i`. -/
theorem cs_step (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N L : Nat)
    (s0 : MachineData) (hrsi : s0.regs.rsi.toBitVec = pS) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hN : N < 2 ^ 31) (hL : L ≤ N) (i : Nat) (hi : i < L) (s : MachineData)
    (h : FCc pS pD vs wd K N s0 i s)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (2 * i))
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (2 * L)) (Q : MachineState → Prop)
    (hk : ∀ s', FCc pS pD vs wd K N s0 (i + 1) s' →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 (2 * (i + 1)) → s'.regs.r10 = s.regs.r10 →
      Eventually (step1 chunk020.toExecutable) Q
        ⟨s', chunk020.toExecutable.addrOf (if i + 1 < L then 645 else 651)⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 645⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hrsi' : s.regs.rsi.toBitVec = pS := by rw [h.rsi]; exact hrsi
  have hrdi' : s.regs.rdi.toBitVec = pD := by rw [h.rdi]; exact hrdi
  have hiN : i < N := by omega
  obtain ⟨F1, h1⟩ := CellsAt.load h.mem (i := i) hiN
  have hm' : s.dmem =⋆ CellsAt 2 pD (lcp vs wd i) N ⋆ (CellsAt 2 pS vs N ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  obtain ⟨F2, h2⟩ := CellsAt.load hm' (i := i) hiN
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at h1 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrsi', hrdx]
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at h2 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', hrdx]
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD (lcp vs wd (i + 1)) N ⋆ K) := by
    subst hs
    rw [lcp_succ]
    refine fp_conv (by ac_rfl) (store_at (a' := cellAddr 2 pD i) ?_
      (lf_store_bytes (v' := vs i) ?_ (CellsAt.store hm' hiN _)))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', hrdx]
      laddr
    · rw [lf_cp_val16]; exact lf_cp_bytes2 _
  have hr : s'.regs.rdi = s.regs.rdi ∧ s'.regs.rsi = s.regs.rsi ∧ s'.regs.r10 = s.regs.r10 ∧
      s'.regs.rdx = s.regs.rdx := by subst hs; exact ⟨rfl, rfl, rfl, rfl⟩
  have hO : FCc pS pD vs wd K N s0 (i + 1) s' := by
    subst hs
    exact ⟨hm1, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8, h.lk.r13, h.lk.r14,
      h.lk.r15, h.lk.df⟩, h.rdi, h.rsi⟩
  have hra : s'.regs.rdx.toBitVec = BitVec.ofNat 64 (2 * i) := by rw [hr.2.2.2]; exact hrdx
  have hrs : s'.regs.r10 = s.regs.r10 := hr.2.2.1
  have hrs' : s'.regs.r10.toBitVec = BitVec.ofNat 64 (2 * L) := by rw [hrs]; exact hr10
  clear hs hm1 hm' h1 h2 h hr
  sym =>
  kstep 1
  tactic =>
  rename_i x _
  have hx : x = BitVec.ofNat 64 (2 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hra]
    bv_omega
  clear_value x; subst hx
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 (2 * L) - BitVec.ofNat 64 (2 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrs',
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [cond_z64, Track4.Fn.Refine1.Place.ofN64_inj (show 2 * L < 2 ^ 64 by omega)
    (show 2 * (i + 1) < 2 ^ 64 by omega)]
  by_cases hlt : i + 1 < L
  · simp only [decide_eq_false (show ¬2 * L = 2 * (i + 1) by omega), Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (645 : Nat) = if i + 1 < L then 645 else 651 from (if_pos hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdi, hO.rsi⟩ rfl hrs
  · simp only [decide_eq_true (show 2 * L = 2 * (i + 1) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (651 : Nat) = if i + 1 < L then 645 else 651 from (if_neg hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdi, hO.rsi⟩ rfl hrs

/-- The scalar loop from cell `i` to its exit at 651. -/
theorem cs_loop (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N L : Nat)
    (s0 : MachineData) (hrsi : s0.regs.rsi.toBitVec = pS) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hN : N < 2 ^ 31) (hL : L ≤ N) (Q : MachineState → Prop)
    (hK : ∀ s', FCc pS pD vs wd K N s0 L s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 651⟩) :
    ∀ k i, L - i = k → i < L → ∀ s, FCc pS pD vs wd K N s0 i s →
      s.regs.rdx.toBitVec = BitVec.ofNat 64 (2 * i) →
      s.regs.r10.toBitVec = BitVec.ofNat 64 (2 * L) →
      Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 645⟩ := by
  intro k
  induction k with
  | zero => intro i hk hi; omega
  | succ k ih =>
    intro i hk hi s h hrdx hr10
    refine cs_step pS pD vs wd K N L s0 hrsi hrdi hN hL i hi s h hrdx hr10 Q
      fun s' h' hra hrs => ?_
    by_cases hlt : i + 1 < L
    · rw [if_pos hlt]
      exact ih (i + 1) (by omega) hlt s' h' hra (by rw [hrs]; exact hr10)
    · rw [if_neg hlt]
      have e : i + 1 = L := by omega
      rw [e] at h'
      exact hK s' h'

theorem grpB_len16 (vs : Nat → Int) (i : Nat) : (grpB 2 vs i 8).length = 16 := by
  rw [grpB_length]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One 16-byte iteration `L403778` (501): cells `8j .. 8j+7`. -/
theorem cq_step (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N L : Nat)
    (s0 : MachineData) (hrsi : s0.regs.rsi.toBitVec = pS) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hN : N < 2 ^ 31) (hL : L ≤ N) (j : Nat) (hj : j < L / 8) (s : MachineData)
    (h : FCc pS pD vs wd K N s0 (8 * j) s)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * j))
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (16 * (L / 8))) (Q : MachineState → Prop)
    (hk : ∀ s', FCc pS pD vs wd K N s0 (8 * (j + 1)) s' →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * (j + 1)) → s'.regs.r9 = s.regs.r9 →
      s'.regs.r10 = s.regs.r10 →
      Eventually (step1 chunk020.toExecutable) Q
        ⟨s', chunk020.toExecutable.addrOf (if j + 1 < L / 8 then 501 else 507)⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 501⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hrsi' : s.regs.rsi.toBitVec = pS := by rw [h.rsi]; exact hrsi
  have hrdi' : s.regs.rdi.toBitVec = pD := by rw [h.rdi]; exact hrdi
  have hq : 8 * j + 8 ≤ N := by omega
  have hLq := h.mem
  rw [cells_grp 2 pS vs hq (by decide), sep_assoc] at hLq
  have hm' : s.dmem =⋆ CellsAt 2 pD (lcp vs wd (8 * j)) N ⋆ (CellsAt 2 pS vs N ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  have hDq := hm'
  rw [cells_grp 2 pD _ hq (by decide), sep_assoc] at hDq
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at hLq ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrsi', hrdx]
    laddr
  case h_len => exact grpB_len16 _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at hDq ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', hrdx]
    laddr
  case h_len => exact grpB_len16 _ _
  kstep 0
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ CellsAt 2 pS vs N ⋆ (CellsAt 2 pD (lcp vs wd (8 * (j + 1))) N ⋆ K) := by
    subst hs
    rw [show 8 * (j + 1) = 8 * j + 8 by omega]
    refine fp_conv (by ac_rfl) (copy_grp hm' hq (by decide) ?_ rfl _ ?_)
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', hrdx]
      laddr
    · exact Track4.Fn.Refine1.Place.qx_val _ _ (grpB_len16 _ _)
  have hr : s'.regs = s.regs := by subst hs; rfl
  have hd : s'.df = s.df := by subst hs; rfl
  have hO : FCc pS pD vs wd K N s0 (8 * (j + 1)) s' :=
    ⟨hm1, h.lk.of_regs hr hd, by rw [hr]; exact h.rdi, by rw [hr]; exact h.rsi⟩
  have hra : s'.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * j) := by rw [hr]; exact hrdx
  have hrc : s'.regs.r9.toBitVec = BitVec.ofNat 64 (16 * (L / 8)) := by rw [hr]; exact hr9
  have hrc' : s'.regs.r9 = s.regs.r9 := by rw [hr]
  have hr10' : s'.regs.r10 = s.regs.r10 := by rw [hr]
  clear hs hm1 hLq hDq hm'
  sym =>
  kstep 3
  tactic =>
  rename_i x _ v _
  have hx : x = BitVec.ofNat 64 (16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hra]
    bv_omega
  clear_value x; subst hx
  have hv : v = BitVec.ofNat 64 (16 * (j + 1)) - BitVec.ofNat 64 (16 * (L / 8)) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrc, hr9, hr,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v; subst hv
  simp only [cond_z64, Track4.Fn.Refine1.Place.ofN64_inj (show 16 * (j + 1) < 2 ^ 64 by omega)
    (show 16 * (L / 8) < 2 ^ 64 by omega)]
  by_cases hlt : j + 1 < L / 8
  · simp only [decide_eq_false (show ¬16 * (j + 1) = 16 * (L / 8) by omega), Bool.not_false,
      ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (501 : Nat) = if j + 1 < L / 8 then 501 else 507 from (if_pos hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdi, hO.rsi⟩ rfl hrc' hr10'
  · simp only [decide_eq_true (show 16 * (j + 1) = 16 * (L / 8) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (507 : Nat) = if j + 1 < L / 8 then 501 else 507 from (if_neg hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdi, hO.rsi⟩ rfl hrc' hr10'

/-- The 16-byte loop from block `j` to its exit at 507 (`r10` kept). -/
theorem cq_loop (pS pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (N L : Nat)
    (s0 : MachineData) (hrsi : s0.regs.rsi.toBitVec = pS) (hrdi : s0.regs.rdi.toBitVec = pD)
    (hN : N < 2 ^ 31) (hL : L ≤ N) (r10 : UInt64) (Q : MachineState → Prop)
    (hK : ∀ s', FCc pS pD vs wd K N s0 (8 * (L / 8)) s' → s'.regs.r10 = r10 →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 507⟩) :
    ∀ k j, L / 8 - j = k → j < L / 8 → ∀ s, FCc pS pD vs wd K N s0 (8 * j) s →
      s.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * j) →
      s.regs.r9.toBitVec = BitVec.ofNat 64 (16 * (L / 8)) → s.regs.r10 = r10 →
      Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 501⟩ := by
  intro k
  induction k with
  | zero => intro j hk hj; omega
  | succ k ih =>
    intro j hk hj s h hrdx hr9 hr10
    refine cq_step pS pD vs wd K N L s0 hrsi hrdi hN hL j hj s h hrdx hr9 Q
      fun s' h' hra hrc hrt => ?_
    by_cases hlt : j + 1 < L / 8
    · rw [if_pos hlt]
      exact ih (j + 1) (by omega) hlt s' h' hra (by rw [hrc]; exact hr9) (by rw [hrt]; exact hr10)
    · rw [if_neg hlt]
      have e : j + 1 = L / 8 := by omega
      rw [e] at h'
      exact hK s' h' (by rw [hrt]; exact hr10)

end C
end Track4.Sp.Search.Firstpath
