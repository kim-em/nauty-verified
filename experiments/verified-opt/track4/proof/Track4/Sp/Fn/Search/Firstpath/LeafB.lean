import Track4.Sp.Fn.Search.Firstpath.LeafA
import Track4.Sp.Fn.Search.PruneAvx
import Track4.Shared.Fn.Refine1.PlacePlace
import Track4.Shared.Fn.Refine1.PlaceQuad

/-!
# `firstpathnode0`'s leaf path: the `firstlab := lab` loops

`memcpy(firstlab, lab, n)` as gcc emits it: the scalar loop `L403968` (623–628) or the 16-byte
loop `L403620` (414–419). Both copy `vs` (the `lab` cells at `r13`) over `wd` (the `firstlab`
cells at `rdx`).

* `FCp`: the memory (`i` cells copied) and the registers the loops keep.
* `f1s_step`, `f1s_loop`: the scalar loop; `f1q_step`, `f1q_loop`: the 16-byte loop.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Fn.Doref (sep_at store_at)

/-- The registers the leaf path's loops keep. -/
structure LK (s0 s : MachineData) : Prop where
  rbx : s.regs.rbx = s0.regs.rbx
  rbp : s.regs.rbp = s0.regs.rbp
  rcx : s.regs.rcx = s0.regs.rcx
  rsp : s.regs.rsp = s0.regs.rsp
  r8 : s.regs.r8 = s0.regs.r8
  r13 : s.regs.r13 = s0.regs.r13
  r14 : s.regs.r14 = s0.regs.r14
  r15 : s.regs.r15 = s0.regs.r15
  df : s.df = s0.df

theorem LK.refl (s : MachineData) : LK s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem LK.of_regs {s0 s s' : MachineData} (h : LK s0 s) (hr : s'.regs = s.regs)
    (hd : s'.df = s.df) : LK s0 s' :=
  ⟨by rw [hr]; exact h.rbx, by rw [hr]; exact h.rbp, by rw [hr]; exact h.rcx,
    by rw [hr]; exact h.rsp, by rw [hr]; exact h.r8,
    by rw [hr]; exact h.r13, by rw [hr]; exact h.r14, by rw [hr]; exact h.r15,
    by rw [hd]; exact h.df⟩

theorem LK.trans {s0 s1 s : MachineData} (h1 : LK s0 s1) (h : LK s1 s) : LK s0 s :=
  ⟨h.rbx.trans h1.rbx, h.rbp.trans h1.rbp, h.rcx.trans h1.rcx, h.rsp.trans h1.rsp,
    h.r8.trans h1.r8, h.r13.trans h1.r13, h.r14.trans h1.r14,
    h.r15.trans h1.r15, h.df.trans h1.df⟩

/-- The `firstlab` copy's state: `i` cells done, `LK`, and `rdx`, `rsi`, `r9` kept. -/
structure FCp (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  mem : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (lcp vs wd i) n ⋆ K)
  lk : LK s0 s
  rdx : s.regs.rdx = s0.regs.rdx
  rsi : s.regs.rsi = s0.regs.rsi
  r9 : s.regs.r9 = s0.regs.r9
  r12 : s.regs.r12 = s0.regs.r12

theorem FCp.mk' {pL pD : BitVec 64} {vs wd : Nat → Int} {K : Mem 64 → Prop} {n : Nat}
    {s0 : MachineData} {i i' : Nat} {s s' : MachineData} (h : FCp pL pD vs wd K n s0 i s)
    (hr : s'.regs = s.regs) (hd : s'.df = s.df)
    (hm : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (lcp vs wd i') n ⋆ K)) :
    FCp pL pD vs wd K n s0 i' s' :=
  ⟨hm, h.lk.of_regs hr hd, by rw [hr]; exact h.rdx, by rw [hr]; exact h.rsi,
    by rw [hr]; exact h.r9, by rw [hr]; exact h.r12⟩

theorem lf_cp_bytes (x : Int) :
    Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))).toInt = Int.toBytes 4 x :=
  Track4.Fn.Refine1.Place.qtoBytes_ofInt_ofBytes 4 _ (Int.toBytes_length _ _)

theorem lf_cp_val (y : BitVec 32) :
    BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 y).toNat).toNat = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have := y.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem lf_store_bytes {m : Mem 64} {a : BitVec 64} {k : Nat} {v v' : Int} {Q : Mem 64 → Prop}
    (hv : Int.toBytes k v = Int.toBytes k v') (H : m.storeInt a k v' =⋆ Q) :
    m.storeInt a k v =⋆ Q := by
  unfold Mem.storeInt at H ⊢; rw [hv]; exact H

theorem lcp_quad (vs wd : Nat → Int) (j : Nat) :
    (fun q => if 4 * j ≤ q ∧ q < 4 * j + 4 then vs q else lcp vs wd (4 * j) q) =
      lcp vs wd (4 * (j + 1)) := by
  rw [lcp_grp, Nat.mul_succ]

section C
attribute [local instance] chunk020_layout
use_sp_prune_avx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One scalar iteration `L403968` (623): cell `i`. -/
theorem f1s_step (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr13 : s0.regs.r13.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hn : n < 2 ^ 31) (i : Nat) (hi : i < n) (s : MachineData) (h : FCp pL pD vs wd K n s0 i s)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 i)
    (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 n) (Q : MachineState → Prop)
    (hk : ∀ s', FCp pL pD vs wd K n s0 (i + 1) s' →
      s'.regs.rdi.toBitVec = BitVec.ofNat 64 (i + 1) → s'.regs.r11 = s.regs.r11 →
      Eventually (step1 chunk020.toExecutable) Q
        ⟨s', chunk020.toExecutable.addrOf (if i + 1 < n then 623 else 629)⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 623⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hr13' : s.regs.r13.toBitVec = pL := by rw [h.lk.r13]; exact hr13
  have hrdx' : s.regs.rdx.toBitVec = pD := by rw [h.rdx]; exact hrdx
  obtain ⟨F1, h1⟩ := CellsAt.load h.mem (i := i) hi
  have hm' : s.dmem =⋆ CellsAt 4 pD (lcp vs wd i) n ⋆ (CellsAt 4 pL vs n ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  obtain ⟨F2, h2⟩ := CellsAt.load hm' (i := i) hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at h1 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr13', hrdi]
    laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at h2 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx', hrdi]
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
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx', hrdi]
      laddr
    · rw [lf_cp_val]; exact lf_cp_bytes _
  have hr : s'.regs.rdx = s.regs.rdx ∧ s'.regs.rsi = s.regs.rsi ∧ s'.regs.r9 = s.regs.r9 ∧
      s'.regs.r11 = s.regs.r11 ∧ s'.regs.rdi = s.regs.rdi := by subst hs; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hO : FCp pL pD vs wd K n s0 (i + 1) s' := by
    subst hs
    exact ⟨hm1, ⟨h.lk.rbx, h.lk.rbp, h.lk.rcx, h.lk.rsp, h.lk.r8, h.lk.r13, h.lk.r14,
      h.lk.r15, h.lk.df⟩, h.rdx, h.rsi, h.r9, h.r12⟩
  have hra : s'.regs.rdi.toBitVec = BitVec.ofNat 64 i := by rw [hr.2.2.2.2]; exact hrdi
  have hrs : s'.regs.r11 = s.regs.r11 := hr.2.2.2.1
  have hrs' : s'.regs.r11.toBitVec = BitVec.ofNat 64 n := by rw [hrs]; exact hr11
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
  have hv : v = BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 n := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrs',
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [cond_z64, Track4.Fn.Refine1.Place.ofN64_inj (show i + 1 < 2 ^ 64 by omega)
    (show n < 2 ^ 64 by omega)]
  by_cases hlt : i + 1 < n
  · simp only [decide_eq_false (show ¬i + 1 = n by omega), Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (623 : Nat) = if i + 1 < n then 623 else 629 from (if_pos hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdx, hO.rsi, hO.r9, hO.r12⟩ rfl hrs
  · simp only [decide_eq_true (show i + 1 = n by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (629 : Nat) = if i + 1 < n then 623 else 629 from (if_neg hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdx, hO.rsi, hO.r9, hO.r12⟩ rfl hrs

/-- The scalar loop from cell `i` to its exit at 629. -/
theorem f1s_loop (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr13 : s0.regs.r13.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hn : n < 2 ^ 31) (Q : MachineState → Prop)
    (hK : ∀ s', FCp pL pD vs wd K n s0 n s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 629⟩) :
    ∀ k i, n - i = k → i < n → ∀ s, FCp pL pD vs wd K n s0 i s →
      s.regs.rdi.toBitVec = BitVec.ofNat 64 i → s.regs.r11.toBitVec = BitVec.ofNat 64 n →
      Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 623⟩ := by
  intro k
  induction k with
  | zero => intro i hk hi; omega
  | succ k ih =>
    intro i hk hi s h hrdi hr11
    refine f1s_step pL pD vs wd K n s0 hr13 hrdx hn i hi s h hrdi hr11 Q fun s' h' hra hrs => ?_
    by_cases hlt : i + 1 < n
    · rw [if_pos hlt]
      exact ih (i + 1) (by omega) hlt s' h' hra (by rw [hrs]; exact hr11)
    · rw [if_neg hlt]
      have e : i + 1 = n := by omega
      rw [e] at h'
      exact hK s' h'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One 16-byte iteration `L403620` (414): cells `4j .. 4j+3`. -/
theorem f1q_step (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr13 : s0.regs.r13.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hn : n < 2 ^ 31) (j : Nat) (hj : j < n / 4) (s : MachineData)
    (h : FCp pL pD vs wd K n s0 (4 * j) s)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (16 * j))
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (16 * (n / 4))) (Q : MachineState → Prop)
    (hk : ∀ s', FCp pL pD vs wd K n s0 (4 * (j + 1)) s' →
      s'.regs.rdi.toBitVec = BitVec.ofNat 64 (16 * (j + 1)) → s'.regs.r10 = s.regs.r10 →
      Eventually (step1 chunk020.toExecutable) Q
        ⟨s', chunk020.toExecutable.addrOf (if j + 1 < n / 4 then 414 else 420)⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 414⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hr13' : s.regs.r13.toBitVec = pL := by rw [h.lk.r13]; exact hr13
  have hrdx' : s.regs.rdx.toBitVec = pD := by rw [h.rdx]; exact hrdx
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
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr13', hrdi]
    laddr
  case h_len => exact Track4.Fn.Refine1.Place.quadB_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at hDq ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx', hrdi]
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
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx', hrdi]
      laddr
    · exact Track4.Fn.Refine1.Place.qx_val _ _ (Track4.Fn.Refine1.Place.quadB_length _ _)
  have hr : s'.regs = s.regs := by subst hs; rfl
  have hd : s'.df = s.df := by subst hs; rfl
  have hO := FCp.mk' h hr hd hm1
  have hra : s'.regs.rdi.toBitVec = BitVec.ofNat 64 (16 * j) := by rw [hr]; exact hrdi
  have hrc : s'.regs.r10.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) := by rw [hr]; exact hr10
  have hrc' : s'.regs.r10 = s.regs.r10 := by rw [hr]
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
    rw [show (414 : Nat) = if j + 1 < n / 4 then 414 else 420 from (if_pos hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdx, hO.rsi, hO.r9, hO.r12⟩ rfl hrc'
  · simp only [decide_eq_true (show 16 * (j + 1) = 16 * (n / 4) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (420 : Nat) = if j + 1 < n / 4 then 414 else 420 from (if_neg hlt).symm]
    exact hk' _ ⟨hO.mem, ⟨hO.lk.rbx, hO.lk.rbp, hO.lk.rcx, hO.lk.rsp, hO.lk.r8,
      hO.lk.r13, hO.lk.r14, hO.lk.r15, hO.lk.df⟩, hO.rdx, hO.rsi, hO.r9, hO.r12⟩ rfl hrc'

/-- The 16-byte loop from block `j` to its exit at 420. -/
theorem f1q_loop (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr13 : s0.regs.r13.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hn : n < 2 ^ 31) (Q : MachineState → Prop)
    (hK : ∀ s', FCp pL pD vs wd K n s0 (4 * (n / 4)) s' →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 420⟩) :
    ∀ k j, n / 4 - j = k → j < n / 4 → ∀ s, FCp pL pD vs wd K n s0 (4 * j) s →
      s.regs.rdi.toBitVec = BitVec.ofNat 64 (16 * j) →
      s.regs.r10.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) →
      Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 414⟩ := by
  intro k
  induction k with
  | zero => intro j hk hj; omega
  | succ k ih =>
    intro j hk hj s h hrdi hr10
    refine f1q_step pL pD vs wd K n s0 hr13 hrdx hn j hj s h hrdi hr10 Q fun s' h' hra hrc => ?_
    by_cases hlt : j + 1 < n / 4
    · rw [if_pos hlt]
      exact ih (j + 1) (by omega) hlt s' h' hra (by rw [hrc]; exact hr10)
    · rw [if_neg hlt]
      have e : j + 1 = n / 4 := by omega
      rw [e] at h'
      exact hK s' h'

end C

end Track4.Sp.Search.Firstpath
