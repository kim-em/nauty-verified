import Track4.Sp.Fn.Search.Othernode.Better
import Track4.Sp.Fn.Search.PruneAvx
import Track4.Sp.Fn.Shortprune
import Track4.Shared.Fn.Refine1.PlacePlace
import Track4.Shared.Fn.Refine1.PlaceQuad

/-!
# `othernode0`: the better leaf's `canonlab := lab` copy (132 to 170)

`memcpy(canonlab, lab, n)` as gcc emits it: a scalar loop `L402d50` (710–720) if the two blocks
are within 8 bytes or `n ≤ 3`, else 16-byte moves `L402440` (146–151) and a tail of up to three
cells (152–169). Both copy `vs` (the `lab` cells at `r12`) over `wd` (the `canonlab` cells at
`rdx`), whatever the alias test says.

* `ocp vs wd i`: the first `i` cells copied.
* `OCp`: the memory and the registers the loops keep.
* `ocs_loop` (714), `ocs_entry` (710): the scalar loop.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (fp_conv)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at)

/-- The first `i` cells of `vs` copied over `wd`. -/
def ocp (vs wd : Nat → Int) (i : Nat) : Nat → Int := fun q => if q < i then vs q else wd q

theorem ocp_succ (vs wd : Nat → Int) (i : Nat) :
    ocp vs wd (i + 1) = upd (ocp vs wd i) i (vs i) := by
  funext q; simp only [ocp, upd]
  by_cases h : q = i
  · subst h; simp
  · by_cases h' : q < i
    · rw [if_pos (by omega), if_neg h, if_pos h']
    · rw [if_neg (by omega), if_neg h, if_neg h']

theorem ocp_full (pD : BitVec 64) (vs wd : Nat → Int) (n : Nat) :
    CellsAt 4 pD (ocp vs wd n) n = CellsAt 4 pD vs n :=
  CellsAt.congr fun i hi => by simp only [ocp, if_pos hi]

theorem ocp_quad (vs wd : Nat → Int) (j : Nat) :
    (fun q => if 4 * j ≤ q ∧ q < 4 * j + 4 then vs q else ocp vs wd (4 * j) q) =
      ocp vs wd (4 * (j + 1)) := by
  funext q; simp only [ocp]
  by_cases h1 : 4 * j ≤ q ∧ q < 4 * j + 4
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : q < 4 * j
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

/-- The copy loops' memory (`i` cells done) and the registers they keep. -/
structure OCp (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  mem : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (ocp vs wd i) n ⋆ K)
  r12 : s.regs.r12 = s0.regs.r12
  rdx : s.regs.rdx = s0.regs.rdx
  rsp : s.regs.rsp = s0.regs.rsp
  rbx : s.regs.rbx = s0.regs.rbx
  rbp : s.regs.rbp = s0.regs.rbp
  r9 : s.regs.r9 = s0.regs.r9
  r13 : s.regs.r13 = s0.regs.r13
  r14 : s.regs.r14 = s0.regs.r14
  r15 : s.regs.r15 = s0.regs.r15
  df : s.df = s0.df

theorem cp_bytes (x : Int) :
    Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))).toInt = Int.toBytes 4 x :=
  Track4.Fn.Refine1.Place.qtoBytes_ofInt_ofBytes 4 _ (Int.toBytes_length _ _)

theorem bsc1 : BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 := rfl
theorem bsc4 : BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 := rfl

macro "bcaddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
  Track4.Sp.Fn.ofInt_toInt_mul, Track4.Sp.Fn.ofInt_zero64, Track4.Sp.Fn.ofInt_disp_zero, BitVec.add_zero,
  bsc1, bsc4] <;> bv_omega))

theorem cp_val (y : BitVec 32) :
    BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 y).toNat).toNat = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have := y.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One scalar iteration `L402d50` (714): cell `i`. -/
theorem ocs_step (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr12 : s0.regs.r12.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hn : n < 2 ^ 31) (i : Nat) (hi : i < n) (s : MachineData) (h : OCp pL pD vs wd K n s0 i s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n) (Q : MachineState → Prop)
    (hk : ∀ s', OCp pL pD vs wd K n s0 (i + 1) s' →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1) → s'.regs.rsi = s.regs.rsi →
      Eventually (step1 chunk019.toExecutable) Q
        ⟨s', chunk019.toExecutable.addrOf (if i + 1 < n then 714 else 720)⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 714⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hr12' : s.regs.r12.toBitVec = pL := by rw [h.r12]; exact hr12
  have hrdx' : s.regs.rdx.toBitVec = pD := by rw [h.rdx]; exact hrdx
  obtain ⟨F1, h1⟩ := CellsAt.load h.mem (i := i) hi
  have hm' : s.dmem =⋆ CellsAt 4 pD (ocp vs wd i) n ⋆ (CellsAt 4 pL vs n ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  obtain ⟨F2, h2⟩ := CellsAt.load hm' (i := i) hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at h1 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr12', hrax, bsc1, bsc4]
    bcaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at h2 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx', hrax, bsc1, bsc4]
    bcaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (ocp vs wd (i + 1)) n ⋆ K) := by
    subst hs
    rw [ocp_succ]
    refine fp_conv (by ac_rfl) (store_at (a' := cellAddr 4 pD i) ?_
      (store_bytes (v' := vs i) ?_ (CellsAt.store hm' hi _)))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx', hrax, bsc1, bsc4]
      bcaddr
    · rw [cp_val]; exact cp_bytes _
  have hO : OCp pL pD vs wd K n s0 (i + 1) s' :=
    ⟨hm1, by subst hs; exact h.r12, by subst hs; exact h.rdx, by subst hs; exact h.rsp,
      by subst hs; exact h.rbx, by subst hs; exact h.rbp, by subst hs; exact h.r9,
      by subst hs; exact h.r13, by subst hs; exact h.r14, by subst hs; exact h.r15,
      by subst hs; exact h.df⟩
  have hra : s'.regs.rax.toBitVec = BitVec.ofNat 64 i := by subst hs; exact hrax
  have hrs : s'.regs.rsi = s.regs.rsi := by subst hs; rfl
  have hrs' : s'.regs.rsi.toBitVec = BitVec.ofNat 64 n := by rw [hrs]; exact hrsi
  clear hs hm1 hm' h1 h2 h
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
    rw [show (714 : Nat) = if i + 1 < n then 714 else 720 from (if_pos hlt).symm]
    exact hk' _ ⟨hO.mem, hO.r12, hO.rdx, hO.rsp, hO.rbx, hO.rbp, hO.r9, hO.r13, hO.r14, hO.r15, hO.df⟩ rfl hrs
  · simp only [decide_eq_true (show n = i + 1 by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (720 : Nat) = if i + 1 < n then 714 else 720 from (if_neg hlt).symm]
    exact hk' _ ⟨hO.mem, hO.r12, hO.rdx, hO.rsp, hO.rbx, hO.rbp, hO.r9, hO.r13, hO.r14, hO.r15, hO.df⟩ rfl hrs

end C

theorem OCp.mk' {pL pD : BitVec 64} {vs wd : Nat → Int} {K : Mem 64 → Prop} {n : Nat}
    {s0 : MachineData} {i i' : Nat} {s s' : MachineData} (h : OCp pL pD vs wd K n s0 i s)
    (hr : s'.regs = s.regs) (hd : s'.df = s.df)
    (hm : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (ocp vs wd i') n ⋆ K)) :
    OCp pL pD vs wd K n s0 i' s' :=
  ⟨hm, by rw [hr]; exact h.r12, by rw [hr]; exact h.rdx, by rw [hr]; exact h.rsp,
    by rw [hr]; exact h.rbx, by rw [hr]; exact h.rbp, by rw [hr]; exact h.r9,
    by rw [hr]; exact h.r13, by rw [hr]; exact h.r14, by rw [hr]; exact h.r15, by rw [hd]; exact h.df⟩

section C
attribute [local instance] chunk019_layout
use_sp_prune_avx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One 16-byte iteration `L402440` (146): cells `4j .. 4j+3`. -/
theorem ocq_step (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr12 : s0.regs.r12.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hn : n < 2 ^ 31) (j : Nat) (hj : j < n / 4) (s : MachineData)
    (h : OCp pL pD vs wd K n s0 (4 * j) s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j))
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4))) (Q : MachineState → Prop)
    (hk : ∀ s', OCp pL pD vs wd K n s0 (4 * (j + 1)) s' →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (16 * (j + 1)) → s'.regs.rcx = s.regs.rcx →
      Eventually (step1 chunk019.toExecutable) Q
        ⟨s', chunk019.toExecutable.addrOf (if j + 1 < n / 4 then 146 else 152)⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 146⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hr12' : s.regs.r12.toBitVec = pL := by rw [h.r12]; exact hr12
  have hrdx' : s.regs.rdx.toBitVec = pD := by rw [h.rdx]; exact hrdx
  have hq : 4 * j + 4 ≤ n := by omega
  have hLq := h.mem
  rw [Track4.Fn.Refine1.Place.cells_quad _ _ hq, sep_assoc] at hLq
  have hm' : s.dmem =⋆ CellsAt 4 pD (ocp vs wd (4 * j)) n ⋆ (CellsAt 4 pL vs n ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  have hDq := hm'
  rw [Track4.Fn.Refine1.Place.cells_quad _ _ hq, sep_assoc] at hDq
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at hLq ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr12', hrax, bsc1, bsc4]
    bcaddr
  case h_len => exact Track4.Fn.Refine1.Place.quadB_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at hDq ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx', hrax, bsc1, bsc4]
    bcaddr
  case h_len => exact Track4.Fn.Refine1.Place.quadB_length _ _
  kstep 0
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (ocp vs wd (4 * (j + 1))) n ⋆ K) := by
    subst hs
    rw [← ocp_quad]
    refine fp_conv (by ac_rfl) (Track4.Fn.Refine1.Place.store_quad' hm' hq vs ?_ rfl _ ?_)
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx', hrax, bsc1, bsc4]
      bcaddr
    · exact Track4.Fn.Refine1.Place.qx_val _ _ (Track4.Fn.Refine1.Place.quadB_length _ _)
  have hr : s'.regs = s.regs := by subst hs; rfl
  have hd : s'.df = s.df := by subst hs; rfl
  have hO := OCp.mk' h hr hd hm1
  have hra : s'.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j) := by rw [hr]; exact hrax
  have hrc : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) := by rw [hr]; exact hrcx
  have hrc' : s'.regs.rcx = s.regs.rcx := by rw [hr]
  clear hs hm1 hLq hDq hm'
  sym =>
  kstep 3
  tactic =>
  rename_i x _ v _
  have hx : x = BitVec.ofNat 64 (16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hra]
    bv_omega
  clear_value x; subst hx
  have hv : v = BitVec.ofNat 64 (16 * (n / 4)) - BitVec.ofNat 64 (16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrc, hrcx, hr,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v; subst hv
  simp only [cond_z64, Track4.Fn.Refine1.Place.ofN64_inj (show 16 * (n / 4) < 2 ^ 64 by omega)
    (show 16 * (j + 1) < 2 ^ 64 by omega)]
  by_cases hlt : j + 1 < n / 4
  · simp only [decide_eq_false (show ¬16 * (n / 4) = 16 * (j + 1) by omega), Bool.not_false,
      ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (146 : Nat) = if j + 1 < n / 4 then 146 else 152 from (if_pos hlt).symm]
    exact hk' _ ⟨hO.mem, hO.r12, hO.rdx, hO.rsp, hO.rbx, hO.rbp, hO.r9, hO.r13, hO.r14, hO.r15, hO.df⟩ rfl hrc'
  · simp only [decide_eq_true (show 16 * (n / 4) = 16 * (j + 1) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (152 : Nat) = if j + 1 < n / 4 then 146 else 152 from (if_neg hlt).symm]
    exact hk' _ ⟨hO.mem, hO.r12, hO.rdx, hO.rsp, hO.rbx, hO.rbp, hO.r9, hO.r13, hO.r14, hO.r15, hO.df⟩ rfl hrc'

end C

end Track4.Sp.Search.Othernode
