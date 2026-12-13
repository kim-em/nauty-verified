import Track4.Sp.Fn.Search.Othernode.BetterCopy

/-!
# `othernode0`: the better leaf's copy loops (132 to 170)

* `ocs_loop`, `ocs_path` (710 to 170): the scalar loop `L402d50`, from its entry.
* `ocq_loop` (146 to 152): the 16-byte loop `L402440`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (fp_conv ofInt_ptr)
open Track4.Sp.IO (rip_addr)
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

theorem ocl_sw64 (x : BitVec 64) (n : Nat) (hn : n < 2 ^ 32)
    (h : x.setWidth 32 = BitVec.ofNat 32 n) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x.toNat) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_toNat, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]


theorem oq_rcx (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 n))).ushiftRight 2) <<< 4 =
      BitVec.ofNat 64 (16 * (n / 4)) := by
  show BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 n))) >>> 2) <<< 4 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem ot_zf (x : BitVec 64) (n : Nat) (h : x.setWidth 32 = BitVec.ofNat 32 n) :
    ((BitVec.ofNat 8 x.toNat &&& 3#8) == BitVec.zero 8) = decide (n % 4 = 0) := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  have e : (BitVec.ofNat 8 x.toNat &&& 3#8) = BitVec.ofNat 8 (n % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (3 : Nat) % 2 ^ 8 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [e]
  by_cases h4 : n % 4 = 0
  · simp [h4]
  · rw [decide_eq_false h4]
    apply beq_false_of_ne
    intro hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    simp at this
    omega

theorem ot_lea1 (y : BitVec 32) (k : Nat) (hy : y = BitVec.ofNat 32 k) :
    BitVec.setWidth 32 (BitVec.setWidth 64 y + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) =
      BitVec.ofNat 32 (k + 1) := by
  subst hy
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl,
    BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem od4 : BitVec.ofInt 64 (Int64.toInt 4) = 4#64 := rfl
theorem od8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := rfl

macro "otaddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
  Track4.Sp.Fn.ofInt_toInt_mul, Track4.Sp.Fn.ofInt_zero64, Track4.Sp.Fn.ofInt_disp_zero, BitVec.add_zero,
  bsc1, bsc4, od4, od8] <;> bv_omega))

section C
attribute [local instance] chunk019_layout

/-- The scalar loop from cell `i` to its exit at 720. -/
theorem ocs_loop (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr12 : s0.regs.r12.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hn : n < 2 ^ 31) (Q : MachineState → Prop)
    (hK : ∀ s', OCp pL pD vs wd K n s0 n s' →
      Eventually (step1 chunk019.toExecutable) Q ⟨s', chunk019.toExecutable.addrOf 720⟩) :
    ∀ k i, n - i = k → i < n → ∀ s, OCp pL pD vs wd K n s0 i s →
      s.regs.rax.toBitVec = BitVec.ofNat 64 i → s.regs.rsi.toBitVec = BitVec.ofNat 64 n →
      Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 714⟩ := by
  intro k
  induction k with
  | zero => intro i hk hi; omega
  | succ k ih =>
    intro i hk hi s h hrax hrsi
    refine ocs_step pL pD vs wd K n s0 hr12 hrdx hn i hi s h hrax hrsi Q fun s' h' hra hrs => ?_
    by_cases hlt : i + 1 < n
    · rw [if_pos hlt]
      exact ih (i + 1) (by omega) hlt s' h' hra (by rw [hrs]; exact hrsi)
    · rw [if_neg hlt]
      have e : i + 1 = n := by omega
      rw [e] at h'
      exact hK s' h'

/-- The 16-byte loop from block `j` to its exit at 152. -/
theorem ocq_loop (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr12 : s0.regs.r12.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hn : n < 2 ^ 31) (Q : MachineState → Prop)
    (hK : ∀ s', OCp pL pD vs wd K n s0 (4 * (n / 4)) s' →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) →
      Eventually (step1 chunk019.toExecutable) Q ⟨s', chunk019.toExecutable.addrOf 152⟩) :
    ∀ k j, n / 4 - j = k → j < n / 4 → ∀ s, OCp pL pD vs wd K n s0 (4 * j) s →
      s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j) →
      s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) →
      Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 146⟩ := by
  intro k
  induction k with
  | zero => intro j hk hj; omega
  | succ k ih =>
    intro j hk hj s h hrax hrcx
    refine ocq_step pL pD vs wd K n s0 hr12 hrdx hn j hj s h hrax hrcx Q fun s' h' hra hrc => ?_
    by_cases hlt : j + 1 < n / 4
    · rw [if_pos hlt]
      exact ih (j + 1) (by omega) hlt s' h' hra (by rw [hrc]; exact hrcx)
    · rw [if_neg hlt]
      have e : j + 1 = n / 4 := by omega
      rw [e] at h'
      exact hK s' h' (by rw [hrc]; exact hrcx)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402d44` (710 to 170): the scalar copy of all `n` cells. -/
theorem ocs_path (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (hn : n < 2 ^ 31) (hn1 : 0 < n) (s : MachineData) (hr12 : s.regs.r12.toBitVec = pL)
    (hrdx : s.regs.rdx.toBitVec = pD)
    (hm : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ K))
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (hK : ∀ s', OCp pL pD vs wd K n s n s' →
      Eventually (step1 chunk019.toExecutable) Q ⟨s', chunk019.toExecutable.addrOf 170⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 710⟩ := by
  have hL := ocs_loop pL pD vs wd K n s hr12 hrdx hn Q (fun s' h' => by
    sym => kstep 1; tactic => exact hK s' h') (n - 0) 0 rfl hn1
  clear hK
  have hm0 : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (ocp vs wd 0) n ⋆ K) := by
    rw [show ocp vs wd 0 = wd from funext fun q => if_neg (Nat.not_lt_zero q)]; exact hm
  have hsi := ocl_sw64 s.regs.r9.toBitVec n (by omega) hr9
  sym =>
  kstep 4
  tactic =>
  rename_i v _
  have hv : v = 0#32 := by
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value v; subst hv
  exact hL _ ⟨hm0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hsi

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 141 to 146 and the 16-byte loop: cells `0 .. 4 (n / 4)`, ending at 152. -/
theorem ocq_entry (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (hn : n < 2 ^ 31) (hn4 : 4 ≤ n) (s : MachineData) (hr12 : s.regs.r12.toBitVec = pL)
    (hrdx : s.regs.rdx.toBitVec = pD)
    (hm : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ K))
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (hK : ∀ s', OCp pL pD vs wd K n s (4 * (n / 4)) s' →
      Eventually (step1 chunk019.toExecutable) Q ⟨s', chunk019.toExecutable.addrOf 152⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 141⟩ := by
  have hL := ocq_loop pL pD vs wd K n s hr12 hrdx hn Q (fun s' h' _ => hK s' h') (n / 4 - 0) 0
    rfl (by omega)
  clear hK
  have hm0 : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (ocp vs wd (4 * 0)) n ⋆ K) := by
    rw [show ocp vs wd (4 * 0) = wd from funext fun q => if_neg (Nat.not_lt_zero q)]; exact hm
  have hsi := ocl_sw64 s.regs.r9.toBitVec n (by omega) hr9
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  refine hL _ ⟨hm0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_
  · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.xor_self]
    rfl
  · have hb : BitVec.ofNat 32 s.regs.r9.toNat = BitVec.ofNat 32 n := by
      rw [show s.regs.r9.toNat = s.regs.r9.toBitVec.toNat from rfl, BitVec.ofNat_toNat]; exact hr9
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hb]
    exact oq_rcx n (by omega)

set_option maxRecDepth 100000 in
theorem c19a133 : chunk019.toExecutable.addrOf 133 = 0x40245f := by decide +kernel


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 163 to 170: cell `4 (n / 4) + 1`, and `4 (n / 4) + 2` if `n` has it. -/
theorem otail2 (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hr12 : s0.regs.r12.toBitVec = pL) (hrdx : s0.regs.rdx.toBitVec = pD)
    (hr9 : s0.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) (hq : 4 * (n / 4) + 1 < n) (s : MachineData)
    (h : OCp pL pD vs wd K n s0 (4 * (n / 4) + 1) s)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (n / 4)))
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4))) (Q : MachineState → Prop)
    (hK : ∀ s', OCp pL pD vs wd K n s0 n s' →
      Eventually (step1 chunk019.toExecutable) Q ⟨s', chunk019.toExecutable.addrOf 170⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 163⟩ := by
  have hK' : Track4.Fn.Refine1.Place.Hd _ := hK
  clear hK
  have hr12' : s.regs.r12.toBitVec = pL := by rw [h.r12]; exact hr12
  have hrdx' : s.regs.rdx.toBitVec = pD := by rw [h.rdx]; exact hrdx
  have hb : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by rw [h.r9]; exact hr9
  have hi : 4 * (n / 4) + 1 < n := hq
  obtain ⟨F1, h1⟩ := CellsAt.load h.mem (i := 4 * (n / 4) + 1) hi
  have hm' : s.dmem =⋆ CellsAt 4 pD (ocp vs wd (4 * (n / 4) + 1)) n ⋆ (CellsAt 4 pL vs n ⋆ K) :=
    fp_conv (by ac_rfl) h.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at h1 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hr12', hrcx, bsc1, bsc4]
    otaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i vA _
  have hvA : vA = BitVec.ofNat 32 (4 * (n / 4) + 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax]
    rw [show (2#32) = BitVec.ofNat 32 2 from rfl, BitVec.add_comm, ← BitVec.ofNat_add]
  clear_value vA; subst hvA
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at (CellsAt.load hm' (i := 4 * (n / 4) + 1) hi).choose_spec ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx', hrcx, bsc1, bsc4]
    otaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine Track4.Fn.Refine1.Place.ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (ocp vs wd (4 * (n / 4) + 2)) n ⋆ K) := by
    subst hs
    rw [ocp_succ]
    refine fp_conv (by ac_rfl) (store_at (a' := cellAddr 4 pD (4 * (n / 4) + 1)) ?_
      (store_bytes (v' := vs (4 * (n / 4) + 1)) ?_ (CellsAt.store hm' hi _)))
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx', hrcx, bsc1, bsc4]
      otaddr
    · rw [cp_val]; exact cp_bytes _
  have hO : OCp pL pD vs wd K n s0 (4 * (n / 4) + 2) s' := by
    subst hs; exact ⟨hm1, h.r12, h.rdx, h.rsp, h.rbx, h.rbp, h.r9, h.r13, h.r14, h.r15, h.df⟩
  have hb' : s'.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by subst hs; exact hb
  have ha' : s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (n / 4) + 2) := by
    subst hs
    show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (4 * (n / 4) + 2))) = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  have hrcx' : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) := by subst hs; exact hrcx
  have hr12'' : s'.regs.r12.toBitVec = pL := by subst hs; exact hr12'
  have hrdx'' : s'.regs.rdx.toBitVec = pD := by subst hs; exact hrdx'
  clear hs hm1 hm' h1 h
  sym =>
  kstep 1
  tactic =>
  rename_i d fl
  have hle : (fl.sf != fl.of || fl.zf) = decide (n ≤ 4 * (n / 4) + 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hb', ha']
    exact cmp_le32n (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hle]
  by_cases hle2 : n ≤ 4 * (n / 4) + 2
  · simp only [decide_eq_true hle2, ↓reduceIte]
    sym => kstep 0; tactic =>
    have e : 4 * (n / 4) + 2 = n := by omega
    rw [e] at hO
    exact hK' _ ⟨hO.mem, hO.r12, hO.rdx, hO.rsp, hO.rbx, hO.rbp, hO.r9, hO.r13, hO.r14, hO.r15, hO.df⟩
  · simp only [decide_eq_false hle2, Bool.false_eq_true, ↓reduceIte]
    have hi2 : 4 * (n / 4) + 2 < n := by omega
    obtain ⟨F3, h3⟩ := CellsAt.load hO.mem (i := 4 * (n / 4) + 2) hi2
    have hm3 : s'.dmem =⋆ CellsAt 4 pD (ocp vs wd (4 * (n / 4) + 2)) n ⋆ (CellsAt 4 pL vs n ⋆ K) :=
      fp_conv (by ac_rfl) hO.mem
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at h3 ?_
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hr12'', hrcx', bsc1, bsc4]
      otaddr
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at (CellsAt.load hm3 (i := 4 * (n / 4) + 2) hi2).choose_spec ?_
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx'', hrcx', bsc1, bsc4]
      otaddr
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    refine Track4.Fn.Refine1.Place.ckpt' fun s2 hs2 => ?_
    have hm4 : s2.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD (ocp vs wd n) n ⋆ K) := by
      subst hs2
      rw [show n = 4 * (n / 4) + 2 + 1 by omega, ocp_succ, ← show n = 4 * (n / 4) + 2 + 1 by omega]
      refine fp_conv (by ac_rfl) (store_at (a' := cellAddr 4 pD (4 * (n / 4) + 2)) ?_
        (store_bytes (v' := vs (4 * (n / 4) + 2)) ?_ (CellsAt.store hm3 hi2 _)))
      · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
          BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdx'', hrcx', bsc1, bsc4]
        otaddr
      · rw [cp_val]; exact cp_bytes _
    have hO2 : OCp pL pD vs wd K n s0 n s2 := by
      subst hs2; exact ⟨hm4, hO.r12, hO.rdx, hO.rsp, hO.rbx, hO.rbp, hO.r9, hO.r13, hO.r14, hO.r15, hO.df⟩
    clear hs2 hm4
    sym => kstep 0; tactic =>
    exact hK' _ hO2

end C

end Track4.Sp.Search.Othernode
