import Track4.Fn.Refine.Prologue1

/-!
# `refine`'s prologue: `workset`'s and `bucket`'s `DYNALLOC1`s

Directives 26 to 50 and 683 to 708 of `refineProg`: `DYNALLOC1(setword, workset, workset_sz, m)`
(with the copy of `m` to the frame) and `DYNALLOC1(int, bucket, bucket_sz, n + 2)`.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList DynBlock)
open Track4.RefineC (StackArgs)
open Track4.IO (rip_addr bv_ne_zero)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- At `nauty_zalloc(8 m)` for `workset` (returning to 40). -/
def pr_Z2 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  m.pc = A 40 + -23977 ∧ ∃ fr, pr_K t P fr (setF nb .worksetSz P.M) G (A 40) m.data ∧
    pr_Mf P fr ∧ m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * P.M)

/-- Where `workset`'s `DYNALLOC1` test stops. -/
def pr_O2 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  (m.pc = A 43 ∧ ∃ fr, pr_B t P fr nb G m.data ∧ pr_Mf P fr ∧ (P.M : Int) ≤ nb .worksetSz) ∨
  (m.pc = A 708 + -27067 ∧ ∃ fr, pr_K t P fr nb G (A 708) m.data ∧ pr_Mf P fr) ∨
  pr_Z2 t P nb G A m

/-- At `nauty_zalloc(4 (n + 2))` for `bucket` (returning to 690). -/
def pr_Z3 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  m.pc = A 690 + -26483 ∧ ∃ fr, pr_K t P fr (setF nb .bucketSz ((P.n : Int) + 2)) G (A 690) m.data ∧
    pr_Mf P fr ∧ m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * (P.n + 2))

/-- Where `bucket`'s `DYNALLOC1` test stops. -/
def pr_O3 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  (m.pc = A 50 ∧ ∃ fr, pr_B t P fr nb G m.data ∧ pr_Mf P fr ∧ (P.n : Int) + 2 ≤ nb .bucketSz) ∨
  (m.pc = A 700 + -27036 ∧ ∃ fr, pr_K t P fr nb G (A 700) m.data ∧ pr_Mf P fr ∧
    m.data.regs.rbx.toBitVec = BitVec.ofNat 64 (P.n + 2)) ∨
  pr_Z3 t P nb G A m

/-- The `ja` condition after `cmp %y, %x` (no carry, not zero): `y < x`, unsigned. -/
theorem pr_ja (x y : BitVec 64) :
    (!((x - y).unsigned != x.unsigned - y.unsigned) && !(x - y == BitVec.zero 64)) =
      decide (y.toNat < x.toNat) := by
  rw [← Bool.not_or, pr_jbe]
  by_cases h : x.toNat ≤ y.toNat
  · simp [h]
  · simp [h]; omega

section Blocks
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L407dad: mov 0xb0(%rsp), %rax; lea 0(,%rax,8), %rdi; mov %rax, workset_sz;
call nauty_zalloc`. -/
theorem pr_ss (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j) (hM : P.M < 2 ^ 25)
    (fr : RF → Int) (s : MachineData) (h : pr_B t P fr nb G s) (hMf : pr_Mf P fr) :
    Eventually (step1 refineProg.toExecutable)
      (pr_Z2 t P nb G fun j => refineProg.toExecutable.addrOf j)
      ⟨s, refineProg.toExecutable.addrOf 35⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv, har⟩ := h
  have hvM : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr .sb0))) = BitVec.ofNat 64 P.M := by
    rw [ofInt_ofBytes_toBytes 64 8 rfl]; exact hMf
  have hvM' : (BitVec.ofNat 64 P.M).toInt = (P.M : Int) := pr_toInt64 (by omega)
  have r38 := hrip.r38
  obtain ⟨Fw, hw⟩ := pr_nb_load hm .worksetSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq ((frameR P.r).load hm .sb0) ?_
    simp (config := { zetaDelta := true }) only [cellAddr, address_size, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, Int64.toBitVec_ofNat, pr_ofInt_i64, frameR, RF.off, hrsp]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r38]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := pr_nb_store hm .worksetSz hA (by simp only [address_size, rip_addr, r38]; rfl)
  clear hA
  have hwid : (frameR P.r).width RF.sb0 = 8 := rfl
  simp only [hwid, ofNat_toNat_bv, hvM, hvM'] at hm1
  obtain ⟨bs, hbs, hmc⟩ := Owned.elim (pr_cut hm1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 256#64 := by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, fr, ⟨rfl, hdf, Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _,
    hsv, har⟩, hMf, ?_⟩
  dsimp only
  simp only [address_size, ofNat_toNat_u64, ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero,
    BitVec.add_zero, BitVec.zero_add, BitVec.setWidth_eq, hwid, ofNat_toNat_bv, hvM]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 ((8 : Nat) : Int)).toNat = 8 from rfl]
  omega

/-- After `free(workset)` (index 708): `jmp L407dad`. -/
theorem pr_s708 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j) (hM : P.M < 2 ^ 25)
    (fr : RF → Int) (s : MachineData) (h : pr_B t P fr nb G s) (hMf : pr_Mf P fr) :
    Eventually (step1 refineProg.toExecutable)
      (pr_Z2 t P nb G fun j => refineProg.toExecutable.addrOf j)
      ⟨s, refineProg.toExecutable.addrOf 708⟩ := by
  sym => kstep 1; tactic =>
  exact pr_ss t P nb G hrip hM fr _ h hMf

set_option maxHeartbeats 4000000 in
/-- Back from `nauty_zalloc` (index 40): `mov %rax, workset; test %rax, %rax; je L4087a3`
(`alloc_error`, not taken). -/
theorem pr_s40 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j)
    (fr : RF → Int) (s : MachineData) (p : Nat) (h : pr_B t P fr nb G s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp1 : p < 2 ^ 47) :
    Eventually (step1 refineProg.toExecutable)
      (fun m => m.pc = refineProg.toExecutable.addrOf 43 ∧
        pr_B t P fr (setF nb .workset p) G m.data)
      ⟨s, refineProg.toExecutable.addrOf 40⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv, har⟩ := h
  have r40 := hrip.r40
  have hpv : s.regs.rax.toBitVec.toInt = (p : Int) := by rw [hrax, pr_toInt64 (by omega)]
  obtain ⟨Fw, hw⟩ := pr_nb_load hm .workset
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r40]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := pr_nb_store hm .workset hA (by simp only [address_size, rip_addr, r40]; rfl)
  clear hA
  rw [hpv] at hm1
  sym => kstep 2; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self, ofNat_toNat_bv, hrax]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false :=
    bv_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, hrsp, hdf, hm1, hsv, har⟩

set_option maxHeartbeats 8000000 in
/-- `L407d85`: `m` copied to the frame, and `workset`'s `DYNALLOC1` test. -/
theorem pr_s26 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j) (hM : P.M < 2 ^ 25)
    (fr : RF → Int) (s : MachineData) (h : pr_B t P fr nb G s) (hc : pr_Cap (nb .worksetSz)) :
    Eventually (step1 refineProg.toExecutable)
      (pr_O2 t P nb G fun j => refineProg.toExecutable.addrOf j)
      ⟨s, refineProg.toExecutable.addrOf 26⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv, har⟩ := h
  obtain ⟨bs, Fn, hbl, hbv, hbs⟩ := pr_M_load hm
  have hraxM : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes bs)) = BitVec.ofNat 64 P.M := by
    rw [hbv, BitVec.ofInt_natCast, signExtend_ofNat32' (by omega)]
  have hvM' : (BitVec.ofNat 64 P.M).toInt = (P.M : Int) := pr_toInt64 (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hbs ?_
    simp (config := { zetaDelta := true }) only [cellAddr, address_size, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, Int64.toBitVec_ofNat, pr_ofInt_i64, frameR, hrsp]
    bv_omega
  case h_len => exact hbl
  tactic =>
  simp only [hraxM]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq ((frameR P.r).load hm .sb0) ?_
    simp (config := { zetaDelta := true }) only [cellAddr, address_size, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, Int64.toBitVec_ofNat, pr_ofInt_i64, frameR, RF.off, hrsp]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := pr_fr_store hm .sb0 hA (by
    simp (config := { zetaDelta := true }) only [cellAddr, address_size, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, Int64.toBitVec_ofNat, pr_ofInt_i64, frameR, RF.off, hrsp]
    bv_omega) rfl
  clear hA
  generalize hfr : setF fr RF.sb0 _ = fr1 at hm1
  have hsv1 : Saved t fr1 := by
    subst hfr; exact pr_sv_set hsv (by decide) _
  have har1 : pr_Ar P fr1 := by subst hfr; exact pr_ar_sb0 har _
  have hMf : pr_Mf P fr1 := by
    subst hfr; unfold pr_Mf; simp only [Track4.NautyState.setF_self, BitVec.ofInt_toInt, ofNat_toNat_bv]
  have r30 := hrip.r30
  obtain ⟨Fw, hw⟩ := pr_nb_load hm1 .worksetSz
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r30]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hrax : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (nb NaugraphF.worksetSz))) =
      BitVec.ofInt 64 (nb .worksetSz) := ofInt_ofBytes_toBytes 64 8 rfl _
  simp only [hrax]
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 P.M - BitVec.ofInt 64 (nb .worksetSz) := by
    simp (config := { zetaDelta := true }) only [hraxM, hrax, ofNat_toNat_bv, ofNat_toNat_shr0']
  clear_value v; subst hv
  simp only [ofNat_toNat_bv, pr_jbe]
  obtain ⟨hc1, hc2⟩ := hc
  have hcn := pr_toNat_ofInt hc1 hc2
  have hM64 : (BitVec.ofNat 64 P.M).toNat = P.M := by rw [BitVec.toNat_ofNat]; omega
  rw [hM64, hcn]
  by_cases hle : P.M ≤ (nb .worksetSz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, fr1, ⟨hrsp, hdf, hm1, hsv1, har1⟩, hMf, by omega⟩)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofInt 64 (nb .worksetSz) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.and_self, ofNat_toNat_bv]
    clear_value vt; subst hvt
    by_cases hc0 : nb .worksetSz = 0
    · have hz : (BitVec.ofInt 64 (nb .worksetSz) == BitVec.zero 64) = true := by
        rw [hc0]; rfl
      simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact eventually_weaken _ _ _ _ (fun _ h => Or.inr (Or.inr h))
        (pr_ss t P nb G hrip hM fr1 _ ⟨hrsp, hdf, hm1, hsv1, har1⟩ hMf)
    · have hz : (BitVec.ofInt 64 (nb .worksetSz) == BitVec.zero 64) = false := by
        apply bv_ne_zero; rw [hcn]; omega
      simp only [hz, Bool.not_false, ↓reduceIte]
      have r706 := hrip.r706
      obtain ⟨Fp, hp⟩ := pr_nb_load hm1 .workset
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, r706]
        exact sep_at_eq hp rfl
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      obtain ⟨bs', hbs', hmc⟩ := Owned.elim (pr_cut hm1)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
      case h_len => exact hbs'
      kstep 0
      tactic =>
      rename_i r8
      have hr8 : r8 = P.r - 256#64 := by
        simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
      clear_value r8; subst hr8
      exact .done _ (Or.inr (Or.inl ⟨rfl, fr1, ⟨rfl, hdf, Mem.storeInt_sep _ 8 bs' _ _
        ⟨hmc, hbs'⟩ _, hsv1, har1⟩, hMf⟩))

set_option maxHeartbeats 4000000 in
/-- `L40877f: lea 0(,%rbx,4), %rdi; mov %rbx, bucket_sz; call nauty_zalloc`. -/
theorem pr_sb (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j) (hn : P.n < 2 ^ 30)
    (fr : RF → Int) (s : MachineData) (h : pr_B t P fr nb G s) (hMf : pr_Mf P fr)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (P.n + 2)) :
    Eventually (step1 refineProg.toExecutable)
      (pr_Z3 t P nb G fun j => refineProg.toExecutable.addrOf j)
      ⟨s, refineProg.toExecutable.addrOf 686⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv, har⟩ := h
  have hvn : s.regs.rbx.toBitVec.toInt = (P.n : Int) + 2 := by
    rw [hrbx, pr_toInt64 (by omega)]; omega
  have r688 := hrip.r688
  obtain ⟨Fw, hw⟩ := pr_nb_load hm .bucketSz
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r688]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := pr_nb_store hm .bucketSz hA (by simp only [address_size, rip_addr, r688]; rfl)
  clear hA
  rw [hvn] at hm1
  obtain ⟨bs, hbs, hmc⟩ := Owned.elim (pr_cut hm1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 256#64 := by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, fr, ⟨rfl, hdf, Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _,
    hsv, har⟩, hMf, ?_⟩
  dsimp only
  simp only [address_size, ofNat_toNat_u64, ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero,
    BitVec.add_zero, BitVec.zero_add, BitVec.setWidth_eq, hrbx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 ((4 : Nat) : Int)).toNat = 4 from rfl]
  omega

set_option maxHeartbeats 8000000 in
/-- `L407dd9`: `bucket`'s `DYNALLOC1` test (`n + 2` ints). -/
theorem pr_s43 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j) (hn : P.n < 2 ^ 30)
    (fr : RF → Int) (s : MachineData) (h : pr_B t P fr nb G s) (hMf : pr_Mf P fr)
    (hc : pr_Cap (nb .bucketSz)) :
    Eventually (step1 refineProg.toExecutable)
      (pr_O3 t P nb G fun j => refineProg.toExecutable.addrOf j)
      ⟨s, refineProg.toExecutable.addrOf 43⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv, har⟩ := h
  obtain ⟨bs, Fn, hbl, hbv, hbs⟩ := pr_n_load hm
  have r46 := hrip.r46
  obtain ⟨Fw, hw⟩ := pr_nb_load hm .bucketSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hbs ?_
    simp (config := { zetaDelta := true }) only [cellAddr, address_size, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, Int64.toBitVec_ofNat, pr_ofInt_i64, frameR, hrsp]
    bv_omega
  case h_len => exact hbl
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r46]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  have hbv' : BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofNat 32 P.n := by
    rw [hbv, BitVec.ofInt_natCast]
  generalize hE : BitVec.signExtend 64 _ = e
  have he : e = BitVec.ofNat 64 (P.n + 2) := by
    rw [← hE, hbv', ← signExtend_ofNat32' (j := P.n + 2) (by omega)]
    refine congrArg (BitVec.signExtend 64) ?_
    apply BitVec.eq_of_toNat_eq
    simp only [address_size, ofNat_toNat_bv, pr_ofInt_i64, BitVec.ofInt_toInt,
      Int64.toBitVec_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofInt, BitVec.toInt_ofNat, Int64.toInt_ofNat]
    simp only [Int64.size, Int.bmod, Int.zero_emod, Int.toNat_zero, Nat.add_zero]
    simp
  subst he
  have hrax : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (nb NaugraphF.bucketSz))) =
      BitVec.ofInt 64 (nb .bucketSz) := ofInt_ofBytes_toBytes 64 8 rfl _
  simp only [hrax]
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 (P.n + 2) - BitVec.ofInt 64 (nb .bucketSz) := by
    simp (config := { zetaDelta := true }) only [hrax, ofNat_toNat_bv, ofNat_toNat_shr0']
  clear_value v; subst hv
  simp only [ofNat_toNat_bv, pr_ja]
  obtain ⟨hc1, hc2⟩ := hc
  have hcn := pr_toNat_ofInt hc1 hc2
  have hn64 : (BitVec.ofNat 64 (P.n + 2)).toNat = P.n + 2 := by rw [BitVec.toNat_ofNat]; omega
  rw [hn64, hcn]
  by_cases hlt : (nb .bucketSz).toNat < P.n + 2
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofInt 64 (nb .bucketSz) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.and_self, ofNat_toNat_bv]
    clear_value vt; subst hvt
    by_cases hc0 : nb .bucketSz = 0
    · have hz : (BitVec.ofInt 64 (nb .bucketSz) == BitVec.zero 64) = true := by
        rw [hc0]; rfl
      simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact eventually_weaken _ _ _ _ (fun _ h => Or.inr (Or.inr h))
        (pr_sb t P nb G hrip hn fr _ ⟨hrsp, hdf, hm, hsv, har⟩ hMf rfl)
    · have hz : (BitVec.ofInt 64 (nb .bucketSz) == BitVec.zero 64) = false := by
        apply bv_ne_zero; rw [hcn]; omega
      simp only [hz, Bool.not_false, ↓reduceIte]
      have r698 := hrip.r698
      obtain ⟨Fp, hp⟩ := pr_nb_load hm .bucket
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, r698]
        exact sep_at_eq hp rfl
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      obtain ⟨bs', hbs', hmc⟩ := Owned.elim (pr_cut hm)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
      case h_len => exact hbs'
      kstep 0
      tactic =>
      rename_i r8
      have hr8 : r8 = P.r - 256#64 := by
        simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
      clear_value r8; subst hr8
      exact .done _ (Or.inr (Or.inl ⟨rfl, fr, ⟨rfl, hdf, Mem.storeInt_sep _ 8 bs' _ _
        ⟨hmc, hbs'⟩ _, hsv, har⟩, hMf, rfl⟩))
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, fr, ⟨hrsp, hdf, hm, hsv, har⟩, hMf, by omega⟩)

/-- After `free(bucket)` (index 700): `jmp L40877f`. -/
theorem pr_s700 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j) (hn : P.n < 2 ^ 30)
    (fr : RF → Int) (s : MachineData) (h : pr_B t P fr nb G s) (hMf : pr_Mf P fr)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (P.n + 2)) :
    Eventually (step1 refineProg.toExecutable)
      (pr_Z3 t P nb G fun j => refineProg.toExecutable.addrOf j)
      ⟨s, refineProg.toExecutable.addrOf 700⟩ := by
  sym => kstep 1; tactic =>
  exact pr_sb t P nb G hrip hn fr _ h hMf hrbx

set_option maxHeartbeats 4000000 in
/-- Back from `nauty_zalloc` (index 690): `mov %rax, bucket; test %rax, %rax; jne L407df6`
(taken: the block is not `NULL`, so `alloc_error` at 695 is not reached). -/
theorem pr_s690 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j)
    (fr : RF → Int) (s : MachineData) (p : Nat) (h : pr_B t P fr nb G s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp1 : p < 2 ^ 47) :
    Eventually (step1 refineProg.toExecutable)
      (fun m => m.pc = refineProg.toExecutable.addrOf 50 ∧
        pr_B t P fr (setF nb .bucket p) G m.data)
      ⟨s, refineProg.toExecutable.addrOf 690⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv, har⟩ := h
  have r690 := hrip.r690
  have hpv : s.regs.rax.toBitVec.toInt = (p : Int) := by rw [hrax, pr_toInt64 (by omega)]
  obtain ⟨Fw, hw⟩ := pr_nb_load hm .bucket
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r690]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := pr_nb_store hm .bucket hA (by simp only [address_size, rip_addr, r690]; rfl)
  clear hA
  rw [hpv] at hm1
  sym => kstep 2; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self, ofNat_toNat_bv, hrax]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false :=
    bv_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
  simp only [hz, Bool.not_false, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, hrsp, hdf, hm1, hsv, har⟩

end Blocks

end Track4.Fn.RefineP
