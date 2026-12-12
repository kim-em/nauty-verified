import Track4.Fn.Refine.Prologue0

/-!
# `refine`'s prologue: the entry and `workperm`'s `DYNALLOC1`

Directives 0 to 26 and 701 to 704 of `refineProg`: the pushes, the frame, the argument copies,
and `DYNALLOC1(int, workperm, workperm_sz, n)`.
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

/-- The entry's register facts (a definition, so that `kstep` leaves them alone). -/
def pr_Regs (t : MachineData) (P : RP) : Prop :=
  t.df = false ∧ t.regs.rdi.toBitVec = P.g ∧ t.regs.rsi.toBitVec = P.pl ∧
    t.regs.rdx.toBitVec = P.pp ∧ t.regs.r8.toBitVec = P.pnc ∧ t.regs.r9.toBitVec = P.pcnt ∧
    t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level

/-- At `nauty_zalloc(4 n)` for `workperm` (returning to 23). -/
def pr_Z1 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  m.pc = A 23 + -23893 ∧ ∃ fr, pr_K t P fr (setF nb .workpermSz P.n) G (A 23) m.data ∧
    m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * P.n)

/-- A cached size the code compares unsigned. -/
def pr_Cap (c : Int) : Prop := 0 ≤ c ∧ c < 2 ^ 62

/-- Where `workperm`'s `DYNALLOC1` test stops: at `L407d85` (index 26) with the block big
enough, at `free(workperm)` (returning to 704), or at `nauty_zalloc(4 n)`. -/
def pr_O1 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  (m.pc = A 26 ∧ ∃ fr, pr_B t P fr nb G m.data ∧ (P.n : Int) ≤ nb .workpermSz) ∨
  (m.pc = A 704 + -27050 ∧ ∃ fr, pr_K t P fr nb G (A 704) m.data ∧
    m.data.regs.rbx.toBitVec = BitVec.ofNat 64 P.n) ∨
  pr_Z1 t P nb G A m

/-- Normalise and prove a `kstep` address equation. -/
macro "pr_addr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
  ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, Int64.toBitVec_ofNat, pr_ofInt_i64,
  frameR, RF.off] <;> bv_omega))

section Blocks
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L407d61: lea 0(,%rbx,4), %rdi; mov %rbx, workperm_sz; call nauty_zalloc`. -/
theorem pr_sw (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j) (hn : P.n < 2 ^ 30)
    (fr : RF → Int) (s : MachineData) (h : pr_B t P fr nb G s)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 P.n) :
    Eventually (step1 refineProg.toExecutable)
      (pr_Z1 t P nb G fun j => refineProg.toExecutable.addrOf j)
      ⟨s, refineProg.toExecutable.addrOf 19⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv, har⟩ := h
  have hvn : s.regs.rbx.toBitVec.toInt = (P.n : Int) := by rw [hrbx, pr_toInt64 (by omega)]
  have r21 := hrip.r21
  obtain ⟨Fw, hw⟩ := pr_nb_load hm .workpermSz
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r21]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := pr_nb_store hm .workpermSz hA (by simp only [address_size, rip_addr, r21]; rfl)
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
    hsv, har⟩, ?_⟩
  dsimp only
  simp only [address_size, ofNat_toNat_u64, ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero,
    BitVec.add_zero, BitVec.zero_add, BitVec.setWidth_eq, hrbx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 ((4 : Nat) : Int)).toNat = 4 from rfl]
  omega

/-- After `free(workperm)` (index 704): `jmp L407d61`. -/
theorem pr_s704 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j) (hn : P.n < 2 ^ 30)
    (fr : RF → Int) (s : MachineData) (h : pr_B t P fr nb G s)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 P.n) :
    Eventually (step1 refineProg.toExecutable)
      (pr_Z1 t P nb G fun j => refineProg.toExecutable.addrOf j)
      ⟨s, refineProg.toExecutable.addrOf 704⟩ := by
  sym => kstep 1; tactic =>
  exact pr_sw t P nb G hrip hn fr _ h hrbx

set_option maxHeartbeats 4000000 in
/-- Back from `nauty_zalloc` (index 23): `mov %rax, workperm; test %rax, %rax; je L4087a3`
(`alloc_error`, not taken: the block is not `NULL`). -/
theorem pr_s23 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j)
    (fr : RF → Int) (s : MachineData) (p : Nat) (h : pr_B t P fr nb G s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp1 : p < 2 ^ 47) :
    Eventually (step1 refineProg.toExecutable)
      (fun m => m.pc = refineProg.toExecutable.addrOf 26 ∧
        pr_B t P fr (setF nb .workperm p) G m.data)
      ⟨s, refineProg.toExecutable.addrOf 23⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv, har⟩ := h
  have r23 := hrip.r23
  have hpv : s.regs.rax.toBitVec.toInt = (p : Int) := by rw [hrax, pr_toInt64 (by omega)]
  obtain ⟨Fw, hw⟩ := pr_nb_load hm .workperm
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r23]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := pr_nb_store hm .workperm hA (by simp only [address_size, rip_addr, r23]; rfl)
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
/-- The entry: six `push`es, `sub $0xc8, %rsp`, the argument copies, and `workperm`'s
`DYNALLOC1` test. -/
theorem pr_s0 (t : MachineData) (P : RP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (hrip : pr_Rip fun j => refineProg.toExecutable.addrOf j) (hn : P.n < 2 ^ 30)
    (hr : P.r = t.regs.rsp.toBitVec) (b : RF → Int) (hm : t.dmem =⋆ pr_PM P b nb G)
    (hF : pr_Regs t P) (hc : pr_Cap (nb .workpermSz)) :
    Eventually (step1 refineProg.toExecutable)
      (pr_O1 t P nb G fun j => refineProg.toExecutable.addrOf j)
      ⟨t, refineProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨F0, hF0⟩ := pr_fr_load hm .r15
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF0 (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt t.dmem _ 8 _ = dm0
  have hm0 := pr_fr_store hm .r15 hA
    (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega) rfl
  clear hA
  obtain ⟨F1, hF1⟩ := pr_fr_load hm0 .r14
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF1 (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm0 _ 8 _ = dm1
  have hm1 := pr_fr_store hm0 .r14 hA
    (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega) rfl
  clear hA
  obtain ⟨F2, hF2⟩ := pr_fr_load hm1 .r13
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF2 (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := pr_fr_store hm1 .r13 hA
    (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega) rfl
  clear hA
  obtain ⟨F3, hF3⟩ := pr_fr_load hm2 .r12
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm2 _ 8 _ = dm3
  have hm3 := pr_fr_store hm2 .r12 hA
    (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega) rfl
  clear hA
  obtain ⟨F4, hF4⟩ := pr_fr_load hm3 .rbp
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm3 _ 8 _ = dm4
  have hm4 := pr_fr_store hm3 .rbp hA
    (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega) rfl
  clear hA
  obtain ⟨F5, hF5⟩ := pr_fr_load hm4 .rbx
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm4 _ 8 _ = dm5
  have hm5 := pr_fr_store hm4 .rbx hA
    (by simp (config := { zetaDelta := true }) only [RF.off, hr]; bv_omega) rfl
  clear hA
  sym =>
  kstep 1
  tactic =>
  rename_i vsp _
  have hvsp : vsp = P.r - 248#64 := by simp (config := { zetaDelta := true }) only [hr]; bv_omega
  clear_value vsp; subst hvsp
  have r7 := hrip.r7
  obtain ⟨Fw, hw⟩ := pr_nb_load hm5 .workpermSz
  obtain ⟨bs, Fn, hbl, hbv, hbs⟩ := pr_n_load hm5
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r7]
    exact sep_at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq hbs (by pr_addr)
  case h_len => exact hbl
  kstep 1
  case h_mem => tactic => exact sep_at_eq ((frameR P.r).load hm5 .s30) (by pr_addr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm5 _ 8 _ = dm6
  have hm6 := pr_fr_store hm5 .s30 hA (by pr_addr) rfl
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ((frameR P.r).load hm6 .s48) (by pr_addr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm6 _ 8 _ = dm7
  have hm7 := pr_fr_store hm6 .s48 hA (by pr_addr) rfl
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ((frameR P.r).load hm7 .s60) (by pr_addr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm7 _ 8 _ = dm8
  have hm8 := pr_fr_store hm7 .s60 hA (by pr_addr) rfl
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ((frameR P.r).load hm8 .s58) (by pr_addr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm8 _ 4 _ = dm9
  have hm9 := pr_fr_store hm8 .s58 hA (by pr_addr) rfl
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ((frameR P.r).load hm9 .sa0) (by pr_addr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm9 _ 8 _ = dm10
  have hm10 := pr_fr_store hm9 .sa0 hA (by pr_addr) rfl
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ((frameR P.r).load hm10 .s80) (by pr_addr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm10 _ 8 _ = dm11
  have hm11 := pr_fr_store hm10 .s80 hA (by pr_addr) rfl
  clear hA
  obtain ⟨hdf, hrdi, hrsi, hrdx, hr8, hr9, hrcx⟩ := hF
  generalize hfr : setF _ RF.s80 _ = fr1 at hm11
  have hsv : Saved t fr1 := by
    subst hfr; constructor <;> simp [setF]
  have har : pr_Ar P fr1 := by
    subst hfr; constructor <;> simp [setF, hrdi, hrsi, hrdx, hr8, hr9, pr_ofNat32, hrcx]
  have hrbx : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes bs)) = BitVec.ofNat 64 P.n := by
    rw [hbv, BitVec.ofInt_natCast, signExtend_ofNat32' (by omega)]
  have hrax : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (nb NaugraphF.workpermSz))) =
      BitVec.ofInt 64 (nb .workpermSz) := ofInt_ofBytes_toBytes 64 8 rfl _
  simp only [hrbx, hrax]
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 P.n - BitVec.ofInt 64 (nb .workpermSz) := by
    simp (config := { zetaDelta := true }) only [hrbx, hrax, ofNat_toNat_bv, ofNat_toNat_shr0']
  clear_value v; subst hv
  simp only [ofNat_toNat_bv, pr_jbe]
  obtain ⟨hc1, hc2⟩ := hc
  have hcn := pr_toNat_ofInt hc1 hc2
  have hn64 : (BitVec.ofNat 64 P.n).toNat = P.n := by rw [BitVec.toNat_ofNat]; omega
  rw [hn64, hcn]
  by_cases hle : P.n ≤ (nb .workpermSz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, fr1, ⟨rfl, hdf, hm11, hsv, har⟩, by omega⟩)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofInt 64 (nb .workpermSz) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.and_self, ofNat_toNat_bv]
    clear_value vt; subst hvt
    by_cases hc0 : nb .workpermSz = 0
    · have hz : (BitVec.ofInt 64 (nb .workpermSz) == BitVec.zero 64) = true := by
        rw [hc0]; rfl
      simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact eventually_weaken _ _ _ _ (fun _ h => Or.inr (Or.inr h))
        (pr_sw t P nb G hrip hn fr1 _ ⟨rfl, hdf, hm11, hsv, har⟩ rfl)
    · have hz : (BitVec.ofInt 64 (nb .workpermSz) == BitVec.zero 64) = false := by
        apply bv_ne_zero; rw [hcn]; omega
      simp only [hz, Bool.not_false, ↓reduceIte]
      have r702 := hrip.r702
      obtain ⟨Fp, hp⟩ := pr_nb_load hm11 .workperm
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, r702]
        exact sep_at_eq hp rfl
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      obtain ⟨bs', hbs', hmc⟩ := Owned.elim (pr_cut hm11)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq hmc (by simp (config := { zetaDelta := true }) only; bv_omega)
      case h_len => exact hbs'
      kstep 0
      tactic =>
      rename_i r8
      have hr8 : r8 = P.r - 256#64 := by simp (config := { zetaDelta := true }) only; bv_omega
      clear_value r8; subst hr8
      exact .done _ (Or.inr (Or.inl ⟨rfl, fr1, ⟨rfl, hdf, Mem.storeInt_sep _ 8 bs' _ _
        ⟨hmc, hbs'⟩ _, hsv, har⟩, rfl⟩))

end Blocks

end Track4.Fn.RefineP
