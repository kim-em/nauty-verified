import Track4.Sp.Fn.RefineSg.Pro3

/-!
# `refine_sg`'s prologue, part 3: `work4`'s `DYNALLOC1` (directives 65-79, 311-1244)
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Track4.IO (rip_addr bv_ne_zero)
open Track4.Fn.RefineP (pr_jbe pr_toInt64 pr_toNat_ofInt pr_ofInt_i64)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- At `nauty_zalloc(4 n)` for `work4` (returning to 75). -/
def Zw4 (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int) (G : Mem 64 → Prop)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  m.pc = A 75 + -35603 ∧ ∃ fr, PK t n M L fr (setF b .work4Sz n) G (A 75) m.data ∧ S08 t fr ∧
    m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * n)

/-- Where `work4`'s test stops: at `L40aacf` (79) with the block big enough, at `free(work4)`
(returning to 315), or at `nauty_zalloc(4 n)`. -/
def Ow4 (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int) (G : Mem 64 → Prop)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  (m.pc = A 79 ∧ ∃ fr, PB t n M L fr b G m.data ∧ m.data.regs.r11 = t.regs.rsi ∧
    (n : Int) ≤ b .work4Sz) ∨
  (m.pc = A 315 + -37033 ∧ ∃ fr, PK t n M L fr b G (A 315) m.data ∧ S08 t fr) ∨
  Zw4 t n M L b G A m

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- `L40aaa1: lea 0(,%rbp,4),%rdi; mov %r11,0x8(%rsp); mov %rbp,work4_sz; call nauty_zalloc`. -/
theorem w4_z (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int)
    (G : Mem 64 → Prop) (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hn : n < 2 ^ 30) (fr : RSF → Int) (s : MachineData) (h : PB t n M L fr b G s)
    (hr11 : s.regs.r11 = t.regs.rsi) :
    Eventually (step1 refineSgProg.toExecutable)
      (Zw4 t n M L b G fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 70⟩ := by
  obtain ⟨hrsp, hdf, hm, hfc, hrg⟩ := h
  have hrbp := hrg.2.2.2.1
  have hvn : s.regs.rbp.toBitVec.toInt = (n : Int) := by rw [hrbp, pr_toInt64 (by omega)]
  have r73 := hA.ripA.r73
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq ((frameS t.regs.rsp.toBitVec).load hm .s08) ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl] <;> (try simp only [frameS, RSF.off]) <;> bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  have hm1 := pm_fr_store hm .s08 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl] <;> (try simp only [RSF.off]) <;> bv_omega) rfl
  clear hX
  obtain ⟨Fw, hw⟩ := pm_nb_load hm1 .work4Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r73]
    exact at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  generalize hX : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := pm_nb_store hm1 .work4Sz hX (by simp only [address_size, rip_addr, r73]; rfl)
  clear hX
  rw [hvn] at hm2
  have hc := Kraken.Stack.Owned.elim (pm_cut hm2)
  have hbs := hc.choose_spec.1
  have hmc := hc.choose_spec.2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = t.regs.rsp.toBitVec - 192#64 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, _, ⟨rfl, hdf, Mem.storeInt_sep _ 8 _ _ _ ⟨hmc, hbs⟩ _,
    frC_s08 hfc _, hrg⟩, s08_set t fr _ hr11, ?_⟩
  dsimp only
  simp only [address_size, ofNat_toNat_u64, ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero,
    BitVec.add_zero, BitVec.zero_add, BitVec.setWidth_eq, hrbp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 ((4 : Nat) : Int)).toNat = 4 from rfl]
  omega

set_option maxHeartbeats 4000000 in
/-- After `free(work4)` (315): `mov 0x8(%rsp),%r11; jmp L40aaa1`. -/
theorem w4_f (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int)
    (G : Mem 64 → Prop) (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hn : n < 2 ^ 30) (fr : RSF → Int) (s : MachineData) (h : PB t n M L fr b G s)
    (h08 : S08 t fr) :
    Eventually (step1 refineSgProg.toExecutable)
      (Zw4 t n M L b G fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 315⟩ := by
  have hrsp := h.rsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ((frameS t.regs.rsp.toBitVec).load h.mem .s08) ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl] <;> (try simp only [frameS, RSF.off]) <;> bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  refine w4_z t n M L b G hA hn fr _ ⟨h.rsp, h.df, h.mem, h.fc, h.regs⟩ ?_
  exact reg_of_slot h08

set_option maxHeartbeats 4000000 in
/-- Back from `nauty_zalloc` (75): `mov 0x8(%rsp),%r11; test %rax,%rax; mov %rax,work4;
je alloc_error` (not taken: `p ≠ 0`). -/
theorem w4_r (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int)
    (G : Mem 64 → Prop) (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (fr : RSF → Int) (s : MachineData) (p : Nat) (h : PB t n M L fr b G s) (h08 : S08 t fr)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp1 : p < 2 ^ 47) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 79 1555) ∧
        PB t n M L fr (setF b .work4 p) G m.data ∧ m.data.regs.r11 = t.regs.rsi)
      ⟨s, refineSgProg.toExecutable.addrOf 75⟩ := by
  obtain ⟨hrsp, hdf, hm, hfc, hrg⟩ := h
  have r77 := hA.ripA.r77
  have hpv : s.regs.rax.toBitVec.toInt = (p : Int) := by rw [hrax, pr_toInt64 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ((frameS t.regs.rsp.toBitVec).load hm .s08) ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl] <;> (try simp only [frameS, RSF.off]) <;> bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self, ofNat_toNat_bv, hrax]
  clear_value vt; subst hvt
  obtain ⟨Fw, hw⟩ := pm_nb_load hm .work4
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r77]
    exact at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  generalize hX : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := pm_nb_store hm .work4 hX (by simp only [address_size, rip_addr, r77]; rfl)
  clear hX
  rw [hpv] at hm1
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false :=
    bv_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, ⟨hrsp, hdf, hm1, hfc, hrg⟩, reg_of_slot h08⟩

set_option maxHeartbeats 8000000 in
/-- `L40aa8c` (65): `work4`'s `DYNALLOC1` test (`n ≤ work4_sz`, unsigned), and the `free`
block `L40bd5c` (311-314). -/
theorem w4_t (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int)
    (G : Mem 64 → Prop) (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hn : n < 2 ^ 30) (fr : RSF → Int) (s : MachineData) (h : PB t n M L fr b G s)
    (hr11 : s.regs.r11 = t.regs.rsi)
    (hc0 : 0 ≤ b .work4Sz) (hc1 : b .work4Sz < 2 ^ 62) :
    Eventually (step1 refineSgProg.toExecutable)
      (Ow4 t n M L b G fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 65⟩ := by
  obtain ⟨hrsp, hdf, hm, hfc, hrg⟩ := h
  have hrbp := hrg.2.2.2.1
  have r65 := hA.ripA.r65
  obtain ⟨Fw, hw⟩ := pm_nb_load hm .work4Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r65]
    exact at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hrax : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (b NausparseF.work4Sz))) =
      BitVec.ofInt 64 (b .work4Sz) := ofInt_ofBytes_toBytes 64 8 rfl _
  simp only [hrax]
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 n - BitVec.ofInt 64 (b .work4Sz) := by
    simp (config := { zetaDelta := true }) only [hrbp, hrax, ofNat_toNat_bv, ofNat_toNat_shr0']
  clear_value v; subst hv
  simp only [ofNat_toNat_bv, pr_jbe, hrbp]
  have hcn := pr_toNat_ofInt hc0 hc1
  have hn64 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  rw [hn64, hcn]
  by_cases hle : n ≤ (b .work4Sz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, fr, ⟨hrsp, hdf, hm, hfc, hrg⟩, hr11, by omega⟩)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofInt 64 (b .work4Sz) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.and_self, ofNat_toNat_bv]
    clear_value vt; subst hvt
    by_cases hc00 : b .work4Sz = 0
    · have hz : (BitVec.ofInt 64 (b .work4Sz) == BitVec.zero 64) = true := by
        rw [hc00]; rfl
      simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact eventually_weaken _ _ _ _ (fun _ h => Or.inr (Or.inr h))
        (w4_z t n M L b G hA hn fr _ ⟨hrsp, hdf, hm, hfc, hrg⟩ hr11)
    · have hz : (BitVec.ofInt 64 (b .work4Sz) == BitVec.zero 64) = false := by
        apply bv_ne_zero; rw [hcn]; omega
      simp only [hz, Bool.not_false, ↓reduceIte]
      have r312 := hA.ripB.r312
      obtain ⟨Fp, hp⟩ := pm_nb_load hm .work4
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, r312]
        exact at_eq hp rfl
      case h_len => exact Int.toBytes_length _ _
      kstep 1
      case h_mem => tactic =>
        refine at_eq ((frameS t.regs.rsp.toBitVec).load hm .s08) ?_
        kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl] <;> (try simp only [frameS, RSF.off]) <;> bv_omega
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      generalize hX : Mem.storeInt _ _ 8 _ = dm1
      have hm1 := pm_fr_store hm .s08 hX
        (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl] <;> (try simp only [RSF.off]) <;> bv_omega) rfl
      clear hX
      have hc := Kraken.Stack.Owned.elim (pm_cut hm1)
      have hbs := hc.choose_spec.1
      have hmc := hc.choose_spec.2
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
      case h_len => exact hbs
      kstep 0
      tactic =>
      rename_i r8
      have hr8 : r8 = t.regs.rsp.toBitVec - 192#64 := by
        simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
      clear_value r8; subst hr8
      exact .done _ (Or.inr (Or.inl ⟨rfl, _, ⟨rfl, hdf, Mem.storeInt_sep _ 8 _ _ _ ⟨hmc, hbs⟩ _,
        frC_s08 hfc _, hrg⟩, s08_set t fr _ hr11⟩))

end

/-- **`work4`'s `DYNALLOC1`** in the process, from 65 to `L40aacf` (79). -/
theorem st_w4 {t : MachineData} {n M : Nat} {L : SgLoc} {b : NausparseF → Int}
    {G1 : Mem 64 → Prop} {fr : RSF → Int} {s : MachineData} {os : OS} {Q : Proc → Prop}
    (hn : n < 2 ^ 30) (hn0 : 0 < n) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hB : PB t n M L fr b (DynBlock16 4 (b .work4Sz) (b .work4) ⋆ G1) s)
    (hr11 : s.regs.r11 = t.regs.rsi)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hc0 : 0 ≤ b .work4Sz) (hc1 : b .work4Sz < 2 ^ 62)
    (hk : ∀ s' fr' b', PB t n M L fr' b' (DynBlock16 4 (b' .work4Sz) (b' .work4) ⋆ G1) s' →
      s'.regs.r11 = t.regs.rsi → RomInv sparseImage.romMem sparseBit 512 s' →
      (n : Int) ≤ b' .work4Sz → (∀ f, f ≠ .work4Sz → f ≠ .work4 → b' f = b f) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 79⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 65⟩, os, none⟩ := by
  have hz : ∀ m, Zw4 t n M L b (DynBlock16 4 (b .work4Sz) (b .work4) ⋆ G1)
      (fun j => sA (min j 1555)) m → RomInv sparseImage.romMem sparseBit 512 m.data →
      Eventually (Proc.step sparseImage) Q ⟨m, os, none⟩ := by
    rintro ⟨s1, pc⟩ ⟨hpc, fr1, hK, h08, hrdi⟩ hrom1
    obtain rfl : pc = _ := hpc
    rw [show ((fun j => sA (min j 1555)) 75 + -35603 : Int64) = sparseNautyZalloc from tZ74]
    refine pro_zal16 (4 * n) hK hal ?_ (by omega) hrom1 fun s2 p hB2 hrax hp0 hp1 hrom2 hp16 => ?_
    · show s1.regs.rdi.toBitVec.toNat = _
      rw [hrdi, BitVec.toNat_ofNat]; omega
    refine pro_lift (xfer (fun A m => m.pc = A 79 ∧
        PB t n M L fr1 (setF (setF b .work4Sz n) .work4 p)
          (Zeros (4 * n) (BitVec.ofNat 64 p) ⋆ (DynBlock16 4 (b .work4Sz) (b .work4) ⋆ G1)) m.data ∧
        m.data.regs.r11 = t.regs.rsi) 75 (by omega) s2
      fun {_} hA => w4_r t n M L _ _ hA fr1 s2 p hB2 h08 hrax hp0 (by omega)) hrom2 ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, hB3, hr3⟩ hrom3
    obtain rfl : pc3 = _ := hpc3
    refine hk s3 fr1 _ (pb_mem hB3 (heap_fresh fun m h => ?_)) hr3 hrom3 (by simp [setF])
      (by intro f h1 h2; simp [setF, h1, h2])
    simp only [setF, ↓reduceIte, reduceCtorEq]
    exact ⟨Or.inr (by omega), zeros_dyn (by omega) m h⟩
  refine pro_lift (xfer (Ow4 t n M L b _) 65 (by omega) s
    fun {_} hA => w4_t t n M L b _ hA hn fr s hB hr11 hc0 hc1) hrom ?_
  rintro ⟨s1, pc⟩ (⟨hpc, fr1, hB1, hr1, hle⟩ | ⟨hpc, fr1, hK, h08⟩ | hZ) hrom1
  · obtain rfl : pc = _ := hpc
    exact hk s1 fr1 b hB1 hr1 hrom1 hle fun _ _ _ => rfl
  · obtain rfl : pc = _ := hpc
    rw [show ((fun j => sA (min j 1555)) 315 + -37033 : Int64) = sparseFree from tF314]
    refine pro_fre hK hal hrom1 fun s2 hB2 hrom2 => ?_
    exact pro_lift (xfer _ 315 (by omega) s2 fun {_} hA => w4_f t n M L b _ hA hn fr1 s2 hB2 h08)
      hrom2 hz
  · exact hz _ hZ hrom1

end Track4.Sp.Fn.RefineSg
