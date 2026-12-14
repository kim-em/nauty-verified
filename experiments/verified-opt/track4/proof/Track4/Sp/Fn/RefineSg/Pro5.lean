import Track4.Sp.Fn.RefineSg.Pro4

/-!
# `refine_sg`'s prologue, part 3: `vmark1`'s `DYNALLOC1` (directives 79-97, 1257-1244)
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

/-- At `nauty_zalloc(4 n)` for `vmark1` (returning to 91). -/
def Zm1 (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int) (G : Mem 64 → Prop)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  m.pc = A 91 + -35674 ∧ ∃ fr, PK t n M L fr (setF b .vmark1Sz n) G (A 91) m.data ∧ S08 t fr ∧
    m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (2 * n)

/-- Where `vmark1`'s test stops: at `L40aacf` (97) with the block big enough, at `free(vmark1)`
(returning to 1260), or at `nauty_zalloc(4 n)`. -/
def Om1 (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int) (G : Mem 64 → Prop)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  (m.pc = A 97 ∧ ∃ fr, PB t n M L fr b G m.data ∧ m.data.regs.r11 = t.regs.rsi ∧
    (n : Int) ≤ b .vmark1Sz) ∨
  (m.pc = A 1260 + -40775 ∧ ∃ fr, PK t n M L fr b G (A 1260) m.data ∧ S08 t fr) ∨
  Zm1 t n M L b G A m

theorem pm_own2 {r : BitVec 64} {fr : RSF → Int} {b : NausparseF → Int} {a : BitVec 64}
    {G : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ PM r fr b (Owned 2 a ⋆ G)) :
    m =⋆ Owned 2 a ⋆ ((frameS r).At fr ⋆ (nausparseR.At b ⋆ (Owned 32 (r - 216#64) ⋆
      (Track4.Sp.Heap ⋆ G)))) := by
  unfold PM at h
  have e : (frameS r).At fr ⋆ (nausparseR.At b ⋆ (Owned 32 (r - 216#64) ⋆ (Track4.Sp.Heap ⋆
      (Owned 2 a ⋆ G)))) = Owned 2 a ⋆ ((frameS r).At fr ⋆ (nausparseR.At b ⋆
      (Owned 32 (r - 216#64) ⋆ (Track4.Sp.Heap ⋆ G)))) := by ac_rfl
  rw [e] at h; exact h

theorem pm_cell2 {r : BitVec 64} {fr : RSF → Int} {b : NausparseF → Int} {a : BitVec 64}
    {G : Mem 64 → Prop} {m : Mem 64} {v : Int}
    (h : m =⋆ cell 2 a v ⋆ ((frameS r).At fr ⋆ (nausparseR.At b ⋆ (Owned 32 (r - 216#64) ⋆
      (Track4.Sp.Heap ⋆ G))))) : m =⋆ PM r fr b (cell 2 a v ⋆ G) := by
  unfold PM
  have e : (frameS r).At fr ⋆ (nausparseR.At b ⋆ (Owned 32 (r - 216#64) ⋆ (Track4.Sp.Heap ⋆
      (cell 2 a v ⋆ G)))) = cell 2 a v ⋆ ((frameS r).At fr ⋆ (nausparseR.At b ⋆
      (Owned 32 (r - 216#64) ⋆ (Track4.Sp.Heap ⋆ G)))) := by ac_rfl
  rw [e]; exact h

theorem cell_owned {k : Nat} {a : BitVec 64} {v : Int} {m : Mem 64} (h : cell k a v m) :
    Owned k a m := by
  have := Track4.Sp.Owned.of_eq h
  rwa [Int.toBytes_length] at this

/-- The old mark array goes to the heap; its stamp cell stays, as owned bytes. -/
theorem marks_open {Z G1 : Mem 64 → Prop} {a : BitVec 64} {c q : Int} (m : Mem 64)
    (h : (Track4.Sp.Heap ⋆ (Z ⋆ (MarksAt a c q ⋆ G1))) m) :
    (Track4.Sp.Heap ⋆ (Owned 2 a ⋆ (Z ⋆ G1))) m := by
  have hM : ∀ m, MarksAt a c q m → (Owned 2 a ⋆ Track4.Sp.Junk) m := by
    rintro m ⟨val, mk, -, -, -, -, -, hsep⟩
    exact sep_mono (fun _ h => cell_owned h) (fun _ _ => trivial) hsep
  have h1 : (Track4.Sp.Heap ⋆ (Z ⋆ ((Owned 2 a ⋆ Track4.Sp.Junk) ⋆ G1))) m :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono hM (fun _ h => h) h) h) h
  have e : Track4.Sp.Heap ⋆ (Z ⋆ ((Owned 2 a ⋆ Track4.Sp.Junk) ⋆ G1)) =
      Track4.Sp.Heap ⋆ Track4.Sp.Junk ⋆ (Owned 2 a ⋆ (Z ⋆ G1)) := by ac_rfl
  rw [e] at h1
  exact Track4.Sp.Heap.absorb h1

/-- A fresh mark array with stamp `32000`. -/
theorem marks_close {G1 : Mem 64 → Prop} {a : BitVec 64} {n p : Nat} (hp : p + 2 * n ≤ 2 ^ 47)
    (m : Mem 64) (h : (Track4.Sp.Heap ⋆ (cell 2 a 32000 ⋆ (Zeros (2 * n) (BitVec.ofNat 64 p) ⋆ G1))) m) :
    (Track4.Sp.Heap ⋆ (MarksAt a (n : Int) (p : Int) ⋆ G1)) m := by
  rw [← sep_assoc (cell 2 a 32000)] at h
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun m h => ?_) (fun _ h => h) h) h
  refine ⟨32000, fun _ => 0, by decide, Int.le_refl _, fun _ _ => by simp, by omega,
    Or.inr ⟨by omega, by simp; omega⟩, ?_⟩
  rw [BitVec.ofInt_natCast, Int.toNat_natCast, ← Track4.Sp.CellsAt.zeros 2 n _ (by omega)]
  exact h

theorem store2_at {m : Mem 64} {bs : List UInt8} {x a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (hx : x = a) (hv : Int.toBytes 2 v = Int.toBytes 2 32000) (h : m =⋆ Eq (bs.At a) ⋆ F)
    (hl : bs.length = 2) : m.storeInt x 2 v =⋆ cell 2 a 32000 ⋆ F := by
  subst hx
  have := Mem.storeInt_sep _ 2 bs F m ⟨h, hl⟩ v
  unfold cell; rw [← hv]; exact this

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- `L40aaa1: lea 0(,%rbp,4),%rdi; mov %r11,0x8(%rsp); mov %rbp,vmark1_sz; call nauty_zalloc`. -/
theorem m1_z (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int)
    (G : Mem 64 → Prop) (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hn : n < 2 ^ 30) (fr : RSF → Int) (s : MachineData) (h : PB t n M L fr b G s)
    (hr11 : s.regs.r11 = t.regs.rsi) :
    Eventually (step1 refineSgProg.toExecutable)
      (Zm1 t n M L b G fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 86⟩ := by
  obtain ⟨hrsp, hdf, hm, hfc, hrg⟩ := h
  have hrbp := hrg.2.2.2.1
  have hvn : s.regs.rbp.toBitVec.toInt = (n : Int) := by rw [hrbp, pr_toInt64 (by omega)]
  have r89 := hA.ripA.r89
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
  obtain ⟨Fw, hw⟩ := pm_nb_load hm1 .vmark1Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r89]
    exact at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  generalize hX : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := pm_nb_store hm1 .vmark1Sz hX (by simp only [address_size, rip_addr, r89]; rfl)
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
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 ((1 : Nat) : Int)).toNat = 1 from rfl]
  omega

set_option maxHeartbeats 4000000 in
/-- After `free(vmark1)` (1260): `mov 0x8(%rsp),%r11; jmp L40aaa1`. -/
theorem m1_f (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int)
    (G : Mem 64 → Prop) (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hn : n < 2 ^ 30) (fr : RSF → Int) (s : MachineData) (h : PB t n M L fr b G s)
    (h08 : S08 t fr) :
    Eventually (step1 refineSgProg.toExecutable)
      (Zm1 t n M L b G fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 1260⟩ := by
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
  refine m1_z t n M L b G hA hn fr _ ⟨h.rsp, h.df, h.mem, h.fc, h.regs⟩ ?_
  exact reg_of_slot h08

set_option maxHeartbeats 16000000 in
/-- Back from `nauty_zalloc` (91): `mov 0x8(%rsp),%r11; test %rax,%rax; mov %rax,vmark1;
je alloc_error` (not taken: `p ≠ 0`). -/
theorem m1_r (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int)
    (G : Mem 64 → Prop) (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (fr : RSF → Int) (s : MachineData) (p : Nat) (a : BitVec 64) (ha : a = vmark1ValA)
    (h : PB t n M L fr b (Owned 2 a ⋆ G) s) (h08 : S08 t fr)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp1 : p < 2 ^ 47) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 97 1555) ∧
        PB t n M L fr (setF b .vmark1 p) (cell 2 a 32000 ⋆ G) m.data ∧
        m.data.regs.r11 = t.regs.rsi)
      ⟨s, refineSgProg.toExecutable.addrOf 91⟩ := by
  obtain ⟨hrsp, hdf, hm, hfc, hrg⟩ := h
  have r93 := hA.ripA.r93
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
  obtain ⟨Fw, hw⟩ := pm_nb_load hm .vmark1
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r93]
    exact at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  generalize hX : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := pm_nb_store hm .vmark1 hX (by simp only [address_size, rip_addr, r93]; rfl)
  clear hX
  rw [hpv] at hm1
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false :=
    bv_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  have r96 : (refineSgProg.toExecutable.addrOf 97 + 38037).toBitVec = a := by
    rw [ha]; exact hA.ripA.r96
  clear ha
  have hc := Kraken.Stack.Owned.elim (pm_own2 hm1)
  have hbs := hc.choose_spec.1
  have hmc := hc.choose_spec.2
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r96]
    exact at_eq hmc rfl
  case h_len => exact hbs
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm2
  have hm2 : dm2 =⋆ PM t.regs.rsp.toBitVec fr (setF b .vmark1 p) (cell 2 a 32000 ⋆ G) := by
    rw [← hX]
    exact pm_cell2 (store2_at (by first | (rw [rip_addr]; exact r96) |
      (simp only [address_size, rip_addr]; exact r96) | (kaddr; rw [rip_addr]; exact r96))
      (by decide) hmc hbs)
  clear hX
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, ⟨hrsp, hdf, hm2, hfc, hrg⟩, reg_of_slot h08⟩

set_option maxHeartbeats 8000000 in
/-- `L40aa8c` (79): `vmark1`'s `DYNALLOC1` test (`n ≤ vmark1_sz`, unsigned), and the `free`
block `L40bd5c` (1257-1259). -/
theorem m1_t (t : MachineData) (n M : Nat) (L : SgLoc) (b : NausparseF → Int)
    (G : Mem 64 → Prop) (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hn : n < 2 ^ 30) (fr : RSF → Int) (s : MachineData) (h : PB t n M L fr b G s)
    (hr11 : s.regs.r11 = t.regs.rsi)
    (hc0 : 0 ≤ b .vmark1Sz) (hc1 : b .vmark1Sz < 2 ^ 62) :
    Eventually (step1 refineSgProg.toExecutable)
      (Om1 t n M L b G fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 79⟩ := by
  obtain ⟨hrsp, hdf, hm, hfc, hrg⟩ := h
  have hrbp := hrg.2.2.2.1
  have r80 := hA.ripA.r80
  obtain ⟨Fw, hw⟩ := pm_nb_load hm .vmark1Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r80]
    exact at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hrax : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (b NausparseF.vmark1Sz))) =
      BitVec.ofInt 64 (b .vmark1Sz) := ofInt_ofBytes_toBytes 64 8 rfl _
  simp only [hrax]
  have r81 := hA.ripA.r81
  have hp := (pm_nb_load hm .vmark1).choose_spec
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r81]
    exact at_eq hp rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 n - BitVec.ofInt 64 (b .vmark1Sz) := by
    simp (config := { zetaDelta := true }) only [hrbp, hrax, ofNat_toNat_bv, ofNat_toNat_shr0']
  clear_value v; subst hv
  simp only [ofNat_toNat_bv, pr_jbe, hrbp]
  have hcn := pr_toNat_ofInt hc0 hc1
  have hn64 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  rw [hn64, hcn]
  by_cases hle : n ≤ (b .vmark1Sz).toNat
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, fr, ⟨hrsp, hdf, hm, hfc, hrg⟩, hr11, by omega⟩)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofInt 64 (b .vmark1Sz) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.and_self, ofNat_toNat_bv]
    clear_value vt; subst hvt
    by_cases hc00 : b .vmark1Sz = 0
    · have hz : (BitVec.ofInt 64 (b .vmark1Sz) == BitVec.zero 64) = true := by
        rw [hc00]; rfl
      simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact eventually_weaken _ _ _ _ (fun _ h => Or.inr (Or.inr h))
        (m1_z t n M L b G hA hn fr _ ⟨hrsp, hdf, hm, hfc, hrg⟩ hr11)
    · have hz : (BitVec.ofInt 64 (b .vmark1Sz) == BitVec.zero 64) = false := by
        apply bv_ne_zero; rw [hcn]; omega
      simp only [hz, Bool.not_false, ↓reduceIte]
      sym =>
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

/-- **`vmark1`'s `DYNALLOC1`** in the process, from 79 to `L40aacf` (97). -/
theorem st_m1 {t : MachineData} {n M : Nat} {L : SgLoc} {b : NausparseF → Int}
    {G1 : Mem 64 → Prop} {fr : RSF → Int} {s : MachineData} {os : OS} {Q : Proc → Prop}
    (hn : n < 2 ^ 30) (hn0 : 0 < n) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hB : PB t n M L fr b (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆ G1) s)
    (hr11 : s.regs.r11 = t.regs.rsi)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hc0 : 0 ≤ b .vmark1Sz) (hc1 : b .vmark1Sz < 2 ^ 62)
    (hk : ∀ s' fr' b', PB t n M L fr' b' (MarksAt vmark1ValA (b' .vmark1Sz) (b' .vmark1) ⋆ G1) s' →
      s'.regs.r11 = t.regs.rsi → RomInv sparseImage.romMem sparseBit 512 s' →
      (n : Int) ≤ b' .vmark1Sz → (∀ f, f ≠ .vmark1Sz → f ≠ .vmark1 → b' f = b f) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 97⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 79⟩, os, none⟩ := by
  have hz : ∀ m, Zm1 t n M L b (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆ G1)
      (fun j => sA (min j 1555)) m → RomInv sparseImage.romMem sparseBit 512 m.data →
      Eventually (Proc.step sparseImage) Q ⟨m, os, none⟩ := by
    rintro ⟨s1, pc⟩ ⟨hpc, fr1, hK, h08, hrdi⟩ hrom1
    obtain rfl : pc = _ := hpc
    rw [show ((fun j => sA (min j 1555)) 91 + -35674 : Int64) = sparseNautyZalloc from tZ90]
    refine pro_zal (2 * n) hK hal ?_ (by omega) hrom1 fun s2 p hB2 hrax hp0 hp1 hrom2 => ?_
    · show s1.regs.rdi.toBitVec.toNat = _
      rw [hrdi, BitVec.toNat_ofNat]; omega
    have hB2' := pb_mem hB2 marks_open
    refine pro_lift (xfer (fun A m => m.pc = A 97 ∧
        PB t n M L fr1 (setF (setF b .vmark1Sz n) .vmark1 p)
          (cell 2 vmark1ValA 32000 ⋆ (Zeros (2 * n) (BitVec.ofNat 64 p) ⋆ G1)) m.data ∧
        m.data.regs.r11 = t.regs.rsi) 91 (by omega) s2
      fun {_} hA => m1_r t n M L _ _ hA fr1 s2 p _ rfl hB2' h08 hrax hp0 (by omega)) hrom2 ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, hB3, hr3⟩ hrom3
    obtain rfl : pc3 = _ := hpc3
    refine hk s3 fr1 _ (pb_mem hB3 fun m h => ?_) hr3 hrom3 (by simp [setF])
      (by intro f h1 h2; simp [setF, h1, h2])
    simp only [setF, ↓reduceIte, reduceCtorEq]
    exact marks_close (by omega) m h
  refine pro_lift (xfer (Om1 t n M L b _) 79 (by omega) s
    fun {_} hA => m1_t t n M L b _ hA hn fr s hB hr11 hc0 hc1) hrom ?_
  rintro ⟨s1, pc⟩ (⟨hpc, fr1, hB1, hr1, hle⟩ | ⟨hpc, fr1, hK, h08⟩ | hZ) hrom1
  · obtain rfl : pc = _ := hpc
    exact hk s1 fr1 b hB1 hr1 hrom1 hle fun _ _ _ => rfl
  · obtain rfl : pc = _ := hpc
    rw [show ((fun j => sA (min j 1555)) 1260 + -40775 : Int64) = sparseFree from tF1259]
    refine pro_fre hK hal hrom1 fun s2 hB2 hrom2 => ?_
    exact pro_lift (xfer _ 1260 (by omega) s2 fun {_} hA => m1_f t n M L b _ hA hn fr1 s2 hB2 h08)
      hrom2 hz
  · exact hz _ hZ hrom1

end Track4.Sp.Fn.RefineSg
