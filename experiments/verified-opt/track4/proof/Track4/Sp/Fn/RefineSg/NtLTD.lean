import Track4.Sp.Fn.RefineSg.NtLTR
import Track4.Sp.Fn.RefineSg.NtLTPure
import Track4.Sp.Fn.RefineSg.DistH

/-!
# `NtTailSeg`, part D: `big` and the loop's entry (1033-1044, 1154-1164)

`lt_1033`: the first two fragments' larger is the first (`bp = none`, `bs = v2 - first`);
`lt_1154`: it is the second (`MASH(v3 - v2)`, `bp = qs`, `bs = v3 - v2`); `lt_1037`: from
`L40ba50` (1037) to the fragment loop's head (1045). The `jle`s at 1036 and 1162 are not taken
(`v3 < last`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The slots `TC` and `FrOk` read. -/
abbrev tcSlots : List RSF :=
  [.s74, .s18, .s30, .s40, .s10, .s70, .rbx, .rbp, .r12, .r13, .r14, .r15, .s50, .s58, .s60, .s68]

theorem TC.mv {t : MachineData} {P : RP} {T : Array Nat} {i first last : Nat} {s : RefineSt P.n}
    {V V' : BV} {m m' : MachineData} (h : TC t P T i first last s V m)
    (hV : V' = { V with fr := V'.fr }) (hfr : ∀ g ∈ tcSlots, V'.fr g = V.fr g)
    (hmem : m'.dmem =⋆ Body P V') (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) (h11 : m'.regs.r11 = m.regs.r11)
    (h13 : m'.regs.r13 = m.regs.r13) : TC t P T i first last s V' m' where
  at_ := ⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩,
    lt_frOk h.at_.fr fun g hg => hfr g (by simp at hg ⊢; rcases hg with h|h|h|h|h|h|h|h|h|h <;> simp [h]),
    hmem⟩
  rq := h.rq.fr hV
  hits := by rw [hV]; exact h.hits
  cells := by rw [hV]; exact h.cells
  s74 := by rw [hfr _ (by decide)]; exact h.s74
  s18 := by rw [hfr _ (by decide)]; exact h.s18
  s30 := by rw [hfr _ (by decide)]; exact h.s30
  s40 := by rw [hfr _ (by decide)]; exact h.s40
  s10 := by rw [hfr _ (by decide)]; exact h.s10
  s70 := by rw [hfr _ (by decide)]; exact h.s70
  lab := by rw [h15]; exact h.lab
  hitsp := by rw [hbx]; exact h.hitsp
  r11 := by rw [h11]; exact h.r11
  r13 := by rw [h13]; exact h.r13

theorem TC.hash {t : MachineData} {P : RP} {T : Array Nat} {i first last : Nat} {s : RefineSt P.n}
    {V : BV} {m : MachineData} (h : TC t P T i first last s V m) (x : Nat) :
    TC t P T i first last (s.hash x) V m :=
  ⟨h.at_, ⟨h.rq.lab, h.rq.ptn, h.rq.nc, h.rq.act, h.rq.starts, h.rq.queue, h.rq.marks,
    h.rq.ptnSmall⟩, h.hits, h.cells, h.s74, h.s18, h.s30, h.s40, h.s10, h.s70, h.lab, h.hitsp,
    h.r11, h.r13⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **1033-1036**: `bs = v2 - first`, `r14d = -1`; the `jle` (1036) not taken. -/
theorem lt_1033 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (qs v2 v3 : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hB : TB t P T i first last s qs v2 v3 V m) (hv : v3 < last) (hl : last ≤ P.n)
    (hf : first < v2) (hv2 : v2 < v3) (hq : s.queue.size = qs + 1) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1037 1555) ∧
        ∃ V', TJ t P T i first last s none (v2 - first) (v3 - 1) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1033⟩ := by
  have hC := hB.tc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s28 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s28 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl)
  clear hX
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = false := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hC.r13, hB.rbp]
    rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd, Bool.false_eq_true, ↓reduceIte]
  clear hcnd hsf
  refine .done _ ⟨rfl, { V with fr := setF V.fr RSF.s28 (lo32 (V.fr RSF.s28)
      (BitVec.ofNat 32 m.regs.r9.toNat).toInt) }, ?_⟩
  have hfr : ∀ g ∈ tcSlots, (setF V.fr RSF.s28 (lo32 (V.fr RSF.s28)
      (BitVec.ofNat 32 m.regs.r9.toNat).toInt)) g = V.fr g := by
    intro g hg; simp only [tcSlots, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact
    { tc := TC.mv hC rfl hfr hm1 hab1 rfl rfl rfl rfl rfl rfl rfl
      s08 := by lt_fs; exact hB.s08
      s28 := by lt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32]; exact hB.r9
      r8 := by rw [hB.r8, ← hq]
      rbp := hB.rbp
      r14 := by show (4294967295#64).setWidth 32 = _; rfl
      level := hB.level }

set_option maxHeartbeats 8000000 in
/-- **1154-1164**: `MASH(v3 - v2)`; the `jle` (1162) not taken; `r14d = qs`. -/
theorem lt_1154 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (qs v2 v3 : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hB : TB t P T i first last s qs v2 v3 V m) (hv : v3 < last) (hl : last ≤ P.n)
    (hf : first < v2) (hv2 : v2 < v3) (hq : s.queue.size = qs + 1) (hlc : s.longcode < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1037 1555) ∧
        ∃ V', TJ t P T i first last (s.hash (v3 - v2)) (some qs) (v3 - v2) (v3 - 1) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1154⟩ := by
  have hC := hB.tc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 s.longcode := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hB.s08
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s08).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h08]
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s08).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨V1, hV1, hm1'⟩ : ∃ V1, V1 = _ ∧ Body P V1 dm1 := ⟨_, rfl, hm1⟩
  clear hm1
  have hd : v3 - v2 < 2147483648 := by omega
  have c08 : BitVec.ofInt 64 (V1.fr .s08) = BitVec.ofNat 64 (mash s.longcode (v3 - v2)) := by
    subst hV1; lt_fs
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, pk_lo32, hB.rax]
    have e : BitVec.setWidth 64 (BitVec.ofNat 32 (v3 - v2)) = BitVec.ofNat 64 (v3 - v2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [e, BitVec.add_comm]; exact pk_mash_bv _ _ hlc (by omega)
  have cfr : ∀ g, g ≠ .s08 → V1.fr g = V.fr g := by
    intro g h1; subst hV1; simp [setF, h1]
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = false := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hC.r13, hB.rbp]
    rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd, Bool.false_eq_true, ↓reduceIte]
  clear hcnd hsf
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1' .s24).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, V1, ?_⟩
  have hfr : ∀ g ∈ tcSlots, V1.fr g = V.fr g := by
    intro g hg; apply cfr; rintro rfl; simp [tcSlots] at hg
  exact
    { tc := by
        apply TC.hash
        exact TC.mv hC (by subst hV1; rfl) hfr hm1' hab1 rfl rfl rfl rfl rfl rfl rfl
      s08 := c08
      s28 := by rw [cfr _ (by decide)]; exact hB.s28
      r8 := by rw [hB.r8, ← hq]; rfl
      rbp := hB.rbp
      r14 := by
        show (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V1.fr RSF.s24))))).setWidth 32 = _
        rw [ofInt_ofBytes_toBytes 32 4 rfl, cfr _ (by decide), hB.s24, ltBp, pk_ofInt32_nat]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      level := hB.level }

set_option maxHeartbeats 8000000 in
/-- **1037-1044**: on to the fragment loop's head (1045). -/
theorem lt_1037 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hJ : TJ t P T i first last s bp bs k V m) (hq : s.queue.size ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1045 1555) ∧
        ∃ V', FH t P T i first last s bp bs k V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1037⟩ := by
  have hC := hJ.tc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s48 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s48 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl)
  clear hX
  have h60 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s60.width (V.fr .s60))) = P.pnc := by
    rw [show RSF.s60.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.at_.fr.nc
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s60).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm1 .s38 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st4 hm1 hab1 .s38 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl)
  clear hX
  obtain ⟨Fa, ha⟩ := pk_pact_load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm2 .s08).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  obtain ⟨V2, hV2, hm2'⟩ : ∃ V2, V2 = _ ∧ Body P V2 dm2 := ⟨_, rfl, hm2⟩
  refine .done _ ⟨rfl, V2, ?_⟩
  have hfr : ∀ g ∈ tcSlots, V2.fr g = V.fr g := by
    intro g hg; simp only [tcSlots, List.mem_cons, List.mem_nil_iff, or_false] at hg
    subst hV2
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hqn : s.queue.size < 2147483648 := by omega
  exact
    { tc := TC.mv hC (by subst hV2; rfl) hfr hm2' hab2 rfl rfl rfl rfl rfl rfl rfl
      rdi := by
        show BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.r8.toNat) = _
        rw [pk_lo32, hJ.r8, pk_sext hqn]
      r8 := by
        subst hV2; dsimp only
        rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]
        lt_fs; exact hJ.s08
      rbp := hJ.rbp
      s48 := by subst hV2; lt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32]; exact hJ.r14
      s28 := by subst hV2; lt_fs; exact hJ.s28
      s38 := by
        subst hV2; lt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32, hJ.level]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        exact Nat.mod_mod_of_dvd _ (by decide)
      r12 := by
        show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr P.pact))) = _
        rw [ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
      r10 := by
        subst hV2; dsimp only
        rw [show RSF.s60.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]
        lt_fs; exact hC.at_.fr.nc }

end
end Track4.Sp.Fn.RefineSg
