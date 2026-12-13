import Track4.Sp.Fn.RefineSg.NtLDefs

/-!
# `refine_sg`'s nontrivial pass, the cell loop: entry and bottom (519-524, 674-683)

`nl_519`: from `NtMid` (519) to the loop head (525) at turn `0` (`i := 0`, slot `0x30 := ptn`,
`r12d := level`, `r11 := CELLSTART`). `nl_674`: from the join after turn `i` (674), `++i`; back to
the head when `i + 1 < hitcells`, else (679-682) to `PassEnd` (683).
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

/-- A store to a scratch slot keeps `NlM`. -/
theorem NlM.setfr {t : MachineData} {P : RP} {T : Array Nat} {b : RefineSt P.n} {V : BV}
    {m : MachineData} (h : NlM t P T b V m) (f : RSF) (v : Int)
    (hf : f ∉ [RSF.s24, .s08, .s18, .s30, .s40, .s74, .rbx, .rbp, .r12, .r13, .r14, .r15, .s50,
      .s58, .s60, .s68]) (m' : MachineData)
    (hmem : m'.dmem =⋆ Body P { V with fr := setF V.fr f v })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) :
    NlM t P T b { V with fr := setF V.fr f v } m' := by
  have k : ∀ g, g ∈ [RSF.s24, .s08, .s18, .s30, .s40, .s74, .rbx, .rbp, .r12, .r13, .r14, .r15,
      .s50, .s58, .s60, .s68] → setF V.fr f v g = V.fr g :=
    fun g hg => setF_ne _ _ (fun e => hf (e ▸ hg))
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩,
    pk_frOk h.at_.fr f v (fun hh => hf (by simp at hh ⊢; rcases hh with h|h|h|h|h|h|h|h|h|h <;>
      simp [h])), hmem⟩,
    pk_rep_fr h.rep f v (fun e => hf (by simp [e])), h.hits, ?_, h.lc, h.cells, ?_, ?_, ?_, ?_,
    by rw [h15]; exact h.lab, by rw [hbx]; exact h.hitsp, by rw [h12]; exact h.level⟩
  · show BitVec.ofInt 64 (setF V.fr f v .s08) = _; rw [k _ (by decide)]; exact h.code
  · show setF V.fr f v .s74 = _; rw [k _ (by decide)]; exact h.s74
  · show BitVec.ofInt 64 (setF V.fr f v .s18) = _; rw [k _ (by decide)]; exact h.s18
  · show BitVec.ofInt 64 (setF V.fr f v .s30) = _; rw [k _ (by decide)]; exact h.s30
  · show BitVec.ofInt 64 (setF V.fr f v .s40) = _; rw [k _ (by decide)]; exact h.s40

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
theorem nl_519 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (V : BV) (s : MachineData) (hF : Fixed t P) (hM : NtMid t P st split W V s)
    (hT : (ntT P st W split).size ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 525 1555) ∧
        ∃ V', NlH t P (ntT P st W split) 0 (ntS P st W split) V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 519⟩ := by
  have hm := hM.at_.mem
  have hrsp := hM.at_.mach.rsp
  have hab := hM.at_.mach.rom.2
  obtain ⟨F10, hF10⟩ := fr_load hm .s10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s10 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨F30, hF30⟩ := fr_load hm1 .s30
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF30 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s30 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl) rfl
  clear hX
  have hlv := hF.levlt
  have h12 : BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r11.toNat) = BitVec.ofNat 64 P.level := by
    show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r11.toBitVec.toNat) = _
    rw [BitVec.ofNat_toNat, hM.regs.level]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, _, ⟨⟨⟨⟨hrsp, hM.at_.mach.df, hM.at_.mach.rom.1, hab2⟩,
      pk_frOk (pk_frOk hM.at_.fr .s10 (0#64).toInt (by decide)) .s30 s.regs.r12.toBitVec.toInt (by decide), hm2⟩,
    pk_rep_fr (pk_rep_fr hM.rep .s10 (0#64).toInt (by decide)) .s30 s.regs.r12.toBitVec.toInt (by decide), hM.hits, ?_,
    Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide), hM.cells, ?_, ?_, ?_, ?_, hM.regs.lab,
    hM.rbx, h12⟩, hM.r14, ?_, hM.pos, hT⟩⟩
  · show BitVec.ofInt 64 (setF (setF V.fr .s10 (0#64).toInt) .s30 s.regs.r12.toBitVec.toInt .s08) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hM.code
  · show setF (setF V.fr .s10 (0#64).toInt) .s30 s.regs.r12.toBitVec.toInt .s74 = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hM.s74
  · show BitVec.ofInt 64 (setF (setF V.fr .s10 (0#64).toInt) .s30 s.regs.r12.toBitVec.toInt .s18) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hM.s18
  · show BitVec.ofInt 64 (setF (setF V.fr .s10 (0#64).toInt) .s30 s.regs.r12.toBitVec.toInt .s30) = _
    rw [setF_self, BitVec.ofInt_toInt]; exact hM.regs.ptn
  · show BitVec.ofInt 64 (setF (setF V.fr .s10 (0#64).toInt) .s30 s.regs.r12.toBitVec.toInt .s40) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hM.s40
  · show BitVec.ofInt 64 (setF (setF V.fr .s10 (0#64).toInt) .s30 s.regs.r12.toBitVec.toInt .s10) = _
    rw [setF_ne _ _ (by decide), setF_self, BitVec.ofInt_toInt]

set_option maxHeartbeats 8000000 in
theorem nl_674 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hE : NlE t P T i b V m) (hi : i < T.size)
    (hT : T.size ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 525 1555) ∧ i + 1 < T.size ∧
          NlH t P T (i + 1) b V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 683 1555) ∧ i + 1 = T.size ∧
          PassEnd t P b V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 674⟩ := by
  have hC := hE.cm
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  obtain ⟨F10, hF10⟩ := fr_load hm .s10
  have h10 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s10.width (V.fr .s10))) =
      BitVec.ofNat 64 i := by
    rw [show RSF.s10.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hE.s10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h10]
  sym =>
  kstep
  case h_mem => tactic =>
    refine at_eq hF10 ?_
    (try kaddr); rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s10 hX
    (by (try kaddr); rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl) rfl
  clear hX
  have hv1 : BitVec.ofInt 64 (1#64 + BitVec.ofNat 64 i).toInt = BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofInt_toInt, BitVec.ofNat_add, BitVec.add_comm]
  obtain ⟨G10, hG10⟩ := fr_load hm1 .s10
  obtain ⟨G74, hG74⟩ := fr_load hm1 .s74
  have h10' : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s10.width
      (setF V.fr .s10 (1#64 + BitVec.ofNat 64 i).toInt .s10))) = BitVec.ofNat 64 (i + 1) := by
    rw [show RSF.s10.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, setF_self]; exact hv1
  have h74 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s74.width
      (setF V.fr .s10 (1#64 + BitVec.ofNat 64 i).toInt .s74))) = BitVec.ofNat 32 T.size := by
    rw [show RSF.s74.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, setF_ne _ _ (by decide),
      hC.s74, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hG10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h10']
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hG74 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 116) = 116#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h74]
  have hn1 := hF.nm.nlt
  have he : BitVec.ofNat 32 ({ toBitVec := BitVec.ofNat 64 (i + 1) } : UInt64).toNat =
      BitVec.ofNat 32 (i + 1) := by
    show BitVec.ofNat 32 (BitVec.ofNat 64 (i + 1)).toNat = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [he]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!(sf.zf) && (sf.sf == sf.of)) = decide (i + 1 < T.size) := by
    rw [← hsf]
    simp only
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases hlt : i + 1 < T.size
  · simp only [hcnd, decide_eq_true hlt, ↓reduceIte]
    refine .done _ ⟨_, Or.inl ⟨rfl, hlt, ⟨hC.setfr .s10 _ (by decide) _ hm1 hab1 rfl rfl rfl rfl rfl
      rfl, hE.r11, ?_, hlt, hT⟩⟩⟩
    show BitVec.ofInt 64 (setF V.fr .s10 (1#64 + BitVec.ofNat 64 i).toInt .s10) = _
    rw [setF_self]; exact hv1
  · simp only [hcnd, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
    have hiT : i + 1 = T.size := by omega
    clear hcnd hsf
    have hlv := hF.levlt
    obtain ⟨G30, hG30⟩ := fr_load hm1 .s30
    obtain ⟨G08, hG08⟩ := fr_load hm1 .s08
    have h30 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s30.width
        (setF V.fr .s10 (1#64 + BitVec.ofNat 64 i).toInt .s30))) = P.pp := by
      rw [show RSF.s30.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, setF_ne _ _ (by decide)]
      exact hC.s30
    have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width
        (setF V.fr .s10 (1#64 + BitVec.ofNat 64 i).toInt .s08))) = BitVec.ofNat 64 b.longcode := by
      rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, setF_ne _ _ (by decide)]
      exact hC.code
    have h11 : (BitVec.setWidth 64 (BitVec.ofNat 32 m.regs.r12.toNat)).setWidth 32 =
        BitVec.ofNat 32 P.level := by
      show (BitVec.setWidth 64 (BitVec.ofNat 32 m.regs.r12.toBitVec.toNat)).setWidth 32 = _
      rw [hC.level]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine at_eq hG30 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h30]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG08 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h08]
    refine .done _ ⟨_, Or.inr ⟨rfl, hiT, ⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      pk_frOk hC.at_.fr .s10 (1#64 + BitVec.ofNat 64 i).toInt (by decide), hm1⟩,
      pk_rep_fr hC.rep .s10 (1#64 + BitVec.ofNat 64 i).toInt (by decide),
      ⟨hC.lab, rfl, h11⟩, ?_, rfl⟩⟩⟩
    show BitVec.ofInt 64 (setF V.fr .s10 (1#64 + BitVec.ofNat 64 i).toInt .s08) = _
    rw [setF_ne _ _ (by decide)]; exact hC.code

end
end Track4.Sp.Fn.RefineSg
