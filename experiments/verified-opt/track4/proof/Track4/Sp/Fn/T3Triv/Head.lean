import Track4.Sp.Fn.T3Triv.Stamp

/-!
# TPMC: the scan's set-up, part 1 (directives 32-40, 396-398)

`th_a`: from `T781` at 32, `vi = v[lab split]`, `di = d[lab split]`, `r10 = longcode xor 0x6b1d`;
`di = 0`: slot `0x08 := r10` (396, `MASH(longcode, 0)`) and the trap of `jmp 0x40b505` (398) in
`BotIn`; else on to 41 (`TH41`).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitSingleton)
open Track4.Sp.Fn.RefineSg

/-- **At 41**: the splitter has neighbours; `rcx = v[vertex]`, `rdx = d[vertex]`,
`r10 = longcode xor 0x6b1d`. -/
structure TH41 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  c : TrC t P st split V s
  rbx : s.regs.rbx.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st1
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  fresh1 : ∀ i < P.mc1, V.mk1 i < V.st1
  fresh2 : ∀ i < P.mc2, V.mk2 i < V.st2
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (tvi P st split)
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (tdi P st split)
  d0 : 0 < tdi P st split

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem th_a [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (V : BV) (W : Nat → Int)
    (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level) (hT : T781 t P st split V s) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 398 ∧ tdi P st split = 0 ∧
        ∃ V', BotIn t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) ∨
      (m.pc = tA 41 ∧ TH41 t P st split V m.data))
      ⟨s, tA 32⟩ := by
  have hC := hT.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hq := hC.lt
  have hn1 := hF.nm.nlt
  have hsb := sg_bounds hm
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hq
  have hlq : V.lab split = (st.lab[split]! : Int) := hC.rep.lab split hq
  have hlb := hF.labB
  have hvb := hsb.vLt
  have hdb := hsb.dLt
  obtain ⟨F50, h50⟩ := fr_load hm .s50
  obtain ⟨F58, h58⟩ := fr_load hm .s58
  obtain ⟨F28, h28⟩ := fr_load hm .s28
  obtain ⟨Fl, hlab⟩ := lab_load hm hq
  obtain ⟨Fv, hvl⟩ := sgv_ld hm hl
  obtain ⟨Fd, hdl⟩ := sgd_ld hm hl
  have e50 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s50.width (V.fr .s50))) = P.L.v := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s50))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.at_.fr.v]
  have e58 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s58.width (V.fr .s58))) = P.L.d := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s58))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.at_.fr.d]
  have e28 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s28.width (V.fr .s28))) =
      BitVec.ofNat 64 st.longcode := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s28))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.code]
  have elb : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab split)))) =
      BitVec.ofNat 64 st.lab[split]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hlq, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  have ev : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.G.offsets[st.lab[split]!]! : Int))) =
      BitVec.ofNat 64 P.G.offsets[st.lab[split]!]! := by
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  have ed : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      ((Graph.ofGraph P.G).degree st.lab[split]! : Int)))) =
      BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[split]!) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by have := tb_degree_le P.G hl; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hlab ?_
    kaddr; simp only [cellAddr, hC.regs.lab, hC.rbp, Int.natCast_one,
      show BitVec.ofInt 64 (1 : Int) = 1#64 from rfl, BitVec.mul_one]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, elb]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h50 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 80) = 80#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h58 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 88) = 88#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e50, e58]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hvl ?_
    kaddr; simp only [cellAddr, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hdl ?_
    kaddr; simp only [cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev, ed]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h28 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e28]
  sym =>
  kstep 1
  tactic =>
  rename_i vx fa
  have hvx : vx = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    exact tb_xor _ hC.lc
  clear_value vx
  subst hvx
  have hregs := hC.regs
  have hdl := tb_degree_le P.G hl
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[split]!) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self, ofNat_toNat_bv]
  clear_value vt; subst hvt
  by_cases hd0 : (Graph.ofGraph P.G).degree st.lab[split]! = 0
  · have hz : (BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[split]!) == BitVec.zero 64) = true := by
      rw [hd0]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hz, ↓reduceIte]
    obtain ⟨F8, h8⟩ := fr_load hm .s08
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h8 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 8 _ = dm1
    obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX
      (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
    clear hX
    simp only [ofNat_toNat_bv] at hm1
    have hs08 : BitVec.ofInt 64 (setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt .s08) =
        BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d) := by
      rw [setF_self, BitVec.ofInt_toInt]
    have hs28 : BitVec.ofInt 64 (setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt .s28) =
        BitVec.ofNat 64 st.longcode := by
      rw [setF_ne _ _ (by decide)]; exact hC.code
    have hr := ss_deg0 P.g P.level split st W hd0
    have hlc : ((scr1 st W).hash 0).longcode = st.longcode ^^^ 0x6b1d := tb_mash0 _ hC.lc
    have hc1 : BitVec.ofInt 64 (setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt .s08) =
        BitVec.ofNat 64 (splitSingleton P.g P.level split (withScrX st W)).longcode := by
      rw [hr, hlc]; exact hs08
    have hc2 : BitVec.ofInt 64 (setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt .s28) =
        BitVec.ofNat 64 ((splitSingleton P.g P.level split (withScrX st W)).longcode ^^^ 0x6b1d) := by
      rw [hr, hlc, tb_xor2]; exact hs28
    have hrep : Rep P { V with fr := setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt }
        (splitSingleton P.g P.level split (withScrX st W)) := by
      rw [hr]; exact rep_deg0 hC.rep W _
    exact .done _ (Or.inl ⟨rfl, hd0, { V with fr := setF V.fr .s08 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toInt },
      ⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩, frOk_set hC.at_.fr (by decide) _, hm1⟩,
      hrep, ⟨hregs.lab, hregs.ptn, hregs.level⟩, hc1, hc2⟩)
  · have hz : (BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[split]!) == BitVec.zero 64) = false :=
      Track4.IO.bv_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab⟩, hC.at_.fr, hm⟩, hC.rep,
      ⟨hregs.lab, hregs.ptn, hregs.level⟩, hC.lt, hC.rbp, hC.code, hC.lc⟩, hT.rbx, hT.r13,
      hT.fresh1, hT.fresh2, rfl, rfl, rfl, Nat.pos_of_ne_zero hd0⟩⟩)

end Track4.Sp.Fn.T3Triv
