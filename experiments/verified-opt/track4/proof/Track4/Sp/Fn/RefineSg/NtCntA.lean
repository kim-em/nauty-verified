import Track4.Sp.Fn.RefineSg.NtCount

/-!
# `refine_sg`'s nontrivial pass, part 1a: the outer head of the count scan (456-470)

`oh_body`: from `OH q`, `vi = v[lab q]`, `di = d[lab q]`; no neighbours: to `L40b245` (505,
`OT q`); else the neighbour loop's head (478, `IH q 0`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.IO (rip_addr)

/-- The bounds of position `q`'s row. -/
theorem row_bounds {P : RP} {st : RefineSt P.n} (hv : st.Valid P.level) {q : Nat} (hq : q < P.n) :
    st.lab[q]! < P.n ∧ P.G.offsets[st.lab[q]!]! + (Graph.ofGraph P.G).degree st.lab[q]! ≤
      P.G.neighbors.size := by
  have hl := Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab hq
  have hlo := P.G.offset_mono (i := st.lab[q]!) (j := st.lab[q]! + 1) (by omega) (by omega)
  have hhi := P.G.offset_le (i := st.lab[q]! + 1) (by omega)
  refine ⟨hl, ?_⟩
  simp only [Graph.degree, Graph.ofGraph]; omega

/-- A vertex has at most `n` neighbours (its row has no repeats). -/
theorem degree_le {n : Nat} (G : Hex.SparseGraph n) {v : Nat} (hv : v < n) :
    (Graph.ofGraph G).degree v ≤ n := by
  have hnd := Hex.GraphIso.Nauty.Sparse.Graph.row_nodup G ⟨v, hv⟩
  have hs := List.Nodup.length_le_of_subset hnd (l₂ := List.range n) fun x hx => by
    simp only [Graph.row, List.mem_map, List.mem_range'] at hx
    obtain ⟨e, he, rfl⟩ := hx
    have hlo := G.offset_mono (i := v) (j := v + 1) (by omega) (by omega)
    have hhi := G.offset_le (i := v + 1) (by omega)
    exact List.mem_range.2 (Graph.neighbor_lt G ⟨v, hv⟩ (by simp only [Graph.ofGraph] at he ⊢; omega))
  simpa [Graph.row, Graph.degree] using hs

theorem countTo_deg0 {n : Nat} (g : Graph n) (s : RefineSt n) {split q : Nat} (hq : split ≤ q)
    (hd : deg g s q = 0) : countTo g s split (q + 1) = countTo g s split q := by
  rw [countTo_succ _ _ hq]
  simp only [deg] at hd
  simp only [countVertex, hd, List.range'_zero, List.foldl_nil]

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
theorem oh_body (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q : Nat) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level)
    (hO : OH t P st split V0 V q s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 505 1555) ∧
        deg P.g (withScrX st V0.w3) q = 0 ∧ OT t P st split V0 V q m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 478 1555) ∧
        ∃ x, IH t P st split V0 { V with fr := setF V.fr .s08 x } q 0 m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 456⟩ := by
  have hC := hO.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hq := hO.hq
  have hn1 := hF.nm.nlt
  have hsb := sg_bounds hm
  obtain ⟨hl, hrow⟩ := row_bounds hv hq
  have hlq : V.lab q = (st.lab[q]! : Int) := by rw [hC.vlab]; exact hC.rep.lab q hq
  have hnd := hsb.ndeLt
  have hlb := hF.labB
  have hvb := hsb.vLt
  have hdb := hsb.dLt
  obtain ⟨F10, h10⟩ := fr_load hm .s10
  obtain ⟨F50, h50⟩ := fr_load hm .s50
  obtain ⟨F58, h58⟩ := fr_load hm .s58
  obtain ⟨Fl, hlab⟩ := lab_load hm hq
  obtain ⟨Fv, hvl⟩ := sgv_ld hm hl
  obtain ⟨Fd, hdl⟩ := sgd_ld hm hl
  have e10 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s10.width (V.fr .s10))) = BitVec.ofNat 64 (4 * q) := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s10))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hO.s10]
  have e50 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s50.width (V.fr .s50))) = P.L.v := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s50))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.at_.fr.v]
  have e58 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s58.width (V.fr .s58))) = P.L.d := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s58))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.at_.fr.d]
  have elb : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab q)))) =
      BitVec.ofNat 64 st.lab[q]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hlq, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  have ev : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.G.offsets[st.lab[q]!]! : Int))) =
      BitVec.ofNat 64 P.G.offsets[st.lab[q]!]! := by
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  have ed : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      ((Graph.ofGraph P.G).degree st.lab[q]! : Int)))) =
      BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[q]!) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by have := degree_le P.G hl; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h50 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 80) = 80#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e10, e50]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hlab ?_
    kaddr; simp only [cellAddr, hC.regs.lab, e10, Int.natCast_one,
      show BitVec.ofInt 64 (1 : Int) = 1#64 from rfl, BitVec.mul_one]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, elb]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hvl ?_
    kaddr; simp only [cellAddr, e50, elb, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h58 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 88) = 88#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev, e58]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hdl ?_
    kaddr; simp only [cellAddr, e58, elb, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ed]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[q]!) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self, ofNat_toNat_bv]
  clear_value vt; subst hvt
  have hdg : deg P.g (withScrX st V0.w3) q = (Graph.ofGraph P.G).degree st.lab[q]! := rfl
  by_cases hd0 : (Graph.ofGraph P.G).degree st.lab[q]! = 0
  · have hz : (BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[q]!) == BitVec.zero 64) = true := by
      rw [hd0]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hz, ↓reduceIte]
    have e := countTo_deg0 P.g (withScrX st V0.w3) hO.hsq (by rw [hdg]; exact hd0)
    exact .done _ (Or.inl ⟨rfl, by rw [hdg]; exact hd0,
      ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab⟩, hC.at_.fr, hm⟩, hC.vlab, hC.vptn, hC.vnc, hC.vaw, hC.vw1, hC.vw2, hC.vst1, hC.vmk2, hC.vst2, hC.rep,
        ⟨hC.regs.lab, hC.regs.ptn, hC.regs.level⟩, hC.fr24, hC.fr28, hC.fr40, hC.s18, hC.r14, hC.r10, hC.rbx, hC.r13, hC.r9⟩, hq, hO.hsq, hO.s10, by rw [e]; exact hO.r8, by rw [e]; exact hO.crel⟩⟩)
  · have hz : (BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[q]!) == BitVec.zero 64) = false :=
      Track4.IO.bv_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
    obtain ⟨F68, h68⟩ := fr_load hm .s68
    obtain ⟨F8, h8⟩ := fr_load4 hm .s08 rfl
    have e68 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s68.width (V.fr .s68))) = P.L.e := by
      show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s68))) = _
      rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.at_.fr.e]
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h68 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 104) = 104#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    kstep 1
    case h_mem => tactic =>
      refine at_eq h8 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All, e68]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s08 rfl hX
      (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl)
    clear hX
    sym =>
    kstep 3
    tactic =>
    have hdpos : 0 < deg P.g (withScrX st V0.w3) q := by rw [hdg]; omega
    have e0 := edgesTo_zero P.g (withScrX st V0.w3) (countTo P.g (withScrX st V0.w3) split q) q
    refine .done _ (Or.inr ⟨rfl, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      frOk_set hC.at_.fr (by decide) _, hm1⟩, hC.vlab, hC.vptn, hC.vnc, hC.vaw, hC.vw1, hC.vw2,
      hC.vst1, hC.vmk2, hC.vst2, hC.rep, ⟨hC.regs.lab, hC.regs.ptn, hC.regs.level⟩, ?_, ?_, ?_, ?_,
      hC.r14, hC.r10, hC.rbx, hC.r13, hC.r9⟩, hq, hO.hsq, hdpos, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩)
    · simp only [setF_ne _ _ (show RSF.s24 ≠ RSF.s08 by decide)]; exact hC.fr24
    · simp only [setF_ne _ _ (show RSF.s28 ≠ RSF.s08 by decide)]; exact hC.fr28
    · simp only [setF_ne _ _ (show RSF.s40 ≠ RSF.s08 by decide)]; exact hC.fr40
    · simp only [setF_ne _ _ (show RSF.s18 ≠ RSF.s08 by decide)]; exact hC.s18
    · simp only [setF_ne _ _ (show RSF.s10 ≠ RSF.s08 by decide)]; exact hO.s10
    · simp only [S08L, setF_self, toBytes4_lo32]
      show Int.toBytes 4 (BitVec.ofNat 32 s.regs.r11.toBitVec.toNat).toInt = _
      rw [BitVec.ofNat_toNat, hC.regs.level]
    · show _ = BitVec.ofNat 64 (cE P st V0.w3 split q 0).2.2.size
      rw [cE, e0]; exact hO.r8
    · show CR P V0 V (cE P st V0.w3 split q 0)
      rw [cE, e0]; exact hO.crel
    · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
        ofInt_disp_zero, BitVec.add_zero, e68, ev, Nat.add_zero,
        show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      rw [BitVec.mul_comm]
    · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
        ofInt_disp_zero, BitVec.add_zero, e68, ev, ofNat_toNat_shr0', BitVec.and_self,
        show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, hdg]
      rw [BitVec.mul_comm, Nat.add_comm, BitVec.ofNat_add]
      ac_rfl

end
end Track4.Sp.Fn.RefineSg
