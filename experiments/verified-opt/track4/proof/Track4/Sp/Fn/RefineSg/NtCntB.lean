import Track4.Sp.Fn.RefineSg.NtCntS
import Track4.Sp.Fn.RefineSg.NtCntA

/-!
# `refine_sg`'s nontrivial pass, part 1b: one neighbour's test (478-487)

`ih_a`: from `IH q r`, `j = e[v[lab q] + r]`, `k = CELLSTART[j]`: the sentinel goes on to 474
(`IK`), a marked cell to 472 (`IJ`, `HITS[j]++` next), a fresh cell to 488 (`IM`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.IO (rip_addr)

/-- The 16-bit compare of a mark with the stamp. -/
theorem nt_eq16 {x y : Int} (h0 : 0 ≤ x) (h1 : x ≤ y) (h2 : y ≤ 32000) :
    ((BitVec.ofInt 16 x - BitVec.ofInt 16 y) == BitVec.zero 16) = decide (x = y) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_trans h0 h1)
  rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false (by omega), beq_eq_false_iff_ne]
    intro e
    have e3 := congrArg BitVec.toNat e
    rw [show BitVec.zero 16 = 0#16 from rfl] at e3
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at e3
    omega

theorem nt_sx {k : Nat} (hk : k < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat).toNat) =
      BitVec.ofNat 64 k := by
  have e : (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat).toNat = k := by
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega
  rw [e]; exact pk_sext hk

theorem nt_sx2 {k : Nat} (hk : k < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofNat 32 (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat) = BitVec.ofNat 64 k := by
  have e : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [e]; exact pk_sext hk

theorem nt_scale (a : BitVec 64) {x : Nat} (c : Nat) (h : x < 2 ^ 32) :
    a + BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 x).toNat).toInt * ((c : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = a + BitVec.ofNat 64 (c * x) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, toInt_ofNat64 (by omega),
    show (Int64.toInt 0) = 0 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    show ((x : Int) * ((c : Nat) : Int)) = ((c * x : Nat) : Int) by rw [Int.natCast_mul, Int.mul_comm],
    BitVec.ofInt_natCast]

/-- The neighbour index `v[lab q] + r` is an edge, and `j` a vertex. -/
theorem nbr_bounds {P : RP} {st : RefineSt P.n} {V0w : Nat → Int} (hv : st.Valid P.level) {q r : Nat} (hq : q < P.n)
    (hr : r < deg P.g (sX P st V0w) q) :
    P.G.offsets[st.lab[q]!]! + r < P.G.neighbors.size ∧ nbr P st q r < P.n := by
  obtain ⟨hl, hrow⟩ := row_bounds hv hq
  have hd : deg P.g (sX P st V0w) q = (Graph.ofGraph P.G).degree st.lab[q]! := rfl
  refine ⟨by omega, ?_⟩
  have hlo := P.G.offset_mono (i := st.lab[q]!) (j := st.lab[q]! + 1) (by omega) (by omega)
  exact Graph.neighbor_lt P.G ⟨st.lab[q]!, hl⟩ (by
    simp only [deg, sX, withScrX] at hr; simp only [Graph.ofGraph] at hr ⊢; omega)

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
theorem ih_a (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r : Nat) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level)
    (hI : IH t P st split V0 V q r s) (hci : CInv P.G (sX P st V0.w3) split q (r + 1)) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 474 1555) ∧
        IK t P st split V0 V q r m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 472 1555) ∧
        ∃ j, IJ t P st split V0 V q r (cE P st V0.w3 split q r) j m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 488 1555) ∧
        ∃ j k, IM t P st split V0 V q r j k m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 478⟩ := by
  have hC := hI.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hq := hI.hq
  have hn1 := hF.nm.nlt
  have hsb := sg_bounds hm
  have hnd := hsb.ndeLt
  have heb := hsb.eLt
  obtain ⟨hei, hj⟩ := nbr_bounds hv hq hI.hr
  have hc1 := hF.c1
  have hmc1 := hF.mc1
  have hb1 := hF.b1
  have hbm1 := hF.bm1
  generalize hjj : nbr P st q r = j at hj
  have hkn := hv.index.vertex_le hv.size hv.closed hv.lab hj
  generalize hkk : st.cellstart[j]! = k at hkn
  have hw1 : V.w1 j = (k : Int) := by rw [hC.vw1, hC.rep.starts j hj, hkk]
  obtain ⟨Fe, hel⟩ := sge_ld hm hei
  obtain ⟨F1, hl1⟩ := w1_load hm (show j < P.c1 by omega)
  have ej : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      ((Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[q]!]! + r) : Int)))) = BitVec.ofNat 64 j := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    rw [show (Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[q]!]! + r) = j from hjj]
    exact Track4.signExtend_ofNat32' (by omega)
  have ek : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w1 j))) = BitVec.ofNat 32 k := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hw1, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hel ?_
    kaddr; simp only [cellAddr, hI.rdx]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ej]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl1 ?_
    kaddr; simp only [cellAddr, hC.r14, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ek]
  have h13 : BitVec.ofNat 32 s.regs.r13.toNat = BitVec.ofNat 32 P.n := by
    show BitVec.ofNat 32 s.regs.r13.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hC.r13
  have hkk' : (sX P st V0.w3).cellstart[j]! = k := hkk
  have hcr := hI.crel
  have hst := hC.rep.marks.st1
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (P.n = k) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264, h13, hC.r13, ofNat_toNat_bv]
    exact (pk_sub_flags P.n k (by omega) (by omega)).2.2
  sym =>
  kstep 1
  tactic =>
  by_cases hkn : k = P.n
  · simp only [hcnd, decide_eq_true hkn.symm, ↓reduceIte]
    clear hcnd hsf
    have hce : cE P st V0.w3 split q (r + 1) = cE P st V0.w3 split q r := by
      simp only [cE]; rw [edgesTo_succ]
      show countEdge _ _ ((Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[q]!]! + r)) = _
      rw [hjj]; exact countEdge_sent _ _ (by rw [hkk', hkn])
    refine .done _ (Or.inl ⟨rfl, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hq, hI.hsq, hI.hr, hI.s10, hI.s08, by rw [hce]; exact hI.r8, by rw [hce]; exact hI.crel,
      hI.rdx, hI.rbp⟩⟩)
  · simp only [hcnd, decide_eq_false (Ne.symm hkn), Bool.false_eq_true, ↓reduceIte]
    clear hcnd hsf
    have hkl : k < P.n := by omega
    obtain ⟨Fm, hml⟩ := mk1_load hm (show k < (P.b .vmark1Sz).toNat by omega)
    have hmb := hcr.mkb k (show k < (P.b .vmark1Sz).toNat by omega)
    sym =>
    kstep 2
    kstep 1
    case h_mem => tactic =>
      refine at_eq hml ?_
      kaddr; simp only [cellAddr, hC.r10, Track4.Fn.RefineP.pk_sw3264,
        show BitVec.ofInt 64 ((2 : Nat) : Int) = 2#64 from rfl]
      rw [nt_sx2 (show k < 2147483648 by omega)]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    have h9 : BitVec.ofNat 16 s.regs.r9.toNat = BitVec.ofInt 16 V0.st1 := by
      show BitVec.ofNat 16 s.regs.r9.toBitVec.toNat = _
      rw [BitVec.ofNat_toNat]; exact hC.r9
    refine gen_status _ _ fun sf hsf => ?_
    simp only at hsf ⊢
    have hcnd : sf.zf = decide (V.mk1 k = V0.st1) := by
      rw [← hsf]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, h9, ofNat_toNat_bv, ofInt_ofBytes_toBytes 16 2 rfl]
      exact nt_eq16 hmb.1 hmb.2 (by rw [← hC.vst1] at hst ⊢; exact hst.2)
    sym =>
    kstep 1
    tactic =>
    have hmk := hcr.marks k hkl
    have hsm := hci.2 j hj
    by_cases hmk1 : V.mk1 k = V0.st1
    · simp only [hcnd, decide_eq_true hmk1, ↓reduceIte]
      clear hcnd hsf
      have hce : cE P st V0.w3 split q (r + 1) = ((cE P st V0.w3 split q r).1,
          (cE P st V0.w3 split q r).2.1.set! j ((cE P st V0.w3 split q r).2.1[j]! + 1),
          (cE P st V0.w3 split q r).2.2) := by
        simp only [cE]; rw [edgesTo_succ]
        show countEdge _ _ ((Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[q]!]! + r)) = _
        rw [hjj]; exact countEdge_rep _ _ (by rw [hkk']; omega) (by rw [hkk']; exact hmk.mp hmk1)
      have hsm' : (cE P st V0.w3 split q r).2.1[j]! + 1 < 2 ^ 31 := by
        have := hsm
        rw [show edgesTo (Graph.ofGraph P.G) (sX P st V0.w3)
          (countTo (Graph.ofGraph P.G) (sX P st V0.w3) split q) q (r + 1) =
          cE P st V0.w3 split q (r + 1) from rfl, hce] at this
        rw [Array.getElem!_set!_self _ _ _ (by rw [hcr.hsz]; exact hj)] at this
        exact this
      refine .done _ (Or.inr (Or.inl ⟨rfl, j, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        hq, hI.hsq, hI.hr, hI.s10, hI.s08, hI.r8, hI.crel, hj, hce, hsm', ?_, hI.rdx, hI.rbp⟩⟩))
      show 0#64 + _ + _ = _
      rw [nt_scale _ 4 (by omega), BitVec.zero_add]
    · simp only [hcnd, decide_eq_false hmk1, Bool.false_eq_true, ↓reduceIte]
      clear hcnd hsf
      have hfr : ¬ (cE P st V0.w3 split q r).1[k]! = (sX P st V0.w3).stamp + 1 :=
        fun h => hmk1 (hmk.mpr h)
      have hce : (cE P st V0.w3 split q (r + 1)).2.2 = (cE P st V0.w3 split q r).2.2.push k := by
        simp only [cE]; rw [edgesTo_succ]
        show (countEdge _ _ ((Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[q]!]! + r))).2.2 = _
        rw [hjj, countEdge_fresh _ _ (by rw [hkk']; omega) (by rw [hkk']; exact hfr), hkk']
      have htl := touched_le' hci.1
      have hc := hv.index.vertex_cell hv.size hv.closed hv.lab hj (by rw [hkk]; omega)
      dsimp only at hc
      rw [hkk] at hc
      refine .done _ (Or.inr (Or.inr ⟨rfl, j, k, ⟨⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        hq, hI.hsq, hI.hr, hI.s10, hI.s08, hI.r8, hI.crel, hI.rdx, hI.rbp⟩,
        ⟨hj, hjj.symm, hkl, hkk', hc, hfr, ?_, hsm⟩, ?_, ?_, ?_, ?_⟩⟩))
      · have : (cE P st V0.w3 split q (r + 1)).2.2.size ≤ P.n := htl
        rw [hce, Array.size_push] at this; exact this
      · show 0#64 + _ + _ = _
        rw [nt_scale _ 4 (by omega), BitVec.zero_add]
      · simp (config := { zetaDelta := true }) only [Track4.Fn.RefineP.pk_sw3264]
        exact nt_sx (by omega)
      · simp (config := { zetaDelta := true }) only [Track4.Fn.RefineP.pk_sw3264]
      · simp (config := { zetaDelta := true }) only [cellAddr, hC.r10, Track4.Fn.RefineP.pk_sw3264,
          nt_sx (show k < 2147483648 by omega)]
        exact nt_scale _ 2 (by omega)


end
end Track4.Sp.Fn.RefineSg
