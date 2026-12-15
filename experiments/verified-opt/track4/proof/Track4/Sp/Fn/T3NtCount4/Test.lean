import Track4.Sp.Fn.T3NtCount4.State

/-!
# `t3s_ntc4`: one neighbour's test at copy `c` (`sI c` .. `hI c`), for every `c < 16`

`fi_a`: from `GI q r c`, `j = e[v[lab q] + r]`, `k = CELLSTART[j]`: the sentinel goes on to
the next copy's label (`sI (c + 1)`, `GS q r c`), a marked cell to `.Ln_h{c}` (`hI c`, `GJ`), a
fresh cell to `.Ln_t{c}` (`tI c`, `GM`). Proved once for all `c` (fetch by `ntc_blkS`).
-/

/-- Step directive `i` of test copy `c` (`hc : c < 16` in scope). -/
set_option hygiene false in
macro "nS" i:num : tactic => `(tactic| (refine step_at (k := sI c + $i) (ntc_blkS c $i hc (by omega)) ?_;
  simp only [blkS, List.getElem_cons_zero, List.getElem_cons_succ]))

namespace Track4.Sp.Fn.T3NtCount4
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.RefineSg
open Track4.Sp.Fn.T3NtCount (off dg rdxA rbpA FH FN)

section
variable [WellFormedLayout ntcProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem fi_a (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r c : Nat) (hc : c < 16) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level)
    (hI : GI t P st split V0 V q r c s) (hci : CInv P.G (sX P st V0.w3) split q (r + 1)) :
    Eventually (step1 ntcProg.toExecutable) (fun m =>
      (m.pc = ntcProg.toExecutable.addrOf (sI (c + 1)) ∧
        GS t P st split V0 V q r c m.data) ∨
      (m.pc = ntcProg.toExecutable.addrOf (hI c) ∧
        ∃ j, GJ t P st split V0 V q r c (cE P st V0.w3 split q r) j m.data) ∨
      (m.pc = ntcProg.toExecutable.addrOf (tI c) ∧
        ∃ j k, GM t P st split V0 V q r c j k m.data))
      ⟨s, ntcProg.toExecutable.addrOf (sI c)⟩ := by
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
  have ek : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w1 j)))) =
      BitVec.ofNat 64 k := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hw1, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  have hrow : off P st q + r < 2 ^ 40 := by have := hsb.ndeLt; show P.G.offsets[st.lab[q]!]! + r < 2 ^ 40; omega
  have hrdx : s.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * c) =
      P.L.e + 4#64 * BitVec.ofNat 64 (P.G.offsets[st.lab[q]!]! + r) := by
    rw [hI.rdx]; exact rdxA_addr16 P st q r c hc hrow
  nS 0
  sym =>
  kstep 0
  tactic =>
  nS 1
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hel ?_
    kaddr; simp only [cellAddr, Track4.Unroll.disp_ofNat]
    rw [hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ej]
  nS 2
  sym =>
  kstep 0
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
  have e32k : BitVec.ofNat 32 (BitVec.ofNat 64 k).toNat = BitVec.ofNat 32 k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  nS 3
  sym =>
  kstep 0
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (P.n = k) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, h13, hC.r13, ofNat_toNat_bv, e32k]
    exact (pk_sub_flags P.n k (by omega) (by omega)).2.2
  nS 4
  sym =>
  kstep 0
  tactic =>
  by_cases hkn : k = P.n
  · simp only [hcnd, decide_eq_true hkn.symm, ↓reduceIte]
    clear hcnd hsf
    have hce : cE P st V0.w3 split q (r + 1) = cE P st V0.w3 split q r := by
      simp only [cE]; rw [edgesTo_succ]
      show countEdge _ _ ((Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[q]!]! + r)) = _
      rw [hjj]; exact countEdge_sent _ _ (by rw [hkk', hkn])
    have hr := hI.hr
    have hpar := hI.par
    rw [ntc_lblS (c + 1) (by omega)]
    refine .done _ (Or.inl ⟨rfl, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hq, hI.hsq, hr, hpar, hI.rdi, by rw [hce]; exact hI.r8, by rw [hce]; exact hI.crel,
      hI.rdx, hI.rbp⟩⟩)
  · simp only [hcnd, decide_eq_false (Ne.symm hkn), Bool.false_eq_true, ↓reduceIte]
    clear hcnd hsf
    have hkl : k < P.n := by omega
    obtain ⟨Fm, hml⟩ := mk1_load hm (show k < (P.b .vmark1Sz).toNat by omega)
    have hmb := hcr.mkb k (show k < (P.b .vmark1Sz).toNat by omega)
    nS 5
    sym =>
    kstep 0
    case h_mem => tactic =>
      refine at_eq hml ?_
      kaddr; simp only [cellAddr, hC.r10, show BitVec.ofInt 64 ((2 : Nat) : Int) = 2#64 from rfl]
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
    nS 6
    sym =>
    kstep 0
    tactic =>
    have hmk := hcr.marks k hkl
    have hsm := hci.2 j hj
    by_cases hmk1 : V.mk1 k = V0.st1
    · simp only [hcnd, decide_eq_true hmk1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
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
      refine .done _ (Or.inr (Or.inl ⟨congrArg _ (by omega), j, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        hq, hI.hsq, hI.hr, hI.par, hI.rdi, hI.r8, hI.crel, hj, hce, hsm', rfl, hI.rdx, hI.rbp⟩⟩))
    · simp only [hcnd, decide_eq_false hmk1, Bool.not_false, ↓reduceIte]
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
      rw [ntc_lblT c hc]
      refine .done _ (Or.inr (Or.inr ⟨rfl, j, k, ⟨⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        hq, hI.hsq, hI.hr, hI.par, hI.rdi, hI.r8, hI.crel, hI.rdx, hI.rbp⟩,
        ⟨hj, hjj.symm, hkl, hkk', hc, hfr, ?_, hsm⟩, rfl, rfl⟩⟩))
      have : (cE P st V0.w3 split q (r + 1)).2.2.size ≤ P.n := htl
      rw [hce, Array.size_push] at this; exact this

end
end Track4.Sp.Fn.T3NtCount4
