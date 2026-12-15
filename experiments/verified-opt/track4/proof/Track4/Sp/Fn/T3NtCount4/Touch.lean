import Track4.Sp.Fn.T3NtCount4.Test

/-!
# `t3s_ntc4`: a fresh cell at copy `c` (`tI c` .. `jmp .Ln_h{c}`), for every `c < 16`

`fm_step`: `MARK1(k)`, `HITCELL[r8++] = k` (`tI c` → `zI c`); `fl_step`: one clearing step at
`zI c`, back to `zI c` or to `.Ln_h{c}` (`hI c`). Fetch by `ntc_blkT`.
-/

/-- Step directive `i` of touch block `c` (`hc : c < 16` in scope). -/
set_option hygiene false in
macro "tT" i:num : tactic => `(tactic| (refine step_at (k := tI c + $i) (ntc_blkT c $i hc (by omega)) ?_;
  simp only [blkT, List.getElem_cons_zero, List.getElem_cons_succ]))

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
/-- `.Ln_t0` (46): `vmark1[k] := stamp`, `HITCELL[hitcells] := k`, `r8 += 1`, to `.Ln_z0` (51, `p = k`). -/
theorem fm_step (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r c : Nat) (hc : c < 16) (j k : Nat) (s : MachineData) (hF : Fixed t P)
    (hM : GM t P st split V0 V q r c j k s) :
    Eventually (step1 ntcProg.toExecutable) (fun m =>
      m.pc = ntcProg.toExecutable.addrOf (zI c) ∧
        GL t P st split V0 { V with mk1 := upd V.mk1 k V0.st1, w4 := upd V.w4 (cE P st V0.w3 split q r).2.2.size (k : Int) }
          q r c j k k m.data)
      ⟨s, ntcProg.toExecutable.addrOf (tI c)⟩ := by
  have hI := hM.fi
  have hC := hI.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hfr := hM.fr
  have hk := hfr.hk
  have hn1 := hF.nm.nlt
  have hmc1 : P.n ≤ (P.b .vmark1Sz).toNat := hF.mc1
  have hc4 : P.n ≤ (P.b .work4Sz).toNat := hF.c4
  have hb4 := hF.b4
  have hbm1 := hF.bm1
  have hcr := hI.crel
  have hst := hC.rep.marks.st1
  have hst1 : V.st1 = V0.st1 := hC.vst1
  have htsz : (cE P st V0.w3 split q r).2.2.size < (P.b .work4Sz).toNat := by
    have h1 := hfr.tsz
    have h2 : (cE P st V0.w3 split q r).2.2.size = (edgesTo (Graph.ofGraph P.G) (withScrX st V0.w3)
      (countTo (Graph.ofGraph P.G) (withScrX st V0.w3) split q) q r).2.2.size := rfl
    omega
  obtain ⟨F18, h18⟩ := fr_load hm .s18
  have e18 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s18.width (V.fr .s18))) = P.p4 := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s18))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.s18]
  obtain ⟨Fm, hml⟩ := mk1_load hm (show k < (P.b .vmark1Sz).toNat by omega)
  tT 0
  sym =>
  kstep 0
  tactic =>
  tT 1
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hml ?_
    kaddr; simp only [cellAddr, hC.r10, hM.rcx, show BitVec.ofInt 64 ((2 : Nat) : Int) = 2#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = cellAddr 2 P.pm1 k := by
    rw [← hA]; kaddr; simp only [cellAddr, hC.r10, hM.rcx, show BitVec.ofInt 64 ((2 : Nat) : Int) = 2#64 from rfl]
    bv_omega
  subst eA
  have e9 : (BitVec.ofNat 16 s.regs.r9.toNat).toInt = V0.st1 := by
    show (BitVec.ofNat 16 s.regs.r9.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hC.r9]; exact toInt_ofInt16_small (by omega) (by omega)
  rw [e9] at hX
  have hm1 : dm1 =⋆ Body P { V with mk1 := upd V.mk1 k V0.st1 } := by
    rw [← hX]; exact mk1_store hm (show k < (P.b .vmark1Sz).toNat by omega) _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store hml (Int.toBytes_length _ _) _
  clear hX
  obtain ⟨F18', h18'⟩ := fr_load hm1 .s18
  obtain ⟨F4, h4⟩ := w4_load hm1 (i := (cE P st V0.w3 split q r).2.2.size) htsz
  tT 2
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq h18' ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e18]
  tT 3
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq h4 ?_
    kaddr; simp only [cellAddr, hI.r8, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    generalize (cE P st V0.w3 split q r).2.2.size = T at htsz ⊢
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = cellAddr 4 P.p4 (cE P st V0.w3 split q r).2.2.size := by
    rw [← hA]; kaddr; simp only [cellAddr, hI.r8, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    generalize (cE P st V0.w3 split q r).2.2.size = T at htsz ⊢
    bv_omega
  subst eA
  have ec : (BitVec.ofNat 32 s.regs.rcx.toNat).toInt = (k : Int) := by
    show (BitVec.ofNat 32 s.regs.rcx.toBitVec.toNat).toInt = _
    rw [hM.rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), toInt_ofNat32 (by omega)]
  rw [ec] at hX
  have hm2 : dm2 =⋆ Body P { V with mk1 := upd V.mk1 k V0.st1, w4 := upd V.w4 (cE P st V0.w3 split q r).2.2.size (k : Int) } := by
    rw [← hX]; exact w4_store hm1 htsz _
  have hab2 : Track4.Absent sparseBit 512 dm2 := by
    rw [← hX]; exact hab1.store h4 (Int.toBytes_length _ _) _
  clear hX
  tT 4
  sym =>
  kstep 0
  tactic =>
  have c1 := (hcr.mark (show 0 ≤ V0.st1 by omega) hk).push k
  refine .done _ ⟨congrArg _ (by omega), ⟨NC.store hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm2 hab2 hC.at_.fr
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hI.hq, hI.hsq, hI.hr, hI.par, hI.rdi, hfr, Nat.le_refl _, Nat.le_of_lt hfr.cell.2.1, ?_, hM.rcx, hM.rax,
    ?_, hI.rdx, hI.rbp⟩⟩
  · rw [clearTo_self]; exact c1
  · simp (config := { zetaDelta := true }) only [hI.r8, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 8000000 in
/-- `.Ln_z0` (51): `HITS[lab[p]] := 0`; while `ptn[p] > level` back at `p + 1`, else (`p` the cell's
end) to `.Ln_h0` (26, `FJ` with the count state `dF`). -/
theorem fl_step (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r c : Nat) (hc : c < 16) (j k p : Nat) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level)
    (hL : GL t P st split V0 V q r c j k p s) :
    Eventually (step1 ntcProg.toExecutable) (fun m =>
      (m.pc = ntcProg.toExecutable.addrOf (zI c) ∧
        GL t P st split V0 { V with w3 := upd V.w3 st.lab[p]! 0 } q r c j k (p + 1) m.data) ∨
      (m.pc = ntcProg.toExecutable.addrOf (hI c) ∧
        GJ t P st split V0 { V with w3 := upd V.w3 st.lab[p]! 0 } q r c
          (dF P st V0.w3 split q r k) j m.data))
      ⟨s, ntcProg.toExecutable.addrOf (zI c)⟩ := by
  have hC := hL.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hfr := hL.fr
  have hn1 := hF.nm.nlt
  have hlv := hF.levlt
  have hc3 : P.n ≤ (P.b .work3Sz).toNat := hF.c3
  have hb3 := hF.b3
  have hlb := hF.labB
  have hpp := hF.nm
  have hkp := hL.hkp
  have hce : (withScrX st V0.w3).cellend[k]! < P.n := hfr.cell.2.2
  have hpe : p ≤ (withScrX st V0.w3).cellend[k]! := hL.hpe
  have hpn : p < P.n := by omega
  have hl := Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab hpn
  have hlp : V.lab p = (st.lab[p]! : Int) := by rw [hC.vlab]; exact hC.rep.lab p hpn
  have hpt : V.ptn p = (st.ptn[p]! : Int) := by rw [hC.vptn]; exact hC.rep.ptn p hpn
  have hps := hC.rep.ptnSmall p hpn
  obtain ⟨Fl, hlab⟩ := lab_load hm hpn
  have elb : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab p)))) =
      BitVec.ofNat 64 st.lab[p]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hlp, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  obtain ⟨F3, h3⟩ := w3_load hm (show st.lab[p]! < (P.b .work3Sz).toNat by omega)
  tT 5
  sym =>
  kstep 0
  tactic =>
  tT 6
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hlab ?_
    kaddr; simp only [cellAddr, hC.regs.lab, hL.rcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, elb]
  tT 7
  sym =>
  kstep 0
  tactic =>
  tT 8
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq h3 ?_
    kaddr; simp only [cellAddr, hC.rbx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = cellAddr 4 P.p3 st.lab[p]! := by
    rw [← hA]; kaddr; simp only [cellAddr, hC.rbx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  subst eA
  rename_i va sa
  have hva : va = BitVec.ofNat 64 (p + 1) := by
    simp (config := { zetaDelta := true }) only [va, hL.rcx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  clear_value va sa
  subst hva
  rw [show (0#32).toInt = 0 from rfl] at hX
  have hm1 : dm1 =⋆ Body P { V with w3 := upd V.w3 st.lab[p]! 0 } := by
    rw [← hX]; exact w3_store hm (show st.lab[p]! < (P.b .work3Sz).toNat by omega) _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store h3 (Int.toBytes_length _ _) _
  clear hX
  obtain ⟨Fp, hpl⟩ := ptn_load hm1 hpn
  tT 9
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hpl ?_
    kaddr; simp only [cellAddr, hC.regs.ptn, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt (-4)) = BitVec.ofInt 64 (-4) from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofNat_toNat_bv, ofInt_ofBytes_toBytes 32 4 rfl, hpt, pk_ofInt32_nat,
    pk_lo32, hC.regs.level]
  have hfl := pk_sub_flags st.ptn[p]! P.level hps hlv
  rw [hfl.1, hfl.2.1, hfl.2.2]
  have hcell := hfr.cell.1
  have hint := hcell.2.2.1
  have hlast := hcell.2.2.2
  have hk1 : k < (withScrX st V0.w3).cellend[k]! := hfr.cell.2.1
  rw [show k + ((withScrX st V0.w3).cellend[k]! + 1 - k) - 1 = (withScrX st V0.w3).cellend[k]! by omega] at hlast
  have hlp' : (withScrX st V0.w3).lab[p]! < P.n := hl
  tT 10
  sym =>
  kstep 0
  tactic =>
  by_cases hgt : P.level < st.ptn[p]!
  · simp only [decide_eq_false (Nat.ne_of_gt hgt), decide_eq_false (Nat.not_lt_of_gt hgt),
      Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte]
    have hpc : p < (withScrX st V0.w3).cellend[k]! := by
      rcases Nat.lt_or_ge p (withScrX st V0.w3).cellend[k]! with h | h
      · exact h
      · exfalso
        have e : p = (withScrX st V0.w3).cellend[k]! := by omega
        have : st.ptn[(withScrX st V0.w3).cellend[k]!]! ≤ P.level := hlast
        rw [← e] at this; omega
    rw [ntc_lblZ c hc]
    exact .done _ (Or.inl ⟨rfl, ⟨NC.store hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm1 hab1 hC.at_.fr
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hL.hq, hL.hsq, hL.hr, hL.par, hL.rdi, hfr, by omega,
      (show p + 1 ≤ (withScrX st V0.w3).cellend[k]! by omega), CRel.clr hkp hL.crel hlp', rfl,
      hL.rax, hL.r8, hL.rdx, hL.rbp⟩⟩)
  · have hpc : p = (withScrX st V0.w3).cellend[k]! := by
      rcases Nat.lt_or_ge p (withScrX st V0.w3).cellend[k]! with h | h
      · exfalso
        have := hint p hkp (show p + 1 < k + ((withScrX st V0.w3).cellend[k]! + 1 - k) by omega); omega
      · omega
    have e1 : (!decide (st.ptn[p]! = P.level) && decide (st.ptn[p]! < P.level) == false) = false := by
      rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hgt) with h | h
      · simp [h, Nat.ne_of_lt h]
      · simp [h]
    simp only [e1, Bool.false_eq_true, ↓reduceIte]
    tT 11
    sym =>
    kstep 0
    tactic =>
    have hcr2 := CRel.clr hkp hL.crel hlp'
    rw [show p + 1 = (withScrX st V0.w3).cellend[k]! + 1 by omega] at hcr2
    have hjs : j < (dF P st V0.w3 split q r k).2.1.size := by
      show j < (clearTo _ _ _ _).size
      rw [clearTo_size, ← clearTo_size (withScrX st V0.w3).lab _ k p, hL.crel.hsz]; exact hfr.hj
    have hsm : (dF P st V0.w3 split q r k).2.1[j]! + 1 < 2 ^ 31 := by
      have h := hfr.small
      rw [fresh_edge hfr] at h
      simp only at h
      rw [Array.getElem!_set!_self _ _ _ hjs] at h
      exact h
    rw [ntc_lblH c hc]
    refine .done _ (Or.inr ⟨rfl, ⟨NC.store hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm1 hab1
        hC.at_.fr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hL.hq, hL.hsq, hL.hr, hL.par, hL.rdi, ?_, hcr2, hfr.hj, fresh_edge hfr, hsm, hL.rax, hL.rdx, hL.rbp⟩⟩)
    rw [hL.r8]; simp only [dF, Array.size_push]

end
end Track4.Sp.Fn.T3NtCount4
