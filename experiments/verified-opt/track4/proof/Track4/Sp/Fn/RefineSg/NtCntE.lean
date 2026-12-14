import Track4.Sp.Fn.RefineSg.NtCntD

/-!
# `refine_sg`'s nontrivial pass, part 1e: the first-touch clearing loop (494-502)

`cl_step`: from `CL p` (494), `HITS[lab[p]] := 0`; while `ptn[p] > level` back to 494 at `p + 1`,
else (`p` = the cell's end) `0x08 := r11d`, `r8 = hitcells + 1`, to `HITS[j]++` (472, `IJ`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.IO (rip_addr)

/-- The count state after `j`'s fresh cell `k` is marked, pushed and cleared. -/
abbrev dF (P : RP) (st : RefineSt P.n) (W : Nat → Int) (split q r k : Nat) : CS :=
  ((cE P st W split q r).1.set! k ((sX P st W).stamp + 1),
    clearTo (sX P st W).lab (cE P st W split q r).2.1 k ((sX P st W).cellend[k]! + 1),
    (cE P st W split q r).2.2.push k)

theorem fresh_edge {P : RP} {st : RefineSt P.n} {W : Nat → Int} {split q r j k : Nat}
    (hfr : Fr P st W split q r j k) :
    cE P st W split q (r + 1) = ((dF P st W split q r k).1,
      (dF P st W split q r k).2.1.set! j ((dF P st W split q r k).2.1[j]! + 1),
      (dF P st W split q r k).2.2) := by
  simp only [cE]; rw [edgesTo_succ]
  show countEdge _ _ ((Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[q]!]! + r)) = _
  rw [show (Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[q]!]! + r) = j from hfr.ej.symm,
    countEdge_fresh _ _ (by rw [hfr.hkj]; exact Nat.ne_of_lt hfr.hk) (by rw [hfr.hkj]; exact hfr.fresh),
    hfr.hkj]

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
theorem cl_step (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r j k p : Nat) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level)
    (hL : CL t P st split V0 V q r j k p s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 494 1555) ∧
        CL t P st split V0 { V with w3 := upd V.w3 st.lab[p]! 0 } q r j k (p + 1) m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 472 1555) ∧ ∃ x,
        IJ t P st split V0 { V with w3 := upd V.w3 st.lab[p]! 0, fr := setF V.fr .s08 x } q r
          (dF P st V0.w3 split q r k) j m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 494⟩ := by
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
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hlab ?_
    kaddr; simp only [cellAddr, hC.regs.lab, hL.rax, Int.natCast_one,
      show BitVec.ofInt 64 (1 : Int) = 1#64 from rfl, BitVec.mul_one]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, elb]
  sym =>
  kstep 2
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
  have hva : va = BitVec.ofNat 64 (4 * (p + 1)) := by
    simp (config := { zetaDelta := true }) only [va, hL.rax]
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
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hpl ?_
    kaddr; simp only [cellAddr, hC.regs.ptn, show BitVec.ofInt 64 (1 : Int) = 1#64 from rfl,
      Int.natCast_one, BitVec.mul_one, show BitVec.ofInt 64 (Int64.toInt (-4)) = BitVec.ofInt 64 (-4) from rfl]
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
  sym =>
  kstep 1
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
    exact .done _ (Or.inl ⟨rfl, ⟨NC.store hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm1 hab1 hC.at_.fr
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hL.hq, hL.hsq, hL.hr, hL.s10, hL.s08, hfr, by omega,
      (show p + 1 ≤ (withScrX st V0.w3).cellend[k]! by omega), CRel.clr hkp hL.crel hlp', rfl,
      hL.rsi, hL.rdi, hL.rdx, hL.rbp⟩⟩)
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
    obtain ⟨F8, h8⟩ := fr_load4 hm1 .s08 rfl
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h8 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm2
    obtain ⟨hm2, hab2⟩ := bfr_st4 hm1 hab1 .s08 rfl hX
      (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl)
    clear hX
    generalize hxv : lo32 _ _ = xv at hm2
    sym =>
    kstep 2
    tactic =>
    have hcr2 := CRel.clr hkp hL.crel hlp'
    rw [show p + 1 = (withScrX st V0.w3).cellend[k]! + 1 by omega] at hcr2
    have hsz : (cE P st V0.w3 split q r).2.2.size + 1 < 2147483648 := by
      have := hfr.tsz; omega
    have hjs : j < (dF P st V0.w3 split q r k).2.1.size := by
      show j < (clearTo _ _ _ _).size
      rw [clearTo_size, ← clearTo_size (withScrX st V0.w3).lab _ k p, hL.crel.hsz]; exact hfr.hj
    have hsm : (dF P st V0.w3 split q r k).2.1[j]! + 1 < 2 ^ 31 := by
      have h := hfr.small
      rw [fresh_edge hfr] at h
      simp only at h
      rw [Array.getElem!_set!_self _ _ _ hjs] at h
      exact h
    refine .done _ (Or.inr ⟨rfl, xv, ⟨NC.store hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm2 hab2
        (frOk_set hC.at_.fr (by decide) _) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (setF_ne _ xv (show RSF.s24 ≠ RSF.s08 by decide)) (setF_ne _ xv (show RSF.s28 ≠ RSF.s08 by decide))
        (setF_ne _ xv (show RSF.s40 ≠ RSF.s08 by decide)) (setF_ne _ xv (show RSF.s18 ≠ RSF.s08 by decide)),
      hL.hq, hL.hsq, hL.hr, ?_, ?_, ?_, hcr2, hfr.hj, fresh_edge hfr, hsm, hL.rsi, hL.rdx, hL.rbp⟩⟩)
    · show BitVec.ofInt 64 (setF V.fr .s08 xv .s10) = _
      rw [setF_ne _ xv (show RSF.s10 ≠ RSF.s08 by decide)]; exact hL.s10
    · simp only [S08L, setF_self, ← hxv, toBytes4_lo32]
      show Int.toBytes 4 (BitVec.ofNat 32 s.regs.r11.toBitVec.toNat).toInt = _
      rw [BitVec.ofNat_toNat, hC.regs.level]
    · show BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rdi.toNat) = _
      rw [pk_lo32, hL.rdi, pk_sext hsz]
      simp only [Array.size_push]

end
end Track4.Sp.Fn.RefineSg
