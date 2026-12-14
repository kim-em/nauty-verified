import Track4.Sp.Fn.T3NtCount.State

/-!
# `t3s_ntcount`: the loop tails (37-40, 41-44)

`fs_step`: from `FS q r` (37), `rdx += 8`; at the row's end to `.Ln_next` (41, `FN q`), else to
half `0` of neighbour `r + 1` (19). `fn_step`: from `FN q` (41), `rdi += 4`; `ptn[q] > level`:
the next position (2, `FH (q + 1)`); else the splitter cell is done and the run is at the trap
(45, `OX`: the arrays hold `countPhase`).
-/

namespace Track4.Sp.Fn.T3NtCount
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.RefineSg

section
variable [WellFormedLayout ntProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem fs_step (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r : Nat) (s : MachineData) (hv : st.Valid P.level) (hS : FS t P st split V0 V q r s) :
    Eventually (step1 ntProg.toExecutable) (fun m =>
      (m.pc = ntProg.toExecutable.addrOf 19 ∧ FI t P st split V0 V q (r + 1) 0 m.data) ∨
      (m.pc = ntProg.toExecutable.addrOf 41 ∧ FN t P st split V0 V q m.data))
      ⟨s, ntProg.toExecutable.addrOf 37⟩ := by
  have hC := hS.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hsb := sg_bounds hm
  have hnd := hsb.ndeLt
  obtain ⟨hl, hrow⟩ := row_bounds hv hS.hq
  have hr : r < deg (Graph.ofGraph P.G) (withScrX st V0.w3) q := hS.hr
  have hpar : (deg (Graph.ofGraph P.G) (withScrX st V0.w3) q - r + 1) % 2 = 0 := hS.par
  have hdg : dg P st V0.w3 q = (Graph.ofGraph P.G).degree st.lab[q]! := rfl
  have hdg' : deg (Graph.ofGraph P.G) (withScrX st V0.w3) q = (Graph.ofGraph P.G).degree st.lab[q]! := rfl
  have hrow' : P.G.offsets[st.lab[q]!]! + dg P st V0.w3 q ≤ P.G.neighbors.size := hrow
  have hb : P.G.offsets[st.lab[q]!]! + dg P st V0.w3 q < 2 ^ 40 := by omega
  have hrdx : 8#64 + rdxA P st q r 1 = rdxA P st q (r + 1) 0 := rdxA_add8 P st q r (by show P.G.offsets[st.lab[q]!]! + r < 2 ^ 40; omega)
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (r + 1 = deg (Graph.ofGraph P.G) (withScrX st V0.w3) q) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [hS.rdx, hS.rbp, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, hrdx, rbpA, rdxA, off]
    rw [show P.G.offsets[st.lab[q]!]! + (r + 1) = (P.G.offsets[st.lab[q]!]! + r) + 1 by omega,
      fs_zf _ (Nat.add_lt_add_left hr _) hb]
    simp only [decide_eq_decide]; exact ⟨fun h => by omega, fun h => by omega⟩
  sym =>
  kstep 1
  tactic =>
  by_cases hre : r + 1 = deg (Graph.ofGraph P.G) (withScrX st V0.w3) q
  · simp only [hcnd, decide_eq_true hre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    clear hcnd hsf
    have ec : countTo P.g (withScrX st V0.w3) split (q + 1) = cE P st V0.w3 split q (r + 1) := by
      rw [countTo_succ _ _ hS.hsq, hre, cE, edgesTo_deg]
    exact .done _ (Or.inr ⟨rfl, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hS.hq, hS.hsq, hS.rdi, by rw [ec]; exact hS.r8, by rw [ec]; exact hS.crel⟩⟩)
  · simp only [hcnd, decide_eq_false hre, Bool.not_false, ↓reduceIte]
    clear hcnd hsf
    exact .done _ (Or.inl ⟨rfl, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hS.hq, hS.hsq, (show r + 1 < deg (Graph.ofGraph P.G) (withScrX st V0.w3) q by omega),
      (show (deg (Graph.ofGraph P.G) (withScrX st V0.w3) q - (r + 1) + 0) % 2 = 0 by omega),
      hS.rdi, hS.r8, hS.crel, by
        simp (config := { zetaDelta := true }) only [hS.rdx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl, hrdx], hS.rbp⟩⟩)

set_option maxHeartbeats 8000000 in
theorem fn_step (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q : Nat) (s : MachineData) (hF : Fixed t P)
    (hcell : Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split))
    (hqe : q ≤ (withScrX st V0.w3).cellend[split]!) (hce : (withScrX st V0.w3).cellend[split]! < P.n)
    (hN : FN t P st split V0 V q s) :
    Eventually (step1 ntProg.toExecutable) (fun m =>
      (m.pc = ntProg.toExecutable.addrOf 2 ∧
        q + 1 ≤ (withScrX st V0.w3).cellend[split]! ∧ FH t P st split V0 V (q + 1) m.data) ∨
      (m.pc = ntProg.toExecutable.addrOf 45 ∧ OX t P st split V0 V m.data))
      ⟨s, ntProg.toExecutable.addrOf 41⟩ := by
  have hC := hN.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hlv := hF.levlt
  have hq := hN.hq
  have hsq := hN.hsq
  have hpt : V.ptn q = (st.ptn[q]! : Int) := by rw [hC.vptn]; exact hC.rep.ptn q hq
  have hps := hC.rep.ptnSmall q hq
  have hint := hcell.2.2.1
  have hlast := hcell.2.2.2
  rw [show split + ((withScrX st V0.w3).cellend[split]! + 1 - split) - 1 =
    (withScrX st V0.w3).cellend[split]! by omega] at hlast
  have ev : 4#64 + s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * (q + 1)) := by
    rw [hN.rdi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨Fp, hpl⟩ := ptn_load hm hq
  sym =>
  kstep 1
  tactic =>
  rename_i vd _
  have hvd : vd = BitVec.ofNat 64 (4 * (q + 1)) := by
    simp (config := { zetaDelta := true }) only [vd, show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl]
    try simp only [ofNat_toNat_bv, BitVec.setWidth_eq, Nat.shiftRight_zero, BitVec.ofNat_toNat]
    first
      | exact ev
      | (rw [BitVec.add_comm]; exact ev)
      | (rw [hN.rdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  clear_value vd; subst hvd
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
  have hfl := pk_sub_flags st.ptn[q]! P.level hps hlv
  rw [hfl.1, hfl.2.1, hfl.2.2]
  sym =>
  kstep 1
  tactic =>
  by_cases hgt : P.level < st.ptn[q]!
  · simp only [decide_eq_false (Nat.ne_of_gt hgt), decide_eq_false (Nat.not_lt_of_gt hgt),
      Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte]
    have hqc : q < (withScrX st V0.w3).cellend[split]! := by
      rcases Nat.lt_or_ge q (withScrX st V0.w3).cellend[split]! with h | h
      · exact h
      · exfalso
        have e : q = (withScrX st V0.w3).cellend[split]! := by omega
        have : st.ptn[(withScrX st V0.w3).cellend[split]!]! ≤ P.level := hlast
        rw [← e] at this; omega
    exact .done _ (Or.inl ⟨rfl, by omega, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      by omega, by omega, rfl, hN.r8, hN.crel⟩⟩)
  · have hqc : q = (withScrX st V0.w3).cellend[split]! := by
      rcases Nat.lt_or_ge q (withScrX st V0.w3).cellend[split]! with h | h
      · exfalso
        have := hint q hsq (show q + 1 < split + ((withScrX st V0.w3).cellend[split]! + 1 - split) by omega)
        omega
      · omega
    have e1 : (!decide (st.ptn[q]! = P.level) && decide (st.ptn[q]! < P.level) == false) = false := by
      rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp hgt) with h | h
      · simp [h, Nat.ne_of_lt h]
      · simp [h]
    simp only [e1, Bool.false_eq_true, ↓reduceIte]
    have e : countTo P.g (withScrX st V0.w3) split (q + 1) = ntC P st V0.w3 split := by
      rw [hqc]; exact countTo_end _ _ _
    exact .done _ (Or.inr ⟨rfl, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      by rw [← e]; exact hN.r8, by rw [← e]; exact hN.crel⟩⟩)

end
end Track4.Sp.Fn.T3NtCount
