import Track4.Sp.Fn.RefineSg.NtCntE

/-!
# `refine_sg`'s nontrivial pass, part 1f: the count scan's outer tail (505-509)

`ot_pre`: from `OT q` (505), slot `0x10 += 4`, `cmp ptn[q], level`, to the `jg` (509, a trap in
`refineSgProg`; in the ELF it goes to the NT A2 slice): taken (`ptn[q] > level`), the next
position `OH (q + 1)`; not taken, `q` is the splitter cell's end and the scan is done (`OX`: the
arrays hold `countPhase`). The `jg` is stepped in the whole program (`NtCntW`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.IO (rip_addr)

/-- **After the count scan** (510): `r8` = the number of touched cells, the arrays hold `countPhase`. -/
structure OX (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (ntC P st V0.w3 split).2.2.size
  crel : CR P V0 V (ntC P st V0.w3 split)

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
theorem ot_pre (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q : Nat) (s : MachineData) (hF : Fixed t P)
    (hcell : Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split))
    (hqe : q ≤ (withScrX st V0.w3).cellend[split]!) (hce : (withScrX st V0.w3).cellend[split]! < P.n)
    (hT : OT t P st split V0 V q s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf 509 ∧
        (CondCode.g.interp m.data.status = true → q + 1 ≤ (withScrX st V0.w3).cellend[split]! ∧
          ∃ x, OH t P st split V0 { V with fr := setF V.fr .s10 x } (q + 1) m.data) ∧
        (CondCode.g.interp m.data.status = false →
          ∃ x, OX t P st split V0 { V with fr := setF V.fr .s10 x } m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 505⟩ := by
  have hC := hT.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlv := hF.levlt
  have hq := hT.hq
  have hsq := hT.hsq
  have hpt : V.ptn q = (st.ptn[q]! : Int) := by rw [hC.vptn]; exact hC.rep.ptn q hq
  have hps := hC.rep.ptnSmall q hq
  have hint := hcell.2.2.1
  have hlast := hcell.2.2.2
  rw [show split + ((withScrX st V0.w3).cellend[split]! + 1 - split) - 1 =
    (withScrX st V0.w3).cellend[split]! by omega] at hlast
  obtain ⟨F10, h10⟩ := fr_load hm .s10
  have ev : 4#64 + BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s10.width (V.fr .s10))) =
      BitVec.ofNat 64 (4 * (q + 1)) := by
    rw [show RSF.s10.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hT.s10]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [store_sep' (hd := ?hd) (h_mem := at_eq h10 ?ea) (h_len := Int.toBytes_length _ _)]
  case hd => rfl
  case ea => kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s10 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl) rfl
  clear hX
  rw [ev] at hm1
  have e7 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s10.width
      (setF V.fr .s10 (BitVec.ofNat 64 (4 * (q + 1))).toInt .s10))) = BitVec.ofNat 64 (4 * (q + 1)) := by
    rw [setF_self, show RSF.s10.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  obtain ⟨F10', h10'⟩ := fr_load hm1 .s10
  obtain ⟨Fp, hpl⟩ := ptn_load hm1 hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10' ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e7]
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
  refine .done _ ⟨rfl, fun hg => ?_, fun hg => ?_⟩
  · have hgt : P.level < st.ptn[q]! := by
      simp only [CondCode.interp] at hg
      refine Nat.lt_of_not_le fun hc => ?_
      rcases Nat.lt_or_eq_of_le hc with h | h
      · simp [h, Nat.ne_of_lt h] at hg
      · simp [h] at hg
    have hqc : q < (withScrX st V0.w3).cellend[split]! := by
      rcases Nat.lt_or_ge q (withScrX st V0.w3).cellend[split]! with h | h
      · exact h
      · exfalso
        have e : q = (withScrX st V0.w3).cellend[split]! := by omega
        have : st.ptn[(withScrX st V0.w3).cellend[split]!]! ≤ P.level := hlast
        rw [← e] at this; omega
    exact ⟨by omega, (BitVec.ofNat 64 (4 * (q + 1))).toInt, ⟨NC.store hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm1 hab1
        (frOk_set hC.at_.fr (by decide) _) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (setF_ne _ (BitVec.ofNat 64 (4 * (q + 1))).toInt (show RSF.s24 ≠ RSF.s10 by decide)) (setF_ne _ (BitVec.ofNat 64 (4 * (q + 1))).toInt (show RSF.s28 ≠ RSF.s10 by decide))
        (setF_ne _ (BitVec.ofNat 64 (4 * (q + 1))).toInt (show RSF.s40 ≠ RSF.s10 by decide)) (setF_ne _ (BitVec.ofNat 64 (4 * (q + 1))).toInt (show RSF.s18 ≠ RSF.s10 by decide)),
      by omega, by omega, by simp only [setF_self, BitVec.ofInt_toInt],
      hT.r8, hT.crel⟩⟩
  · have hgt : ¬ P.level < st.ptn[q]! := by
      intro hgt
      simp only [CondCode.interp] at hg
      simp [decide_eq_false (Nat.ne_of_gt hgt), decide_eq_false (Nat.not_lt_of_gt hgt)] at hg
    have hqc : q = (withScrX st V0.w3).cellend[split]! := by
      rcases Nat.lt_or_ge q (withScrX st V0.w3).cellend[split]! with h | h
      · exfalso
        have := hint q hsq (show q + 1 < split + ((withScrX st V0.w3).cellend[split]! + 1 - split) by omega)
        omega
      · omega
    have e : countTo P.g (withScrX st V0.w3) split (q + 1) = ntC P st V0.w3 split := by
      rw [hqc]; exact countTo_end _ _ _
    exact ⟨(BitVec.ofNat 64 (4 * (q + 1))).toInt, ⟨NC.store hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm1 hab1
        (frOk_set hC.at_.fr (by decide) _) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (setF_ne _ (BitVec.ofNat 64 (4 * (q + 1))).toInt (show RSF.s24 ≠ RSF.s10 by decide)) (setF_ne _ (BitVec.ofNat 64 (4 * (q + 1))).toInt (show RSF.s28 ≠ RSF.s10 by decide))
        (setF_ne _ (BitVec.ofNat 64 (4 * (q + 1))).toInt (show RSF.s40 ≠ RSF.s10 by decide)) (setF_ne _ (BitVec.ofNat 64 (4 * (q + 1))).toInt (show RSF.s18 ≠ RSF.s10 by decide)),
      by rw [← e]; exact hT.r8, by rw [← e]; exact hT.crel⟩⟩

end
end Track4.Sp.Fn.RefineSg
