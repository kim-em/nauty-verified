import Track4.Sp.Fn.T3NtCount.State

/-!
# `t3s_ntcount`: the entry (0-1) and the outer head (2-17)

`fh_entry`: from `refine_sg`'s `OH q` (slot `0x10 = 4 q`), `rdi = 4 q` (`FH q`, 2).
`fh_body`: `vi = v[lab q]`, `di = d[lab q]`; no neighbours: `.Ln_next` (41, `FN q`); else
`rdx = &e[vi]`, `rbp = &e[vi + di]` and by the parity of `di` half `0` (19, `FI q 0 0`) or,
with `rdx -= 4`, half `1` (28, `FI q 0 1`).
-/

namespace Track4.Sp.Fn.T3NtCount
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.RefineSg

/-- The low bit of a small degree. -/
theorem par_zf (d : Nat) :
    ((BitVec.ofNat 8 d &&& 1#8) == BitVec.zero 8) = decide (d % 2 = 0) := by
  have e : (BitVec.ofNat 8 d &&& 1#8) = BitVec.ofNat 8 (d % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (1 : Nat) % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  rw [e]
  by_cases h : d % 2 = 0
  · rw [decide_eq_true h, h]; rfl
  · rw [decide_eq_false h, show d % 2 = 1 by omega]; rfl

section
variable [WellFormedLayout ntProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
theorem fh_entry (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q : Nat) (s : MachineData) (hO : OH t P st split V0 V q s) :
    Eventually (step1 ntProg.toExecutable) (fun m =>
      m.pc = ntProg.toExecutable.addrOf 2 ∧ FH t P st split V0 V q m.data)
      ⟨s, ntProg.toExecutable.addrOf 0⟩ := by
  have hC := hO.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  obtain ⟨F10, h10⟩ := fr_load hm .s10
  have e10 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s10.width (V.fr .s10))) = BitVec.ofNat 64 (4 * q) := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s10))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hO.s10]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e10]
  exact .done _ ⟨rfl, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hO.hq, hO.hsq, rfl, hO.r8, hO.crel⟩⟩

set_option maxHeartbeats 8000000 in
theorem fh_body (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q : Nat) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level)
    (hH : FH t P st split V0 V q s) :
    Eventually (step1 ntProg.toExecutable) (fun m =>
      (m.pc = ntProg.toExecutable.addrOf 41 ∧
        dg P st V0.w3 q = 0 ∧ FN t P st split V0 V q m.data) ∨
      (m.pc = ntProg.toExecutable.addrOf 19 ∧ FI t P st split V0 V q 0 0 m.data) ∨
      (m.pc = ntProg.toExecutable.addrOf 28 ∧ FI t P st split V0 V q 0 1 m.data))
      ⟨s, ntProg.toExecutable.addrOf 2⟩ := by
  have hC := hH.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hq := hH.hq
  have hn1 := hF.nm.nlt
  have hsb := sg_bounds hm
  obtain ⟨hl, hrow⟩ := row_bounds hv hq
  have hlq : V.lab q = (st.lab[q]! : Int) := by rw [hC.vlab]; exact hC.rep.lab q hq
  have hnd := hsb.ndeLt
  have hlb := hF.labB
  have hvb := hsb.vLt
  have hdb := hsb.dLt
  obtain ⟨F50, h50⟩ := fr_load hm .s50
  obtain ⟨F58, h58⟩ := fr_load hm .s58
  obtain ⟨Fl, hlab⟩ := lab_load hm hq
  obtain ⟨Fv, hvl⟩ := sgv_ld hm hl
  obtain ⟨Fd, hdl⟩ := sgd_ld hm hl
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
  have hdl' := degree_le P.G hl
  have ed : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      ((Graph.ofGraph P.G).degree st.lab[q]! : Int)))) =
      BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[q]!) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hlab ?_
    kaddr; simp only [cellAddr, hC.regs.lab, hH.rdi, Int.natCast_one,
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
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e50]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hvl ?_
    kaddr; simp only [cellAddr, elb, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h58 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 88) = 88#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e58]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hdl ?_
    kaddr; simp only [cellAddr, elb, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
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
  have hdg : dg P st V0.w3 q = (Graph.ofGraph P.G).degree st.lab[q]! := rfl
  by_cases hd0 : (Graph.ofGraph P.G).degree st.lab[q]! = 0
  · have hz : (BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[q]!) == BitVec.zero 64) = true := by
      rw [hd0]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hz, ↓reduceIte]
    have e := countTo_deg0 P.g (withScrX st V0.w3) hH.hsq (by exact hd0)
    exact .done _ (Or.inl ⟨rfl, by rw [hdg]; exact hd0,
      ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hq, hH.hsq, hH.rdi,
        by rw [e]; exact hH.r8, by rw [e]; exact hH.crel⟩⟩)
  · have hz : (BitVec.ofNat 64 ((Graph.ofGraph P.G).degree st.lab[q]!) == BitVec.zero 64) = false :=
      Track4.IO.bv_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
    obtain ⟨F68, h68⟩ := fr_load hm .s68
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
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e68]
    sym =>
    kstep 4
    tactic =>
    rename_i vb _
    have hvb : vb = BitVec.ofNat 8 ((Graph.ofGraph P.G).degree st.lab[q]!) &&& 1#8 := by
      simp (config := { zetaDelta := true }) only [vb, Nat.shiftRight_zero, BitVec.toNat_ofNat]
      try (congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
    clear_value vb; subst hvb
    have hpz := par_zf ((Graph.ofGraph P.G).degree st.lab[q]!)
    have e0 := edgesTo_zero P.g (withScrX st V0.w3) (countTo P.g (withScrX st V0.w3) split q) q
    have hdpos : 0 < dg P st V0.w3 q := by show 0 < (Graph.ofGraph P.G).degree st.lab[q]!; omega
    by_cases hpe : (Graph.ofGraph P.G).degree st.lab[q]! % 2 = 0
    · sym =>
      kstep 1
      tactic =>
      simp only [hpz, decide_eq_true hpe, ↓reduceIte]
      refine .done _ (Or.inr (Or.inl ⟨rfl, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        hq, hH.hsq, hdpos, ?_, hH.rdi, ?_, ?_, ?_, ?_⟩⟩))
      · show ((Graph.ofGraph P.G).degree st.lab[q]! - 0 + 0) % 2 = 0; omega
      · show _ = BitVec.ofNat 64 (cE P st V0.w3 split q 0).2.2.size
        rw [cE, e0]; exact hH.r8
      · show CR P V0 V (cE P st V0.w3 split q 0)
        rw [cE, e0]; exact hH.crel
      · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64,
          BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
          ofInt_disp_zero, BitVec.add_zero, e68, ev, Nat.add_zero, rdxA, off,
          show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        bv_omega
      · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64,
          BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
          ofInt_disp_zero, BitVec.add_zero, e68, ev, ofNat_toNat_shr0', BitVec.and_self, rbpA, off,
          show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, hdg]
        bv_omega
    · sym =>
      kstep 1
      tactic =>
      simp only [hpz, decide_eq_false hpe, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 2
      tactic =>
      refine .done _ (Or.inr (Or.inr ⟨rfl, ⟨NC.congr hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        hq, hH.hsq, hdpos, ?_, hH.rdi, ?_, ?_, ?_, ?_⟩⟩))
      · show ((Graph.ofGraph P.G).degree st.lab[q]! - 0 + 1) % 2 = 0; omega
      · show _ = BitVec.ofNat 64 (cE P st V0.w3 split q 0).2.2.size
        rw [cE, e0]; exact hH.r8
      · show CR P V0 V (cE P st V0.w3 split q 0)
        rw [cE, e0]; exact hH.crel
      · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64,
          BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
          ofInt_disp_zero, BitVec.add_zero, e68, ev, Nat.add_zero, rdxA, off,
          show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        bv_omega
      · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64,
          BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
          ofInt_disp_zero, BitVec.add_zero, e68, ev, ofNat_toNat_shr0', BitVec.and_self, rbpA, off,
          show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, hdg]
        bv_omega

end
end Track4.Sp.Fn.T3NtCount
