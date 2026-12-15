import Track4.Sp.Fn.T3NtCount4.State
import Track4.Sp.Fn.T3NtCount4.Dispatch

/-!
# `t3s_ntc4`: the entry (0) and the outer head (1-15)

`fh_entry`: from `refine_sg`'s `OH q` (slot `0x10 = 4 q`), `rdi = 4 q` (`FH q`, 1).
`fh_body`: `vi = v[lab q]`, `di = d[lab q]`; no neighbours: `.Ln_next` (238, `FN q`); else
`rdx = &e[vi]`, `rbp = &e[vi + di]`, and the dispatch (`ntc_dispatch`) enters copy
`c0 = (16 - di mod 16) mod 16` with `rdx -= 4 c0` (`GI q 0 c0`).
-/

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

set_option maxHeartbeats 4000000 in
theorem fh_entry (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q : Nat) (s : MachineData) (hO : OH t P st split V0 V q s) :
    Eventually (step1 ntcProg.toExecutable) (fun m =>
      m.pc = ntcProg.toExecutable.addrOf 1 ∧ FH t P st split V0 V q m.data)
      ⟨s, ntcProg.toExecutable.addrOf 0⟩ := by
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
    Eventually (step1 ntcProg.toExecutable) (fun m =>
      (m.pc = ntcProg.toExecutable.addrOf 238 ∧
        dg P st V0.w3 q = 0 ∧ FN t P st split V0 V q m.data) ∨
      (∃ c, c < 16 ∧ m.pc = ntcProg.toExecutable.addrOf (sI c) ∧ GI t P st split V0 V q 0 c m.data))
      ⟨s, ntcProg.toExecutable.addrOf 1⟩ := by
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
    have e0 := edgesTo_zero P.g (withScrX st V0.w3) (countTo P.g (withScrX st V0.w3) split q) q
    have hdpos : 0 < dg P st V0.w3 q := by show 0 < (Graph.ofGraph P.G).degree st.lab[q]!; omega
    refine ev_bind (ntc_dispatch ((Graph.ofGraph P.G).degree st.lab[q]!) _ ?hax) ?_
    case hax =>
      have hdg' : deg (Graph.ofGraph P.G) (withScrX st V0.w3) q = (Graph.ofGraph P.G).degree st.lab[q]! := rfl
      simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, ofNat_toNat_bv, ofNat_toNat_shr0']
      apply BitVec.eq_of_toNat_eq
      simp
      simp only [hdg'] at *
      have hD : (Graph.ofGraph P.G).degree st.lab[q]! < 2 ^ 40 := by omega
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show (Graph.ofGraph P.G).degree st.lab[q]! < 2 ^ 64 by omega)]
      omega
    rintro ⟨md, mpc⟩ ⟨hpc, hrdx, a, f, hmd⟩
    simp only at hpc hrdx hmd
    subst hpc
    refine .done _ (Or.inr ⟨_, Nat.mod_lt _ (by omega), rfl, ⟨NC.congr hC (by rw [hmd]) (by rw [hmd])
      (by rw [hmd]) (by rw [hmd]) (by rw [hmd]) (by rw [hmd]) (by rw [hmd]) (by rw [hmd]) (by rw [hmd])
      (by rw [hmd]) (by rw [hmd]) (by rw [hmd]),
      hq, hH.hsq, hdpos, ?_, by rw [hmd]; exact hH.rdi, ?_, ?_, ?_, ?_⟩⟩)
    · show ((Graph.ofGraph P.G).degree st.lab[q]! - 0 + (16 - (Graph.ofGraph P.G).degree st.lab[q]! % 16) % 16) % 16 = 0
      omega
    · show _ = BitVec.ofNat 64 (cE P st V0.w3 split q 0).2.2.size
      rw [cE, e0, hmd]; exact hH.r8
    · show CR P V0 V (cE P st V0.w3 split q 0)
      rw [cE, e0]; exact hH.crel
    · rw [hrdx]
      simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
        ofInt_disp_zero, BitVec.add_zero, e68, ev, Nat.add_zero, rdxA, off,
        show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · rw [hmd]
      simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
        ofInt_disp_zero, BitVec.add_zero, e68, ev, ofNat_toNat_shr0', BitVec.and_self, rbpA, off,
        show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, hdg]
      bv_omega

end
end Track4.Sp.Fn.T3NtCount4
