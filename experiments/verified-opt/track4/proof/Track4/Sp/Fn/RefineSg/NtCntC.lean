import Track4.Sp.Fn.RefineSg.NtCntS
import Track4.Sp.Fn.RefineSg.NtCntA

/-!
# `refine_sg`'s nontrivial pass, part 1c: the neighbour loop's tail (474-477, 503-504)

`ik_step`: `rdx += 4`; at the row's end `r11d` is reloaded from slot `0x08` and the scan goes to
`L40b245` (505, `OT q`), else to the next neighbour (478, `IH q (r + 1)`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.IO (rip_addr)

theorem ik_zf (e : BitVec 64) {a b : Nat} (_ha : a < b) (hb : b < 2 ^ 40) :
    ((e + 4#64 * BitVec.ofNat 64 b) - (4#64 + (e + 4#64 * BitVec.ofNat 64 a)) == BitVec.zero 64) =
      decide (a + 1 = b) := by
  have e1 : (e + 4#64 * BitVec.ofNat 64 b) - (4#64 + (e + 4#64 * BitVec.ofNat 64 a)) =
      BitVec.ofNat 64 (4 * b - 4 * a - 4) := by
    apply BitVec.eq_of_toNat_eq
    have := e.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [e1]
  by_cases h : a + 1 = b
  · rw [decide_eq_true h, show 4 * b - 4 * a - 4 = 0 by omega]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro h2
    rw [show BitVec.zero 64 = 0#64 from rfl] at h2
    have := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_ofNat] at this
    have hb' : b < 1099511627776 := hb
    omega

theorem ik_rdx (e : BitVec 64) (a : Nat) (ha : a < 2 ^ 40) :
    4#64 + (e + 4#64 * BitVec.ofNat 64 a) = e + 4#64 * BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  have := e.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
theorem ik_step (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r : Nat) (s : MachineData) (hv : st.Valid P.level) (hK : IK t P st split V0 V q r s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 478 1555) ∧
        IH t P st split V0 V q (r + 1) m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 505 1555) ∧
        r + 1 = deg P.g (sX P st V0.w3) q ∧ OT t P st split V0 V q m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 474⟩ := by
  have hC := hK.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hsb := sg_bounds hm
  have hnd := hsb.ndeLt
  obtain ⟨hl, hrow⟩ := row_bounds hv hK.hq
  have hd : deg P.g (sX P st V0.w3) q = (Graph.ofGraph P.G).degree st.lab[q]! := rfl
  have hr := hK.hr
  have hrow' : P.G.offsets[st.lab[q]!]! + deg P.g (sX P st V0.w3) q ≤ P.G.neighbors.size := hrow
  have hb : P.G.offsets[st.lab[q]!]! + deg P.g (sX P st V0.w3) q < 2 ^ 40 := by omega
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (r + 1 = deg P.g (sX P st V0.w3) q) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [hK.rdx, hK.rbp, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [ik_zf _ (Nat.add_lt_add_left hr _) hb]
    have hdd : deg (Graph.ofGraph P.G) (withScrX st V0.w3) q = deg P.g (sX P st V0.w3) q := rfl
    simp only [decide_eq_decide]; exact ⟨fun h => by omega, fun h => by omega⟩
  sym =>
  kstep 1
  tactic =>
  by_cases hre : r + 1 = deg P.g (sX P st V0.w3) q
  · simp only [hcnd, decide_eq_true hre, ↓reduceIte]
    clear hcnd hsf
    obtain ⟨F8, h8⟩ := fr_load4 hm .s08 rfl
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h8 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    have hs8 := hK.s08
    unfold S08L at hs8
    have e8 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s08))) = BitVec.ofNat 32 P.level := by
      rw [hs8, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_toInt]
    simp only [e8]
    have ec : countTo P.g (withScrX st V0.w3) split (q + 1) = cE P st V0.w3 split q (r + 1) := by
      rw [countTo_succ _ _ hK.hsq, hre, cE, edgesTo_deg]
    refine .done _ (Or.inr ⟨rfl, hre, ⟨?_, hK.hq, hK.hsq, hK.s10, by rw [ec]; exact hK.r8,
      by rw [ec]; exact hK.crel⟩⟩)
    refine { hC with
      at_ := ⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom⟩, hC.at_.fr, hm⟩
      regs := ⟨hC.regs.lab, hC.regs.ptn, ?_⟩
      r14 := hC.r14, r10 := hC.r10, rbx := hC.rbx, r13 := hC.r13, r9 := hC.r9 }
    show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 P.level)) = _
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · simp only [hcnd, decide_eq_false hre, Bool.false_eq_true, ↓reduceIte]
    clear hcnd hsf
    refine .done _ (Or.inl ⟨rfl, ⟨?_, hK.hq, hK.hsq, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hr) hre, hK.s10, hK.s08, hK.r8, hK.crel,
      ?_, hK.rbp⟩⟩)
    · refine { hC with
        at_ := ⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom⟩, hC.at_.fr, hm⟩
        regs := ⟨hC.regs.lab, hC.regs.ptn, hC.regs.level⟩
        r14 := hC.r14, r10 := hC.r10, rbx := hC.rbx, r13 := hC.r13, r9 := hC.r9 }
    · simp (config := { zetaDelta := true }) only [hK.rdx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      rw [show P.G.offsets[st.lab[q]!]! + (r + 1) = (P.G.offsets[st.lab[q]!]! + r) + 1 by omega]
      exact ik_rdx P.L.e (P.G.offsets[st.lab[q]!]! + r) (by omega)

end
end Track4.Sp.Fn.RefineSg
