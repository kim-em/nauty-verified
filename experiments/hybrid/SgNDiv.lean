import SgNExtra

/-!
# The nontrivial division: the `cst` updates of a split, one hit cell (`ntCell`), the loop
over `hcl` (`divide`), and `part_ndiv`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- Instruction 465: `++numcells`, `ptn[v2-1] = level`, then `pushSmaller` or the extra fragments. -/
theorem ncst_465 (hD : Proofs.RefineSg.Dims E.P) {s4 t : St} {v1 v2 v3 j i hc : Nat} {d : MachineData}
    (hI : Proofs.RefineSg.Inv E.P s4)
    (hF : Fn E hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s4.longcode) (hlc : s4.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s4.nactive))
    (himg : E.Img s4 d.dmem) (hv12 : v1 < v2) (hv23 : v2 ≤ v3) (hv3j : v3 ≤ j) (hv2j : v2 < j) (hj : j ≤ E.P.n)
    (ht : (let s := { s4 with numcells := i32 (s4.numcells + 1), ptn := upd s4.ptn (v2 - 1) E.P.level }
      if j = v3 then pushSmaller E.P v1 v2 v3 s else extra E.P v1 v2 v3 j s) = some t)
    (Q : MachineState → Prop) (cont : ∀ d', ND E t (i + 1) hc d' → At 356 d' Q) : At 465 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  dsimp only at ht
  have himg1 : E.Img { s4 with numcells := i32 (s4.numcells + 1) }
      (Mem.storeInt d.dmem (E.A + 148#64) 4 (BitVec.ofInt 32 s4.numcells + 1#32).toInt) := by
    have := h.store_numcells himg (i32 (s4.numcells + 1))
    rw [ofInt_i32_succ] at this
    exact this
  have himg2 := h.store_ptn himg1 (v2 - 1) (by omega) E.P.level
  refine At.seq (blk_nd465 d E.A E.ptn (BitVec.ofInt 32 s4.numcells) (BitVec.ofInt 32 E.P.level) v2 j v3 (by omega)
    (by omega) (by omega) (by omega) hF.rdi hF.r9 hrdx hrcx hrsi hF.r15 (h.l148 himg)
    (by rw [h.load_ptn himg1 (v2 - 1) (by omega)]; rfl)) fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fn E hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact hF
  have hI' : Proofs.RefineSg.Inv E.P { s4 with
      numcells := i32 (s4.numcells + 1), ptn := upd s4.ptn (v2 - 1) E.P.level } :=
    (hI.wNc (s4.numcells + 1)).wPtn hD (v2 - 1)
  by_cases e : j = v3
  · rw [if_pos e]
    rw [if_pos e] at ht
    exact nsplit_tail h F1 (by rw [r1]; exact h12) (by rw [r1]; exact hrbx) (by rw [r1]; exact hrbp)
      (by rw [r1]; exact hrdx) (by rw [r1]; exact hrsi) (by rw [z1]; exact hz9) (by rw [m1]; exact himg2)
      hv12 (by omega) (by omega) ht Q cont
  · rw [if_neg e]
    rw [if_neg e] at ht
    exact extra_nd h hD hI' F1 (by rw [r1]; exact h12) (by rw [r1]; exact hrbx) hlc (by rw [r1]; exact hrbp)
      (by rw [r1]; exact hrdx) (by rw [r1]; exact hrsi) (by rw [r1]; exact hrcx) (by rw [z1]; exact hz9)
      (by rw [m1]; exact himg2) hv12 hv23 (by omega) hj ht Q cont

end

end NautyVerified.Hybrid.SgAsm
