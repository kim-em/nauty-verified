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


/-- Instructions 448-464: the second fragment's `cst` (`n` for a singleton, else `setRun`). -/
theorem ncst_448 (hD : Proofs.RefineSg.Dims E.P) {s3 t : St} {v1 v2 v3 j i hc : Nat} {d : MachineData}
    (hI : Proofs.RefineSg.Inv E.P s3)
    (hF : Fn E hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s3.longcode) (hlc : s3.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s3.nactive))
    (himg : E.Img s3 d.dmem) (hv12 : v1 < v2) (hv23 : v2 ≤ v3) (hv3j : v3 ≤ j) (hv2j : v2 < j) (hj : j ≤ E.P.n)
    (ht : (let s := if v3 = v2 + 1 then { s3 with cst := upd s3.cst (s3.lab v2).toNat E.P.n }
        else { s3 with cst := setRun s3.lab v2 v3 (v3 - v2) v2 s3.cst }
      let s := { s with numcells := i32 (s.numcells + 1), ptn := upd s.ptn (v2 - 1) E.P.level }
      if j = v3 then pushSmaller E.P v1 v2 v3 s else extra E.P v1 v2 v3 j s) = some t)
    (Q : MachineState → Prop) (cont : ∀ d', ND E t (i + 1) hc d' → At 356 d' Q) : At 448 d Q := by
  have hn := h.n_lt
  have hn' : E.P.n < 2147483648 := by omega
  dsimp only at ht
  refine At.seq (blk_ndc2 d v2 v3 (by omega) (by omega) hrdx hrsi) fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fn E hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact hF
  by_cases e2 : v3 = v2 + 1
  · rw [if_pos e2]
    rw [if_pos e2] at ht
    obtain ⟨l0, l1⟩ := hI.lab v2 (by omega)
    generalize hx : (s3.lab v2).toNat = x at ht
    have hxn : x < E.P.n := by omega
    have hl := h.load_lab himg v2 (by omega)
    rw [show s3.lab v2 = (x : Int) by omega, nat_word x (by omega)] at hl
    have himg1 := h.store_cst himg x hxn (E.P.n : Int)
    rw [BitVec.ofInt_natCast] at himg1
    refine At.seq (blk_ndcs2 d1 E.A E.lab E.cst v2 x E.P.n (by omega) (by omega) (by omega) F1.rdi F1.r8
      (by rw [r1]; exact hrdx) F1.r10 (by rw [m1]; exact hl) (by rw [m1]; exact h.l132 himg)
      (by rw [m1, h.load_cst himg x hxn]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    have hI1 : Proofs.RefineSg.Inv E.P { s3 with cst := upd s3.cst x E.P.n } :=
      hI.wCst (Proofs.RefineSg.cst_updN hn' x ⟨hI.cst, hI.cstI⟩)
    exact ncst_465 h hD hI1 (by rw [r2, z2, df2]; exact F1) (by rw [r2, r1]; exact h12) (by rw [r2, r1]; exact hrbx)
      hlc (by rw [r2, r1]; exact hrbp) (by rw [r2, r1]; exact hrdx) (by rw [r2, r1]; exact hrsi)
      (by rw [r2, r1]; exact hrcx) (by rw [z2, z1]; exact hz9) (by rw [m2, m1]; exact himg1) hv12 hv23 hv3j hv2j hj
      ht Q cont
  · rw [if_neg e2]
    rw [if_neg e2] at ht
    refine At.seq (blk_ndsr0 d1 v2 (by omega) (by rw [r1]; exact hrdx)) fun d2 r2 z2 m2 df2 => ?_
    have hI1 : Proofs.RefineSg.Inv E.P { s3 with cst := setRun s3.lab v2 v3 (v3 - v2) v2 s3.cst } :=
      hI.wCst (Proofs.RefineSg.setRun_ok hn' s3.lab (by omega) _ _ _ ⟨hI.cst, hI.cstI⟩)
    refine loop_sr h s3 d2.regs d2.zmms d2.df Q v2 v3 (by omega) (by omega) (by rw [r2, r1]; exact hF.r8)
      (by rw [r2, r1]; exact hF.r10) (by rw [r2, r1]; exact hrdx) (by rw [r2, r1]; exact hrsi) hI.lab
      (setRun s3.lab v2 v3 (v3 - v2) v2 s3.cst) ?_ (v3 - v2) v2 s3.cst d2 (by omega) rfl
      ⟨d2.regs.r14, by rw [r2]⟩ rfl rfl (by rw [m2, m1]; exact himg)
    rintro d3 ⟨a, b, hd3⟩ hz3 hdf3 himg3
    exact ncst_465 h hD hI1 (by rw [hd3, hz3, hdf3, r2, z2, df2]; exact F1) (by rw [hd3, r2, r1]; exact h12)
      (by rw [hd3, r2, r1]; exact hrbx) hlc (by rw [hd3, r2, r1]; exact hrbp) (by rw [hd3, r2, r1]; exact hrdx)
      (by rw [hd3, r2, r1]; exact hrsi) (by rw [hd3, r2, r1]; exact hrcx) (by rw [hz3, z2, z1]; exact hz9) himg3
      hv12 hv23 hv3j hv2j hj ht Q cont

/-- Instructions 442-447: the first fragment's `cst` if it is a singleton. -/
theorem ncst_442 (hD : Proofs.RefineSg.Dims E.P) {s2 t : St} {v1 v2 v3 j i hc : Nat} {d : MachineData}
    (hI : Proofs.RefineSg.Inv E.P s2)
    (hF : Fn E hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s2.longcode) (hlc : s2.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s2.nactive))
    (himg : E.Img s2 d.dmem) (hv12 : v1 < v2) (hv23 : v2 ≤ v3) (hv3j : v3 ≤ j) (hv2j : v2 < j) (hj : j ≤ E.P.n)
    (ht : (let s := if v2 = v1 + 1 then { s2 with cst := upd s2.cst (s2.lab v1).toNat E.P.n } else s2
      let s := if v3 = v2 + 1 then { s with cst := upd s.cst (s.lab v2).toNat E.P.n }
        else { s with cst := setRun s.lab v2 v3 (v3 - v2) v2 s.cst }
      let s := { s with numcells := i32 (s.numcells + 1), ptn := upd s.ptn (v2 - 1) E.P.level }
      if j = v3 then pushSmaller E.P v1 v2 v3 s else extra E.P v1 v2 v3 j s) = some t)
    (Q : MachineState → Prop) (cont : ∀ d', ND E t (i + 1) hc d' → At 356 d' Q) : At 442 d Q := by
  have hn := h.n_lt
  have hn' : E.P.n < 2147483648 := by omega
  dsimp only at ht
  refine At.seq (blk_ndc1 d v1 v2 (by omega) (by omega) hrdx hrbp) fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fn E hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact hF
  by_cases e1 : v2 = v1 + 1
  · rw [if_pos e1]
    rw [if_pos e1] at ht
    obtain ⟨l0, l1⟩ := hI.lab v1 (by omega)
    generalize hx : (s2.lab v1).toNat = x at ht
    have hxn : x < E.P.n := by omega
    have hl := h.load_lab himg v1 (by omega)
    rw [show s2.lab v1 = (x : Int) by omega, nat_word x (by omega)] at hl
    have himg1 := h.store_cst himg x hxn (E.P.n : Int)
    rw [BitVec.ofInt_natCast] at himg1
    refine At.seq (blk_ndcs1 d1 E.A E.lab E.cst v1 x E.P.n (by omega) (by omega) (by omega) F1.rdi F1.r8
      (by rw [r1]; exact hrbp) F1.r10 (by rw [m1]; exact hl) (by rw [m1]; exact h.l132 himg)
      (by rw [m1, h.load_cst himg x hxn]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    have hI1 : Proofs.RefineSg.Inv E.P { s2 with cst := upd s2.cst x E.P.n } :=
      hI.wCst (Proofs.RefineSg.cst_updN hn' x ⟨hI.cst, hI.cstI⟩)
    exact ncst_448 h hD hI1 (by rw [r2, z2, df2]; exact F1) (by rw [r2, r1]; exact h12) (by rw [r2, r1]; exact hrbx)
      hlc (by rw [r2, r1]; exact hrbp) (by rw [r2, r1]; exact hrdx) (by rw [r2, r1]; exact hrsi)
      (by rw [r2, r1]; exact hrcx) (by rw [z2, z1]; exact hz9) (by rw [m2, m1]; exact himg1) hv12 hv23 hv3j hv2j hj
      ht Q cont
  · rw [if_neg e1]
    rw [if_neg e1] at ht
    exact ncst_448 h hD hI F1 (by rw [r1]; exact h12) (by rw [r1]; exact hrbx) hlc (by rw [r1]; exact hrbp)
      (by rw [r1]; exact hrdx) (by rw [r1]; exact hrsi) (by rw [r1]; exact hrcx) (by rw [z1]; exact hz9)
      (by rw [m1]; exact himg) hv12 hv23 hv3j hv2j hj ht Q cont

end

end NautyVerified.Hybrid.SgAsm
