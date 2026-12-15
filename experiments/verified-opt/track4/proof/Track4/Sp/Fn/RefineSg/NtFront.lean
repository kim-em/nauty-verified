import Track4.Sp.Fn.RefineSg.NtHitC
import Track4.Sp.Fn.RefineSg.NtCntW
import Track4.Sp.Fn.T3NtCount4.Whole
import Track4.Sp.Fn.RefineSg.NtRstP

/-!
# `refine_sg`'s nontrivial pass, part 3: the count phase in the process (443 → 519 | 683)

`nt_front`: `RESETMARKS1` (`nt_reset`), the count scan (`count_whole` with the NT A2 slice
`T3NtCount4.nt_whole`, 446 → 510), the hit count
(`nh_510`), and when more than one cell is touched `sortints` (`nh_1147`, `nh_si`, `nh_1152`):
to `NtMid` at `L40b288` (519), or to `PassEnd` at `L40b4fa` (683) when no cell is touched.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.SortStmt

set_option maxRecDepth 100000

/-- **The count phase** in the process: from the nontrivial pass's entry (443) to `NtMid` at 519
or (no cell touched) `PassEnd` at 683, on `withScrX st V.w3`. -/
theorem nt_front (hSI : SortintsSpec) {t : MachineData} {P : RP} {st : RefineSt P.n}
    {split : Nat} {V : BV} {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hP : PassIn t P st split V s) (hnt : P.level < st.ptn[split]!)
    (hr9 : s.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V.st1 + 1))
    (k683 : ∀ V' s', PassEnd t P
        (Hex.GraphIso.Nauty.Sparse.splitNontrivial P.g P.level split (withScrX st V.w3)) V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 683⟩, os, none⟩)
    (k519 : ∀ V' s', NtMid t P st split V.w3 V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 519⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 443⟩, os, none⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  have hsti := hP.sti
  have hlt := hP.lt
  have hstart := hP.start
  refine nt_reset hF hP hr9 fun V0 s0 hR hw3 hrom0 => ?_
  rw [← hw3] at k683 k519
  have hW : ∀ v < P.n, (withScrX st V0.w3).hits[v]! < 2 ^ 31 := fun v hv => by
    rw [withScrX_hits _ _ hv]
    have := hR.rep.marks.hits v (show v < P.c3 by have := hF.c3; omega)
    omega
  obtain ⟨hTn, -, -⟩ := nt_end (W := V0.w3) hsti.valid hn hlt hstart hW
  have hcode := hR.code
  have h40 := hR.s40
  refine pro_lift (count_whole (fun t P st split V0 V q s => Track4.Sp.Fn.T3NtCount4.nt_whole
    t P st split V0 V q s) t P st split V0 s0 hF hsti.valid hstart hR) hrom0 ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, V1, hX⟩ hrom1
  obtain rfl : pc1 = _ := hpc1
  refine pro_lift (xfer (fun A m => ∃ x74 x08,
      HX t P st split V0 { V1 with fr := setF (setF V1.fr .s74 x74) .s08 x08 } m.data ∧
        ((m.pc = A 683 ∧ (ntC P st V0.w3 split).2.2.size = 0) ∨
          (m.pc = A 519 ∧ (ntC P st V0.w3 split).2.2.size = 1) ∨
          (m.pc = A 1147 ∧ 1 < (ntC P st V0.w3 split).2.2.size))) 510
    (by omega) s1 fun {_} _ => nh_510 t P st split V0 V1 s1 hX hcode hsti.code (by omega)) hrom1 ?_
  rintro ⟨s2, pc2⟩ ⟨x74, x08, hH, (⟨hpc2, h0⟩ | ⟨hpc2, h0⟩ | ⟨hpc2, h0⟩)⟩ hrom2 <;>
    obtain rfl : pc2 = _ := hpc2
  · exact k683 _ s2 (passend_of hF hH.hv hH.nc.at_ hH.nc.regs hsti hlt hstart h0 hH.rax)
  · refine k519 _ s2 (ntmid_of hF hH.hv hH.nc.at_ hH.nc.regs hH.nc.r14 hH.nc.rbx hsti hlt hnt
      hstart h40 (by omega) ?_)
    intro i hi
    have e : ntT P st V0.w3 split = (ntC P st V0.w3 split).2.2 := sortCells_one _ h0
    rw [e] at hi ⊢
    exact hH.crel.touched i hi
  · refine pro_lift (xfer (fun A m => m.pc = A 1152 + 7620 ∧ ∃ x, SK t P st split V0
        { ({ V1 with fr := setF (setF V1.fr .s74 x74) .s08 x08 } : BV) with fr := setF (setF (setF V1.fr .s74 x74) .s08 x08) .s10 x }
        (A 1152) m.data) 1147 (by omega) s2
      fun {_} _ => nh_1147 t P st split V0 _ s2 hH h0) hrom2 ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, x, hK⟩ hrom3
    obtain rfl : pc3 = _ := hpc3
    rw [show ((fun j => sA (min j 1555)) 1152 + 7620 : Int64) = Int64.ofInt t3sSortintsA from tS1151]
    refine nh_si hSI hF hK hsti hlt hstart hrom3 fun V4 s4 hS => ?_
    refine pro_lift (xfer (fun A m => m.pc = A 519 ∧ At t P V4 m.data ∧ LoopRegs P m.data ∧
        m.data.regs.r14.toBitVec = P.p1 ∧ m.data.regs.rbx.toBitVec = P.p3) 1152 (by omega) s4
      fun {_} _ => nh_1152 t P st split V0 V4 s4 hS) hS.at_.mach.rom ?_
    rintro ⟨s5, pc5⟩ ⟨hpc5, hA5, hL5, h14, hbx⟩ _
    obtain rfl : pc5 = _ := hpc5
    exact k519 _ s5 (ntmid_of hF hS.hv hA5 hL5 h14 hbx hsti hlt hnt hstart h40 (by have := hS.pos; omega)
      hS.cells)

end Track4.Sp.Fn.RefineSg
