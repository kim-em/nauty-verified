import SgParts
import SgTCell
import SgNDiv
import SgExit
import SgEntry
import SgSelect
import SgHitsT
import SgHitsN
import SgSort
import SgBm
import SgSpecProof

/-!
# `refine_sg.S` implements `RefineSg.onBytes`

`main_step` runs one splitter from `.Lmain` back to `.Lmain` through the parts of
`SgParts` (the sort by `part_sort`, with the bitmap sort `part_bm` of `SgBm`), following
`step_eq`; `main_loop` follows `RefineSg.mainLoop`; `ctx_spec` runs
the routine from its entry and gives `CtxSpec`; `sg_native_of_ctx` turns it into the
byte-level contract `SgNative` of the linked routine.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- One splitter, from `.Lmain` back to `.Lmain`. -/
theorem main_step {s s' : St} {d : MachineData} (hM : Main E s d) (hW : Wf E.P s) (hC : Cond E.P s)
    (hs : step E.P s = some s') (Q : MachineState → Prop) (cont : ∀ d', Main E s' d' → At 37 d' Q) :
    At 37 d Q := by
  rw [step_eq] at hs
  split at hs
  · cases hs
  rename_i s2 hc hh
  have hb := hits_facts E.P s s2 hc hW hC h.vm1_le h.n_lt hh
  refine part_select h hM hW hC Q fun d1 hS => ?_
  cases ht : (pre E.P s).2.1
  · rw [ht] at hS hh hs
    refine part_hits_nt h hW hC ht hS hh Q fun d2 hS2 => ?_
    refine part_sort part_bm h hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hS2 Q fun d3 hS3 => ?_
    exact part_ndiv h hW hC ht hh hS3 hs Q cont
  · rw [ht] at hS hh hs
    refine part_hits_triv h hW hC ht hS hh Q fun d2 hS2 => ?_
    refine part_sort part_bm h hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hS2 Q fun d3 hS3 => ?_
    exact part_tdiv h hW hC ht hh hS3 hs Q cont

/-- The main loop, as `RefineSg.mainLoop`, and the epilogue. -/
theorem main_loop {ra : _root_.Int64}
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    ∀ (f : Nat) (s st' : St) (d : MachineData), Main E s d → Wf E.P s → mainLoop E.P f s = some st' →
      At 37 d (Final E ra { st' with longcode := mash st'.longcode st'.numcells }) := by
  intro f
  induction f with
  | zero =>
    intro s st' d hM hW hl
    simp only [mainLoop] at hl
    split at hl
    · cases hl
    · rename_i hc
      cases hl
      exact part_exit h hM hW hc hret
  | succ f ih =>
    intro s st' d hM hW hl
    simp only [mainLoop] at hl
    split at hl
    · rename_i hc
      split at hl
      · cases hl
      · rename_i s1 hs
        exact main_step h hM hW hc hs _ fun d' hM' => ih s1 st' d' hM' (wf_step E.P s s1 hW hc hs) hl
    · rename_i hc
      cases hl
      exact part_exit h hM hW hc hret

end

theorem ctx_spec [Kraken.WellFormedLayout sg] : CtxSpec := by
  intro E st st' ra h hA hret himg hR hWd hlc hna hrun
  unfold run at hrun
  split at hrun
  case isFalse => simp at hrun
  rename_i hD
  obtain ⟨st'', hl, rfl⟩ := Option.map_eq_some_iff.mp hrun
  exact part_entry h hA himg hR hlc hna hD _ fun d hM =>
    main_loop h hret _ _ _ d hM (wf_init E.P st hD hR (dims_of E h st hD) hWd) hl

/-- `refine_sg.S`, linked anywhere, implements `RefineSg.onBytes`. -/
theorem sg_native [Kraken.WellFormedLayout sgProgram] : SgNative sgProgram.toExecutable :=
  sg_native_of_ctx ctx_spec

end NautyVerified.Hybrid.SgAsm
