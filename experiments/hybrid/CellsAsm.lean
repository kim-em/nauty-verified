import CellsBlocksA
import CellsOuter
import CellsSpecProof

/-!
# `refine_cells.S` implements `RefineCells.onBytes`

`ctx_spec` runs the routine from its entry (`blk_entry`, the scan for the member-loop
mode `scan_entry`, then the cell loop `outer`) and gives `CtxSpec`; `cells_native_of_ctx`
turns it into the byte-level contract `CellsNative` of the linked routine.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

theorem ctx_spec [Kraken.WellFormedLayout cells] : CtxSpec := by
  intro E lc st st' ra h hA hret himg hptn hcnt hlc hrun
  unfold run at hrun
  split at hrun
  case isFalse => simp at hrun
  rename_i hD
  have hn := h.n_lt
  have hm := h.m_lt
  have hw := h.window
  have hlc' : (BitVec.ofNat 64 lc).toNat = lc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h.lc_lt; omega)]
  have h104 : Mem.loadInt E.s0.dmem (E.A + 104#64) 8 = some ((BitVec.ofNat 64 lc).toNat : Int) := by
    rw [hlc']; exact h.f_lc
  have h76 : Mem.loadInt E.s0.dmem (E.A + 76#64) 4 = some ((BitVec.ofNat 32 E.P.m).toNat : Int) := by
    rw [toNat_ofNat32 _ (by omega)]; exact h.f_m
  have h84 : Mem.loadInt E.s0.dmem (E.A + 84#64) 4 = some ((BitVec.ofNat 32 E.P.wlo).toNat : Int) := by
    rw [toNat_ofNat32 _ (by omega)]; exact h.f_wlo
  have h88 : Mem.loadInt E.s0.dmem (E.A + 88#64) 4 = some ((BitVec.ofNat 32 E.P.wn).toNat : Int) := by
    rw [toNat_ofNat32 _ (by omega)]; exact h.f_wn
  have h80 : Mem.loadInt E.s0.dmem (E.A + 80#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    rw [toNat_ofNat32 _ (by omega)]; exact h.f_n
  have h0 : Mem.loadInt E.s0.dmem E.A 8 = some (E.g.toNat : Int) := by
    have := h.p_g; rwa [show E.A + 0 = E.A from BitVec.add_zero _] at this
  refine At.seq (blk_entry E.s0 E.A E.lab E.count E.g E.ws (BitVec.ofNat 64 lc) E.P.m E.P.wlo E.P.wn
    (by omega) (by omega) (by omega) hA h104 h.p_lab h.p_count h76 h84 h88 h0 h.p_ws) ?_
  intro d0 hr0 hz0 hmd0 hdf0
  refine scan_entry E d0.regs d0.zmms d0.dmem d0.df _ h.wn_pos (by omega) (by omega) (by omega) ?_
    (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (by rw [hr0]; exact hA) (by rw [hmd0]; exact h84)
    (by rw [hmd0]; exact h80) (by rw [hmd0]; exact h0) ?_ d0 rfl rfl rfl rfl
  · intro q hq
    rw [addr_ws _ _ _ _ hq (by omega), hmd0]
    exact h.load_ws himg _ (by omega)
  intro d a b c e f hr hz hmd hdf
  have O : Outer E st 0 0 d := ⟨fun _ _ => by rw [hr, hr0]; exact hA, by rw [hr, hr0], by rw [hr, hr0],
    by rw [hr, hr0, hlc], fun _ => by rw [hr, hr0], by rw [hr], by rw [hr], fun _ => by rw [hr, hr0],
    by rw [hr, hr0], by rw [hz, hz0]; rfl,
    by rw [hr, hr0]; rfl, by rw [hz, hr0]; rfl, by rw [hdf, hdf0],
    by rw [hmd, hmd0]; exact himg⟩
  have hwf : Wf E.P st := ⟨hD.lab, hptn, hD.last, hD.longcode⟩
  exact reload h O (by rw [hr, hr0]; exact hA) _ fun d' O' L' =>
    outer h (fun u hu v hv => hD.symm u hu v hv) st' ra hret (E.P.n + 1) 0 0 st d' O' L' hwf hcnt hD.n_pos (by omega) hrun

/-- `refine_cells.S`, linked anywhere, implements `RefineCells.onBytes`. -/
theorem cells_native [Kraken.WellFormedLayout cellsProgram] : CellsNative cellsProgram.toExecutable :=
  cells_native_of_ctx ctx_spec

end NautyVerified.Hybrid.CellsAsm
