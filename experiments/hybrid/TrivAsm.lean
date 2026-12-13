import TrivBlocksA
import TrivOuter
import TrivSpecProof

/-!
# `refine_trivial.S` implements `RefineTrivial.onBytes`

`ctx_spec` runs the routine from its entry (`blk_entry`, then the cell walk `outer`
with the splitter row `lab[split1]`) and gives `CtxSpec`; `triv_native_of_ctx`
turns it into the byte-level contract `TrivNative` of the linked routine.
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineTrivial

set_option linter.deprecated false

theorem ctx_spec [Kraken.WellFormedLayout triv] : CtxSpec := by
  intro E lc st st' ra h hA hret himg hcnt hlc hrun
  unfold run at hrun
  split at hrun
  case isFalse => simp at hrun
  rename_i hD
  have hn := h.n_lt
  have hm := h.m_lt
  have hsp := h.split1
  have hlc' : (BitVec.ofNat 64 lc).toNat = lc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h.lc_lt; omega)]
  have h80 : Mem.loadInt E.s0.dmem (E.A + 80#64) 8 = some ((BitVec.ofNat 64 lc).toNat : Int) := by
    rw [hlc']; exact h.f_lc
  have h56 : Mem.loadInt E.s0.dmem (E.A + 56#64) 4 = some ((BitVec.ofInt 32 E.P.level).toNat : Int) := by
    rw [toNat_ofInt32']; exact h.f_level
  have h60 : Mem.loadInt E.s0.dmem (E.A + 60#64) 4 = some ((BitVec.ofNat 32 E.P.m).toNat : Int) := by
    rw [toNat_ofNat32' _ (by omega)]; exact h.f_m
  have h68 : Mem.loadInt E.s0.dmem (E.A + 68#64) 4 = some ((BitVec.ofNat 32 E.P.split1).toNat : Int) := by
    rw [toNat_ofNat32' _ (by omega)]; exact h.f_split1
  have h64 : Mem.loadInt E.s0.dmem (E.A + 64#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    rw [toNat_ofNat32' _ (by omega)]; exact h.f_n
  have h0 : Mem.loadInt E.s0.dmem E.A 8 = some (E.g.toNat : Int) := by
    have := h.p_g; rwa [show E.A + 0 = E.A from BitVec.add_zero _] at this
  obtain ⟨hl0, hl1⟩ := hD.lab E.P.split1 hsp
  have hl : Mem.loadInt E.s0.dmem (E.lab + BitVec.ofNat 64 (4 * E.P.split1)) 4 =
      some ((BitVec.ofNat 32 (st.lab E.P.split1).toNat).toNat : Int) := by
    rw [load_lab h himg _ hsp, toNat_ofInt32', toNat_ofNat32' _ (by omega)]; congr 1; omega
  refine At.seq (blk_entry E.s0 E.A E.g E.lab E.bucket E.count (BitVec.ofNat 64 lc) (BitVec.ofInt 32 E.P.level)
    E.P.m E.P.n E.P.split1 (st.lab E.P.split1).toNat (by omega) (by omega) (by omega) (by omega) hA h80 h.p_lab
    h.p_bucket h64 h.p_count h56 h68 hl h60 h0) ?_
  intro d0 hr0 hz0 hmd0 hdf0
  have O : Outer E (st.lab E.P.split1).toNat st 0 0 d0 :=
    ⟨by rw [hr0]; exact hA, by rw [hr0], by rw [hr0]; rfl, by rw [hr0], by rw [hr0], by rw [hr0], by rw [hr0],
     by rw [hr0], by rw [hz0]; rfl, by rw [hr0]; rfl, by rw [hr0]; rfl, by rw [hz0, hlc],
     by rw [hdf0], by rw [hmd0]; exact himg⟩
  have hwf : Wf E.P st := ⟨hD.lab, hcnt, hD.longcode⟩
  exact outer h (by omega) ra hret (E.P.n + 1) st 0 0 d0 st' O hwf (by omega) hD.n_pos hrun

/-- `refine_trivial.S`, linked anywhere, implements `RefineTrivial.onBytes`. -/
theorem triv_native [Kraken.WellFormedLayout trivProgram] : TrivNative trivProgram.toExecutable :=
  triv_native_of_ctx ctx_spec

end NautyVerified.Hybrid.TrivAsm
