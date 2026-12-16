import IaLoops
import IaSpecProof

/-!
# `isautom_core.S` implements `IsautomCore.onBytes` (model level)

`ctx_spec` runs the routine from its entry: the register parking, the arguments and the skip
offset `r15 = n` (`blk_entry`); unless `digraph`, the count loop (`blk_cnt0`, `loop_cnt`), which
sets `r15 = skipOff` (`0` iff `sparse`); the rows of phase 1 (`blk_start`, `loop_rows`, the model's
`rowsS`); if `r15 = 0`, phase 2 (`blk_p2`, `blk_p2i`, `loop_words2`, the model's `words2`); the
result `TRUE` (`blk_true`) or `FALSE` (`blk_false`), and the restores and the return (`blk_ret`).
The result is the two-phase model's `IaBits.twoPhase`, which is `IsautomCore.run` on its domain
(`IaBits.twoPhase_eq_run`). `ia_native`: the linked bytes meet the byte-level contract `IaNative`.
-/

namespace NautyVerified.Hybrid.IaAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.IsautomCore NautyVerified.Hybrid.IaBits

set_option linter.deprecated false

variable [Kraken.WellFormedLayout ia]

/-- Instructions 195-201 from a state with the parked registers and the result in `rax`. -/
theorem finish {E : Ctx} (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (r : Int) (d : MachineData) (hF : Fin0 E d) (hrax : d.regs.rax.toBitVec = BitVec.ofInt 64 r) :
    At 194 d (Final E ra r) := by
  unfold At
  have hz := hF.zmm
  refine eventually_weaken _ _ _ _ ?_ (blk_ret d _ _ _ _ _ _ ra (by rw [hz]; rfl) (by rw [hz]; rfl) (by rw [hz]; rfl)
    (by rw [hz]; rfl) (by rw [hz]; rfl) (by rw [hz]; rfl) (by rw [hF.mem, hF.rsp]; exact hret))
  rintro u ⟨hpc, hr, hm, hdf⟩
  refine ⟨hpc, by rw [hr]; exact hrax, by rw [hr, hF.rsp], ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr],
    by rw [hr], by rw [hr]⟩, by rw [hdf, hF.df], by rw [hm, hF.mem]⟩

/-- `TRUE`, then the return. -/
theorem fin_true {E : Ctx} (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (d : MachineData) (hF : Fin0 E d) : At 189 d (Final E ra (if true then 1 else 0)) := by
  refine At.seq (blk_true d) ?_
  intro d1 hr1 hz1 hm1 hdf1
  exact finish ra hret _ d1 ⟨by rw [hr1]; exact hF.rsp, by rw [hz1]; exact hF.zmm, by rw [hm1]; exact hF.mem,
    by rw [hdf1]; exact hF.df⟩ (by rw [hr1]; rfl)

/-- `FALSE`, then the return. -/
theorem fin_false {E : Ctx} (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (d : MachineData) (hF : Fin0 E d) : At 192 d (Final E ra (if false then 1 else 0)) := by
  refine At.seq (blk_false d) ?_
  intro d1 hr1 hz1 hm1 hdf1
  exact finish ra hret _ d1 ⟨by rw [hr1]; exact hF.rsp, by rw [hz1]; exact hF.zmm, by rw [hm1]; exact hF.mem,
    by rw [hdf1]; exact hF.df⟩ (by rw [hr1]; rfl)

theorem skipOff_le (P : Par) : skipOff P ≤ P.n := by
  unfold skipOff; split <;> omega

/-- From `.Lstart` (29) with the skip offset `skipOff`: the two phases. -/
theorem from_start {E : Ctx} (h : E.Ok) (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (b : Bool) (hph : phases E.P = some b) (d : MachineData) (hS : St E (skipOff E.P) d) :
    At 29 d (Final E ra (if b then 1 else 0)) := by
  have hn := h.n_lt
  have hsk := skipOff_le E.P
  refine At.seq (blk_start d E.P.m E.P.n (by omega) h.n_pos hS.r9 hS.r8) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hF0 : Fr E (skipOff E.P) 0 d1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr1]; exact hS.rdi
    · rw [hr1]; exact hS.rsi
    · rw [hr1]; exact hS.r8
    · rw [hr1]; exact hS.r9
    · rw [hr1]; rfl
    · rw [hr1]; exact hS.r13
    · rw [hr1]; show _ + _ = _; rw [hS.rdi, Nat.zero_add, Nat.mul_one]
    · rw [hr1]; exact hS.rsp
    · rw [hr1]; exact hS.r15
    · rw [hz1]; exact hS.zmm
    · rw [hm1]; exact hS.mem
    · rw [hdf1]; exact hS.df
  obtain ⟨k, hk⟩ : ∃ k, E.P.n = k + 1 := ⟨E.P.n - 1, by have := h.n_pos; omega⟩
  unfold phases at hph
  generalize hrs : rowsS E.P (skipOff E.P) E.P.n 0 = o at hph
  rw [hk] at hrs
  rcases o with _ | _ | _
  · cases hph
  · cases hph
    exact loop_rows h _ (skipOff E.P) (by omega) k 0 false d1 (by omega) hrs hF0 (fun e => by cases e)
      (fun _ d' hd' => fin_false ra hret d' hd')
  · simp only [Option.some.injEq] at hph
    refine loop_rows h _ (skipOff E.P) (by omega) k 0 true d1 (by omega) hrs hF0 ?_ (fun e => by cases e)
    intro _ i' d' hd'
    refine At.seq (blk_p2 d' (skipOff E.P) (by omega) hd'.r15) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hF2 : Fin0 E d2 := ⟨by rw [hr2]; exact hd'.rsp, by rw [hz2]; exact hd'.zmm, by rw [hm2]; exact hd'.mem,
      by rw [hdf2]; exact hd'.df⟩
    cases hsp : sparse E.P
    · rw [hsp] at hph
      subst hph
      rw [if_neg (by rw [skipOff_dense hsp]; have := h.n_pos; omega)]
      exact fin_true ra hret d2 hF2
    · rw [hsp] at hph
      subst hph
      rw [if_pos (by unfold skipOff; rw [hsp]; rfl)]
      refine At.seq (blk_p2i d2 E.P.m (by rw [hr2]; exact hd'.r9)) ?_
      intro d3 hr3 hz3 hm3 hdf3
      have hW : W2 E 0 d3 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hr3, hr2]; exact hd'.rdi
        · rw [hr3, hr2]; exact hd'.rsi
        · rw [hr3, hr2]; exact hd'.r8
        · rw [hr3, hr2]; exact hd'.r9
        · rw [hr3]
        · rw [hr3]; rfl
        · rw [hr3, hr2]; show _ = _ + _; rw [hd'.rsi]; simp
        · rw [hr3, hr2]; exact hd'.rsp
        · rw [hz3, hz2]; exact hd'.zmm
        · rw [hm3, hm2]; exact hd'.mem
        · rw [hdf3, hdf2]; exact hd'.df
      refine loop_words2 h _ E.P.n 0 d3 (by omega) (by omega) hW ?_ ?_
      · intro e d4 hd4; rw [e]; exact fin_true ra hret d4 hd4
      · intro e d4 hd4; rw [e]; exact fin_false ra hret d4 hd4

/-- The routine's model-level contract. -/
theorem ctx_spec : CtxSpec := by
  intro E r ra h hdi hsi hdx hcx hr8 hret hrun
  rw [← twoPhase_eq_run E.P h.dom] at hrun
  unfold twoPhase at hrun
  obtain ⟨b, hph, rfl⟩ := Option.map_eq_some_iff.mp hrun
  have hn := h.n_lt
  have hm := h.m_lt
  refine At.seq (blk_entry E.s0 E.P.m E.P.n (by omega) (by omega) hcx hr8) ?_
  intro d0 hr0 hz0 hm0 hdf0
  rw [hdx] at hr0 ⊢
  have hS0 : St E E.P.n d0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr0]; exact hdi
    · rw [hr0]; exact hsi
    · rw [hr0]
    · rw [hr0]
    · rw [hr0]
    · rw [hr0]
    · rw [hr0]
    · rw [hz0]; rfl
    · exact hm0
    · exact hdf0
  by_cases hdg : E.dg = 0
  · rw [if_pos hdg]
    have hd : E.P.digraph = 0 := by rw [h.dig, hdg]; rfl
    refine At.seq (blk_cnt0 d0 E.P.n (by omega) hS0.r8) ?_
    intro d1 hr1 hz1 hm1 hdf1
    refine loop_cnt h hd _ E.P.n 0 (E.P.n / 4) d1 (by omega) (by simp [cnt]) ⟨?_, by rw [hr1]; rfl, by rw [hr1]⟩
      (fun d' hd' => from_start h ra hret b hph d' hd')
    exact hS0.of_regs hr1 hz1 hm1 hdf1
  · rw [if_neg hdg]
    have hs : skipOff E.P = E.P.n := by
      apply skipOff_dense
      unfold sparse
      have : ¬ E.P.digraph = 0 := by
        rw [h.dig]; intro e; apply hdg
        apply BitVec.eq_of_toInt_eq; rw [e]; rfl
      simp [this]
    exact from_start h ra hret b hph d0 (hs ▸ hS0)

/-- `isautom_core.S`, linked anywhere, implements `IsautomCore.onBytes`. -/
theorem ia_native : IaNative ia.toExecutable :=
  ia_native_of_ctx ctx_spec

end NautyVerified.Hybrid.IaAsm
