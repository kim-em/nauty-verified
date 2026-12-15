import Track4.Fn.T3Targetcell.SegRheadA

/-!
# `.Ltc_R`, one step (iteration 11): `SegRheadJ`

`v2 ≥ nnt` to `.Ltc_A0`; else the row's start loaded and `jmp t3_tcR` (to `tR`, `MapWc`). The old
`SegRhead` (to `.Ltc_P` / `.Ltc_W1` in `t3_targetcell`) no longer holds: that choice is in
`t3_tcR` (`TcRHead.lean`).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

variable [WellFormedLayout t3tcProg]

/-- **`.Ltc_R`, one step, to `t3_tcR`.** -/
def SegRheadJ : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v2 nnt : Nat),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapR P v2 d → RInv P nnt v2 s →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => (nnt ≤ v2 ∧ st.pc = tA kA0 ∧ At t P s fr st.data ∧ MapR P v2 st.data) ∨
        (v2 < nnt ∧ st.pc = tR ∧ At t P s fr st.data ∧
          MapWc P (s.workperm v2).toNat v2 st.data))
      ⟨d, tA kR⟩

/-- **`SegRheadJ`** proved. -/
theorem segRheadJ_ok : SegRheadJ := by
  intro t P s fr d v2 nnt hF ha hN hR hI
  refine eventually_trans _ _ _ _ (rh_head t P s fr d v2 nnt hF ha hN hR hI) ?_
  rintro ⟨qd, qpc⟩ (⟨h1, h2, h3, h4⟩ | ⟨hv, hpc, hA, hc⟩)
  · exact .done _ (Or.inl ⟨h1, h2, h3, h4⟩)
  · simp only at hpc
    subst hpc
    exact eventually_weaken _ _ _ _ (fun q ⟨h1, h2, h3⟩ => Or.inr ⟨hv, h1, h2, h3⟩)
      (rh_jmp t P s fr qd _ v2 hA hc)

end Track3.Targetcell
