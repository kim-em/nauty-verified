import Track4.Fn.T3Targetcell.TcsLoop
import Track4.Fn.T3Targetcell.TcRLayout

/-!
# D15-TS: targetcell's S loop in the dense program (`SegSD`)

Since D15-TS, `.Ltc_S` is `jmp t3_tcs`: S runs in `t3_tcs` (`t3tcsProg`, layout `LT`) and comes
back to `.Ltc_S_done`. `SegSD` is the old `SegS'` (same hypotheses and post) over the dense
program, at `t3_targetcell`'s layout `L56`; `segSD_of` proves it from `TsLink` (`.Ltc_S`'s
`jmp`, `t3_tcs`'s exit and lift) and `ts_loop`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense (denseProg)

/-- **S** (head `.Ltc_S`, `rax` i, `rbp` nnt) in the dense program: `SegS'`'s statement. -/
def SegSD : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (k i nnt nnt' : Nat)
    (wp' : Nat → Int),
    Fx P → At t P s fr d → MapS P i nnt d → i ≤ P.n → nnt ≤ i →
    starts P.par k i nnt s.workperm = some (nnt', wp') →
    Eventually (step1 denseProg.toExecutable)
      (fun st => st.pc = @tA L56 kSdone ∧ At t P { s with workperm := wp' } fr st.data ∧
        ∃ i', MapS P i' nnt' st.data ∧ nnt' ≤ P.n)
      ⟨d, @tA L56 kS⟩

/-- The links between `t3_targetcell` and `t3_tcs` in the dense image. -/
structure TsLink (LT : WellFormedLayout t3tcsProg) : Prop where
  lift : ∀ {post : MachineState → Prop} {init : MachineState},
    (letI := LT; Eventually (step1 t3tcsProg.toExecutable) post init) →
    Eventually (step1 denseProg.toExecutable) post init
  jin : ∀ d : MachineData, Eventually (step1 denseProg.toExecutable)
    (fun st => st.data = d ∧ st.pc = @sA LT 0) ⟨d, @tA L56 kS⟩
  jout : @sA LT 38 + -6572 = @tA L56 kSdone

theorem segSD_of {LT : WellFormedLayout t3tcsProg} (hL : TsLink LT) : SegSD := by
  intro t P s fr d k i nnt nnt' wp' hP ha hm hi hnn hs
  refine eventually_trans _ _ _ _ (hL.jin d) ?_
  rintro ⟨d1, pc1⟩ ⟨rfl, hpc⟩
  obtain rfl : pc1 = @sA LT 0 := hpc
  refine eventually_weaken _ _ _ _ ?_
    (hL.lift (@ts_loop LT t P s fr hP nnt' wp' k i nnt s.workperm d1 ha hm hi hnn hs).2.1)
  rintro st ⟨hpc, ha', h'⟩
  exact ⟨hpc.trans hL.jout, ha', h'⟩

end Track3.Targetcell
