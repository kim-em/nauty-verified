import Track4.Sp.Fn.T3NtCount.Loop

/-!
# `t3s_ntcount`: the slice's body (any layout)

`nt_body`: for any layout of `ntProg`, from `refine_sg`'s count-scan head state `OH q` (with
`q` past the first splitting vertex, as `refine_sg`'s retargeted `jg` at directive 509 leaves
it: slot `0x10 = 4 q`) at the slice's entry (directive 0), the run reaches the trap (directive
45, the slot of the exit `jmp 0x40b25b`) in `OX`, the state `refine_sg`'s directive 510 expects.

The hypotheses are those of `refine_sg`'s own outer loop (`oh_loop`, `NtCntL`) at position `q`:
`Fixed`, the working state's validity, the splitter cell (`split_cell`), `q` in it, and the
ghost invariant `CInv q 0` (`cinv_next` of the previous position). The slice uses no
`rip`-relative operand and no external label, so no address hypothesis is needed.
-/

namespace Track4.Sp.Fn.T3NtCount
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.RefineSg

/-- **`t3s_ntcount`'s body**, for any placement of the slice. -/
theorem nt_body [WellFormedLayout ntProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (V0 V : BV) (q : Nat) (s : MachineData)
    (hF : Fixed t P) (hv : st.Valid P.level)
    (hcell : Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split))
    (hce : (withScrX st V0.w3).cellend[split]! < P.n)
    (hqe : q ≤ (withScrX st V0.w3).cellend[split]!)
    (hO : OH t P st split V0 V q s) (hci : CInv P.G (sX P st V0.w3) split q 0) :
    Eventually (step1 ntProg.toExecutable) (fun m =>
      m.pc = ntProg.toExecutable.addrOf 45 ∧ ∃ V', OX t P st split V0 V' m.data)
      ⟨s, ntProg.toExecutable.addrOf 0⟩ := by
  refine ev_bind (fh_entry t P st split V0 V q s hO) ?_
  rintro ⟨md, mpc⟩ ⟨hpc, hH⟩
  simp only at hpc hH
  subst hpc
  exact fh_loop t P st split V0 hF hv hcell hce _ q V md rfl hqe hH hci

/-- The trap is directive 45 of `ntProg`, a `.word 5` in the slot of the exit `jmp`. -/
theorem ntProg_trap : ntProg[45]? = some (Kraken.Directive.word 5 (ConstExpr.int64 0)) := by
  decide +kernel

theorem ntProg_length : ntProg.length = 70 := by decide +kernel

end Track4.Sp.Fn.T3NtCount
