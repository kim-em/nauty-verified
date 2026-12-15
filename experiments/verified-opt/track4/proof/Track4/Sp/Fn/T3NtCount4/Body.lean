import Track4.Sp.Fn.T3NtCount4.Entry
import Track4.Sp.Fn.T3NtCount4.Loop

/-!
# `t3s_ntc4`: the positions loop and the body (any layout)

`fh_loop`: the positions of the splitter cell (1 → the trap at 242, `OX`). `nt_body`: as
`T3NtCount.nt_body` for `ntcProg`: from `refine_sg`'s count-scan head state `OH q` at the entry
(directive 0) to the trap (directive 242, the slot of the exit `jmp 0x40b25b`) in `OX`.
Same hypotheses as `T3NtCount.nt_body`.
-/

namespace Track4.Sp.Fn.T3NtCount4
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.RefineSg
open Track4.Sp.Fn.T3NtCount (off dg rdxA rbpA FH FN)

section
variable [WellFormedLayout ntcProg]
variable (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 : BV)

/-- **The positions of the splitter cell** (1 → the trap at 242, `OX`). -/
theorem fh_loop (hF : Fixed t P) (hv : st.Valid P.level)
    (hcell : Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split))
    (hce : (withScrX st V0.w3).cellend[split]! < P.n) :
    ∀ (d q : Nat) (V : BV) (s : MachineData), (withScrX st V0.w3).cellend[split]! - q = d →
      q ≤ (withScrX st V0.w3).cellend[split]! → FH t P st split V0 V q s →
      CInv P.G (sX P st V0.w3) split q 0 →
      Eventually (step1 ntcProg.toExecutable) (fun m =>
        m.pc = ntcProg.toExecutable.addrOf 242 ∧ ∃ V', OX t P st split V0 V' m.data)
        ⟨s, ntcProg.toExecutable.addrOf 1⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  intro d
  induction d with
  | zero =>
    intro q V s hd hqe hH hci
    have kN : ∀ (V : BV) (md : MachineData), FN t P st split V0 V q md →
        Eventually (step1 ntcProg.toExecutable) (fun m =>
          m.pc = ntcProg.toExecutable.addrOf 242 ∧ ∃ V', OX t P st split V0 V' m.data)
          ⟨md, ntcProg.toExecutable.addrOf 238⟩ := fun V md hN =>
      ev_post (fn_step t P st split V0 V q md hF hcell hqe hce hN) fun m hm => by
        rcases hm with ⟨_, h, _⟩ | ⟨h1, h2⟩
        · exfalso; omega
        · exact ⟨h1, _, h2⟩
    refine ev_bind (fh_body t P st split V0 V q s hF hv hH) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, _, hN⟩ | ⟨c, hc, hpc, hI⟩) <;> simp only at hpc <;> subst hpc
    · exact kN V md hN
    · refine ev_bind (nb_loop t P st split V0 hF hv q _ 0 c V md hc rfl hI hci) ?_
      rintro ⟨md2, mpc2⟩ ⟨hpc2, V2, hN2⟩
      simp only at hpc2 hN2
      subst hpc2
      exact kN V2 md2 hN2
  | succ d ih =>
    intro q V s hd hqe hH hci
    have hq := hH.hq
    have hsq := hH.hsq
    have hcD := cinv_next P.G hsq (cinv_upto P.G (withScrX_valid hv V0.w3) hn hq hci _ (Nat.le_refl _))
    have kN : ∀ (V : BV) (md : MachineData), FN t P st split V0 V q md →
        Eventually (step1 ntcProg.toExecutable) (fun m =>
          m.pc = ntcProg.toExecutable.addrOf 242 ∧ ∃ V', OX t P st split V0 V' m.data)
          ⟨md, ntcProg.toExecutable.addrOf 238⟩ := by
      intro V md hN
      refine ev_bind (fn_step t P st split V0 V q md hF hcell hqe hce hN) ?_
      rintro ⟨md2, mpc2⟩ (⟨hpc2, hle, hH2⟩ | ⟨hpc2, hX⟩)
      · simp only at hpc2 hH2
        subst hpc2
        exact ih (q + 1) _ md2 (by omega) hle hH2 hcD
      · exact .done _ ⟨hpc2, _, hX⟩
    refine ev_bind (fh_body t P st split V0 V q s hF hv hH) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, _, hN⟩ | ⟨c, hc, hpc, hI⟩) <;> simp only at hpc <;> subst hpc
    · exact kN V md hN
    · refine ev_bind (nb_loop t P st split V0 hF hv q _ 0 c V md hc rfl hI hci) ?_
      rintro ⟨md2, mpc2⟩ ⟨hpc2, V2, hN2⟩
      simp only at hpc2 hN2
      subst hpc2
      exact kN V2 md2 hN2

end

/-- **`t3s_ntc4`'s body**, for any placement of the slice (cf. `T3NtCount.nt_body`). -/
theorem nt_body [WellFormedLayout ntcProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (V0 V : BV) (q : Nat) (s : MachineData)
    (hF : Fixed t P) (hv : st.Valid P.level)
    (hcell : Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split))
    (hce : (withScrX st V0.w3).cellend[split]! < P.n)
    (hqe : q ≤ (withScrX st V0.w3).cellend[split]!)
    (hO : OH t P st split V0 V q s) (hci : CInv P.G (sX P st V0.w3) split q 0) :
    Eventually (step1 ntcProg.toExecutable) (fun m =>
      m.pc = ntcProg.toExecutable.addrOf 242 ∧ ∃ V', OX t P st split V0 V' m.data)
      ⟨s, ntcProg.toExecutable.addrOf 0⟩ := by
  refine ev_bind (fh_entry t P st split V0 V q s hO) ?_
  rintro ⟨md, mpc⟩ ⟨hpc, hH⟩
  simp only at hpc hH
  subst hpc
  exact fh_loop t P st split V0 hF hv hcell hce _ q V md rfl hqe hH hci

/-- The trap is directive 242 of `ntcProg`, a `.word 5` in the slot of the exit `jmp`. -/
theorem ntcProg_trap : ntcProg[242]? = some (Kraken.Directive.word 5 (ConstExpr.int64 0)) := by
  decide +kernel

theorem ntcProg_length : ntcProg.length = 435 := by decide +kernel

end Track4.Sp.Fn.T3NtCount4
