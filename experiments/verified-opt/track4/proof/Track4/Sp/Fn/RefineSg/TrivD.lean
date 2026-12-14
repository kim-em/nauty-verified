import Track4.Sp.Fn.RefineSg.TrivC2

/-!
# `refine_sg`'s trivial pass, part D: the whole scan (804-821)

`ts_loop`: from the scan head with `k` edges done to the scan's end (822).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)

section
variable [WellFormedLayout refineSgProg]

theorem ts_loop (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (hF : Fixed t P)
    (hv : st.Valid P.level) (hq : split < P.n) (d : Nat) :
    ∀ (k : Nat) (V : BV) (s : MachineData), P.g.degree st.lab[split]! = k + d + 1 →
      TS t P st split V k s →
      Eventually (step1 refineSgProg.toExecutable) (fun m =>
        m.pc = refineSgProg.toExecutable.addrOf (min 822 1555) ∧ ∃ V', TE t P st split V' m.data)
        ⟨s, refineSgProg.toExecutable.addrOf 804⟩ := by
  induction d with
  | zero =>
    intro k V s hd hT
    have hq_cont : ∀ V1 s1, TQ t P st split V1 k s1 →
        Eventually (step1 refineSgProg.toExecutable) (fun m =>
          m.pc = refineSgProg.toExecutable.addrOf (min 822 1555) ∧ ∃ V', TE t P st split V' m.data)
          ⟨s1, refineSgProg.toExecutable.addrOf 818⟩ := by
      intro V1 s1 hQ
      refine eventually_trans _ _ _ _ (ts_q t P st split V1 k s1 hF hv hq hQ) ?_
      rintro ⟨s2, pc2⟩ (⟨hpc, hT2⟩ | ⟨hpc, -, hE⟩)
      · exact absurd hT2.hk (by omega)
      · exact .done _ ⟨hpc, V1, hE⟩
    refine eventually_trans _ _ _ _ (ts_a t P st split V k s hF hv hq hT) ?_
    rintro ⟨s1, pc1⟩ (⟨hpc, hQ⟩ | ⟨hpc, hM⟩)
    · simp only at hpc; subst hpc; exact hq_cont _ _ hQ
    · simp only at hpc; subst hpc
      refine eventually_trans _ _ _ _ (ts_m t P st split _ k s1 hF hv hq hM) ?_
      rintro ⟨s2, pc2⟩ ⟨hpc, V2, hQ⟩
      simp only at hpc; subst hpc; exact hq_cont _ _ hQ
  | succ d ih =>
    intro k V s hd hT
    have hq_cont : ∀ V1 s1, TQ t P st split V1 k s1 →
        Eventually (step1 refineSgProg.toExecutable) (fun m =>
          m.pc = refineSgProg.toExecutable.addrOf (min 822 1555) ∧ ∃ V', TE t P st split V' m.data)
          ⟨s1, refineSgProg.toExecutable.addrOf 818⟩ := by
      intro V1 s1 hQ
      refine eventually_trans _ _ _ _ (ts_q t P st split V1 k s1 hF hv hq hQ) ?_
      rintro ⟨s2, pc2⟩ (⟨hpc, hT2⟩ | ⟨hpc, hkd, hE⟩)
      · simp only at hpc; subst hpc; exact ih (k + 1) V1 s2 (by omega) hT2
      · exact absurd hkd (by omega)
    refine eventually_trans _ _ _ _ (ts_a t P st split V k s hF hv hq hT) ?_
    rintro ⟨s1, pc1⟩ (⟨hpc, hQ⟩ | ⟨hpc, hM⟩)
    · simp only at hpc; subst hpc; exact hq_cont _ _ hQ
    · simp only at hpc; subst hpc
      refine eventually_trans _ _ _ _ (ts_m t P st split _ k s1 hF hv hq hM) ?_
      rintro ⟨s2, pc2⟩ ⟨hpc, V2, hQ⟩
      simp only at hpc; subst hpc; exact hq_cont _ _ hQ

end
end Track4.Sp.Fn.RefineSg
