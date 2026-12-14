import Track4.Sp.Fn.T3NtCount.Entry
import Track4.Sp.Fn.T3NtCount.Test0
import Track4.Sp.Fn.T3NtCount.Test1
import Track4.Sp.Fn.T3NtCount.Hit
import Track4.Sp.Fn.T3NtCount.Touch0
import Track4.Sp.Fn.T3NtCount.Touch1
import Track4.Sp.Fn.T3NtCount.Tail

/-!
# `t3s_ntcount`: the loops

Compositions of the step lemmas, as `NtCntL` composes gcc's: `cl_loop0/1` (the first-touch
clearing at each half), `nb_one0/1` (one neighbour at each half), `nb_loop` (a position's
neighbours, both halves at once), `fh_loop` (the positions of the splitter cell, 2 → 45).
The ghost invariant is `CInv` (`NtCntP`).
-/

namespace Track4.Sp.Fn.T3NtCount
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.RefineSg

section
variable [WellFormedLayout ntProg]
variable (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 : BV)

theorem cl_loop0 (hF : Fixed t P) (hv : st.Valid P.level) (q r j k : Nat) :
    ∀ (d p : Nat) (V : BV) (s : MachineData), (sX P st V0.w3).cellend[k]! - p = d →
      FL t P st split V0 V q r 0 j k p s →
      Eventually (step1 ntProg.toExecutable) (fun m =>
        m.pc = ntProg.toExecutable.addrOf 26 ∧
          ∃ V', FJ t P st split V0 V' q r 0 (dF P st V0.w3 split q r k) j m.data)
        ⟨s, ntProg.toExecutable.addrOf 51⟩ := by
  intro d
  induction d with
  | zero =>
    intro p V s hd hL
    refine ev_post (fl_step0 t P st split V0 V q r j k p s hF hv hL) ?_
    rintro m (⟨_, hL'⟩ | ⟨hpc, hJ⟩)
    · exfalso; have := hL'.hpe; omega
    · exact ⟨hpc, _, hJ⟩
  | succ d ih =>
    intro p V s hd hL
    refine ev_bind (fl_step0 t P st split V0 V q r j k p s hF hv hL) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, hL'⟩ | ⟨hpc, hJ⟩)
    · simp only at hpc hL'
      subst hpc
      exact ih (p + 1) _ md (by omega) hL'
    · exact .done _ ⟨hpc, _, hJ⟩

theorem cl_loop1 (hF : Fixed t P) (hv : st.Valid P.level) (q r j k : Nat) :
    ∀ (d p : Nat) (V : BV) (s : MachineData), (sX P st V0.w3).cellend[k]! - p = d →
      FL t P st split V0 V q r 1 j k p s →
      Eventually (step1 ntProg.toExecutable) (fun m =>
        m.pc = ntProg.toExecutable.addrOf 35 ∧
          ∃ V', FJ t P st split V0 V' q r 1 (dF P st V0.w3 split q r k) j m.data)
        ⟨s, ntProg.toExecutable.addrOf 63⟩ := by
  intro d
  induction d with
  | zero =>
    intro p V s hd hL
    refine ev_post (fl_step1 t P st split V0 V q r j k p s hF hv hL) ?_
    rintro m (⟨_, hL'⟩ | ⟨hpc, hJ⟩)
    · exfalso; have := hL'.hpe; omega
    · exact ⟨hpc, _, hJ⟩
  | succ d ih =>
    intro p V s hd hL
    refine ev_bind (fl_step1 t P st split V0 V q r j k p s hF hv hL) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, hL'⟩ | ⟨hpc, hJ⟩)
    · simp only at hpc hL'
      subst hpc
      exact ih (p + 1) _ md (by omega) hL'
    · exact .done _ ⟨hpc, _, hJ⟩

theorem nb_one0 (hF : Fixed t P) (hv : st.Valid P.level) (q r : Nat) (V : BV) (s : MachineData)
    (hI : FI t P st split V0 V q r 0 s) (hci : CInv P.G (sX P st V0.w3) split q r) :
    Eventually (step1 ntProg.toExecutable) (fun m =>
      m.pc = ntProg.toExecutable.addrOf 28 ∧ ∃ V', FI t P st split V0 V' q (r + 1) 1 m.data)
      ⟨s, ntProg.toExecutable.addrOf 19⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  have hci' := cinv_step P.G (withScrX_valid hv V0.w3) hn hI.hq hI.hr hci
  have kJ : ∀ (V : BV) (md : MachineData) (j : Nat) (d : CS),
      FJ t P st split V0 V q r 0 d j md →
      Eventually (step1 ntProg.toExecutable) (fun m =>
        m.pc = ntProg.toExecutable.addrOf 28 ∧ ∃ V', FI t P st split V0 V' q (r + 1) 1 m.data)
        ⟨md, ntProg.toExecutable.addrOf 26⟩ := fun V md j d hJ =>
    ev_post (fj_step0 t P st split V0 V q r d j md hF hv hJ) fun m ⟨h1, h2⟩ => ⟨h1, _, h2⟩
  refine ev_bind (fi_a0 t P st split V0 V q r s hF hv hI hci') ?_
  rintro ⟨md, mpc⟩ (⟨hpc, hK⟩ | ⟨hpc, j, hJ⟩ | ⟨hpc, j, k, hM⟩) <;> simp only at hpc <;> subst hpc
  · exact .done _ ⟨rfl, _, hK⟩
  · exact kJ V md j _ hJ
  · refine ev_bind (fm_step0 t P st split V0 V q r j k md hF hM) ?_
    rintro ⟨md2, mpc2⟩ ⟨hpc2, hL⟩
    simp only at hpc2 hL
    subst hpc2
    refine ev_bind (cl_loop0 t P st split V0 hF hv q r j k _ k _ md2 rfl hL) ?_
    rintro ⟨md3, mpc3⟩ ⟨hpc3, V3, hJ3⟩
    simp only at hpc3 hJ3
    subst hpc3
    exact kJ V3 md3 j _ hJ3

theorem nb_one1 (hF : Fixed t P) (hv : st.Valid P.level) (q r : Nat) (V : BV) (s : MachineData)
    (hI : FI t P st split V0 V q r 1 s) (hci : CInv P.G (sX P st V0.w3) split q r) :
    Eventually (step1 ntProg.toExecutable) (fun m =>
      m.pc = ntProg.toExecutable.addrOf 37 ∧ ∃ V', FS t P st split V0 V' q r m.data)
      ⟨s, ntProg.toExecutable.addrOf 28⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  have hci' := cinv_step P.G (withScrX_valid hv V0.w3) hn hI.hq hI.hr hci
  have kJ : ∀ (V : BV) (md : MachineData) (j : Nat) (d : CS),
      FJ t P st split V0 V q r 1 d j md →
      Eventually (step1 ntProg.toExecutable) (fun m =>
        m.pc = ntProg.toExecutable.addrOf 37 ∧ ∃ V', FS t P st split V0 V' q r m.data)
        ⟨md, ntProg.toExecutable.addrOf 35⟩ := fun V md j d hJ =>
    ev_post (fj_step1 t P st split V0 V q r d j md hF hv hJ) fun m ⟨h1, h2⟩ => ⟨h1, _, h2⟩
  refine ev_bind (fi_a1 t P st split V0 V q r s hF hv hI hci') ?_
  rintro ⟨md, mpc⟩ (⟨hpc, hK⟩ | ⟨hpc, j, hJ⟩ | ⟨hpc, j, k, hM⟩) <;> simp only at hpc <;> subst hpc
  · exact .done _ ⟨rfl, _, hK⟩
  · exact kJ V md j _ hJ
  · refine ev_bind (fm_step1 t P st split V0 V q r j k md hF hM) ?_
    rintro ⟨md2, mpc2⟩ ⟨hpc2, hL⟩
    simp only at hpc2 hL
    subst hpc2
    refine ev_bind (cl_loop1 t P st split V0 hF hv q r j k _ k _ md2 rfl hL) ?_
    rintro ⟨md3, mpc3⟩ ⟨hpc3, V3, hJ3⟩
    simp only at hpc3 hJ3
    subst hpc3
    exact kJ V3 md3 j _ hJ3

/-- A position's neighbours from either half, to `.Ln_next` (41). -/
theorem nb_loop (hF : Fixed t P) (hv : st.Valid P.level) (q : Nat) :
    ∀ d : Nat,
      (∀ (r : Nat) (V : BV) (s : MachineData), dg P st V0.w3 q - r = d →
        FI t P st split V0 V q r 0 s → CInv P.G (sX P st V0.w3) split q r →
        Eventually (step1 ntProg.toExecutable) (fun m =>
          m.pc = ntProg.toExecutable.addrOf 41 ∧ ∃ V', FN t P st split V0 V' q m.data)
          ⟨s, ntProg.toExecutable.addrOf 19⟩) ∧
      (∀ (r : Nat) (V : BV) (s : MachineData), dg P st V0.w3 q - r = d →
        FI t P st split V0 V q r 1 s → CInv P.G (sX P st V0.w3) split q r →
        Eventually (step1 ntProg.toExecutable) (fun m =>
          m.pc = ntProg.toExecutable.addrOf 41 ∧ ∃ V', FN t P st split V0 V' q m.data)
          ⟨s, ntProg.toExecutable.addrOf 28⟩) := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  intro d
  induction d with
  | zero =>
    refine ⟨fun r V s hd hI _ => ?_, fun r V s hd hI _ => ?_⟩ <;>
    · exfalso
      have h1 : r < dg P st V0.w3 q := hI.hr
      omega
  | succ d ih =>
    refine ⟨fun r V s hd hI hci => ?_, fun r V s hd hI hci => ?_⟩
    · refine ev_bind (nb_one0 t P st split V0 hF hv q r V s hI hci) ?_
      rintro ⟨md, mpc⟩ ⟨hpc, V', hI'⟩
      simp only at hpc hI'
      subst hpc
      exact ih.2 (r + 1) V' md (by omega) hI'
        (cinv_step P.G (withScrX_valid hv V0.w3) hn hI.hq hI.hr hci)
    · refine ev_bind (nb_one1 t P st split V0 hF hv q r V s hI hci) ?_
      rintro ⟨md, mpc⟩ ⟨hpc, V', hS⟩
      simp only at hpc hS
      subst hpc
      have hci' := cinv_step P.G (withScrX_valid hv V0.w3) hn hI.hq hI.hr hci
      refine ev_bind (fs_step t P st split V0 V' q r md hv hS) ?_
      rintro ⟨md2, mpc2⟩ (⟨hpc2, hI2⟩ | ⟨hpc2, hN⟩)
      · simp only at hpc2 hI2
        subst hpc2
        exact ih.1 (r + 1) V' md2 (by omega) hI2 hci'
      · exact .done _ ⟨hpc2, _, hN⟩

/-- **The positions of the splitter cell** (2 → the trap at 45, `OX`). -/
theorem fh_loop (hF : Fixed t P) (hv : st.Valid P.level)
    (hcell : Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split))
    (hce : (withScrX st V0.w3).cellend[split]! < P.n) :
    ∀ (d q : Nat) (V : BV) (s : MachineData), (withScrX st V0.w3).cellend[split]! - q = d →
      q ≤ (withScrX st V0.w3).cellend[split]! → FH t P st split V0 V q s →
      CInv P.G (sX P st V0.w3) split q 0 →
      Eventually (step1 ntProg.toExecutable) (fun m =>
        m.pc = ntProg.toExecutable.addrOf 45 ∧ ∃ V', OX t P st split V0 V' m.data)
        ⟨s, ntProg.toExecutable.addrOf 2⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  intro d
  induction d with
  | zero =>
    intro q V s hd hqe hH hci
    have kN : ∀ (V : BV) (md : MachineData), FN t P st split V0 V q md →
        Eventually (step1 ntProg.toExecutable) (fun m =>
          m.pc = ntProg.toExecutable.addrOf 45 ∧ ∃ V', OX t P st split V0 V' m.data)
          ⟨md, ntProg.toExecutable.addrOf 41⟩ := fun V md hN =>
      ev_post (fn_step t P st split V0 V q md hF hcell hqe hce hN) fun m hm => by
        rcases hm with ⟨_, h, _⟩ | ⟨h1, h2⟩
        · exfalso; omega
        · exact ⟨h1, _, h2⟩
    refine ev_bind (fh_body t P st split V0 V q s hF hv hH) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, _, hN⟩ | ⟨hpc, hI⟩ | ⟨hpc, hI⟩) <;> simp only at hpc <;> subst hpc
    · exact kN V md hN
    · refine ev_bind ((nb_loop t P st split V0 hF hv q _).1 0 _ md rfl hI hci) ?_
      rintro ⟨md2, mpc2⟩ ⟨hpc2, V2, hN2⟩
      simp only at hpc2 hN2
      subst hpc2
      exact kN V2 md2 hN2
    · refine ev_bind ((nb_loop t P st split V0 hF hv q _).2 0 _ md rfl hI hci) ?_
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
        Eventually (step1 ntProg.toExecutable) (fun m =>
          m.pc = ntProg.toExecutable.addrOf 45 ∧ ∃ V', OX t P st split V0 V' m.data)
          ⟨md, ntProg.toExecutable.addrOf 41⟩ := by
      intro V md hN
      refine ev_bind (fn_step t P st split V0 V q md hF hcell hqe hce hN) ?_
      rintro ⟨md2, mpc2⟩ (⟨hpc2, hle, hH2⟩ | ⟨hpc2, hX⟩)
      · simp only at hpc2 hH2
        subst hpc2
        exact ih (q + 1) _ md2 (by omega) hle hH2 hcD
      · exact .done _ ⟨hpc2, _, hX⟩
    refine ev_bind (fh_body t P st split V0 V q s hF hv hH) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, _, hN⟩ | ⟨hpc, hI⟩ | ⟨hpc, hI⟩) <;> simp only at hpc <;> subst hpc
    · exact kN V md hN
    · refine ev_bind ((nb_loop t P st split V0 hF hv q _).1 0 _ md rfl hI hci) ?_
      rintro ⟨md2, mpc2⟩ ⟨hpc2, V2, hN2⟩
      simp only at hpc2 hN2
      subst hpc2
      exact kN V2 md2 hN2
    · refine ev_bind ((nb_loop t P st split V0 hF hv q _).2 0 _ md rfl hI hci) ?_
      rintro ⟨md2, mpc2⟩ ⟨hpc2, V2, hN2⟩
      simp only at hpc2 hN2
      subst hpc2
      exact kN V2 md2 hN2

end
end Track4.Sp.Fn.T3NtCount
