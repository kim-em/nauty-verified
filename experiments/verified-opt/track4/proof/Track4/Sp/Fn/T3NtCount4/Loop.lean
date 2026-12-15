import Track4.Sp.Fn.T3NtCount4.Hit
import Track4.Sp.Fn.T3NtCount4.Touch
import Track4.Sp.Fn.T3NtCount4.Tail

/-!
# `t3s_ntc4`: the loops

`cl_loop c` (the first-touch clearing at copy `c`), `nb_one c` (one neighbour at copy `c`, any
`c < 16`), `nb_loop` (a position's neighbours from any copy: induction on the neighbours left,
copy `c < 15` going on to copy `c + 1` without a step, copy 15 through the loop end `fs_step`).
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

theorem cl_loop (hF : Fixed t P) (hv : st.Valid P.level) (q r c : Nat) (hc : c < 16) (j k : Nat) :
    ∀ (d p : Nat) (V : BV) (s : MachineData), (sX P st V0.w3).cellend[k]! - p = d →
      GL t P st split V0 V q r c j k p s →
      Eventually (step1 ntcProg.toExecutable) (fun m =>
        m.pc = ntcProg.toExecutable.addrOf (hIx c) ∧
          ∃ V', GJ t P st split V0 V' q r c (dF P st V0.w3 split q r k) j m.data)
        ⟨s, ntcProg.toExecutable.addrOf (zI c)⟩ := by
  intro d
  induction d with
  | zero =>
    intro p V s hd hL
    refine ev_post (fl_step t P st split V0 V q r c hc j k p s hF hv hL) ?_
    rintro m (⟨_, hL'⟩ | ⟨hpc, hJ⟩)
    · exfalso; have := hL'.hpe; omega
    · exact ⟨hpc, _, hJ⟩
  | succ d ih =>
    intro p V s hd hL
    refine ev_bind (fl_step t P st split V0 V q r c hc j k p s hF hv hL) ?_
    rintro ⟨md, mpc⟩ (⟨hpc, hL'⟩ | ⟨hpc, hJ⟩)
    · simp only at hpc hL'
      subst hpc
      exact ih (p + 1) _ md (by omega) hL'
    · exact .done _ ⟨hpc, _, hJ⟩

theorem nb_one (hF : Fixed t P) (hv : st.Valid P.level) (q r c : Nat) (hc : c < 16) (V : BV)
    (s : MachineData) (hI : GI t P st split V0 V q r c s)
    (hci : CInv P.G (sX P st V0.w3) split q r) :
    Eventually (step1 ntcProg.toExecutable) (fun m =>
      m.pc = ntcProg.toExecutable.addrOf (sI (c + 1)) ∧ ∃ V', GS t P st split V0 V' q r c m.data)
      ⟨s, ntcProg.toExecutable.addrOf (sI c)⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  have hci' := cinv_step P.G (withScrX_valid hv V0.w3) hn hI.hq hI.hr hci
  have kJ : ∀ (V : BV) (md : MachineData) (j : Nat) (d : CS),
      GJ t P st split V0 V q r c d j md →
      Eventually (step1 ntcProg.toExecutable) (fun m =>
        m.pc = ntcProg.toExecutable.addrOf (sI (c + 1)) ∧ ∃ V', GS t P st split V0 V' q r c m.data)
        ⟨md, ntcProg.toExecutable.addrOf (hIx c)⟩ := fun V md j d hJ =>
    ev_post (fj_step t P st split V0 V q r c hc d j md hF hv hJ) fun m ⟨h1, h2⟩ => ⟨h1, _, h2⟩
  refine ev_bind (fi_a t P st split V0 V q r c hc s hF hv hI hci') ?_
  rintro ⟨md, mpc⟩ (⟨hpc, hK⟩ | ⟨hpc, j, hJ⟩ | ⟨hpc, j, k, hM⟩) <;> simp only at hpc <;> subst hpc
  · exact .done _ ⟨rfl, _, hK⟩
  · exact kJ V md j _ hJ
  · refine ev_bind (fm_step t P st split V0 V q r c hc j k md hF hM) ?_
    rintro ⟨md2, mpc2⟩ ⟨hpc2, hL⟩
    simp only at hpc2 hL
    subst hpc2
    refine ev_bind (cl_loop t P st split V0 hF hv q r c hc j k _ k _ md2 rfl hL) ?_
    rintro ⟨md3, mpc3⟩ ⟨hpc3, V3, hJ3⟩
    simp only at hpc3 hJ3
    subst hpc3
    exact kJ V3 md3 j _ hJ3

/-- A position's neighbours from any copy `c`, to `.Ln_next` (238). -/
theorem nb_loop (hF : Fixed t P) (hv : st.Valid P.level) (q : Nat) :
    ∀ (d r c : Nat) (V : BV) (s : MachineData), c < 16 → dg P st V0.w3 q - r = d →
      GI t P st split V0 V q r c s → CInv P.G (sX P st V0.w3) split q r →
      Eventually (step1 ntcProg.toExecutable) (fun m =>
        m.pc = ntcProg.toExecutable.addrOf 238 ∧ ∃ V', FN t P st split V0 V' q m.data)
        ⟨s, ntcProg.toExecutable.addrOf (sI c)⟩ := by
  have hn : P.n < 2 ^ 31 := by have := hF.nm.nlt; omega
  intro d
  induction d with
  | zero =>
    intro r c V s _ hd hI _
    exfalso
    have h1 : r < dg P st V0.w3 q := hI.hr
    omega
  | succ d ih =>
    intro r c V s hc hd hI hci
    have hci' := cinv_step P.G (withScrX_valid hv V0.w3) hn hI.hq hI.hr hci
    have hrow : off P st q + r < 2 ^ 40 := by
      obtain ⟨hei, -⟩ := nbr_bounds (V0w := V0.w3) hv hI.hq hI.hr
      have := (sg_bounds hI.nc.at_.mem).ndeLt; show P.G.offsets[st.lab[q]!]! + r < 2 ^ 40; omega
    refine ev_bind (nb_one t P st split V0 hF hv q r c hc V s hI hci) ?_
    rintro ⟨md, mpc⟩ ⟨hpc, V', hS⟩
    simp only at hpc hS
    subst hpc
    rcases Nat.lt_or_ge c 15 with hc15 | hc15
    · exact ih (r + 1) (c + 1) V' md (by omega) (by omega) (hS.next hc15 hrow) hci'
    · obtain rfl : c = 15 := by omega
      refine ev_bind (fs_step t P st split V0 V' q r md hv hS) ?_
      rintro ⟨md2, mpc2⟩ (⟨hpc2, hI2⟩ | ⟨hpc2, hN⟩)
      · simp only at hpc2 hI2
        subst hpc2
        exact ih (r + 1) 0 V' md2 (by omega) (by omega) hI2 hci'
      · exact .done _ ⟨hpc2, _, hN⟩

end
end Track4.Sp.Fn.T3NtCount4
