import Track4.Sp.Fn.Search.SInv
import NautyVerified.Spec.SparseSweepOk
import HexGraphIso.Nauty.Sparse.PolicyScratch
import HexGraphIso.Nauty.Sparse.ReturnOrigin
import HexGraphIso.Nauty.Policy.Filters
import Track4.Fn.Search.Firstpath.ShortPure
import Track4.Shared.Fn.Search.Sweep

/-!
# The sparse sweep: node/sweep unfoldings and the sweep invariants (hand-maintained)

The sparse counterpart of `Track4/Fn/Search/Sweep.lean` (namespace `Track4SpSweep`, which the
port script substitutes for `Track4Sweep`). The node post is `hexNode` = `Generic.node` at
`Sparse.policy`, so the dense `firstChild`/`sweep_true_*`/`node_true_succ` become the
policy's (`Track4Sweep.firstChildG`, `sweep_true_someG`, `node_true_succG` of the dense file,
which are policy-generic), written in the dense text with the policy's `child`, `recover` and
`afterSweep` (`childP`, `recoverP`, `afterSweepP`: HexGraphIso's, then `Storage.invalidate` /
the group order; equal to HexGraphIso's up to `Same`, so `NautyStatics` does not see the
difference: `NautyStatics_childP`, `NautyStatics_recoverP`, `NautyStatics_afterSweepP`).

* Section 1: verbatim copy of Clight `NautyVerified/Proofs/Search/Node/SparseOk.lean`
  (CompCert-free; only the namespace differs): `sparse_sweepOff_next`, `sparse_sweepFirst_next`.
* Section 2: the dense names (`firstChild`, `sweep_true_none/some`, `node_true_succ`,
  `SweepOkFirst`, `nodeOk_sweepFirst`, `sweepOkFirst_child`, `sweepOkFirst_next`).

`SweepOkFirst` is `SparseSweepFirst` plus the scratch bound `Sparse.Scratch.Bounded` (the third
conjunct of `sparseNodeOk`, kept by `Sparse.node_bounded` and the `*_inv` lemmas).
-/

/-! # Section 1: Clight `Node/SparseOk.lean` (verbatim) -/


namespace Track4SpSweep
open Track4Sweep (firstChildG otherChildG)
open Track4.Sp.NautyState (nautyInf)

open Hex.GraphIso.Nauty
open NautyVerified.Spec.SearchInf

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n k : Nat}

local notation "SState" => Hex.GraphIso.Nauty.Sparse.State

theorem sparse_recover_gcaFirst (inf level : Nat) (st : SState n) :
    ((Sparse.policy (n := n)).recover inf level st).gcaFirst = st.gcaFirst := by
  change (recoverLevels level (recoverPtn inf level st)).gcaFirst = st.gcaFirst
  unfold recoverLevels recoverPtn
  simp only [Id.run_bind, Id.run_pure, apply_ite Id.run, apply_ite SearchState.gcaFirst, ite_self]

theorem sparse_gcaSw_recover {inf level : Nat} {st : SState n} (h : st.gcaFirst ≤ level) :
    GcaSw level ((Sparse.policy (n := n)).recover inf level st) := by
  refine ⟨by rw [sparse_recover_gcaFirst]; exact h, recover_canon_le (inf := inf) level st, ?_⟩
  show (Hex.GraphIso.Nauty.recover inf level st).noncheaplevel ≤ level + 1
  rw [recover_noncheap]; split <;> omega

/-- The continuation of a sparse sweep after a child: the recovered state of a
pruned cell is in `SparseSweepOff₀`. -/
theorem sparse_recover_sweepOff₀ {G : Hex.GraphIso.Sparse.Colored n k} {level numcells tc tv : Nat}
    {cell cell' : VSet n} {st₀ s9 : SState n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) (t : Array Int)
    (hlevel : 1 ≤ level) (hok : Sparse.Ready G level numcells st₀) (htarget : Generic.Target Sparse.State.frame level tc cell st₀)
    (hout : Sparse.FrameOut G level level st₀ s9) (hi9 : InvS s9) (last : Nat) (hd9 : Depth last s9)
    (ha9 : AgreeTo (last + 1) t s9.firsttc) (hsub : ∀ v, cell'.mem v = true → cell.mem v = true) :
    SparseSweepOff₀ G level numcells tc cell' (cell'.nextElem (some tv))
      ((Sparse.policy (n := n)).recover nautyInf level (twG (phi (n + 2) nautyInfinity) t s9)) := by
  have hln := sparse_level_le hok
  have D := Sparse.depthPolicy (.ofGraph G.graph) (n + 2) 100 last
  have F := Sparse.referencePolicy (.ofGraph G.graph) (n + 2) 100
  have hr := hok.recover hn0 hlevel hout
  have hrd := D.recover level s9 hd9
  have hrf := F.recover level s9
  have hri : InvS ((Sparse.policy (n := n)).recover (n + 2) level s9) := by
    refine ⟨?_, by rw [(reference_fields hrf).2]; exact hi9.2.1,
      (leafI_recover hi9.2.2 (n + 2) level).congr rfl rfl rfl rfl rfl rfl⟩
    show (Hex.GraphIso.Nauty.recover (n + 2) level s9).noncheaplevel ≤ n + 1
    rw [recover_noncheap]; split <;> omega
  rw [sparse_recover_twG t level s9 (by omega) (Nat.lt_trans (by omega : level < n + 2) hn)]
  exact ⟨t, _, rfl, hlevel, hr.1, (htarget.subset hsub).of_out hr.2.effect,
    fun v hv => VSet.nextElem_mem hv, hri, last, hrd, by rw [(reference_fields hrf).1]; exact ha9⟩

/-- A child step of an off-path sparse sweep that does not end it keeps `SparseSweepOff`. -/
theorem sparse_sweepOff_next {G : Hex.GraphIso.Sparse.Colored n k} {level numcells tc tv1 tv : Nat}
    {cell : VSet n} {st : SState n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : SparseSweepOff G level numcells tc cell (some tv) st) (fuel : Nat)
    (hdone : (otherChildG (.ofGraph G.graph : Sparse.Graph n) nautyInf 100 fuel level numcells tc tv1 tv
      cell st).1 = .done) :
    SparseSweepOff G level numcells tc
      (otherChildG (.ofGraph G.graph : Sparse.Graph n) nautyInf 100 fuel level numcells tc tv1 tv cell st).2.1
      ((otherChildG (.ofGraph G.graph : Sparse.Graph n) nautyInf 100 fuel level numcells tc tv1 tv cell
        st).2.1.nextElem (some tv))
      (otherChildG (.ofGraph G.graph : Sparse.Graph n) nautyInf 100 fuel level numcells tc tv1 tv cell st).2.2 := by
  obtain ⟨⟨t, st₀, rfl, hlevel, hok, htarget, hcur, hinv, last, hd, ha⟩, hs, hg⟩ := h
  have htv := hcur tv rfl
  have hln := sparse_level_le hok
  have D := Sparse.depthPolicy (.ofGraph G.graph) (n + 2) 100 last
  have F := Sparse.referencePolicy (.ofGraph G.graph) (n + 2) 100
  have hch := hok.child hn0 hlevel false htarget htv
  have hcd := D.child false level tc tv st₀ hd
  have hcf := F.child false level tc tv st₀
  have hci : InvS ((Sparse.policy (n := n)).child false level tc tv st₀) := ⟨hinv.1, hinv.2.1,
    (leafI_child hinv.2.2 false level tc tv (fun h => absurd h (by decide))).congr rfl rfl rfl rfl rfl rfl⟩
  have hpost := Generic.node_sound (sparseInfPolicy (G := G) (tcLevel := 100) (B := nautyInfinity) hn0 hn)
    false fuel (level + 1) (numcells + 1) ((Sparse.policy (n := n)).child false level tc tv st₀)
    ⟨by omega, hch⟩
  obtain ⟨hdreach, himp⟩ := hpost
  obtain ⟨hoff, -⟩ := himp hci
  have hac : AgreeTo (last + 1) t ((Sparse.policy (n := n)).child false level tc tv st₀).firsttc := by
    rw [(reference_fields hcf).1]; exact ha
  obtain ⟨heq, hdd, hfd, hinvd⟩ := hoff rfl last t hcd hac
  have hsc : Sparse.Store G.graph ((Sparse.policy (n := n)).child false level tc tv st₀) :=
    (hs.child false level tc tv).congr rfl rfl rfl
  have hsd := Sparse.node_store G hn0 false 100 fuel (level + 1) (numcells + 1) _ (by omega) hch hsc
  have hgd : (Generic.node false (.ofGraph G.graph : Sparse.Graph n) (n + 2) 100 fuel (level + 1)
      (numcells + 1) ((Sparse.policy (n := n)).child false level tc tv st₀)).2.gcaFirst ≤ level := by
    rw [Sparse.node_gca]; exact hg.1
  unfold otherChildG at hdone ⊢
  rw [sparse_child_twG t false level tc tv st₀ (by omega), heq] at hdone ⊢
  generalize Generic.node false (.ofGraph G.graph : Sparse.Graph n) (n + 2) 100 fuel (level + 1)
    (numcells + 1) ((Sparse.policy (n := n)).child false level tc tv st₀) = rd
    at hdreach hdd hfd hinvd hsd hgd hdone ⊢
  obtain ⟨exit, s8⟩ := rd
  dsimp only at hdreach hdd hfd hinvd hsd hgd hdone ⊢
  simp only [Nat.add_sub_cancel] at hdreach
  let s9 : SState n := { s8 with fixedpts := s8.fixedpts.erase tv }
  have e9 : (Generic.Policy.leaveChild (n := n) tv (twG (phi (n + 2) nautyInfinity) t s8) : SState n) =
      twG (phi (n + 2) nautyInfinity) t s9 := rfl
  have hout : Sparse.FrameOut G level level st₀ s9 :=
    (hok.child_frame hn0 hlevel false htarget htv hdreach).leave tv
  have ha9 : AgreeTo (last + 1) t s9.firsttc := by
    show AgreeTo (last + 1) t s8.firsttc
    rw [hfd, (reference_fields hcf).1]; exact ha
  have hres : ∀ cell' : VSet n, (∀ v, cell'.mem v = true → cell.mem v = true) →
      SparseSweepOff G level numcells tc cell' (cell'.nextElem (some tv))
        ((Sparse.policy (n := n)).recover nautyInf level (twG (phi (n + 2) nautyInfinity) t s9)) :=
    fun cell' hsub => ⟨sparse_recover_sweepOff₀ hn0 hn t hlevel hok htarget hout hinvd last hdd ha9 hsub,
      (show Sparse.Store G.graph (twG (phi (n + 2) nautyInfinity) t s9) from
        (hsd.leave tv).congr rfl rfl rfl).recover nautyInf level, sparse_gcaSw_recover hgd⟩
  have hlong : ∀ cell' : VSet n, (∀ v, cell'.mem v = true → cell.mem v = true) →
      ∀ v, (if (tv == tv1) = true then Generic.Policy.longprune (n := n) cell'
        (twG (phi (n + 2) nautyInfinity) t s9) else cell').mem v = true → cell.mem v = true := by
    intro cell' hsub v hv
    split at hv
    · exact hsub v (Hex.GraphIso.Nauty.longprune_subset hv)
    · exact hsub v hv
  cases exit with
  | fuel => cases hdone
  | done =>
    simp only [e9] at hdone ⊢
    exact hres _ (hlong cell fun _ hv => hv)
  | unwind target short =>
    by_cases hlt : target < level
    · simp only [hlt, ite_true] at hdone; cases hdone
    · simp only [hlt, ite_false, e9] at hdone ⊢
      cases short with
      | true =>
        simp only [ite_true]
        exact hres _ (hlong _ fun v hv => Hex.GraphIso.Nauty.shortprune_subset
          (st := Sparse.State.frame (twG (phi (n + 2) nautyInfinity) t s9)) hv)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact hres _ (hlong cell fun _ hv => hv)

/-- The continuation of a first-path sparse sweep after a child: the recovered
state of a pruned cell is in `SparseSweepFirst`, past its first vertex. -/
theorem sparse_recover_sweepFirst {G : Hex.GraphIso.Sparse.Colored n k}
    {level numcells tc tv1 tv : Nat} {cell cell' : VSet n} {st₀ s9 : SState n} (hn0 : 0 < n)
    (hn : n + 2 < nautyInfinity) (t : Array Int) (hlevel : 1 ≤ level) (hle : tv1 ≤ tv)
    (hok : Sparse.Ready G level numcells st₀) (htarget : Generic.Target Sparse.State.frame level tc cell st₀)
    (hout : Sparse.FrameOut G level level st₀ s9) (hi9 : InvS s9) (last : Nat) (hd9 : Depth last s9)
    (ha9 : AgreeTo (last + 1) t s9.firsttc) (hsub : ∀ v, cell'.mem v = true → cell.mem v = true)
    (hs9 : Sparse.Store G.graph s9) (hg9 : s9.gcaFirst ≤ level) :
    SparseSweepFirst G level numcells tc tv1 cell' (cell'.nextElem (some tv))
      ((Sparse.policy (n := n)).recover nautyInf level (twG (phi (n + 2) nautyInfinity) t s9)) := by
  have hpast : ∀ v, cell'.nextElem (some tv) = some v → tv1 < v := by
    intro v hv
    have := (VSet.nextElem_eq_some_iff.mp hv).2.1
    change tv + 1 ≤ v at this
    omega
  obtain ⟨t₁, st₁, e, h1, h2, h3, h4, h5, l, h6, h7⟩ :=
    sparse_recover_sweepOff₀ (tv := tv) hn0 hn t hlevel hok htarget hout hi9 last hd9 ha9 hsub
  refine ⟨⟨t₁, st₁, e, h1, h2, h3, h4, h5, .inr ⟨fun _ v hv => hpast v hv, l, h6, h7⟩⟩,
    fun hc => absurd (hpast tv1 hc) (Nat.lt_irrefl _), fun _ _ _ => ⟨?_, ?_⟩⟩
  · exact (show Sparse.Store G.graph (twG (phi (n + 2) nautyInfinity) t s9) from
      hs9.congr rfl rfl rfl).recover nautyInf level
  · exact sparse_gcaSw_recover hg9

/-- A child step of a first-path sparse sweep that does not end it keeps `SparseSweepFirst`. -/
theorem sparse_sweepFirst_next {G : Hex.GraphIso.Sparse.Colored n k} {level numcells tc tv1 tv : Nat}
    {cell : VSet n} {st : SState n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : SparseSweepFirst G level numcells tc tv1 cell (some tv) st) (fuel : Nat)
    (hdone : (firstChildG (.ofGraph G.graph : Sparse.Graph n) nautyInf 100 fuel level numcells tc tv1 tv
      cell st).1 = .done) :
    SparseSweepFirst G level numcells tc tv1
      (firstChildG (.ofGraph G.graph : Sparse.Graph n) nautyInf 100 fuel level numcells tc tv1 tv cell st).2.1
      ((firstChildG (.ofGraph G.graph : Sparse.Graph n) nautyInf 100 fuel level numcells tc tv1 tv cell
        st).2.1.nextElem (some tv))
      (firstChildG (.ofGraph G.graph : Sparse.Graph n) nautyInf 100 fuel level numcells tc tv1 tv cell st).2.2 := by
  obtain ⟨⟨t, st₀, rfl, hlevel, hok, htarget, hcur, hinv, hph⟩, hb, hsg⟩ := h
  have htv := hcur tv rfl
  have hln := sparse_level_le hok
  have F := Sparse.referencePolicy (.ofGraph G.graph) (n + 2) 100
  have hle : tv1 ≤ tv := by
    rcases hph with ⟨hc, -⟩ | ⟨hpast, -⟩
    · exact Nat.le_of_eq (Option.some.inj hc).symm
    · exact Nat.le_of_lt (hpast rfl tv rfl)
  unfold firstChildG at hdone ⊢
  have eo : (Generic.Policy.orbit (n := n) (twG (phi (n + 2) nautyInfinity) t st₀) tv) = st₀.orbits[tv]! := rfl
  by_cases ho : (st₀.orbits[tv]! == tv) = true
  · simp only [eo, ho, ite_true] at hdone ⊢
    have hch := hok.child hn0 hlevel true htarget htv
    have hcf := F.child true level tc tv st₀
    have hci : InvS ((Sparse.policy (n := n)).child true level tc tv st₀) := ⟨hinv.1, hinv.2.1,
      (leafI_child hinv.2.2 true level tc tv (fun _ => VSet.mem_lt htv)).congr rfl rfl rfl rfl rfl rfl⟩
    rw [sparse_child_twG t true level tc tv st₀ (by omega)] at hdone ⊢
    have hpost := Generic.node_sound (sparseInfPolicy (G := G) (tcLevel := 100) (B := nautyInfinity) hn0 hn)
      (tv == tv1) fuel (level + 1) (numcells + 1) ((Sparse.policy (n := n)).child true level tc tv st₀)
      ⟨by omega, hch⟩
    obtain ⟨hdreach, himp⟩ := hpost
    obtain ⟨hoffP, hfirstP⟩ := himp hci
    rcases hph with ⟨hc, horb, ha⟩ | ⟨hpast, last, hd, ha⟩
    · -- the first child, on the first path
      have htv1 : tv = tv1 := Option.some.inj hc
      subst htv1
      simp only [beq_self_eq_true, ite_true] at hdone hoffP hfirstP hdreach ⊢
      have horbc : OrbIdS ((Sparse.policy (n := n)).child true level tc tv st₀) := fun v hv => horb v hv
      have hac : AgreeTo (level + 1 - 1) t ((Sparse.policy (n := n)).child true level tc tv st₀).firsttc := by
        rw [(reference_fields hcf).1, Nat.add_sub_cancel]; exact ha
      obtain ⟨t', heq, hph', hinvd⟩ := hfirstP trivial t horbc hac
      have hbc : ((Sparse.policy (n := n)).child true level tc tv st₀).canong.toRows =
          (Sparse.Graph.ofGraph G.graph).blank := hb rfl
      have hstore := fun hne => sparse_first_store hn0 (fuel := fuel) (tcLevel := 100) (by omega) hch horbc hbc hne
      rw [heq] at hdone ⊢
      generalize Generic.node true (.ofGraph G.graph : Sparse.Graph n) (n + 2) 100 fuel (level + 1)
        (numcells + 1) ((Sparse.policy (n := n)).child true level tc tv st₀) = rd
        at hdreach hph' hinvd hstore hdone ⊢
      obtain ⟨exit, s8⟩ := rd
      dsimp only at hdreach hph' hinvd hstore hdone ⊢
      simp only [Nat.add_sub_cancel] at hdreach
      let s9 : SState n := { afterChildFirst level tv s8 with
        fixedpts := (afterChildFirst level tv s8).fixedpts.erase tv }
      have e9 : (Generic.Policy.leaveChild (n := n) tv (Generic.Policy.afterChildFirst (n := n) level tv
          (twG (phi (n + 2) nautyInfinity) t' s8)) : SState n) = twG (phi (n + 2) nautyInfinity) t' s9 := rfl
      have hout : Sparse.FrameOut G level level st₀ s9 :=
        ((hok.child_frame hn0 hlevel true htarget htv hdreach).afterChild level tv).leave tv
      have hne : exit ≠ .fuel := by rintro rfl; cases hdone
      have hs9 : Sparse.Store G.graph s9 := ((hstore hne).afterChild level tv).leave tv
      have hg9 : s9.gcaFirst ≤ level := Nat.le_refl _
      obtain ⟨last, hd8, ha8⟩ := hph'.resolve_left hne
      cases exit with
      | fuel => cases hdone
      | done =>
        simp only [e9]
        exact sparse_recover_sweepFirst hn0 hn t' hlevel hle hok htarget hout hinvd last hd8 ha8
          (fun _ hv => hv) hs9 hg9
      | unwind target short =>
        by_cases hlt : target < level
        · simp only [hlt, ite_true] at hdone; cases hdone
        · simp only [hlt, ite_false, e9]
          cases short with
          | true =>
            simp only [ite_true]
            exact sparse_recover_sweepFirst hn0 hn t' hlevel hle hok htarget hout hinvd last hd8 ha8
              (fun v hv => Hex.GraphIso.Nauty.shortprune_subset
                (st := Sparse.State.frame (twG (phi (n + 2) nautyInfinity) t' s9)) hv) hs9 hg9
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            exact sparse_recover_sweepFirst hn0 hn t' hlevel hle hok htarget hout hinvd last hd8 ha8
              (fun _ hv => hv) hs9 hg9
    · -- a later child, off the first path
      have hlt := hpast rfl tv rfl
      have hne : (tv == tv1) = false := by simp; omega
      have hne' : tv ≠ tv1 := by omega
      obtain ⟨hs, hg⟩ := hsg tv rfl hne'
      simp only [hne, Bool.false_eq_true, ite_false] at hdone hoffP hfirstP hdreach ⊢
      have D := Sparse.depthPolicy (.ofGraph G.graph) (n + 2) 100 last
      have hcd := D.child true level tc tv st₀ hd
      have hac : AgreeTo (last + 1) t ((Sparse.policy (n := n)).child true level tc tv st₀).firsttc := by
        rw [(reference_fields hcf).1]; exact ha
      obtain ⟨heq, hdd, hfd, hinvd⟩ := hoffP trivial last t hcd hac
      have hsc : Sparse.Store G.graph ((Sparse.policy (n := n)).child true level tc tv st₀) :=
        (hs.child true level tc tv).congr rfl rfl rfl
      have hsd := Sparse.node_store G hn0 false 100 fuel (level + 1) (numcells + 1) _ (by omega) hch hsc
      have hgd : (Generic.node false (.ofGraph G.graph : Sparse.Graph n) (n + 2) 100 fuel (level + 1)
          (numcells + 1) ((Sparse.policy (n := n)).child true level tc tv st₀)).2.gcaFirst ≤ level := by
        rw [Sparse.node_gca]; exact hg.1
      rw [heq] at hdone ⊢
      generalize Generic.node false (.ofGraph G.graph : Sparse.Graph n) (n + 2) 100 fuel (level + 1)
        (numcells + 1) ((Sparse.policy (n := n)).child true level tc tv st₀) = rd
        at hdreach hdd hfd hinvd hsd hgd hdone ⊢
      obtain ⟨exit, s8⟩ := rd
      dsimp only at hdreach hdd hfd hinvd hsd hgd hdone ⊢
      simp only [Nat.add_sub_cancel] at hdreach
      let s9 : SState n := { s8 with fixedpts := s8.fixedpts.erase tv }
      have e9 : (Generic.Policy.leaveChild (n := n) tv (twG (phi (n + 2) nautyInfinity) t s8) : SState n) =
          twG (phi (n + 2) nautyInfinity) t s9 := rfl
      have hout : Sparse.FrameOut G level level st₀ s9 :=
        (hok.child_frame hn0 hlevel true htarget htv hdreach).leave tv
      have ha9 : AgreeTo (last + 1) t s9.firsttc := by
        show AgreeTo (last + 1) t s8.firsttc
        rw [hfd, (reference_fields hcf).1]; exact ha
      have hs9 : Sparse.Store G.graph s9 := hsd.leave tv
      cases exit with
      | fuel => cases hdone
      | done =>
        simp only [e9]
        exact sparse_recover_sweepFirst hn0 hn t hlevel hle hok htarget hout hinvd last hdd ha9
          (fun _ hv => hv) hs9 hgd
      | unwind target short =>
        by_cases hlt' : target < level
        · simp only [hlt', ite_true] at hdone; cases hdone
        · simp only [hlt', ite_false, e9]
          cases short with
          | true =>
            simp only [ite_true]
            exact sparse_recover_sweepFirst hn0 hn t hlevel hle hok htarget hout hinvd last hdd ha9
              (fun v hv => Hex.GraphIso.Nauty.shortprune_subset
                (st := Sparse.State.frame (twG (phi (n + 2) nautyInfinity) t s9)) hv) hs9 hgd
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            exact sparse_recover_sweepFirst hn0 hn t hlevel hle hok htarget hout hinvd last hdd ha9
              (fun _ hv => hv) hs9 hgd
  · -- a vertex in an earlier child's orbit: skipped
    simp only [eo, ho, Bool.false_eq_true, ite_false] at hdone ⊢
    rcases hph with ⟨hc, horb, -⟩ | ⟨hpast, last, hd, ha⟩
    · have htv1 : tv = tv1 := Option.some.inj hc
      subst htv1
      exact absurd (by simp [horb tv (VSet.mem_lt htv)]) ho
    · have hlt := hpast rfl tv rfl
      have hnx : ∀ v, cell.nextElem (some tv) = some v → tv < v := by
        intro v hv
        have := (VSet.nextElem_eq_some_iff.mp hv).2.1
        change tv + 1 ≤ v at this
        omega
      refine ⟨⟨t, st₀, rfl, hlevel, hok, htarget, fun v hv => VSet.nextElem_mem hv, hinv,
        .inr ⟨Generic.Past.next (fun _ => hpast rfl tv rfl), last, hd, ha⟩⟩,
        fun hc => absurd (hnx tv1 hc) (by omega), fun _ _ _ => hsg tv rfl (by omega)⟩

end Track4SpSweep


/-! # Section 2: the dense names, at `Sparse.policy` -/

namespace Track4SpSweep

open Hex.GraphIso Hex.GraphIso.Nauty NautyVerified.Spec.SearchInf
open Track4.Sp.NautyState (nautyInf SInv Same NautyStatics NautyStatics_same SLoc TcNode sparseNodeOk
  child_same recover_same afterSweep_same child_inv recover_inv)

set_option linter.unusedSimpArgs false

variable {n : Nat}

local notation "SState" => Track4.Sp.NautyState.Search

/-- The target cell of a sweep starts a cell (Clight `sparse_sweep_tc`). -/
theorem sparse_sweep_tc {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv : Nat}
    {cell : VSet n} {s : SState n} (t : Array Int)
    (hok : Sparse.Ready G level nc s) (htarget : Generic.Target Sparse.State.frame level tc cell s)
    (htv : cell.mem tv = true) :
    tc = 0 ∨ (twG (phi (n + 2) nautyInfinity) t s).ptn[tc - 1]! ≤ level := by
  obtain ⟨len, hc, -⟩ := htarget
  have hne : cell ≠ VSet.empty := fun he => by rw [he, VSet.mem_empty] at htv; cases htv
  obtain ⟨⟨-, h2, -, -⟩, -, -⟩ := hc hne
  rcases h2 with h2 | h2
  · exact .inl h2
  · right
    show (s.ptn.map (phi (n + 2) nautyInfinity))[tc - 1]! ≤ level
    have hl := sparse_level_le hok
    have h2' : s.ptn[tc - 1]! ≤ level := h2
    rw [getElem!_map_phi (by omega), phi_ne (show s.ptn[tc - 1]! ≠ n + 2 by omega)]
    exact h2'

/-- The arguments of `breakout` at a sweep's vertex (Clight `sparse_sweep_args`). -/
theorem sparse_sweep_args {level tc tv : Nat} {cell : VSet n} {s : SState n} (t : Array Int)
    (htarget : Generic.Target Sparse.State.frame level tc cell s) (hm : cell.mem tv = true) :
    tv < n ∧ tc < n ∧ ∃ j, tc ≤ j ∧ j < n ∧ (twG (phi (n + 2) nautyInfinity) t s).lab[j]! = tv := by
  obtain ⟨len, hc, hseg⟩ := htarget
  have hne : cell ≠ VSet.empty := fun he => by rw [he, VSet.mem_empty] at hm; cases hm
  obtain ⟨-, h2, h3⟩ := hc hne
  have hs := hseg _ hm
  rw [segN, List.mem_map] at hs
  obtain ⟨o, ho, e⟩ := hs
  rw [List.mem_range] at ho
  exact ⟨VSet.mem_lt hm, by omega, tc + o, by omega, by omega, e⟩

-- the generic `shortprune_last` (dense `Firstpath/ShortPure.lean`, imported unchanged)
export Track4Sweep (shortprune_last)

/-- The policy's `child` (HexGraphIso's, then `Storage.invalidate`). -/
abbrev childP (first : Bool) (level tc tv : Nat) (st : SState n) : SState n :=
  (Sparse.policy (n := n)).child first level tc tv st

/-- The policy's `recover` (HexGraphIso's, then `Storage.invalidate`). -/
abbrev recoverP (inf level : Nat) (st : SState n) : SState n :=
  (Sparse.policy (n := n)).recover inf level st

/-- The policy's `afterSweep` (HexGraphIso's, and the group order on the first path). -/
abbrev afterSweepP (first : Bool) (level size index : Nat) (st : SState n) : SState n :=
  (Sparse.policy (n := n)).afterSweep first level size index st

theorem childP_same (first : Bool) (level tc tv : Nat) (st : SState n) :
    Same (Hex.GraphIso.Nauty.child first level tc tv st) (childP first level tc tv st) :=
  child_same first level tc tv st

theorem recoverP_same (inf level : Nat) (st : SState n) :
    Same (Hex.GraphIso.Nauty.recover inf level st) (recoverP inf level st) :=
  recover_same inf level st

theorem afterSweepP_same (first : Bool) (level size index : Nat) (st : SState n) :
    Same (Hex.GraphIso.Nauty.afterSweep first level size index st)
      (afterSweepP first level size index st) :=
  afterSweep_same first level size index st

/-- The memory sees HexGraphIso's child as the policy's. -/
theorem NautyStatics_childP {S : SLoc} {ctx : Hex.SparseGraph n} {pre nsp : Bool}
    {chain : List TcNode} (first : Bool) (level tc tv : Nat) (st : SState n) :
    NautyStatics S ctx (Hex.GraphIso.Nauty.child first level tc tv st) pre nsp chain =
      NautyStatics S ctx (childP first level tc tv st) pre nsp chain :=
  NautyStatics_same (childP_same first level tc tv st)

theorem NautyStatics_recoverP {S : SLoc} {ctx : Hex.SparseGraph n} {pre nsp : Bool}
    {chain : List TcNode} (inf level : Nat) (st : SState n) :
    NautyStatics S ctx (Hex.GraphIso.Nauty.recover inf level st) pre nsp chain =
      NautyStatics S ctx (recoverP inf level st) pre nsp chain :=
  NautyStatics_same (recoverP_same inf level st)

theorem NautyStatics_afterSweepP {S : SLoc} {ctx : Hex.SparseGraph n} {pre nsp : Bool}
    {chain : List TcNode} (first : Bool) (level size index : Nat) (st : SState n) :
    NautyStatics S ctx (Hex.GraphIso.Nauty.afterSweep first level size index st) pre nsp chain =
      NautyStatics S ctx (afterSweepP first level size index st) pre nsp chain :=
  NautyStatics_same (afterSweepP_same first level size index st)

theorem card_empty_insert (v : Nat) : ((VSet.empty : VSet n).insert v).card ≤ 1 := by
  have h := VSet.card_insert_le (VSet.empty : VSet n) v
  have h0 : (VSet.empty : VSet n).card = 0 := by
    rw [VSet.card_eq_countBelow, VSet.countBelow]; simp
  omega

/-- After `breakout` at a target cell starting at `tc`, the child's active set `{tc}` is
`ActiveOk` at the next level (Clight `activeOk_child`, at the policy's `child`). -/
theorem activeOk_childP (first : Bool) (level nc tc tv : Nat) (st : SState n)
    (htc : tc = 0 ∨ st.ptn[tc - 1]! ≤ level) :
    Track4.NautyState.ActiveOk (childP first level tc tv st).ptn (level + 1)
      (nc + 1) (childP first level tc tv st).active := by
  have hp : (childP first level tc tv st).ptn = st.ptn.set! tc (level + 1) := by
    cases first <;> rfl
  have ha : (childP first level tc tv st).active = VSet.empty.insert tc := by
    cases first <;> rfl
  rw [hp, ha]
  refine ⟨fun v hv => ?_, Nat.le_trans (card_empty_insert tc) (by omega)⟩
  rw [VSet.mem_insert, VSet.mem_empty] at hv
  simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨rfl, -⟩ := hv
  by_cases h0 : tc = 0
  · exact .inl h0
  · rcases htc with h | h
    · exact absurd h h0
    · right
      rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
      omega

/-- One vertex of a first-path sweep (the policy's `firstChildG` in the dense text): the exit,
the pruned target cell, the state. -/
def firstChild (ctx : Hex.SparseGraph n) (inf tl fuel level nc tc tv1 tv : Nat) (tcell : VSet n)
    (st : SState n) : Exit × VSet n × SState n :=
  if st.orbits[tv]! == tv then
    let r := Generic.node (tv == tv1) (Sparse.Graph.ofGraph ctx) inf tl fuel (level + 1) (nc + 1)
      (childP true level tc tv st)
    let s := if tv == tv1 then afterChildFirst level tv1 r.2 else r.2
    let s := { s with fixedpts := s.fixedpts.erase tv }
    match r.1 with
    | .fuel => (.fuel, tcell, s)
    | .unwind target short =>
      if target < level then (.unwind target short, tcell, s) else
        ((.done), (if short then shortprune tcell s else tcell), recoverP inf level s)
    | .done => (.done, tcell, recoverP inf level s)
  else (.done, tcell, st)

theorem firstChild_eq (ctx : Hex.SparseGraph n) (inf tl fuel level nc tc tv1 tv : Nat)
    (tcell : VSet n) (st : SState n) :
    firstChild ctx inf tl fuel level nc tc tv1 tv tcell st =
      Track4Sweep.firstChildG (Sparse.Graph.ofGraph ctx) inf tl fuel level nc tc tv1 tv tcell st :=
  rfl

theorem sweep_true_none (ctx : Hex.SparseGraph n) (inf tl fuel cfuel level nc tc tv1 index : Nat)
    (tcell : VSet n) (st : SState n) :
    Generic.sweep true (Sparse.Graph.ofGraph ctx) inf tl fuel cfuel level nc tc tv1 none tcell
      index st = (.done, index, st) :=
  Track4Sweep.sweep_true_noneG (P := Sparse.policy (n := n)) (Sparse.Graph.ofGraph ctx) inf tl fuel
    cfuel level nc tc tv1 index tcell st

theorem sweep_true_some (ctx : Hex.SparseGraph n) (inf tl fuel cfuel level nc tc tv1 tv index : Nat)
    (tcell : VSet n) (st : SState n) :
    Generic.sweep true (Sparse.Graph.ofGraph ctx) inf tl fuel (cfuel + 1) level nc tc tv1 (some tv)
        tcell index st =
      match firstChild ctx inf tl fuel level nc tc tv1 tv tcell st with
      | (.done, tcell', st') =>
        Generic.sweep true (Sparse.Graph.ofGraph ctx) inf tl fuel cfuel level nc tc tv1
          (tcell'.nextElem (some tv)) tcell' (if st'.orbits[tv]! == tv1 then index + 1 else index) st'
      | (e, _, st') => (e, index, st') := by
  rw [Track4Sweep.sweep_true_someG (P := Sparse.policy (n := n)), ← firstChild_eq]
  generalize firstChild ctx inf tl fuel level nc tc tv1 tv tcell st = r
  rcases r with ⟨_ | _ | _, a, b⟩ <;> rfl

/-- `node true` with fuel left, as `firstpathnode0` runs it (the policy's operations). -/
theorem node_true_succ (ctx : Hex.SparseGraph n) (inf tl fuel level nc : Nat) (st : SState n) :
    Generic.node true (Sparse.Graph.ofGraph ctx) inf tl (fuel + 1) level nc st =
      let v := Sparse.visit (.ofGraph ctx) level nc st
      let st₁ := recordFirst level v.2.1 v.2.2
      let ct := Sparse.chooseTarget true (.ofGraph ctx) tl level v.1 st₁
      if v.1 = n then (.unwind (level - 1) false, firstterminal level ct.2.2.2) else
        let tv := ct.2.1.nextElem none
        let sw := Generic.sweep true (Sparse.Graph.ofGraph ctx) inf tl fuel (n + 1) level v.1
          ct.1.toNat (tv.getD 0) tv ct.2.1 0 (cheapCheck true level ct.2.2.2)
        match sw.1 with
        | .done => (.unwind (level - 1) false, afterSweepP true level ct.2.2.1 sw.2.1 sw.2.2)
        | _ => (sw.1, sw.2.2) :=
  Track4Sweep.node_true_succG (P := Sparse.policy (n := n)) (Sparse.Graph.ofGraph ctx) inf tl fuel
    level nc st

/-! ## The first-path sweep invariant -/

/-- The sweep invariant of a first-path node: `SparseSweepFirst` (its three conjuncts, flattened
so that the dense destructuring `⟨⟨t, st₂, e, hlevel, …⟩, -⟩` still applies) and the scratch
bound. -/
def SweepOkFirst {k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (level numcells tc tv1 : Nat)
    (cell : VSet n) (cursor : Option Nat) (st : SState n) : Prop :=
  SparseSweepFirst₀ G level numcells tc tv1 cell cursor st ∧
    (cursor = some tv1 → st.canong.toRows = (Sparse.Graph.ofGraph G.graph).blank) ∧
    (∀ v, cursor = some v → v ≠ tv1 → Sparse.Store G.graph st ∧ GcaSw level st) ∧
    Sparse.Scratch.Bounded n st.canong.scratch

theorem SweepOkFirst.toSparse {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k}
    {level numcells tc tv1 : Nat} {cell : VSet n} {cursor : Option Nat} {st : SState n}
    (h : SweepOkFirst G level numcells tc tv1 cell cursor st) :
    SparseSweepFirst G level numcells tc tv1 cell cursor st := ⟨h.1, h.2.1, h.2.2.1⟩

theorem SweepOkFirst.bounded {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k}
    {level numcells tc tv1 : Nat} {cell : VSet n} {cursor : Option Nat} {st : SState n}
    (h : SweepOkFirst G level numcells tc tv1 cell cursor st) :
    Sparse.Scratch.Bounded n st.canong.scratch := h.2.2.2

/-- A first-path node that reaches its sweep starts it in `SweepOkFirst`. -/
theorem nodeOk_sweepFirst {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level numcells : Nat}
    {st : SState n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : sparseNodeOk G true level numcells st) :
    let g : Sparse.Graph n := .ofGraph G.graph
    let v := Sparse.visit g level numcells st
    let st₁ := recordFirst level v.2.1 v.2.2
    let ct := Sparse.chooseTarget true g 100 level v.1 st₁
    v.1 ≠ n → ∃ tv1, ct.2.1.nextElem none = some tv1 ∧
      SweepOkFirst G level v.1 ct.1.toNat tv1 ct.2.1 (some tv1) (cheapCheck true level ct.2.2.2) :=
  fun hv => by
    obtain ⟨tv1, he, hs⟩ := sparse_sweepFirst_start hn0 hn h.1 100 hv
    refine ⟨tv1, he, hs.1, hs.2.1, hs.2.2, ?_⟩
    have hb := Sparse.chooseTarget_bounded true (.ofGraph G.graph) 100 level
      (Sparse.visit (.ofGraph G.graph) level numcells st).1
      (recordFirst level (Sparse.visit (.ofGraph G.graph) level numcells st).2.1
        (Sparse.visit (.ofGraph G.graph) level numcells st).2.2)
      (Sparse.visit_bounded (.ofGraph G.graph) level numcells st h.2.2)
    unfold cheapCheck
    split <;> exact hb

/-- The target cell of a first-path sweep starts a cell. -/
theorem sweepOkFirst_tc {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv1 tv : Nat}
    {cell : VSet n} {st : SState n}
    (h : SweepOkFirst G level nc tc tv1 cell (some tv) st) : tc = 0 ∨ st.ptn[tc - 1]! ≤ level := by
  obtain ⟨⟨t, s, rfl, -, hok, htarget, hcur, -⟩, -⟩ := h
  exact sparse_sweep_tc t hok htarget (hcur tv rfl)

/-- **Each child of a first-path sweep is called in `sparseNodeOk`** (dense
`denseNodeOk_child`). -/
theorem sparseNodeOk_child {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv1 tv : Nat}
    {cell : VSet n} {st : SState n} (hn0 : 0 < n)
    (h : SweepOkFirst G level nc tc tv1 cell (some tv) st) :
    sparseNodeOk G (tv == tv1) (level + 1) (nc + 1) (childP true level tc tv st) :=
  ⟨sparse_sweepFirst_child hn0 h.toSparse,
    activeOk_childP true level nc tc tv st (sweepOkFirst_tc h),
    child_inv true level tc tv st h.bounded⟩

/-- A child step of a first-path sweep that does not end it leaves `SweepOkFirst`. -/
theorem sweepOkFirst_next {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k}
    {level numcells tc tv1 tv : Nat} {cell : VSet n} {st : SState n} (hn0 : 0 < n)
    (hn : n + 2 < nautyInfinity) (h : SweepOkFirst G level numcells tc tv1 cell (some tv) st)
    (ctx : Hex.SparseGraph n) (hctx : ctx = G.graph) (fuel : Nat)
    (hdone : (firstChild ctx nautyInf 100 fuel level numcells tc tv1 tv cell st).1 = .done) :
    SweepOkFirst G level numcells tc tv1
      (firstChild ctx nautyInf 100 fuel level numcells tc tv1 tv cell st).2.1
      ((firstChild ctx nautyInf 100 fuel level numcells tc tv1 tv cell st).2.1.nextElem (some tv))
      (firstChild ctx nautyInf 100 fuel level numcells tc tv1 tv cell st).2.2 := by
  subst hctx
  have hs := sparse_sweepFirst_next hn0 hn h.toSparse fuel hdone
  refine ⟨hs.1, hs.2.1, hs.2.2, ?_⟩
  have hb := h.bounded
  unfold firstChild at hdone ⊢
  by_cases ho : (st.orbits[tv]! == tv) = true
  · simp only [ho, ite_true] at hdone ⊢
    have hn1 := Sparse.node_bounded (.ofGraph G.graph) (tv == tv1) nautyInf 100 fuel (level + 1)
      (numcells + 1) (childP true level tc tv st) (child_inv true level tc tv st hb)
    generalize Generic.node (tv == tv1) (Sparse.Graph.ofGraph G.graph) nautyInf 100 fuel (level + 1)
      (numcells + 1) (childP true level tc tv st) = r at hn1 hdone ⊢
    obtain ⟨e, s⟩ := r
    have hs : Sparse.Scratch.Bounded n
        ({ (if tv == tv1 then afterChildFirst level tv1 s else s) with
          fixedpts := (if tv == tv1 then afterChildFirst level tv1 s else s).fixedpts.erase tv }
          : SState n).canong.scratch := by
      split <;> exact hn1
    cases e with
    | fuel => simp at hdone
    | unwind tg sh =>
      by_cases ht : tg < level
      · simp [ht] at hdone
      · simp only [ht, ite_false]
        exact recover_inv _ _ _ hs
    | done => exact recover_inv _ _ _ hs
  · simp only [ho, Bool.false_eq_true, ite_false]
    exact hb

/-- Before the first child, the orbit test at `tv1` passes. -/
theorem SweepOkFirst.orb_tv1 {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv1 : Nat}
    {cell : VSet n} {st : SState n} (h : SweepOkFirst G level nc tc tv1 cell (some tv1) st) :
    (st.orbits[tv1]! == tv1) = true := by
  obtain ⟨⟨t, st₀, rfl, -, -, -, hcur, -, hph⟩, -⟩ := h
  rcases hph with ⟨-, horb, -⟩ | ⟨hpast, -⟩
  · have h1 := horb tv1 (VSet.mem_lt (hcur tv1 rfl))
    show (st₀.orbits[tv1]! == tv1) = true
    simp [h1]
  · have := hpast rfl tv1 rfl
    omega

/-- The current vertex is in the target cell, which is a cell of `lab` from `tc`. -/
theorem SweepOkFirst.pos {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv1 tv : Nat}
    {cell : VSet n} {st : SState n}
    (h : SweepOkFirst G level nc tc tv1 cell (some tv) st) :
    tv < n ∧ tc < n ∧ ∃ j, tc ≤ j ∧ j < n ∧ st.lab[j]! = tv := by
  obtain ⟨⟨t, st₀, rfl, -, -, htarget, hcur, -⟩, -⟩ := h
  exact sparse_sweep_args t htarget (hcur tv rfl)

/-- The cursor is at or past `tv1`. -/
theorem SweepOkFirst.ge_tv1 {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level nc tc tv1 tv : Nat}
    {cell : VSet n} {st : SState n} (h : SweepOkFirst G level nc tc tv1 cell (some tv) st) :
    tv1 ≤ tv := by
  obtain ⟨⟨t, st₀, rfl, -, -, -, -, -, hph⟩, -⟩ := h
  rcases hph with ⟨hc, -⟩ | ⟨hpast, -⟩
  · cases hc; exact Nat.le_refl _
  · have := hpast rfl tv rfl
    omega

/-- `breakout` of a first-path sweep's current vertex keeps `SInv`. -/
theorem SInv.brokenFirst {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k}
    {level numcells tc tv1 tv : Nat} {cell : VSet n} {st : SState n} (hn0 : 0 < n)
    (hn : n + 2 < nautyInfinity) (_ctx : Hex.SparseGraph n) (_tcLevel : Nat) (hs : SInv st)
    (h : SweepOkFirst G level numcells tc tv1 cell (some tv) st) :
    SInv (Track4.Sp.NautyState.brokenSt level tc tv st) :=
  Track4.Sp.NautyState.SInv.brokenStFirst hn0 hn hs h.1

/-- A node's level and cell count are at most `n`. -/
theorem nodeOk_bounds {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {first : Bool} {level nc : Nat}
    {st : SState n} (h : SparseNodeOk G first level nc st) : level ≤ n ∧ nc ≤ n := by
  obtain ⟨⟨t, s, -, -, hni, -⟩, -⟩ := h
  exact ⟨sparse_level_le' hni, hni.ok.count ▸ bcount_le _ _ _⟩

/-- `child true` as `firstpathnode0` builds it: `breakout`, the fixed point, the coset index
(HexGraphIso's; the policy's is `childP`, the same up to `Same`). -/
theorem child_true_eq (level tc tv : Nat) (st : SState n) :
    Hex.GraphIso.Nauty.child true level tc tv st =
      { { Track4.Sp.NautyState.brokenSt level tc tv st with fixedpts := st.fixedpts.insert tv } with
        cosetindex := tv } := by
  simp [Hex.GraphIso.Nauty.child]

theorem autos_pos_of_backG {κ : Type} {out : SearchState n κ} {p : VSet n × VSet n}
    (h : out.autos.back? = some p) : 0 < out.autos.size := by
  rcases Nat.eq_zero_or_pos out.autos.size with h0 | h0
  · rw [Array.size_eq_zero_iff] at h0
    rw [h0] at h
    simp at h
  · exact h0

theorem leafExit_wsCap {κ : Type} (leaf : Leaf) (level : Nat) (st : SearchState n κ) :
    (leafExit leaf level st).2.wsCap = st.wsCap := by
  cases leaf <;> unfold leafExit
  all_goals simp only [Id.run_pure, Id.run_bind, apply_ite Id.run, apply_ite Prod.snd]
  all_goals repeat' split
  all_goals simp_all [admit, pushAuto, pruneReturn, install]
  all_goals repeat' split
  all_goals simp_all

/-- A sparse node call returning a short prune leaves a nonempty workspace (Clight
`sparse_short_autos`; dense `node_short_autos`). -/
theorem node_short_autos (first : Bool) (ctx : Hex.SparseGraph n) (inf tcLevel fuel level nc : Nat)
    (st : SState n) {target : Nat}
    (hcap : 0 < (Generic.node first (Sparse.Graph.ofGraph ctx) inf tcLevel fuel level nc st).2.wsCap)
    (he : (Generic.node first (Sparse.Graph.ofGraph ctx) inf tcLevel fuel level nc st).1 =
      .unwind target true) :
    0 < (Generic.node first (Sparse.Graph.ofGraph ctx) inf tcLevel fuel level nc st).2.autos.size := by
  obtain ⟨leaf, lv, s, -, hx, ho⟩ := Sparse.node_origin first (Sparse.Graph.ofGraph ctx) inf tcLevel
    fuel level nc st he
  rw [ho] at hcap ⊢
  have hcap' : 0 < s.wsCap := by rw [← leafExit_wsCap leaf lv s]; exact hcap
  rcases leafExit_short_pair hcap' hx with h | h
  · exact autos_pos_of_backG h.2
  · exact autos_pos_of_backG h.2

end Track4SpSweep
