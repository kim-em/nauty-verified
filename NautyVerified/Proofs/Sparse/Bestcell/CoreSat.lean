import NautyVerified.Proofs.Sparse.Bestcell.CoreFoot
import NautyVerified.Proofs.Sparse.Bestcell.Prune

/-!
# `bestcell_sg_core` meets its specification, certificate included

`bestcellSgCore_satisfies`: the C function meets `coreSpec`. Its eleven loads (`wp_coreLoads`)
set up `Frame`, then the scan runs as `bestcell_sg`'s body did, writing only inside the four
work arrays (`wrs`, `Footprint.AgreesB`). Alongside, the model (`Sparse.BestcellSgCore`) runs
from the decoded entry contents (`coreSt`): its scan leaves `START`, `SIZE` and `NNTCELL` as
the C's (`scan_sim`, `scan_w1`), `zero` as the C's zeroing, and the pruned loop runs in
lockstep with `cellLoop` (`wp_prune`). So the model's run ends in the walk's final arrays, and
`cert_core` gives `Sparse.BestcellSgCore.Cert`.
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Proofs.Sparse NautyVerified.Program
open NautyVerified.Proofs.Sparse.Isautom (sk tv tl iat lat cast_l_i)
open NautyVerified.Proofs.Alloc (DynAt Keep)
open Hex.GraphIso.Nauty.Sparse (Graph)

attribute [local instance] NautyEnv.sparse

set_option linter.unusedSimpArgs false

local notation "NB" => Refine.Block.nvBcsgArg

open NautyVerified.Hybrid.Footprint (AgreesB)

/-- The struct and the nine regions' blocks are pairwise distinct. -/
theorem pairwise_core {n : Nat} {m : mem} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs}
    {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat} {bl : block}
    {lofs : ptrofs} {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level : Nat}
    {w : Fin 4 → block} (h : CorePre m G bv vo bd dofs be eo elen bl lofs lab bp pofs ptn level w) :
    [NB, bv, bd, be, bl, bp, w 0, w 1, w 2, w 3].Pairwise (· ≠ ·) := by
  have r := h.rdist
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, ne_eq] at r ⊢
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, -⟩ := r
  have wn := h.wnb
  have wd := h.wdist
  have wa : ∀ k, w k ≠ bv ∧ w k ≠ bd ∧ w k ≠ be ∧ w k ≠ bl ∧ w k ≠ bp := fun k =>
    ⟨h.wapart k _ (by simp), h.wapart k _ (by simp), h.wapart k _ (by simp), h.wapart k _ (by simp),
      h.wapart k _ (by simp)⟩
  have rn : bv ≠ NB ∧ bd ≠ NB ∧ be ≠ NB ∧ bl ≠ NB ∧ bp ≠ NB :=
    ⟨h.rnb _ (by simp), h.rnb _ (by simp), h.rnb _ (by simp), h.rnb _ (by simp), h.rnb _ (by simp)⟩
  repeat' apply And.intro
  all_goals first
    | assumption
    | (intro _ h; exact h.elim)
    | (intro e; exact (wn _ e.symm).elim)
    | (intro e; exact (wd _ _ (by decide) e).elim)
    | (intro e; exact ((wa _).1 e.symm).elim)
    | (intro e; exact ((wa _).2.1 e.symm).elim)
    | (intro e; exact ((wa _).2.2.1 e.symm).elim)
    | (intro e; exact ((wa _).2.2.2.1 e.symm).elim)
    | (intro e; exact ((wa _).2.2.2.2 e.symm).elim)
    | (intro e; exact (rn.1 e.symm).elim)
    | (intro e; exact (rn.2.1 e.symm).elim)
    | (intro e; exact (rn.2.2.1 e.symm).elim)
    | (intro e; exact (rn.2.2.2.1 e.symm).elim)
    | (intro e; exact (rn.2.2.2.2 e.symm).elim)

/-- The post's conjuncts, the certificate on the result's value. -/
theorem post_of {v u : val} {A B C : Prop} (D : val → Prop) (hv : v = u) (ha : A) (hb : B)
    (hc : C) (hd : D u) : A ∧ v = u ∧ B ∧ C ∧ D v :=
  ⟨ha, hv, hb, hc, hv ▸ hd⟩

variable {xi : ExternalCalls}

/-! ## The function -/

theorem bestcellSgCore_satisfies {n : Nat} (G : Hex.SparseGraph n) (bv : block) (vo : ptrofs)
    (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs) (elen : Nat) (bl : block)
    (lofs : ptrofs) (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level : Nat)
    (w : Fin 4 → block) :
    Satisfies xi sge (.Internal F)
      (coreSpec G bv vo bd dofs be eo elen bl lofs lab bp pofs ptn level w) := by
  -- `bestcell_sg_core` is recorded: its post carries the certificate
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = coreEntry ∧ m = m₀) ?_ ?_ (record := by
      intro R hR eq
      simp only [recordedFunctions, List.mem_cons, List.mem_nil_iff, or_false] at hR
      rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · rintro args m t v m' ⟨rfl, -⟩ hpost
        exact ⟨hpost.1, hpost.2.2.2.2⟩
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel)
      · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, coreEntry, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hfl, hpre⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [sparse.fn.bestcell_sg_core.fn_body_eq, coreBody_eq]
    simp only [coreBody]
    refine wp_coreLoads hfl ?_
    have hn0 := hpre.n0
    have hnlt := hpre.nlt
    let E := coreLoaded bv vo bd dofs be eo bl lofs bp pofs level n w
    have hn0' : PTree.get id.n E = some (.Vint (ir n)) := by
      simp (config := {decide := true}) only [E, coreLoaded, temps_gss]
    show Wp xi sge F coreScan _ empty_env E m
    simp only [coreScan]
    -- `work1b = work1 + n/2;`
    have ediv : ∀ le', PTree.get id.n le' = some (.Vint (ir n)) →
        Exec.evalExpr sge empty_env le' m (.Ebinop .Odiv (tv id.n) (ci 2 tint) tint) =
        some (.Vint (ir ((n / 2 : Nat) : Int))) := by
      intro le' hn'
      simp only [Exec.evalExpr, hn', typeof, cop]
      have e1 : Lib.Integers.Int.eq (Lib.Integers.Int.repr (zOfInt 2)) Lib.Integers.Int.zero = false :=
        by decide
      have e2 : Lib.Integers.Int.eq (Lib.Integers.Int.repr (zOfInt 2)) Lib.Integers.Int.mone = false :=
        by decide
      rw [e1, e2, Bool.and_false, Bool.or_false]
      simp only [Bool.false_eq_true, ite_false]
      exact congrArg (fun z => some (val.Vint z)) (Sort.ir_divs (a := n) (b := 2) (by omega) (by decide)
        (by decide))
    have hE1 : PTree.get id.work1 E = some (.Vptr (w 0) Ptrofs.zero) := by
      simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
    have hE3 : PTree.get id.work3 E = some (.Vptr (w 2) Ptrofs.zero) := by
      simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Exec.evalExpr, eval_wt hE1, ediv E hn0']
    simp only [typeof, cop]
    obtain ⟨o1b, ho1b⟩ : ∃ o, o = Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr
        (Cfrontend.Ctypes.sizeof sge.genv_cenv tint)) (Ptrofs.of_ints (ir ((n / 2 : Nat) : Int)))) :=
      ⟨_, rfl⟩
    rw [← ho1b]
    have ho1b' : intOfZ (Ptrofs.unsigned o1b) = 0 + csize .Mint32 * ((n / 2 : Nat) : Int) := by
      rw [ho1b, addr_elem Ptrofs.zero (Cfrontend.Ctypes.sizeof sge.genv_cenv tint) .Mint32 rfl
        (base := 0) rfl (i := n / 2) (by omega) (by simp only [show csize .Mint32 = 4 from rfl]; omega), intOfZ_zOfInt]
    -- `stack = work3 + n/2;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Exec.evalExpr, eval_wt (by rw [temps_gso _ _ (by decide)]; exact hE3),
      ediv _ (by rw [temps_gso _ _ (by decide)]; exact hn0')]
    simp only [typeof, cop]
    rw [← ho1b]
    -- `i = nnt = 0;`
    wp_step; wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gso _ _ (show id.t0 ≠ id.nnt by decide), temps_gss, E0_append]
    let le5 := PTree.set id.i (.Vint (ir 0)) (PTree.set id.nnt (.Vint (ir 0))
      (PTree.set id.t0 (.Vint (ir 0)) (PTree.set id.stack (.Vptr (w 2) o1b)
        (PTree.set id.work1b (.Vptr (w 0) o1b) E))))
    show Wp xi sge F _ _ empty_env le5 m
    have g5 : ∀ x, Args x → x ≠ id.work1b → x ≠ id.stack → PTree.get x le5 = PTree.get x E := by
      intro x hx hw hs
      have h1 : x ≠ id.i ∧ x ≠ id.nnt ∧ x ≠ id.t0 := by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hw | exact absurd rfl hs | decide
      obtain ⟨a1, a2, a3⟩ := h1
      simp only [le5]
      rw [temps_gso _ _ a1, temps_gso _ _ a2, temps_gso _ _ a3, temps_gso _ _ hs, temps_gso _ _ hw]
    have hF : Frame m le5 G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b :=
      { hlab := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        hptn := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        hlev := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        hn := by rw [g5 _ (by decide) (by decide) (by decide)]; exact hn0'
        hv := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        hd := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        he := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        h1b := by
          simp only [le5]
          rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
            temps_gso _ _ (by decide), temps_gss]
        o1b := ho1b'
        hst := by
          simp only [le5]
          rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]
        varr := hpre.varr
        darr := hpre.darr
        earr := hpre.earr
        larr := hpre.larr
        lsmall := hpre.lsmall
        linj := Spec.surj_inj (f := fun j => lab[j]!) hpre.lsmall fun v hv => by
          obtain ⟨j, hj, he⟩ := hpre.lonto v hv
          exact ⟨j, hj, he⟩
        lonto := hpre.lonto
        parr := hpre.parr
        psize := hpre.psize
        psmall := hpre.psmall
        plast := hpre.plast
        levlt := hpre.levlt
        hw := fun k => by
          match k with
          | 0 => rw [g5 _ (by decide) (by decide) (by decide)]; exact hE1
          | 1 => rw [g5 _ (by decide) (by decide) (by decide)]
                 simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]; rfl
          | 2 => rw [g5 _ (by decide) (by decide) (by decide)]; exact hE3
          | 3 => rw [g5 _ (by decide) (by decide) (by decide)]
                 simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]; rfl
        wdist := hpre.wdist
        wapart := hpre.wapart
        n0 := hn0
        nlt := hnlt }
    -- the entry contents, the footprint premises and the model's inputs
    obtain ⟨W, hW⟩ : ∃ W : Fin 4 → Nat → Lib.Integers.int,
        ∀ k, ArrayAt m .Mint32 (w k) 0 (fun i => .Vint (W k i)) n :=
      ⟨fun k => Classical.choose (hpre.wA k), fun k => Classical.choose_spec (hpre.wA k)⟩
    have hd := pairwise_core hpre
    obtain ⟨ev, hev⟩ := hpre.eint
    have c4 : csize .Mint32 = 4 := rfl
    have hfitE := hev.fits
    have hbaseE := hev.base_nonneg
    have hfitG := hpre.earr.fits
    rw [c4] at hfitE hfitG
    have hel := hpre.elenEq
    have he0 : 0 < elen := by rw [hel]; split <;> omega
    have hsz : G.neighbors.size ≤ elen := by rw [hel]; split <;> omega
    have helen : elen < 2 ^ 62 := by omega
    have hevE : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int) := fun j hj => by
      have e := (hpre.earr.load j hj).symm.trans (hev.load j (by omega))
      exact (val.Vint.inj (Option.some.inj e)).symm
    obtain ⟨ins, hread, hins⟩ := readAll_core (w := w) (W := W) hn0 he0 hpre.varr hpre.darr hev
      hpre.larr hpre.parr hW
    have hinp := inputs_core (level := level) hn0 hnlt hsz hevE (by omega) hpre.lsmall hpre.lonto
      hpre.psize hpre.psmall hpre.plast
    have rel0 := rel_coreSt n W
    -- the model's scan
    let c0 : Cells := ⟨#[], #[], Array.replicate n n, 0⟩
    obtain ⟨s1, e1, r1, -, f1, s13, s14⟩ := NautyVerified.Sparse.BestcellSgCore.scan_sim hinp (n + 1)
      c0 (coreSt n W) (good_start hpre.lsmall)
      ⟨fun k hk => absurd hk (by simp [c0]), fun p hp => absurd hp (by simp [c0])⟩ (by simp [c0])
    have e1' : NautyVerified.Sparse.BestcellSgCore.scan (corePar G ev elen level lab ptn) (n + 1) 0 0
        (coreSt n W) = some ((cells n lab ptn level).starts.size, s1) := e1
    have r1' : NautyVerified.Sparse.BestcellSgCore.ScanRel n lab (cells n lab ptn level) s1 := r1
    have f1' : n ≤ (cells n lab ptn level).first := f1
    clear e1 r1 f1
    have sw1 := (NautyVerified.Sparse.BestcellSgCore.scan_w1 _ _ _ _ _ _ _ e1').2
    have hR2 : ∀ W2' : Nat → val, (∀ v < n, W2' v = .Vint (ir ((cells n lab ptn level).nntcell[v]! : Int))) →
        Rel n W2' s1.w2 := fun W2' hW2' v hv => by
      obtain ⟨p, hp, rfl⟩ := hpre.lonto v hv
      rw [hW2' _ hv, r1'.2 p (by omega)]
    have hR3 : Rel n (fun i => .Vint (W 2 i)) s1.w3 := by rw [s13]; exact rel0.2.2.1
    have hR4 : Rel n (fun i => .Vint (W 3 i)) s1.w4 := by rw [s14]; exact rel0.2.2.2
    -- the cell scan
    wp_step
    refine wp_cellLoop hF (hW 0) (hW 1) (temps_gss _ _ _)
      (by simp only [le5]; rw [temps_gso _ _ (by decide), temps_gss]) ?_
    intro le6 m6 W1' W2' hw1' hw2' hS1 hW2' hnnt6 hgood hmod6 h016 hg6 ho6 hik6 hag6 hfr6
    have hR1 : Rel n W1' s1.w1 := fun x hx => by
      by_cases hc : ∃ k < (cells n lab ptn level).starts.size, x = k ∨ x = n / 2 + k
      · obtain ⟨k, hk, e | e⟩ := hc
        · rw [e, (hS1 k hk).1, (r1'.1 k hk).1]
        · rw [e, (hS1 k hk).2, (r1'.1 k hk).2]
      · simp only [not_exists, not_and, not_or] at hc
        rw [hfr6 x hx fun k hk => hc k hk, sw1 x fun j _ hj => hc j hj]
        exact rel0.1 x hx
    have hR2' := hR2 W2' hW2'
    have hw3e := (hW 2).unch h016
      (by rintro (e | e); exact hF.wdist 2 0 (by decide) e; exact hF.wdist 2 1 (by decide) e)
    have hw4e := (hW 3).unch h016
      (by rintro (e | e); exact hF.wdist 3 0 (by decide) e; exact hF.wdist 3 1 (by decide) e)
    have hH6 : ∀ c, HitsOk m c (w 2) → HitsOk m6 c (w 2) := fun c hH =>
      hH.unch h016 (by rintro (e | e); exact hF.wdist 2 0 (by decide) e; exact hF.wdist 2 1 (by decide) e)
    have hF6 := (hF.unch hmod6.1).temps (le' := le6) fun x hx => ho6 x (args_not_scan x hx)
    have hgK := hgood.half
    have hfK := hgood.fle
    dsimp only
    -- `if (nnt == 0) return n;`
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hnnt6, typeof, cop]
    rw [ir_eq (a := ((cells n lab ptn level).starts.size : Int)) (b := 0)
      ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
    by_cases hK0 : (cells n lab ptn level).starts.size = 0
    · rw [ite_eq_left (by simp [hK0])]
      wp_step; wp_step
      apply wp_return_some_eval
      simp only [Exec.evalExpr, hF6.hn, typeof, cop, sparse.fn.bestcell_sg_core.fn_return_eq,
        Isautom.free_empty]
      have hb : Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level = n := by
        rw [bestcell_eq, ite_eq_left (by simp [Array.isEmpty, hK0])]
      have hrun : NautyVerified.Sparse.BestcellSgCore.run (corePar G ev elen level lab ptn) (coreSt n W) =
          some ((n : Int), s1) := by
        unfold NautyVerified.Sparse.BestcellSgCore.run
        rw [ite_eq_left hinp.dom, hinp.n_eq, e1']
        dsimp only
        rw [ite_eq_left hK0]
      have hcert := cert_core (sg := Genv.to_senv sge.genv_genv) hn0 hnlt helen hd hfl hW hread
        (run_core hnlt helen hpre.levlt hins hrun) hag6.1 (hw1'.congr hR1) (hw2'.congr hR2')
        (hw3e.congr hR3) (hw4e.congr hR4)
      refine post_of (fun v => NautyVerified.Sparse.BestcellSgCore.Cert (Genv.to_senv sge.genv_genv)
        [.Vptr NB Ptrofs.zero] m v m6) ?_ rfl (Nat.le_of_eq hb)
        ⟨hmod6, hik6, fun c _ hH => hH6 c hH, hg6⟩ (by rw [hb]; exact hcert)
      rw [hb, cast_int_long_ir ⟨by omega, by omega⟩]
    rw [ite_eq_right (by simpa using hK0)]
    apply wp_skip
    -- `HITS[i] = COUNT[i] = 0;`
    wp_step
    refine wp_zero hF6 hw3e hw4e hnnt6 (by omega) ?_
    intro le7 m7 W3z W4z hw3z hw4z hz hu7 hout7 hk72 hk73 hik7 hg7 ho7 hag7
    -- the model's `zero`
    let K := (cells n lab ptn level).starts.size
    obtain ⟨z1, z2, z3⟩ := NautyVerified.Sparse.BestcellSgCore.zero_spec K 0 s1
    have hI : NautyVerified.Sparse.BestcellSgCore.Inv n (cells n lab ptn level)
        (NautyVerified.Sparse.BestcellSgCore.zero K 0 s1) :=
      ⟨fun k hk => by rw [z1]; exact r1'.1 k hk,
       fun v hv => by
         obtain ⟨p, hp, rfl⟩ := hpre.lonto v hv
         rw [z2]; exact r1'.2 p (by omega),
       fun x hx => by rw [z3, ite_eq_left ⟨Nat.zero_le _, by omega⟩]⟩
    have hR3z : Rel n W3z (NautyVerified.Sparse.BestcellSgCore.zero K 0 s1).w3 := fun j hj => by
      rw [(hz j hj).1, z3]
      by_cases hjK : j < K
      · rw [ite_eq_left hjK, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
      · rw [ite_eq_right hjK, ite_eq_right (by omega)]; exact hR3 j hj
    have hR4z : Rel n W4z (NautyVerified.Sparse.BestcellSgCore.zero K 0 s1).w4 := fun j hj => by
      rw [(hz j hj).2, NautyVerified.Sparse.BestcellSgCore.zero_w4]
      by_cases hjK : j < K
      · rw [ite_eq_left hjK, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
      · rw [ite_eq_right hjK, ite_eq_right (by omega)]; exact hR4 j hj
    have hF7 := (hF6.unch (hu7.mono fun _ hz => hz.elim (fun e => ⟨2, e⟩) (fun e => ⟨3, e⟩))).temps
      (le' := le7) fun x hx => ho7 x
        (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hmod7 := hF6.mod23 hu7 hk72 hk73
    have hnnt7 : PTree.get id.nnt le7 =
        some (.Vint (ir ((cells n lab ptn level).starts.size : Int))) := by
      rw [ho7 _ (by decide) (by decide)]; exact hnnt6
    -- `j = 0; maxcnt = -1;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop]
    rw [cast_int_long_ir (a := 0) ⟨by decide, by decide⟩]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop, ir_neg, E0_append]
    let le7' := PTree.set id.maxcnt (.Vint (ir (-1))) (PTree.set id.j (.Vlong (lr 0)) le7)
    show Wp xi sge F _ _ empty_env le7' m7
    have hF7' := hF7.temps (le' := le7') fun x hx => by
      simp only [le7']
      rw [temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    -- the pruned loop over the cells
    wp_step
    refine wp_prune hF7' hgood hinp hI hR3z (hw1'.unch hu7 (hF6.not23 0 (.inl rfl))) hS1
      (hw2'.unch hu7 (hF6.not23 1 (.inr rfl))) hW2' hw3z
      (fun k hk => by rw [(hz k (by omega)).1, ite_eq_left hk])
      (by simp only [le7']; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hnnt7)
      (by simp only [le7']; rw [temps_gso _ _ (by decide), temps_gss]) (temps_gss _ _ _) ?_
    intro le8 m8 hj8 hu8 ⟨W3f, hw3f, hz3f, hkf, σF, hRF, eF1, eF2, eF4, hlF⟩ hout8 hk82 hk83 hik8 hg8
      ho8 hag8
    have hH8 : ∀ c, n ≤ c → HitsOk m c (w 2) → HitsOk m8 c (w 2) := fun c hC2 hH => by
      obtain ⟨T, hT, ha⟩ := hH6 c hH
      -- in `m7`, `HITS` past the cells still holds `T`
      have hO7 : Outside m6 m7 (w 2) (0 + csize .Mint32 * ((0 : Nat) : Int))
          (0 + csize .Mint32 * (((0 + (cells n lab ptn level).starts.size : Nat)) : Int)) := by
        have h7 : Outside m6 m7 (w 2) 0
            (0 + csize .Mint32 * ((cells n lab ptn level).starts.size : Int)) := hout7
        simpa using h7
      have ha7 := ha.outside 0 _ (hw3z.slice 0 (cells n lab ptn level).starts.size
        (by omega)) hO7
      have hN7 : ∀ i < n, Nat31 (W3z i) := fun i hi => by
        by_cases hik : i < (cells n lab ptn level).starts.size
        · exact ⟨0, by decide, by rw [(hz i hi).1, ite_eq_left hik]; rfl⟩
        · have e := (hw3z.load i hi).symm.trans (ha7.load i (by omega))
          simp only [Nat.zero_le, true_and, Nat.zero_add, hik, ite_false] at e
          exact ⟨T i, hT i, Option.some.inj e⟩
      have hN8 : ∀ i < n, Nat31 (W3f i) := fun i hi => by
        rcases hkf i hi with e | e
        · rw [e]; exact hN7 i hi
        · exact e
      have ho : Outside m6 m8 (w 2) (0 + csize .Mint32 * ((0 : Nat) : Int))
          (0 + csize .Mint32 * (((0 + n : Nat)) : Int)) := by
        have := (outside_mono hout7 (Int.le_refl _) (show (0 : Int) + csize .Mint32 *
          ((cells n lab ptn level).starts.size : Int) ≤ 0 + csize .Mint32 * (n : Int) by
            simp only [show csize .Mint32 = 4 from rfl]; omega)).trans hout8
        simpa using this
      have hf := ha.outside 0 _ (hw3f.slice 0 n (by omega)) ho
      refine ⟨fun i => if hi : i < n then Classical.choose (hN8 i hi) else T i, fun i => ?_,
        hf.congr fun i _ => ?_⟩
      · by_cases hi : i < n
        · simp only [dite_eq_left hi]; exact (Classical.choose_spec (hN8 i hi)).1
        · simp only [dite_eq_right hi]; exact hT i
      · by_cases hi : i < n
        · simp only [Nat.zero_le, true_and, Nat.zero_add, hi, ite_true, Nat.sub_zero, dite_eq_left hi]
          exact (Classical.choose_spec (hN8 i hi)).2
        · simp only [Nat.zero_le, true_and, Nat.zero_add, hi, ite_false, dite_false]
    have hF8 := (hF7'.unch (hu8.mono fun _ hz => ⟨2, hz⟩)).temps
      (le' := le8) fun x hx => ho8 x (args_not_p x hx)
    have hmod8 := hF7'.mod23 (hu8.mono fun _ hz => .inl hz) hk82 hk83
    have hw1c := (hw1'.unch hu7 (hF6.not23 0 (.inl rfl))).unch hu8
      fun e => hF7.not23 0 (.inl rfl) (.inl e)
    have hw2c := (hw2'.unch hu7 (hF6.not23 1 (.inr rfl))).unch hu8
      fun e => hF7.not23 1 (.inr rfl) (.inl e)
    have hw4c := hw4z.unch hu8 (hF.wdist 3 2 (by decide))
    let cnt := countAt (Graph.ofGraph G) lab (cells n lab ptn level)
    have hb1 : (bestAt cnt K).1 < (cells n lab ptn level).starts.size := by
      rcases bestAt_bound cnt K with ⟨h0, -⟩ | ⟨-, h1, -⟩
      · exact absurd h0 hK0
      · exact h1
    -- `return START[j];`
    wp_step; wp_step
    apply wp_return_some_eval
    rw [Exec.evalExpr, eval_idx_l (pe := .Etempvar id.work1 (tptr tint)) (ofs := Ptrofs.zero)
      (e := empty_env) hw1c (by omega) (eval_wt hF8.t1) rfl rfl rfl (tl id.j) (bestAt cnt K).1
      (by omega) hj8 rfl, (hS1 (bestAt cnt K).1 hb1).1]
    simp only [typeof, cop, sparse.fn.bestcell_sg_core.fn_return_eq, Isautom.free_empty]
    have hst := hgood.startLt (bestAt cnt K).1 hb1
    have hb : Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level =
        (cells n lab ptn level).starts[(bestAt cnt K).1]! := by
      rw [bestcell_eq, ite_eq_right (by simpa [Array.isEmpty] using hK0),
        bestAt_choose (Graph.ofGraph G) lab (cells n lab ptn level) (by omega)]
    -- the model's run ends in the walk's arrays
    have hrun : NautyVerified.Sparse.BestcellSgCore.run (corePar G ev elen level lab ptn) (coreSt n W) =
        some (((Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level : Nat) : Int), σF) := by
      unfold NautyVerified.Sparse.BestcellSgCore.run
      rw [ite_eq_left hinp.dom, hinp.n_eq, e1']
      dsimp only
      rw [ite_eq_right hK0]
      show (match NautyVerified.Sparse.BestcellSgCore.cellLoop (corePar G ev elen level lab ptn) K K 0
          (0, -1) (NautyVerified.Sparse.BestcellSgCore.zero K 0 s1) with
        | ((j, _), s) => some (s.w1 j, s)) = _
      rw [hlF]
      show some (σF.w1 (bestAt cnt K).1, σF) = _
      rw [eF1, z1, (r1'.1 _ hb1).1, hb]
    have hagF : AgreesB m (wrs w n) m8 := hag6.trans (hag7.trans hag8)
    have hcert := cert_core (sg := Genv.to_senv sge.genv_genv) hn0 hnlt helen hd hfl hW hread
      (run_core hnlt helen hpre.levlt hins hrun) hagF.1
      (hw1c.congr (by rw [eF1, z1]; exact hR1)) (hw2c.congr (by rw [eF2, z2]; exact hR2'))
      (hw3f.congr hRF) (hw4c.congr (by rw [eF4]; exact hR4z))
    refine post_of (fun v => NautyVerified.Sparse.BestcellSgCore.Cert (Genv.to_senv sge.genv_genv)
      [.Vptr NB Ptrofs.zero] m v m8) ?_ rfl (Nat.le_of_lt (hb ▸ hst))
      ⟨(hmod6.trans hmod7).trans hmod8, (hik6.trans hik7).trans hik8, hH8,
        fun z h => hg8 _ (hg7 _ (hg6 _ h))⟩ hcert
    rw [hb, cast_int_long_ir ⟨by omega, by omega⟩]


end NautyVerified.Proofs.Sparse.Bestcell
