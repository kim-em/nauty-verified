import NautyVerified.Proofs.Sparse.Bestcell.CoreModel

/-!
# `bestcell_sg`'s pruned loop over the cells, with the model

`wp_prune`: the loop ends with `j` the first cell of greatest `countAt` (`bestAt`), as before
(`list_joins`, `joins_zero`, `countAt_le`, `bestAt_skip`), and now in lockstep with the model's
`cellLoop` (`Sparse.BestcellSgCore`): before cell `q` the model's state holds `HITS` and the
stack as the C does (`Rel`), and the rest of the model's loop from `q` is the whole loop's. A
count's `HITS` and stack are the model's by `count_sim` and `count_frame`. Every store is
inside the written regions (`AgreesB`).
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
open NautyVerified.Hybrid.Footprint (AgreesB)

namespace BC
export NautyVerified.Sparse.BestcellSgCore (Par St Inputs Inv cellLoop cellStep count count_sim
  count_frame rowL)
end BC

attribute [local instance] NautyEnv.sparse

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

section
variable {n : Nat} {m : mem} {le : temp_env} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs}
  {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {bl : block} {lofs : ptrofs}
  {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level : Nat}
  {w : Fin 4 → block} {o1b : ptrofs}

/-- The temporaries the pruned loop sets. -/
def PLocal (x : ident) : Prop :=
  x = id.i ∨ x = id.k ∨ x = id.vi ∨ x = id.di ∨ x = id.tc ∨ x = id.j ∨ x = id.maxcnt

instance (x : ident) : Decidable (PLocal x) := by unfold PLocal; infer_instance

theorem args_not_p : ∀ x, Args x → ¬ PLocal x := by
  intro x hx hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hx <;> decide

theorem plocal_set {le le' : temp_env} (ho : ∀ x, ¬ PLocal x → PTree.get x le' = PTree.get x le)
    {y : ident} (hy : PLocal y) (v : val) :
    ∀ x, ¬ PLocal x → PTree.get x (PTree.set y v le') = PTree.get x le := fun x hx => by
  rw [temps_gso _ _ (fun e => hx (by rw [e]; exact hy)), ho x hx]

/-- `j = 0; maxcnt = -1;` then `for (i = 0; i < nnt; ++i) { if (maxcnt >= nnt) break;
k = lab[START[i]]; di = d[k]; if (di > maxcnt) { vi = v[k]; k = bestcell_sg_count(...);
if (k > maxcnt) { j = i; maxcnt = k; } } }`: `j` ends as the full loop's `bestAt`. A count is at
most `d[k]` and at most `nnt` (`countAt_le`), so the cells skipped could not have replaced
the best so far (`bestAt_skip`). -/
theorem wp_prune {Q : Logic.Post} {c : Cells} {W1 W2 W3 : Nat → val} {P : BC.Par} {σz : BC.St}
    (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    (hgood : Good n lab c) (hP : BC.Inputs G lab ptn level P) (hI : BC.Inv n c σz)
    (hR3 : Rel n W3 σz.w3)
    (hw1 : ArrayAt m .Mint32 (w 0) 0 W1 n)
    (hW1 : ∀ k < c.starts.size, W1 k = .Vint (ir (c.starts[k]! : Int)) ∧
      W1 (n / 2 + k) = .Vint (ir (c.sizes[k]! : Int)))
    (hw2 : ArrayAt m .Mint32 (w 1) 0 W2 n) (hW2 : ∀ v < n, W2 v = .Vint (ir (c.nntcell[v]! : Int)))
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n)
    (hz : ∀ k < c.starts.size, W3 k = .Vint (ir 0))
    (hK : PTree.get id.nnt le = some (.Vint (ir (c.starts.size : Int))))
    (hj : PTree.get id.j le = some (.Vlong (lr 0)))
    (hmx : PTree.get id.maxcnt le = some (.Vint (ir (-1))))
    (hQ : ∀ le' m', PTree.get id.j le' =
        some (.Vlong (lr ((bestAt (countAt (Graph.ofGraph G) lab c) c.starts.size).1 : Int))) →
      Unch m m' (fun z => z = w 2) →
      (∃ W3', ArrayAt m' .Mint32 (w 2) 0 W3' n ∧ (∀ k < c.starts.size, W3' k = .Vint (ir 0)) ∧
        Kept W3 W3' n ∧ ∃ σF : BC.St, Rel n W3' σF.w3 ∧ σF.w1 = σz.w1 ∧ σF.w2 = σz.w2 ∧
          σF.w4 = σz.w4 ∧ BC.cellLoop P c.starts.size c.starts.size 0 (0, -1) σz =
            (bestAt (countAt (Graph.ofGraph G) lab c) c.starts.size, σF)) →
      HOut m m' (w 2) n → Keep m m' (w 2) → Keep m m' (w 3) → IKeeps m m' w →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, ¬ PLocal x → PTree.get x le' = PTree.get x le) → AgreesB m (wrs w n) m' →
      Q.normal E0 empty_env le' m') :
    Wp xi sge F (cloop pruneBody) Q empty_env le m := by
  have hnlt := h.nlt
  have hKn : 2 * c.starts.size ≤ n := by have := hgood.half; have := hgood.fle; omega
  let g := Graph.ofGraph G
  let K := c.starts.size
  let cnt := countAt g lab c
  let Pk := fun q => ((List.range q).foldl (pick g lab c) (Array.replicate K 0, 0, 0)).1
  have hPk : ∀ q, Zero K (Pk q) := fun q => zero_pick g lab c _ _ (zero_init K)
  have hcb : ∀ q < K, cnt q ≤ g.degree lab[c.starts[q]!]! ∧ cnt q ≤ K := fun q hq =>
    countAt_le hgood h.lsmall hq
  have hn23 : ∀ z, z = w 0 ∨ z = w 1 → ¬ (z = w 2 ∨ z = w 3) := by
    rintro z (rfl | rfl) (e | e)
    · exact h.wdist 0 2 (by decide) e
    · exact h.wdist 0 3 (by decide) e
    · exact h.wdist 1 2 (by decide) e
    · exact h.wdist 1 3 (by decide) e
  -- `maxcnt` lies in `[-1, K]`
  have hmb : ∀ q, q ≤ K → -1 ≤ (bestAt cnt q).2 ∧ (bestAt cnt q).2 ≤ K := fun q hq => by
    rcases bestAt_bound cnt q with ⟨-, e⟩ | ⟨-, h1, h2⟩
    · rw [e]; exact ⟨Int.le_refl _, show (-1 : Int) ≤ K by omega⟩
    · rw [h2]; have := (hcb (bestAt cnt q).1 (by omega)).2; omega
  -- the model's state `σ` before cell `q`, with `(j, maxcnt)` as `jm`
  let Md := fun (q : Nat) (jm : Nat × Int) (W3' : Nat → val) (σ : BC.St) => Rel n W3' σ.w3 ∧
    σ.w1 = σz.w1 ∧ σ.w2 = σz.w2 ∧ σ.w4 = σz.w4 ∧ (∀ x < K, σ.w3 x = 0) ∧
    BC.cellLoop P K K 0 (0, -1) σz = BC.cellLoop P K (K - q) q jm σ
  let A := fun (q : Nat) (jm : Nat × Int) (le' : temp_env) (m' : mem) => ∃ W3', ArrayAt m' .Mint32 (w 2) 0 W3' n ∧
    (∀ k < K, W3' k = .Vint (ir 0)) ∧ Kept W3 W3' n ∧ Unch m m' (fun z => z = w 2) ∧
    HOut m m' (w 2) n ∧ Keep m m' (w 2) ∧ Keep m m' (w 3) ∧ IKeeps m m' w ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    (∀ x, ¬ PLocal x → PTree.get x le' = PTree.get x le) ∧ AgreesB m (wrs w n) m' ∧
    ∃ σ, Md q jm W3' σ
  let St := fun (q r : Nat) (le' : temp_env) => PTree.get id.i le' = some (.Vint (ir q)) ∧
    PTree.get id.j le' = some (.Vlong (lr ((bestAt cnt r).1 : Int))) ∧
    PTree.get id.maxcnt le' = some (.Vint (ir (bestAt cnt r).2))
  have hexit : ∀ q jm le' m', A q jm le' m' →
      (∀ σ : BC.St, BC.cellLoop P K (K - q) q jm σ = (bestAt cnt K, σ)) →
      PTree.get id.j le' = some (.Vlong (lr ((bestAt cnt K).1 : Int))) →
      Q.normal E0 empty_env le' m' := by
    rintro q jm le' m' ⟨W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hik, hg, ho, hag, σ, hr, me1, me2, me4, -,
      hl⟩ hfin hj'
    exact hQ le' m' hj' hu ⟨W3', hw3', hz3, hkp, σ, hr, me1, me2, me4, by rw [hl, hfin]⟩ hout hk2 hk3
      hik hg ho hag
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  refine wp_loop (I := fun v t e' le' m' => t = E0 ∧ e' = empty_env ∧ ∃ q, q ≤ K ∧ v = K - q ∧
      St q q le' ∧ A q (bestAt cnt q) le' m')
    (J := fun v t e' le' m' => t = E0 ∧ e' = empty_env ∧ ∃ q, q < K ∧ v = K - q ∧
      St q (q + 1) le' ∧ A (q + 1) (bestAt cnt (q + 1)) le' m') ?_ ?_ (n := K)
    ⟨rfl, rfl, 0, Nat.zero_le _, rfl, ⟨temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hj,
      by rw [temps_gso _ _ (by decide)]; exact hmx⟩,
      W3, hw3, hz, Kept.refl _ _, Unch.refl _ _, Outside.refl _ _ _ _, Keep.refl _ _, Keep.refl _ _, IKeeps.refl _ _,
      fun _ h => h, fun x hx => temps_gso _ _ fun e => hx (.inl e), Hybrid.Footprint.AgreesB.refl _ _,
      σz, hR3, rfl, rfl, rfl, hI.w3, by simp [bestAt]⟩
  · rintro v t e' le' m' ⟨rfl, rfl, q, hqK, rfl, ⟨hi, hjq, hmq⟩, hA⟩
    have hA0 := hA
    obtain ⟨W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hik, hg, ho, hag, σ, hR, me1, me2, me4, hz0, hl⟩ := hA
    have hnnt' : PTree.get id.nnt le' = some (.Vint (ir K)) := by
      rw [ho _ (by decide)]; exact hK
    obtain ⟨hm1, hm2⟩ := hmb q hqK
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hi, hnnt', typeof, cop]
    rw [ir_lt (a := (q : Int)) (b := (K : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hqk : q < K
    · rw [ite_eq_left (by simpa using hqk)]
      apply wp_skip
      -- `if (maxcnt >= nnt) break;`
      wp_step; wp_step; wp_step
      apply wp_if_eval
      simp only [Exec.evalExpr, hmq, hnnt', typeof, cop]
      rw [ir_lt (a := (bestAt cnt q).2) (b := (K : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hge : (K : Int) ≤ (bestAt cnt q).2
      · rw [ite_eq_left (by simpa using hge)]
        apply wp_break
        simp only [E0_append]
        have hsk := bestAt_skip cnt q K (by omega) fun i h1 h2 => by have := (hcb i h2).2; omega
        refine hexit q _ le' m' hA0 (fun σ => ?_) ?_
        · rw [show K - q = (K - q - 1) + 1 by omega, BC.cellLoop, ite_eq_left (by omega), hsk]
        · rw [hsk]; exact hjq
      rw [ite_eq_right (by simpa using hge)]
      apply wp_skip
      have hf := (h.unch (hu.mono fun _ hz => ⟨2, hz⟩)).temps
        (le' := le') fun x hx => ho x (args_not_p x hx)
      have hw1' := hw1.unch hu fun e => hn23 _ (.inl rfl) (.inl e)
      have hw2' := hw2.unch hu fun e => hn23 _ (.inr rfl) (.inl e)
      have hst := hgood.startLt q hqk
      obtain ⟨st, hst'⟩ : ∃ st, st = c.starts[q]! := ⟨_, rfl⟩
      rw [← hst'] at hst
      have hu' := h.lsmall st hst
      obtain ⟨u, hu''⟩ : ∃ u, u = lab[st]! := ⟨_, rfl⟩
      rw [← hu''] at hu'
      have hcq : cnt q ≤ g.degree u ∧ cnt q ≤ K := by
        have := hcb q hqk; rw [← hst', ← hu''] at this; exact this
      -- `k = lab[START[i]];`
      wp_step; wp_step; wp_step
      apply wp_set_eval
      have e1 := eval_idx (pe := .Etempvar id.work1 (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
        (le := le') hw1' (by omega) (eval_wt hf.t1) rfl rfl rfl (tv id.i) q
        (by omega) hi rfl
      rw [(hW1 q hqk).1, ← hst'] at e1
      have e2 := eval_tidx (e := empty_env) (ty := tint) hf.larr (by omega) hf.hlab rfl rfl _ st hst e1 rfl
      rw [e2]
      have hku : ints lab st = .Vint (ir (u : Int)) := by
        rw [hu'']; rfl
      rw [hku]
      let le1 := PTree.set id.k (.Vint (ir (u : Int))) le'
      have hk1 : PTree.get id.k le1 = some (.Vint (ir (u : Int))) := temps_gss _ _ _
      have hf1 := hf.temps (le' := le1) fun x hx => temps_gso _ _ (by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      -- `di = d[k];`
      wp_step; wp_step; wp_step
      apply wp_set_eval
      rw [eval_tidx (e := empty_env) (ty := tint) hf1.darr (by omega) hf1.hd rfl rfl _ u hu'
        (by simp only [Exec.evalExpr]; exact hk1) rfl]
      let le2 := PTree.set id.di (dVals G u) le1
      show Wp xi sge F _ _ empty_env le2 m'
      have hf2 := hf1.temps (le' := le2) fun x hx => temps_gso _ _ (by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have ho2 : ∀ x, ¬ PLocal x → PTree.get x le2 = PTree.get x le :=
        plocal_set (plocal_set ho (.inr (.inl rfl)) _) (.inr (.inr (.inr (.inl rfl)))) _
      have hDn : g.degree u ≤ n := degree_lt G hu'
      have hdi2 : PTree.get id.di le2 = some (.Vint (ir ((g.degree u : Nat) : Int))) := temps_gss _ _ _
      have hmq2 : PTree.get id.maxcnt le2 = some (.Vint (ir (bestAt cnt q).2)) := by
        simp only [le2, le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hmq
      have hi2 : PTree.get id.i le2 = some (.Vint (ir q)) := by
        simp only [le2, le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hi
      have hj2 : PTree.get id.j le2 = some (.Vlong (lr ((bestAt cnt q).1 : Int))) := by
        simp only [le2, le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hjq
      -- the model's step at cell `q`
      have hmk : (P.lab (σ.w1 q).toNat).toNat = u := by
        rw [me1, (hI.w1 q hqk).1, ← hst', Int.toNat_natCast, hP.lab_nat hst, hu'']
      have hstep : ∀ r, BC.cellLoop P K (r + 1) q (bestAt cnt q) σ =
          BC.cellLoop P K r (q + 1) (BC.cellStep P q (bestAt cnt q) σ).1
            (BC.cellStep P q (bestAt cnt q) σ).2 := fun r => by
        rw [BC.cellLoop, ite_eq_right (by omega)]
      have hKq : K - q = (K - (q + 1)) + 1 := by omega
      have hdu : P.d u = ((g.degree u : Nat) : Int) := hP.dEq u hu'
      have hvu : P.v u = g.offsets[u]! := hP.vEq u hu'
      -- `if (di > maxcnt)`
      wp_step; wp_step
      apply wp_if_eval
      simp only [Exec.evalExpr, hdi2, hmq2, typeof, cop]
      rw [ir_lt (a := (bestAt cnt q).2) (b := ((g.degree u : Nat) : Int)) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
      by_cases hgt : (bestAt cnt q).2 < ((g.degree u : Nat) : Int)
      · rw [ite_eq_left (by simpa using hgt)]
        -- `vi = v[k];`
        wp_step; wp_step; wp_step
        apply wp_set_eval
        rw [eval_tidx (e := empty_env) (ty := tulong) hf2.varr (by omega) hf2.hv rfl rfl _ u hu'
          (by simp only [Exec.evalExpr, le2]; rw [temps_gso _ _ (by decide)]; exact hk1) rfl]
        let le3 := PTree.set id.vi (vVals G u) le2
        show Wp xi sge F _ _ empty_env le3 m'
        have hf3 := hf2.temps (le' := le3) fun x hx => temps_gso _ _ (by
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have hvi3 : PTree.get id.vi le3 = some (.Vlong (lr ((g.offsets[u]! : Nat) : Int))) :=
          temps_gss _ _ _
        have hdi3 : PTree.get id.di le3 = some (.Vint (ir ((g.degree u : Nat) : Int))) := by
          simp only [le3]; rw [temps_gso _ _ (by decide)]; exact hdi2
        have hlast := offsets_last G (show u + 1 ≤ n by omega)
        have hmono := offsets_le G (show u ≤ u + 1 by omega) (show u + 1 ≤ n by omega)
        have hVD : g.offsets[u]! + g.degree u ≤ G.neighbors.size := by
          show (Graph.ofGraph G).offsets[u]! + ((Graph.ofGraph G).offsets[u + 1]! -
            (Graph.ofGraph G).offsets[u]!) ≤ G.neighbors.size
          omega
        obtain ⟨hPs, hPz⟩ := hPk q
        let R := List.range' g.offsets[u]! (g.degree u)
        have hRb : ∀ k ∈ rowCells g c.nntcell R, k < (Pk q).size := fun k hk => by
          rw [hPs]; exact rowCells_lt hgood hVD k hk
        obtain ⟨hL1, -, hL3⟩ := list_joins g c.nntcell c.sizes hPz R hRb
        apply wp_seq; simp only [seqPost, Post.after]
        refine wp_countCall (H := Pk q) hf3 hgood hw1' (fun k hk => (hW1 k hk).2) hw2' hW2 hvi3 hdi3
          hVD hDn hPs hPz hw3' (fun k hk => by rw [hz3 k hk, hPz k]; rfl) ?_
        intro le4 m4 W3b hw3b hW3b hk4 hkp4 hu4 hout4 hk42 hik4 hg4 ho4 hst4 hfr4 hag4
        rw [hL3] at hW3b hk4
        have hJ := joins_zero g c.nntcell c.sizes (h := Pk q) hPz u
        have eJ : joins g c.nntcell c.sizes (Pk q) u = R.foldl (countStep g c.nntcell c.sizes)
            (R.foldl (hitStep g c.nntcell) (Pk q), 0) := rfl
        have eC : cnt q = (joins g c.nntcell c.sizes (Pk q) u).2 := by
          rw [hu'', hst']; rfl
        -- the model's count of the same row
        have hIσ : BC.Inv n c σ := ⟨fun k hk => by rw [me1]; exact hI.w1 k hk,
          fun v hv => by rw [me2]; exact hI.w2 v hv, hz0⟩
        obtain ⟨m1, -, -, m4'⟩ := BC.count_sim hP hgood hKn (fun k hk => (hIσ.w1 k hk).2) hIσ.w2
          hIσ.w3 (hPk q) hu'
        obtain ⟨f1, f2, f3, f4, f5⟩ := BC.count_frame hP hgood hKn hIσ.w2 hIσ.w3 (hPk q) hu'
        have hmc : ((BC.count P σ (P.v u) (P.d u).toNat).2 : Int) = (cnt q : Int) := by
          rw [m1, eC]
        have hRb' : Rel n W3b (BC.count P σ (P.v u) (P.d u).toNat).1.w3 := fun i hi => by
          by_cases hiK : i < K
          · have hj0 := hJ.2.1 i
            rw [eJ] at hj0
            rw [m4' i hiK, hW3b i hiK, hj0]; rfl
          by_cases hiS : n / 2 ≤ i ∧ i < n / 2 + (BC.rowL G c (Pk q) u).2.length
          · have e := hst4 (i - n / 2) (by
              show _ < (BC.rowL G c (Pk q) u).2.length; omega)
            rw [show n / 2 + (i - n / 2) = i by omega] at e
            rw [e, show i = n / 2 + (i - n / 2) by omega, f1 _ (by omega),
              show n / 2 + (i - n / 2) - n / 2 = i - n / 2 by omega]
          · rw [hfr4 i hi (by omega) (by
              show i < n / 2 ∨ n / 2 + (BC.rowL G c (Pk q) u).2.length ≤ i; omega),
              f2 i (by omega) (by omega)]
            exact hR i hi
        rw [eJ] at hJ eC
        rw [← eC] at hk4
        have ho3 : ∀ x, ¬ PLocal x → PTree.get x le3 = PTree.get x le :=
          plocal_set ho2 (.inr (.inr (.inl rfl))) _
        have ho4' : ∀ x, ¬ PLocal x → PTree.get x le4 = PTree.get x le := fun x hx => by
          rw [ho4 x (fun e => hx (.inr (.inr (.inr (.inr (.inl e))))))
            (fun e => hx (.inr (.inl e))), ho3 x hx]
        have hA4 : ∀ jm', BC.cellLoop P K K 0 (0, -1) σz = BC.cellLoop P K (K - (q + 1)) (q + 1) jm'
            (BC.count P σ (P.v u) (P.d u).toNat).1 → A (q + 1) jm' le4 m4 := fun jm' hl' =>
          ⟨W3b, hw3b, fun k hk => by rw [hW3b k hk, hJ.2.1 k]; rfl,
          hkp.trans hkp4, hu.trans hu4, hout.trans hout4,
          hk2.trans hk42, hk3.trans (Keep.unch hu4 (hf.wdist 3 2 (by decide))), hik.trans hik4,
          fun z hz => hg4 _ (hg _ hz), ho4', hag.trans hag4, _, hRb', by rw [f3, me1], by rw [f4, me2],
          by rw [f5, me4], m4', hl'⟩
        -- the model's `cellStep` counts too
        have hcs : BC.cellStep P q (bestAt cnt q) σ =
            (if ((BC.count P σ (P.v u) (P.d u).toNat).2 : Int) > (bestAt cnt q).2 then
              (q, ((BC.count P σ (P.v u) (P.d u).toNat).2 : Int)) else bestAt cnt q,
             (BC.count P σ (P.v u) (P.d u).toNat).1) := by
          unfold BC.cellStep
          rw [hmk, ite_eq_left (by rw [hdu]; omega)]
          generalize BC.count P σ (P.v u) (P.d u).toNat = C
          obtain ⟨s', k⟩ := C
          dsimp only
          split <;> rfl
        have hi4 : PTree.get id.i le4 = some (.Vint (ir q)) := by
          rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide)]; exact hi2
        have hj4 : PTree.get id.j le4 = some (.Vlong (lr ((bestAt cnt q).1 : Int))) := by
          rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide)]; exact hj2
        have hmq4 : PTree.get id.maxcnt le4 = some (.Vint (ir (bestAt cnt q).2)) := by
          rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide)]; exact hmq2
        have hS := bestAt_succ cnt q
        -- `if (k > maxcnt) { j = i; maxcnt = k; }`
        wp_step; wp_step
        apply wp_if_eval
        simp only [Exec.evalExpr, hk4, hmq4, typeof, cop]
        rw [ir_lt (a := (bestAt cnt q).2) (b := ((cnt q : Nat) : Int)) ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩]
        by_cases hlt : (bestAt cnt q).2 < ((cnt q : Nat) : Int)
        · rw [ite_eq_left (by simpa using hlt)]
          rw [ite_eq_left hlt] at hS
          wp_step; wp_step; wp_step
          apply wp_set_eval
          simp only [Exec.evalExpr, hi4, typeof, cop]
          rw [cast_int_long_ir (a := (q : Int)) ⟨by omega, by omega⟩]
          wp_step; wp_step
          apply wp_set_eval
          simp only [Exec.evalExpr]
          rw [temps_gso _ _ (by decide), hk4]
          refine ⟨by simp, by simp, q, hqk, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
          · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hi4
          · rw [temps_gso _ _ (by decide), temps_gss, hS]
          · rw [temps_gss, hS]
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hA4 (bestAt cnt (q + 1)) (by
              rw [hl, hKq, hstep, hcs, hmc, ite_eq_left (by omega), hS])
            have pj : PLocal id.j := by decide
            have pm : PLocal id.maxcnt := by decide
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, plocal_set (plocal_set a11 pj _) pm _, a12⟩
        · rw [ite_eq_right (by simpa using hlt)]
          rw [ite_eq_right hlt] at hS
          apply wp_skip
          exact ⟨by simp, rfl, q, hqk, rfl, ⟨hi4, by rw [hS]; exact hj4, by rw [hS]; exact hmq4⟩,
            hA4 _ (by rw [hl, hKq, hstep, hcs, hmc, ite_eq_right (by omega), hS])⟩
      · rw [ite_eq_right (by simpa using hgt)]
        apply wp_skip
        have hS : bestAt cnt (q + 1) = bestAt cnt q := by
          rw [bestAt_succ, ite_eq_right_iff.2 fun h' => absurd h' (by have := hcq.1; omega)]
        refine ⟨by simp, rfl, q, hqk, rfl, ⟨hi2, by rw [hS]; exact hj2, by rw [hS]; exact hmq2⟩,
          W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hik, hg, ho2, hag, σ, hR, me1, me2, me4, hz0, ?_⟩
        rw [hl, hKq, hstep, hS]
        congr 1
        · unfold BC.cellStep; rw [hmk, ite_eq_right (by rw [hdu]; omega)]
        · unfold BC.cellStep; rw [hmk, ite_eq_right (by rw [hdu]; omega)]
    · rw [ite_eq_right (by simpa using hqk)]
      apply wp_break
      have : q = K := by omega
      subst this
      exact hexit K _ le' m' hA0 (fun σ => by rw [Nat.sub_self]; rfl) hjq
  · rintro v t e' le' m' ⟨rfl, rfl, q, hqK, rfl, ⟨hi, hjq, hmq⟩, hA⟩
    obtain ⟨W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hik, hg, ho, hA'⟩ := hA
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hi, typeof, cop, ir_add]
    refine ⟨K - (q + 1), by omega, by simp, by simp, q + 1, by omega, rfl, ⟨?_,
      by rw [temps_gso _ _ (by decide)]; exact hjq, by rw [temps_gso _ _ (by decide)]; exact hmq⟩,
      W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hik, hg, plocal_set ho (.inl rfl) _, hA'⟩
    rw [temps_gss]; push_cast; rfl


end

end NautyVerified.Proofs.Sparse.Bestcell
