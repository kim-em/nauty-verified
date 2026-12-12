import NautyVerified.Proofs.Sparse.Refine.Nontrivial.Clear

/-!
# The neighbour loop of `refine_sg_hits`

`CRep L s S c`: memory holds the count state `c` of the splitter state `s`
(`HITS` its hit counts, `HITCELL` its touched starts, the first mark array
equal to its stamp exactly at the cells `c` marks). `wp_edge`: one neighbour
(`edgeBodyH`, once `j` holds it) computes `countEdge`; `wp_edgeLoopN`: the
loop `downLoop edgeBodyH` over the neighbours of the vertex at position `q`,
the row pointer `ep` walking from its first neighbour, computes `countVertex`.
-/

namespace NautyVerified.Proofs.Sparse.Refine.Nontrivial

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs.Sparse NautyVerified.Proofs.Sparse.Refine
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Sparse.Distvals (cast_b)
open NautyVerified.Proofs.Alloc (Keep)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph CountScan)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls} {n : Nat} {L : Loc} {G : Hex.SparseGraph n} {S : Scr}

/-- Memory holds the count state `c` of `s`. -/
structure CRep (s : RefineSt n) (S : Scr) (c : CS) : Prop where
  hits : S.w3 = c.2.1
  touched : ∀ i < c.2.2.size, S.w4 i = .Vint (ir c.2.2[i]!)
  marks : ∀ k < n, (S.mk1 k = S.st1 ↔ c.1[k]! = s.stamp + 1)

/-- The temporaries the neighbour loop assigns. -/
abbrev edgeTemps : List ident := [id.«j», id.«k», id.«hitcells», idOf 704, idOf 705]

/-- A count state's touched starts number at most `n`. -/
theorem touched_le {s : RefineSt n} {c : CS} {seen : List Nat}
    (h : CountScan n s.stamp s.marks c.1 c.2.2 s.cellstart c.2.1 seen) : c.2.2.size ≤ n := by
  have hs := List.Nodup.length_le_of_subset h.touch.nodup (l₂ := List.range n)
    fun x hx => List.mem_range.2 ((h.touch.members x).mp hx).1
  simpa using hs

/-- One neighbour of the vertex at position `q`, the `r`-th. -/
theorem wp_edge {Q : Post} {le : temp_env} {m : mem} {s : RefineSt n} {c : CS} {split q r : Nat}
    (hok : Ok n L) (hm : Mem m L G s S) (hr : Rep L s S) (ht : Callee.HT le L n S.st1)
    (hv : s.Valid L.level) (hcr : CRep s S c)
    (hscan : CountScan n s.stamp s.marks c.1 c.2.2 s.cellstart c.2.1 (seenTo (.ofGraph G) s split q r))
    (hq : q < n) (hsq : split ≤ q) (hrd : r < deg (.ofGraph G) s q)
    (hjv : PTree.get id.«j» le =
      some (.Vint (ir ((Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[s.lab[q]!]! + r)))))
    (hhc : PTree.get id.«hitcells» le = some (.Vint (ir c.2.2.size)))
    (hQ : ∀ le' m' S', Mem m' L G s S' → Rep L s S' → S'.st1 = S.st1 →
      CRep s S' (countEdge s c ((Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[s.lab[q]!]! + r))) →
      Frame L m m' →
      PTree.get id.«hitcells» le' = some (.Vint (ir (countEdge s c
        ((Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[s.lab[q]!]! + r))).2.2.size)) →
      (∀ x, x ∉ edgeTemps → PTree.get x le' = PTree.get x le) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f edgeBodyH Q empty_env le m := by
  have hnl := hok.nlt
  have hl := Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab hq
  let off := (Graph.ofGraph G).offsets[s.lab[q]!]!
  have hlo := G.offset_mono (i := s.lab[q]!) (j := s.lab[q]! + 1) (by omega) (by omega)
  have hhi := G.offset_le (i := s.lab[q]! + 1) (by omega)
  have hb : off + r < G.neighbors.size := by
    simp only [deg, Graph.ofGraph] at hrd; simp only [off, Graph.ofGraph]; omega
  let j := (Graph.ofGraph G).neighbor (off + r)
  have hj : j < n := neighbor_lt G hb
  have hscan' := edge_scan hv hj hscan
  rw [← seenTo_succ _ _ _ _ _ hrd] at hscan'
  have hj1 : Exec.evalExpr sge empty_env le m (tv id.«j») = some (.Vint (ir j)) := hjv
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [Callee.eval_cst hm ht.cst hj1 rfl (by have := hok.c1; omega), hr.starts j hj]
  let k := s.cellstart[j]!
  have hkk : k = s.cellstart[j]! := rfl
  have hkle : k ≤ n := hv.index.vertex_le hv.size hv.closed hv.lab hj
  let le2 := PTree.set id.«k» (.Vint (ir k)) le
  have ht2 : Callee.HT le2 L n S.st1 := ht.set _ (by decide)
  have hk2 : Exec.evalExpr sge empty_env le2 m (tv id.«k») = some (.Vint (ir k)) := by
    simp only [Exec.evalExpr, le2, temps_gss]
  have hfr2 : ∀ x, x ∉ edgeTemps → PTree.get x le2 = PTree.get x le := fun x hx => by
    simp only [le2]
    rw [temps_gso _ _ (fun h => hx (by simp [h]))]
  have hhc2 : PTree.get id.«hitcells» le2 = some (.Vint (ir c.2.2.size)) := by
    simp only [le2]; rw [temps_gso _ _ (by decide)]; exact hhc
  wp_step; wp_step
  apply wp_if_eval
  rw [eval_binop hk2 (show Exec.evalExpr sge empty_env le2 m (tv id.«n») = _ from ht2.n)]
  simp only [typeof, cop]
  rw [ir_eq (a := (k : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases hkn : k = n
  · rw [show decide ((k : Int) = n) = true from decide_eq_true (by omega)]
    simp (config := {decide := true}) only [cop, ite_false]
    apply wp_skip
    have hce : countEdge s c j = c := by
      unfold countEdge; simp only [show s.cellstart[j]! = n from hkn, bne_self_eq_false,
        Bool.false_eq_true, ite_false]
    exact hQ le2 m S hm hr rfl (by rw [show (Graph.ofGraph G).neighbor (off + r) = j from rfl, hce]; exact hcr)
      (Frame.refl _ _) (by rw [show (Graph.ofGraph G).neighbor (off + r) = j from rfl, hce]; exact hhc2)
      hfr2
  · have hkn' : k < n := by omega
    rw [show decide ((k : Int) = n) = false from decide_eq_false (by omega)]
    simp (config := {decide := true}) only [cop, ite_true]
    let c' := countEdge s c j
    have hsc' : c'.2.2.size ≤ n := touched_le hscan'
    have tail : ∀ (m1 : mem) (S1 : Scr) (le' : temp_env), Mem m1 L G s S1 → Rep L s S1 →
        S1.st1 = S.st1 →
        Frame L m m1 → Callee.HT le' L n S.st1 → PTree.get id.«j» le' = some (.Vint (ir j)) →
        CRep s { S1 with w3 := S1.w3.set! j (S1.w3[j]! + 1) } c' →
        PTree.get id.«hitcells» le' = some (.Vint (ir c'.2.2.size)) →
        (∀ x, x ∉ edgeTemps → PTree.get x le' = PTree.get x le) →
        S1.w3[j]! + 1 < 2147483648 →
        Wp xi sge f (sk (.Sassign (ix id.«hts» (tv id.«j»))
          (.Ebinop .Oadd (ix id.«hts» (tv id.«j»)) (ci 1 tint) tint))) Q empty_env le' m1 := by
      intro m1 S1 le' hm1 hr1 hs1 hf1 ht' hj' hcr' hhc' hfr' hsm
      wp_step; wp_step
      have hj1' : Exec.evalExpr sge empty_env le' m1 (tv id.«j») = some (.Vint (ir j)) := hj'
      refine Callee.wp_storeHts hok hm1 hr1.w3size ht'.hts hj1' rfl hj (x := S1.w3[j]! + 1)
        (rhs := .Ebinop .Oadd (ix id.«hts» (tv id.«j»)) (ci 1 tint) tint) ?_ rfl ?_
      · rw [eval_binop (Callee.eval_hts hok hm1 ht'.hts hj1' rfl hj) (by rfl)]
        simp only [typeof, cop, ir_add]; push_cast; rfl
      intro m2 hm2 hf2
      refine hQ le' m2 _ hm2 ⟨hr1.starts, hr1.queue, by simpa using hr1.w3size, fun i hi => ?_,
        hr1.ptnSmall⟩ hs1 hcr' (hf1.trans hf2) hhc' hfr'
      by_cases hij : i = j
      · subst hij; rw [Array.getElem!_set!_self _ _ _ (by rw [hr1.w3size]; exact hi)]; exact hsm
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hij)]; exact hr1.w3small i hi
    have hjseen : j ∈ seenTo (.ofGraph G) s split q (r + 1) := by
      rw [seenTo_succ _ _ _ _ _ hrd]; simp [j, off]
    have hcnt : c'.2.1[j]! ≤ q - split + 1 :=
      count_le G hv hq hscan' hj hkn' (List.mem_map.mpr ⟨j, hjseen, rfl⟩)
    have hj2 : PTree.get id.«j» le2 = some (.Vint (ir j)) := by
      simp only [le2]; rw [temps_gso _ _ (by decide)]; exact hjv
    have hm1n := hok.mc1
    apply wp_seq; simp only [seqPost, Post.after]
    wp_step; wp_step
    apply wp_if_eval
    rw [eval_binop (Callee.eval_vm1 hm ht2.vm hk2 rfl (by omega)) (Callee.eval_ptmp ht2.mv)]
    simp only [typeof, cop]
    have hbd := hm.k1.bounds k (by omega)
    have hst := hm.k1.val32
    rw [ir_eq (a := S.mk1 k) (b := (S.st1 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    have hmk := hcr.marks k hkn'
    by_cases hmark : S.mk1 k = S.st1
    · rw [show decide (S.mk1 k = (S.st1 : Int)) = true from decide_eq_true hmark]
      simp (config := {decide := true}) only [cop, ite_false]
      apply wp_skip
      have hm' : c.1[k]! = s.stamp + 1 := hmk.mp hmark
      have hce : c' = (c.1, c.2.1.set! j (c.2.1[j]! + 1), c.2.2) := by
        simp only [c', countEdge, show (s.cellstart[j]! != n) = true by simpa using hkn,
          ite_true, show c.1[s.cellstart[j]!]! = s.stamp + 1 from hm', bne_self_eq_false,
          Bool.false_eq_true, ite_false]
      refine tail m S le2 hm hr rfl (Frame.refl _ _) ht2 hj2 ?_ (by rw [hce]; exact hhc2) hfr2 ?_
      · rw [hce]
        exact ⟨by simp only [hcr.hits], hcr.touched, hcr.marks⟩
      · have := hcnt
        rw [hce] at this
        simp only at this
        rw [Array.getElem!_set!_self _ _ _ (by rw [← hcr.hits, hr.w3size]; exact hj)] at this
        rw [hcr.hits]; omega
    · rw [show decide (S.mk1 k = (S.st1 : Int)) = false from decide_eq_false hmark]
      simp (config := {decide := true}) only [cop, ite_true]
      have hm' : ¬ c.1[k]! = s.stamp + 1 := fun h => hmark (hmk.mpr h)
      have hc := hv.index.vertex_cell hv.size hv.closed hv.lab hj (show s.cellstart[j]! ≠ n from hkn)
      dsimp only at hc
      let e := s.cellend[k]!
      have hek : e = s.cellend[k]! := rfl
      have hke : k < e ∧ e < n := hc.2
      let cl := clearCell s.lab k (e + 1 - k) c.2.1
      have hce : c' = (c.1.set! k (s.stamp + 1), cl.set! j (cl[j]! + 1), c.2.2.push k) := by
        simp only [c', countEdge, show (s.cellstart[j]! != n) = true by simpa using hkn, ite_true,
          show (c.1[s.cellstart[j]!]! != s.stamp + 1) = true by simpa using hm']
        rfl
      wp_step; wp_step; wp_step
      refine Callee.wp_storeVm1 hok hm ht2.vm ht2.mv hk2 rfl (by omega) ?_
      intro m1 hm1 hf1
      dsimp only
      wp_step; wp_step; wp_step; wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr]
      rw [hhc2]
      wp_step
      simp only [temps_gss, typeof, cop, ir_add]
      have hsz1 : c.2.2.size + 1 = c'.2.2.size := by rw [hce]; simp
      let le3 := PTree.set id.«hitcells» (.Vint (ir ((c.2.2.size : Int) + 1)))
        (PTree.set (idOf 704) (.Vint (ir c.2.2.size)) le2)
      have ht3 : Callee.HT le3 L n S.st1 := (ht2.set _ (by decide)).set _ (by decide)
      have h751 : Exec.evalExpr sge empty_env le3 m1 (tv (idOf 704)) = some (.Vint (ir c.2.2.size)) := by
        simp only [Exec.evalExpr, le3]; rw [temps_gso _ _ (by decide), temps_gss]
      have hk3 : Exec.evalExpr sge empty_env le3 m1 (tv id.«k») = some (.Vint (ir k)) := by
        simp only [Exec.evalExpr, le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]
        exact hk2
      refine Callee.wp_storeHcl (le := le3) hok hm1 ht3.hcl h751 rfl (by have := hok.c4; omega) hk3 rfl ?_
      intro m2 hm2 hf2
      have hr2 : Rep L s { S with mk1 := Trivial.setMark S.mk1 k S.st1, w4 := upd S.w4 c.2.2.size (.Vint (ir k)) } :=
        ⟨hr.starts, hr.queue, hr.w3size, hr.w3small, hr.ptnSmall⟩
      have hk3' : PTree.get id.«k» le3 = some (.Vint (ir k)) := hk3
      refine wp_clearLoop (a := k) (e := e) hok hm2 hr2 ht3 (fun i hi => Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab hi)
        (Nat.le_of_lt hc.2.1) hc.2.2 (fun p h1 h2 => hc.1.2.2.1 p h1 (by
          have h3 := hc.2.1; dsimp only [e, k] at h1 h2 h3 ⊢; omega))
        (by have h4 := hc.1.2.2.2; have h3 := hc.2.1; dsimp only [e, k] at h4 h3 ⊢
            rwa [show s.cellstart[j]! + (s.cellend[s.cellstart[j]!]! + 1 - s.cellstart[j]!) - 1 =
              s.cellend[s.cellstart[j]!]! by omega] at h4) hk3' ?_
      intro le4 m3 hm3 hf3 hk4 hfr4
      have ht4 := ht3.frame hfr4 (by decide)
      have hcl : clearCell s.lab k (e + 1 - k) S.w3 = cl := by simp only [cl, hcr.hits]
      have hw := clear_writes (lab := s.lab) (hcr.hits ▸ hr.w3size) k (e + 1 - k)
        (fun q' _ h2 => Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab (by
          have h5 : q' < k + (e + 1 - k) := h2
          omega))
      have hclsz : cl.size = n := hw.size
      have hfr3 : ∀ x, x ∉ edgeTemps → PTree.get x le4 = PTree.get x le := fun x hx => by
        rw [hfr4 x (fun h => hx (by simp at h; rcases h with h | h <;> simp [h])),
          temps_gso _ _ (fun h => hx (by simp [h])),
          temps_gso _ _ (fun h => hx (by simp [h]))]
        exact hfr2 x hx
      refine tail m3 _ le4 hm3 ⟨hr.starts, hr.queue, ?_, ?_, hr.ptnSmall⟩ rfl ((hf1.trans hf2).trans hf3) ht4
        ?_ ?_ ?_ hfr3 ?_
      · simp only [hcl, hclsz]
      · intro i hi
        simp only [hcl]
        rw [show cl[i]! = _ from hw.get i hi]
        split
        · omega
        · rw [← hcr.hits]; exact hr.w3small i hi
      · rw [hfr4 _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hj2
      · rw [hce]
        refine ⟨by simp only [hcl], fun i hi => ?_, fun x hx => ?_⟩
        · simp only [Array.size_push] at hi
          simp only [upd]
          by_cases hie : i = c.2.2.size
          · subst hie; simp
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hie), hcr.touched i (by omega),
              getElem!_pos (c.2.2.push k) i (by simp; omega), getElem!_pos c.2.2 i (by omega),
              Array.getElem_push_lt (by omega)]
        · by_cases hxk : x = k
          · subst hxk
            simp only [Trivial.setMark, ite_true, true_iff]
            rw [Array.getElem!_set!_self _ _ _ (by rw [hscan.touch.writes.size]; exact hkn')]
          · simp only [Trivial.setMark, hxk, ite_false]
            rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hxk)]
            exact hcr.marks x hx
      · rw [hfr4 _ (by decide)]; simp only [le3, temps_gss]; rw [← hsz1]; push_cast; rfl
      · have := hcnt
        rw [hce] at this
        simp only at this
        rw [Array.getElem!_set!_self _ _ _ (by rw [hclsz]; exact hj)] at this
        simp only [hcl]; omega

/-- The `r`-th neighbour of the vertex at position `q` is a vertex. -/
theorem edge_lt {s : RefineSt n} {level q r : Nat} (hv : s.Valid level) (hq : q < n)
    (hrd : r < deg (.ofGraph G) s q) :
    (Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[s.lab[q]!]! + r) < n := by
  have hl := Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab hq
  have hlo := G.offset_mono (i := s.lab[q]!) (j := s.lab[q]! + 1) (by omega) (by omega)
  have hhi := G.offset_le (i := s.lab[q]! + 1) (by omega)
  exact neighbor_lt G (by simp only [deg, Graph.ofGraph] at hrd ⊢; omega)

/-- The temporaries the neighbour loop assigns, with the row pointer and the degree count. -/
abbrev loopTemps : List ident :=
  [id.«j», id.«k», id.«hitcells», idOf 704, idOf 705, id.«ep», id.«di»]

/-- The loop over the neighbours of the vertex at position `q`, `ep` at its first neighbour and
`di` its degree. -/
theorem wp_edgeLoopN {Q : Post} {le : temp_env} {m : mem} {s : RefineSt n} {c : CS} {split q : Nat}
    (hok : Ok n L) (hm : Mem m L G s S) (hr : Rep L s S) (ht : Callee.HT le L n S.st1)
    (hv : s.Valid L.level) (hcr : CRep s S c)
    (hscan : CountScan n s.stamp s.marks c.1 c.2.2 s.cellstart c.2.1 (seenTo (.ofGraph G) s split q 0))
    (hq : q < n) (hsq : split ≤ q)
    (hep : PTree.get id.«ep» le =
      some (.Vptr L.be (Callee.epOf L (Graph.ofGraph G).offsets[s.lab[q]!]!)))
    (hdi : PTree.get id.«di» le = some (.Vint (ir (deg (.ofGraph G) s q))))
    (hhc : PTree.get id.«hitcells» le = some (.Vint (ir c.2.2.size)))
    (hQ : ∀ le' m' S', Mem m' L G s S' → Rep L s S' → S'.st1 = S.st1 →
      CRep s S' (countVertex (.ofGraph G) s c q) →
      CountScan n s.stamp s.marks (countVertex (.ofGraph G) s c q).1
        (countVertex (.ofGraph G) s c q).2.2 s.cellstart (countVertex (.ofGraph G) s c q).2.1
        (seenTo (.ofGraph G) s split (q + 1) 0) →
      Frame L m m' →
      PTree.get id.«hitcells» le' = some (.Vint (ir (countVertex (.ofGraph G) s c q).2.2.size)) →
      (∀ x, x ∉ loopTemps → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge f (downLoop edgeBodyH) Q empty_env le m := by
  have hnl := hok.nlt
  let D := deg (.ofGraph G) s q
  let off := (Graph.ofGraph G).offsets[s.lab[q]!]!
  have hl := Hex.GraphIso.Nauty.Sparse.perm_bound hv.lab hq
  have hD : D ≤ n := degree_lt G hl
  have hlo := G.offset_mono (i := s.lab[q]!) (j := s.lab[q]! + 1) (by omega) (by omega)
  have hhi := G.offset_le (i := s.lab[q]! + 1) (by omega)
  let I := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ r S', r ≤ D ∧ v = D - r ∧ Mem m' L G s S' ∧ Rep L s S' ∧ S'.st1 = S.st1 ∧
      CRep s S' (edgesTo (.ofGraph G) s c q r) ∧
      CountScan n s.stamp s.marks (edgesTo (.ofGraph G) s c q r).1 (edgesTo (.ofGraph G) s c q r).2.2
        s.cellstart (edgesTo (.ofGraph G) s c q r).2.1 (seenTo (.ofGraph G) s split q r) ∧
      Frame L m m' ∧ PTree.get id.«ep» le' = some (.Vptr L.be (Callee.epOf L (off + r))) ∧
      PTree.get id.«di» le' = some (.Vint (ir ((D - r : Nat) : Int))) ∧
      PTree.get id.«hitcells» le' = some (.Vint (ir (edgesTo (.ofGraph G) s c q r).2.2.size)) ∧
      ∀ x, x ∉ loopTemps → PTree.get x le' = PTree.get x le
  let J := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ r S', r < D ∧ v = D - r ∧ Mem m' L G s S' ∧ Rep L s S' ∧ S'.st1 = S.st1 ∧
      CRep s S' (edgesTo (.ofGraph G) s c q (r + 1)) ∧
      CountScan n s.stamp s.marks (edgesTo (.ofGraph G) s c q (r + 1)).1
        (edgesTo (.ofGraph G) s c q (r + 1)).2.2 s.cellstart (edgesTo (.ofGraph G) s c q (r + 1)).2.1
        (seenTo (.ofGraph G) s split q (r + 1)) ∧
      Frame L m m' ∧ PTree.get id.«ep» le' = some (.Vptr L.be (Callee.epOf L (off + (r + 1)))) ∧
      PTree.get id.«di» le' = some (.Vint (ir ((D - r : Nat) : Int))) ∧
      PTree.get id.«hitcells» le' = some (.Vint (ir (edgesTo (.ofGraph G) s c q (r + 1)).2.2.size)) ∧
      ∀ x, x ∉ loopTemps → PTree.get x le' = PTree.get x le
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := D - 0)
    ⟨rfl, rfl, 0, S, Nat.zero_le _, rfl, hm, hr, rfl, hcr, hscan, Frame.refl _ _, hep,
      by simpa using hdi, hhc, fun _ _ => rfl⟩
  · rintro v tr e' le' m' ⟨rfl, rfl, r, S', hr', rfl, hm', hr2, hs', hcr', hsc', hf, hep', hdi', hhc', ho⟩
    have ht' : Callee.HT le' L n S'.st1 := hs' ▸ ht.frame ho (by decide)
    wp_step; wp_step; wp_step
    apply wp_if_eval
    rw [eval_binop (show Exec.evalExpr sge empty_env le' m' (tv id.«di») = _ from hdi') (by rfl)]
    simp only [typeof, cop]
    rw [ir_lt (a := (0 : Int)) (b := ((D - r : Nat) : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hrD : r < D
    · rw [show decide ((0 : Int) < ((D - r : Nat) : Int)) = true from decide_eq_true (by omega)]
      simp (config := {decide := true}) only [cop, ite_true]
      apply wp_skip
      have hb : off + r < G.neighbors.size := by
        simp only [D, deg, Graph.ofGraph] at hrD; simp only [off, Graph.ofGraph]; omega
      wp_step; wp_step; wp_step
      apply wp_set_eval
      rw [Callee.eval_ep hm' hep' hb]
      let le1 := PTree.set id.«j» (.Vint (ir ((Graph.ofGraph G).neighbor (off + r)))) le'
      have hep1 : PTree.get id.«ep» le1 = some (.Vptr L.be (Callee.epOf L (off + r))) := by
        simp only [le1]; rw [temps_gso _ _ (by decide)]; exact hep'
      wp_step; wp_step; wp_step
      apply wp_set_eval
      rw [Callee.eval_epInc hep1]
      let le2 := PTree.set id.«ep» (.Vptr L.be (Callee.epOf L (off + r + 1))) le1
      have ho2 : ∀ x, x ∉ [id.«j», id.«ep»] → PTree.get x le2 = PTree.get x le' := fun x hx => by
        simp only [le2, le1]
        rw [temps_gso _ _ (fun h => hx (by simp [h])), temps_gso _ _ (fun h => hx (by simp [h]))]
      have ht2 : Callee.HT le2 L n S'.st1 := ht'.frame ho2 (by decide)
      refine wp_edge (split := split) hok hm' hr2 ht2 hv hcr' hsc' hq hsq hrD
        (by show PTree.get _ (PTree.set _ _ (PTree.set _ _ _)) = _; rw [temps_gso _ _ (by decide), temps_gss])
        (by rw [ho2 _ (by decide)]; exact hhc') ?_
      intro le3 m3 S3 hm3 hr3 hs3 hcr3 hf3 hhc3 ho3
      refine ⟨by simp, rfl, r, S3, hrD, rfl, hm3, hr3, hs3.trans hs', by rw [edgesTo_succ]; exact hcr3,
        ?_, hf.trans hf3, ?_, ?_, by rw [edgesTo_succ]; exact hhc3, fun x hx => ?_⟩
      · have := edge_scan hv (j := (Graph.ofGraph G).neighbor ((Graph.ofGraph G).offsets[s.lab[q]!]! + r))
          (edge_lt hv hq hrD) hsc'
        rw [edgesTo_succ, seenTo_succ _ _ _ _ _ hrD]
        exact this
      · rw [ho3 _ (by decide)]; simp only [le2, temps_gss]; rfl
      · rw [ho3 _ (by decide), ho2 _ (by decide)]; exact hdi'
      · rw [ho3 x (fun h => hx (by simp at h; rcases h with h | h | h | h | h <;> simp [h])),
          ho2 x (fun h => hx (by simp at h; rcases h with h | h <;> simp [h]))]
        exact ho x hx
    · rw [show decide ((0 : Int) < ((D - r : Nat) : Int)) = false from decide_eq_false (by omega)]
      simp (config := {decide := true}) only [cop, ite_false]
      apply wp_break
      have hrD' : r = D := by omega
      subst hrD'
      refine hQ le' m' S' hm' hr2 hs' hcr' ?_ hf hhc' ho
      rw [← seenTo_next _ _ hsq]; exact hsc'
  · rintro v tr e' le' m' ⟨rfl, rfl, r, S', hr', rfl, hm', hr2, hs', hcr', hsc', hf, hep', hdi', hhc', ho⟩
    wp_step; wp_step
    apply wp_set_eval
    rw [eval_binop (show Exec.evalExpr sge empty_env le' m' (tv id.«di») = _ from hdi') (by rfl)]
    simp only [typeof, cop, ir_sub]
    refine ⟨D - (r + 1), by omega, by simp, rfl, r + 1, S', hr', rfl, hm', hr2, hs', hcr', hsc', hf,
      ?_, ?_, ?_, fun x hx => ?_⟩
    · rw [temps_gso _ _ (by decide)]; exact hep'
    · rw [temps_gss, show ((D - r : Nat) : Int) - 1 = ((D - (r + 1) : Nat) : Int) by omega]
    · rw [temps_gso _ _ (by decide)]; exact hhc'
    · rw [temps_gso _ _ (fun h => hx (by simp [h])), ho x hx]

end NautyVerified.Proofs.Sparse.Refine.Nontrivial
