import NautyVerified.Proofs.Sparse.Refine.Trivial.CellLoop
import NautyVerified.Proofs.Sparse.Refine.Callee.Access

/-!
# The singleton splitter's neighbour scan

`wp_edgeLoop`: `downLoop edgeBodyT` of `refine_sg_trivhits`, for each neighbour `j` of the splitting vertex, `MARK2(j)`, and
the first time a nontrivial cell `k = CELLSTART[j]` is hit, `MARK1(k)` and
`HITCELL[hitcells++] = k`; this is `markStep` over the row.
-/

namespace NautyVerified.Proofs.Sparse.Refine.Trivial

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs.Sparse NautyVerified.Proofs.Sparse.Refine
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Sparse.Distvals (cast_b)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls} {n : Nat} {L : Loc} {G : Hex.SparseGraph n} {s : RefineSt n} {S : Scr}

/-- What the scan keeps: a cell start is marked exactly when it was recorded,
the records are distinct cell starts below `n`. -/
def MarkInv (n stamp : Nat) (r : Array Nat × Array Nat × Array Nat) : Prop :=
  (∀ k < n, r.1[k]! = stamp ↔ k ∈ r.2.1.toList) ∧ r.2.1.toList.Nodup ∧ (∀ k ∈ r.2.1.toList, k < n) ∧
    r.1.size = n ∧ r.2.2.size = n

theorem MarkInv.size_le {stamp : Nat} {r : Array Nat × Array Nat × Array Nat} (h : MarkInv n stamp r) :
    r.2.1.size ≤ n := by
  have hs := List.Nodup.length_le_of_subset h.2.1 (l₂ := List.range n)
    fun x hx => List.mem_range.2 (h.2.2.1 x hx)
  simpa using hs

theorem markStep_inv (g : Graph n) (starts : Array Nat) (stamp : Nat)
    {r : Array Nat × Array Nat × Array Nat} (e : Nat) (h : MarkInv n stamp r)
    (hk : starts[g.neighbor e]! ≤ n) :
    MarkInv n stamp (markStep g starts stamp r e) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold markStep
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    have hkn : starts[g.neighbor e]! < n := by omega
    have hnot : starts[g.neighbor e]! ∉ r.2.1.toList := fun hm => hc.2 ((h1 _ hkn).2 hm)
    refine ⟨fun k hk' => ?_, ?_, ?_, by simp [h4], by simp [h5]⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton]
      by_cases he : k = starts[g.neighbor e]!
      · subst he
        rw [Array.getElem!_set!_self _ _ _ (show starts[g.neighbor e]! < r.1.size by omega)]; simp
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm he), h1 k hk']; simp [he]
    · rw [Array.toList_push, List.nodup_append]
      exact ⟨h2, List.pairwise_singleton _ _, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun e => hnot (e ▸ ha)⟩
    · intro k hk'
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hk'
      rcases hk' with hk' | rfl
      · exact h3 k hk'
      · exact hkn
  · exact ⟨h1, h2, h3, h4, by simp [h5]⟩

/-- The scan after `q` edges from `vi`. -/
abbrev scanAt (g : Graph n) (starts marks vmarks : Array Nat) (stamp vi q : Nat) :
    Array Nat × Array Nat × Array Nat :=
  (List.range' vi q).foldl (markStep g starts stamp) (marks, #[], vmarks)

theorem scanAt_succ (g : Graph n) (starts marks vmarks : Array Nat) (stamp vi q : Nat) :
    scanAt g starts marks vmarks stamp vi (q + 1) =
      markStep g starts stamp (scanAt g starts marks vmarks stamp vi q) (vi + q) := by
  simp only [scanAt, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]

/-- The temporaries the scan assigns. -/
abbrev edgeTemps : List ident := [id.«j», id.«k», id.«hitcells», idOf 703, id.«ep», id.«di»]

/-- `downLoop edgeBodyT` over the `D` edges from `VI`, from `ep` at `VI`, `di = D` and
`hitcells = 0`. -/
theorem wp_edgeLoop {f : function} {Q : Post} {le : temp_env} {m : mem} (hok : Ok n L)
    (hm : Mem m L G s S) (hr : Rep L s S) (tt : Callee.TT le L n S.st1 S.st2)
    {stamp VI D : Nat} {marks vmarks : Array Nat}
    (hinv : MarkInv n stamp (marks, #[], vmarks))
    (h1 : ∀ k < n, (S.mk1 k = S.st1 ↔ marks[k]! = stamp))
    (h2 : ∀ v < n, (S.mk2 v = S.st2 ↔ vmarks[v]! = stamp))
    (hstarts : ∀ v < n, s.cellstart[v]! ≤ n)
    (hVD : VI + D ≤ G.neighbors.size) (hD : D < 2147483648)
    (hep : PTree.get id.«ep» le = some (.Vptr L.be (Callee.epOf L VI)))
    (hdi : PTree.get id.«di» le = some (.Vint (ir D)))
    (hhc : PTree.get id.«hitcells» le = some (.Vint (ir 0)))
    (hQ : ∀ le' m' S', Mem m' L G s S' → Rep L s S' →
      S'.w1 = S.w1 → S'.w2 = S.w2 → S'.w3 = S.w3 → S'.st1 = S.st1 → S'.st2 = S.st2 →
      (∀ k < n, (S'.mk1 k = S'.st1 ↔
        (scanAt (Graph.ofGraph G) s.cellstart marks vmarks stamp VI D).1[k]! = stamp)) →
      (∀ v < n, (S'.mk2 v = S'.st2 ↔
        (scanAt (Graph.ofGraph G) s.cellstart marks vmarks stamp VI D).2.2[v]! = stamp)) →
      (∀ i < (scanAt (Graph.ofGraph G) s.cellstart marks vmarks stamp VI D).2.1.size,
        S'.w4 i = .Vint (ir (scanAt (Graph.ofGraph G) s.cellstart marks vmarks stamp VI D).2.1[i]!)) →
      MarkInv n stamp (scanAt (Graph.ofGraph G) s.cellstart marks vmarks stamp VI D) →
      PTree.get id.«hitcells» le' =
        some (.Vint (ir (scanAt (Graph.ofGraph G) s.cellstart marks vmarks stamp VI D).2.1.size)) →
      Frame L m m' → (∀ x, x ∉ edgeTemps → PTree.get x le' = PTree.get x le) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f (downLoop edgeBodyT) Q empty_env le m := by
  have hnl := hok.nlt
  have hn0 := hok.n0
  let g := Graph.ofGraph G
  let R := scanAt g s.cellstart marks vmarks stamp VI
  let Inv := fun (q : Nat) (le' : temp_env) (m' : mem) (S' : Scr) =>
    Mem m' L G s S' ∧ Rep L s S' ∧ S'.w1 = S.w1 ∧ S'.w2 = S.w2 ∧ S'.w3 = S.w3 ∧ S'.st1 = S.st1 ∧
      S'.st2 = S.st2 ∧ (∀ k < n, (S'.mk1 k = S'.st1 ↔ (R q).1[k]! = stamp)) ∧
      (∀ v < n, (S'.mk2 v = S'.st2 ↔ (R q).2.2[v]! = stamp)) ∧
      (∀ i < (R q).2.1.size, S'.w4 i = .Vint (ir (R q).2.1[i]!)) ∧ MarkInv n stamp (R q) ∧
      PTree.get id.«hitcells» le' = some (.Vint (ir (R q).2.1.size)) ∧ Frame L m m' ∧
      ∀ x, x ∉ edgeTemps → PTree.get x le' = PTree.get x le
  let I := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ q S', v = D - q ∧ q ≤ D ∧ Inv q le' m' S' ∧
      PTree.get id.«ep» le' = some (.Vptr L.be (Callee.epOf L (VI + q))) ∧
      PTree.get id.«di» le' = some (.Vint (ir ((D - q : Nat) : Int)))
  let J := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ q S', v = D - q ∧ q < D ∧ Inv (q + 1) le' m' S' ∧
      PTree.get id.«ep» le' = some (.Vptr L.be (Callee.epOf L (VI + q + 1))) ∧
      PTree.get id.«di» le' = some (.Vint (ir ((D - q : Nat) : Int)))
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := D - 0)
    ⟨rfl, rfl, 0, S, rfl, Nat.zero_le _, ⟨hm, hr, rfl, rfl, rfl, rfl, rfl, h1, h2,
      fun i hi => by simp [R, scanAt] at hi, hinv, by simpa [R, scanAt] using hhc, Frame.refl _ _,
      fun _ _ => rfl⟩, hep, by simpa using hdi⟩
  · rintro v tr e' le' m' ⟨rfl, rfl, q, S', rfl, hqD, ⟨hm', hr', e1, e2, e3, e5, e6, r1, r2, r4, hmi,
      hhc', hf, ho⟩, hep', hdi'⟩
    have tt' : Callee.TT le' L n S'.st1 S'.st2 := by rw [e5, e6]; exact tt.frame ho (by decide)
    wp_step; wp_step; wp_step
    apply wp_if_eval
    rw [eval_binop (show Exec.evalExpr sge empty_env le' m' (tv id.«di») = _ from hdi') (by rfl)]
    simp only [typeof, cop]
    rw [ir_lt (a := (0 : Int)) (b := ((D - q : Nat) : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hq : q < D
    · rw [show decide ((0 : Int) < ((D - q : Nat) : Int)) = true from decide_eq_true (by omega)]
      simp (config := {decide := true}) only [cop, ite_true]
      apply wp_skip
      have hidx : VI + q < G.neighbors.size := by omega
      have hJ : g.neighbor (VI + q) < n := neighbor_lt G hidx
      wp_step; wp_step; wp_step
      apply wp_set_eval
      rw [Callee.eval_ep hm' hep' hidx]
      let J0 := g.neighbor (VI + q)
      have hep1 : PTree.get id.«ep» (PTree.set id.«j» (.Vint (ir (J0 : Int))) le') =
          some (.Vptr L.be (Callee.epOf L (VI + q))) := by
        rw [temps_gso _ _ (by decide)]; exact hep'
      wp_step; wp_step; wp_step
      apply wp_set_eval
      rw [Callee.eval_epInc hep1]
      let le1 := PTree.set id.«ep» (.Vptr L.be (Callee.epOf L (VI + q + 1)))
        (PTree.set id.«j» (.Vint (ir (J0 : Int))) le')
      have hj1 : PTree.get id.«j» le1 = some (.Vint (ir (J0 : Int))) := by
        simp only [le1]; rw [temps_gso _ _ (by decide)]; exact temps_gss _ _ _
      have tt1 : Callee.TT le1 L n S'.st1 S'.st2 := (tt'.set _ (by decide)).set _ (by decide)
      have hep1' : PTree.get id.«ep» le1 = some (.Vptr L.be (Callee.epOf L (VI + q + 1))) :=
        temps_gss _ _ _
      have hdi1 : PTree.get id.«di» le1 = some (.Vint (ir ((D - q : Nat) : Int))) := by
        simp only [le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hdi'
      have hhc1 : PTree.get id.«hitcells» le1 = some (.Vint (ir (R q).2.1.size)) := by
        simp only [le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hhc'
      have ho1 : ∀ x, x ∉ edgeTemps → PTree.get x le1 = PTree.get x le := fun x hx => by
        simp only [le1]
        rw [temps_gso _ _ (fun h => hx (by simp [h])), temps_gso _ _ (fun h => hx (by simp [h]))]
        exact ho x hx
      wp_step; wp_step; wp_step
      refine Callee.wp_storeVm2 hok hm' tt1.vm2 tt1.mv2 (eval_tv hj1) rfl (by have := hok.mc2; omega)
        fun m1 hm1 hf1 => ?_
      simp only [E0_append]
      wp_step; wp_step; wp_step
      apply wp_set_eval
      rw [Callee.eval_cst hm1 tt1.cst (eval_tv hj1) rfl (by have := hok.c1; omega)]
      dsimp only
      rw [hr'.starts J0 hJ]
      let K0 := s.cellstart[J0]!
      have hK0 : K0 ≤ n := hstarts J0 hJ
      let le2 := PTree.set id.«k» (.Vint (ir (K0 : Int))) le1
      have hk2 : PTree.get id.«k» le2 = some (.Vint (ir (K0 : Int))) := temps_gss _ _ _
      have tt2 : Callee.TT le2 L n S'.st1 S'.st2 := tt1.set _ (by decide)
      have hhc2 : PTree.get id.«hitcells» le2 = some (.Vint (ir (R q).2.1.size)) := by
        rw [temps_gso _ _ (by decide)]; exact hhc1
      have ho2 : ∀ x, x ∉ edgeTemps → PTree.get x le2 = PTree.get x le := fun x hx => by
        rw [temps_gso _ _ (fun h => hx (by simp [h]))]; exact ho1 x hx
      have hep2 : PTree.get id.«ep» le2 = some (.Vptr L.be (Callee.epOf L (VI + q + 1))) := by
        rw [temps_gso _ _ (by decide)]; exact hep1'
      have hdi2 : PTree.get id.«di» le2 = some (.Vint (ir ((D - q : Nat) : Int))) := by
        rw [temps_gso _ _ (by decide)]; exact hdi1
      have hRs := scanAt_succ g s.cellstart marks vmarks stamp VI q
      have hmi' := markStep_inv g s.cellstart stamp (VI + q) hmi hK0
      rw [← hRs] at hmi'
      obtain ⟨m1a, m1b, m1c, m1d, m1e⟩ := hmi
      -- the vertex marks after `vm2[j] = mv2`
      have r2' : ∀ v < n, (setMark S'.mk2 J0 S'.st2 v = S'.st2 ↔ (R (q + 1)).2.2[v]! = stamp) := by
        intro v hv
        have hR2 : (R (q + 1)).2.2 = (R q).2.2.set! J0 stamp := by
          simp only [R, hRs, markStep]; split <;> rfl
        rw [hR2]
        simp only [setMark]
        by_cases he : v = J0
        · subst he; rw [Array.getElem!_set!_self _ _ _ (by omega)]; simp
        · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm he)]; simp only [he, ite_false]; exact r2 v hv
      -- no new cell: `R (q + 1)` only marks `J0`
      have skipCase : ¬ (K0 ≠ n ∧ (R q).1[K0]! ≠ stamp) →
          J (D - q) E0 empty_env le2 m1 := by
        intro hc
        have hR : R (q + 1) = ((R q).1, (R q).2.1, (R q).2.2.set! J0 stamp) := by
          simp only [R, hRs, markStep]; rw [ite_eq_right (by simpa using hc)]
        refine ⟨rfl, rfl, q, _, rfl, hq, ⟨hm1, ⟨hr'.starts, hr'.queue, hr'.w3size, hr'.w3small,
          hr'.ptnSmall⟩, e1, e2, e3, e5, e6, ?_, r2', ?_, hmi', ?_, hf.trans hf1, ho2⟩, hep2, hdi2⟩
        · rw [hR]; exact r1
        · rw [hR]; exact r4
        · rw [hR]; exact hhc2
      wp_step; wp_step
      apply wp_if_eval
      rw [eval_binop (eval_tv hk2) (eval_tv tt2.n)]
      simp only [typeof, cop]
      rw [ir_eq (a := (K0 : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hKn : K0 = n
      · rw [show decide ((K0 : Int) = n) = true from decide_eq_true (by omega)]
        simp (config := {decide := true}) only [cop, ite_false]
        apply wp_skip
        simpa using skipCase (fun h => h.1 hKn)
      · rw [show decide ((K0 : Int) = n) = false from decide_eq_false (by omega)]
        simp (config := {decide := true}) only [cop, ite_true]
        have hKlt : K0 < n := by omega
        have hM1 := hm1.k1
        have hb1 := hM1.bounds K0 (by have := hok.mc1; omega)
        have hv32 := hM1.val32
        dsimp only at hb1 hv32
        wp_step; wp_step
        apply wp_if_eval
        rw [eval_binop (Callee.eval_vm1 hm1 tt2.vm1 (eval_tv hk2) rfl (by have := hok.mc1; omega))
          (Callee.eval_ptmp tt2.mv1)]
        simp only [typeof, cop]
        rw [ir_eq (a := S'.mk1 K0) (b := (S'.st1 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
        have hr1K := r1 K0 hKlt
        by_cases hmk : S'.mk1 K0 = S'.st1
        · rw [show decide (S'.mk1 K0 = (S'.st1 : Int)) = true from decide_eq_true hmk]
          simp (config := {decide := true}) only [cop, ite_false]
          apply wp_skip
          simpa using skipCase (fun h => h.2 (hr1K.1 hmk))
        · rw [show decide (S'.mk1 K0 = (S'.st1 : Int)) = false from decide_eq_false hmk]
          simp (config := {decide := true}) only [cop, ite_true]
          have hc : K0 ≠ n ∧ (R q).1[K0]! ≠ stamp := ⟨hKn, fun h => hmk (hr1K.2 h)⟩
          have hnot : K0 ∉ (R q).2.1.toList := fun h => hc.2 ((m1a K0 hKlt).2 h)
          have hsz : (R q).2.1.size < n := by
            have hle := List.Nodup.length_le_of_subset (l₁ := K0 :: (R q).2.1.toList)
              (List.nodup_cons.2 ⟨hnot, m1b⟩) (l₂ := List.range n)
              (fun x hx => List.mem_range.2 (by
                simp only [List.mem_cons] at hx; rcases hx with rfl | hx
                · exact hKlt
                · exact m1c x hx))
            simp at hle; omega
          have hR : R (q + 1) = ((R q).1.set! K0 stamp, (R q).2.1.push K0, (R q).2.2.set! J0 stamp) := by
            simp only [R, hRs, markStep]; rw [ite_eq_left (by simpa using hc)]
          wp_step; wp_step; wp_step
          refine Callee.wp_storeVm1 hok hm1 tt2.vm1 tt2.mv1 (eval_tv hk2) rfl
            (by have := hok.mc1; omega) fun m2 hm2 hf2 => ?_
          simp only [E0_append]
          wp_step; wp_step; wp_step
          apply wp_skip
          apply wp_set_eval
          rw [eval_tv hhc2]
          dsimp only
          apply wp_set_eval
          rw [eval_inc (temps_gss _ _ _)]
          dsimp only
          let le4 := PTree.set id.«hitcells» (.Vint (ir (((R q).2.1.size : Int) + 1)))
            (PTree.set (idOf 703) (.Vint (ir ((R q).2.1.size : Int))) le2)
          have tt4 : Callee.TT le4 L n S'.st1 S'.st2 := (tt2.set _ (by decide)).set _ (by decide)
          refine Callee.wp_storeHcl hok hm2 tt4.hcl
            (eval_tv (show PTree.get (idOf 703) le4 = some (.Vint (ir (R q).2.1.size)) by
              rw [temps_gso _ _ (by decide)]; exact temps_gss _ _ _)) rfl (by have := hok.c4; omega)
            (eval_tv (show PTree.get id.«k» le4 = _ by
              rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hk2)) rfl ?_
          intro m3 hm3 hf3
          refine ⟨by simp, rfl, q, _, rfl, hq, ⟨hm3, ⟨hr'.starts, hr'.queue, hr'.w3size, hr'.w3small,
            hr'.ptnSmall⟩, e1, e2, e3, e5, e6, ?_, ?_, ?_, hmi', ?_, hf.trans (hf1.trans (hf2.trans hf3)),
            ?_⟩, ?_, ?_⟩
          · intro k hk
            rw [hR]
            simp only [setMark]
            by_cases he : k = K0
            · subst he; rw [Array.getElem!_set!_self _ _ _ (by omega)]; simp
            · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm he)]; simp only [he, ite_false]; exact r1 k hk
          · intro v hv; exact r2' v hv
          · intro i hi
            rw [hR] at hi ⊢
            simp only [Array.size_push] at hi
            by_cases he : i = (R q).2.1.size
            · subst he; simp only [upd_same, push_size]
            · dsimp only
              rw [upd_ne _ _ he, push_lt _ _ _ (by omega)]; exact r4 i (by omega)
          · rw [temps_gss, hR]; simp
          · intro x hx
            rw [temps_gso _ _ (fun h => hx (by simp [h])), temps_gso _ _ (fun h => hx (by simp [h]))]
            exact ho2 x hx
          · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hep2
          · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hdi2
    · rw [show decide ((0 : Int) < ((D - q : Nat) : Int)) = false from decide_eq_false (by omega)]
      simp (config := {decide := true}) only [cop, ite_false]
      apply wp_break
      have hqe : q = D := by omega
      subst hqe
      exact hQ le' m' S' hm' hr' e1 e2 e3 e5 e6 r1 r2 r4 hmi hhc' hf
        fun x hx => ho x hx
  · rintro v tr e' le' m' ⟨rfl, rfl, q, S', rfl, hqD, hinv', hep', hdi'⟩
    wp_step; wp_step
    apply wp_set_eval
    rw [eval_binop (show Exec.evalExpr sge empty_env le' m' (tv id.«di») = _ from hdi') (by rfl)]
    simp only [typeof, cop, ir_sub]
    refine ⟨D - (q + 1), by omega, by simp, rfl, q + 1, S', rfl, hqD, ?_, ?_, ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hinv'
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
        by rw [temps_gso _ _ (by decide)]; exact a12, a13,
        fun x hx => by rw [temps_gso _ _ (fun h => hx (by rw [h]; simp [edgeTemps])), a14 x hx]⟩
    · rw [temps_gso _ _ (by decide), hep', Nat.add_assoc]
    · rw [temps_gss, show ((D - q : Nat) : Int) - 1 = ((D - (q + 1) : Nat) : Int) by omega]

end NautyVerified.Proofs.Sparse.Refine.Trivial
