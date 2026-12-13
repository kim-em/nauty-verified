import NautyVerified.Proofs.Sparse.RefineSg.HexStack
import NautyVerified.Proofs.Sparse.RefineSg.HexStarts
import NautyVerified.Proofs.Sparse.RefineSg.HexSet
import NautyVerified.Proofs.Sparse.Refine.Trivial.Model

/-!
# The trivial-splitter pass against `splitSingleton`

`trivHits_rep`: the model's neighbour scan is track 1's `markScan` fold, its marks
`vm1 = mv1`, `vm2 = mv2` being HexGraphIso's `marks = stamp`, `vmarks = stamp`, and its
hit-cell list `hcl[0..hc-1]` the touched array.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan)

variable {n : Nat}

theorem length_le_of_nodup {l : List Nat} (hd : l.Nodup) (hb : ∀ x ∈ l, x < n) : l.length ≤ n := by
  have hp : l.Perm ((List.range n).filter (fun x => decide (x ∈ l))) := by
    apply (List.perm_ext_iff_of_nodup hd (List.nodup_range.filter _)).mpr
    intro x
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => ⟨hb x h, h⟩, fun h => h.2⟩
  rw [hp.length_eq]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- A nodup list of naturals below `n` missing some `k < n` is shorter than `n`. -/
theorem length_lt_of_nodup {l : List Nat} (hd : l.Nodup) (hb : ∀ x ∈ l, x < n) {k : Nat} (hk : k < n)
    (hn : k ∉ l) : l.length < n := by
  have := length_le_of_nodup (n := n) (l := k :: l) (List.nodup_cons.mpr ⟨hn, hd⟩) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hk
    · exact hb x hx)
  simp at this
  omega

/-- The neighbour scan's state against `(marks, touched, vmarks)`. -/
structure MarkRel (n stamp : Nat) (s : St) (hc : Nat) (r : Array Nat × Array Nat × Array Nat) : Prop where
  size : hc = r.2.1.size
  hcl : ∀ i < hc, s.hcl i = (r.2.1[i]! : Int)
  vm1 : ∀ k < n, (s.vm1 k = s.mv1 ↔ r.1[k]! = stamp)
  vm2 : ∀ v < n, (s.vm2 v = s.mv2 ↔ r.2.2[v]! = stamp)
  msize : r.1.size = n
  vsize : r.2.2.size = n
  nodup : r.2.1.toList.Nodup
  touched : ∀ k ∈ r.2.1.toList, k < n ∧ r.1[k]! = stamp

theorem getElem!_push_lt (a : Array Nat) (x : Nat) {i : Nat} (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega), getElem!_pos a i hi, Array.getElem_push_lt]

theorem getElem!_push_eq (a : Array Nat) (x : Nat) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp)]; simp

theorem getElem!_set!_eq (a : Array Nat) {i : Nat} (x : Nat) (hi : i < a.size) : (a.set! i x)[i]! = x :=
  Array.getElem!_set!_self a i x hi

theorem getElem!_set!_ne (a : Array Nat) {i j : Nat} (x : Nat) (h : j ≠ i) : (a.set! i x)[j]! = a[j]! :=
  Array.getElem!_set!_ne a i j x (Ne.symm h)

/-- The trivial pass's neighbour scan. -/
theorem trivHits_rep {P : Par} {g : Graph n} {starts : Array Nat} {stamp : Nat} (hn : P.n = n)
    (hst : ∀ v < n, starts[v]! ≤ n) :
    ∀ (k p : Nat) (s : St) (hc : Nat) (r : Array Nat × Array Nat × Array Nat),
      (∀ q, p ≤ q → q < p + k → P.e q = (g.neighbor q : Int) ∧ g.neighbor q < n) →
      (∀ v < n, s.cst v = (starts[v]! : Int)) → MarkRel n stamp s hc r →
      ∃ vm1 vm2 hcl, trivHits P k p (s, hc) =
          some ({ s with vm1, vm2, hcl }, ((List.range' p k).foldl (markStep g starts stamp) r).2.1.size) ∧
        MarkRel n stamp { s with vm1, vm2, hcl } ((List.range' p k).foldl (markStep g starts stamp) r).2.1.size
          ((List.range' p k).foldl (markStep g starts stamp) r) ∧
        (∀ i, (vm1 i = s.vm1 i ∨ vm1 i = s.mv1)) ∧ (∀ i, (vm2 i = s.vm2 i ∨ vm2 i = s.mv2)) ∧
        (∀ i, hc ≤ i ∨ hcl i = s.hcl i)
  | 0, p, s, hc, r, _, _, hr => ⟨s.vm1, s.vm2, s.hcl, by simp [trivHits, hr.size], by simpa [hr.size] using hr,
      fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inr rfl⟩
  | k + 1, p, s, hc, r, hE, hcst, hr => by
    obtain ⟨he, hj⟩ := hE p (Nat.le_refl _) (by omega)
    simp only [trivHits, he, Int.toNat_natCast, List.range'_succ, List.foldl_cons]
    generalize hjd : g.neighbor p = j at hj
    have hcj := hcst j hj
    have hkn := hst j hj
    simp only [markStep, hjd]
    rw [hcj]
    by_cases hk : starts[j]! = n
    · -- a singleton neighbour: only `vm2`
      have hc1 : ¬ ((starts[j]! : Int) ≠ (P.n : Int) ∧ s.vm1 (starts[j]! : Int).toNat ≠ s.mv1) := by
        rw [hk, hn]; simp
      rw [if_neg hc1]
      have hb : (starts[j]! != n && r.1[starts[j]!]! != stamp) = false := by simp [hk]
      rw [if_neg (by simp [hb])]
      have hr' : MarkRel n stamp { s with vm2 := upd s.vm2 j s.mv2 } hc (r.1, r.2.1, r.2.2.set! j stamp) :=
        ⟨hr.size, hr.hcl, hr.vm1, fun v hv => by
          by_cases e : v = j
          · subst e; dsimp only; rw [upd_same, getElem!_set!_eq _ _ (by rw [hr.vsize]; exact hj)]; simp
          · dsimp only; rw [upd_ne _ _ e, getElem!_set!_ne _ _ e]; exact hr.vm2 v hv,
          hr.msize, by simp [hr.vsize], hr.nodup, hr.touched⟩
      obtain ⟨vm1, vm2, hcl, e1, e2, e3, e4, e5⟩ :=
        trivHits_rep hn hst k (p + 1) { s with vm2 := upd s.vm2 j s.mv2 } hc _ (fun q h1 h2 => hE q (by omega) (by omega)) hcst hr'
      refine ⟨vm1, vm2, hcl, by simpa using e1, by simpa using e2, e3, fun i => ?_, e5⟩
      rcases e4 i with h | h
      · simp only [h, upd_apply]; split
        · exact .inr rfl
        · exact .inl rfl
      · exact .inr h
    · have hkl : starts[j]! < n := by omega
      by_cases hm : r.1[starts[j]!]! = stamp
      · -- an already touched cell
        have hv1 : s.vm1 starts[j]! = s.mv1 := (hr.vm1 _ hkl).mpr hm
        have hc1 : ¬ ((starts[j]! : Int) ≠ (P.n : Int) ∧ s.vm1 (starts[j]! : Int).toNat ≠ s.mv1) := by
          rw [Int.toNat_natCast, hv1]; simp
        rw [if_neg hc1]
        have hb : (starts[j]! != n && r.1[starts[j]!]! != stamp) = false := by simp [hm]
        rw [if_neg (by simp [hb])]
        have hr' : MarkRel n stamp { s with vm2 := upd s.vm2 j s.mv2 } hc (r.1, r.2.1, r.2.2.set! j stamp) :=
          ⟨hr.size, hr.hcl, hr.vm1, fun v hv => by
            by_cases e : v = j
            · subst e; dsimp only; rw [upd_same, getElem!_set!_eq _ _ (by rw [hr.vsize]; exact hj)]; simp
            · dsimp only; rw [upd_ne _ _ e, getElem!_set!_ne _ _ e]; exact hr.vm2 v hv,
            hr.msize, by simp [hr.vsize], hr.nodup, hr.touched⟩
        obtain ⟨vm1, vm2, hcl, e1, e2, e3, e4, e5⟩ :=
          trivHits_rep hn hst k (p + 1) { s with vm2 := upd s.vm2 j s.mv2 } hc _ (fun q h1 h2 => hE q (by omega) (by omega)) hcst hr'
        refine ⟨vm1, vm2, hcl, by simpa using e1, by simpa using e2, e3, fun i => ?_, e5⟩
        rcases e4 i with h | h
        · simp only [h, upd_apply]; split
          · exact .inr rfl
          · exact .inl rfl
        · exact .inr h
      · -- a new touched cell
        have hv1 : s.vm1 starts[j]! ≠ s.mv1 := fun h => hm ((hr.vm1 _ hkl).mp h)
        have hc1 : ((starts[j]! : Int) ≠ (P.n : Int) ∧ s.vm1 (starts[j]! : Int).toNat ≠ s.mv1) := by
          rw [Int.toNat_natCast, hn]; exact ⟨by omega, hv1⟩
        rw [if_pos hc1]
        have hnotin : starts[j]! ∉ r.2.1.toList := fun h => hm (hr.touched _ h).2
        have hlt : r.2.1.size < n := by
          have := length_lt_of_nodup hr.nodup (fun x hx => (hr.touched x hx).1) hkl hnotin
          simpa using this
        rw [if_pos (by rw [hn, hr.size]; exact hlt)]
        have hb : (starts[j]! != n && r.1[starts[j]!]! != stamp) = true := by simp [hk, hm]
        rw [if_pos hb]
        have hr' : MarkRel n stamp
            { s with vm2 := upd s.vm2 j s.mv2, vm1 := upd s.vm1 starts[j]! s.mv1,
                     hcl := upd s.hcl hc (starts[j]! : Int) } (hc + 1)
            (r.1.set! starts[j]! stamp, r.2.1.push starts[j]!, r.2.2.set! j stamp) := by
          refine ⟨by simp [hr.size], fun i hi => ?_, fun k hk' => ?_, fun v hv => ?_, by simp [hr.msize],
            by simp [hr.vsize], ?_, fun x hx => ?_⟩
          · simp only [upd_apply]
            by_cases e : i = hc
            · subst e; rw [if_pos rfl, hr.size, getElem!_push_eq]
            · rw [if_neg e, hr.hcl i (by omega), getElem!_push_lt _ _ (by rw [← hr.size]; omega)]
          · simp only [upd_apply]
            by_cases e : k = starts[j]!
            · subst e; rw [if_pos rfl, getElem!_set!_eq _ _ (by rw [hr.msize]; exact hkl)]; simp
            · rw [if_neg e, getElem!_set!_ne _ _ e]; exact hr.vm1 k hk'
          · by_cases e : v = j
            · subst e; dsimp only; rw [upd_same, getElem!_set!_eq _ _ (by rw [hr.vsize]; exact hj)]; simp
            · dsimp only; rw [upd_ne _ _ e, getElem!_set!_ne _ _ e]; exact hr.vm2 v hv
          · simp only [Array.toList_push]
            exact List.nodup_append.mpr ⟨hr.nodup, by simp, fun a ha b hb => by
              simp at hb; subst hb; exact fun e => hnotin (e ▸ ha)⟩
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · obtain ⟨h1, h2⟩ := hr.touched x hx
              refine ⟨h1, ?_⟩
              by_cases e : x = starts[j]!
              · subst e; exact absurd hx hnotin
              · rw [getElem!_set!_ne _ _ e]; exact h2
            · exact ⟨hkl, getElem!_set!_eq _ _ (by rw [hr.msize]; exact hkl)⟩
        obtain ⟨vm1, vm2, hcl, e1, e2, e3, e4, e5⟩ :=
          trivHits_rep hn hst k (p + 1) { s with vm2 := upd s.vm2 j s.mv2, vm1 := upd s.vm1 starts[j]! s.mv1, hcl := upd s.hcl hc (starts[j]! : Int) } (hc + 1) _ (fun q h1 h2 => hE q (by omega) (by omega)) hcst hr'
        refine ⟨vm1, vm2, hcl, by simpa using e1, by simpa using e2, fun i => ?_, fun i => ?_, fun i => ?_⟩
        · rcases e3 i with h | h
          · simp only [h, upd_apply]; split
            · exact .inr rfl
            · exact .inl rfl
          · exact .inr h
        · rcases e4 i with h | h
          · simp only [h, upd_apply]; split
            · exact .inr rfl
            · exact .inl rfl
          · exact .inr h
        · rcases e5 i with h | h
          · exact .inl (by omega)
          · simp only [h, upd_apply]; split
            · exact .inl (by omega)
            · exact .inr rfl

end NautyVerified.Sparse.RefineSg
