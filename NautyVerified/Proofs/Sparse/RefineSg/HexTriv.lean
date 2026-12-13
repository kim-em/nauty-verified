import NautyVerified.Proofs.Sparse.RefineSg.HexCommon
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

/-! ## One touched cell -/

local notation "TpartStep" => NautyVerified.Proofs.Sparse.Refine.Trivial.partStep
local notation "TrevStep" => NautyVerified.Proofs.Sparse.Refine.Trivial.revStep

/-- The partition of one cell into unmarked and marked vertices, from position `j`. -/
theorem trivScan_rep {P : Par} {ptn vm2 : Nat → Int} {mv2 : Int} {level stamp e : Nat}
    {pt vm : Array Nat} (hlev : P.level = (level : Int)) (hp : ∀ i < n, ptn i = (pt[i]! : Int))
    (hvm : ∀ v < n, (vm2 v = mv2 ↔ vm[v]! = stamp)) (hen : e < n)
    (hin : ∀ q, q < e → j0 ≤ q → pt[q]! > level) (hend : pt[e]! ≤ level) :
    ∀ (f j : Nat) (lab hits : Nat → Int) (v2 : Nat) (x hit : Array Nat),
      j0 ≤ j → j ≤ e → e + 1 ≤ j + f → x.size = n → LR n lab x → (∀ i < n, x[i]! < n) →
      (∀ i < hit.size, hits i = (hit[i]! : Int)) → (∀ i < hit.size, hit[i]! < n) → v2 + hit.size = j →
      ∃ lab' hits', trivScan P ptn vm2 mv2 f j (lab, hits, v2, hit.size) =
          ((lab', hits', ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.1,
            ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.2.size), e + 1) ∧
        LR n lab' ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).1 ∧
        ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).1.size = n ∧
        (∀ i < n, ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).1[i]! < n) ∧
        (∀ i < ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.2.size,
          hits' i = (((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.2[i]! : Int)) ∧
        (∀ i < ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.2.size,
          ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.2[i]! < n) ∧
        ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.1 +
          ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.2.size = e + 1 ∧
        (∀ i, hits' i = hits i ∨ i < ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.2.size) ∧
        hit.size ≤ ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.2.size ∧
        v2 ≤ ((List.range' j (e + 1 - j)).foldl (TpartStep vm stamp) (x, v2, hit)).2.1
  | 0, j, _, _, _, _, _, h1, h2, h3, _, _, _, _, _, _ => by omega
  | f + 1, j, lab, hits, v2, x, hit, h1, h2, h3, hxs, hl, hxb, hh, hhb, hc => by
    have hjn : j < n := by omega
    have hxj := hxb j hjn
    have hlj : lab j = (x[j]! : Int) := hl j hjn
    simp only [trivScan, hlj, Int.toNat_natCast]
    have e1 : e + 1 - j = (e - j) + 1 := by omega
    rw [e1, List.range'_succ, List.foldl_cons]
    -- one step
    have hstep : ∃ lab1 hits1 v21 hit1, (if vm2 x[j]! = mv2 then (lab, upd hits hit.size (x[j]! : Int), v2, hit.size + 1)
        else (upd lab v2 (x[j]! : Int), hits, v2 + 1, hit.size)) = (lab1, hits1, v21, hit1.size) ∧
        TpartStep vm stamp (x, v2, hit) j = (if vm[x[j]!]! = stamp then x else x.set! v2 x[j]!, v21, hit1) ∧
        LR n lab1 (if vm[x[j]!]! = stamp then x else x.set! v2 x[j]!) ∧
        (∀ i < hit1.size, hits1 i = (hit1[i]! : Int)) ∧ (∀ i < hit1.size, hit1[i]! < n) ∧
        v21 + hit1.size = j + 1 ∧ (∀ i, hits1 i = hits i ∨ i < hit1.size) ∧ hit.size ≤ hit1.size ∧ v2 ≤ v21 := by
      by_cases hm : vm[x[j]!]! = stamp
      · have hv : vm2 x[j]! = mv2 := (hvm _ hxj).mpr hm
        refine ⟨lab, upd hits hit.size (x[j]! : Int), v2, hit.push x[j]!, by simp [hv], ?_, by simpa [hm] using hl,
          fun i hi => ?_, fun i hi => ?_, by simp; omega, fun i => ?_, by simp, Nat.le_refl _⟩
        · simp [NautyVerified.Proofs.Sparse.Refine.Trivial.partStep, hm]
        · simp only [Array.size_push] at hi
          rw [upd_apply]
          by_cases e : i = hit.size
          · subst e; rw [if_pos rfl, getElem!_push_eq]
          · rw [if_neg e, getElem!_push_lt _ _ (by omega), hh i (by omega)]
        · simp only [Array.size_push] at hi
          by_cases e : i = hit.size
          · subst e; rw [getElem!_push_eq]; exact hxj
          · rw [getElem!_push_lt _ _ (by omega)]; exact hhb i (by omega)
        · rw [upd_apply]; split
          · exact .inr (by simp; omega)
          · exact .inl rfl
      · have hv : ¬ vm2 x[j]! = mv2 := fun h => hm ((hvm _ hxj).mp h)
        refine ⟨upd lab v2 (x[j]! : Int), hits, v2 + 1, hit, by simp [hv], ?_, ?_, hh, hhb, by omega,
          fun _ => .inl rfl, Nat.le_refl _, by omega⟩
        · simp [NautyVerified.Proofs.Sparse.Refine.Trivial.partStep, hm]
        · rw [if_neg hm]; exact hl.set (by omega) _
    obtain ⟨lab1, hits1, v21, hit1, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hstep
    have hx1s : (if vm[x[j]!]! = stamp then x else x.set! v2 x[j]!).size = n := by split <;> simp [hxs]
    have hx1b : ∀ i < n, (if vm[x[j]!]! = stamp then x else x.set! v2 x[j]!)[i]! < n := by
      intro i hi
      split
      · exact hxb i hi
      · by_cases e : i = v2
        · subst e; rw [getElem!_set!_eq _ _ (by omega)]; exact hxj
        · rw [getElem!_set!_ne _ _ e]; exact hxb i hi
    rw [q1, q2, hp j hjn, hlev]
    by_cases hj : j < e
    · have hpj : pt[j]! > level := hin j hj h1
      rw [if_pos (by omega)]
      obtain ⟨lab', hits', r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := trivScan_rep hlev hp hvm hen hin hend f (j + 1) lab1 hits1 v21
        _ hit1 (by omega) (by omega) (by omega) hx1s q3 hx1b q4 q5 q6
      rw [show e + 1 - (j + 1) = e - j by omega] at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10
      refine ⟨lab', hits', r1, r2, r3, r4, r5, r6, r7, fun i => ?_, by omega, ?_⟩
      rcases r8 i with h | h
      · rcases q7 i with h' | h'
        · exact .inl (h.trans h')
        · exact .inr (by omega)
      · exact .inr h
      · omega
    · have hje : j = e := by omega
      subst hje
      rw [if_neg (by omega)]
      simp only [Nat.sub_self, List.range'_zero, List.foldl_nil]
      exact ⟨lab1, hits1, rfl, q3, hx1s, hx1b, q4, q5, by omega, q7, q8, q9⟩

/-- The write-back of the marked vertices, in reverse. -/
theorem trivBack_rep {hits : Nat → Int} {hit : Array Nat} (v2 : Nat) (hh : ∀ i < hit.size, hits i = (hit[i]! : Int))
    (hhb : ∀ i < hit.size, hit[i]! < n) :
    ∀ (m v3 : Nat) (lab cst : Nat → Int) (x starts : Array Nat), m ≤ hit.size → v3 + m ≤ n →
      x.size = n → LR n lab x → starts.size = n → (∀ v < n, cst v = (starts[v]! : Int)) →
      (∀ i < n, x[i]! < n) →
      LR n (trivBack hits v2 m v3 (lab, cst)).1
          ((List.range' (hit.size - m) m).foldl (TrevStep v2 hit) (x, starts, v3)).1 ∧
        ((List.range' (hit.size - m) m).foldl (TrevStep v2 hit) (x, starts, v3)).1.size = n ∧
        (∀ v < n, (trivBack hits v2 m v3 (lab, cst)).2 v =
          (((List.range' (hit.size - m) m).foldl (TrevStep v2 hit) (x, starts, v3)).2.1[v]! : Int)) ∧
        ((List.range' (hit.size - m) m).foldl (TrevStep v2 hit) (x, starts, v3)).2.1.size = n ∧
        ((List.range' (hit.size - m) m).foldl (TrevStep v2 hit) (x, starts, v3)).2.2 = v3 + m ∧
        (∀ i < n, ((List.range' (hit.size - m) m).foldl (TrevStep v2 hit) (x, starts, v3)).1[i]! < n)
  | 0, v3, lab, cst, x, starts, _, _, hxs, hl, hss, hc, hxb => by
    simp only [trivBack, List.range'_zero, List.foldl_nil]
    exact ⟨hl, hxs, hc, hss, rfl, hxb⟩
  | m + 1, v3, lab, cst, x, starts, hm, hv, hxs, hl, hss, hc, hxb => by
    simp only [trivBack, List.range'_succ, List.foldl_cons]
    have hidx : hit.size - 1 - (hit.size - (m + 1)) = m := by omega
    have hmn : hit[m]! < n := hhb m (by omega)
    have hcm := hh m (by omega)
    have := trivBack_rep v2 hh hhb m (v3 + 1) (upd lab v3 (hits m)) (upd cst (hits m).toNat (v2 : Int))
      (x.set! v3 hit[m]!) (starts.set! hit[m]! v2) (by omega) (by omega) (by simp [hxs])
      (by rw [hcm]; exact hl.set (by omega) _) (by simp [hss]) (by
        intro v hv'
        rw [hcm, Int.toNat_natCast, upd_apply]
        by_cases e : v = hit[m]!
        · subst e; rw [if_pos rfl, getElem!_set!_eq _ _ (by omega)]
        · rw [if_neg e, getElem!_set!_ne _ _ e, hc v hv']) (by
        intro i hi
        by_cases e : i = v3
        · subst e; rw [getElem!_set!_eq _ _ (by omega)]; exact hmn
        · rw [getElem!_set!_ne _ _ e]; exact hxb i hi)
    rw [show hit.size - m = hit.size - (m + 1) + 1 by omega] at this
    simp only [NautyVerified.Proofs.Sparse.Refine.Trivial.revStep, hidx]
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := this
    exact ⟨t1, t2, t3, t4, by omega, t6⟩

/-! ## `cellT` with its two folds named -/

/-- Track 1's `cellT` from the results `p` of the partition fold and `r` of the write-back. -/
def tCell (level first : Nat) (b : RefineSt n) (p : Array Nat × Nat × Array Nat)
    (r : Array Nat × Array Nat × Nat) : RefineSt n :=
  let v2 := p.2.1
  let v3 := r.2.2
  let b1 := (b.hash first).hash p.2.2.size
  if (v2 != v3 && v2 != first) = true then
    let st := if (v2 == first + 1) = true then r.2.1.set! r.1[first]! n else r.2.1
    let st := if (v3 == v2 + 1) = true then st.set! r.1[v2]! n else st
    let b2 := ({ b1 with numcells := b1.numcells + 1, ptn := b1.ptn.set! (v2 - 1) level, cellend := (b1.cellend.set! first (v2 - 1)).set! v2 (v3 - 1) } : RefineSt n).hash v2
    if (decide (v2 - first ≤ v3 - v2) && !b.active.mem first) = true then { b2.push first with lab := r.1, cellstart := st }
    else { b2.push v2 with lab := r.1, cellstart := st }
  else { b1 with lab := r.1, cellstart := r.2.1 }

theorem cellT_tCell (level stamp first : Nat) (b : RefineSt n) :
    NautyVerified.Proofs.Sparse.Refine.Trivial.cellT level stamp first b =
      tCell level first b ((List.range' first (b.cellend[first]! + 1 - first)).foldl (TpartStep b.vmarks stamp) (b.lab, first, #[]))
        ((List.range' 0 ((List.range' first (b.cellend[first]! + 1 - first)).foldl (TpartStep b.vmarks stamp) (b.lab, first, #[])).2.2.size).foldl
          (TrevStep ((List.range' first (b.cellend[first]! + 1 - first)).foldl (TpartStep b.vmarks stamp) (b.lab, first, #[])).2.1
            ((List.range' first (b.cellend[first]! + 1 - first)).foldl (TpartStep b.vmarks stamp) (b.lab, first, #[])).2.2)
          (((List.range' first (b.cellend[first]! + 1 - first)).foldl (TpartStep b.vmarks stamp) (b.lab, first, #[])).1, b.cellstart,
            ((List.range' first (b.cellend[first]! + 1 - first)).foldl (TpartStep b.vmarks stamp) (b.lab, first, #[])).2.1)) := by
  unfold NautyVerified.Proofs.Sparse.Refine.Trivial.cellT tCell
  simp only [Id.run]
  dsimp only [RefineSt.hash]
  split <;> rename_i h1 <;> (try simp only [h1, ↓reduceIte, Bool.false_eq_true])
  all_goals try (split <;> rename_i h2 <;> (try simp only [h2, ↓reduceIte, Bool.false_eq_true]))
  all_goals try (split <;> rename_i h3 <;> (try simp only [h3, ↓reduceIte, Bool.false_eq_true]))
  all_goals try (split <;> rename_i h4 <;> (try simp only [h4, ↓reduceIte, Bool.false_eq_true]))
  all_goals try (split <;> rename_i h5 <;> (try simp only [h5, ↓reduceIte, Bool.false_eq_true]))
  all_goals try (split <;> rename_i h6 <;> (try simp only [h6, ↓reduceIte, Bool.false_eq_true]))
  all_goals rfl

open Hex.GraphIso.Nauty (bcount) in
/-- Closing an open position adds one boundary. -/
theorem bcount_cut (ptn : Array Nat) {level q : Nat} (hq : q < ptn.size) (ho : level < ptn[q]!) :
    ∀ nn, bcount (ptn.set! q level) level nn = bcount ptn level nn + (if q < nn then 1 else 0)
  | 0 => by simp [bcount]
  | nn + 1 => by
    have ih := bcount_cut ptn hq ho nn
    unfold bcount at ih ⊢
    rw [List.range_succ, List.countP_append, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
    by_cases e : nn = q
    · subst e
      rw [getElem!_set!_eq _ _ hq]
      simp only [Nat.lt_irrefl, if_false, Nat.lt_succ_self, if_true, Nat.le_refl, decide_true]
      rw [if_neg (by simp; omega)]
    · rw [getElem!_set!_ne _ _ e]
      have : (if q < nn + 1 then 1 else 0) = (if q < nn then 1 else 0) := by
        by_cases h : q < nn
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      rw [this]; ac_rfl

/-- The C state just before `pushSmaller` in the cut branch of `trivCell`. -/
def cutSt (P : Par) (s : St) (lab2 hits1 X : Nat → Int) (first k v2 : Nat) : St :=
  { s with lab := lab2, ptn := upd s.ptn (v2 - 1) P.level, cst := X, hits := hits1, numcells := i32 (s.numcells + 1), longcode := mash (mash (mash s.longcode first) k) v2 }

open Hex.GraphIso.Nauty.Sparse (CellQueue) in
/-- The cut branch of one touched cell: the new cell is split off and the smaller half queued. -/
theorem trivCut {P : Par} {s : St} {level : Nat} {b : RefineSt n} {first v2 k : Nat}
    (lab2 hits1 X : Nat → Int) (y ST : Array Nat)
    (hn : P.n = n) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m) (hlev : P.level = (level : Int))
    (hc : Corr P s b) (hps : b.ptn.size = n) (hl : ∀ i < n, lab2 i = (y[i]! : Int))
    (hX : ∀ v < n, X v = (ST[v]! : Int)) (hfv : first < v2) (hv2n : v2 < n)
    (hcut : b.ptn[v2 - 1]! > level) (hq : CellQueue b.ptn level b.active b.queue) (hnc : b.numcells ≤ 2 * n)
    (hst : first = 0 ∨ b.ptn[first - 1]! ≤ level) :
    ∃ s', pushSmaller P first v2 (v2 + k) (cutSt P s lab2 hits1 X first k v2) = some s' ∧
      let b1 := (b.hash first).hash k
      let b2 := ({ b1 with numcells := b1.numcells + 1, ptn := b1.ptn.set! (v2 - 1) level, cellend := (b1.cellend.set! first (v2 - 1)).set! v2 (v2 + k - 1) } : RefineSt n).hash v2
      let B := if (decide (v2 - first ≤ v2 + k - v2) && !b.active.mem first) = true then { b2.push first with lab := y, cellstart := ST }
        else { b2.push v2 with lab := y, cellstart := ST }
      Corr P s' B ∧ CstRep s' B ∧
      s'.vm1 = s.vm1 ∧ s'.mv1 = s.mv1 ∧ s'.vm2 = s.vm2 ∧ s'.mv2 = s.mv2 ∧ s'.hcl = s.hcl ∧ s'.stk = s.stk ∧
      s'.hits = hits1 ∧ CellQueue B.ptn level B.active B.queue ∧
      B.numcells + Hex.GraphIso.Nauty.bcount b.ptn level n = b.numcells + Hex.GraphIso.Nauty.bcount B.ptn level n := by
  have hfn : first < n := by omega
  have hact : isElt s.active first = b.active.mem first := isElt_eq hc.active (by omega)
  let S := cutSt P s lab2 hits1 X first k v2
  let b1 := (b.hash first).hash k
  let T : RefineSt n := { (({ b1 with numcells := b1.numcells + 1, ptn := b1.ptn.set! (v2 - 1) level, cellend := (b1.cellend.set! first (v2 - 1)).set! v2 (v2 + k - 1) } : RefineSt n).hash v2) with lab := y, cellstart := ST }
  have hC : Corr P S T := by
    refine ⟨hl, ?_, hc.active, hc.nactive, hc.queue, ?_, ?_⟩
    · intro i hi
      have := cst_set hc.ptn hps (x := v2 - 1) (by omega) level i hi
      simp only [S, cutSt, T, RefineSt.hash]; rw [hlev]; exact this
    · simp only [S, cutSt, T, RefineSt.hash]; rw [hc.numcells, i32_of (by omega) (by omega)]; push_cast; rfl
    · simp only [S, cutSt, T, b1, RefineSt.hash, hc.longcode, mash_nat]
  have hroom : ∀ x, x < n → b.active.mem x = false → enqueue P S x = some (enqSt S x) ∧ Corr P (enqSt S x) (T.push x) :=
    fun x hx hf => enqueue_rep hC hn hx (queue_room hq hx hf)
  unfold pushSmaller
  rw [show (cutSt P s lab2 hits1 X first k v2).active = s.active from rfl, hact]
  by_cases hD : v2 - first ≤ v2 + k - v2 ∧ b.active.mem first = false
  · rw [if_pos (by simpa using hD)]
    have hD' : (decide (v2 - first ≤ v2 + k - v2) && !b.active.mem first) = true := by
      rw [hD.2]; simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq]; exact hD.1
    obtain ⟨e1, e2⟩ := hroom first hfn hD.2
    refine ⟨_, e1, ?_⟩
    simp only [hD']
    refine ⟨e2, hX, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · show CellQueue (b.ptn.set! (v2 - 1) level) level (b.active.insert first) (b.queue.push first)
      rw [Array.set!_eq_setIfInBounds]
      refine (hq.cut (v2 - 1)).push hfn ?_ hD.2
      rcases hst with h | h
      · exact .inl h
      · by_cases h0 : first = 0
        · exact .inl h0
        · right; rw [← Array.set!_eq_setIfInBounds, getElem!_set!_ne _ _ (by omega)]; exact h
    · show b.numcells + 1 + _ = b.numcells + Hex.GraphIso.Nauty.bcount (b.ptn.set! (v2 - 1) level) level n
      rw [bcount_cut _ (by omega) hcut, if_pos (by omega)]; omega
  · rw [if_neg (by simpa using hD)]
    have hD' : ¬ (decide (v2 - first ≤ v2 + k - v2) && !b.active.mem first) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']; exact hD
    obtain ⟨e1, e2⟩ := hroom v2 hv2n (hq.fresh (by omega) hcut)
    refine ⟨_, e1, ?_⟩
    simp only [hD']
    refine ⟨e2, hX, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · show CellQueue (b.ptn.set! (v2 - 1) level) level (b.active.insert v2) (b.queue.push v2)
      rw [Array.set!_eq_setIfInBounds]
      exact hq.cut_push (by omega) hv2n (by omega) hcut
    · show b.numcells + 1 + _ = b.numcells + Hex.GraphIso.Nauty.bcount (b.ptn.set! (v2 - 1) level) level n
      rw [bcount_cut _ (by omega) hcut, if_pos (by omega)]; omega

open Hex.GraphIso.Nauty (IsCell) in
open Hex.GraphIso.Nauty.Sparse (CellQueue perm_bound) in
/-- One touched cell of the trivial pass. -/
theorem trivCell_rep {P : Par} {s : St} {level stamp : Nat} {b : RefineSt n} {first : Nat}
    (hn : P.n = n) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m) (hlev : P.level = (level : Int))
    (hc : Corr P s b) (hcs : CstRep s b) (hvm : ∀ v < n, (s.vm2 v = s.mv2 ↔ b.vmarks[v]! = stamp))
    (hp : b.lab.toList.Perm (List.range n)) (hss : b.cellstart.size = n) (hps : b.ptn.size = n)
    (hcell : IsCell b.ptn level first (b.cellend[first]! + 1 - first)) (hf : first < b.cellend[first]!)
    (hb : b.cellend[first]! < n) (hq : CellQueue b.ptn level b.active b.queue) (hnc : b.numcells ≤ 2 * n) :
    ∃ s', trivCell P first s = some s' ∧
      Corr P s' (NautyVerified.Proofs.Sparse.Refine.Trivial.cellT level stamp first b) ∧
      CstRep s' (NautyVerified.Proofs.Sparse.Refine.Trivial.cellT level stamp first b) ∧
      s'.vm1 = s.vm1 ∧ s'.mv1 = s.mv1 ∧ s'.vm2 = s.vm2 ∧ s'.mv2 = s.mv2 ∧ s'.hcl = s.hcl ∧ s'.stk = s.stk ∧
      (∀ i, s'.hits i = s.hits i ∨ (0 ≤ s'.hits i ∧ s'.hits i < n)) ∧
      CellQueue (NautyVerified.Proofs.Sparse.Refine.Trivial.cellT level stamp first b).ptn level
        (NautyVerified.Proofs.Sparse.Refine.Trivial.cellT level stamp first b).active
        (NautyVerified.Proofs.Sparse.Refine.Trivial.cellT level stamp first b).queue ∧
      (NautyVerified.Proofs.Sparse.Refine.Trivial.cellT level stamp first b).numcells + Hex.GraphIso.Nauty.bcount b.ptn level n =
        b.numcells + Hex.GraphIso.Nauty.bcount (NautyVerified.Proofs.Sparse.Refine.Trivial.cellT level stamp first b).ptn level n := by
  have hls : b.lab.size = n := by simpa using hp.length_eq
  have hlb : ∀ i < n, b.lab[i]! < n := fun i hi => perm_bound hp hi
  have hin : ∀ q, q < b.cellend[first]! → first ≤ q → b.ptn[q]! > level :=
    fun q h1 h2 => hcell.2.2.1 q h2 (by omega)
  have hend : b.ptn[b.cellend[first]!]! ≤ level := by
    have := hcell.2.2.2
    rwa [show first + (b.cellend[first]! + 1 - first) - 1 = b.cellend[first]! by omega] at this
  obtain ⟨lab1, hits1, r1, r2, r3, r4, r5, r6, r7, r8, -, r10⟩ := trivScan_rep (j0 := first) hlev hc.ptn hvm hb hin hend
    (P.n - first) first s.lab s.hits first b.lab #[] (Nat.le_refl _) (by omega) (by omega) hls hc.lab hlb
    (fun i hi => by simp at hi) (fun i hi => by simp at hi) (by simp)
  simp only [Array.size_empty] at r1
  rw [cellT_tCell]
  generalize hP0 : (List.range' first (b.cellend[first]! + 1 - first)).foldl (TpartStep b.vmarks stamp) (b.lab, first, #[]) = P0 at r1 r2 r3 r4 r5 r6 r7 r8 r10
  obtain ⟨x1, v2, hit⟩ := P0
  simp only at r1 r2 r3 r4 r5 r6 r7 r8 r10
  have hv7 : v2 + hit.size ≤ n := by omega
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := trivBack_rep (n := n) v2 r5 r6 hit.size v2 lab1 s.cst x1 b.cellstart
    (Nat.le_refl _) hv7 r3 r2 hss hcs r4
  simp only [Nat.sub_self] at t1 t2 t3 t4 t5 t6
  generalize hR0 : (List.range' 0 hit.size).foldl (TrevStep v2 hit) (x1, b.cellstart, v2) = R0 at t1 t2 t3 t4 t5 t6
  obtain ⟨y, st, v3⟩ := R0
  simp only at t1 t2 t3 t4 t5 t6
  subst t5
  generalize hTB : trivBack hits1 (v2 : Int) hit.size v2 (lab1, s.cst) = TB at t1 t3
  obtain ⟨lab2, cst2⟩ := TB
  simp only at t1 t3
  unfold trivCell
  simp only [r1, hTB]
  unfold tCell
  simp only
  have hhits : ∀ i, hits1 i = s.hits i ∨ (0 ≤ hits1 i ∧ hits1 i < n) := by
    intro i
    rcases r8 i with h | h
    · exact .inl h
    · right; rw [r5 i h]; have := r6 i h; omega
  have hlc : ∀ l (i : Nat), mash l (i : Int) = Hex.GraphIso.Nauty.mash l i := mash_nat
  have hy : ∀ i < n, (lab2 i).toNat = y[i]! := fun i hi => by rw [t1 i hi, Int.toNat_natCast]
  by_cases hA : v2 ≠ v2 + hit.size ∧ v2 ≠ first
  · have hA' : (v2 != v2 + hit.size && v2 != first) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨hA.1, hA.2⟩
    rw [if_pos hA, if_pos hA']
    have hv2n : v2 < n := by omega
    have hv21 : first < v2 := by omega
    have hcut : b.ptn[v2 - 1]! > level := hin (v2 - 1) (by omega) (by omega)
    have hfn : first < n := by omega
    let Xe : Nat → Int :=
      let c := if v2 = first + 1 then upd cst2 (lab2 first).toNat P.n else cst2
      if v2 + hit.size = v2 + 1 then upd c (lab2 v2).toNat P.n else c
    let STe : Array Nat :=
      let st1 := if (v2 == first + 1) = true then st.set! y[first]! n else st
      if (v2 + hit.size == v2 + 1) = true then st1.set! y[v2]! n else st1
    have hX : ∀ v < n, Xe v = (STe[v]! : Int) := by
      have hP : (P.n : Int) = (n : Int) := by rw [hn]
      have h1 : ∀ v < n, (if v2 = first + 1 then upd cst2 (lab2 first).toNat P.n else cst2) v =
          ((if (v2 == first + 1) = true then st.set! y[first]! n else st)[v]! : Int) := by
        by_cases hB : v2 = first + 1
        · rw [if_pos hB, if_pos (beq_iff_eq.mpr hB), hy first hfn, hP]
          exact cst_set t3 t4 (t6 first hfn) n
        · rw [if_neg hB, if_neg (fun h => hB (beq_iff_eq.mp h))]; exact t3
      have h1s : (if (v2 == first + 1) = true then st.set! y[first]! n else st).size = n := by
        split <;> simp [t4]
      by_cases hC : v2 + hit.size = v2 + 1
      · simp only [Xe, STe]
        rw [if_pos hC, if_pos (beq_iff_eq.mpr hC), hy v2 hv2n, hP]
        rw [hP] at h1
        exact cst_set h1 h1s (t6 v2 hv2n) n
      · simp only [Xe, STe]
        rw [if_neg hC, if_neg (fun h => hC (beq_iff_eq.mp h))]; exact h1
    obtain ⟨s', e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := trivCut (k := hit.size) (first := first) lab2 hits1 Xe y STe
      hn hn30 hM hlev hc hps t1 hX hv21 hv2n hcut hq hnc hcell.2.1
    refine ⟨s', ?_, e2, e3, e4, e5, e6, e7, e8, e9, fun i => by rw [e10]; exact hhits i, e11, e12⟩
    rw [← e1]
    congr 1
    unfold cutSt
    by_cases hB : v2 = first + 1 <;> by_cases hC : hit.size = 1 <;>
      simp only [Xe, hB, hC, Nat.add_left_cancel_iff, ↓reduceIte] <;> rfl
  · have hA' : ¬ (v2 != v2 + hit.size && v2 != first) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact hA
    rw [if_neg hA, if_neg hA']
    refine ⟨_, rfl, ⟨t1, hc.ptn, hc.active, hc.nactive, hc.queue, hc.numcells, ?_⟩, t3, rfl, rfl, rfl, rfl, rfl,
      rfl, hhits, hq, rfl⟩
    simp only [RefineSt.hash, hc.longcode, hlc]

end NautyVerified.Sparse.RefineSg
