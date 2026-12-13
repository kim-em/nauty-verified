import NautyVerified.Proofs.Sparse.RefineSg.HexCommon
import NautyVerified.Proofs.Sparse.Refine.Nontrivial.Model
import HexGraphIso.Nauty.Sparse.CountBound

/-!
# The nontrivial pass's count phase against `countPhase`

`cellHits_rep`: the model's scan of the splitter cell's rows (`cellHits`, `rowHits`, with the
first-touch clearing `zeroCell`) is track 1's `countPhase` fold, its marks `vm1 = mv1` being
HexGraphIso's `marks = stamp + 1`, its `hits` HexGraphIso's on `[0, n)`, and its hit-cell
list `hcl[0..hc-1]` the touched array (`CRel`). HexGraphIso's `CountScan` is carried along:
a count is the number of times its vertex was seen, so (rows having no duplicates) at most
`n`, and `++hits[j]` does not wrap.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty (IsCell)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph CountScan perm_bound)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial (CS countEdge countVertex countPhase edge_scan)

variable {n : Nat}

theorem size_set! (x : Array Nat) (i v : Nat) : (x.set! i v).size = x.size := by
  simp [Array.set!_eq_setIfInBounds]

theorem getElem!_set!_le (x : Array Nat) (i v j : Nat) (hv : v ≤ x[j]!) : (x.set! i v)[j]! ≤ x[j]! := by
  by_cases hi : i < x.size
  · by_cases e : j = i
    · subst e; rw [getElem!_set!_eq _ _ hi]; exact hv
    · rw [getElem!_set!_ne _ _ e]; exact Nat.le_refl _
  · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dif_neg hi]; exact Nat.le_refl _

theorem clear_le (la : Array Nat) :
    ∀ (l : List Nat) (H : Array Nat) (v : Nat), (l.foldl (fun h q => h.set! la[q]! 0) H)[v]! ≤ H[v]!
  | [], _, _ => Nat.le_refl _
  | _ :: l, _, v => Nat.le_trans (clear_le la l _ v) (getElem!_set!_le _ _ _ _ (Nat.zero_le _))

theorem clear_size (la : Array Nat) :
    ∀ (l : List Nat) (H : Array Nat), (l.foldl (fun h q => h.set! la[q]! 0) H).size = H.size
  | [], _ => rfl
  | _ :: l, _ => (clear_size la l _).trans (size_set! _ _ _)

/-- `zeroCell` clears the hits of a cell's members, as the first-touch fold does. -/
theorem zeroCell_rep {P : Par} {lab ptn : Nat → Int} {la pt : Array Nat} {level k0 e : Nat}
    (hlev : P.level = (level : Int)) (hp : ∀ i < n, ptn i = (pt[i]! : Int))
    (hl : ∀ i < n, lab i = (la[i]! : Int)) (hla : ∀ i < n, la[i]! < n) (hen : e < n)
    (hin : ∀ q, k0 ≤ q → q < e → pt[q]! > level) (hend : pt[e]! ≤ level) :
    ∀ (f k : Nat) (hits : Nat → Int) (H : Array Nat), k0 ≤ k → k ≤ e → e + 1 ≤ k + f → H.size = n →
      (∀ v < n, hits v = (H[v]! : Int)) →
      ∀ v < n, zeroCell P lab ptn f k hits v =
        (((List.range' k (e + 1 - k)).foldl (fun h l => h.set! la[l]! 0) H)[v]! : Int)
  | 0, k, hits, H, h1, h2, h3, _, _ => by omega
  | f + 1, k, hits, H, h1, h2, h3, hs, hh => by
    have hkn : k < n := by omega
    have hlk : (lab k).toNat = la[k]! := by rw [hl k hkn, Int.toNat_natCast]
    rw [show e + 1 - k = (e - k) + 1 by omega, List.range'_succ, List.foldl_cons]
    have hH' : ∀ v < n, upd hits la[k]! 0 v = ((H.set! la[k]! 0)[v]! : Int) := by
      have := cst_set hh hs (hla k hkn) 0
      simpa using this
    simp only [zeroCell, hlk]
    by_cases hk : k < e
    · have hgt : ptn k > P.level := by rw [hp k hkn, hlev]; have := hin k h1 hk; omega
      rw [if_pos hgt]
      have := zeroCell_rep hlev hp hl hla hen hin hend f (k + 1) _ _ (by omega) (by omega) (by omega)
        (by rw [size_set!, hs]) hH'
      rwa [show e + 1 - (k + 1) = e - k by omega] at this
    · have hke : k = e := by omega
      subst hke
      have hle : ¬ ptn k > P.level := by rw [hp k hkn, hlev]; omega
      rw [if_neg hle]
      simp only [Nat.sub_self, List.range'_zero, List.foldl_nil]
      exact hH'

/-- The count phase's state against `(marks, hits, touched)`. -/
structure CRel (n stamp : Nat) (s : St) (hc : Nat) (c : CS) : Prop where
  size : hc = c.2.2.size
  hcl : ∀ i < hc, s.hcl i = (c.2.2[i]! : Int)
  vm1 : ∀ k < n, (s.vm1 k = s.mv1 ↔ c.1[k]! = stamp)
  hits : ∀ v < n, s.hits v = (c.2.1[v]! : Int)
  hb : ∀ v < n, c.2.1[v]! < 2 ^ 31
  msize : c.1.size = n
  hsize : c.2.1.size = n
  nodup : c.2.2.toList.Nodup
  touched : ∀ k ∈ c.2.2.toList, k < n ∧ c.1[k]! = stamp

theorem vm1_upd {vm1 : Nat → Int} {mv1 : Int} {M : Array Nat} {stamp k : Nat}
    (h : ∀ i < n, (vm1 i = mv1 ↔ M[i]! = stamp)) (hm : M.size = n) (hk : k < n) :
    ∀ i < n, (upd vm1 k mv1 i = mv1 ↔ (M.set! k stamp)[i]! = stamp) := by
  intro i hi
  rw [upd_apply]
  by_cases e : i = k
  · subst e; rw [if_pos rfl, getElem!_set!_eq _ _ (by omega)]; simp
  · rw [if_neg e, getElem!_set!_ne _ _ e]; exact h i hi

/-- The fixed inputs of the count phase: `lab`, `ptn` and `CELLSTART` hold `R`'s. -/
structure CFix (n : Nat) (s : St) (R : RefineSt n) : Prop where
  lab : ∀ i < n, s.lab i = (R.lab[i]! : Int)
  ptn : ∀ i < n, s.ptn i = (R.ptn[i]! : Int)
  cst : ∀ v < n, s.cst v = (R.cellstart[v]! : Int)

/-- The nontrivial pass's scan of one row. -/
theorem rowHits_rep {P : Par} {g : Graph n} {R : RefineSt n} {level : Nat} (hn : P.n = n) (hn30 : n < 2 ^ 30)
    (hlev : P.level = (level : Int)) (hV : R.Valid level) :
    ∀ (k p : Nat) (s : St) (hc : Nat) (c : CS) (seen : List Nat),
      (∀ q, p ≤ q → q < p + k → P.e q = (g.neighbor q : Int) ∧ g.neighbor q < n) →
      CFix n s R → CRel n (R.stamp + 1) s hc c →
      CountScan n R.stamp R.marks c.1 c.2.2 R.cellstart c.2.1 seen →
      (∀ v, (seen ++ (List.range' p k).map g.neighbor).count v ≤ n) →
      ∃ vm1 hcl hits, rowHits P k p (s, hc) =
          some ({ s with vm1, hcl, hits }, ((List.range' p k).foldl (fun c e => countEdge R c (g.neighbor e)) c).2.2.size) ∧
        CRel n (R.stamp + 1) { s with vm1, hcl, hits }
          ((List.range' p k).foldl (fun c e => countEdge R c (g.neighbor e)) c).2.2.size
          ((List.range' p k).foldl (fun c e => countEdge R c (g.neighbor e)) c) ∧
        CountScan n R.stamp R.marks ((List.range' p k).foldl (fun c e => countEdge R c (g.neighbor e)) c).1
          ((List.range' p k).foldl (fun c e => countEdge R c (g.neighbor e)) c).2.2 R.cellstart
          ((List.range' p k).foldl (fun c e => countEdge R c (g.neighbor e)) c).2.1
          (seen ++ (List.range' p k).map g.neighbor) ∧
        (∀ i, vm1 i = s.vm1 i ∨ vm1 i = s.mv1)
  | 0, p, s, hc, c, seen, _, _, hr, hs, _ => ⟨s.vm1, s.hcl, s.hits, by simp [rowHits, hr.size],
      by simpa [hr.size] using hr, by simpa using hs, fun _ => .inl rfl⟩
  | k + 1, p, s, hc, c, seen, hE, hF, hr, hs, hB => by
    obtain ⟨he, hj⟩ := hE p (Nat.le_refl _) (by omega)
    have hseen : seen ++ (List.range' p (k + 1)).map g.neighbor =
        (seen ++ [g.neighbor p]) ++ (List.range' (p + 1) k).map g.neighbor := by
      rw [List.range'_succ, List.map_cons]; simp
    rw [hseen] at hB ⊢
    simp only [rowHits, he, Int.toNat_natCast, List.range'_succ, List.foldl_cons]
    generalize hjd : g.neighbor p = j at hj hB ⊢
    have hs' := edge_scan hV hj hs
    have hE' : ∀ q, p + 1 ≤ q → q < p + 1 + k → P.e q = (g.neighbor q : Int) ∧ g.neighbor q < n :=
      fun q h1 h2 => hE q (by omega) (by omega)
    have hcj := hF.cst j hj
    have hkn := hV.index.vertex_le hV.size hV.closed hV.lab hj
    rw [hcj]
    -- the count of `j` after the edge, for the `int` range of `++hits[j]`
    have hcount : ∀ (hk : R.cellstart[j]! < n), (countEdge R c j).2.1[j]! ≤ n := by
      intro hk
      rw [hs'.counts.get j hj hk (by simp)]
      have := hB j
      simp only [List.count_append] at this ⊢
      omega
    by_cases hk : R.cellstart[j]! = n
    · -- a singleton neighbour
      rw [if_pos (by rw [hk, hn])]
      have hce : countEdge R c j = c := by unfold countEdge; simp [hk]
      rw [hce] at hs'
      obtain ⟨vm1, hcl, hits, e1, e2, e3, e4⟩ := rowHits_rep hn hn30 hlev hV k (p + 1) s hc c (seen ++ [j]) hE' hF hr hs' hB
      exact ⟨vm1, hcl, hits, by rw [hce]; exact e1, by rw [hce]; exact e2, by rw [hce]; exact e3, e4⟩
    · have hkl : R.cellstart[j]! < n := by omega
      rw [if_neg (by rw [hn]; omega)]
      have hcnt := hcount hkl
      by_cases hm : c.1[R.cellstart[j]!]! = R.stamp + 1
      · -- an already touched cell
        have hv1 : s.vm1 (R.cellstart[j]! : Int).toNat = s.mv1 := by
          rw [Int.toNat_natCast]; exact (hr.vm1 _ hkl).mpr hm
        rw [if_neg (by rw [hv1]; simp)]
        have hce : countEdge R c j = (c.1, c.2.1.set! j (c.2.1[j]! + 1), c.2.2) := by
          unfold countEdge; simp [hk, hm]
        rw [hce] at hs' hcnt
        have hjs : j < c.2.1.size := by rw [hr.hsize]; exact hj
        rw [getElem!_set!_eq _ _ hjs] at hcnt
        have hi32 : i32 (s.hits j + 1) = ((c.2.1[j]! + 1 : Nat) : Int) := by
          rw [hr.hits j hj, i32_of (by omega) (by omega)]; push_cast; rfl
        have hr' : CRel n (R.stamp + 1) { s with hits := upd s.hits j (i32 (s.hits j + 1)) } hc
            (c.1, c.2.1.set! j (c.2.1[j]! + 1), c.2.2) := by
          refine ⟨hr.size, hr.hcl, hr.vm1, ?_, fun v hv => ?_, hr.msize, by simp [hr.hsize],
            hr.nodup, hr.touched⟩
          · rw [hi32]; exact cst_set hr.hits hr.hsize hj _
          · by_cases e : v = j
            · subst e; dsimp only; rw [getElem!_set!_eq _ _ hjs]; omega
            · dsimp only; rw [getElem!_set!_ne _ _ e]; exact hr.hb v hv
        obtain ⟨vm1, hcl, hits, e1, e2, e3, e4⟩ :=
          rowHits_rep hn hn30 hlev hV k (p + 1) { s with hits := upd s.hits j (i32 (s.hits j + 1)) } hc _ (seen ++ [j]) hE' ⟨hF.lab, hF.ptn, hF.cst⟩ hr' hs' hB
        exact ⟨vm1, hcl, hits, by rw [hce]; exact e1, by rw [hce]; exact e2, by rw [hce]; exact e3, e4⟩
      · -- a new touched cell
        have hv1 : s.vm1 (R.cellstart[j]! : Int).toNat ≠ s.mv1 := by
          rw [Int.toNat_natCast]; exact fun h => hm ((hr.vm1 _ hkl).mp h)
        rw [if_pos hv1]
        have hnotin : R.cellstart[j]! ∉ c.2.2.toList := fun h => hm (hr.touched _ h).2
        have hlt : c.2.2.size < n := by
          have := length_lt_of_nodup hr.nodup (fun x hx => (hr.touched x hx).1) hkl hnotin
          simpa using this
        rw [if_pos (by rw [hn, hr.size]; exact hlt)]
        have hvc := hV.index.vertex_cell hV.size hV.closed hV.lab hj hk
        dsimp only at hvc
        obtain ⟨hcell, hlt2, hen⟩ := hvc
        generalize hK : R.cellstart[j]! = K at hcell hlt2 hen hkl hm hv1 hnotin hlt hcnt hk
        have hend : R.ptn[R.cellend[K]!]! ≤ level := by
          have := hcell.2.2.2; rwa [show K + (R.cellend[K]! + 1 - K) - 1 = R.cellend[K]! by omega] at this
        have hz := zeroCell_rep (k0 := K) hlev hF.ptn hF.lab (fun i hi => perm_bound hV.lab hi) hen
          (fun q h1 h2 => hcell.2.2.1 q h1 (by omega)) hend (P.n - K) K s.hits c.2.1 (Nat.le_refl _)
          (by omega) (by omega) hr.hsize hr.hits
        rw [Int.toNat_natCast]
        generalize hCL : (List.range' K (R.cellend[K]! + 1 - K)).foldl (fun h l => h.set! R.lab[l]! 0) c.2.1 = CL at hz
        have hcls : CL.size = n := by rw [← hCL, clear_size, hr.hsize]
        have hcll : ∀ v, CL[v]! ≤ c.2.1[v]! := fun v => by rw [← hCL]; exact clear_le _ _ _ _
        have hce : countEdge R c j = (c.1.set! K (R.stamp + 1), CL.set! j (CL[j]! + 1), c.2.2.push K) := by
          rw [← hCL]; unfold countEdge; simp [hK, hk, hm]
        rw [hce] at hs' hcnt
        have hjs : j < CL.size := by rw [hcls]; exact hj
        rw [getElem!_set!_eq _ _ hjs] at hcnt
        generalize hZ : zeroCell P s.lab s.ptn (P.n - K) K s.hits = Z at hz
        have hi32 : i32 (Z j + 1) = ((CL[j]! + 1 : Nat) : Int) := by
          rw [hz j hj, i32_of (by omega) (by omega)]; push_cast; rfl
        have hr' : CRel n (R.stamp + 1)
            { s with vm1 := upd s.vm1 K s.mv1, hcl := upd s.hcl hc (K : Int),
                     hits := upd Z j (i32 (Z j + 1)) } (hc + 1)
            (c.1.set! K (R.stamp + 1), CL.set! j (CL[j]! + 1), c.2.2.push K) := by
          refine ⟨by simp [hr.size], fun i hi => ?_, vm1_upd hr.vm1 hr.msize hkl, ?_, fun v hv => ?_,
            by simp [hr.msize], by simp [hcls], ?_, fun x hx => ?_⟩
          · simp only [upd_apply]
            by_cases e : i = hc
            · subst e; rw [if_pos rfl, hr.size, getElem!_push_eq]
            · rw [if_neg e, hr.hcl i (by omega), getElem!_push_lt _ _ (by rw [← hr.size]; omega)]
          · rw [hi32]; exact cst_set hz hcls hj _
          · by_cases e : v = j
            · subst e; dsimp only; rw [getElem!_set!_eq _ _ hjs]; omega
            · dsimp only; rw [getElem!_set!_ne _ _ e]
              exact Nat.lt_of_le_of_lt (hcll v) (hr.hb v hv)
          · simp only [Array.toList_push]
            exact List.nodup_append.mpr ⟨hr.nodup, by simp, fun a ha b hb => by
              simp at hb; subst hb; exact fun e => hnotin (e ▸ ha)⟩
          · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · obtain ⟨h1, h2⟩ := hr.touched x hx
              refine ⟨h1, ?_⟩
              by_cases e : x = K
              · subst e; exact absurd hx hnotin
              · rw [getElem!_set!_ne _ _ e]; exact h2
            · exact ⟨hkl, getElem!_set!_eq _ _ (by rw [hr.msize]; exact hkl)⟩
        obtain ⟨vm1, hcl, hits, e1, e2, e3, e4⟩ :=
          rowHits_rep hn hn30 hlev hV k (p + 1) { s with vm1 := upd s.vm1 K s.mv1, hcl := upd s.hcl hc (K : Int), hits := upd Z j (i32 (Z j + 1)) }
            (hc + 1) _ (seen ++ [j]) hE' ⟨hF.lab, hF.ptn, hF.cst⟩ hr' hs' hB
        refine ⟨vm1, hcl, hits, by rw [hce]; exact e1, by rw [hce]; exact e2, by rw [hce]; exact e3, fun i => ?_⟩
        rcases e4 i with h | h
        · simp only [h, upd_apply]; split
          · exact .inr rfl
          · exact .inl rfl
        · exact .inr h

/-- The row facts `afterPick_triv` uses: the edges of `x`'s row are within `e` and name vertices. -/
theorem row_edges {P : Par} {G : Hex.SparseGraph n} (hG : GraphRep P G) {x : Nat} (hxn : x < n) :
    P.v x = (Graph.ofGraph G).offsets[x]! ∧
      (P.d x).toNat = (Graph.ofGraph G).offsets[x + 1]! - (Graph.ofGraph G).offsets[x]! ∧
      ∀ q, (Graph.ofGraph G).offsets[x]! ≤ q →
        q < (Graph.ofGraph G).offsets[x]! + ((Graph.ofGraph G).offsets[x + 1]! - (Graph.ofGraph G).offsets[x]!) →
        P.e q = ((Graph.ofGraph G).neighbor q : Int) ∧ (Graph.ofGraph G).neighbor q < n := by
  have hx1 : x + 1 ≤ n := hxn
  have hlo := G.offset_mono (i := x) (j := x + 1) (by omega) hx1
  have hhi := G.offset_le hx1
  refine ⟨hG.v x hxn, by rw [hG.d x hxn]; rfl, fun q h1 h2 => ?_⟩
  have h3 : q < G.offsets[x + 1]! := by simp only [Graph.ofGraph] at h1 h2; omega
  exact ⟨hG.e q (by omega), Graph.neighbor_lt G ⟨_, hxn⟩ h3⟩

/-- The nontrivial pass's scan of the splitter cell's positions `[i, e]`. -/
theorem cellHits_rep {P : Par} {G : Hex.SparseGraph n} {R : RefineSt n} {level i0 e : Nat} (hG : GraphRep P G)
    (hn30 : n < 2 ^ 30) (hlev : P.level = (level : Int)) (hV : R.Valid level) (hen : e < n)
    (hin : ∀ q, i0 ≤ q → q < e → R.ptn[q]! > level) (hend : R.ptn[e]! ≤ level) :
    ∀ (f i : Nat) (s : St) (hc : Nat) (c : CS) (seen : List Nat), i0 ≤ i → i ≤ e → e + 1 ≤ i + f →
      CFix n s R → CRel n (R.stamp + 1) s hc c →
      CountScan n R.stamp R.marks c.1 c.2.2 R.cellstart c.2.1 seen →
      (∀ v, (seen ++ (List.range' i (e + 1 - i)).flatMap (fun q => (Graph.ofGraph G).row R.lab[q]!)).count v ≤ n) →
      ∃ vm1 hcl hits, cellHits P f i (s, hc) =
          some ({ s with vm1, hcl, hits }, ((List.range' i (e + 1 - i)).foldl (countVertex (.ofGraph G) R) c).2.2.size) ∧
        CRel n (R.stamp + 1) { s with vm1, hcl, hits }
          ((List.range' i (e + 1 - i)).foldl (countVertex (.ofGraph G) R) c).2.2.size
          ((List.range' i (e + 1 - i)).foldl (countVertex (.ofGraph G) R) c) ∧
        CountScan n R.stamp R.marks ((List.range' i (e + 1 - i)).foldl (countVertex (.ofGraph G) R) c).1
          ((List.range' i (e + 1 - i)).foldl (countVertex (.ofGraph G) R) c).2.2 R.cellstart
          ((List.range' i (e + 1 - i)).foldl (countVertex (.ofGraph G) R) c).2.1
          (seen ++ (List.range' i (e + 1 - i)).flatMap (fun q => (Graph.ofGraph G).row R.lab[q]!)) ∧
        (∀ i, vm1 i = s.vm1 i ∨ vm1 i = s.mv1)
  | 0, i, _, _, _, _, _, h2, h3, _, _, _, _ => by omega
  | f + 1, i, s, hc, c, seen, h1, h2, h3, hF, hr, hs, hB => by
    have hn := hG.size
    have hin' : i < n := by omega
    have hxn : R.lab[i]! < n := perm_bound hV.lab hin'
    have hx : (s.lab i).toNat = R.lab[i]! := by rw [hF.lab i hin', Int.toNat_natCast]
    obtain ⟨hpv, hpd, hE⟩ := row_edges hG hxn
    rw [show e + 1 - i = (e - i) + 1 by omega, List.range'_succ, List.foldl_cons, List.flatMap_cons]
    rw [show e + 1 - i = (e - i) + 1 by omega, List.range'_succ, List.flatMap_cons] at hB
    simp only [cellHits, hx, hpv, hpd]
    have hBr : ∀ v, (seen ++ (Graph.ofGraph G).row R.lab[i]!).count v ≤ n := by
      intro v; have := hB v; simp only [List.count_append] at this ⊢; omega
    obtain ⟨vm1, hcl, hits, e1, e2, e3, e4⟩ := rowHits_rep (g := Graph.ofGraph G) hn hn30 hlev hV _ _ s hc c seen
      hE hF hr hs hBr
    rw [e1]
    simp only
    have hcv : countVertex (Graph.ofGraph G) R c i =
        (List.range' (Graph.ofGraph G).offsets[R.lab[i]!]! ((Graph.ofGraph G).offsets[R.lab[i]! + 1]! -
          (Graph.ofGraph G).offsets[R.lab[i]!]!)).foldl (fun c e => countEdge R c ((Graph.ofGraph G).neighbor e)) c := rfl
    rw [hcv]
    have hrow : (List.range' (Graph.ofGraph G).offsets[R.lab[i]!]! ((Graph.ofGraph G).offsets[R.lab[i]! + 1]! -
        (Graph.ofGraph G).offsets[R.lab[i]!]!)).map (Graph.ofGraph G).neighbor = (Graph.ofGraph G).row R.lab[i]! := rfl
    rw [hrow] at e3
    generalize (List.range' (Graph.ofGraph G).offsets[R.lab[i]!]! ((Graph.ofGraph G).offsets[R.lab[i]! + 1]! -
        (Graph.ofGraph G).offsets[R.lab[i]!]!)).foldl (fun c e => countEdge R c ((Graph.ofGraph G).neighbor e)) c = C1 at e2 e3
    have hpi : s.ptn i = (R.ptn[i]! : Int) := hF.ptn i hin'
    by_cases hie : i < e
    · rw [if_pos (by rw [hpi, hlev]; have := hin i h1 hie; omega)]
      obtain ⟨vm1', hcl', hits', g1, g2, g3, g4⟩ := cellHits_rep hG hn30 hlev hV hen hin hend f (i + 1)
        { s with vm1, hcl, hits } _ C1 (seen ++ (Graph.ofGraph G).row R.lab[i]!) (by omega) (by omega) (by omega)
        ⟨hF.lab, hF.ptn, hF.cst⟩ e2 e3 (by
          intro v; have := hB v
          rw [show e + 1 - (i + 1) = e - i by omega]; simpa only [List.append_assoc] using this)
      rw [show e + 1 - (i + 1) = e - i by omega] at g1 g2 g3
      refine ⟨vm1', hcl', hits', g1, g2, by simpa only [List.append_assoc] using g3, fun j => ?_⟩
      rcases g4 j with h | h
      · rw [h]; exact e4 j
      · exact .inr h
    · have hie' : i = e := by omega
      subst hie'
      rw [if_neg (by rw [hpi, hlev]; omega)]
      simp only [Nat.sub_self, List.range'_zero, List.foldl_nil, List.flatMap_nil, List.append_nil]
      exact ⟨vm1, hcl, hits, rfl, e2, e3, e4⟩

/-- The count phase over the splitter cell at `split`, from fresh marks. -/
theorem countPhase_rep {P : Par} {G : Hex.SparseGraph n} {R : RefineSt n} {level split : Nat}
    (hG : GraphRep P G) (hn30 : n < 2 ^ 30) (hlev : P.level = (level : Int)) (hV : R.Valid level)
    (hcell : IsCell R.ptn level split (R.cellend[split]! + 1 - split)) (hb : R.cellend[split]! < n)
    (s : St) (hF : CFix n s R) (hh : ∀ v < n, s.hits v = (R.hits[v]! : Int)) (hhb : ∀ v < n, R.hits[v]! < 2 ^ 31)
    (hvm : ∀ k < n, s.vm1 k < s.mv1) :
    ∃ vm1 hcl hits, cellHits P (P.n - split) split (s, 0) =
        some ({ s with vm1, hcl, hits }, (countPhase (.ofGraph G) R split).2.2.size) ∧
      CRel n (R.stamp + 1) { s with vm1, hcl, hits } (countPhase (.ofGraph G) R split).2.2.size
        (countPhase (.ofGraph G) R split) ∧
      CountScan n R.stamp R.marks (countPhase (.ofGraph G) R split).1 (countPhase (.ofGraph G) R split).2.2
        R.cellstart (countPhase (.ofGraph G) R split).2.1
        ((List.range' split (R.cellend[split]! + 1 - split)).flatMap (fun q => (Graph.ofGraph G).row R.lab[q]!)) ∧
      (∀ i, vm1 i = s.vm1 i ∨ vm1 i = s.mv1) := by
  have hn := hG.size
  have hsc := hV.scratch
  have hlen := hcell.1
  have hend : R.ptn[R.cellend[split]!]! ≤ level := by
    have := hcell.2.2.2; rwa [show split + (R.cellend[split]! + 1 - split) - 1 = R.cellend[split]! by omega] at this
  have hr0 : CRel n (R.stamp + 1) s 0 (R.marks, R.hits, #[]) := by
    refine ⟨rfl, fun i hi => by omega, fun k hk => ?_, hh, hhb, hsc.marks_size, hsc.hits_size, by simp,
      fun k hk => by simp at hk⟩
    have := hvm k hk; have := hsc.marks_le k hk
    simp only [RefineSt.toScratch] at *
    constructor <;> intro h <;> omega
  have hs0 : CountScan n R.stamp R.marks R.marks #[] R.cellstart R.hits [] :=
    CountScan.initial ⟨hsc.marks_size, hsc.marks_le⟩ hsc.hits_size
  obtain ⟨vm1, hcl, hits, e1, e2, e3, e4⟩ := cellHits_rep (i0 := split) hG hn30 hlev hV hb
    (fun q h1 h2 => hcell.2.2.1 q h1 (by omega)) hend (P.n - split) split s 0 _ [] (Nat.le_refl _) (by omega)
    (by omega) hF hr0 hs0 (by
      intro v
      have := Graph.count_rows G R.lab hV.lab (List.range' split (R.cellend[split]! + 1 - split))
        (fun q hq => by simp only [List.mem_range'_1] at hq; omega) v
      simp only [List.nil_append, List.length_range'] at this ⊢
      omega)
  simp only [List.nil_append] at e3
  exact ⟨vm1, hcl, hits, e1, e2, e3, e4⟩

end NautyVerified.Sparse.RefineSg
