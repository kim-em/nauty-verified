import NautyVerified.Proofs.Sparse.RefineSg.HexPart
import NautyVerified.Proofs.Sparse.Sort.Main
import NautyVerified.Proofs.Sparse.RefineSg.HexShell
import HexGraphIso.Nauty.Sparse.TouchSort

/-!
# The model's indirect sort against HexGraphIso's `Sort.indirect`

The model's work stack `stk` holds the pending segments bottom first (`StkRep`), the top
`top` being their number. A partition step (`partStep_rep`) is `Sort.partition` followed by
the pushes `pushList`; the stack loop (`sortLoop_rep`) follows `SortC.bodyS`, with
track 1's `Pend` bounding the stack depth by 30 (< 40) and its weight bounding the pops.
-/

namespace NautyVerified.Sparse.RefineSg.SortRep

open NautyVerified.Sparse.RefineSg
open NautyVerified.Spec.SortC (iterF bodyL bodyR bodyP bodyS partFinish)
open NautyVerified.Proofs.Sparse.Sort (Pend wt maybe pushList)

theorem pivot_rep {y lab : Nat → Int} {x Y : Array Nat} {n x0 nn : Nat} (hl : LabRep lab x)
    (hb : Bnd x n) (hk : KeyRep y Y n) (hn : 0 < nn) (hs : x0 + nn ≤ x.size) :
    pivot y lab x0 nn = (Hex.GraphIso.Nauty.Sparse.Sort.pivot x Y x0 nn : Int) := by
  have e : ∀ i < nn, y (lab (x0 + i)).toNat = (Y[x[x0 + i]!]! : Int) :=
    fun i hi => key_at hl hb hk (by omega)
  unfold pivot Hex.GraphIso.Nauty.Sparse.Sort.pivot
  dsimp only
  split
  · rw [e 0 hn, e _ (by omega), e _ (by omega), med3_eq]
  · rw [e 0 hn, e 1 (by omega), e 2 (by omega), e (nn / 2 - 1) (by omega), e (nn / 2) (by omega),
      e (nn / 2 + 1) (by omega), e (nn - 3) (by omega), e (nn - 2) (by omega), e (nn - 1) (by omega),
      med3_eq, med3_eq, med3_eq, med3_eq]

/-- The block swaps. -/
theorem swapRun_rep {n : Nat} (p q : Nat) : ∀ (k i : Nat) (lab : Nat → Int) (x : Array Nat),
    LabRep lab x → Bnd x n → p + i + k ≤ x.size → q + i + k ≤ x.size →
      LabRep (RefineSg.swapRun p q k i lab)
        ((List.range' i k).foldl (fun x j => x.swapIfInBounds (p + j) (q + j)) x) ∧
      Bnd ((List.range' i k).foldl (fun x j => x.swapIfInBounds (p + j) (q + j)) x) n ∧
      ((List.range' i k).foldl (fun x j => x.swapIfInBounds (p + j) (q + j)) x).size = x.size
  | 0, _, _, _, hl, hb, _, _ => ⟨hl, hb, rfl⟩
  | k + 1, i, lab, x, hl, hb, hp, hq => by
    simp only [RefineSg.swapRun, List.range'_succ, List.foldl_cons]
    have := swapRun_rep p q k (i + 1) _ (x.swapIfInBounds (p + i) (q + i))
      (hl.swap (by omega) (by omega)) (hb.swap (by omega) (by omega)) (by simp; omega) (by simp; omega)
    simp only [Array.size_swapIfInBounds] at this
    exact this

/-- The stack holds the segments `l`, bottom first. -/
def StkRep (stk : Nat → Int) (l : List (Nat × Nat)) : Prop :=
  ∀ i < l.length, stk (2 * i) = (l[i]!.1 : Int) ∧ stk (2 * i + 1) = (l[i]!.2 : Int)

theorem StkRep.pop {stk : Nat → Int} {l : List (Nat × Nat)} {e : Nat × Nat} (h : StkRep stk (l ++ [e])) :
    StkRep stk l ∧ stk (2 * l.length) = (e.1 : Int) ∧ stk (2 * l.length + 1) = (e.2 : Int) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h i (by simp; omega)
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi] using this
  · have := h l.length (by simp)
    simpa [List.getElem!_eq_getElem?_getD] using this

theorem StkRep.pushIf {stk : Nat → Int} {l : List (Nat × Nat)} (h : StkRep stk l) (q x : Nat)
    (hl : (l ++ maybe q x).length ≤ 40) :
    ∃ stk', RefineSg.pushIf (some (stk, l.length)) q x = some (stk', (l ++ maybe q x).length) ∧
      StkRep stk' (l ++ maybe q x) := by
  unfold RefineSg.pushIf
  by_cases hx : x > 1
  · have hm : maybe q x = [(q, x)] := by simp [maybe, hx]
    rw [hm] at hl ⊢
    simp only [List.length_append, List.length_singleton] at hl
    simp only [show ((x : Int) > 1) from by omega, if_true, push, show l.length < 40 from by omega]
    refine ⟨upd (upd stk (2 * l.length) q) (2 * l.length + 1) x, by simp, fun i hi => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi' : i < l.length
    · have := h i hi'
      simp only [upd_apply, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi']
      simp only [List.getElem!_eq_getElem?_getD] at this
      refine ⟨?_, ?_⟩ <;> (repeat rw [if_neg (by omega)]) <;> simp [this]
    · have e : i = l.length := by omega
      subst e
      simp [upd_apply]
  · have hm : maybe q x = [] := by simp [maybe, hx]
    rw [hm]
    simp only [List.append_nil, show ¬ ((x : Int) > 1) from by omega, if_false]
    exact ⟨stk, rfl, h⟩

theorem StkRep.pushes {stk : Nat → Int} {l0 : List (Nat × Nat)} (h : StkRep stk l0) (p sz ba dc : Nat)
    (hlen : (l0 ++ pushList p sz ba dc).length ≤ 40) :
    ∃ stk', (if (ba : Int) > (dc : Int) then
        RefineSg.pushIf (RefineSg.pushIf (some (stk, l0.length)) (p : Int) ba) ((p + sz - dc : Nat) : Int) dc
      else RefineSg.pushIf (RefineSg.pushIf (some (stk, l0.length)) ((p + sz - dc : Nat) : Int) dc) (p : Int) ba) =
        some (stk', (l0 ++ pushList p sz ba dc).length) ∧ StkRep stk' (l0 ++ pushList p sz ba dc) := by
  by_cases hc : ba > dc
  · rw [if_pos (by omega)]
    have hp : pushList p sz ba dc = maybe p ba ++ maybe (p + sz - dc) dc := by simp [pushList, hc]
    rw [hp] at hlen ⊢
    rw [← List.append_assoc] at hlen ⊢
    obtain ⟨s1, e1, h1⟩ := h.pushIf p ba (by simp at hlen ⊢; omega)
    rw [e1]
    exact h1.pushIf _ _ hlen
  · rw [if_neg (by omega)]
    have hp : pushList p sz ba dc = maybe (p + sz - dc) dc ++ maybe p ba := by simp [pushList, hc]
    rw [hp] at hlen ⊢
    rw [← List.append_assoc] at hlen ⊢
    obtain ⟨s1, e1, h1⟩ := h.pushIf (p + sz - dc) dc (by simp at hlen ⊢; omega)
    rw [e1]
    exact h1.pushIf _ _ hlen

open Hex.GraphIso.Nauty.Sparse.Sort (partition) in
theorem partStep_rep {y lab stk : Nat → Int} {x Y : Array Nat} {n x0 nn : Nat} {l0 : List (Nat × Nat)}
    (hk : KeyRep y Y n) (hl : LabRep lab x) (hb : Bnd x n) (hS : StkRep stk l0) (hnn : 11 ≤ nn)
    (hs : x0 + nn ≤ x.size)
    (hlen : (l0 ++ pushList x0 nn (partition x Y x0 nn).2.1 (partition x Y x0 nn).2.2).length ≤ 40) :
    ∃ lab' stk', partStep y x0 nn lab stk l0.length =
        some (lab', stk', (l0 ++ pushList x0 nn (partition x Y x0 nn).2.1 (partition x Y x0 nn).2.2).length) ∧
      LabRep lab' (partition x Y x0 nn).1 ∧ Bnd (partition x Y x0 nn).1 n ∧
      StkRep stk' (l0 ++ pushList x0 nn (partition x Y x0 nn).2.1 (partition x Y x0 nn).2.2) := by
  have hv := pivot_rep hl hb hk (by omega : 0 < nn) hs
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ :=
    partLoop_rep hk x0 nn (Hex.GraphIso.Nauty.Sparse.Sort.pivot x Y x0 nn) (nn + 1)
      ⟨lab, 0, 0, nn - 1, nn - 1⟩ x x0 x0 (x0 + nn) (x0 + nn) hl hb hs (Nat.le_refl _) (Nat.le_refl _)
      (by omega) (Nat.le_refl _) (by omega) (by simp) (by simp) (by simp; omega) (by simp; omega)
  generalize hr : iterF (bodyP Y (Hex.GraphIso.Nauty.Sparse.Sort.pivot x Y x0 nn) nn) (nn + 1)
    (x, x0, x0, x0 + nn, x0 + nn) = r at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  obtain ⟨x2, a2, b2, c2, d2⟩ := r
  simp only at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  have hpart : partition x Y x0 nn = partFinish x0 nn (x2, a2, b2, c2, d2) := by
    rw [NautyVerified.Spec.SortC.partition_eq, hr]
  rw [hpart]
  simp only [partFinish]
  generalize hp : partLoop y x0 nn (Hex.GraphIso.Nauty.Sparse.Sort.pivot x Y x0 nn : Int) (nn + 1)
    ⟨lab, 0, 0, nn - 1, nn - 1⟩ = p at r1 r10 r11 r12 r13
  simp only [partStep, hv, hp]
  have q1 : (if p.xb - p.xa > p.xa then p.xa else p.xb - p.xa) = ((min (a2 - x0) (b2 - a2) : Nat) : Int) := by
    rw [r10, r11]; split <;> omega
  have q3 : (if p.xd - p.xc > (nn : Int) - 1 - p.xd then (nn : Int) - 1 - p.xd else p.xd - p.xc) =
      ((min (d2 - c2) (x0 + nn - d2) : Nat) : Int) := by
    rw [r12, r13]; split <;> omega
  have q5 : p.xb - p.xa = ((b2 - a2 : Nat) : Int) := by rw [r10, r11]; omega
  have q6 : p.xd - p.xc = ((d2 - c2 : Nat) : Int) := by rw [r12, r13]; omega
  have q4 : x0 + p.xb.toNat = b2 := by rw [r11]; omega
  rw [q1, q3, q5, q6, q4, Int.toNat_natCast, Int.toNat_natCast]
  have q2 : x0 + (p.xb - ((min (a2 - x0) (b2 - a2) : Nat) : Int)).toNat = b2 - min (a2 - x0) (b2 - a2) := by
    rw [r11]; omega
  have q7 : (x0 : Int) + ((nn : Int) - ((d2 - c2 : Nat) : Int)) = ((x0 + nn - (d2 - c2) : Nat) : Int) := by
    omega
  rw [q2, q7]
  obtain ⟨stk', e, hst⟩ := hS.pushes x0 nn (b2 - a2) (d2 - c2) (by rwa [hpart] at hlen)
  rw [e, Option.map_some]
  have hw1 := swapRun_rep (n := n) x0 (b2 - min (a2 - x0) (b2 - a2)) (min (a2 - x0) (b2 - a2)) 0 p.lab x2
    r1 r2 (by omega) (by omega)
  obtain ⟨w1, w2, w3⟩ := hw1
  have hw2 := swapRun_rep (n := n) b2 (x0 + nn - min (d2 - c2) (x0 + nn - d2)) (min (d2 - c2) (x0 + nn - d2))
    0 _ _ w1 w2 (by omega) (by omega)
  simp only [Spec.SortC.swapRun]
  exact ⟨_, stk', rfl, hw2.1, hw2.2.1, hst⟩

open Hex.GraphIso.Nauty.Sparse.Sort (partition insertion) in
/-- The stack loop: from the segments `l` with fuel above their weight, the model's loop
succeeds and ends where `bodyS` does. -/
theorem sortLoop_rep {y : Nat → Int} {Y : Array Nat} {n lo hi len : Nat} (hk : KeyRep y Y n)
    (hhi : len < 2147483648) :
    ∀ (f : Nat) (lab stk : Nat → Int) (x : Array Nat) (l : List (Nat × Nat)),
      LabRep lab x → Bnd x n → StkRep stk l → Pend lo hi len l → hi ≤ x.size → (l = [] ∨ wt l < f) →
      ∃ lab' stk', sortLoop y f (lab, stk, l.length) = some (lab', stk') ∧
        LabRep lab' (iterF (bodyS Y) f (x, l.reverse)).1 ∧ Bnd (iterF (bodyS Y) f (x, l.reverse)).1 n ∧
        (iterF (bodyS Y) f (x, l.reverse)).1.size = x.size := by
  intro f
  induction f with
  | zero =>
    intro lab stk x l hl hb hS hP hx hw
    rcases hw with rfl | hw
    · exact ⟨lab, stk, by simp [sortLoop], hl, hb, rfl⟩
    · simp at hw
  | succ f ih =>
    intro lab stk x l hl hb hS hP hx hw
    rcases List.eq_nil_or_concat l with rfl | ⟨l0, ⟨p, sz⟩, rfl⟩
    · exact ⟨lab, stk, by simp [sortLoop], by simpa [iterF, bodyS] using hl,
        by simpa [iterF, bodyS] using hb, by simp [iterF, bodyS]⟩
    simp only [List.concat_eq_append] at hS hP hw ⊢
    obtain ⟨hP0, hpl, hpe, hsz1, hdep⟩ := hP.pop
    obtain ⟨hS0, hsp, hss⟩ := hS.pop
    simp only at hpl hpe hsz1 hdep hsp hss
    have hwl : wt (l0 ++ [(p, sz)]) = wt l0 + sz := by
      simp [wt]
    have hwf : wt l0 + sz ≤ f := by rcases hw with h0 | h0 <;> simp_all <;> omega
    have hRev : (l0 ++ [(p, sz)]).reverse = (p, sz) :: l0.reverse := by simp
    rw [hRev, List.length_append, List.length_singleton]
    simp only [sortLoop, hsp, hss, Int.toNat_natCast]
    by_cases hsmall : sz < 11
    · rw [if_pos hsmall]
      obtain ⟨i1, i2, i3⟩ := insSort_rep hk p sz sz 1 lab x hl hb (Nat.le_refl _) (by omega) (by omega)
      obtain ⟨lab', stk', e, h1, h2, h3⟩ := ih _ stk _ l0 i1 i2 hS0 hP0 (by omega)
        (.inr (by omega))
      refine ⟨lab', stk', e, ?_⟩
      have hI : insertion x Y p sz = (List.range' 1 (sz - 1)).foldl (NautyVerified.Spec.SortC.insStep Y p) x :=
        NautyVerified.Spec.SortC.insertion_eq x Y p sz
      simp only [iterF, bodyS, hsmall, if_true]
      rw [hI]
      exact ⟨h1, h2, by rw [h3, i3]⟩
    · rw [if_neg hsmall]
      have hprop := (Hex.GraphIso.Nauty.Sparse.Sort.partition_proper x Y p sz (by omega) (by omega)).1
      have hP1 := hP0.push hpl hpe hdep hprop
      have hl30 := hP1.len_le hhi
      obtain ⟨lab1, stk1, e1, h1, h2, h3⟩ := partStep_rep (l0 := l0) (x0 := p) (nn := sz) hk hl hb hS0 (by omega) (by omega)
        (by omega)
      rw [e1]
      simp only
      have hsz := Hex.GraphIso.Nauty.Sparse.Sort.partition_size x Y p sz
      obtain ⟨lab', stk', e, g1, g2, g3⟩ := ih lab1 stk1 _ _ h1 h2 h3 hP1 (by omega) (by
        have := NautyVerified.Proofs.Sparse.Sort.wt_pushList p sz (partition x Y p sz).2.1
          (partition x Y p sz).2.2
        rw [NautyVerified.Proofs.Sparse.Sort.wt_append]; right; omega)
      refine ⟨lab', stk', e, ?_⟩
      have hc := NautyVerified.Proofs.Sparse.Sort.children_eq p sz (partition x Y p sz).2.1
        (partition x Y p sz).2.2 l0
      simp only [iterF, bodyS, hsmall, if_false]
      rw [hc]
      exact ⟨g1, g2, by rw [g3, hsz]⟩

open Hex.GraphIso.Nauty.Sparse.Sort (indirect) in
/-- `sortindirect`: the model succeeds and sorts as `Sort.indirect` does. -/
theorem sortIndirect_rep {y lab stk : Nat → Int} {x Y : Array Nat} {n x0 len : Nat} (hk : KeyRep y Y n)
    (hl : LabRep lab x) (hb : Bnd x n) (hs : x0 + len ≤ x.size) (hhi : len < 2147483648) :
    ∃ lab' stk', sortIndirect y lab stk x0 len = some (lab', stk') ∧ LabRep lab' (indirect x Y x0 len) ∧
      Bnd (indirect x Y x0 len) n ∧ (indirect x Y x0 len).size = x.size := by
  rw [NautyVerified.Spec.SortC.indirect_eq]
  unfold sortIndirect
  by_cases h1 : len > 1
  · simp only [h1, if_true]
    have hS : StkRep (upd (upd stk 0 x0) 1 len) [(x0, len)] := by
      intro i hi
      simp at hi
      subst hi
      simp [upd_apply]
    have hP : Pend x0 (x0 + len) len [(x0, len)] :=
      ⟨by simp; omega, by intro i hi; simp at hi; subst hi; simp⟩
    exact sortLoop_rep (lo := x0) (hi := x0 + len) hk hhi (2 * len + 1) lab _ x [(x0, len)] hl hb hS hP hs
      (.inr (by simp [wt]; omega))
  · simp only [h1, if_false]
    refine ⟨lab, stk, rfl, ?_⟩
    rw [NautyVerified.Proofs.Sparse.Sort.iterF_nil]
    exact ⟨hl, hb, rfl⟩

/-- The shellsort of the hit-cell list is HexGraphIso's `sortCells` of the touched cells. -/
theorem shellsort_cells (x : Nat → Int) (len : Nat) (t : Array Nat)
    (h : Shell.vals x len = t.toList.map (fun k : Nat => (k : Int))) :
    Shell.vals (shellsort x len) len =
      (Hex.GraphIso.Nauty.Sparse.sortCells t).toList.map (fun k : Nat => (k : Int)) := by
  obtain ⟨hp, hs, -⟩ := Shell.shellsort_spec x len
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
  · intro a b _ _ h1 h2; omega
  · exact hs
  · exact List.Pairwise.map _ (fun a b (hab : a ≤ b) => by omega)
      (Hex.GraphIso.Nauty.Sparse.sortCells_order t)
  · rw [h] at hp
    exact hp.trans ((Hex.GraphIso.Nauty.Sparse.sortCells_perm t).map _).symm

end NautyVerified.Sparse.RefineSg.SortRep
