import Track4.Sp.Fn.RefineSg.Iface
import NautyVerified.Proofs.Sparse.Refine.Nontrivial.Scan

/-!
# `refine_sg`'s nontrivial pass: the count phase's model relation (pure)

`CRel`: the machine's `HITS` (`w3`), `HITCELL` (`w4`) and `vmark1` (`mk1`) hold a count state
`(marks, hits, touched)` of `withScrX st W` (stamp `0`, so a cell is marked iff the model's
mark is `1` iff the machine's is the new stamp `st1`). Generic update lemmas (`CRel.hit`,
`.mark`, `.push`) and the start (`crel_init`). `countTo`: the count phase up to position `q`.
-/

namespace Track4.Sp.Fn.RefineSg

open Track4.Sparse Track4.NautyState
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

/-- `withScrX` is admissible (Clight `withScr_valid`). -/
theorem withScrX_valid {n level : Nat} {t : RefineSt n} (h : t.Valid level) (w : Nat → Int) :
    (withScrX t w).Valid level :=
  ⟨h.lab, h.size, h.closed, h.index,
    ⟨h.scratch.starts_size, h.scratch.ends_size, by simp [withScrX, RefineSt.toScratch],
      by simp [withScrX, RefineSt.toScratch], by simp [withScrX, RefineSt.toScratch],
      fun i hi => by
        simp only [withScrX, RefineSt.toScratch]
        rw [getElem!_pos (Array.replicate n 0) i (by simpa using hi)]; simp,
      fun i hi => by
        simp only [withScrX, RefineSt.toScratch]
        rw [getElem!_pos (Array.replicate n 0) i (by simpa using hi)]; simp⟩, h.queue⟩

theorem withScrX_hits {n : Nat} (t : RefineSt n) (w : Nat → Int) {v : Nat} (hv : v < n) :
    (withScrX t w).hits[v]! = (w v).toNat := by
  simp [withScrX, hv]

/-- The machine's count arrays hold `(M, H, T)`: `HITS` = `H` below `n` (the rest unchanged from
`W`), `HITCELL` starts with `T`, `vmark1[k] = st1` iff `M[k] = 1`, marks bounded by `st1`. -/
structure CRel (P : RP) (st1 : Int) (W : Nat → Int) (M H T : Array Nat) (w3 w4 mk1 : Nat → Int) :
    Prop where
  hsz : H.size = P.n
  msz : M.size = P.n
  hits : ∀ v < P.n, w3 v = (H[v]! : Int)
  hhi : ∀ v, P.n ≤ v → w3 v = W v
  touched : ∀ i < T.size, w4 i = (T[i]! : Int)
  marks : ∀ k < P.n, (mk1 k = st1 ↔ M[k]! = 1)
  mkb : ∀ k < P.mc1, 0 ≤ mk1 k ∧ mk1 k ≤ st1

theorem CRel.hit {P : RP} {st1 : Int} {W : Nat → Int} {M H T : Array Nat} {w3 w4 mk1 : Nat → Int}
    (h : CRel P st1 W M H T w3 w4 mk1) {v : Nat} (hv : v < P.n) (x : Nat) :
    CRel P st1 W M (H.set! v x) T (upd w3 v x) w4 mk1 := by
  refine ⟨by simp [h.hsz], h.msz, fun u hu => ?_, fun u hu => ?_, h.touched, h.marks, h.mkb⟩
  · simp only [upd]
    by_cases e : u = v
    · subst e; rw [if_pos rfl, Array.getElem!_set!_self _ _ _ (by rw [h.hsz]; exact hu)]
    · rw [if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.hits u hu
  · simp only [upd]; rw [if_neg (by omega)]; exact h.hhi u hu

theorem CRel.mark {P : RP} {st1 : Int} {W : Nat → Int} {M H T : Array Nat} {w3 w4 mk1 : Nat → Int}
    (h : CRel P st1 W M H T w3 w4 mk1) (hst : 0 ≤ st1) {k : Nat} (hk : k < P.n) :
    CRel P st1 W (M.set! k 1) H T w3 w4 (upd mk1 k st1) := by
  refine ⟨h.hsz, by simp [h.msz], h.hits, h.hhi, h.touched, fun u hu => ?_, fun u hu => ?_⟩
  · simp only [upd]
    by_cases e : u = k
    · subst e; rw [if_pos rfl, Array.getElem!_set!_self _ _ _ (by rw [h.msz]; exact hu)]; simp
    · rw [if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.marks u hu
  · simp only [upd]
    by_cases e : u = k
    · rw [if_pos e]; exact ⟨hst, Int.le_refl _⟩
    · rw [if_neg e]; exact h.mkb u hu

theorem CRel.push {P : RP} {st1 : Int} {W : Nat → Int} {M H T : Array Nat} {w3 w4 mk1 : Nat → Int}
    (h : CRel P st1 W M H T w3 w4 mk1) (k : Nat) :
    CRel P st1 W M H (T.push k) w3 (upd w4 T.size k) mk1 := by
  refine ⟨h.hsz, h.msz, h.hits, h.hhi, fun i hi => ?_, h.marks, h.mkb⟩
  simp only [upd, Array.size_push] at hi ⊢
  by_cases e : i = T.size
  · subst e; rw [if_pos rfl, getElem!_pos (T.push k) T.size (by simp), Array.getElem_push_eq]
  · rw [if_neg e, getElem!_pos (T.push k) i (by simp; omega), Array.getElem_push_lt (by omega),
      ← getElem!_pos T i (by omega)]
    exact h.touched i (by omega)

/-- The count phase's start on `withScrX st W`, from the marks below the new stamp. -/
theorem crel_init {P : RP} {st : RefineSt P.n} {st1 : Int} {W w4 mk1 : Nat → Int}
    (hW : ∀ v < P.n, 0 ≤ W v) (hfr : ∀ k < P.mc1, mk1 k < st1) (hmk : ∀ k < P.mc1, 0 ≤ mk1 k)
    (hmc : P.n ≤ P.mc1) :
    CRel P st1 W (withScrX st W).marks (withScrX st W).hits #[] W w4 mk1 := by
  refine ⟨by simp [withScrX], by simp [withScrX], fun v hv => ?_, fun _ _ => rfl,
    fun i hi => absurd hi (by simp), fun k hk => ?_, fun k hk => ⟨hmk k hk, ?_⟩⟩
  · rw [withScrX_hits _ _ hv]; have := hW v hv; omega
  · have := hfr k (by omega)
    simp only [withScrX]
    rw [getElem!_pos (Array.replicate P.n 0) k (by simpa using hk)]
    simp only [Array.getElem_replicate]; omega
  · have := hfr k hk; omega

/-- The count phase over the positions `[split, q)`. -/
def countTo {n : Nat} (g : Graph n) (s : RefineSt n) (split q : Nat) : CS :=
  (List.range' split (q - split)).foldl (countVertex g s) (s.marks, s.hits, #[])

theorem countTo_succ {n : Nat} (g : Graph n) (s : RefineSt n) {split q : Nat} (hq : split ≤ q) :
    countTo g s split (q + 1) = countVertex g s (countTo g s split q) q := by
  simp only [countTo]
  rw [show q + 1 - split = (q - split) + 1 by omega, List.range'_concat, List.foldl_append,
    Nat.one_mul, show split + (q - split) = q by omega]
  rfl

theorem countTo_end {n : Nat} (g : Graph n) (s : RefineSt n) (split : Nat) :
    countTo g s split (s.cellend[split]! + 1) = countPhase g s split := rfl

/-- The first-touch clearing of `lab[k..p)` on `H`. -/
def clearTo (lab H : Array Nat) (k p : Nat) : Array Nat :=
  (List.range' k (p - k)).foldl (fun h l => h.set! lab[l]! 0) H

theorem clearTo_succ (lab H : Array Nat) {k p : Nat} (hp : k ≤ p) :
    clearTo lab H k (p + 1) = (clearTo lab H k p).set! lab[p]! 0 := by
  simp only [clearTo]
  rw [show p + 1 - k = (p - k) + 1 by omega, List.range'_concat, List.foldl_append,
    Nat.one_mul, show k + (p - k) = p by omega]
  rfl

theorem clearTo_size (lab H : Array Nat) (k p : Nat) : (clearTo lab H k p).size = H.size := by
  simp only [clearTo]
  generalize List.range' k (p - k) = l
  induction l generalizing H with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons]; rw [ih]; simp

theorem countEdge_sent {n : Nat} (s : RefineSt n) (c : CS) {j : Nat} (h : s.cellstart[j]! = n) :
    countEdge s c j = c := by
  unfold countEdge; simp [h]

theorem countEdge_rep {n : Nat} (s : RefineSt n) (c : CS) {j : Nat} (h : s.cellstart[j]! ≠ n)
    (hm : c.1[s.cellstart[j]!]! = s.stamp + 1) :
    countEdge s c j = (c.1, c.2.1.set! j (c.2.1[j]! + 1), c.2.2) := by
  unfold countEdge; simp [h, hm]

theorem countEdge_fresh {n : Nat} (s : RefineSt n) (c : CS) {j : Nat} (h : s.cellstart[j]! ≠ n)
    (hm : c.1[s.cellstart[j]!]! ≠ s.stamp + 1) :
    countEdge s c j =
      (c.1.set! s.cellstart[j]! (s.stamp + 1),
        (clearTo s.lab c.2.1 s.cellstart[j]! (s.cellend[s.cellstart[j]!]! + 1)).set! j
          ((clearTo s.lab c.2.1 s.cellstart[j]! (s.cellend[s.cellstart[j]!]! + 1))[j]! + 1),
        c.2.2.push s.cellstart[j]!) := by
  unfold countEdge; simp [h, hm, clearTo]

/-- `HITS[j]++` on the relation. -/
theorem CRel.inc {P : RP} {st1 : Int} {W : Nat → Int} {M H T : Array Nat} {w3 w4 mk1 : Nat → Int}
    (h : CRel P st1 W M H T w3 w4 mk1) {j : Nat} (hj : j < P.n) :
    CRel P st1 W M (H.set! j (H[j]! + 1)) T (upd w3 j (w3 j + 1)) w4 mk1 := by
  have e : w3 j + 1 = ((H[j]! + 1 : Nat) : Int) := by rw [h.hits j hj]; push_cast; rfl
  rw [e]; exact h.hit hj _

/-- One step of the first-touch clearing. -/
theorem CRel.clr {P : RP} {st1 : Int} {W : Nat → Int} {M H T : Array Nat} {w3 w4 mk1 : Nat → Int}
    {lab : Array Nat} {k p : Nat} (hp : k ≤ p)
    (h : CRel P st1 W M (clearTo lab H k p) T w3 w4 mk1) (hl : lab[p]! < P.n) :
    CRel P st1 W M (clearTo lab H k (p + 1)) T (upd w3 lab[p]! 0) w4 mk1 := by
  rw [clearTo_succ _ _ hp]; exact h.hit hl 0

theorem clearTo_self (lab H : Array Nat) (k : Nat) : clearTo lab H k k = H := by
  simp [clearTo]

theorem touched_le' {n : Nat} {s : RefineSt n} {c : CS} {seen : List Nat}
    (h : Hex.GraphIso.Nauty.Sparse.CountScan n s.stamp s.marks c.1 c.2.2 s.cellstart c.2.1 seen) :
    c.2.2.size ≤ n := by
  have hs := List.Nodup.length_le_of_subset h.touch.nodup (l₂ := List.range n)
    fun x hx => List.mem_range.2 ((h.touch.members x).mp hx).1
  simpa using hs

end Track4.Sp.Fn.RefineSg
