import Track4.Sp.Fn.Search.Firstpath.Alloc

/-!
# The automorphism workspace around a `fmptn` call

`pruneReturn` pushes `fmptn`'s pair onto `autos` (`pushAuto`), writing it at `fmptr`.
* `autosAt_carve`: with fewer than 500 pairs, the next pair's two `M`-word blocks (at
  `ws + 8 * (2 M k)` and `+ 8 M`, `k = autos.size`) are carved out of `AutosAt`; writing back
  two blocks that represent `p` gives `AutosAt` of `autos.push p`.
* `autosAt_pop`, `pop_push_eq_set`: when the workspace is full (`fmptr == worktop`, nauty.c
  steps `fmptr` back one pair), the state is modelled with `autos.pop`, and pushing onto it is
  `pushAuto`'s `set! (wsCap - 1)`.
* `setRep_congrM`: `SetRep` reads only the first `M` words.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep SetwordsMem)
open Track4.Sp.Search.Firstpath (fp_conv)

theorem setRep_congrM {n M : Nat} {ws ws' : Nat → BitVec 64} {s : VSet n}
    (he : ∀ w < M, ws w = ws' w) (h : SetRep ws M s) : SetRep ws' M s := by
  refine ⟨h.1, fun v hv => ?_⟩
  rw [← h.2 v hv]
  simp only [SetwordsMem]
  rw [he _ (by omega)]

/-- The workspace with the last pair dropped. -/
theorem autosAt_pop {n : Nat} {ws : BitVec 64} {M capD : Nat} {autos : Array (VSet n × VSet n)}
    {m : Mem 64} (h : AutosAt ws M capD autos m) : AutosAt ws M capD autos.pop m := by
  obtain ⟨ww, hs, hr, hc⟩ := h
  refine ⟨ww, by simp only [Array.size_pop]; omega, fun i hi => ?_, hc⟩
  simp only [Array.size_pop] at hi
  have e : autos.pop[i]! = autos[i]! := by
    simp only [getElem!_pos autos.pop i (by simp only [Array.size_pop]; omega),
      getElem!_pos autos i (by omega), Array.getElem_pop]
  rw [e]; exact hr i (by omega)

/-- Pushing onto the popped full workspace is `pushAuto`'s overwrite of the last pair. -/
theorem pop_push_eq_set {α : Type} [Inhabited α] (a : Array α) (p : α) (k : Nat) (hk : a.size = k + 1) :
    a.pop.push p = a.set! k p := by
  apply Array.ext
  · simp [hk]
  · intro i h1 h2
    simp only [Array.size_push, Array.size_pop] at h1
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds, Array.getElem_push,
      Array.size_pop, Array.getElem_pop]
    by_cases hi : i = k
    · subst hi; simp [hk]
    · have : i < k := by omega
      have h3 : i < a.size - 1 := by omega
      rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hi), dif_pos h3]

/-- **The next free pair of the workspace**, carved out for `fmptn`: `fix` at pair `k`'s first
`M` words, `mcr` at its second; writing back two sets gives the workspace with the pair pushed. -/
theorem autosAt_carve {n : Nat} {ws : BitVec 64} {M capD : Nat} {autos : Array (VSet n × VSet n)}
    {m : Mem 64} {Q : Mem 64 → Prop} (h : m =⋆ AutosAt ws M capD autos ⋆ Q)
    (hk : autos.size < 500) :
    ∃ (wf wm : Nat → BitVec 64) (F : Mem 64 → Prop),
      (m =⋆ CellsAt 8 (cellAddr 8 ws (2 * M * autos.size)) (words wf) M ⋆
        (CellsAt 8 (cellAddr 8 ws (2 * M * autos.size + M)) (words wm) M ⋆ (F ⋆ Q))) ∧
      ∀ (p : VSet n × VSet n) (wf' wm' : Nat → BitVec 64) (m' : Mem 64),
        SetRep wf' M p.1 → SetRep wm' M p.2 →
        (m' =⋆ CellsAt 8 (cellAddr 8 ws (2 * M * autos.size)) (words wf') M ⋆
          (CellsAt 8 (cellAddr 8 ws (2 * M * autos.size + M)) (words wm') M ⋆ (F ⋆ Q))) →
        m' =⋆ AutosAt ws M capD (autos.push p) ⋆ Q := by
  obtain ⟨m1, m2, hd, hu, ⟨ww, hs, hr, hc⟩, h2⟩ := h
  have hb : 2 * M * autos.size + 2 * M ≤ 2 * 500 * M := by
    have := Nat.mul_le_mul_left (2 * M) (show autos.size + 1 ≤ 500 by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    rw [show 2 * 500 * M = 2 * M * 500 from Nat.mul_right_comm 2 500 M]; exact this
  generalize hj : 2 * M * autos.size = j at hb ⊢
  generalize hN : 2 * 500 * M = N at hb hc
  obtain ⟨r, hr'⟩ : ∃ r, N = j + (M + (M + r)) := ⟨N - j - M - M, by omega⟩
  have split : ∀ vs : Nat → Int, CellsAt 8 ws vs N = CellsAt 8 ws vs j ⋆
      (CellsAt 8 (cellAddr 8 ws j) (fun x => vs (j + x)) M ⋆
      (CellsAt 8 (cellAddr 8 ws (j + M)) (fun x => vs (j + M + x)) M ⋆
      CellsAt 8 (cellAddr 8 ws (j + M + M)) (fun x => vs (j + M + M + x)) r)) := by
    intro vs
    rw [hr', CellsAt.append, CellsAt.append, CellsAt.append, cellAddr_add, cellAddr_add]
    simp only [Nat.add_assoc]
  have ew : ∀ c, (fun x => words ww (c + x)) = words (fun w => ww (c + w)) := fun _ => rfl
  unfold ArrCap at hc
  rw [split, ew, ew, ew] at hc
  refine ⟨fun w => ww (j + w), fun w => ww (j + M + w),
    CellsAt 8 ws (words ww) j ⋆ (CellsAt 8 (cellAddr 8 ws (j + M + M))
      (words fun w => ww (j + M + M + w)) r ⋆ Owned (8 * (capD - N)) (cellAddr 8 ws N)), ?_, ?_⟩
  · have h0 : m =⋆ (CellsAt 8 ws (words ww) j ⋆
        (CellsAt 8 (cellAddr 8 ws j) (words fun w => ww (j + w)) M ⋆
        (CellsAt 8 (cellAddr 8 ws (j + M)) (words fun w => ww (j + M + w)) M ⋆
        CellsAt 8 (cellAddr 8 ws (j + M + M)) (words fun w => ww (j + M + M + w)) r)) ⋆
        Owned (8 * (capD - N)) (cellAddr 8 ws N)) ⋆ Q := ⟨m1, m2, hd, hu, hc, h2⟩
    exact fp_conv (by ac_rfl) h0
  · intro p wf' wm' m' h1' h2' hm'
    let ww' : Nat → BitVec 64 := fun i => if i < j then ww i else if i < j + M then wf' (i - j)
      else if i < j + M + M then wm' (i - j - M) else ww i
    have hm'' : m' =⋆ (CellsAt 8 ws (words ww) j ⋆
        (CellsAt 8 (cellAddr 8 ws j) (words wf') M ⋆
        (CellsAt 8 (cellAddr 8 ws (j + M)) (words wm') M ⋆
        CellsAt 8 (cellAddr 8 ws (j + M + M)) (words fun w => ww (j + M + M + w)) r)) ⋆
        Owned (8 * (capD - N)) (cellAddr 8 ws N)) ⋆ Q := fp_conv (by ac_rfl) hm'
    obtain ⟨m1', m2', hd', hu', hA, hQ⟩ := hm''
    refine ⟨m1', m2', hd', hu', ⟨ww', by simp only [Array.size_push]; omega, ?_, ?_⟩, hQ⟩
    · intro i hi
      simp only [Array.size_push] at hi
      by_cases hik : i < autos.size
      · have e : (autos.push p)[i]! = autos[i]! := by
          simp only [getElem!_pos (autos.push p) i (by simp only [Array.size_push]; omega),
            getElem!_pos autos i hik, Array.getElem_push, dif_pos hik]
        rw [e]
        have hle : 2 * M * i + M + M ≤ j := by
          have := Nat.mul_le_mul_left (2 * M) (show i + 1 ≤ autos.size by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        obtain ⟨r1, r2⟩ := hr i hik
        refine ⟨setRep_congrM (fun w hw => ?_) r1, setRep_congrM (fun w hw => ?_) r2⟩
        · show ww (2 * M * i + w) = ww' (2 * M * i + w)
          simp only [ww', if_pos (show 2 * M * i + w < j by omega)]
        · show ww (2 * M * i + M + w) = ww' (2 * M * i + M + w)
          simp only [ww', if_pos (show 2 * M * i + M + w < j by omega)]
      · have hi' : i = autos.size := by omega
        subst hi'
        have e : (autos.push p)[autos.size]! = p := by
          simp only [getElem!_pos (autos.push p) autos.size (by simp only [Array.size_push]; omega),
            Array.getElem_push_eq]
        rw [e, hj]
        refine ⟨setRep_congrM (fun w hw => ?_) h1', setRep_congrM (fun w hw => ?_) h2'⟩
        · show wf' w = ww' (j + w)
          simp only [ww', if_neg (show ¬ j + w < j by omega), if_pos (show j + w < j + M by omega),
            show j + w - j = w by omega]
        · show wm' w = ww' (j + M + w)
          simp only [ww', if_neg (show ¬ j + M + w < j by omega),
            if_neg (show ¬ j + M + w < j + M by omega), if_pos (show j + M + w < j + M + M by omega),
            show j + M + w - j - M = w by omega]
    · unfold ArrCap
      rw [hN, split]
      rw [CellsAt.congr (vs := words ww') (ws := words ww) (n := j) (fun i hi => by
          simp only [words, ww', if_pos hi]),
        CellsAt.congr (vs := fun x => words ww' (j + x)) (ws := words wf') (n := M) (fun i hi => by
          simp only [words, ww', if_neg (show ¬ j + i < j by omega),
            if_pos (show j + i < j + M by omega), show j + i - j = i by omega]),
        CellsAt.congr (vs := fun x => words ww' (j + M + x)) (ws := words wm') (n := M) (fun i hi => by
          simp only [words, ww', if_neg (show ¬ j + M + i < j by omega),
            if_neg (show ¬ j + M + i < j + M by omega), if_pos (show j + M + i < j + M + M by omega),
            show j + M + i - j - M = i by omega]),
        CellsAt.congr (vs := fun x => words ww' (j + M + M + x))
          (ws := words fun w => ww (j + M + M + w)) (n := r) (fun i hi => by
          simp only [words, ww', if_neg (show ¬ j + M + M + i < j by omega),
            if_neg (show ¬ j + M + M + i < j + M by omega),
            if_neg (show ¬ j + M + M + i < j + M + M by omega)])]
      exact hA

end Track4.Sp.Search.Othernode

