import Track4.Fn.T3Targetcell.Segs

/-!
# `t3_targetcell`'s fast path from its segments (Tier A)

`seg_fast_of`: `SegFast` from the segment statements of `Segs.lean` (proved by the block agents)
and one pure fact about the model's S loop, `StartsOk` (for the pure side, TM): the starts it
collects are those of nonsingleton cells, so there are at most `n / 2` of them. The I loop's
effect is `init_spec` (proved here).
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

/-- **The S loop's output** (pure; to be proved from `Model.starts`): from `i = nnt = 0`, the
`nnt` starts in `workperm[0 .. nnt-1]` are starts of nonsingleton cells and `2 nnt ≤ n`. -/
def StartsOk : Prop :=
  ∀ (P : TP) (wp wp' : Nat → Int) (nnt : Nat), Fx P →
    starts P.par P.n 0 0 wp = some (nnt, wp') →
    2 * nnt ≤ P.n ∧ ∀ v < nnt, 0 ≤ wp' v ∧ wp' v + 1 < P.n ∧ P.ptn (wp' v).toNat > P.level

/-- The I loop: the starts are unchanged, the first vertices cached, the counts zeroed. -/
theorem init_spec (Q : Par) (nnt : Nat) : ∀ (k i : Nat) (s : St), nnt - i ≤ k →
    (init Q nnt k i s).ws = s.ws ∧
    (∀ v < nnt, (init Q nnt k i s).workperm v = s.workperm v) ∧
    (∀ v, i ≤ v → v < nnt → (init Q nnt k i s).workperm (nnt + v) = Q.lab (s.workperm v).toNat) ∧
    (∀ v < i, (init Q nnt k i s).workperm (nnt + v) = s.workperm (nnt + v)) ∧
    (∀ v, i ≤ v → v < nnt → (init Q nnt k i s).bucket v = 0) ∧
    (∀ v < i, (init Q nnt k i s).bucket v = s.bucket v)
  | 0, i, s, hk => by
    rw [show init Q nnt 0 i s = s by simp [init]]
    exact ⟨rfl, fun _ _ => rfl, fun v h1 h2 => by omega, fun _ _ => rfl, fun v h1 h2 => by omega,
      fun _ _ => rfl⟩
  | k + 1, i, s, hk => by
    by_cases hi : i < nnt
    · rw [show init Q nnt (k + 1) i s = init Q nnt k (i + 1)
          { s with bucket := upd s.bucket i 0,
                   workperm := upd s.workperm (nnt + i) (Q.lab (s.workperm i).toNat) } by
          simp [init, hi]]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := init_spec Q nnt k (i + 1)
        { s with bucket := upd s.bucket i 0,
                 workperm := upd s.workperm (nnt + i) (Q.lab (s.workperm i).toNat) } (by omega)
      refine ⟨h1, fun v hv => ?_, fun v hv1 hv2 => ?_, fun v hv => ?_, fun v hv1 hv2 => ?_,
        fun v hv => ?_⟩
      · rw [h2 v hv]; simp only [upd]; rw [if_neg (show ¬ _ by omega)]
      · by_cases he : v = i
        · subst he; rw [h4 v (by omega)]; simp [upd]
        · rw [h3 v (by omega) hv2]; simp only [upd]; rw [if_neg (show ¬ _ by omega)]
      · rw [h4 v (by omega)]; simp only [upd]; rw [if_neg (show ¬ _ by omega)]
      · by_cases he : v = i
        · subst he; rw [h6 v (by omega)]; simp [upd]
        · rw [h5 v (by omega) hv2]
      · rw [h6 v (by omega)]; simp only [upd]; rw [if_neg (show ¬ _ by omega)]
    · rw [show init Q nnt (k + 1) i s = s by simp [init, hi]]
      exact ⟨rfl, fun _ _ => rfl, fun v h1 h2 => by omega, fun _ _ => rfl, fun v h1 h2 => by omega,
        fun _ _ => rfl⟩

section
variable [WellFormedLayout t3tcProg]

/-- **`SegFast` from the segments.** -/
theorem seg_fast_of (hst : StartsOk) (hH : SegH) (hHno : SegHno) (hF : SegF) (hPro : SegPro)
    (hS : SegS) (hSdone : SegSdone) (hI : SegI) (hR : SegR) (hA : SegA) (hRet : SegRet) :
    SegFast := by
  intro t P s fr d res s' hfx hat hmap hrun
  refine eventually_trans _ _ _ _ (hH t P s fr d hfx hat hmap) ?_
  rintro ⟨d1, pc1⟩ (⟨hok, hdone⟩ | ⟨hok, hpc, hat1, hmap1⟩)
  · have : res = P.hint.toNat := by
      simp only [run, hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
      exact hrun.1.symm
    subst this; exact .done _ hdone
  obtain rfl : pc1 = tA kHno := hpc
  refine eventually_trans _ _ _ _ (hHno t P s fr d1 hfx hat1 hmap1) ?_
  rintro ⟨d2, pc2⟩ (⟨hlt, hpc, hat2, hmap2, hr9⟩ | ⟨hle, hpc, hat2, hmap2⟩)
  · obtain rfl : pc2 = tA kF := hpc
    have hgt : P.par.level > P.par.tcLevel := by simp only [TP.par_level, TP.par_tcLevel]; omega
    have : res = (if first P.par P.n 0 = P.n then 0 else first P.par P.n 0) := by
      simp only [run, hok, hgt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, TP.par_n] at hrun
      exact hrun.1.symm
    subst this
    exact hF t P s fr d2 P.n 0 hfx hat2 hmap2 (by rw [hr9]) (Nat.zero_le _) (by omega)
  obtain rfl : pc2 = tA kSentry := hpc
  have hngt : ¬ P.par.level > P.par.tcLevel := by
    simp only [TP.par_level, TP.par_tcLevel]; omega
  simp only [run, hok, hngt, ↓reduceIte] at hrun
  rcases hsts : starts P.par P.par.n 0 0 s.workperm with _ | ⟨nnt, wp⟩
  · rw [hsts] at hrun; exact absurd hrun (by simp)
  rw [hsts] at hrun
  have hsts' : starts P.par P.n 0 0 s.workperm = some (nnt, wp) := hsts
  obtain ⟨h2n, hwp⟩ := hst P s.workperm wp nnt hfx hsts'
  refine eventually_trans _ _ _ _ (hPro t P s fr d2 hfx hat2 hmap2) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc, fr3, hat3, hmap3⟩
  obtain rfl : pc3 = tA kS := hpc
  refine eventually_trans _ _ _ _
    (hS t P s fr3 d3 P.n 0 0 nnt wp hfx hat3 hmap3 (Nat.zero_le _) (Nat.le_refl _) hsts') ?_
  rintro ⟨d4, pc4⟩ ⟨hpc, hat4, i4, hmap4⟩
  obtain rfl : pc4 = tA kSdone := hpc
  refine eventually_trans _ _ _ _ (hSdone t P _ fr3 d4 i4 nnt hfx hat4 hmap4) ?_
  rintro ⟨d5, pc5⟩ (⟨h0, hpc, hat5, hrax⟩ | ⟨h0, hpc, fr5, hat5, hfn, hmap5⟩)
  · obtain rfl : pc5 = tA kRet := hpc
    have : res = P.n := by
      simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, TP.par_n] at hrun
      exact hrun.1.symm
    subst this
    exact hRet t P _ fr3 d5 P.n hat5 (by rw [hrax]; exact Track3.Refine.setWidth32_ofNat _)
  obtain rfl : pc5 = tA kI := hpc
  simp only [h0, ↓reduceIte] at hrun
  generalize hs1 : init P.par nnt nnt 0 { s with workperm := wp } = s1 at hrun
  rcases hrs : rows P.par nnt nnt 1 s1 with _ | s2
  · rw [hrs] at hrun; exact absurd hrun (by simp)
  rw [hrs] at hrun
  have hres : res = (s2.workperm (argmax s2.bucket nnt nnt 1 0 (s2.bucket 0))).toNat := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun; exact hrun.1.symm
  subst hres
  refine eventually_trans _ _ _ _
    (hI t P { s with workperm := wp } fr5 d5 nnt 0 nnt hfx hat5 hfn hmap5 (Nat.zero_le _) h2n
      (fun v hv => ⟨(hwp v hv).1, show wp v < (P.n : Int) by have := (hwp v hv).2.1; omega⟩) (by omega)) ?_
  rintro ⟨d6, pc6⟩ ⟨hpc, hat6, hmap6⟩
  rw [hs1] at hat6
  obtain rfl : pc6 = tA kR := hpc
  obtain ⟨-, i2, i3, -, i5, -⟩ := init_spec P.par nnt nnt 0 { s with workperm := wp } (by omega)
  have hinv : RInv P nnt 1 s1 := by
    refine ⟨by omega, h2n, Nat.le_refl _, by omega, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rw [← hs1, i2 v hv]; exact hwp v hv
    · rw [← hs1, i3 v (Nat.zero_le _) hv, i2 v hv]; rfl
    · rw [← hs1, i5 v (Nat.zero_le _) hv]; omega
  refine eventually_trans _ _ _ _
    (hR t P s1 s2 fr5 d6 nnt 1 nnt hfx hat6 hfn hmap6 hinv (by omega) hrs) ?_
  rintro ⟨d7, pc7⟩ ⟨hpc, hat7, hinv7, hmap7⟩
  obtain rfl : pc7 = tA kA0 := hpc
  refine eventually_trans _ _ _ _ (hA t P s2 fr5 d7 nnt hfx hat7 hfn hmap7 hinv7) ?_
  rintro ⟨d8, pc8⟩ ⟨hpc, hat8, hrax8⟩
  obtain rfl : pc8 = tA kRet := hpc
  exact hRet t P s2 fr5 d8 _ hat8 hrax8

end

end Track3.Targetcell
