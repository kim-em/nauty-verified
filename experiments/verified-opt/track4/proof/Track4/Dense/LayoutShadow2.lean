import Track4.Dense.LayoutShadow

/-!
# Shadow transfer to a run of consecutive pieces

`eventually_window_shadow`: like `eventually_chunk_shadow`, but for a window `pd` of a program
whose executable is a list of sized directives `DX ++ (pd ++ DY)` placed at `s` (as `sparseProg`
is, by `sparseImage_exe`). The window may span several pieces; it sits at
`s + (sizes of DX)`. A run of a shadow `qd` of `pd`, placed there, is a run of the program.
-/

namespace Track4.Dense
open Kraken (Layout WellFormedLayout)

theorem fst_of_placed {Q : Program} [l : Layout Q] {s : Int64} {D : List (Directive × Nat)}
    (h : Q.toExecutable = placedExe s D) : D.map Prod.fst = Q := by
  have h1 := congrArg (fun e : Executable => e.program.map (·.directive)) h
  simp only [Kraken.Layout.apply, List.map_map] at h1
  refine (List.ext_getElem ?_ fun i h2 h3 => ?_)
  · have := congrArg List.length h1
    simpa using this.symm
  · have := congrArg (fun L => L[i]?) h1
    simp only [List.getElem?_map, List.getElem?_mapIdx] at this
    rw [List.getElem?_eq_getElem h3, List.getElem?_eq_getElem (by simpa using h2)] at this
    simp only [Option.map_some] at this
    simpa using (Option.some.inj this).symm

theorem size_of_placed {Q : Program} [l : Layout Q] {s : Int64} {D : List (Directive × Nat)}
    (h : Q.toExecutable = placedExe s D) (i : Nat) (hi : i < D.length) :
    l.size i = D[i].2 := by
  have hl : Q.length = D.length := by
    have := congrArg (fun e : Executable => e.program.length) h
    simpa [Kraken.Layout.apply] using this
  have := congrArg (fun e : Executable => e.program[i]?) h
  simp only [Kraken.Layout.apply, List.getElem?_map, List.getElem?_mapIdx] at this
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at this
  simp only [Option.map_some] at this
  have := congrArg Kraken.Sized.size (Option.some.inj this)
  simpa using this

/-- **Shadow transfer to a window**: a run of `qd` placed at `s + (sizes of DX)` is a run of `Q`,
when `Q` is `DX ++ (pd ++ DY)` placed at `s` and `qd`, `pd` correspond by `shadowWalk` and
`labelsAgree`. -/
theorem eventually_window_shadow {Q : Program} [l : WellFormedLayout Q] {s : Int64}
    {DX pd DY : List (Directive × Nat)} (hQ : Q.toExecutable = placedExe s (DX ++ (pd ++ DY)))
    (qd : List (Directive × Nat)) (hqok : qd.all SizeOk = true)
    (hqsz : (qd.map Prod.snd).sum < 2 ^ 64)
    (hqnd : (Kraken.Program.labels (qd.map Prod.fst)).Nodup)
    (hw : shadowWalk qd pd = true) (hl : labelsAgree qd pd = true)
    {post : MachineState → Prop} {init : MachineState}
    (hev : Eventually (step1 (placedExe (s + Int64.ofNat (DX.map Prod.snd).sum) qd)) post init) :
    Eventually (step1 Q.toExecutable) post init := by
  have hfst := fst_of_placed hQ
  have hsz := size_of_placed hQ
  have hst : l.start = s := congrArg Kraken.Executable.startAddr hQ
  simp only [List.map_append] at hfst
  subst hfst
  let lBY := @WellFormedLayout.drop _ _ (DX.map Prod.fst) _ l
  let LB := @WellFormedLayout.take _ _ (pd.map Prod.fst) (DY.map Prod.fst) lBY
  have he : @Embeds (pd.map Prod.fst) LB.toLayout _ l.toLayout :=
    @Embeds.trans _ _ _ LB.toLayout lBY.toLayout l.toLayout
      (@Embeds.take _ _ lBY) (@Embeds.drop _ _ l)
  have hX : ((DX.map Prod.fst).mapIdx fun i _ => l.size i) = DX.map Prod.snd := by
    refine List.ext_getElem (by simp) fun i h1 _ => ?_
    simp only [List.length_mapIdx, List.length_map] at h1
    rw [List.getElem_mapIdx, hsz i (by simp; omega)]
    simp [List.getElem_append_left h1]
  have hp : @Kraken.Program.toExecutable _ _ (pd.map Prod.fst) LB.toLayout =
      placedExe (s + Int64.ofNat (DX.map Prod.snd).sum) pd := by
    refine exe_eq_placed ?_ ?_
    · show l.start + Int64.ofNat ((DX.map Prod.fst).mapIdx fun i _ => l.size i).sum = _
      rw [hst, hX]
    · refine List.ext_getElem (by simp [Kraken.Layout.apply]) fun j h1 _ => ?_
      simp only [Kraken.Layout.apply, List.length_map, List.length_mapIdx] at h1
      simp only [Kraken.Layout.apply, List.getElem_map, List.getElem_mapIdx]
      have e1 : LB.toLayout.size j = lBY.toLayout.size j :=
        @Kraken.Layout.size_take _ _ (pd.map Prod.fst) (DY.map Prod.fst) lBY.toLayout j
          (by simpa using h1)
      have e2 : lBY.toLayout.size j = l.toLayout.size (j + (DX.map Prod.fst).length) :=
        @Kraken.Layout.size_drop _ _ (DX.map Prod.fst) _ l.toLayout j
      rw [e1, e2, hsz _ (by simp; omega)]
      simp only [List.length_map]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp [Nat.add_sub_cancel]
  exact @eventually_shadow (qd.map Prod.fst) (pd.map Prod.fst) _ (sizedWF _ qd hqok hqsz hqnd)
    LB l.toLayout he _ qd pd (sizedWF_apply _ qd hqok hqsz hqnd) hp hw hl post init
    (Eq.mpr (congrArg (fun e => Eventually (step1 e) post init)
      (sizedWF_apply _ qd hqok hqsz hqnd)) hev)

end Track4.Dense
