import Track4.Fn.T3Targetcell.TcsStep

/-!
# D15-TS: `t3_tcs`'s run (`ts_run`), against `starts`

From `.Ls_4` (`sA 0`) at `i ≤ n`, `nnt ≤ i`, with `starts P.par k i nnt wp = some (nnt', wp')`:
`t3_tcs` leaves by its `jmp .Ltc_S_done` (`sA 38 + -6572`) with `workperm = wp'`, `rbp = nnt'`
and `nnt' ≤ n` (`TsPost`), the post of the old `SegS'`.

Bounds. The four-per-pass loop reads `ptn[i .. i+4)` only after its head checked `i + 4 ≤ n`
(`ts_cmp`); every `i += 4` (`ts_next4`) and every cell end (`ts_back0`) goes back to that head.
The in-cell scan `.Ls_scan` (`ts_scan`) has no index bound: it reads `ptn[j+1]` after
`ptn[j] > level` with `j < n`, and `j + 1 < n` follows from the sentinel `Fx.ptnLast`
(`ptn[n-1] ≤ level`), the fact the old `.Ltc_Sscan` proof (`SegSscan.ss_loop`) uses.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

/-! ## `starts`, one step -/

theorem starts_end' (P : TP) (k i nnt nnt' : Nat) (wp wp' : Nat → Int) (hi : P.n ≤ i)
    (h : starts P.par k i nnt wp = some (nnt', wp')) : nnt' = nnt ∧ wp' = wp := by
  cases k with
  | zero =>
    rw [starts, if_neg (by simp; omega)] at h; cases h; exact ⟨rfl, rfl⟩
  | succ k =>
    rw [starts, if_neg (by simp; omega)] at h; cases h; exact ⟨rfl, rfl⟩

theorem starts_sing (P : TP) (k i nnt : Nat) (wp : Nat → Int) {r : Nat × (Nat → Int)}
    (hi : i < P.n) (hp : P.ptn i ≤ P.level) (h : starts P.par k i nnt wp = some r) :
    ∃ k', k = k' + 1 ∧ starts P.par k' (i + 1) nnt wp = some r := by
  cases k with
  | zero => rw [starts, if_pos (by simp; omega)] at h; cases h
  | succ k =>
    rw [starts, if_pos (by simp; omega), if_neg (by simp; omega)] at h
    exact ⟨k, rfl, h⟩

theorem starts_cell (P : TP) (k i nnt : Nat) (wp : Nat → Int) {r : Nat × (Nat → Int)}
    (hi : i < P.n) (hp : (P.level : Int) < P.ptn i) (h : starts P.par k i nnt wp = some r) :
    ∃ k' j, k = k' + 1 ∧ cellEnd P.par (P.n - (i + 1)) (i + 1) = some j ∧
      starts P.par k' (j + 1) (nnt + 1) (upd wp nnt (i : Int)) = some r := by
  cases k with
  | zero => rw [starts, if_pos (by simp; omega)] at h; cases h
  | succ k =>
    rw [starts, if_pos (by simp; omega), if_pos (show P.par.ptn i > P.par.level from hp)] at h
    have hce : cellEnd P.par (P.n - i) i = cellEnd P.par (P.n - (i + 1)) (i + 1) := by
      rw [show P.n - i = (P.n - (i + 1)) + 1 by omega, cellEnd,
        if_pos (show P.par.ptn i > P.par.level from hp)]
    rw [show P.par.n = P.n from rfl, hce] at h
    cases hc : cellEnd P.par (P.n - (i + 1)) (i + 1) with
    | none => rw [hc] at h; cases h
    | some j => rw [hc] at h; exact ⟨k, j, rfl, rfl, h⟩

variable [WellFormedLayout t3tcsProg]

/-! ## The in-cell scan -/

/-- `.Ls_scan` (23) at `j < n` with `level < ptn[j]` (`rax`): `++j` while `ptn[j] > level`, then
`++j` and back to `.Ls_4`, with `rax = j' + 1` (`j'` the cell's end, `cellEnd`'s result). The
read of `ptn[j + 1]` is in bounds by the sentinel `Fx.ptnLast`. -/
theorem ts_scan (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hP : Fx P) (nnt : Nat) :
    ∀ (q j j' : Nat) (d : MachineData), At t P s fr d → MapS P j nnt d → j < P.n →
      (P.level : Int) < P.ptn j → cellEnd P.par q (j + 1) = some j' →
      Eventually (step1 t3tcsProg.toExecutable) (fun st => st.pc = sA 0 ∧ j < j' ∧ j' < P.n ∧
        TKeep d st.data ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 (j' + 1))
        ⟨d, sA 23⟩ := by
  have hlast := hP.ptnLast
  intro q
  induction q with
  | zero =>
    intro j j' d ha hm hj hp hc
    have hj1 : j + 1 < P.n := by
      rcases Nat.lt_or_ge (j + 1) P.n with h | h
      · exact h
      · exfalso; rw [show j = P.n - 1 by omega] at hp; omega
    refine eventually_trans _ _ _ _ (ts_inc24 d j hm.rax) ?_
    rintro ⟨d1, pc1⟩ ⟨hk1, hr1, hpc⟩
    obtain rfl : pc1 = sA 25 := hpc
    refine eventually_trans _ _ _ _ (ts_t25 t P s fr d1 (j + 1) nnt hP (hk1.at ha)
      (hk1.mapS hm (by rw [hr1])) hj1) ?_
    rintro ⟨d2, pc2⟩ ⟨hk2, hr2, (⟨hp1, hpc⟩ | ⟨hp1, hpc⟩)⟩
    · rw [cellEnd, if_pos (show P.par.ptn (j + 1) > P.par.level from hp1)] at hc; cases hc
    obtain rfl : pc2 = sA 27 := hpc
    rw [cellEnd, if_neg (show ¬ P.par.ptn (j + 1) > P.par.level by
      simp only [TP.par_ptn, TP.par_level]; omega)] at hc
    cases hc
    refine eventually_trans _ _ _ _ (ts_inc27 d2 (j + 1) (by rw [hr2, hr1])) ?_
    rintro ⟨d3, pc3⟩ ⟨hk3, hr3, hpc⟩
    obtain rfl : pc3 = sA 28 := hpc
    refine eventually_weaken _ _ _ _ ?_ (ts_back0 d3)
    rintro st ⟨h1, h2⟩
    exact ⟨h2, by omega, hj1, h1 ▸ (hk1.trans hk2).trans hk3, by rw [h1, hr3]⟩
  | succ q ih =>
    intro j j' d ha hm hj hp hc
    have hj1 : j + 1 < P.n := by
      rcases Nat.lt_or_ge (j + 1) P.n with h | h
      · exact h
      · exfalso; rw [show j = P.n - 1 by omega] at hp; omega
    refine eventually_trans _ _ _ _ (ts_inc24 d j hm.rax) ?_
    rintro ⟨d1, pc1⟩ ⟨hk1, hr1, hpc⟩
    obtain rfl : pc1 = sA 25 := hpc
    refine eventually_trans _ _ _ _ (ts_t25 t P s fr d1 (j + 1) nnt hP (hk1.at ha)
      (hk1.mapS hm (by rw [hr1])) hj1) ?_
    rintro ⟨d2, pc2⟩ ⟨hk2, hr2, (⟨hp1, hpc⟩ | ⟨hp1, hpc⟩)⟩
    · obtain rfl : pc2 = sA 23 := hpc
      rw [cellEnd, if_pos (show P.par.ptn (j + 1) > P.par.level from hp1)] at hc
      have hk12 := hk1.trans hk2
      refine eventually_weaken _ _ _ _ ?_ (ih (j + 1) j' d2 (hk12.at ha)
        (hk12.mapS hm (by rw [hr2, hr1])) hj1 hp1 hc)
      rintro st ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, by omega, h3, hk12.trans h4, h5⟩
    obtain rfl : pc2 = sA 27 := hpc
    rw [cellEnd, if_neg (show ¬ P.par.ptn (j + 1) > P.par.level by
      simp only [TP.par_ptn, TP.par_level]; omega)] at hc
    cases hc
    refine eventually_trans _ _ _ _ (ts_inc27 d2 (j + 1) (by rw [hr2, hr1])) ?_
    rintro ⟨d3, pc3⟩ ⟨hk3, hr3, hpc⟩
    obtain rfl : pc3 = sA 28 := hpc
    refine eventually_weaken _ _ _ _ ?_ (ts_back0 d3)
    rintro st ⟨h1, h2⟩
    exact ⟨h2, by omega, hj1, h1 ▸ (hk1.trans hk2).trans hk3, by rw [h1, hr3]⟩

/-! ## The loop -/

/-- The exit of `t3_tcs` with the result `(nnt', wp')` of `starts` (`SegS'`'s post). -/
def TsPost (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (nnt' : Nat) (wp' : Nat → Int)
    (st : MachineState) : Prop :=
  st.pc = sA 38 + -6572 ∧ At t P { s with workperm := wp' } fr st.data ∧
    ∃ i', MapS P i' nnt' st.data ∧ nnt' ≤ P.n

/-- The three entry points: `.Ls_1` (29), `.Ls_4` (0), `.Ls_n0` (20, at a cell start), by strong
induction on `starts`'s fuel. -/
theorem ts_loop (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hP : Fx P) (nnt' : Nat)
    (wp' : Nat → Int) : ∀ (k i nnt : Nat) (wp : Nat → Int) (d : MachineData),
      At t P { s with workperm := wp } fr d → MapS P i nnt d → i ≤ P.n → nnt ≤ i →
      starts P.par k i nnt wp = some (nnt', wp') →
      Eventually (step1 t3tcsProg.toExecutable) (TsPost t P s fr nnt' wp') ⟨d, sA 29⟩ ∧
      Eventually (step1 t3tcsProg.toExecutable) (TsPost t P s fr nnt' wp') ⟨d, sA 0⟩ ∧
      (i < P.n → (P.level : Int) < P.ptn i →
        Eventually (step1 t3tcsProg.toExecutable) (TsPost t P s fr nnt' wp') ⟨d, sA 20⟩) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  have hn := hP.nlt
  -- `.Ls_n0`: a cell starts at `i`
  have hC : ∀ (i nnt : Nat) (wp : Nat → Int) (d : MachineData),
      At t P { s with workperm := wp } fr d → MapS P i nnt d → nnt ≤ i →
      starts P.par k i nnt wp = some (nnt', wp') → i < P.n → (P.level : Int) < P.ptn i →
      Eventually (step1 t3tcsProg.toExecutable) (TsPost t P s fr nnt' wp') ⟨d, sA 20⟩ := by
    intro i nnt wp d ha hm hnn hs hi hp
    obtain ⟨k', j, rfl, hce, hs'⟩ := starts_cell P k i nnt wp hi hp hs
    refine eventually_trans _ _ _ _ (ts_store t P _ fr d i nnt hP ha hm hi hnn) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc, ha1, hm1⟩
    obtain rfl : pc1 = sA 23 := hpc
    refine eventually_trans _ _ _ _ (ts_scan t P _ fr hP (nnt + 1) _ i j d1 ha1 hm1 hi hp hce) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc, hij, hjn, hk2, hax2⟩
    obtain rfl : pc2 = sA 0 := hpc
    exact (ih k' (by omega) (j + 1) (nnt + 1) (upd wp nnt (i : Int)) d2 (hk2.at ha1)
      (hk2.mapS hm1 hax2) (by omega) (by omega) hs').2.1
  -- `.Ls_1`
  have hB : ∀ (i nnt : Nat) (wp : Nat → Int) (d : MachineData),
      At t P { s with workperm := wp } fr d → MapS P i nnt d → i ≤ P.n → nnt ≤ i →
      starts P.par k i nnt wp = some (nnt', wp') →
      Eventually (step1 t3tcsProg.toExecutable) (TsPost t P s fr nnt' wp') ⟨d, sA 29⟩ := by
    intro i nnt wp d ha hm hi hnn hs
    refine eventually_trans _ _ _ _ (ts_ge P d i nnt hP hm hi) ?_
    rintro ⟨d1, pc1⟩ ⟨hk1, hr1, (⟨hge, hpc⟩ | ⟨hlt, hpc⟩)⟩
    · obtain rfl : pc1 = sA 36 := hpc
      obtain ⟨rfl, rfl⟩ := starts_end' P k i nnt nnt' wp wp' hge hs
      refine eventually_weaken _ _ _ _ ?_ (ts_done d1)
      rintro st ⟨h1, h2⟩
      exact ⟨h2, h1 ▸ hk1.at ha, i, h1 ▸ hk1.mapS hm (by rw [hr1]; exact hm.rax), by omega⟩
    obtain rfl : pc1 = sA 32 := hpc
    have hm1 : MapS P i nnt d1 := hk1.mapS hm (by rw [hr1]; exact hm.rax)
    refine eventually_trans _ _ _ _ (ts_t32 t P _ fr d1 i nnt hP (hk1.at ha) hm1 hlt) ?_
    rintro ⟨d2, pc2⟩ ⟨hk2, hr2, (⟨hp, hpc⟩ | ⟨hp, hpc⟩)⟩
    · obtain rfl : pc2 = sA 20 := hpc
      have hk12 := hk1.trans hk2
      exact hC i nnt wp d2 (hk12.at ha) (hk12.mapS hm (by rw [hr2, hr1]; exact hm.rax)) hnn hs hlt hp
    obtain rfl : pc2 = sA 34 := hpc
    obtain ⟨k', rfl, hs'⟩ := starts_sing P k i nnt wp hlt hp hs
    refine eventually_trans _ _ _ _ (ts_inc34 d2 i (by rw [hr2, hr1]; exact hm.rax)) ?_
    rintro ⟨d3, pc3⟩ ⟨hk3, hr3, hpc⟩
    obtain rfl : pc3 = sA 35 := hpc
    refine eventually_trans _ _ _ _ (ts_back1 d3) ?_
    rintro ⟨d4, pc4⟩ ⟨hd4, hpc⟩
    obtain rfl : pc4 = sA 29 := hpc
    subst hd4
    have hk13 := (hk1.trans hk2).trans hk3
    exact (ih k' (by omega) (i + 1) nnt wp d4 (hk13.at ha) (hk13.mapS hm (by rw [hr3]))
      (by omega) (by omega) hs').1
  intro i nnt wp d ha hm hi hnn hs
  refine ⟨hB i nnt wp d ha hm hi hnn hs, ?_, fun hi hp => hC i nnt wp d ha hm hnn hs hi hp⟩
  -- `.Ls_4`
  refine ts_lea d i hm.rax (Track3.Refine.THide.mk fun d1 hk1 hr1 hdx1 => ?_)
  have hm1 : MapS P i nnt d1 := hk1.mapS hm (by rw [hr1]; exact hm.rax)
  refine eventually_trans _ _ _ _ (ts_cmp P d1 i nnt hP hm1 hi hdx1) ?_
  rintro ⟨d2, pc2⟩ ⟨hk2, hr2, (⟨hlt, hpc⟩ | ⟨hle, hpc⟩)⟩
  · obtain rfl : pc2 = sA 29 := hpc
    have hk12 := hk1.trans hk2
    exact hB i nnt wp d2 (hk12.at ha) (hk12.mapS hm (by rw [hr2]; exact hm1.rax)) hi hnn hs
  obtain rfl : pc2 = sA 4 := hpc
  have hk12 := hk1.trans hk2
  have hm2 : MapS P i nnt d2 := hk12.mapS hm (by rw [hr2]; exact hm1.rax)
  refine eventually_trans _ _ _ _ (ts_t4 t P _ fr d2 i nnt hP (hk12.at ha) hm2 (by omega)) ?_
  rintro ⟨d3, pc3⟩ ⟨hk3, hr3, (⟨hp0, hpc⟩ | ⟨hp0, hpc⟩)⟩
  · obtain rfl : pc3 = sA 20 := hpc
    have hk13 := hk12.trans hk3
    exact hC i nnt wp d3 (hk13.at ha) (hk13.mapS hm (by rw [hr3]; exact hm2.rax)) hnn hs
      (by omega) hp0
  obtain rfl : pc3 = sA 6 := hpc
  obtain ⟨k1, rfl, hs1⟩ := starts_sing P k i nnt wp (by omega) hp0 hs
  have hk13 := hk12.trans hk3
  have hm3 : MapS P i nnt d3 := hk13.mapS hm (by rw [hr3]; exact hm2.rax)
  refine eventually_trans _ _ _ _ (ts_t6 t P _ fr d3 i nnt hP (hk13.at ha) hm3 (by omega)) ?_
  rintro ⟨d4, pc4⟩ ⟨hk4, hr4, (⟨hp1, hpc⟩ | ⟨hp1, hpc⟩)⟩
  · obtain rfl : pc4 = sA 18 := hpc
    refine eventually_trans _ _ _ _ (ts_inc19 d4 i (by rw [hr4]; exact hm3.rax)) ?_
    rintro ⟨d5, pc5⟩ ⟨hk5, hr5, hpc⟩
    obtain rfl : pc5 = sA 20 := hpc
    have hk := (hk13.trans hk4).trans hk5
    exact (ih k1 (by omega) (i + 1) nnt wp d5 (hk.at ha) (hk.mapS hm (by rw [hr5])) (by omega)
      (by omega) hs1).2.2 (by omega) hp1
  obtain rfl : pc4 = sA 8 := hpc
  obtain ⟨k2, rfl, hs2⟩ := starts_sing P k1 (i + 1) nnt wp (by omega) hp1 hs1
  have hk14 := hk13.trans hk4
  have hm4 : MapS P i nnt d4 := hk14.mapS hm (by rw [hr4]; exact hm3.rax)
  refine eventually_trans _ _ _ _ (ts_t8 t P _ fr d4 i nnt hP (hk14.at ha) hm4 (by omega)) ?_
  rintro ⟨d5, pc5⟩ ⟨hk5, hr5, (⟨hp2, hpc⟩ | ⟨hp2, hpc⟩)⟩
  · obtain rfl : pc5 = sA 16 := hpc
    refine eventually_trans _ _ _ _ (ts_inc17 d5 i (by rw [hr5]; exact hm4.rax)) ?_
    rintro ⟨d6, pc6⟩ ⟨hk6, hr6, hpc⟩
    obtain rfl : pc6 = sA 18 := hpc
    refine eventually_trans _ _ _ _ (ts_inc19 d6 (i + 1) (by rw [hr6])) ?_
    rintro ⟨d7, pc7⟩ ⟨hk7, hr7, hpc⟩
    obtain rfl : pc7 = sA 20 := hpc
    have hk := ((hk14.trans hk5).trans hk6).trans hk7
    exact (ih k2 (by omega) (i + 1 + 1) nnt wp d7 (hk.at ha) (hk.mapS hm (by rw [hr7]))
      (by omega) (by omega) hs2).2.2 (by omega) hp2
  obtain rfl : pc5 = sA 10 := hpc
  obtain ⟨k3, rfl, hs3⟩ := starts_sing P k2 (i + 1 + 1) nnt wp (by omega) hp2 hs2
  have hk15 := hk14.trans hk5
  have hm5 : MapS P i nnt d5 := hk15.mapS hm (by rw [hr5]; exact hm4.rax)
  refine eventually_trans _ _ _ _ (ts_t10 t P _ fr d5 i nnt hP (hk15.at ha) hm5 (by omega)) ?_
  rintro ⟨d6, pc6⟩ ⟨hk6, hr6, (⟨hp3, hpc⟩ | ⟨hp3, hpc⟩)⟩
  · obtain rfl : pc6 = sA 14 := hpc
    refine eventually_trans _ _ _ _ (ts_inc15 d6 i (by rw [hr6]; exact hm5.rax)) ?_
    rintro ⟨d7, pc7⟩ ⟨hk7, hr7, hpc⟩
    obtain rfl : pc7 = sA 16 := hpc
    refine eventually_trans _ _ _ _ (ts_inc17 d7 (i + 1) (by rw [hr7])) ?_
    rintro ⟨d8, pc8⟩ ⟨hk8, hr8, hpc⟩
    obtain rfl : pc8 = sA 18 := hpc
    refine eventually_trans _ _ _ _ (ts_inc19 d8 (i + 1 + 1) (by rw [hr8])) ?_
    rintro ⟨d9, pc9⟩ ⟨hk9, hr9, hpc⟩
    obtain rfl : pc9 = sA 20 := hpc
    have hk := (((hk15.trans hk6).trans hk7).trans hk8).trans hk9
    exact (ih k3 (by omega) (i + 1 + 1 + 1) nnt wp d9 (hk.at ha) (hk.mapS hm (by rw [hr9]))
      (by omega) (by omega) hs3).2.2 (by omega) hp3
  obtain rfl : pc6 = sA 12 := hpc
  obtain ⟨k4, rfl, hs4⟩ := starts_sing P k3 (i + 1 + 1 + 1) nnt wp (by omega) hp3 hs3
  have hk16 := hk15.trans hk6
  refine eventually_trans _ _ _ _ (ts_next4 d6) ?_
  rintro ⟨d7, pc7⟩ ⟨hk7, hr7, hpc⟩
  obtain rfl : pc7 = sA 0 := hpc
  have hk := hk16.trans hk7
  have hax7 : d7.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1 + 1 + 1 + 1) := by
    rw [hr7]; show d6.regs.rdx.toBitVec = _; rw [hr6, hr5, hr4, hr3, hr2]; exact hdx1
  exact (ih k4 (by omega) (i + 1 + 1 + 1 + 1) nnt wp d7 (hk.at ha) (hk.mapS hm hax7) (by omega)
    (by omega) hs4).2.1

end Track3.Targetcell
