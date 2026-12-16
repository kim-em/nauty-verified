import Track4.Fn.T3Refine.Ini4Step
import Track4.Fn.T3Refine.ModelCE

/-!
# D15-IU: `t3_ini`'s run (`iu_run`)

From `.Li_4` (`iA 0`) at `c ≤ n` (`rax`): `t3_ini` leaves by its `jmp .Linit_ns` (`iA 22 + -8169`)
with `rax = c'`, `c ≤ c' < n`, `level < ptn[c']`, or by its `jmp .Linit_done` (`iA 31 + -8151`)
with `c' = n`; either way `ptn[j] ≤ level` for `c ≤ j < c'`, and every register `t3_refine`
reads later but `rax`/`rcx` and the memory are kept (`IKeep`).

The four-per-pass loop reads `ptn[c .. c+4)` only after its head checked `c + 4 ≤ n` (`iu_cmp`),
and every `cell1 += 4` (`iu_next4`) goes back to that head: no read at or past `n`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

/-- The exits of `t3_ini` from `c`. -/
def IuPost [WellFormedLayout t3iniProg] (P : TP) (s : St) (c : Nat) (d : MachineData)
    (st : MachineState) : Prop :=
  ∃ c', c ≤ c' ∧ c' ≤ P.n ∧ (∀ j, c ≤ j → j < c' → s.ptn j ≤ P.level) ∧ IKeep d st.data ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 c' ∧
    ((c' < P.n ∧ (P.level : Int) < s.ptn c' ∧ st.pc = iA 22 + -8169) ∨
      (c' = P.n ∧ st.pc = iA 31 + -8151))

variable [WellFormedLayout t3iniProg]

theorem IuPost.of_ns0 {P : TP} {s : St} {c c' : Nat} {d d1 : MachineData} {st : MachineState}
    (hc : c ≤ c') (hc' : c' < P.n) (hlt : ∀ j, c ≤ j → j < c' → s.ptn j ≤ P.level)
    (hp : (P.level : Int) < s.ptn c') (hk : IKeep d d1)
    (hax : d1.regs.rax.toBitVec = BitVec.ofNat 64 c') (h : st.data = d1 ∧ st.pc = iA 22 + -8169) :
    IuPost P s c d st := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨c', hc, by omega, hlt, h1 ▸ hk, by rw [h1]; exact hax, Or.inl ⟨hc', hp, h2⟩⟩

theorem IuPost.mono {P : TP} {s : St} {c c1 : Nat} {d d1 : MachineData} {st : MachineState}
    (hc : c ≤ c1) (hlt : ∀ j, c ≤ j → j < c1 → s.ptn j ≤ P.level) (hk : IKeep d d1)
    (h : IuPost P s c1 d1 st) : IuPost P s c d st := by
  obtain ⟨c', h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨c', by omega, h2, fun j hj1 hj2 => ?_, hk.trans h4, h5, h6⟩
  by_cases hj : j < c1
  · exact hlt j hj1 hj
  · exact h3 j (by omega) hj2

/-- From `.Li_ns(e)` (`iA (20 - 2e)`) with `rax = x`: `e` increments, then `jmp .Linit_ns`. -/
def IuNs (d : MachineData) (x : Nat) (st : MachineState) : Prop :=
  ∃ d', IKeep d d' ∧ d'.regs.rax.toBitVec = BitVec.ofNat 64 x ∧ st.data = d' ∧ st.pc = iA 22 + -8169

theorem iu_from20 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3iniProg.toExecutable) (IuNs d x) ⟨d, iA 20⟩ :=
  eventually_weaken _ _ _ _ (fun st ⟨h1, h2⟩ => ⟨d, IKeep.refl d, hax, h1, h2⟩) (iu_ns0 d)

theorem iu_from18 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3iniProg.toExecutable) (IuNs d (x + 1)) ⟨d, iA 18⟩ := by
  refine eventually_trans _ _ _ _ (iu_inc19 d x hax) ?_
  rintro ⟨d1, pc1⟩ ⟨hk1, hr1, hpc⟩
  obtain rfl : pc1 = iA 20 := hpc
  exact eventually_weaken _ _ _ _ (fun st ⟨d', h1, h2, h3, h4⟩ => ⟨d', hk1.trans h1, h2, h3, h4⟩)
    (iu_from20 d1 (x + 1) (by rw [hr1]))

theorem iu_from16 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3iniProg.toExecutable) (IuNs d (x + 2)) ⟨d, iA 16⟩ := by
  refine eventually_trans _ _ _ _ (iu_inc17 d x hax) ?_
  rintro ⟨d1, pc1⟩ ⟨hk1, hr1, hpc⟩
  obtain rfl : pc1 = iA 18 := hpc
  exact eventually_weaken _ _ _ _ (fun st ⟨d', h1, h2, h3, h4⟩ => ⟨d', hk1.trans h1, h2, h3, h4⟩)
    (iu_from18 d1 (x + 1) (by rw [hr1]))

theorem iu_from14 (d : MachineData) (x : Nat) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 x) :
    Eventually (step1 t3iniProg.toExecutable) (IuNs d (x + 3)) ⟨d, iA 14⟩ := by
  refine eventually_trans _ _ _ _ (iu_inc15 d x hax) ?_
  rintro ⟨d1, pc1⟩ ⟨hk1, hr1, hpc⟩
  obtain rfl : pc1 = iA 16 := hpc
  exact eventually_weaken _ _ _ _ (fun st ⟨d', h1, h2, h3, h4⟩ => ⟨d', hk1.trans h1, h2, h3, h4⟩)
    (iu_from16 d1 (x + 1) (by rw [hr1]))

theorem IuPost.of_ns {P : TP} {s : St} {c c' : Nat} {d d1 : MachineData} {st : MachineState}
    (hc : c ≤ c') (hc' : c' < P.n) (hlt : ∀ j, c ≤ j → j < c' → s.ptn j ≤ P.level)
    (hp : (P.level : Int) < s.ptn c') (hk : IKeep d d1) (h : IuNs d1 c' st) :
    IuPost P s c d st := by
  obtain ⟨d', h1, h2, h3, h4⟩ := h
  exact IuPost.of_ns0 hc hc' hlt hp (hk.trans h1) h2 ⟨h3, h4⟩

/-- `.Li_1` (22) and `.Li_4` (0), by strong induction on `n - c`. -/
theorem iu_loop (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (hP : Fx P)
    (hpI : ∀ i < P.n, I32 (s.ptn i)) : ∀ (m c : Nat) (d : MachineData), P.n - c = m → c ≤ P.n →
      At t P s fr d → MapT P d → d.regs.rax.toBitVec = BitVec.ofNat 64 c →
      Eventually (step1 t3iniProg.toExecutable) (IuPost P s c d) ⟨d, iA 22⟩ ∧
      Eventually (step1 t3iniProg.toExecutable) (IuPost P s c d) ⟨d, iA 0⟩ := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  have hn := hP.nlt
  -- `.Li_1`
  have hB : ∀ (c : Nat) (d : MachineData), P.n - c = m → c ≤ P.n →
      At t P s fr d → MapT P d → d.regs.rax.toBitVec = BitVec.ofNat 64 c →
      Eventually (step1 t3iniProg.toExecutable) (IuPost P s c d) ⟨d, iA 22⟩ := by
    intro c d hm hc ha hmt hax
    refine eventually_trans _ _ _ _ (iu_ge P d c hP hmt hc hax) ?_
    rintro ⟨d1, pc1⟩ ⟨hk1, hr1, (⟨hge, hpc⟩ | ⟨hlt, hpc⟩)⟩
    · obtain rfl : pc1 = iA 29 := hpc
      refine eventually_weaken _ _ _ _ ?_ (iu_done d1)
      rintro st ⟨h1, h2⟩
      refine ⟨c, Nat.le_refl _, hc, fun j h1 h2 => by omega, h1 ▸ hk1, ?_, Or.inr ⟨by omega, h2⟩⟩
      rw [h1, hr1]; exact hax
    obtain rfl : pc1 = iA 25 := hpc
    have ha1 := hk1.at ha
    have hm1 := hk1.mapT hmt
    have hax1 : d1.regs.rax.toBitVec = BitVec.ofNat 64 c := by rw [hr1]; exact hax
    refine eventually_trans _ _ _ _ (iu_t25 t P s fr d1 c hP ha1 hm1 hlt (hpI _ hlt) hax1) ?_
    rintro ⟨d2, pc2⟩ ⟨hk2, hr2, (⟨hp, hpc⟩ | ⟨hp, hpc⟩)⟩
    · obtain rfl : pc2 = iA 20 := hpc
      exact eventually_weaken _ _ _ _ (fun st h => IuPost.of_ns0 (Nat.le_refl _) hlt
        (fun j h1 h2 => by omega) hp (hk1.trans hk2) (by rw [hr2]; exact hax1) h) (iu_ns0 d2)
    obtain rfl : pc2 = iA 27 := hpc
    have hax2 : d2.regs.rax.toBitVec = BitVec.ofNat 64 c := by rw [hr2]; exact hax1
    refine eventually_trans _ _ _ _ (iu_inc27 d2 c hax2) ?_
    rintro ⟨d3, pc3⟩ ⟨hk3, hr3, hpc⟩
    obtain rfl : pc3 = iA 28 := hpc
    refine eventually_trans _ _ _ _ (iu_back1 d3) ?_
    rintro ⟨d4, pc4⟩ ⟨hd4, hpc⟩
    obtain rfl : pc4 = iA 22 := hpc
    subst hd4
    have hk13 := (hk1.trans hk2).trans hk3
    refine eventually_weaken _ _ _ _ (fun st h => IuPost.mono (Nat.le_succ c)
      (fun j h1 h2 => by rw [show j = c by omega]; exact hp) hk13 h)
      ((ih (P.n - (c + 1)) (by omega) (c + 1) d4 rfl (by omega) (hk13.at ha) (hk13.mapT hmt)
        (by rw [hr3])).1)
  intro c d hm hc ha hmt hax
  refine ⟨hB c d hm hc ha hmt hax, ?_⟩
  -- `.Li_4`
  refine iu_lea d c hax (THide.mk fun d1 hk1 hr1 hcx1 => ?_)
  refine eventually_trans _ _ _ _ (iu_cmp P d1 c hP (hk1.mapT hmt) hc hcx1) ?_
  rintro ⟨d2, pc2⟩ ⟨hk2, hr2, hc2, (⟨hlt, hpc⟩ | ⟨hle, hpc⟩)⟩
  · obtain rfl : pc2 = iA 22 := hpc
    -- fewer than four left: `.Li_1` at the same `c`
    have hk12 := hk1.trans hk2
    exact eventually_weaken _ _ _ _ (fun st h => IuPost.mono (Nat.le_refl c)
      (fun j h1 h2 => by omega) hk12 h)
      (hB c d2 hm hc (hk12.at ha) (hk12.mapT hmt) (by rw [hr2, hr1]; exact hax))
  obtain rfl : pc2 = iA 4 := hpc
  have hk12 := hk1.trans hk2
  have hax2 : d2.regs.rax.toBitVec = BitVec.ofNat 64 c := by rw [hr2, hr1]; exact hax
  have ha2 := hk12.at ha
  have hm2 := hk12.mapT hmt
  refine eventually_trans _ _ _ _ (iu_t4 t P s fr d2 c hP ha2 hm2 (by omega) (hpI _ (by omega)) hax2) ?_
  rintro ⟨d3, pc3⟩ ⟨hk3, hr3, (⟨hp0, hpc⟩ | ⟨hp0, hpc⟩)⟩
  · obtain rfl : pc3 = iA 20 := hpc
    exact eventually_weaken _ _ _ _ (fun st h => IuPost.of_ns (Nat.le_refl c) (by omega)
      (fun j h1 h2 => by omega) hp0 (hk12.trans hk3) h) (iu_from20 d3 c (by rw [hr3]; exact hax2))
  obtain rfl : pc3 = iA 6 := hpc
  have hk13 := hk12.trans hk3
  refine eventually_trans _ _ _ _ (iu_t6 t P s fr d3 c hP (hk13.at ha) (hk13.mapT hmt) (by omega)
    (hpI _ (by omega)) (by rw [hr3]; exact hax2)) ?_
  rintro ⟨d4, pc4⟩ ⟨hk4, hr4, (⟨hp1, hpc⟩ | ⟨hp1, hpc⟩)⟩
  · obtain rfl : pc4 = iA 18 := hpc
    exact eventually_weaken _ _ _ _ (fun st h => IuPost.of_ns (Nat.le_succ c) (by omega)
      (fun j h1 h2 => by rw [show j = c by omega]; exact hp0) hp1 (hk13.trans hk4) h)
      (iu_from18 d4 c (by rw [hr4, hr3]; exact hax2))
  obtain rfl : pc4 = iA 8 := hpc
  have hk14 := hk13.trans hk4
  refine eventually_trans _ _ _ _ (iu_t8 t P s fr d4 c hP (hk14.at ha) (hk14.mapT hmt) (by omega)
    (hpI _ (by omega)) (by rw [hr4, hr3]; exact hax2)) ?_
  rintro ⟨d5, pc5⟩ ⟨hk5, hr5, (⟨hp2, hpc⟩ | ⟨hp2, hpc⟩)⟩
  · obtain rfl : pc5 = iA 16 := hpc
    exact eventually_weaken _ _ _ _ (fun st h => IuPost.of_ns (by omega) (by omega)
      (fun j h1 h2 => by
        rcases (show j = c ∨ j = c + 1 by omega) with rfl | rfl
        · exact hp0
        · exact hp1) hp2 (hk14.trans hk5) h)
      (iu_from16 d5 c (by rw [hr5, hr4, hr3]; exact hax2))
  obtain rfl : pc5 = iA 10 := hpc
  have hk15 := hk14.trans hk5
  refine eventually_trans _ _ _ _ (iu_t10 t P s fr d5 c hP (hk15.at ha) (hk15.mapT hmt) (by omega)
    (hpI _ (by omega)) (by rw [hr5, hr4, hr3]; exact hax2)) ?_
  rintro ⟨d6, pc6⟩ ⟨hk6, hr6, (⟨hp3, hpc⟩ | ⟨hp3, hpc⟩)⟩
  · obtain rfl : pc6 = iA 14 := hpc
    exact eventually_weaken _ _ _ _ (fun st h => IuPost.of_ns (by omega) (by omega)
      (fun j h1 h2 => by
        rcases (show j = c ∨ j = c + 1 ∨ j = c + 2 by omega) with rfl | rfl | rfl
        · exact hp0
        · exact hp1
        · exact hp2) hp3 (hk15.trans hk6) h)
      (iu_from14 d6 c (by rw [hr6, hr5, hr4, hr3]; exact hax2))
  obtain rfl : pc6 = iA 12 := hpc
  have hk16 := hk15.trans hk6
  refine eventually_trans _ _ _ _ (iu_next4 d6) ?_
  rintro ⟨d7, pc7⟩ ⟨hk7, hr7, hpc⟩
  obtain rfl : pc7 = iA 0 := hpc
  have hk17 := hk16.trans hk7
  have hax7 : d7.regs.rax.toBitVec = BitVec.ofNat 64 (c + 4) := by
    rw [hr7]; show d6.regs.rcx.toBitVec = _; rw [hr6, hr5, hr4, hr3]; exact (congrArg UInt64.toBitVec hc2).trans hcx1
  refine eventually_weaken _ _ _ _ (fun st h => IuPost.mono (by omega) (fun j h1 h2 => by
      rcases (show j = c ∨ j = c + 1 ∨ j = c + 2 ∨ j = c + 3 by omega) with rfl | rfl | rfl | rfl
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3) hk17 h)
    ((ih (P.n - (c + 4)) (by omega) (c + 4) d7 rfl (by omega) (hk17.at ha) (hk17.mapT hmt) hax7).2)

end Track3.Refine

namespace Track3.Refine

/-- `buildE` over singletons: `ptn[j] ≤ level` on `[c, c')` skips to `c'`. -/
theorem buildE_skip (P : TP) (ptn : Nat → Int) (prev : Nat) (count : Nat → Int) :
    ∀ (m k c : Nat), c + m ≤ P.n → (∀ j, c ≤ j → j < c + m → ptn j ≤ P.level) → P.n - c ≤ k →
      buildE P.par ptn k c prev count = buildE P.par ptn (k - m) (c + m) prev count := by
  intro m
  induction m with
  | zero => intro k c _ _ _; rfl
  | succ m ih =>
    intro k c hcm hle hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hce : cellEnd ptn (↑P.level) (P.n - c) c = c := by
      rw [show P.n - c = (P.n - (c + 1)) + 1 by omega, cellEnd, if_neg (by have := hle c (by omega) (by omega); omega)]
    have hb : buildE P.par ptn (k' + 1) c prev count = buildE P.par ptn k' (c + 1) prev count := by
      rw [buildE]; simp only [TP.par_n, TP.par_level, hce, if_pos (show c < P.n by omega)]
      rw [if_neg (by omega)]
    rw [hb, ih k' (c + 1) (by omega) (fun j h1 h2 => hle j (by omega) (by omega)) (by omega),
      show k' + 1 - (m + 1) = k' - m by omega, show c + 1 + m = c + (m + 1) by omega]

end Track3.Refine
