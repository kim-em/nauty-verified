import Track4.Fn.T3Targetcell.SegRhead
import Track4.Fn.T3Targetcell.SegP
import Track4.Fn.T3Targetcell.SegRstore
import Track4.Fn.T3Targetcell.SegRPure

/-!
# `SegR`: the rows loop (KB)

From `SegRhead`, `SegP`, `SegRstore` (proved here) and the window segments `SegW1` .. `SegW4`
(hypotheses: KC's), by induction on `rows`' fuel: `r_pair` (P, R_store), `r_win` (W1 .. W4,
R_store), `segR_of`. `RInv` is carried with `kb_rinv_step` (`SegRPure.lean`).
-/

namespace Track3.Targetcell
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

variable [WellFormedLayout t3tcProg]
set_option linter.deprecated false

/-- The start `workperm[v2]` of row `v2` and its next position are positions. -/
theorem kb_rinv_st {P : TP} {nnt v2 : Nat} {s : St} (hI : RInv P nnt v2 s) (hv : v2 < nnt) :
    (s.workperm v2).toNat + 1 < P.n := by
  have := hI.wpS v2 hv; omega

theorem kb_lab_lt {P : TP} (hF : Fx P) {i : Nat} (hi : i < P.n) : (P.lab i).toNat < P.n :=
  (Int.toNat_lt (hF.lab i hi).1).mpr (hF.lab i hi).2

/-- The state after row `v2` with result `r`. -/
abbrev kbRowSt (s : St) (v2 : Nat) (r : (Nat → Int) × Int) : St := { s with bucket := upd r.1 v2 r.2 }

/-- Row `v2` of a two-position cell (the model's `pairRow` call in `rows`). -/
abbrev kbPairR (P : TP) (s : St) (nnt v2 : Nat) : (Nat → Int) × Int :=
  pairRow P.par s.workperm nnt (P.lab (s.workperm v2).toNat).toNat
    (P.lab ((s.workperm v2).toNat + 1)).toNat v2 v2 0 s.bucket 0

/-- Row `v2` of a two-position cell: P, then R_store. -/
theorem r_pair (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v2 nnt : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : FrNnt P fr nnt) (hI : RInv P nnt v2 s) (hv : v2 < nnt)
    (hm : MapP P nnt (P.lab (s.workperm v2).toNat).toNat (P.lab ((s.workperm v2).toNat + 1)).toNat
      v2 0 0 d) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun q => q.pc = tA kR ∧
        At t P (kbRowSt s v2 (kbPairR P s nnt v2)) fr q.data ∧ MapR P (v2 + 1) q.data)
      ⟨d, tA kP⟩ := by
  have hst := kb_rinv_st hI hv
  have hv1 := hI.v21
  have hB : KbRowB 0 v2 s.bucket 0 (kbPairR P s nnt v2) := kb_pairRow_bounds _ _ _ _ _ _ _ _ _ _
  have hB3 := hB.2.2.1
  have hB4 := hB.2.2.2
  simp only [Nat.sub_zero, Int.zero_add] at hB4
  refine eventually_trans _ _ _ _ (segP_ok t P s fr d v2 nnt _ _ v2 0 0 _ _ hF ha hN hm hI
    (by omega) hv (kb_lab_lt hF (by omega)) (kb_lab_lt hF hst) (Int.le_refl _) (Int.le_refl _)
    (by omega) rfl) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, hA, hR, hdx⟩
  simp only at hpc
  subst hpc
  exact segRstore_ok t P _ fr qd nnt v2 _ hF hA hR hdx hv hI.nnt2 hB3 hB4

/-- Row `v2` of a window cell (the model's `winRow` call in `rows`). -/
abbrev kbWinR (P : TP) (s : St) (ws : Nat → BitVec 64) (nnt lo hi v2 : Nat) : (Nat → Int) × Int :=
  winRow P.par s.workperm ws nnt lo hi v2 v2 0 s.bucket 0

/-- Row `v2` of a window cell: W1, W2, W3, W4, then R_store. -/
theorem r_win (hW1 : SegW1) (hW2 : SegW2) (hW3 : SegW3) (hW4 : SegW4)
    (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v2 nnt lo hi : Nat)
    (ws : Nat → BitVec 64)
    (hF : Fx P) (ha : At t P s fr d) (hN : FrNnt P fr nnt) (hI : RInv P nnt v2 s) (hv : v2 < nnt)
    (hm : MapW1 P (s.workperm v2).toNat v2 (s.workperm v2).toNat
      ((P.lab (s.workperm v2).toNat).toNat / 64) ((P.lab (s.workperm v2).toNat).toNat / 64) d)
    (hwr : wRange P.par P.n (s.workperm v2).toNat ((P.lab (s.workperm v2).toNat).toNat / 64)
      ((P.lab (s.workperm v2).toNat).toNat / 64) = some (lo, hi))
    (hwf : wFill P.par P.n (s.workperm v2).toNat (wClear hi (hi + 1 - lo) lo s.ws) = some ws) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun q => q.pc = tA kR ∧
        At t P (kbRowSt { s with ws := ws } v2 (kbWinR P s ws nnt lo hi v2)) fr q.data ∧
        MapR P (v2 + 1) q.data)
      ⟨d, tA kW1⟩ := by
  have hst := kb_rinv_st hI hv
  have hv1 := hI.v21
  have hnM := hF.nM
  have hw0 : (P.lab (s.workperm v2).toNat).toNat / 64 < P.M := by
    have := kb_lab_lt hF (i := (s.workperm v2).toNat) (by omega); omega
  have hlh : lo ≤ hi ∧ hi < P.M :=
    kb_wRange_bounds P.par hF.lab hF.nM hF.ptnLast _ _ _ _ lo hi hst (Nat.le_refl _) hw0 hwr
  have hB : KbRowB 0 v2 s.bucket 0 (kbWinR P s ws nnt lo hi v2) := kb_winRow_bounds _ _ _ _ _ _ _ _ _ _ _
  have hB3 := hB.2.2.1
  have hB4 := hB.2.2.2
  simp only [Nat.sub_zero, Int.zero_add] at hB4
  refine eventually_trans _ _ _ _ (hW1 t P s fr d P.n _ v2 _ _ _ lo hi hF ha hm hst (Nat.le_refl _)
    hw0 hwr) ?_
  rintro ⟨q1, pc1⟩ ⟨hpc, hA1, hM1⟩
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (hW2 t P s fr q1 (hi + 1 - lo) _ v2 lo lo hi hF hA1 hM1
    (Nat.le_refl _) (by omega) hlh.2 (Nat.le_refl _)) ?_
  rintro ⟨q2, pc2⟩ ⟨hpc, hA2, hM2⟩
  simp only at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (hW3 t P _ fr q2 P.n nnt _ v2 _ lo hi ws hF hA2 hN hM2
    (by omega) hwf) ?_
  rintro ⟨q3, pc3⟩ ⟨hpc, hA3, hM3⟩
  simp only at hpc
  subst hpc
  have hI3 : RInv P nnt v2 { s with ws := ws } :=
    ⟨hI.nnt1, hI.nnt2, hI.v21, hI.v2n, hI.wpS, hI.wpC, hI.bk⟩
  refine eventually_trans _ _ _ _ (hW4 t P { s with ws := ws } fr q3 v2 nnt lo hi v2 0 0
    (kbWinR P s ws nnt lo hi v2).1 (kbWinR P s ws nnt lo hi v2).2 hF hA3 hN hM3 hI3 (by omega) hv
    hlh.1 hlh.2 (Int.le_refl _) (Int.le_refl _) (by omega) rfl) ?_
  rintro ⟨q4, pc4⟩ ⟨hpc, hA4, hR4, hdx⟩
  simp only at hpc
  subst hpc
  exact segRstore_ok t P _ fr q4 nnt v2 _ hF hA4 hR4 hdx hv hI.nnt2 hB3 hB4

/-- **R** (`SegR`), from the window segments. -/
theorem segR_of (hW1 : SegW1) (hW2 : SegW2) (hW3 : SegW3) (hW4 : SegW4) : SegR := by
  intro t P s s' fr d k v2 nnt hF ha hN hR hI hk hr
  induction k generalizing v2 s d with
  | zero =>
    have hs : s' = s := by simp only [rows] at hr; exact (Option.some.inj hr).symm
    subst hs
    refine eventually_weaken _ _ _ _ ?_ (segRhead_ok t P s' fr d v2 nnt hF ha hN hR hI)
    rintro q (⟨_, h2, h3, h4⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · have e : v2 = nnt := by have := hI.v2n; omega
      subst e; exact ⟨h2, h3, hI, h4⟩
    · omega
    · omega
  | succ k ih =>
    refine eventually_trans _ _ _ _ (segRhead_ok t P s fr d v2 nnt hF ha hN hR hI) ?_
    rintro ⟨qd, qpc⟩ (⟨h1, h2, h3, h4⟩ | ⟨hv, hp, hpc, hA, hM⟩ | ⟨hv, hp, hpc, hA, hM⟩)
    · have hs : s' = s := by
        simp only [rows, if_neg (show ¬ v2 < nnt by omega)] at hr; exact (Option.some.inj hr).symm
      subst hs
      have e : v2 = nnt := by have := hI.v2n; omega
      subst e
      exact .done _ ⟨h2, h3, hI, h4⟩
    · simp only at hpc
      subst hpc
      have hr' : rows P.par nnt k (v2 + 1) (kbRowSt s v2 (kbPairR P s nnt v2)) = some s' := by
        simp only [rows, if_pos hv] at hr
        split at hr
        · exact hr
        · rename_i hc; exact absurd hp hc
      refine eventually_trans _ _ _ _ (r_pair t P s fr qd v2 nnt hF hA hN hI hv hM) ?_
      rintro ⟨q2, pc2⟩ ⟨hpc, hA2, hR2⟩
      simp only at hpc
      subst hpc
      have hB : KbRowB 0 v2 s.bucket 0 (kbPairR P s nnt v2) := kb_pairRow_bounds _ _ _ _ _ _ _ _ _ _
      have hB4 := hB.2.2.2
      simp only [Nat.sub_zero, Int.zero_add] at hB4
      exact ih _ q2 (v2 + 1) hA2 hR2
        (kb_rinv_step (s' := kbRowSt s v2 (kbPairR P s nnt v2)) hI hv _ _ hB.2.1 hB.2.2.1 hB4 rfl rfl)
        (by omega) hr'
    · simp only at hpc
      subst hpc
      simp only [rows, if_pos hv] at hr
      split at hr
      · rename_i hc; exact absurd hp (Int.not_lt.mpr hc)
      split at hr
      · exact absurd hr (by simp)
      rename_i lo hi hwr
      split at hr
      · exact absurd hr (by simp)
      rename_i ws hwf
      refine eventually_trans _ _ _ _ (r_win hW1 hW2 hW3 hW4 t P s fr qd v2 nnt lo hi ws hF hA hN hI hv
        hM hwr hwf) ?_
      rintro ⟨q2, pc2⟩ ⟨hpc, hA2, hR2⟩
      simp only at hpc
      subst hpc
      have hB : KbRowB 0 v2 s.bucket 0 (kbWinR P s ws nnt lo hi v2) := kb_winRow_bounds _ _ _ _ _ _ _ _ _ _ _
      have hB4 := hB.2.2.2
      simp only [Nat.sub_zero, Int.zero_add] at hB4
      exact ih _ q2 (v2 + 1) hA2 hR2
        (kb_rinv_step (s' := kbRowSt { s with ws := ws } v2 (kbWinR P s ws nnt lo hi v2)) hI hv _ _ hB.2.1
          hB.2.2.1 hB4 rfl rfl)
        (by omega) hr

end Track3.Targetcell
