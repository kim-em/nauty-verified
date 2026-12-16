import Track4.Fn.T3Targetcell.TcRLayout
import Track4.Fn.T3Targetcell.TcRPure
import Track4.Fn.T3Targetcell.SegW2i
import Track4.Fn.T3Targetcell.SegRhead
import Track4.Fn.T3Targetcell.SegRstore
import Track4.Fn.T3Targetcell.SegW2
import Track4.Fn.T3Targetcell.SegW3
import Track4.Fn.T3Targetcell.SegW4
import Track4.Fn.T3Targetcell.SegRPure

/-!
# The rows loop in the dense image (iteration 11): `SegRD`

The rows loop now runs through two chunks (`t3_targetcell` and `t3_tcR`), so it is stated and
proved for the whole dense image (`denseProg`), with `t3tcProg` and `t3tcRProg` at the image's
layouts `L56`, `L70` (`TcRLayout.lean`). `SegRD` is the it10 `SegR` with two changes: the
executable is the image's, and the final `workset` is some `ws` (W1w and Wv leave other contents
than the C's; the contract's workset is an owned block). One row (`rowD`): `.Ltc_R`
(`segRheadJ_ok`), `jmp t3_tcR`, the P/W choice (`rh_cmp`), then
* two positions: `TSegPs`, then `TSegP`, or `jmp t3_tp1` and `TSegT` (iteration 16), back by
  `jmp .Ltc_R_store`;
* a window: `TSegW1`, `TSegWs`, then `TSegW1w`, or `jmp .Ltc_W2init` and the old W2 .. W4
  (`segW2i_ok`, `segW2_ok`, `segW3_ok`, `segW4_ok`), or `TSegWv`;
* `.Ltc_R_store` (`segRstore_ok`).
The rows loop (`segRD_of`) by induction on `rows`' fuel, with `rows_ws` for the `workset`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense (denseProg)

set_option linter.deprecated false

attribute [local instance] L56 L70 L96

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

/-- **R** in the dense image: the rows `v2 .. nnt-1`, to `.Ltc_A0`, with some `workset`. -/
def SegRD : Prop :=
  ∀ (t : MachineData) (P : TP) (s s' : St) (fr : SF → Int) (d : MachineData) (k v2 nnt : Nat),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapR P v2 d → RInv P nnt v2 s → nnt - v2 ≤ k →
    rows P.par nnt k v2 s = some s' →
    Eventually (step1 denseProg.toExecutable)
      (fun st => st.pc = tA kA0 ∧ (∃ w, At t P { s' with ws := w } fr st.data) ∧
        RInv P nnt nnt s' ∧ MapR P nnt st.data)
      ⟨d, tA kR⟩

/-- `.Ltc_R_store` after a row with result `r` (bounds from `KbRowB`). -/
theorem rowD_store (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (v2 nnt : Nat) (r : (Nat → Int) × Int) (hF : Fx P) (hI : RInv P nnt v2 s) (hv : v2 < nnt)
    (hB : KbRowB 0 v2 s.bucket 0 r) (ha : At t P { s with bucket := r.1 } fr d)
    (hR : MapR P v2 d) (hdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 r.2) :
    Eventually (step1 denseProg.toExecutable)
      (fun q => q.pc = tA kR ∧ At t P (kbRowSt s v2 r) fr q.data ∧ MapR P (v2 + 1) q.data ∧
        RInv P nnt (v2 + 1) (kbRowSt s v2 r))
      ⟨d, tA kRstore⟩ := by
  have hB3 := hB.2.2.1
  have hB4 := hB.2.2.2
  simp only [Nat.sub_zero, Int.zero_add] at hB4
  refine eventually_weaken _ _ _ _ ?_
    (lift56 (segRstore_ok t P _ fr d nnt v2 _ hF ha hR hdx hv hI.nnt2 hB3 hB4))
  rintro q ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, kb_rinv_step (s' := kbRowSt s v2 r) hI hv _ _ hB.2.1 hB3 hB4 rfl rfl⟩

/-- **One row** in the dense image, from `.Ltc_R` back to `.Ltc_R`. -/
theorem rowD (hT : TcROk) (t : MachineData) (P : TP) (s s' : St) (fr : SF → Int)
    (d : MachineData) (k v2 nnt : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : FrNnt P fr nnt) (hR : MapR P v2 d)
    (hI : RInv P nnt v2 s) (hv : v2 < nnt) (hr : rows P.par nnt (k + 1) v2 s = some s') :
    Eventually (step1 denseProg.toExecutable)
      (fun q => q.pc = tA kR ∧ ∃ sN w, rows P.par nnt k (v2 + 1) sN = some s' ∧
        RInv P nnt (v2 + 1) sN ∧ At t P { sN with ws := w } fr q.data ∧ MapR P (v2 + 1) q.data)
      ⟨d, tA kR⟩ := by
  have hst := kb_rinv_st hI hv
  have hv1 := hI.v21
  have hnM := hF.nM
  refine eventually_trans _ _ _ _ (lift56 (segRheadJ_ok t P s fr d v2 nnt hF ha hN hR hI)) ?_
  rintro ⟨qd, qpc⟩ (⟨h1, -⟩ | ⟨-, hpc, hA, hc⟩)
  · omega
  simp only at hpc
  subst hpc
  rw [jmp_tR]
  simp only [rows, if_pos hv] at hr
  refine eventually_trans _ _ _ _ (lift70 (rh_cmp t P s fr qd _ v2 nnt hF hA hN hc hst)) ?_
  rintro ⟨q1, pc1⟩ (⟨hp, hpc, hA1, hM1⟩ | ⟨hp, hpc, hA1, hM1⟩)
  · -- two positions
    simp only at hpc
    subst hpc
    have hr' : rows P.par nnt k (v2 + 1) (kbRowSt s v2 (kbPairR P s nnt v2)) = some s' := by
      split at hr
      · exact hr
      · rename_i hc; exact absurd hp hc
    have hB : KbRowB 0 v2 s.bucket 0 (kbPairR P s nnt v2) := kb_pairRow_bounds _ _ _ _ _ _ _ _ _ _
    have han := kb_lab_lt hF (i := (s.workperm v2).toNat) (by omega)
    have hbn := kb_lab_lt hF hst
    have fin : ∀ q : MachineState, (q.pc = tA kR ∧ At t P (kbRowSt s v2 (kbPairR P s nnt v2)) fr q.data ∧
        MapR P (v2 + 1) q.data ∧ RInv P nnt (v2 + 1) (kbRowSt s v2 (kbPairR P s nnt v2))) →
        (q.pc = tA kR ∧ ∃ sN w, rows P.par nnt k (v2 + 1) sN = some s' ∧
          RInv P nnt (v2 + 1) sN ∧ At t P { sN with ws := w } fr q.data ∧
          MapR P (v2 + 1) q.data) :=
      fun q ⟨h1, h2, h3, h4⟩ => ⟨h1, _, _, hr', h4, h2, h3⟩
    refine eventually_trans _ _ _ _ (lift70 (hT.hPs t P s fr q1 nnt _ _ v2 hF hA1 hM1 han hbn)) ?_
    rintro ⟨q2, pc2⟩ (⟨-, hpc, hA2, hM2⟩ | ⟨hw, hpc, hA2, hM2⟩)
    · simp only at hpc
      subst hpc
      refine eventually_trans _ _ _ _ (lift70 (tsegP_ok t P s fr q2 v2 nnt _ _ v2 0 0 _ _ hF hA2 hN
        hM2 hI (by omega) hv han hbn (Int.le_refl _) (Int.le_refl _) (by omega) rfl)) ?_
      rintro ⟨q3, pc3⟩ ⟨hpc, hA3, hR3, hdx⟩
      simp only at hpc
      rw [jmp_xP] at hpc
      subst hpc
      exact eventually_weaken _ _ _ _ fin (rowD_store t P s fr q3 v2 nnt _ hF hI hv hB hA3 hR3 hdx)
    · simp only at hpc
      subst hpc
      rw [jmp_xT]
      refine eventually_trans _ _ _ _ (lift96 (hT.hT t P s fr q2 v2 nnt _ _ v2 0 0 _ _ hF hA2 hN
        hM2 hI hw (by omega) hv han hbn (Int.le_refl _) (Int.le_refl _) (by omega) rfl)) ?_
      rintro ⟨q3, pc3⟩ ⟨hpc, hA3, hR3, hdx⟩
      simp only at hpc
      rw [jmp_xT1] at hpc
      subst hpc
      exact eventually_weaken _ _ _ _ fin (rowD_store t P s fr q3 v2 nnt _ hF hI hv hB hA3 hR3 hdx)
  · -- a window
    simp only at hpc
    subst hpc
    split at hr
    · rename_i hc; exact absurd hp (Int.not_lt.mpr hc)
    split at hr
    · exact absurd hr (by simp)
    rename_i lo hi hwr
    split at hr
    · exact absurd hr (by simp)
    rename_i ws hwf
    have hw0 : (P.lab (s.workperm v2).toNat).toNat / 64 < P.M := by
      have := kb_lab_lt hF (i := (s.workperm v2).toNat) (by omega); omega
    have hlh : lo ≤ hi ∧ hi < P.M :=
      kb_wRange_bounds P.par hF.lab hF.nM hF.ptnLast _ _ _ _ lo hi hst (Nat.le_refl _) hw0 hwr
    have hB : KbRowB 0 v2 s.bucket 0 (wRow P s ws nnt lo hi v2) :=
      kb_winRow_bounds _ _ _ _ _ _ _ _ _ _ _
    have fin : ∀ (w : Nat → BitVec 64) (q : MachineState),
        (q.pc = tA kR ∧ At t P (kbRowSt { s with ws := w } v2 (wRow P s ws nnt lo hi v2)) fr q.data ∧
          MapR P (v2 + 1) q.data ∧
          RInv P nnt (v2 + 1) (kbRowSt { s with ws := w } v2 (wRow P s ws nnt lo hi v2))) →
        (q.pc = tA kR ∧ ∃ sN w, rows P.par nnt k (v2 + 1) sN = some s' ∧
          RInv P nnt (v2 + 1) sN ∧ At t P { sN with ws := w } fr q.data ∧
          MapR P (v2 + 1) q.data) :=
      fun w q ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, kbRowSt { s with ws := ws } v2 (wRow P s ws nnt lo hi v2), w, hr,
          ⟨h4.nnt1, h4.nnt2, h4.v21, h4.v2n, h4.wpS, h4.wpC, h4.bk⟩, h2, h3⟩
    have hI' : ∀ w, RInv P nnt v2 { s with ws := w } :=
      fun w => ⟨hI.nnt1, hI.nnt2, hI.v21, hI.v2n, hI.wpS, hI.wpC, hI.bk⟩
    refine eventually_trans _ _ _ _ (lift70 (tsegW1_ok t P s fr q1 P.n _ v2 _ _ _ lo hi hF hA1 hM1
      hst (Nat.le_refl _) hw0 hwr)) ?_
    rintro ⟨q2, pc2⟩ ⟨e, he, hpc, hA2, hM2⟩
    simp only at hpc
    subst hpc
    have hWR : WRow P s v2 _ e lo hi ws := ⟨rfl, hp, he, hwr, hwf⟩
    refine eventually_trans _ _ _ _ (lift70 (hT.hWs t P s fr q2 _ v2 e lo hi hF hA2 hM2 he.1 he.2.1
      hlh.1 hlh.2)) ?_
    rintro ⟨q3, pc3⟩ ⟨hA3, hM3, ⟨hlo, hpc⟩ | ⟨-, -, hpc⟩ | ⟨-, hk, hpc⟩⟩
    · -- one word: W1w
      simp only at hpc
      subst hpc
      subst hlo
      refine eventually_trans _ _ _ _ (lift70 (hT.hW1w t P s fr q3 nnt v2 _ e lo ws hF hA3 hN hM3 hI
        hv hlh.2 hWR)) ?_
      rintro ⟨q4, pc4⟩ ⟨hpc, w, hA4, hR4, hdx⟩
      simp only at hpc
      rw [jmp_xW4] at hpc
      subst hpc
      exact eventually_weaken _ _ _ _ (fin w)
        (rowD_store t P { s with ws := w } fr q4 v2 nnt _ hF (hI' w) hv hB hA4 hR4 hdx)
    · -- several words, 2k > nw: the old W2 .. W4
      simp only at hpc
      rw [jmp_xW2] at hpc
      subst hpc
      refine eventually_trans _ _ _ _ (lift56 (segW2i_ok t P s fr q3 _ v2 e lo hi hA3 hM3)) ?_
      rintro ⟨q4, pc4⟩ ⟨hpc, hA4, hM4⟩
      simp only at hpc
      subst hpc
      refine eventually_trans _ _ _ _ (lift56 (segW2_ok t P s fr q4 (hi + 1 - lo) _ v2 lo lo hi hF
        hA4 hM4 (Nat.le_refl _) (by omega) hlh.2 (Nat.le_refl _))) ?_
      rintro ⟨q5, pc5⟩ ⟨hpc, hA5, hM5⟩
      simp only at hpc
      subst hpc
      refine eventually_trans _ _ _ _ (lift56 (segW3_ok t P _ fr q5 P.n nnt _ v2 _ lo hi ws hF hA5
        hN hM5 (by omega) hwf)) ?_
      rintro ⟨q6, pc6⟩ ⟨hpc, hA6, hM6⟩
      simp only at hpc
      subst hpc
      refine eventually_trans _ _ _ _ (lift56 (segW4_ok t P { s with ws := ws } fr q6 v2 nnt lo hi
        v2 0 0 (wRow P s ws nnt lo hi v2).1 (wRow P s ws nnt lo hi v2).2 hF hA6 hN hM6 (hI' ws)
        (by omega) hv hlh.1 hlh.2 (Int.le_refl _) (Int.le_refl _) (by omega) rfl)) ?_
      rintro ⟨q7, pc7⟩ ⟨hpc, hA7, hR7, hdx⟩
      simp only at hpc
      subst hpc
      exact eventually_weaken _ _ _ _ (fin ws)
        (rowD_store t P { s with ws := ws } fr q7 v2 nnt _ hF (hI' ws) hv hB hA7 hR7 hdx)
    · -- several words, 2k ≤ nw: Wv
      simp only at hpc
      subst hpc
      refine eventually_trans _ _ _ _ (lift70 (hT.hWv t P s fr q3 nnt v2 _ e lo hi ws hF hA3 hN hM3
        hI hv hlh.1 hlh.2 hk hWR)) ?_
      rintro ⟨q4, pc4⟩ ⟨hpc, w, hA4, hR4, hdx⟩
      simp only at hpc
      rw [jmp_xWv] at hpc
      subst hpc
      exact eventually_weaken _ _ _ _ (fin w)
        (rowD_store t P { s with ws := w } fr q4 v2 nnt _ hF (hI' w) hv hB hA4 hR4 hdx)

/-- **R** (`SegRD`), from the new segments `hT`. -/
theorem segRD_of (hT : TcROk) : SegRD := by
  intro t P s s' fr d k v2 nnt hF ha hN hR hI hk hr
  induction k generalizing v2 s s' d with
  | zero =>
    have hs : s' = s := by simp only [rows] at hr; exact (Option.some.inj hr).symm
    subst hs
    refine eventually_weaken _ _ _ _ ?_ (lift56 (segRheadJ_ok t P s' fr d v2 nnt hF ha hN hR hI))
    rintro q (⟨_, h2, h3, h4⟩ | ⟨h, _⟩)
    · have e : v2 = nnt := by have := hI.v2n; omega
      subst e; exact ⟨h2, ⟨s'.ws, h3⟩, hI, h4⟩
    · omega
  | succ k ih =>
    by_cases hv : v2 < nnt
    · refine eventually_trans _ _ _ _ (rowD hT t P s s' fr d k v2 nnt hF ha hN hR hI hv hr) ?_
      rintro ⟨q, qpc⟩ ⟨hpc, sN, w, hr', hI', hA, hR'⟩
      simp only at hpc
      subst hpc
      obtain ⟨w', hw'⟩ := rows_ws P.par nnt k (v2 + 1) sN s' hr' w
      refine eventually_weaken _ _ _ _ ?_ (ih { sN with ws := w } { s' with ws := w' } q (v2 + 1) hA hR'
        ⟨hI'.nnt1, hI'.nnt2, hI'.v21, hI'.v2n, hI'.wpS, hI'.wpC, hI'.bk⟩ (by omega) hw')
      rintro q' ⟨h1, ⟨w'', h2⟩, h3, h4⟩
      exact ⟨h1, ⟨w'', h2⟩, ⟨h3.nnt1, h3.nnt2, h3.v21, h3.v2n, h3.wpS, h3.wpC, h3.bk⟩, h4⟩
    · have hs : s' = s := by
        simp only [rows, if_neg hv] at hr; exact (Option.some.inj hr).symm
      subst hs
      refine eventually_weaken _ _ _ _ ?_ (lift56 (segRheadJ_ok t P s' fr d v2 nnt hF ha hN hR hI))
      rintro q (⟨_, h2, h3, h4⟩ | ⟨h, _⟩)
      · have e : v2 = nnt := by have := hI.v2n; omega
        subst e; exact ⟨h2, ⟨s'.ws, h3⟩, hI, h4⟩
      · omega

end Track3.Targetcell
