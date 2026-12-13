import NautyVerified.Proofs.BestcellCore.Corr
import NautyVerified.Proofs.RefineCells.Hex
import NautyVerified.Proofs.Bestcell.Rows

/-!
# The model of `bestcell_core` against HexGraphIso's `bestcell`

`run_bestcell : RunHex` (`Corr.lean`). The proof follows the model loop by loop:

* the first loop (`starts`) writes HexGraphIso's starts of the nonsingleton cells
  (`Spec.Bestcell.startsOf`) into `workperm[0..nnt)` (`starts_sim`), each inner scan
  ending at the cell's end (`skip_eq`);
* the clear and the cache leave the counts zero and `workperm[nnt+v] = lab[S[v]]`
  (`zeroDown_bucket`, `cache_wp`);
* each `v2` round is `Spec.Bestcell.rowsStep` (`round_sim`): the pair path by the shift
  and xor test against the two-element workset (`PairB.shift_xor_test`,
  `PairB.pairCell_test`), the window path by the workset built from the cell
  (`addCell_sim`), zero outside the scanned window (`firstNz_spec`, `lastNz_spec`), and
  the word loop's two tests (`orDown_zero`, `Bestcell.interIsEmpty_iff`,
  `Spec.setRep_subset`);
* the argmax is `argmaxLoop` (`argmax_sim`), so the result is `bestcell_eq`'s.
-/

namespace NautyVerified.BestcellCore

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Spec.Bestcell
open NautyVerified.RefineCells (upd bit addElt isElt setRep_addElt bit_eq)

section
variable {n : Nat} {ctx : Ctx n} {lab ptn : Array Nat} {level : Nat} {P : Par}

/-! ## The first loop -/

theorem skip_eq (h : Inputs ctx lab ptn level P) {c : Nat} (hc : c < n) :
    ∀ k j, c ≤ j → j ≤ cellEnd ptn level c → cellEnd ptn level c - j < k →
      skip P k j = some (cellEnd ptn level c) := by
  have sp := cellEnd_spec h.ptn_size hc h.last
  intro k
  induction k with
  | zero => intro j _ _ hk; omega
  | succ k ih =>
    intro j h1 h2 hk
    rw [skip]
    have hj : j < n := by omega
    rw [h.ptnEq j hj, h.level_eq]
    by_cases he : j = cellEnd ptn level c
    · subst he
      rw [ite_eq_right (by have := sp.2.2.1; omega)]
    · have := sp.2.2.2 j h1 (by omega)
      rw [ite_eq_left (by omega)]
      exact ih (j + 1) (by omega) (by omega) (by omega)

/-- The starts from `nnt` on, the rest unchanged. -/
def placed (wp : Nat → Int) (nnt : Nat) (L : List Nat) : Nat → Int := fun j =>
  if nnt ≤ j ∧ j < nnt + L.length then (L[j - nnt]! : Int) else wp j

theorem placed_nil (wp : Nat → Int) (nnt : Nat) : placed wp nnt [] = wp := by
  funext j; simp only [placed]; rw [ite_eq_right (by simp)]

theorem placed_cons (wp : Nat → Int) (nnt c : Nat) (L : List Nat) :
    placed (upd wp nnt c) (nnt + 1) L = placed wp nnt (c :: L) := by
  funext j
  simp only [placed, upd, List.length_cons]
  by_cases h1 : nnt + 1 ≤ j ∧ j < nnt + 1 + L.length
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
    obtain ⟨t, rfl⟩ : ∃ t, j = nnt + 1 + t := ⟨j - (nnt + 1), by omega⟩
    rw [show nnt + 1 + t - (nnt + 1) = t by omega, show nnt + 1 + t - nnt = t + 1 by omega]
    simp
  · rw [ite_eq_right h1]
    by_cases h2 : j = nnt
    · subst h2; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]; simp
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem starts_sim (h : Inputs ctx lab ptn level P) :
    ∀ k c nnt (s : St), c ≤ n → n - c < k →
      starts P k c nnt s = some (nnt + (startsOf (cells.go ptn level n (n - c) c)).length,
        { s with workperm := placed s.workperm nnt (startsOf (cells.go ptn level n (n - c) c)) }) := by
  intro k
  induction k with
  | zero => intro c nnt s _ hk; omega
  | succ k ih =>
    intro c nnt s hc hk
    rw [starts, h.n_eq]
    by_cases hcn : c < n
    · rw [ite_eq_left hcn, starts_step h.ptn_size h.last hcn, h.ptnEq c hcn, h.level_eq]
      have sp := cellEnd_spec h.ptn_size hcn h.last
      by_cases hp : level < ptn[c]!
      · rw [ite_eq_left (by omega), ite_eq_left hp, ← h.n_eq,
          skip_eq h hcn P.n c (Nat.le_refl _) sp.1 (by rw [h.n_eq]; omega), h.n_eq]
        dsimp only
        rw [ih _ _ _ (by omega) (by omega)]
        simp only [List.singleton_append, List.length_cons, placed_cons]
        congr 2
        omega
      · rw [ite_eq_right (by omega), ite_eq_right hp, List.nil_append,
          cellEnd_self h.ptn_size h.last hcn (by omega), ih _ _ _ (by omega) (by omega)]
    · rw [ite_eq_right hcn, starts_end _ _ (by omega), placed_nil]
      rfl

/-! ## The clear and the cache -/

theorem zeroDown_spec : ∀ k (s : St), (zeroDown k s).workperm = s.workperm ∧
    (zeroDown k s).workset = s.workset ∧
    ∀ j, (zeroDown k s).bucket j = if j < k then 0 else s.bucket j
  | 0, s => ⟨rfl, rfl, fun j => by rw [ite_eq_right (by omega)]; rfl⟩
  | k + 1, s => by
    obtain ⟨h1, h2, h3⟩ := zeroDown_spec k { s with bucket := upd s.bucket k 0 }
    refine ⟨h1, h2, fun j => ?_⟩
    rw [zeroDown, h3 j]
    simp only [upd]
    by_cases hj : j < k
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
    · rw [ite_eq_right hj]
      by_cases hk : j = k
      · rw [ite_eq_left hk, ite_eq_left (by omega)]
      · rw [ite_eq_right hk, ite_eq_right (by omega)]

theorem cache_spec (P : Par) (nnt : Nat) : ∀ k i (s : St), i + k ≤ nnt →
    (cache P nnt k i s).bucket = s.bucket ∧ (cache P nnt k i s).workset = s.workset ∧
    ∀ j, (cache P nnt k i s).workperm j =
      if nnt + i ≤ j ∧ j < nnt + i + k then P.lab (s.workperm (j - nnt)).toNat else s.workperm j
  | 0, i, s, _ => ⟨rfl, rfl, fun j => by rw [ite_eq_right (by omega)]; rfl⟩
  | k + 1, i, s, hk => by
    obtain ⟨h1, h2, h3⟩ := cache_spec P nnt k (i + 1)
      { s with workperm := upd s.workperm (nnt + i) (P.lab (s.workperm i).toNat) } (by omega)
    refine ⟨h1, h2, fun j => ?_⟩
    rw [cache, h3 j]
    simp only [upd]
    by_cases hj : nnt + (i + 1) ≤ j ∧ j < nnt + (i + 1) + k
    · rw [ite_eq_left hj, ite_eq_right (show ¬ (j - nnt = nnt + i) by omega),
        ite_eq_left (show nnt + i ≤ j ∧ j < nnt + i + (k + 1) by omega)]
    · rw [ite_eq_right hj]
      by_cases he : j = nnt + i
      · subst he
        rw [ite_eq_left rfl, ite_eq_left (show nnt + i ≤ nnt + i ∧ nnt + i < nnt + i + (k + 1) by omega),
          show nnt + i - nnt = i by omega]
      · rw [ite_eq_right he, ite_eq_right (show ¬ (nnt + i ≤ j ∧ j < nnt + i + (k + 1)) by omega)]

/-! ## The counts -/

/-- The model's counts `b` hold HexGraphIso's `B` below `N`. -/
def BRel (b : Nat → Int) (B : Array Nat) (N : Nat) : Prop :=
  B.size = N ∧ ∀ j < N, b j = (B[j]! : Int)

theorem bump_rel {s : St} {B : Array Nat} {N v1 v2 : Nat} (h : BRel s.bucket B N) (h1 : v1 < N)
    (h2 : v2 < N) (h12 : v1 ≠ v2) :
    BRel (bump v1 v2 s).bucket ((B.set! v1 (B[v1]! + 1)).set! v2 (B[v2]! + 1)) N := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  simp only [bump, upd]
  rw [get_set, get_set, Array.size_set!, h.1]
  have hb := h.2
  have e1 := hb v1 h1
  have e2 := hb v2 h2
  have ej := hb j hj
  by_cases ea : j = v2
  · subst ea
    have : ¬ j = v1 := fun e => h12 e.symm
    simp [this, hj, e2]
  · by_cases eb : j = v1
    · subst eb
      simp [ea, Ne.symm ea, hj, e1]
    · simp [ea, eb, Ne.symm ea, Ne.symm eb, ej]

theorem bump_workperm (v1 v2 : Nat) (s : St) : (bump v1 v2 s).workperm = s.workperm := rfl
theorem bump_workset (v1 v2 : Nat) (s : St) : (bump v1 v2 s).workset = s.workset := rfl

/-- `rowStep` with its test spelled out. -/
theorem rowStep_of {W : VSet n} {S : Array Nat} {v2 v1 : Nat} {B : Array Nat} :
    rowStep ctx lab S W v2 B v1 =
      if ¬ W.interIsEmpty ctx.g[lab[S[v1]!]!]! ∧ ¬ W.subset ctx.g[lab[S[v1]!]!]! then
        (B.set! v1 (B[v1]! + 1)).set! v2 (B[v2]! + 1) else B := rfl

/-- The inner loop of the pair path is the fold of `rowStep` over `v1`, given the tests. -/
theorem pairs_sim {nnt v2 a b : Nat} {W : VSet n} {S : Array Nat} {wp : Nat → Int}
    (hv2 : v2 < nnt)
    (htest : ∀ v1 < v2, pairTest (row P (wp (nnt + v1)).toNat) a b = true ↔
      (¬ W.interIsEmpty ctx.g[lab[S[v1]!]!]! ∧ ¬ W.subset ctx.g[lab[S[v1]!]!]!)) :
    ∀ k j (s : St) (B : Array Nat), s.workperm = wp → j + k ≤ v2 → BRel s.bucket B nnt →
      (pairs P nnt v2 a b k j s).workperm = wp ∧ (pairs P nnt v2 a b k j s).workset = s.workset ∧
      BRel (pairs P nnt v2 a b k j s).bucket
        ((List.range' j k).foldl (rowStep ctx lab S W v2) B) nnt
  | 0, j, s, B, hw, _, hB => ⟨hw, rfl, hB⟩
  | k + 1, j, s, B, hw, hk, hB => by
    rw [pairs, List.range'_succ, List.foldl_cons, rowStep_of]
    rw [hw]
    by_cases ht : pairTest (row P (wp (nnt + j)).toNat) a b = true
    · rw [ite_eq_left ht, ite_eq_left ((htest j (by omega)).1 ht)]
      exact pairs_sim hv2 htest k (j + 1) _ _ (by rw [bump_workperm, hw]) (by omega)
        (bump_rel hB (by omega) hv2 (by omega))
    · rw [ite_eq_right ht, ite_eq_right (fun h' => ht ((htest j (by omega)).2 h'))]
      exact pairs_sim hv2 htest k (j + 1) _ _ hw (by omega) hB

/-- The inner loop of the window path is the fold of `rowStep` over `v1`, given the tests. -/
theorem pairsW_sim {nnt v2 wlo wn : Nat} {W : VSet n} {S : Array Nat} {wp : Nat → Int}
    {ws : Nat → BitVec 64} (hv2 : v2 < nnt)
    (htest : ∀ v1 < v2,
      (let r := orDown ws (row P (wp (nnt + v1)).toNat) wlo (wn - wlo) (0#64, 0#64)
       (r.1 != 0#64 && r.2 != 0#64) = true) ↔
      (¬ W.interIsEmpty ctx.g[lab[S[v1]!]!]! ∧ ¬ W.subset ctx.g[lab[S[v1]!]!]!)) :
    ∀ k j (s : St) (B : Array Nat), s.workperm = wp → s.workset = ws → j + k ≤ v2 →
      BRel s.bucket B nnt →
      (pairsW P nnt v2 wlo wn k j s).workperm = wp ∧ (pairsW P nnt v2 wlo wn k j s).workset = ws ∧
      BRel (pairsW P nnt v2 wlo wn k j s).bucket
        ((List.range' j k).foldl (rowStep ctx lab S W v2) B) nnt
  | 0, j, s, B, hw, hs, _, hB => ⟨hw, hs, hB⟩
  | k + 1, j, s, B, hw, hs, hk, hB => by
    rw [pairsW, List.range'_succ, List.foldl_cons, rowStep_of]
    rw [hw, hs]
    have ht := htest j (by omega)
    dsimp only at ht
    by_cases hc : ((orDown ws (row P (wp (nnt + j)).toNat) wlo (wn - wlo) (0#64, 0#64)).1 != 0#64 &&
        (orDown ws (row P (wp (nnt + j)).toNat) wlo (wn - wlo) (0#64, 0#64)).2 != 0#64) = true
    · rw [ite_eq_left hc, ite_eq_left (ht.1 hc)]
      exact pairsW_sim hv2 htest k (j + 1) _ _ (by rw [bump_workperm, hw])
        (by rw [bump_workset, hs]) (by omega) (bump_rel hB (by omega) hv2 (by omega))
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (ht.2 h'))]
      exact pairsW_sim hv2 htest k (j + 1) _ _ hw hs (by omega) hB


/-! ## The window path's workset -/

theorem clear_spec : ∀ k i (s : St), (clear k i s).workperm = s.workperm ∧
    (clear k i s).bucket = s.bucket ∧
    ∀ j, (clear k i s).workset j = if i ≤ j ∧ j < i + k then 0#64 else s.workset j
  | 0, i, s => ⟨rfl, rfl, fun j => by rw [ite_eq_right (by omega)]; rfl⟩
  | k + 1, i, s => by
    obtain ⟨h1, h2, h3⟩ := clear_spec k (i + 1) { s with workset := upd s.workset i 0#64 }
    refine ⟨h1, h2, fun j => ?_⟩
    rw [clear, h3 j]
    simp only [upd]
    by_cases hj : i + 1 ≤ j ∧ j < i + 1 + k
    · rw [ite_eq_left hj, ite_eq_left (show i ≤ j ∧ j < i + (k + 1) by omega)]
    · rw [ite_eq_right hj]
      by_cases he : j = i
      · rw [ite_eq_left he, ite_eq_left (show i ≤ j ∧ j < i + (k + 1) by omega)]
      · rw [ite_eq_right he, ite_eq_right (show ¬ (i ≤ j ∧ j < i + (k + 1)) by omega)]

theorem setRep_zero {M : Nat} {ws : Nat → BitVec 64} (hn : n ≤ 64 * M) (hz : ∀ w < M, ws w = 0#64) :
    SetRep ws M (VSet.empty : VSet n) :=
  ⟨hn, fun v hv => by simp [SetwordsMem, hz (v / 64) (by omega)]⟩

theorem addCell_sim (h : Inputs ctx lab ptn level P) {i : Nat} (hi : i < n) :
    ∀ k j (s : St), i ≤ j → j ≤ cellEnd ptn level i → cellEnd ptn level i - j < k →
      SetRep s.workset P.m (NautyVerified.Proofs.Bestcell.part n lab i (j - i)) →
      ∃ s', addCell P k j s = some s' ∧ s'.workperm = s.workperm ∧ s'.bucket = s.bucket ∧
        SetRep s'.workset P.m (worksetOf n lab i (cellEnd ptn level i)) := by
  have sp := cellEnd_spec h.ptn_size hi h.last
  intro k
  induction k with
  | zero => intro j s _ _ hk; omega
  | succ k ih =>
    intro j s h1 h2 hk hs
    have hj : j < n := by omega
    have hrep : SetRep (addElt s.workset (P.lab j).toNat) P.m
        (NautyVerified.Proofs.Bestcell.part n lab i (j + 1 - i)) := by
      rw [show j + 1 - i = (j - i) + 1 by omega, NautyVerified.Proofs.Bestcell.part_succ,
        show i + (j - i) = j by omega, h.labEq j hj, Int.toNat_natCast]
      exact setRep_addElt hs (h.lab_lt j hj)
    rw [addCell]
    rw [h.ptnEq j hj, h.level_eq]
    by_cases he : j = cellEnd ptn level i
    · rw [ite_eq_right (show ¬ ((level : Int) < ptn[j]!) by rw [he]; have := sp.2.2.1; omega)]
      refine ⟨_, rfl, rfl, rfl, ?_⟩
      have : worksetOf n lab i (cellEnd ptn level i) =
          NautyVerified.Proofs.Bestcell.part n lab i (j + 1 - i) := by rw [← he]; rfl
      rw [this]; exact hrep
    · rw [ite_eq_left (show (level : Int) < ptn[j]! by have := sp.2.2.2 j h1 (by omega); omega)]
      exact ih (j + 1) _ (by omega) (by omega) (by omega) hrep

theorem firstNz_spec (ws : Nat → BitVec 64) : ∀ k i, (∃ w, i ≤ w ∧ w < i + k ∧ ws w ≠ 0#64) →
    ∃ wlo, firstNz ws k i = some wlo ∧ i ≤ wlo ∧ wlo < i + k ∧ ws wlo ≠ 0#64 ∧
      ∀ w, i ≤ w → w < wlo → ws w = 0#64
  | 0, i, ⟨w, h1, h2, _⟩ => absurd h2 (by omega)
  | k + 1, i, ⟨w, h1, h2, h3⟩ => by
    rw [firstNz]
    by_cases hz : ws i = 0#64
    · rw [ite_eq_left hz]
      have hw : i ≠ w := fun e => h3 (e ▸ hz)
      obtain ⟨wlo, e, l1, l2, l3, l4⟩ := firstNz_spec ws k (i + 1) ⟨w, by omega, by omega, h3⟩
      refine ⟨wlo, e, by omega, by omega, l3, fun x hx1 hx2 => ?_⟩
      by_cases hx : x = i
      · rw [hx]; exact hz
      · exact l4 x (by omega) hx2
    · rw [ite_eq_right hz]
      exact ⟨i, rfl, Nat.le_refl _, by omega, hz, fun x hx1 hx2 => absurd hx2 (by omega)⟩

theorem lastNz_spec (ws : Nat → BitVec 64) : ∀ k j, k ≤ j → (∃ w, j - k ≤ w ∧ w < j ∧ ws w ≠ 0#64) →
    ∃ wn, lastNz ws k j = some wn ∧ j - k < wn ∧ wn ≤ j ∧ ws (wn - 1) ≠ 0#64 ∧
      ∀ w, wn ≤ w → w < j → ws w = 0#64
  | 0, j, _, ⟨w, h1, h2, _⟩ => absurd h2 (by omega)
  | k + 1, j, hk, ⟨w, h1, h2, h3⟩ => by
    rw [lastNz, ite_eq_right (show ¬ j = 0 by omega)]
    by_cases hz : ws (j - 1) = 0#64
    · rw [ite_eq_left hz]
      have hw : j - 1 ≠ w := fun e => h3 (e ▸ hz)
      obtain ⟨wn, e, l1, l2, l3, l4⟩ := lastNz_spec ws k (j - 1) (by omega)
        ⟨w, by omega, by omega, h3⟩
      refine ⟨wn, e, by omega, by omega, l3, fun x hx1 hx2 => ?_⟩
      by_cases hx : x = j - 1
      · rw [hx]; exact hz
      · exact l4 x hx1 (by omega)
    · rw [ite_eq_right hz]
      exact ⟨j, rfl, by omega, Nat.le_refl _, hz, fun x hx1 hx2 => absurd hx2 (by omega)⟩

theorem orDown_zero (ws gr : Nat → BitVec 64) (lo : Nat) : ∀ k a b,
    ((orDown ws gr lo k (a, b)).1 = 0#64 ↔ a = 0#64 ∧ ∀ j < k, ws (lo + j) &&& gr (lo + j) = 0#64) ∧
    ((orDown ws gr lo k (a, b)).2 = 0#64 ↔ b = 0#64 ∧ ∀ j < k, ws (lo + j) &&& ~~~gr (lo + j) = 0#64)
  | 0, a, b => ⟨by simp [orDown], by simp [orDown]⟩
  | k + 1, a, b => by
    rw [orDown]
    obtain ⟨h1, h2⟩ := orDown_zero ws gr lo k (a ||| (ws (lo + k) &&& gr (lo + k)))
      (b ||| (ws (lo + k) &&& ~~~gr (lo + k)))
    rw [h1, h2, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
    constructor
    · constructor
      · rintro ⟨⟨ha, hk⟩, hj⟩
        exact ⟨ha, fun j hj' => if e : j = k then e ▸ hk else hj j (by omega)⟩
      · rintro ⟨ha, hj⟩
        exact ⟨⟨ha, hj k (by omega)⟩, fun j hj' => hj j (by omega)⟩
    · constructor
      · rintro ⟨⟨ha, hk⟩, hj⟩
        exact ⟨ha, fun j hj' => if e : j = k then e ▸ hk else hj j (by omega)⟩
      · rintro ⟨ha, hj⟩
        exact ⟨⟨ha, hj k (by omega)⟩, fun j hj' => hj j (by omega)⟩

/-- Over a window outside which the words below `M` are zero, the word loop's two words are
zero exactly when the words of `ws` meet no bit of `gr`, and lie inside `gr`'s. -/
theorem orDown_window {ws gr : Nat → BitVec 64} {M wlo wn : Nat} (hwn : wn ≤ M) (hlo : wlo ≤ wn)
    (hz : ∀ w < M, (w < wlo ∨ wn ≤ w) → ws w = 0#64) :
    ((orDown ws gr wlo (wn - wlo) (0#64, 0#64)).1 = 0#64 ↔ ∀ w < M, ws w &&& gr w = 0#64) ∧
    ((orDown ws gr wlo (wn - wlo) (0#64, 0#64)).2 = 0#64 ↔ ∀ w < M, ws w &&& ~~~gr w = 0#64) := by
  obtain ⟨h1, h2⟩ := orDown_zero ws gr wlo (wn - wlo) 0#64 0#64
  rw [h1, h2]
  constructor
  · constructor
    · rintro ⟨-, hj⟩ w hw
      by_cases hin : wlo ≤ w ∧ w < wn
      · have := hj (w - wlo) (by omega); rwa [show wlo + (w - wlo) = w by omega] at this
      · rw [hz w hw (by omega)]; simp
    · intro hall; exact ⟨rfl, fun j hj => hall _ (by omega)⟩
  · constructor
    · rintro ⟨-, hj⟩ w hw
      by_cases hin : wlo ≤ w ∧ w < wn
      · have := hj (w - wlo) (by omega); rwa [show wlo + (w - wlo) = w by omega] at this
      · rw [hz w hw (by omega)]; simp
    · intro hall; exact ⟨rfl, fun j hj => hall _ (by omega)⟩


theorem part_mem_first {i : Nat} (hi : lab[i]! < n) :
    ∀ k, (NautyVerified.Proofs.Bestcell.part n lab i (k + 1)).mem lab[i]! = true
  | 0 => by
    rw [NautyVerified.Proofs.Bestcell.part_succ, Nat.add_zero, VSet.mem_insert_of_lt _ hi]; simp
  | k + 1 => by
    rw [NautyVerified.Proofs.Bestcell.part_succ, VSet.mem_insert, part_mem_first hi k]; simp

/-- A word holding a member is nonzero. -/
theorem word_ne_zero {M : Nat} {ws : Nat → BitVec 64} {W : VSet n} (hr : SetRep ws M W) {a : Nat}
    (ha : a < n) (hm : W.mem a = true) : ws (a / 64) ≠ 0#64 := by
  intro hz
  have := hr.2 a (by have := hr.1; omega)
  rw [hm] at this
  simp [SetwordsMem, hz] at this

/-! ## One round -/

section
variable (h : Inputs ctx lab ptn level P) {S : List Nat} {W : Nat → Int}
  (hS : ∀ v < S.length, S[v]! < n ∧ level < ptn[S[v]!]!)
  (hW1 : ∀ v < S.length, W v = (S[v]! : Int))
  (hW2 : ∀ v < S.length, W (S.length + v) = (lab[S[v]!]! : Int))
include h hS hW1 hW2

omit hW1 in
theorem row_rep {v1 : Nat} (hv1 : v1 < S.length) :
    (W (S.length + v1)).toNat = lab[S.toArray[v1]!]! ∧ lab[S.toArray[v1]!]! < n ∧
      SetRep (row P (W (S.length + v1)).toNat) P.m ctx.g[lab[S.toArray[v1]!]!]! := by
  have hta : S.toArray[v1]! = S[v1]! := by simp
  rw [hW2 v1 hv1, Int.toNat_natCast, hta]
  have hl := h.lab_lt _ (hS v1 hv1).1
  exact ⟨rfl, hl, h.rows _ hl⟩

theorem round_sim {v2 : Nat} (hv2 : v2 < S.length) (s : St) (B : Array Nat) (hw : s.workperm = W)
    (hB : BRel s.bucket B S.length) :
    ∃ s', round P S.length v2 s = some s' ∧ s'.workperm = W ∧
      BRel s'.bucket (rowsStep ctx lab ptn level S.toArray B v2) S.length := by
  obtain ⟨hin, hgt⟩ := hS v2 hv2
  have sp := cellEnd_spec h.ptn_size hin h.last
  have hne := cellEnd_ne h.ptn_size h.last hin hgt
  have hi1 : S[v2]! + 1 < n := by
    have := h.last; have := h.n_pos
    rcases Nat.lt_or_ge (S[v2]! + 1) n with e | e
    · exact e
    · have : S[v2]! = n - 1 := by omega
      rw [this] at hgt; omega
  unfold rowsStep
  rw [show S.toArray[v2]! = S[v2]! by simp, List.range_eq_range']
  unfold round
  dsimp only
  rw [hw, hW1 v2 hv2, Int.toNat_natCast, h.ptnEq _ hi1, h.level_eq]
  by_cases hp : ptn[S[v2]! + 1]! ≤ level
  · rw [ite_eq_left (show ((ptn[S[v2]! + 1]! : Nat) : Int) ≤ level by omega)]
    have hce := NautyVerified.Proofs.Bestcell.cellEnd_pair h.ptn_size h.last hin hgt hp
    rw [hce, h.labEq _ hin, h.labEq _ hi1, Int.toNat_natCast, Int.toNat_natCast]
    have ha := h.lab_lt _ hin
    have hb := h.lab_lt _ hi1
    have htest : ∀ v1 < v2, pairTest (row P (W (S.length + v1)).toNat) lab[S[v2]!]!
        lab[S[v2]! + 1]! = true ↔
        (¬ (worksetOf n lab S[v2]! (S[v2]! + 1)).interIsEmpty ctx.g[lab[S.toArray[v1]!]!]! ∧
          ¬ (worksetOf n lab S[v2]! (S[v2]! + 1)).subset ctx.g[lab[S.toArray[v1]!]!]!) := by
      intro v1 hv1
      obtain ⟨-, -, hr⟩ := row_rep h hS hW2 (show v1 < S.length by omega)
      rw [NautyVerified.Proofs.Bestcell.pairCell_test lab _ _ ha hb]
      have hm := h.n_le
      rw [← hr.2 _ (by omega), ← hr.2 _ (by omega)]
      unfold pairTest SetwordsMem
      rw [bne_iff_ne]
      exact NautyVerified.Proofs.Bestcell.shift_xor_test _ _ (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide))
    obtain ⟨h1, -, h3⟩ := pairs_sim hv2 htest v2 0 s B hw (by omega) hB
    exact ⟨_, rfl, h1, h3⟩
  · rw [ite_eq_right (show ¬ (((ptn[S[v2]! + 1]! : Nat) : Int) ≤ level) by omega)]
    obtain ⟨c1, c2, c3⟩ := clear_spec P.m 0 s
    have hz : SetRep (clear P.m 0 s).workset P.m
        (NautyVerified.Proofs.Bestcell.part n lab S[v2]! (S[v2]! - S[v2]!)) := by
      rw [Nat.sub_self]
      exact setRep_zero h.n_le fun w hw' => by rw [c3 w, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
    obtain ⟨s2, e2, w2, b2, r2⟩ := addCell_sim h hin P.n S[v2]! (clear P.m 0 s) (Nat.le_refl _)
      sp.1 (by rw [h.n_eq]; omega) hz
    rw [e2]
    dsimp only
    -- the workset holds `lab[S[v2]]`, so both scans find a word
    have ha := h.lab_lt _ hin
    have hmem : (worksetOf n lab S[v2]! (cellEnd ptn level S[v2]!)).mem lab[S[v2]!]! = true := by
      have := part_mem_first (lab := lab) (i := S[v2]!) ha (cellEnd ptn level S[v2]! - S[v2]!)
      rwa [show cellEnd ptn level S[v2]! - S[v2]! + 1 = cellEnd ptn level S[v2]! + 1 - S[v2]! by
        omega] at this
    have hnz := word_ne_zero r2 ha hmem
    have hwm : lab[S[v2]!]! / 64 < P.m := by have := h.n_le; omega
    obtain ⟨wlo, f1, -, f2, f3, f4⟩ := firstNz_spec s2.workset P.m 0
      ⟨_, Nat.zero_le _, by omega, hnz⟩
    obtain ⟨wn, l1, -, l2, -, l4⟩ := lastNz_spec s2.workset P.m P.m (Nat.le_refl _)
      ⟨_, by omega, hwm, hnz⟩
    rw [f1, l1]
    dsimp only
    have hlo : wlo < wn := by
      rcases Nat.lt_or_ge wlo wn with e | e
      · exact e
      · exact absurd (l4 wlo e (by omega)) f3
    have hzero : ∀ w < P.m, (w < wlo ∨ wn ≤ w) → s2.workset w = 0#64 := by
      intro w hw' hc
      rcases hc with hc | hc
      · exact f4 w (Nat.zero_le _) hc
      · exact l4 w hc hw'
    have htest : ∀ v1 < v2,
        (let r := orDown s2.workset (row P (W (S.length + v1)).toNat) wlo (wn - wlo) (0#64, 0#64)
         (r.1 != 0#64 && r.2 != 0#64) = true) ↔
        (¬ (worksetOf n lab S[v2]! (cellEnd ptn level S[v2]!)).interIsEmpty
            ctx.g[lab[S.toArray[v1]!]!]! ∧
          ¬ (worksetOf n lab S[v2]! (cellEnd ptn level S[v2]!)).subset
            ctx.g[lab[S.toArray[v1]!]!]!) := by
      intro v1 hv1
      obtain ⟨-, -, hr⟩ := row_rep h hS hW2 (show v1 < S.length by omega)
      obtain ⟨o1, o2⟩ := orDown_window (gr := row P (W (S.length + v1)).toNat) l2 (by omega) hzero
      dsimp only
      rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne, Ne, Ne, o1, o2,
        NautyVerified.Proofs.Bestcell.interIsEmpty_iff r2 hr]
      exact and_congr Iff.rfl (not_congr (setRep_subset r2 hr))
    obtain ⟨h1, -, h3⟩ := pairsW_sim hv2 htest v2 0 s2 B (by rw [w2, c1, hw]) rfl (by omega)
      (by rw [b2, c2]; exact hB)
    exact ⟨_, rfl, h1, h3⟩

theorem rows_sim : ∀ k v2 (s : St) (B : Array Nat), v2 + k ≤ S.length → s.workperm = W →
    BRel s.bucket B S.length →
    ∃ s', rows P S.length k v2 s = some s' ∧ s'.workperm = W ∧
      BRel s'.bucket ((List.range' v2 k).foldl (rowsStep ctx lab ptn level S.toArray) B) S.length
  | 0, _, s, _, _, hw, hB => ⟨s, rfl, hw, hB⟩
  | k + 1, v2, s, B, hk, hw, hB => by
    obtain ⟨s1, e1, w1, b1⟩ := round_sim h hS hW1 hW2 (show v2 < S.length by omega) s B hw hB
    rw [rows, e1, List.range'_succ, List.foldl_cons]
    exact rows_sim k (v2 + 1) s1 _ (by omega) w1 b1

end

theorem argmax_sim {b : Nat → Int} {B : Array Nat} {N : Nat} (hB : BRel b B N) :
    ∀ k i v1 (v2 : Nat), i + k ≤ N → argmax b k i v1 v2 = argmaxLoop B (List.range' i k) v1 v2
  | 0, _, _, _, _ => rfl
  | k + 1, i, v1, v2, hk => by
    rw [argmax, List.range'_succ, argmaxLoop, hB.2 i (by omega)]
    by_cases hc : B[i]! > v2
    · rw [ite_eq_left (show ((B[i]! : Nat) : Int) > (v2 : Int) by omega), ite_eq_left hc]
      exact argmax_sim hB k (i + 1) i B[i]! (by omega)
    · rw [ite_eq_right (show ¬ (((B[i]! : Nat) : Int) > (v2 : Int)) by omega), ite_eq_right hc]
      exact argmax_sim hB k (i + 1) v1 v2 (by omega)

theorem Inputs.dom (h : Inputs ctx lab ptn level P) : Dom P :=
  ⟨by rw [h.n_eq]; exact h.n_pos, by rw [h.n_eq]; exact h.n_le, h.m_lt,
   by rw [h.n_eq, h.ptnEq _ (by have := h.n_pos; omega), h.level_eq]; exact_mod_cast h.last,
   fun i hi => by rw [h.n_eq] at hi; rw [h.labEq i hi, h.n_eq]; exact ⟨by omega, by exact_mod_cast h.lab_lt i hi⟩⟩

end

/-! ## The whole routine -/

theorem run_bestcell : RunHex := by
  intro n ctx lab ptn level P s h
  unfold run
  rw [ite_eq_left h.dom, h.n_eq, starts_sim h (n + 1) 0 0 s (Nat.zero_le _) (by omega)]
  dsimp only
  rw [Nat.zero_add]
  generalize hS : startsOf (cells.go ptn level n (n - 0) 0) = S
  have hSm : ∀ v < S.length, S[v]! < n ∧ level < ptn[S[v]!]! := by
    intro v hv
    rw [getElem!_pos S v hv]
    have := mem_starts h.ptn_size h.last (n - 0) 0 S[v] (by rw [hS]; exact List.getElem_mem hv)
    exact ⟨this.2.1, this.2.2⟩
  by_cases h0 : S.length = 0
  · rw [ite_eq_left h0, bestcell_nil ctx lab ptn level (by rw [hS]; exact h0)]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right h0]
    -- after the clear and the cache
    obtain ⟨z1, -, z3⟩ := zeroDown_spec S.length { s with workperm := placed s.workperm 0 S }
    obtain ⟨k1, -, k3⟩ := cache_spec P S.length S.length 0
      (zeroDown S.length { s with workperm := placed s.workperm 0 S }) (by omega)
    generalize hs1 : cache P S.length S.length 0
      (zeroDown S.length { s with workperm := placed s.workperm 0 S }) = s1 at k1 k3
    have hW1 : ∀ v < S.length, s1.workperm v = (S[v]! : Int) := by
      intro v hv
      rw [k3 v, ite_eq_right (by omega), z1]
      simp only [placed]
      rw [ite_eq_left (by omega), Nat.sub_zero]
    have hW2 : ∀ v < S.length, s1.workperm (S.length + v) = (lab[S[v]!]! : Int) := by
      intro v hv
      rw [k3 _, ite_eq_left (by omega), z1, show S.length + v - S.length = v by omega]
      simp only [placed]
      rw [ite_eq_left (by omega), Nat.sub_zero, Int.toNat_natCast, h.labEq _ (hSm v hv).1]
    have hB : BRel s1.bucket (Array.replicate S.length 0) S.length :=
      ⟨by simp, fun j hj => by rw [k1, z3 j, ite_eq_left hj, get_rep]; rfl⟩
    obtain ⟨s2, e2, w2, b2⟩ := rows_sim h hSm hW1 hW2 (S.length - 1) 1 s1 _ (by omega) rfl hB
    rw [e2]
    dsimp only
    refine ⟨s2, ?_⟩
    have hb0 := b2.2 0 (by omega)
    rw [hb0, argmax_sim b2 (S.length - 1) 1 0 _ (by omega), w2,
      bestcell_eq ctx lab ptn level (by rw [hS]; exact h0)]
    simp only [hS]
    rw [hW1 _ (argmax_lt _ _ _ _ _ (fun i hi => by simp [List.mem_range'] at hi; omega)
      (by omega))]

end NautyVerified.BestcellCore
