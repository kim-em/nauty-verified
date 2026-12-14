import Track4.Lib.SparseDispatch
import HexGraphIso.Nauty.Sparse.Update
import HexGraphIso.Nauty.Sparse.Inverse
import Std.Tactic.Do

/-!
# `updatecan_sg`: HexGraphIso's `Sparse.updatecan`, row by row

`upd_rows` is `NautyVerified.Proofs.Sparse.updatecan_rows` (Proofs/Sparse/Updatecan/Rows.lean,
not importable; copied, with `start = startRows`, `base = baseRows`, and the two array sizes added
to the conclusion). `upd_canon` turns the machine's view of the store after `updatecan_sg` (the
first `sr` rows untouched, row `sr + k` at `startRows … k` holding the relabelled neighbours of
`lab[sr + k]`) into `CanonRowsI (updatecan …) n`.
-/

namespace Track4.Sp.Fn.UpdatecanSg

open Std.Do
open Hex.GraphIso.Nauty.Sparse
open Track4.SparseDispatch
set_option mvcgen.warning false
set_option linter.deprecated.syntax false

theorem start_mono' {n : Nat} (g : Graph n) (lab : Array Nat) (s b0 : Nat) {k k' : Nat} (h : k ≤ k') :
    startRows g lab s b0 k ≤ startRows g lab s b0 k' := by
  induction k' with
  | zero => rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k' + 1) with h' | h'
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [show k = k' + 1 by omega]; exact Nat.le_refl _

private theorem range_cursor' {s t i : Nat} {pref suff : List Nat}
    (h : List.range' s (t - s) = pref ++ i :: suff) :
    s ≤ i ∧ i < t ∧ i = s + pref.length := by
  have hi := List.mem_of_range'_eq_append_cons h
  have he := List.eq_of_range'_eq_append_cons h
  simp only [List.mem_range'_1] at *
  omega

theorem get_setb' (a : Array Nat) (i v j : Nat) (hj : j < a.size) :
    (a.setIfInBounds i v)[j]! = if i = j then v else a[j]! := by
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_setIfInBounds hj, getElem!_pos a j hj]

set_option maxHeartbeats 1600000 in
theorem upd_rows {n : Nat} (g : Graph n) (R : Rows n) (lab : Array Nat) (s : Nat) (hs : s ≤ n)
    (hsz : R.offsets.size = n + 1)
    (hfit : startRows g lab s (baseRows R s) (n - s) ≤ R.neighbors.size) :
    (∀ k ≤ n - s, (updatecan g R lab s).offsets[s + k]! = startRows g lab s (baseRows R s) k) ∧
    (∀ k < n - s, ∀ j < g.degree lab[s + k]!,
      (updatecan g R lab s).neighbors[startRows g lab s (baseRows R s) k + j]! =
        (inverse n lab)[g.neighbor (g.offsets[lab[s + k]!]! + j)]!) ∧
    (updatecan g R lab s).offsets.size = n + 1 ∧
    (updatecan g R lab s).neighbors.size = R.neighbors.size := by
  unfold updatecan
  apply Id.of_wp_run_eq rfl (fun r : Rows n =>
    (∀ k ≤ n - s, r.offsets[s + k]! = startRows g lab s (baseRows R s) k) ∧
    (∀ k < n - s, ∀ j < g.degree lab[s + k]!,
      r.neighbors[startRows g lab s (baseRows R s) k + j]! =
        (inverse n lab)[g.neighbor (g.offsets[lab[s + k]!]! + j)]!) ∧
    r.offsets.size = n + 1 ∧ r.neighbors.size = R.neighbors.size)
  mvcgen invariants
  | inv1 => ⇓⟨cur, st⟩ => ⌜st.1.size = n + 1 ∧ st.2.1.size = R.neighbors.size ∧
      st.2.2 = startRows g lab s (baseRows R s) cur.prefix.length ∧
      (∀ k < cur.prefix.length, st.1[s + k]! = startRows g lab s (baseRows R s) k) ∧
      (∀ k < cur.prefix.length, ∀ j < g.degree lab[s + k]!,
        st.2.1[startRows g lab s (baseRows R s) k + j]! =
          (inverse n lab)[g.neighbor (g.offsets[lab[s + k]!]! + j)]!)⌝
  | inv2 _ _ _ nb0 k0 _ v _ => ⇓⟨cur, st'⟩ => ⌜st'.1.size = R.neighbors.size ∧
      st'.2 = k0 + cur.prefix.length ∧ (∀ e < k0, st'.1[e]! = nb0[e]!) ∧
      (∀ j < cur.prefix.length, st'.1[k0 + j]! = (inverse n lab)[g.neighbor (g.offsets[v]! + j)]!)⌝
  all_goals
    simp +zetaDelta only [Std.Legacy.Range.toList, Nat.add_sub_cancel,
      Nat.div_one, List.length_append, List.length_cons, List.length_nil] at *
  all_goals simp_all
  case vc4.pre => simp [baseRows]; rfl
  case vc1.step =>
    rename_i pref1 cur1 suff1 b1 _ _ _ _ _ _ hI pref cur suff b _ _ _ _ hJ hr1 hr
    have c1 := range_cursor' (s := s) (t := n) hr1
    have c2 := range_cursor' hr
    have hS1 : startRows g lab s (baseRows R s) (pref1.length + 1) =
        startRows g lab s (baseRows R s) pref1.length + g.degree lab[s + pref1.length]! := rfl
    have hle := start_mono' g lab s (baseRows R s) (show pref1.length + 1 ≤ n - s by omega)
    have hdeg : g.degree lab[s + pref1.length]! =
        g.offsets[lab[cur1]! + 1]! - g.offsets[lab[cur1]!]! := by rw [← c1.2.2]; rfl
    have hK : startRows g lab s (baseRows R s) pref1.length + pref.length < b.fst.size := by
      rw [hJ.1]; omega
    refine ⟨by omega, fun e he => ?_, fun j hj => ?_⟩
    · rw [get_setb' _ _ _ _ (by omega), ite_eq_right (by omega), hJ.2.2.1 e he]
    · rw [get_setb' _ _ _ _ (by omega)]
      by_cases hjp : j = pref.length
      · subst hjp; rw [ite_eq_left rfl, c2.2.2]
      · rw [ite_eq_right (by omega)]; exact hJ.2.2.2 j (by omega)
  case vc3.step.post.success =>
    rename_i pref cur suff b _ _ _ _ _ _ hI r _ _ hr hJ
    have c1 := range_cursor' (s := s) (t := n) hr
    have hlab : lab[cur]! = lab[s + pref.length]! := by rw [c1.2.2]
    refine ⟨by simp only [startRows]; rw [← hlab]; rfl, fun k hk => ?_, fun k hk j hj => ?_⟩
    · rw [get_setb' _ _ _ _ (by rw [hI.1]; omega)]
      by_cases hkp : k = pref.length
      · subst hkp; rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega)]; exact hI.2.2.2.1 k (by omega)
    · by_cases hkp : k = pref.length
      · subst hkp
        rw [hJ.2.2.2 j (by rw [← hlab] at hj; exact hj), hlab]
      · have hk' : k < pref.length := by omega
        have h1 : startRows g lab s (baseRows R s) (k + 1) ≤
            startRows g lab s (baseRows R s) pref.length :=
          start_mono' g lab s (baseRows R s) hk'
        have h2 : startRows g lab s (baseRows R s) (k + 1) =
            startRows g lab s (baseRows R s) k + g.degree lab[s + k]! := rfl
        rw [hJ.2.2.1 _ (by omega)]
        exact hI.2.2.2.2 k hk' j hj
  case vc5.post.success =>
    rename_i r hI
    intro k hk
    rw [get_setb' _ _ _ _ (by rw [hI.1]; omega)]
    by_cases hkn : k = n - s
    · subst hkn; rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]; exact hI.2.2.2.1 k (by omega)

/-- An entry past the kept rows lies in some rewritten row. -/
theorem row_of {n : Nat} (g : Graph n) (lab : Array Nat) (s b0 : Nat) :
    ∀ K j, b0 ≤ j → j < startRows g lab s b0 K →
      ∃ k < K, startRows g lab s b0 k ≤ j ∧ j < startRows g lab s b0 k + g.degree lab[s + k]!
  | 0, j, h1, h2 => by simp only [startRows] at h2; omega
  | K + 1, j, h1, h2 => by
    by_cases hj : j < startRows g lab s b0 K
    · obtain ⟨k, hk, h3, h4⟩ := row_of g lab s b0 K j h1 hj
      exact ⟨k, by omega, h3, h4⟩
    · exact ⟨K, by omega, by omega, h2⟩

/-- The store after `updatecan_sg`'s loops, as `CanonRowsI` of the model's result. -/
theorem upd_canon {n : Nat} (g : Graph n) (R : Rows n) (lab : Array Nat) (sr : Nat)
    (hs : sr ≤ n) (hn0 : 0 < n) (hsz : R.offsets.size = n + 1)
    (hfit : startRows g lab sr (baseRows R sr) (n - sr) ≤ R.neighbors.size)
    (hlsz : lab.size = n) (hdeg : ∀ k < n - sr, g.degree lab[sr + k]! ≤ n)
    {vv0 dv0 ev0 : Nat → Int} (hR : CanonRowsI R sr vv0 dv0 ev0) (vv dv ev : Nat → Int)
    (hv0 : ∀ i < sr, vv i = vv0 i) (hd0 : ∀ i < sr, dv i = dv0 i)
    (he0 : ∀ e < baseRows R sr, ev e = ev0 e)
    (hv : ∀ k < n - sr, vv (sr + k) = startRows g lab sr (baseRows R sr) k)
    (hd : ∀ k < n - sr, dv (sr + k) = g.degree lab[sr + k]!)
    (he : ∀ k < n - sr, ∀ j < g.degree lab[sr + k]!,
      ev (startRows g lab sr (baseRows R sr) k + j) =
        (inverse n lab)[g.neighbor (g.offsets[lab[sr + k]!]! + j)]!) :
    CanonRowsI (updatecan g R lab sr) n vv dv ev ∧ (updatecan g R lab sr).offsets.size = n + 1 ∧
      (updatecan g R lab sr).neighbors.size = R.neighbors.size := by
  obtain ⟨hU1, hU2, hU3, hU4⟩ := upd_rows g R lab sr hs hsz hfit
  obtain ⟨hB1, hB2⟩ := updatecan_before g R lab sr hs
  have hbase : (if sr = 0 then 0 else R.offsets[sr]!) = baseRows R sr := rfl
  rw [hbase] at hB2
  have hS0 : startRows g lab sr (baseRows R sr) 0 = baseRows R sr := rfl
  have hS1 : ∀ k, startRows g lab sr (baseRows R sr) (k + 1) =
      startRows g lab sr (baseRows R sr) k + g.degree lab[sr + k]! := fun _ => rfl
  have hSm : ∀ k k', k ≤ k' → startRows g lab sr (baseRows R sr) k ≤
      startRows g lab sr (baseRows R sr) k' := fun _ _ h => start_mono' g lab sr _ h
  have hrow := row_of g lab sr (baseRows R sr) (n - sr)
  generalize startRows g lab sr (baseRows R sr) = S at *
  generalize updatecan g R lab sr = U at *
  -- offsets at and after `sr`
  have hoff : ∀ i, sr ≤ i → i ≤ n → U.offsets[i]! = S (i - sr) := fun i h1 h2 => by
    have := hU1 (i - sr) (by omega); rwa [show sr + (i - sr) = i by omega] at this
  -- offsets below `sr`, and at `sr` when `sr > 0`
  have hlow : ∀ i, i ≤ sr → 0 < sr → U.offsets[i]! = R.offsets[i]! := fun i h1 h2 => by
    rcases Nat.lt_or_ge i sr with h | h
    · exact hB1 i h
    · rw [show i = sr by omega, hoff sr (Nat.le_refl _) hs, Nat.sub_self]
      rw [hS0]; simp [baseRows, show sr ≠ 0 by omega]
  have hdegU : ∀ i, sr ≤ i → i < n → U.degree i = g.degree lab[i]! := fun i h1 h2 => by
    unfold Rows.degree
    rw [hoff (i + 1) (by omega) (by omega), hoff i h1 (by omega),
      show i + 1 - sr = (i - sr) + 1 by omega]
    rw [hS1, show sr + (i - sr) = i by omega]; omega
  have hdegL : ∀ i, i < sr → U.degree i = R.degree i := fun i h => by
    unfold Rows.degree; rw [hlow (i + 1) (by omega) (by omega), hlow i (by omega) (by omega)]
  have hbaseU : baseRows U n = S (n - sr) := by
    simp only [baseRows, show n ≠ 0 by omega, ite_false]; exact hoff n hs (Nat.le_refl _)
  refine ⟨⟨Nat.le_refl _, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, ?_,
    fun i hi => ?_, fun j hj => ?_⟩, hU3, hU4⟩
  · -- mono
    rcases Nat.lt_or_ge i sr with h | h
    · rw [hlow i (by omega) (by omega), hlow (i + 1) (by omega) (by omega)]; exact hR.mono i h
    · rw [hoff i h (by omega), hoff (i + 1) (by omega) (by omega)]
      exact hSm _ _ (by omega)
  · -- v
    rcases Nat.lt_or_ge i sr with h | h
    · rw [hv0 i h, hR.v i h, hB1 i h]
    · have := hv (i - sr) (by omega); rw [show sr + (i - sr) = i by omega] at this
      rw [this, hoff i h (by omega)]
  · -- d
    rcases Nat.lt_or_ge i sr with h | h
    · rw [hd0 i h, hR.d i h, hdegL i h]
    · have := hd (i - sr) (by omega); rw [show sr + (i - sr) = i by omega] at this
      rw [this, hdegU i h hi]
  · -- e
    rw [hbaseU] at hj
    rcases Nat.lt_or_ge j (baseRows R sr) with h | h
    · rw [he0 j h, hR.e j h, hB2 j h]
    · obtain ⟨k, hk, h3, h4⟩ := hrow j h hj
      have := he k hk (j - S k) (by omega)
      rw [show S k + (j - S k) = j by omega] at this
      have h5 := hU2 k hk (j - S k) (by omega)
      rw [show S k + (j - S k) = j by omega] at h5
      rw [this, h5]
  · -- base_le
    rw [hbaseU, hU4]; exact hfit
  · -- deg
    rcases Nat.lt_or_ge i sr with h | h
    · rw [hdegL i h]; exact hR.deg i h
    · rw [hdegU i h hi]
      have := hdeg (i - sr) (by omega); rwa [show sr + (i - sr) = i by omega] at this
  · -- small
    rw [hbaseU] at hj
    rcases Nat.lt_or_ge j (baseRows R sr) with h | h
    · rw [hB2 j h]; exact hR.small j h
    · obtain ⟨k, hk, h3, h4⟩ := hrow j h hj
      have h5 := hU2 k hk (j - S k) (by omega)
      rw [show S k + (j - S k) = j by omega] at h5
      rw [h5]; exact inverse_lt hlsz hn0 _

end Track4.Sp.Fn.UpdatecanSg
