import Track4.Fn.T3Refine.State

/-!
# D16-WE2 (`t3_we`): the pure facts

`t3_we` (iteration 16) enters a two-word cell walk when the window has `wn ≥ 3` words and its
interior words `workset[wlo + k]`, `0 < k < wn - 1`, are zero. Each count is then the popcount of
the two end words only (`we_win`). This holds for any graph: it uses only the workset, and
assumes no symmetry of `g`.
-/

namespace Track3.Refine

/-- The interior words of the window `[wlo, wlo + wn)` are zero. -/
def WeZero (ws : Nat → BitVec 64) (wlo wn : Nat) : Prop :=
  ∀ k, 0 < k → k + 1 < wn → ws (wlo + k) = 0

/-- The window sum over the first `j` words (as `ncPS7`, without its layout instance). -/
def wePS (P : TP) (ws : Nat → BitVec 64) (wlo v j : Nat) : Nat :=
  ((List.range j).map fun k => (ws (wlo + k) &&& P.gw (P.M * v + wlo + k)).cpop.toNat).sum

theorem wePS_succ (P : TP) (ws : Nat → BitVec 64) (wlo v j : Nat) :
    wePS P ws wlo v (j + 1) = wePS P ws wlo v j + (ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop.toNat := by
  simp [wePS, List.range_succ]

/-- The window sum over the first `j` words, `1 ≤ j < wn`, is the first word's when the interior
words are zero. -/
theorem we_ps_first (P : TP) (ws : Nat → BitVec 64) (wlo wn v : Nat) (hz : WeZero ws wlo wn) :
    ∀ j, 0 < j → j < wn →
      wePS P ws wlo v j = (ws wlo &&& P.gw (P.M * v + wlo)).cpop.toNat
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 1, _, _ => by simp [wePS]
  | j + 2, _, hj => by
    rw [wePS_succ, we_ps_first P ws wlo wn v hz (j + 1) (by omega) (by omega),
      hz (j + 1) (by omega) (by omega)]
    simp

/-- **The window popcount is the sum of the two end words** when the interior words are zero
(`wn ≥ 2`). -/
theorem we_win (P : TP) (ws : Nat → BitVec 64) (wlo wn v : Nat) (hw : 2 ≤ wn)
    (hz : WeZero ws wlo wn) :
    winCount P.par ws wlo wn v =
      (ws wlo &&& P.gw (P.M * v + wlo)).cpop.toNat +
        (ws (wlo + (wn - 1)) &&& P.gw (P.M * v + wlo + (wn - 1))).cpop.toNat := by
  have e : winCount P.par ws wlo wn v = wePS P ws wlo v wn := rfl
  obtain ⟨w, rfl⟩ : ∃ w, wn = w + 1 := ⟨wn - 1, by omega⟩
  rw [e, wePS_succ, we_ps_first P ws wlo (w + 1) v hz w (by omega) (by omega)]
  simp only [Nat.add_sub_cancel]

/-- The count of `v` into a window splitter with zero interior words. -/
theorem we_vcount (P : TP) (ws : Nat → BitVec 64) (sp : Spl) (v : Nat) (hp : sp.pair = false)
    (hw : 2 ≤ sp.wn) (hz : WeZero ws sp.wlo sp.wn) :
    vcount P.par ws sp v =
      (ws sp.wlo &&& P.gw (P.M * v + sp.wlo)).cpop.toNat +
        (ws (sp.wlo + (sp.wn - 1)) &&& P.gw (P.M * v + sp.wlo + (sp.wn - 1))).cpop.toNat := by
  simp only [vcount, hp, Bool.false_eq_true, ↓reduceIte]
  exact we_win P ws sp.wlo sp.wn v hw hz

/-- The two-word count is at most 128. -/
theorem we_two_le (a b : BitVec 64) : a.cpop.toNat + b.cpop.toNat ≤ 128 := by
  have := BitVec.toNat_cpop_le a; have := BitVec.toNat_cpop_le b; omega

/-- The interior check `.Lwe_ck` (`rcx` from `-wn + 1` to `-1`): if the words `1 .. j - 1` are zero
and word `j` (`j + 1 = wn`) is reached, the interior is zero. -/
theorem weZero_of (ws : Nat → BitVec 64) (wlo wn : Nat)
    (h : ∀ k, 0 < k → k < wn - 1 → ws (wlo + k) = 0) : WeZero ws wlo wn :=
  fun k hk hk' => h k hk (by omega)

/-- One step of the check: word `j` zero extends the zero prefix. -/
theorem we_ck_step (ws : Nat → BitVec 64) (wlo j : Nat)
    (h : ∀ k, 0 < k → k < j → ws (wlo + k) = 0) (hj : ws (wlo + j) = 0) :
    ∀ k, 0 < k → k < j + 1 → ws (wlo + k) = 0 := by
  intro k hk hk'
  rcases Nat.lt_or_ge k j with h' | h'
  · exact h k hk h'
  · rw [show k = j by omega]; exact hj

end Track3.Refine
