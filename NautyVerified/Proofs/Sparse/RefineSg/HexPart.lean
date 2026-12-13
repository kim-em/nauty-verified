import NautyVerified.Proofs.Sparse.RefineSg.HexSort

/-!
# The model's partition against HexGraphIso's `Sort.partition`

The model's cursors are offsets from the segment's start `x0`, its right cursors
inclusive; HexGraphIso's are absolute, its right cursors exclusive: `xa = a - x0`,
`xb = b - x0`, `xc = c - x0 - 1`, `xd = d - x0 - 1`. With the same fuel everywhere, the
scans (`scanL_rep`, `scanR_rep`) and the outer loop (`partLoop_rep`) follow
`SortC.bodyL`, `bodyR`, `bodyP` step by step.
-/

namespace NautyVerified.Sparse.RefineSg.SortRep

open NautyVerified.Sparse.RefineSg
open NautyVerified.Spec.SortC (iterF bodyL bodyR bodyP)

theorem get_swap (x : Array Nat) {i j : Nat} (k : Nat) (hi : i < x.size) (hj : j < x.size) :
    (x.swapIfInBounds i j)[k]! = if k = j then x[i]! else if k = i then x[j]! else x[k]! := by
  by_cases hk : k < x.size
  · rw [getElem!_pos _ k (by simpa using hk)]
    simp only [Array.swapIfInBounds_def, hi, hj, dite_true, Array.getElem_swap]
    by_cases h1 : k = j
    · subst h1
      by_cases h2 : k = i
      · subst h2; simp [getElem!_pos x k hk]
      · simp [h2, getElem!_pos x i hi]
    · by_cases h2 : k = i
      · subst h2; simp [h1, getElem!_pos x j hj]
      · simp [h1, h2, getElem!_pos x k hk]
  · rw [getElem!_neg _ k (by simpa using hk), getElem!_neg x k hk, if_neg (by omega), if_neg (by omega)]

theorem LabRep.swap {lab : Nat → Int} {x : Array Nat} (h : LabRep lab x) {i j : Nat}
    (hi : i < x.size) (hj : j < x.size) : LabRep (RefineSg.swap lab i j) (x.swapIfInBounds i j) := by
  intro k hk
  rw [Array.size_swapIfInBounds] at hk
  rw [get_swap x k hi hj, RefineSg.swap, upd_apply, upd_apply]
  split
  · exact h i hi
  · split
    · exact h j hj
    · exact h k hk

theorem Bnd.swap {x : Array Nat} {n : Nat} (h : Bnd x n) {i j : Nat} (hi : i < x.size) (hj : j < x.size) :
    Bnd (x.swapIfInBounds i j) n := by
  intro k hk
  rw [Array.size_swapIfInBounds] at hk
  rw [get_swap x k hi hj]
  split
  · exact h i hi
  · split
    · exact h j hj
    · exact h k hk

theorem toNat_off {x0 a : Nat} (h : x0 ≤ a) : x0 + ((a : Int) - x0).toNat = a := by omega

/-- The left scan. -/
theorem scanL_rep {y : Nat → Int} {Y : Array Nat} {n : Nat} (hk : KeyRep y Y n) (x0 v c : Nat) :
    ∀ (f : Nat) (p : Part) (x : Array Nat) (a b : Nat),
      LabRep p.lab x → Bnd x n → c ≤ x.size → x0 ≤ a → a ≤ b → b ≤ c + 1 →
      p.xa = (a : Int) - x0 → p.xb = (b : Int) - x0 → p.xc = (c : Int) - x0 - 1 →
      LabRep (scanL y x0 v f p).lab (iterF (bodyL Y v c) f (x, a, b)).1 ∧
      Bnd (iterF (bodyL Y v c) f (x, a, b)).1 n ∧
      (iterF (bodyL Y v c) f (x, a, b)).1.size = x.size ∧
      x0 ≤ (iterF (bodyL Y v c) f (x, a, b)).2.1 ∧
      (iterF (bodyL Y v c) f (x, a, b)).2.1 ≤ (iterF (bodyL Y v c) f (x, a, b)).2.2 ∧
      ((iterF (bodyL Y v c) f (x, a, b)).2.2 ≤ c ∨ (iterF (bodyL Y v c) f (x, a, b)).2.2 = b) ∧
      (scanL y x0 v f p).xa = ((iterF (bodyL Y v c) f (x, a, b)).2.1 : Int) - x0 ∧
      (scanL y x0 v f p).xb = ((iterF (bodyL Y v c) f (x, a, b)).2.2 : Int) - x0 ∧
      (scanL y x0 v f p).xc = p.xc ∧ (scanL y x0 v f p).xd = p.xd
  | 0, p, x, a, b, hl, hb, hc, h0, hab, hbc, ea, eb, ec => by
    simp only [scanL, iterF]
    exact ⟨hl, hb, by simp, h0, hab, by simp, ea, eb, by simp, by simp⟩
  | f + 1, p, x, a, b, hl, hb, hc, h0, hab, hbc, ea, eb, ec => by
    by_cases hlt : b < c
    · have hxb : x0 + p.xb.toNat = b := by rw [eb]; exact toNat_off (by omega)
      have hxa : x0 + p.xa.toNat = a := by rw [ea]; exact toNat_off h0
      have hkey : y (p.lab b).toNat = (Y[x[b]!]! : Int) := key_at hl hb hk (by omega)
      by_cases hv : Y[x[b]!]! ≤ v
      · have hB : bodyL Y v c (x, a, b) = if (Y[x[b]!]! == v) = true then
            .yield (x.swapIfInBounds a b, a + 1, b + 1) else .yield (x, a, b + 1) := by
          simp only [bodyL]
          rw [if_neg (by simp; omega)]
        have hle : p.xb ≤ p.xc := by omega
        by_cases he : Y[x[b]!]! = v
        · have hB' : bodyL Y v c (x, a, b) = .yield (x.swapIfInBounds a b, a + 1, b + 1) := by
            rw [hB, if_pos (by simp [he])]
          simp only [scanL, iterF, hB', hle, if_true, hxb, hkey, hxa]
          rw [if_pos (by omega), if_pos (by omega)]
          have := scanL_rep hk x0 v c f
            { p with lab := RefineSg.swap p.lab a b, xa := p.xa + 1, xb := p.xb + 1 }
            (x.swapIfInBounds a b) (a + 1) (b + 1)
            (hl.swap (by omega) (by omega)) (hb.swap (by omega) (by omega)) (by simp; omega)
            (by omega) (by omega) (by omega) (by simp only; omega) (by simp only; omega) ec
          simp only [Array.size_swapIfInBounds] at this
          obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := this
          exact ⟨t1, t2, t3, by omega, t5, .inl (by omega), t7, t8, t9, t10⟩
        · have hB' : bodyL Y v c (x, a, b) = .yield (x, a, b + 1) := by
            rw [hB, if_neg (by simp [he])]
          simp only [scanL, iterF, hB', hle, if_true, hxb, hkey]
          rw [if_pos (by omega), if_neg (by omega)]
          obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ :=
            scanL_rep hk x0 v c f { p with xb := p.xb + 1 } x a (b + 1) hl hb hc h0 (by omega)
              (by omega) ea (by simp only; omega) ec
          exact ⟨t1, t2, t3, t4, t5, .inl (by omega), t7, t8, t9, t10⟩
      · have hB : bodyL Y v c (x, a, b) = .done (x, a, b) := by
          simp only [bodyL]; rw [if_pos (by simp; omega)]
        have hle : p.xb ≤ p.xc := by omega
        simp only [scanL, iterF, hB, hle, if_true, hxb, hkey]
        rw [if_neg (by omega)]
        exact ⟨hl, hb, by simp, h0, hab, by simp, ea, eb, by simp, by simp⟩
    · have hB : bodyL Y v c (x, a, b) = .done (x, a, b) := by
        simp only [bodyL]; rw [if_pos (by simp; omega)]
      have hle : ¬ p.xb ≤ p.xc := by omega
      simp only [scanL, iterF, hB, hle, if_false]
      exact ⟨hl, hb, by simp, h0, hab, by simp, ea, eb, by simp, by simp⟩

/-- The right scan. -/
theorem scanR_rep {y : Nat → Int} {Y : Array Nat} {n : Nat} (hk : KeyRep y Y n) (x0 v b : Nat) :
    ∀ (f : Nat) (p : Part) (x : Array Nat) (c d : Nat),
      LabRep p.lab x → Bnd x n → d ≤ x.size → x0 ≤ b → b ≤ c + 1 → c ≤ d →
      p.xb = (b : Int) - x0 → p.xc = (c : Int) - x0 - 1 → p.xd = (d : Int) - x0 - 1 →
      LabRep (scanR y x0 v f p).lab (iterF (bodyR Y v b) f (x, c, d)).1 ∧
      Bnd (iterF (bodyR Y v b) f (x, c, d)).1 n ∧
      (iterF (bodyR Y v b) f (x, c, d)).1.size = x.size ∧
      b ≤ (iterF (bodyR Y v b) f (x, c, d)).2.1 + 1 ∧ (iterF (bodyR Y v b) f (x, c, d)).2.1 ≤ c ∧
      (iterF (bodyR Y v b) f (x, c, d)).2.1 ≤ (iterF (bodyR Y v b) f (x, c, d)).2.2 ∧
      (iterF (bodyR Y v b) f (x, c, d)).2.2 ≤ d ∧
      (scanR y x0 v f p).xc = ((iterF (bodyR Y v b) f (x, c, d)).2.1 : Int) - x0 - 1 ∧
      (scanR y x0 v f p).xd = ((iterF (bodyR Y v b) f (x, c, d)).2.2 : Int) - x0 - 1 ∧
      (scanR y x0 v f p).xa = p.xa ∧ (scanR y x0 v f p).xb = p.xb
  | 0, p, x, c, d, hl, hb, hd, h0, hbc, hcd, eb, ec, ed => by
    simp only [scanR, iterF]
    exact ⟨hl, hb, by simp, hbc, Nat.le_refl _, hcd, by simp, ec, ed, by simp, by simp⟩
  | f + 1, p, x, c, d, hl, hb, hd, h0, hbc, hcd, eb, ec, ed => by
    by_cases hlt : b < c
    · have hxc : x0 + p.xc.toNat = c - 1 := by rw [ec]; omega
      have hxd : x0 + p.xd.toNat = d - 1 := by rw [ed]; omega
      have hkey : y (p.lab (c - 1)).toNat = (Y[x[c - 1]!]! : Int) := key_at hl hb hk (by omega)
      have hle : p.xc ≥ p.xb := by omega
      by_cases hv : v ≤ Y[x[c - 1]!]!
      · have hB : bodyR Y v b (x, c, d) = if (Y[x[c - 1]!]! == v) = true then
            .yield (x.swapIfInBounds (c - 1) (d - 1), c - 1, d - 1) else .yield (x, c - 1, d) := by
          simp only [bodyR]
          rw [if_neg (by simp; omega)]
        by_cases he : Y[x[c - 1]!]! = v
        · have hB' : bodyR Y v b (x, c, d) = .yield (x.swapIfInBounds (c - 1) (d - 1), c - 1, d - 1) := by
            rw [hB, if_pos (by simp [he])]
          simp only [scanR, iterF, hB', hle, if_true, hxc, hkey, hxd]
          rw [if_pos (by omega), if_pos (by omega)]
          have := scanR_rep hk x0 v b f
            { p with lab := RefineSg.swap p.lab (c - 1) (d - 1), xd := p.xd - 1, xc := p.xc - 1 }
            (x.swapIfInBounds (c - 1) (d - 1)) (c - 1) (d - 1)
            (hl.swap (by omega) (by omega)) (hb.swap (by omega) (by omega)) (by simp; omega)
            h0 (by omega) (by omega) eb (by simp only; omega) (by simp only; omega)
          simp only [Array.size_swapIfInBounds] at this
          obtain ⟨t1, t2, t3, t4, t4', t5, t6, t7, t8, t9, t10⟩ := this
          exact ⟨t1, t2, t3, t4, by omega, t5, by omega, t7, t8, t9, t10⟩
        · have hB' : bodyR Y v b (x, c, d) = .yield (x, c - 1, d) := by
            rw [hB, if_neg (by simp [he])]
          simp only [scanR, iterF, hB', hle, if_true, hxc, hkey]
          rw [if_pos (by omega), if_neg (by omega)]
          obtain ⟨t1, t2, t3, t4, t4', t5, t6, t7, t8, t9, t10⟩ :=
            scanR_rep hk x0 v b f { p with xc := p.xc - 1 } x (c - 1) d hl hb hd h0 (by omega)
              (by omega) eb (by simp only; omega) ed
          exact ⟨t1, t2, t3, t4, by omega, t5, t6, t7, t8, t9, t10⟩
      · have hB : bodyR Y v b (x, c, d) = .done (x, c, d) := by
          simp only [bodyR]; rw [if_pos (by simp; omega)]
        simp only [scanR, iterF, hB, hle, if_true, hxc, hkey]
        rw [if_neg (by omega)]
        exact ⟨hl, hb, by simp, hbc, Nat.le_refl _, hcd, by simp, ec, ed, by simp, by simp⟩
    · have hB : bodyR Y v b (x, c, d) = .done (x, c, d) := by
        simp only [bodyR]; rw [if_pos (by simp; omega)]
      have hle : ¬ p.xc ≥ p.xb := by omega
      simp only [scanR, iterF, hB, hle, if_false]
      exact ⟨hl, hb, by simp, hbc, Nat.le_refl _, hcd, by simp, ec, ed, by simp, by simp⟩

/-- The partition's outer loop. -/
theorem partLoop_rep {y : Nat → Int} {Y : Array Nat} {n : Nat} (hk : KeyRep y Y n) (x0 nn v : Nat) :
    ∀ (f : Nat) (p : Part) (x : Array Nat) (a b c d : Nat),
      LabRep p.lab x → Bnd x n → d ≤ x.size → x0 ≤ a → a ≤ b → b ≤ c + 1 → c ≤ d → b ≤ d →
      p.xa = (a : Int) - x0 → p.xb = (b : Int) - x0 → p.xc = (c : Int) - x0 - 1 →
      p.xd = (d : Int) - x0 - 1 →
      LabRep (partLoop y x0 nn v f p).lab (iterF (bodyP Y v nn) f (x, a, b, c, d)).1 ∧
      Bnd (iterF (bodyP Y v nn) f (x, a, b, c, d)).1 n ∧
      (iterF (bodyP Y v nn) f (x, a, b, c, d)).1.size = x.size ∧
      x0 ≤ (iterF (bodyP Y v nn) f (x, a, b, c, d)).2.1 ∧
      (iterF (bodyP Y v nn) f (x, a, b, c, d)).2.1 ≤ (iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.1 ∧
      (iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.1 ≤ (iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.2.1 + 1 ∧
      (iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.2.1 ≤ (iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.2.2 ∧
      (iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.2.2 ≤ d ∧
      (iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.1 ≤ (iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.2.2 ∧
      (partLoop y x0 nn v f p).xa = ((iterF (bodyP Y v nn) f (x, a, b, c, d)).2.1 : Int) - x0 ∧
      (partLoop y x0 nn v f p).xb = ((iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.1 : Int) - x0 ∧
      (partLoop y x0 nn v f p).xc = ((iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.2.1 : Int) - x0 - 1 ∧
      (partLoop y x0 nn v f p).xd = ((iterF (bodyP Y v nn) f (x, a, b, c, d)).2.2.2.2 : Int) - x0 - 1
  | 0, p, x, a, b, c, d, hl, hb, hd, h0, hab, hbc, hcd, hbd, ea, eb, ec, ed => by
    simp only [partLoop, iterF]
    exact ⟨hl, hb, by simp, h0, hab, hbc, hcd, Nat.le_refl _, hbd, ea, eb, ec, ed⟩
  | f + 1, p, x, a, b, c, d, hl, hb, hd, h0, hab, hbc, hcd, hbd, ea, eb, ec, ed => by
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ :=
      scanL_rep hk x0 v c nn p x a b hl hb (by omega) h0 hab hbc ea eb ec
    generalize hL : iterF (bodyL Y v c) nn (x, a, b) = L at l1 l2 l3 l4 l5 l6 l7 l8
    obtain ⟨x1, a1, b1⟩ := L
    simp only at l1 l2 l3 l4 l5 l6 l7 l8
    generalize hp1 : scanL y x0 (v : Int) nn p = p1 at l1 l7 l8 l9 l10
    obtain ⟨r1, r2, r3, r4, r4', r5, r6, r7, r8, r9, r10⟩ :=
      scanR_rep hk x0 v b1 nn p1 x1 c d l1 l2 (by omega) (by omega) (by omega) hcd l8
        (by rw [l9, ec]) (by rw [l10, ed])
    generalize hR : iterF (bodyR Y v b1) nn (x1, c, d) = R at r1 r2 r3 r4 r4' r5 r6 r7 r8
    have hRi := NautyVerified.Spec.SortC.scanR_inv Y v b1 nn x1 c d (by omega) hcd
    rw [hR] at hRi
    obtain ⟨x2, c2, d2⟩ := R
    simp only at hRi
    simp only at r1 r2 r3 r4 r4' r5 r6 r7 r8
    generalize hp2 : scanR y x0 (v : Int) nn p1 = p2 at r1 r7 r8 r9 r10
    have hB : bodyP Y v nn (x, a, b, c, d) = if b1 ≥ c2 then .done (x2, a1, b1, c2, d2)
        else .yield (x2.swapIfInBounds b1 (c2 - 1), a1, b1 + 1, c2 - 1, d2) := by
      simp only [bodyP, hL, hR]
    simp only [partLoop, hp1, hp2]
    by_cases hs : b1 ≥ c2
    · rw [if_pos hs] at hB
      simp only [iterF, hB]
      rw [if_pos (by omega)]
      exact ⟨r1, r2, by omega, l4, l5, by omega, r5, r6, by omega, by rw [r9, l7], by rw [r10, l8], r7, r8⟩
    · rw [if_neg hs] at hB
      simp only [iterF, hB]
      rw [if_neg (by omega)]
      have hxb : x0 + p2.xb.toNat = b1 := by rw [r10, l8]; omega
      have hxc : x0 + p2.xc.toNat = c2 - 1 := by rw [r7]; omega
      rw [hxb, hxc]
      have := partLoop_rep hk x0 nn v f { p2 with lab := RefineSg.swap p2.lab b1 (c2 - 1), xb := p2.xb + 1, xc := p2.xc - 1 } (x2.swapIfInBounds b1 (c2 - 1)) a1 (b1 + 1) (c2 - 1) d2
        (r1.swap (i := b1) (j := c2 - 1) (by omega) (by omega)) (r2.swap (i := b1) (j := c2 - 1) (by omega) (by omega)) (by simp; omega) l4 (by omega)
        (by omega) (by omega) (by omega) (by show p2.xa = _; rw [r9, l7]) (by show p2.xb + 1 = _; rw [r10, l8]; omega)
        (by show p2.xc - 1 = _; rw [r7]; omega) (by show p2.xd = _; rw [r8])
      simp only [Array.size_swapIfInBounds] at this
      obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t8', t9, t10, t11, t12⟩ := this
      exact ⟨t1, t2, by omega, t4, t5, t6, t7, by omega, t8', t9, t10, t11, t12⟩

end NautyVerified.Sparse.RefineSg.SortRep
