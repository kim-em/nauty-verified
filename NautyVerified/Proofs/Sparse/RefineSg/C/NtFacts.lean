import NautyVerified.Proofs.Sparse.RefineSg.C.Temps

/-!
# Model facts for the nontrivial division of a hit cell

Facts about the model alone (`ntCell` and its loops) that the C proof (`C/NtCell.lean`)
needs: the index bounds every loop keeps (`LabOK`, `DivOK`, `PartOK`, `StkOK`), the exits
of the partition's scans, and `ntCell_inv`: one cell's nontrivial division keeps `Inv` and
the hit cells.
-/

namespace NautyVerified.Proofs.RefineSg

open NautyVerified.Word
open NautyVerified.Sparse.RefineSg (Par St upd swap i32 mash Div Part)

section
variable {P : Par}

theorem nt_upd {α : Type} (f : Nat → α) (i : Nat) (x : α) (j : Nat) :
    upd f i x j = if j = i then x else f j := rfl

theorem nt_mash_lt (l : Nat) (i : Int) : mash l i < 32768 := by
  unfold mash; omega

/-- `lab` maps `[0, n)` into `[0, n)` and holds `int`s. -/
def LabOK (n : Nat) (lab : Nat → Int) : Prop := (∀ i < n, 0 ≤ lab i ∧ lab i < n) ∧ ∀ i, InInt (lab i)

theorem LabOK.upd {n : Nat} {lab : Nat → Int} (h : LabOK n lab) (hn : n < 2147483648) (c : Nat)
    {x : Int} (h0 : 0 ≤ x) (h1 : x < n) : LabOK n (Sparse.RefineSg.upd lab c x) :=
  ⟨fun i hi => by rw [nt_upd]; split
                  · exact ⟨h0, h1⟩
                  · exact h.1 i hi,
   fun i => by rw [nt_upd]; split
               · constructor <;> omega
               · exact h.2 i⟩

/-- `lab[c] = lab[d]` for `d < n`. -/
theorem LabOK.mv {n : Nat} {lab : Nat → Int} (h : LabOK n lab) (hn : n < 2147483648) (c : Nat)
    {d : Nat} (hd : d < n) : LabOK n (Sparse.RefineSg.upd lab c (lab d)) :=
  h.upd hn c (h.1 d hd).1 (h.1 d hd).2

theorem LabOK.swap {n : Nat} {lab : Nat → Int} (h : LabOK n lab) (hn : n < 2147483648)
    {p q : Nat} (hp : p < n) (hq : q < n) : LabOK n (Sparse.RefineSg.swap lab p q) :=
  (h.mv hn p hq).upd hn q (h.1 p hp).1 (h.1 p hp).2

/-! ## `sameRun` -/

theorem sameRun_ge (lab ptn hits : Nat → Int) (w1 : Int) :
    ∀ g v, v ≤ Sparse.RefineSg.sameRun P lab ptn hits w1 g v := by
  intro g
  induction g with
  | zero => intro v; exact Nat.le_refl _
  | succ g ih =>
    intro v
    simp only [Sparse.RefineSg.sameRun]
    split
    · exact Nat.le_trans (Nat.le_succ v) (ih (v + 1))
    · exact Nat.le_refl _

theorem sameRun_le {lab ptn hits : Nat → Int} {w1 : Int} (hlast : ptn (P.n - 1) ≤ P.level) :
    ∀ g v, 1 ≤ v → v ≤ P.n → Sparse.RefineSg.sameRun P lab ptn hits w1 g v ≤ P.n := by
  intro g
  induction g with
  | zero => intro v _ h; exact h
  | succ g ih =>
    intro v h1 h2
    simp only [Sparse.RefineSg.sameRun]
    split
    · rename_i hc
      have : v ≠ P.n := fun e => by subst e; exact absurd hc.1 (by omega)
      exact ih (v + 1) (by omega) (by omega)
    · exact h2

/-! ## `divScan` -/

/-- One step of the division's scan at `j`. -/
def divStep (hits : Nat → Int) (j : Nat) (s : Div) : Div :=
  let lj := s.lab j
  let w3 := hits lj.toNat
  if w3 = s.w1 then
    let lab := upd s.lab j (s.lab s.v3)
    let lab := upd lab s.v3 (lab s.v2)
    { s with lab := upd lab s.v2 lj, v2 := s.v2 + 1, v3 := s.v3 + 1 }
  else if w3 = s.w2 then
    { s with lab := upd (upd s.lab j (s.lab s.v3)) s.v3 lj, v3 := s.v3 + 1 }
  else if w3 < s.w1 then
    let lab := upd s.lab j (s.lab s.v2)
    let lab := upd lab s.v2 (lab s.v1)
    { s with lab := upd lab s.v1 lj, v3 := s.v2 + 1, v2 := s.v1 + 1, w2 := s.w1, w1 := w3 }
  else if w3 < s.w2 then
    { s with lab := upd (upd s.lab j (s.lab s.v2)) s.v2 lj, v3 := s.v2 + 1, w2 := w3 }
  else s

theorem divScan_succ (ptn hits : Nat → Int) (f j : Nat) (s : Div) :
    Sparse.RefineSg.divScan P ptn hits (f + 1) j s =
      if ptn j > P.level then Sparse.RefineSg.divScan P ptn hits f (j + 1) (divStep hits j s)
      else (divStep hits j s, j + 1) := rfl

/-- The division's state before the step at `j`. -/
structure DivOK (n v1 j : Nat) (d : Div) : Prop where
  e1 : d.v1 = v1
  v12 : v1 < d.v2
  v23 : d.v2 ≤ d.v3
  v3j : d.v3 ≤ j
  lab : LabOK n d.lab
  w1 : InInt d.w1
  w2 : InInt d.w2

theorem divStep_ok {n v1 j : Nat} (hn : n < 2147483648) {hits : Nat → Int} (hh : ∀ i, InInt (hits i))
    {d : Div} (h : DivOK n v1 j d) (hj : j < n) : DivOK n v1 (j + 1) (divStep hits j d) := by
  have hl := h.lab
  have q2 : d.v2 < n := by have := h.v23; have := h.v3j; omega
  have q3 : d.v3 < n := by have := h.v3j; omega
  have q1 : d.v1 < n := by have := h.v12; have := h.e1; omega
  unfold divStep
  dsimp only
  split
  · exact ⟨h.e1, by have := h.v12; dsimp only; omega, by have := h.v23; dsimp only; omega,
      by have := h.v3j; dsimp only; omega,
      ((hl.mv hn j q3).mv hn d.v3 q2).upd hn _ (hl.1 j hj).1 (hl.1 j hj).2, h.w1, h.w2⟩
  · split
    · exact ⟨h.e1, h.v12, by have := h.v23; dsimp only; omega, by have := h.v3j; dsimp only; omega,
        (hl.mv hn j q3).upd hn _ (hl.1 j hj).1 (hl.1 j hj).2, h.w1, h.w2⟩
    · split
      · exact ⟨h.e1, by dsimp only; rw [h.e1]; omega, by dsimp only; have := h.v12; rw [h.e1] at *; omega,
          by dsimp only; have := h.v23; have := h.v3j; omega,
          ((hl.mv hn j q2).mv hn d.v2 q1).upd hn _ (hl.1 j hj).1 (hl.1 j hj).2, hh _, h.w1⟩
      · split
        · exact ⟨h.e1, h.v12, by dsimp only; omega, by dsimp only; have := h.v23; have := h.v3j; omega,
            (hl.mv hn j q2).upd hn _ (hl.1 j hj).1 (hl.1 j hj).2, h.w1, hh _⟩
        · exact ⟨h.e1, h.v12, h.v23, by have := h.v3j; omega, hl, h.w1, h.w2⟩

theorem divScan_ok {ptn hits : Nat → Int} (hn : P.n < 2147483648) (hh : ∀ i, InInt (hits i))
    (hlast : ptn (P.n - 1) ≤ P.level) {v1 : Nat} :
    ∀ g j (d : Div), j < P.n → P.n - j ≤ g → DivOK P.n v1 j d →
      DivOK P.n v1 (Sparse.RefineSg.divScan P ptn hits g j d).2 (Sparse.RefineSg.divScan P ptn hits g j d).1 ∧
      j < (Sparse.RefineSg.divScan P ptn hits g j d).2 ∧ (Sparse.RefineSg.divScan P ptn hits g j d).2 ≤ P.n := by
  intro g
  induction g with
  | zero => intro j d hj hg; omega
  | succ g ih =>
    intro j d hj hg h
    rw [divScan_succ]
    have h1 := divStep_ok hn hh h hj (hits := hits)
    split
    · rename_i hc
      have hj1 : j + 1 < P.n := by
        rcases Nat.lt_or_ge (j + 1) P.n with e | e
        · exact e
        · have : j = P.n - 1 := by omega
          subst this; omega
      have := ih (j + 1) _ hj1 (by omega) h1
      exact ⟨this.1, by omega, this.2.2⟩
    · exact ⟨h1, by simp, by simp; omega⟩

/-! ## `cst` -/

/-- `cst` maps `[0, n)` into `[0, n]` and holds `int`s. -/
def CstOK (n : Nat) (cst : Nat → Int) : Prop := (∀ i < n, 0 ≤ cst i ∧ cst i ≤ n) ∧ ∀ i, InInt (cst i)

theorem CstOK.upd {n : Nat} {cst : Nat → Int} (h : CstOK n cst) (hn : n < 2147483648) (c : Nat)
    {x : Int} (h0 : 0 ≤ x) (h1 : x ≤ n) : CstOK n (Sparse.RefineSg.upd cst c x) :=
  ⟨fun i hi => by rw [nt_upd]; split
                  · exact ⟨h0, h1⟩
                  · exact h.1 i hi,
   fun i => by rw [nt_upd]; split
               · constructor <;> omega
               · exact h.2 i⟩

theorem cst_updN {n : Nat} (hn : n < 2147483648) {c : Nat → Int} (x : Nat) (h : CstOK n c) :
    CstOK n (upd c x n) := h.upd hn x (by omega) (Int.le_refl _)

theorem setRun_ok {n : Nat} (hn : n < 2147483648) (lab : Nat → Int) {v2 v3 : Nat} (hv : v2 ≤ n) :
    ∀ f k (cst : Nat → Int), CstOK n cst → CstOK n (Sparse.RefineSg.setRun lab v2 v3 f k cst) := by
  intro f
  induction f with
  | zero => intro k cst h; exact h
  | succ f ih =>
    intro k cst h
    simp only [Sparse.RefineSg.setRun]
    split
    · exact ih _ _ (h.upd hn _ (x := (v2 : Int)) (by omega) (by omega))
    · exact h

theorem fragRun_ok {n : Nat} (hn : n < 2147483648) (lab hits : Nat → Int) {jm1 l : Nat} {w3 : Int}
    (hl : l ≤ n) : ∀ f k (cst : Nat → Int), CstOK n cst →
      CstOK n (Sparse.RefineSg.fragRun lab hits jm1 l w3 f k cst).2 ∧
      k ≤ (Sparse.RefineSg.fragRun lab hits jm1 l w3 f k cst).1 ∧
      (k ≤ jm1 → (Sparse.RefineSg.fragRun lab hits jm1 l w3 f k cst).1 ≤ jm1) := by
  intro f
  induction f with
  | zero => intro k cst h; exact ⟨h, Nat.le_refl _, id⟩
  | succ f ih =>
    intro k cst h
    simp only [Sparse.RefineSg.fragRun]
    split
    · rename_i hc
      have := ih (k + 1) _ (h.upd hn (lab (k + 1)).toNat (x := (l : Int)) (by omega) (by omega))
      exact ⟨this.1, by omega, fun _ => this.2.2 (by omega)⟩
    · exact ⟨h, Nat.le_refl _, id⟩

/-! ## The sort -/

theorem insShift_ok {n : Nat} (hn : n < 2147483648) (y : Nat → Int) (x0 : Nat) (t : Int) :
    ∀ f j (lab : Nat → Int), LabOK n lab → x0 + j < n →
      LabOK n (Sparse.RefineSg.insShift y x0 t f j lab).2 ∧ (Sparse.RefineSg.insShift y x0 t f j lab).1 ≤ j := by
  intro f
  induction f with
  | zero => intro j lab h hj; exact ⟨h, Nat.le_refl _⟩
  | succ f ih =>
    intro j lab h hj
    simp only [Sparse.RefineSg.insShift]
    split
    · have h1 := h.mv hn (x0 + j) (d := x0 + j - 1) (by omega)
      split
      · exact ⟨h1, Nat.zero_le _⟩
      · have := ih (j - 1) _ h1 (by omega)
        exact ⟨this.1, by omega⟩
    · exact ⟨h, Nat.le_refl _⟩

theorem insSort_ok {n : Nat} (hn : n < 2147483648) (y : Nat → Int) {x0 nn : Nat} (hs : x0 + nn ≤ n) :
    ∀ f i (lab : Nat → Int), LabOK n lab → LabOK n (Sparse.RefineSg.insSort y x0 nn f i lab) := by
  intro f
  induction f with
  | zero => intro i lab h; exact h
  | succ f ih =>
    intro i lab h
    simp only [Sparse.RefineSg.insSort]
    split
    · rename_i hi
      have r := insShift_ok hn y x0 (y (lab (x0 + i)).toNat) i i lab h (by omega)
      exact ih _ _ (r.1.upd hn _ (h.1 (x0 + i) (by omega)).1 (h.1 (x0 + i) (by omega)).2)
    · exact h

/-- The partition's state: cursors in their segment. -/
structure PartOK (n x0 nn : Nat) (p : Part) : Prop where
  lab : LabOK n p.lab
  seg : x0 + nn ≤ n
  a0 : 0 ≤ p.xa
  ab : p.xa ≤ p.xb
  bc : p.xb ≤ p.xc + 1
  cd : p.xc ≤ p.xd
  dn : p.xd ≤ (nn : Int) - 1

/-- The left scan's exit, kept by the right scan. -/
def PbL (y : Nat → Int) (x0 : Nat) (v : Int) (p : Part) : Prop :=
  p.xb > p.xc ∨ y (p.lab (x0 + p.xb.toNat)).toNat > v

theorem scanL_ok {n : Nat} (hn : n < 2147483648) (y : Nat → Int) (x0 nn : Nat) (v : Int) :
    ∀ (f : Nat) (p : Part), PartOK n x0 nn p → p.xc + 1 - p.xb ≤ f →
      PartOK n x0 nn (Sparse.RefineSg.scanL y x0 v f p) ∧ (Sparse.RefineSg.scanL y x0 v f p).xc = p.xc ∧
      (Sparse.RefineSg.scanL y x0 v f p).xd = p.xd ∧ p.xb ≤ (Sparse.RefineSg.scanL y x0 v f p).xb ∧
      PbL y x0 v (Sparse.RefineSg.scanL y x0 v f p) := by
  intro f
  induction f with
  | zero => intro p h hf; exact ⟨h, rfl, rfl, Int.le_refl _, .inl (by simp only [Sparse.RefineSg.scanL]; omega)⟩
  | succ f ih =>
    intro p h hf
    have := h.a0; have := h.ab; have := h.bc; have := h.cd; have := h.dn; have := h.seg
    simp only [Sparse.RefineSg.scanL]
    split
    · rename_i hbc
      split
      · rename_i hkv
        by_cases he : y (p.lab (x0 + p.xb.toNat)).toNat = v
        · simp only [he, if_true]
          have r := ih { p with lab := Sparse.RefineSg.swap p.lab (x0 + p.xa.toNat) (x0 + p.xb.toNat), xa := p.xa + 1, xb := p.xb + 1 }
            ⟨h.lab.swap hn (by omega) (by omega), h.seg, by dsimp only; omega, by dsimp only; omega,
              by dsimp only; omega, h.cd, h.dn⟩ (by dsimp only; omega)
          exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2.1; dsimp only at this; omega, r.2.2.2.2⟩
        · simp only [he, if_false]
          have r := ih { p with xb := p.xb + 1 }
            ⟨h.lab, h.seg, h.a0, by dsimp only; omega, by dsimp only; omega, h.cd, h.dn⟩ (by dsimp only; omega)
          exact ⟨r.1, r.2.1, r.2.2.1, by have := r.2.2.2.1; dsimp only at this; omega, r.2.2.2.2⟩
      · rename_i hkv
        exact ⟨h, rfl, rfl, Int.le_refl _, .inr (by omega)⟩
    · exact ⟨h, rfl, rfl, Int.le_refl _, .inl (by omega)⟩

theorem scanR_ok {n : Nat} (hn : n < 2147483648) (y : Nat → Int) (x0 nn : Nat) (v : Int) :
    ∀ (f : Nat) (p : Part), PartOK n x0 nn p → p.xc + 1 - p.xb ≤ f → PbL y x0 v p →
      PartOK n x0 nn (Sparse.RefineSg.scanR y x0 v f p) ∧ (Sparse.RefineSg.scanR y x0 v f p).xa = p.xa ∧
      (Sparse.RefineSg.scanR y x0 v f p).xb = p.xb ∧
      ((Sparse.RefineSg.scanR y x0 v f p).xc < p.xb ∨
        y ((Sparse.RefineSg.scanR y x0 v f p).lab (x0 + (Sparse.RefineSg.scanR y x0 v f p).xc.toNat)).toNat < v) ∧
      PbL y x0 v (Sparse.RefineSg.scanR y x0 v f p) := by
  intro f
  induction f with
  | zero => intro p h hf hb; exact ⟨h, rfl, rfl, .inl (by simp only [Sparse.RefineSg.scanR]; omega), hb⟩
  | succ f ih =>
    intro p h hf hb
    have := h.a0; have := h.ab; have := h.bc; have := h.cd; have := h.dn; have := h.seg
    simp only [Sparse.RefineSg.scanR]
    split
    · rename_i hbc
      have hbv : y (p.lab (x0 + p.xb.toNat)).toNat > v := by
        rcases hb with hb | hb
        · omega
        · exact hb
      split
      · rename_i hkv
        by_cases he : y (p.lab (x0 + p.xc.toNat)).toNat = v
        · simp only [he, if_true]
          have hne : p.xb ≠ p.xc := fun e => by rw [e] at hbv; omega
          have hpb : PbL y x0 v { p with lab := Sparse.RefineSg.swap p.lab (x0 + p.xc.toNat) (x0 + p.xd.toNat), xd := p.xd - 1, xc := p.xc - 1 } := by
            right
            dsimp only
            rw [Sparse.RefineSg.swap, nt_upd, nt_upd, if_neg (by omega), if_neg (by omega)]
            exact hbv
          have r := ih { p with lab := Sparse.RefineSg.swap p.lab (x0 + p.xc.toNat) (x0 + p.xd.toNat), xd := p.xd - 1, xc := p.xc - 1 }
            ⟨h.lab.swap hn (by omega) (by omega), h.seg, h.a0, h.ab, by dsimp only; omega,
              by dsimp only; omega, by dsimp only; omega⟩ (by dsimp only; omega) hpb
          exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩
        · simp only [he, if_false]
          have r := ih { p with xc := p.xc - 1 }
            ⟨h.lab, h.seg, h.a0, h.ab, by dsimp only; omega, by dsimp only; omega, h.dn⟩
            (by dsimp only; omega) (.inr hbv)
          exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩
      · rename_i hkv
        exact ⟨h, rfl, rfl, .inr (by omega), hb⟩
    · exact ⟨h, rfl, rfl, .inl (by omega), hb⟩

/-- One round of the partition loop: the two scans. -/
def scans (y : Nat → Int) (x0 nn : Nat) (v : Int) (p : Part) : Part :=
  Sparse.RefineSg.scanR y x0 v nn (Sparse.RefineSg.scanL y x0 v nn p)

theorem scans_ok {n : Nat} (hn : n < 2147483648) (y : Nat → Int) (x0 nn : Nat) (v : Int) {p : Part}
    (h : PartOK n x0 nn p) :
    PartOK n x0 nn (scans y x0 nn v p) ∧ p.xb ≤ (scans y x0 nn v p).xb ∧
      ((scans y x0 nn v p).xb ≤ (scans y x0 nn v p).xc → (scans y x0 nn v p).xb < (scans y x0 nn v p).xc) := by
  have := h.a0; have := h.ab; have := h.bc; have := h.cd; have := h.dn
  have l := scanL_ok hn y x0 nn v nn p h (by omega)
  have := l.1.a0; have := l.1.ab; have := l.1.bc; have := l.1.cd; have := l.1.dn
  have r := scanR_ok hn y x0 nn v nn _ l.1 (by omega) l.2.2.2.2
  unfold scans
  refine ⟨r.1, by rw [r.2.2.1]; exact l.2.2.2.1, fun hle => ?_⟩
  rcases r.2.2.2.2 with hb | hb
  · omega
  · rcases r.2.2.2.1 with hc | hc
    · rw [r.2.2.1] at hle; omega
    · rw [r.2.2.1] at hle hb
      rcases Int.lt_or_eq_of_le hle with e | e
      · rw [r.2.2.1]; exact e
      · rw [← e] at hc; omega

theorem partLoop_succ (y : Nat → Int) (x0 nn : Nat) (v : Int) (f : Nat) (p : Part) :
    Sparse.RefineSg.partLoop y x0 nn v (f + 1) p =
      if (scans y x0 nn v p).xb > (scans y x0 nn v p).xc then scans y x0 nn v p
      else Sparse.RefineSg.partLoop y x0 nn v f
        { scans y x0 nn v p with
          lab := Sparse.RefineSg.swap (scans y x0 nn v p).lab (x0 + (scans y x0 nn v p).xb.toNat)
            (x0 + (scans y x0 nn v p).xc.toNat),
          xb := (scans y x0 nn v p).xb + 1, xc := (scans y x0 nn v p).xc - 1 } := rfl

theorem partLoop_ok {n : Nat} (hn : n < 2147483648) (y : Nat → Int) (x0 nn : Nat) (v : Int) :
    ∀ (f : Nat) (p : Part), PartOK n x0 nn p → (nn : Int) + 1 - p.xb ≤ f →
      PartOK n x0 nn (Sparse.RefineSg.partLoop y x0 nn v f p) ∧
      (Sparse.RefineSg.partLoop y x0 nn v f p).xb = (Sparse.RefineSg.partLoop y x0 nn v f p).xc + 1 := by
  intro f
  induction f with
  | zero =>
    intro p h hf
    have := h.bc; have := h.cd; have := h.dn
    omega
  | succ f ih =>
    intro p h hf
    obtain ⟨h1, h2, h3⟩ := scans_ok hn y x0 nn v h
    have := h1.a0; have := h1.ab; have := h1.bc; have := h1.cd; have := h1.dn; have := h1.seg
    rw [partLoop_succ]
    split
    · exact ⟨h1, by omega⟩
    · rename_i hgt
      have hlt := h3 (by omega)
      exact ih _ ⟨h1.lab.swap hn (by omega) (by omega), h1.seg, h1.a0, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, h1.dn⟩ (by dsimp only; omega)

theorem swapRun_ok {n : Nat} (hn : n < 2147483648) (p q : Nat) :
    ∀ k i (lab : Nat → Int), LabOK n lab → p + i + k ≤ n → q + i + k ≤ n →
      LabOK n (Sparse.RefineSg.swapRun p q k i lab) := by
  intro k
  induction k with
  | zero => intro i lab h _ _; exact h
  | succ k ih =>
    intro i lab h h1 h2
    simp only [Sparse.RefineSg.swapRun]
    exact ih _ _ (h.swap hn (by omega) (by omega)) (by omega) (by omega)

/-- The sort's stack: `top` segments within `[0, n)`, and `int`s. -/
def StkOK (n : Nat) (stk : Nat → Int) (top : Nat) : Prop :=
  (∀ t < top, 0 ≤ stk (2 * t) ∧ 0 ≤ stk (2 * t + 1) ∧ stk (2 * t) + stk (2 * t + 1) ≤ n) ∧ ∀ i, InInt (stk i)

theorem StkOK.push {n : Nat} (hn : n < 2147483648) {stk : Nat → Int} {top : Nat} (h : StkOK n stk top)
    {off len : Int} (h0 : 0 ≤ off) (h1 : 0 ≤ len) (h2 : off + len ≤ n) :
    StkOK n (Sparse.RefineSg.upd (Sparse.RefineSg.upd stk (2 * top) off) (2 * top + 1) len) (top + 1) := by
  refine ⟨fun t ht => ?_, fun i => ?_⟩
  · simp only [nt_upd]
    by_cases e : t = top
    · subst e; simp only [if_true, if_neg (show 2 * t ≠ 2 * t + 1 by omega)]; omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact h.1 t (by omega)
  · simp only [nt_upd]
    split
    · constructor <;> omega
    · split
      · constructor <;> omega
      · exact h.2 i

theorem pushIf_ok {n : Nat} (hn : n < 2147483648) {st : Option ((Nat → Int) × Nat)} {off len : Int}
    (hst : ∀ stk top, st = some (stk, top) → StkOK n stk top)
    (h0 : 0 ≤ off) (h1 : 0 ≤ len) (h2 : off + len ≤ n) :
    ∀ stk top, Sparse.RefineSg.pushIf st off len = some (stk, top) → StkOK n stk top := by
  intro stk top he
  rcases st with _ | ⟨stk0, top0⟩
  · simp [Sparse.RefineSg.pushIf] at he
  · have := hst _ _ rfl
    simp only [Sparse.RefineSg.pushIf, Sparse.RefineSg.push] at he
    split at he
    · split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact this.push hn h0 h1 h2
      · cases he
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact this

/-- The partition's cursors at its end, from the model's `partStep`. -/
theorem partStep_ok {n : Nat} (hn : n < 2147483648) (y : Nat → Int) {x0 nn : Nat} (hs : x0 + nn ≤ n)
    (hnn : 0 < nn)
    {lab stk : Nat → Int} {top : Nat} (hl : LabOK n lab) (hS : StkOK n stk top)
    {r : (Nat → Int) × (Nat → Int) × Nat} (he : Sparse.RefineSg.partStep y x0 nn lab stk top = some r) :
    LabOK n r.1 ∧ StkOK n r.2.1 r.2.2 := by
  unfold Sparse.RefineSg.partStep at he
  dsimp only at he
  generalize hp : Sparse.RefineSg.partLoop y x0 nn (Sparse.RefineSg.pivot y lab x0 nn) (nn + 1)
    ⟨lab, 0, 0, nn - 1, nn - 1⟩ = p at he
  obtain ⟨h1, h2⟩ := partLoop_ok hn y x0 nn (Sparse.RefineSg.pivot y lab x0 nn) (nn + 1)
    ⟨lab, 0, 0, nn - 1, nn - 1⟩ ⟨hl, hs, Int.le_refl _, Int.le_refl _, by dsimp only; omega, Int.le_refl _,
      Int.le_refl _⟩ (by dsimp only; omega)
  rw [hp] at h1 h2
  have := h1.a0; have := h1.ab; have := h1.bc; have := h1.cd; have := h1.dn
  generalize hs1 : (if p.xb - p.xa > p.xa then p.xa else p.xb - p.xa) = s1 at he
  generalize hs2 : (if p.xd - p.xc > (nn : Int) - 1 - p.xd then (nn : Int) - 1 - p.xd else p.xd - p.xc) = s2 at he
  have q1 : 0 ≤ s1 ∧ s1 ≤ p.xa ∧ s1 ≤ p.xb - p.xa := by rw [← hs1]; split <;> omega
  have q2 : 0 ≤ s2 ∧ s2 ≤ p.xd - p.xc ∧ s2 ≤ (nn : Int) - 1 - p.xd := by rw [← hs2]; split <;> omega
  have L1 := swapRun_ok hn x0 (x0 + (p.xb - s1).toNat) s1.toNat 0 p.lab h1.lab (by omega) (by omega)
  have L2 := swapRun_ok hn (x0 + p.xb.toNat) (x0 + nn - s2.toNat) s2.toNat 0 _ L1 (by omega) (by omega)
  have P0 : ∀ stk0 top0, some (stk, top) = some (stk0, top0) → StkOK n stk0 top0 := by
    intro stk0 top0 e; simp only [Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact hS
  have hA : ∀ stk0 top0, Sparse.RefineSg.pushIf (some (stk, top)) (x0 : Int) (p.xb - p.xa) = some (stk0, top0) →
      StkOK n stk0 top0 := pushIf_ok hn P0 (by omega) (by omega) (by omega)
  have hB : ∀ stk0 top0, Sparse.RefineSg.pushIf (some (stk, top)) ((x0 : Int) + ((nn : Int) - (p.xd - p.xc)))
      (p.xd - p.xc) = some (stk0, top0) → StkOK n stk0 top0 := pushIf_ok hn P0 (by omega) (by omega) (by omega)
  have hAB := pushIf_ok hn hA (off := (x0 : Int) + ((nn : Int) - (p.xd - p.xc))) (len := p.xd - p.xc)
    (by omega) (by omega) (by omega)
  have hBA := pushIf_ok hn hB (off := (x0 : Int)) (len := p.xb - p.xa) (by omega) (by omega) (by omega)
  have key : ∀ (L : Nat → Int) (q : Option ((Nat → Int) × Nat)), LabOK n L →
      (∀ stk0 top0, q = some (stk0, top0) → StkOK n stk0 top0) →
      q.map (fun x => match x with | (stk, top) => (L, stk, top)) = some r → LabOK n r.1 ∧ StkOK n r.2.1 r.2.2 := by
    intro L q hL hq e
    rcases q with _ | ⟨stk1, top1⟩
    · cases e
    · simp only [Option.map_some, Option.some.injEq] at e
      subst e
      exact ⟨hL, hq _ _ rfl⟩
  by_cases hbd : p.xb - p.xa > p.xd - p.xc
  · rw [if_pos hbd] at he
    exact key _ _ L2 hAB he
  · rw [if_neg hbd] at he
    exact key _ _ L2 hBA he

theorem sortLoop_ok {n : Nat} (hn : n < 2147483648) (y : Nat → Int) :
    ∀ f (lab stk : Nat → Int) (top : Nat), LabOK n lab → StkOK n stk top →
      ∀ {r : (Nat → Int) × (Nat → Int)}, Sparse.RefineSg.sortLoop y f (lab, stk, top) = some r →
      LabOK n r.1 ∧ ∀ i, InInt (r.2 i) := by
  intro f
  induction f with
  | zero =>
    intro lab stk top hl hS r he
    cases top with
    | zero => simp only [Sparse.RefineSg.sortLoop, Option.some.injEq] at he; subst he; exact ⟨hl, hS.2⟩
    | succ t => simp [Sparse.RefineSg.sortLoop] at he
  | succ f ih =>
    intro lab stk top hl hS r he
    cases top with
    | zero => simp only [Sparse.RefineSg.sortLoop, Option.some.injEq] at he; subst he; exact ⟨hl, hS.2⟩
    | succ t =>
      simp only [Sparse.RefineSg.sortLoop] at he
      have ht := hS.1 t (by omega)
      have hS' : StkOK n stk t := ⟨fun t' h' => hS.1 t' (by omega), hS.2⟩
      have hs : (stk (2 * t)).toNat + (stk (2 * t + 1)).toNat ≤ n := by omega
      split at he
      · exact ih _ _ _ (insSort_ok hn y hs _ _ _ hl) hS' he
      · rename_i h11
        split at he
        · cases he
        · rename_i st hst
          obtain ⟨g1, g2⟩ := partStep_ok hn y hs (by omega) hl hS' hst
          exact ih _ _ _ g1 g2 he

theorem sortIndirect_ok {n : Nat} (hn : n < 2147483648) (y : Nat → Int) {lab stk : Nat → Int} {x len : Nat}
    (hl : LabOK n lab) (hstk : ∀ i, InInt (stk i)) (hs : x + len ≤ n)
    {r : (Nat → Int) × (Nat → Int)} (he : Sparse.RefineSg.sortIndirect y lab stk x len = some r) :
    LabOK n r.1 ∧ ∀ i, InInt (r.2 i) := by
  unfold Sparse.RefineSg.sortIndirect at he
  split at he
  · refine sortLoop_ok hn y _ _ _ _ hl ?_ he
    have hS : StkOK n stk 0 := ⟨fun t h => absurd h (by omega), hstk⟩
    exact hS.push hn (off := (x : Int)) (len := (len : Int)) (by omega) (by omega) (by omega)
  · simp only [Option.some.injEq] at he; subst he; exact ⟨hl, hstk⟩

theorem cst_setRun {n : Nat} (hn : n < 2147483648) (lab : Nat → Int) {v2 v3 : Nat} (hv : v2 ≤ n) (f k : Nat)
    {c : Nat → Int} (h : CstOK n c) : CstOK n (Sparse.RefineSg.setRun lab v2 v3 f k c) :=
  setRun_ok hn lab hv f k c h

/-! ## `Inv` through the division -/

theorem Inv.wCst {s : St} (h : Inv P s) {c : Nat → Int} (hc : CstOK P.n c) : Inv P { s with cst := c } :=
  { h with cst := hc.1, cstI := hc.2 }

theorem Inv.wLab {s : St} (h : Inv P s) {l : Nat → Int} (hl : LabOK P.n l) : Inv P { s with lab := l } :=
  { h with lab := hl.1, labI := hl.2 }

theorem Inv.wPtn (hD : Dims P) {s : St} (h : Inv P s) (k : Nat) :
    Inv P { s with ptn := upd s.ptn k P.level } :=
  { h with
    ptn := fun j => by show InInt (upd s.ptn k P.level j); rw [nt_upd]; split
                       · exact hD.lev
                       · exact h.ptn j
    last := by show upd s.ptn k P.level (P.n - 1) ≤ P.level; rw [nt_upd]; split
               · exact Int.le_refl _
               · exact h.last }

theorem Inv.wNc {s : St} (h : Inv P s) (x : Int) : Inv P { s with numcells := i32 x } :=
  { h with nc := by show InInt (i32 x); unfold i32; omega }

theorem Inv.wCode {s : St} (h : Inv P s) {l : Nat} (hl : l < 2 ^ 63) : Inv P { s with longcode := l } :=
  { h with code := hl }

theorem Inv.wMash {s : St} (h : Inv P s) (i : Int) : Inv P { s with longcode := mash s.longcode i } :=
  h.wCode (by have := nt_mash_lt s.longcode i; omega)

theorem Inv.wStk {s : St} (h : Inv P s) {k : Nat → Int} (hk : ∀ i, InInt (k i)) : Inv P { s with stk := k } :=
  { h with stk := hk }

theorem Inv.wAct (hn : P.n < 2147483648) {s : St} (h : Inv P s) (a : Nat → BitVec 64) (i : Nat) {x : Int}
    (h0 : 0 ≤ x) (h1 : x < P.n) : Inv P { s with active := a, act := upd s.act i x } :=
  { h with
    act := fun j hj => by show 0 ≤ upd s.act i x j ∧ upd s.act i x j < P.n; rw [nt_upd]; split
                          · exact ⟨h0, h1⟩
                          · exact h.act j hj
    actI := fun j => by show InInt (upd s.act i x j); rw [nt_upd]; split
                        · constructor <;> omega
                        · exact h.actI j }

theorem Inv.of_eqs (hD : Dims P) {s : St} (h : Inv P s) {t : St} (k : Nat) (hl : LabOK P.n t.lab)
    (hc : CstOK P.n t.cst) (hp : t.ptn = upd s.ptn k P.level) (hnc : InInt t.numcells)
    (hcode : t.longcode < 2 ^ 63) (e1 : t.act = s.act) (e2 : t.hits = s.hits) (e3 : t.hcl = s.hcl)
    (e4 : t.nactive = s.nactive) (e5 : t.mv1 = s.mv1) (e6 : t.mv2 = s.mv2) (e7 : t.vm1 = s.vm1)
    (e8 : t.vm2 = s.vm2) (e9 : t.stk = s.stk) : Inv P t where
  ptn := by rw [hp]; exact (h.wPtn hD k).ptn
  last := by rw [hp]; exact (h.wPtn hD k).last
  lab := hl.1
  labI := hl.2
  cst := hc.1
  cstI := hc.2
  hits := by rw [e2]; exact h.hits
  hcl := by rw [e3]; exact h.hcl
  act := by rw [e1, e4]; exact h.act
  actI := by rw [e1]; exact h.actI
  nact := by rw [e4]; exact h.nact
  nc := hnc
  mv1 := by rw [e5]; exact h.mv1
  mv2 := by rw [e6]; exact h.mv2
  vm1 := by rw [e7]; exact h.vm1
  vm2 := by rw [e8]; exact h.vm2
  stk := by rw [e9]; exact h.stk
  code := hcode

theorem Inv.enq (hn : P.n < 2147483648) {s t : St} (h : Inv P s) {x : Nat} (hx : x < P.n)
    (he : Sparse.RefineSg.enqueue P s x = some t) : Inv P t ∧ t.hcl = s.hcl ∧ t.nactive = s.nactive + 1 := by
  unfold Sparse.RefineSg.enqueue at he
  split at he
  · rename_i hna
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨{ h with
      act := fun j hj => by
        show 0 ≤ upd s.act s.nactive x j ∧ upd s.act s.nactive x j < P.n
        rw [nt_upd]; split
        · omega
        · exact h.act j (by have : j < s.nactive + 1 := hj; omega)
      actI := fun j => by show InInt (upd s.act s.nactive x j); rw [nt_upd]; split
                          · constructor <;> omega
                          · exact h.actI j
      nact := by show s.nactive + 1 ≤ P.n; omega }, rfl, rfl⟩
  · cases he

theorem pushSmaller_inv (hn : P.n < 2147483648) {s t : St} (h : Inv P s) {v1 v2 v3 : Nat}
    (h1 : v1 < P.n) (h2 : v2 < P.n) (he : Sparse.RefineSg.pushSmaller P v1 v2 v3 s = some t) :
    Inv P t ∧ t.hcl = s.hcl := by
  unfold Sparse.RefineSg.pushSmaller at he
  have := h.enq hn (x := if v2 - v1 ≤ v3 - v2 ∧ !Sparse.RefineSg.isElt s.active v1 then v1 else v2)
    (by split <;> omega) he
  exact ⟨this.1, this.2.1⟩

theorem frags_inv (hD : Dims P) {jm1 : Nat} (hj : jm1 < P.n) :
    ∀ f (s : St) (k : Nat) (bs bp : Int), Inv P s → ∀ {r : St × Nat × Int × Int},
      Sparse.RefineSg.frags P jm1 f (s, k, bs, bp) = some r → Inv P r.1 ∧ r.1.hcl = s.hcl := by
  have hn : P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  intro f
  induction f with
  | zero => intro s k bs bp h r he; simp only [Sparse.RefineSg.frags, Option.some.injEq] at he; subst he; exact ⟨h, rfl⟩
  | succ f ih =>
    intro s k bs bp h r he
    simp only [Sparse.RefineSg.frags] at he
    split at he
    · rename_i hk
      split at he
      · cases he
      · rename_i s1 hs1
        have h0 := (h.wPtn hD k).wNc (s.numcells + 1)
        obtain ⟨h1, e1, -⟩ := h0.enq hn (x := k + 1) (by omega) hs1
        have h2 := h1.wMash (s1.hits (s1.lab (k + 1)).toNat)
        have hc := fragRun_ok hn s1.lab s1.hits (jm1 := jm1) (l := k + 1) (w3 := s1.hits (s1.lab (k + 1)).toNat)
          (by omega) (jm1 - (k + 1)) (k + 1) s1.cst ⟨h1.cst, h1.cstI⟩
        try dsimp only at he
        generalize hfr : Sparse.RefineSg.fragRun s1.lab s1.hits jm1 (k + 1) (s1.hits (s1.lab (k + 1)).toNat)
          (jm1 - (k + 1)) (k + 1) s1.cst = fr at he hc
        obtain ⟨k2, c2⟩ := fr
        dsimp only at he hc
        have h3 := h2.wCst (hc.1.upd hn (s1.lab (k + 1)).toNat
          (x := if ((k2 : Int) - (k + 1 : Nat) + 1) = 1 then (P.n : Int) else ((k + 1 : Nat) : Int))
          (by split <;> omega) (by split <;> omega))
        have := ih _ _ _ _ h3 he
        exact ⟨this.1, this.2.trans e1⟩
    · simp only [Option.some.injEq] at he; subst he; exact ⟨h, rfl⟩

theorem extra_inv (hD : Dims P) {s t : St} (h : Inv P s) {v1 v2 v3 j : Nat} (h1 : v1 < P.n)
    (h2 : v2 < P.n) (h3 : v3 ≤ j) (hj : j ≤ P.n) (hj0 : 0 < j)
    (he : Sparse.RefineSg.extra P v1 v2 v3 j s = some t) : Inv P t ∧ t.hcl = s.hcl := by
  have hn : P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  unfold Sparse.RefineSg.extra at he
  dsimp only at he
  split at he
  · cases he
  · rename_i lab stk hsrt
    obtain ⟨g1, g2⟩ := sortIndirect_ok hn s.hits ⟨h.lab, h.labI⟩ h.stk (by omega : v3 + (j - v3) ≤ P.n) hsrt
    have h0 := ((h.wMash v3).wLab g1).wStk g2
    split at he
    · cases he
    · rename_i s1 hs1
      obtain ⟨i1, e1, -⟩ := h0.enq hn h2 hs1
      have key : ∀ (q : Int × Int × St), Inv P q.2.2 → q.2.2.hcl = s1.hcl →
          (match Sparse.RefineSg.frags P (j - 1) (j - v3) (q.2.2, v3 - 1, q.2.1, q.1) with
            | none => none
            | some (s, _, _, bigpos) =>
              if bigpos ≥ 0 ∧ (!Sparse.RefineSg.isElt s.active v1) = true then
                some { s with active := Sparse.RefineSg.addElt (Sparse.RefineSg.delElt s.active (s.act bigpos.toNat).toNat) v1,
                              act := upd s.act bigpos.toNat ↑v1 }
              else some s) = some t → Inv P t ∧ t.hcl = s.hcl := by
        intro q hq eq he
        split at he
        · cases he
        · rename_i s2 k2 bs2 bp2 hf
          obtain ⟨f1, f2⟩ := frags_inv hD (jm1 := j - 1) (by omega) _ _ _ _ _ hq hf
          have ehcl : s2.hcl = s.hcl := f2.trans (eq.trans e1)
          split at he
          · simp only [Option.some.injEq] at he
            subst he
            exact ⟨f1.wAct hn _ _ (by omega) (by omega), ehcl⟩
          · simp only [Option.some.injEq] at he
            subst he
            exact ⟨f1, ehcl⟩
      by_cases hc : v2 - v1 ≥ v3 - v2
      · rw [if_pos hc] at he
        exact key ((-1 : Int), ((v2 - v1 : Nat) : Int), s1) i1 rfl he
      · rw [if_neg hc] at he
        exact key (((s1.nactive : Int) - 1), ((v3 - v2 : Nat) : Int),
          { s1 with longcode := mash s1.longcode (v3 - v2 : Nat) }) (i1.wMash _) rfl he

theorem ntCell_inv (hD : Dims P) {s : St} (hI : Inv P s) {v1 : Nat} (hv : v1 < P.n) {t : St}
    (ht : Sparse.RefineSg.ntCell P v1 s = some t) : Inv P t ∧ t.hcl = s.hcl := by
  have hn : P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  unfold Sparse.RefineSg.ntCell at ht
  dsimp only at ht
  generalize hv2 : Sparse.RefineSg.sameRun P s.lab s.ptn s.hits (s.hits (s.lab v1).toNat) (P.n - v1) (v1 + 1) = v2 at ht
  have q1 : v1 + 1 ≤ v2 := hv2 ▸ sameRun_ge _ _ _ _ _ _
  have q2 : v2 ≤ P.n := hv2 ▸ sameRun_le hI.last _ _ (by omega) (by omega)
  have h0 := hI.wMash v1
  split at ht
  · simp only [Option.some.injEq] at ht; subst ht; exact ⟨h0, rfl⟩
  · rename_i hp
    have q3 : v2 < P.n := by
      rcases Nat.lt_or_ge v2 P.n with e | e
      · exact e
      · have : v2 = P.n := by omega
        subst this; exact absurd hI.last hp
    obtain ⟨d1, d2, d3⟩ := divScan_ok (P := P) (ptn := s.ptn) hn hI.hits hI.last (v1 := v1) (P.n - v2) v2
      ⟨s.lab, v1, v2, v2, s.hits (s.lab v1).toNat, Sparse.RefineSg.infinity⟩ q3 (Nat.le_refl _)
      ⟨rfl, by dsimp only; omega, Nat.le_refl _, Nat.le_refl _, ⟨hI.lab, hI.labI⟩, hI.hits _,
        by show InInt Sparse.RefineSg.infinity; unfold Sparse.RefineSg.infinity; decide⟩
    generalize hds : Sparse.RefineSg.divScan P s.ptn s.hits (P.n - v2) v2
      ⟨s.lab, v1, v2, v2, s.hits (s.lab v1).toNat, Sparse.RefineSg.infinity⟩ = ds at ht d1 d2 d3
    obtain ⟨r, j⟩ := ds
    dsimp only at ht d1 d2 d3
    have := d1.v12; have := d1.v23; have := d1.v3j; have ev1 := d1.e1
    have hA := (h0.wLab d1.lab).wMash r.w1 |>.wMash r.v2
    split at ht
    · simp only [Option.some.injEq] at ht; subst ht; exact ⟨hA, rfl⟩
    · rename_i hjv
      have c0 : CstOK P.n s.cst := ⟨hI.cst, hI.cstI⟩
      have hv2n : r.v2 < P.n := by omega
      have hj0 : 0 < j := by omega
      split at ht
      · split at ht <;> split at ht <;> refine (pushSmaller_inv (v1 := r.v1) (v2 := r.v2) (v3 := r.v3) hn ?_ (by omega) hv2n ht).imp id (fun e => e.trans rfl)
        all_goals
          refine Inv.of_eqs hD hI (r.v2 - 1) d1.lab ?_ rfl (by dsimp only; unfold i32; omega)
            (by dsimp only; have := nt_mash_lt (mash (mash s.longcode v1) r.w1) r.v2; omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl
          dsimp only
          repeat (first | exact c0 | apply cst_updN hn | apply cst_setRun hn _ (by omega))
      · split at ht <;> split at ht <;> refine (extra_inv (v1 := r.v1) (v2 := r.v2) (v3 := r.v3) (j := j) hD ?_ (by omega) hv2n (by omega) d3 hj0 ht).imp id (fun e => e.trans rfl)
        all_goals
          refine Inv.of_eqs hD hI (r.v2 - 1) d1.lab ?_ rfl (by dsimp only; unfold i32; omega)
            (by dsimp only; have := nt_mash_lt (mash (mash s.longcode v1) r.w1) r.v2; omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl
          dsimp only
          repeat (first | exact c0 | apply cst_updN hn | apply cst_setRun hn _ (by omega))
end

end NautyVerified.Proofs.RefineSg
