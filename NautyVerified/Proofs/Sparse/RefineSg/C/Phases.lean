import NautyVerified.Proofs.Sparse.RefineSg.C.Entry
import NautyVerified.Proofs.Sparse.RefineSg.C.NtFacts

/-!
# The splitter in phases, and the model facts the C proof needs

`step` is `selectSt` (the splitter off the queue), `delSt` (its bit, `MASH`),
`reset1St`/`reset2St` (`RESETMARKS`), `hitsSt` (the hit pass), `shellSt` (the shellsort
and `MASH(hitcells)`) and `divide` (`step_eq`, by `rfl`).

The `*_inv`/`*_facts` lemmas are facts about the model alone that the C proof uses: that
every phase keeps `Inv`, and the bounds the next phase indexes with.
-/

namespace NautyVerified.Proofs.RefineSg

open NautyVerified.Sparse.RefineSg

def selectSt (P : Par) (s : St) : Nat × Bool × St :=
  match firstTrivial P s with
  | some i => ((s.act i).toNat, true, { s with act := upd s.act i (s.act (s.nactive - 1)), nactive := s.nactive - 1 })
  | none =>
    let isplit := (s.act (s.nactive - 1)).toNat
    (isplit, decide (s.ptn isplit ≤ P.level), { s with nactive := s.nactive - 1 })

def delSt (isplit : Nat) (s : St) : St :=
  { s with active := delElt s.active isplit, longcode := mash s.longcode isplit }

def reset1St (P : Par) (s : St) : St :=
  { s with vm1 := (resetMarks P.vm1sz s.vm1 s.mv1).1, mv1 := (resetMarks P.vm1sz s.vm1 s.mv1).2 }

def reset2St (P : Par) (s : St) : St :=
  { s with vm2 := (resetMarks P.vm2sz s.vm2 s.mv2).1, mv2 := (resetMarks P.vm2sz s.vm2 s.mv2).2 }

def hitsSt (P : Par) (triv : Bool) (isplit : Nat) (s : St) : Option (St × Nat) :=
  if triv then
    let s := reset2St P s
    let x := (s.lab isplit).toNat
    trivHits P (P.d x).toNat (P.v x) (s, 0)
  else cellHits P (P.n - isplit) isplit (s, 0)

def shellSt (r : St × Nat) : St :=
  { r.1 with hcl := shellsort r.1.hcl r.2, longcode := mash r.1.longcode r.2 }

/-- The hit pass's input: the selected splitter, its bit cleared and the marks reset. -/
def preHits (P : Par) (s : St) : St := reset1St P (delSt (selectSt P s).1 (selectSt P s).2.2)

theorem step_eq (P : Par) (s : St) : step P s =
    match hitsSt P (selectSt P s).2.1 (selectSt P s).1 (preHits P s) with
    | none => none
    | some (s', hc) => divide P (selectSt P s).2.1 hc 0 hc (shellSt (s', hc)) := by
  unfold step hitsSt preHits selectSt delSt reset1St reset2St shellSt
  cases firstTrivial P s <;> dsimp only <;>
    (cases resetMarks P.vm1sz _ _; dsimp only) <;> (try cases resetMarks P.vm2sz _ _) <;> rfl

/-! ## Model facts -/

section
variable {P : Par} {s : St}

theorem select_facts (hD : Dims P) (hI : Inv P s) (hg : 0 < s.nactive) :
    (selectSt P s).1 < P.n ∧ Inv P (selectSt P s).2.2 ∧ (selectSt P s).2.2.numcells = s.numcells := by
  have hna := hI.nact
  have hl := hI.act (s.nactive - 1) (by omega)
  unfold selectSt
  cases h : firstTrivial P s with
  | some i =>
    have hi : i < s.nactive := by
      unfold firstTrivial at h
      have := List.mem_range.1 (List.mem_of_find?_eq_some h); omega
    have ha := hI.act i hi
    refine ⟨by simp only; omega, ?_, rfl⟩
    exact { hI with
      act := fun k hk => by
        simp only [upd] at hk ⊢
        split
        · exact hl
        · exact hI.act k (by omega)
      actI := fun k => by
        simp only [upd]; split
        · exact hI.actI _
        · exact hI.actI _
      nact := by simp only; omega }
  | none =>
    refine ⟨by simp only; omega, ?_, rfl⟩
    exact { hI with
      act := fun k hk => hI.act k (by simp only at hk; omega)
      nact := by simp only; omega }

theorem del_inv (hD : Dims P) (hI : Inv P s) (i : Nat) : Inv P (delSt i s) :=
  { hI with code := by have := mash_lt s.longcode i; simp only [delSt]; omega }

theorem reset1_inv (hD : Dims P) (hI : Inv P s) : Inv P (reset1St P s) := by
  have hm := hI.mv1
  unfold reset1St resetMarks
  by_cases h : s.mv1 ≥ 32000
  · rw [if_pos h]
    exact { hI with
      mv1 := by dsimp only; decide
      vm1 := fun i => by
        dsimp only; split
        · decide
        · exact hI.vm1 i }
  · rw [if_neg h]
    exact { hI with mv1 := by dsimp only; omega }

theorem reset2_inv (hD : Dims P) (hI : Inv P s) : Inv P (reset2St P s) := by
  have hm := hI.mv2
  unfold reset2St resetMarks
  by_cases h : s.mv2 ≥ 32000
  · rw [if_pos h]
    exact { hI with
      mv2 := by dsimp only; decide
      vm2 := fun i => by
        dsimp only; split
        · decide
        · exact hI.vm2 i }
  · rw [if_neg h]
    exact { hI with mv2 := by dsimp only; omega }

/-- The trivial pass keeps the scalars. -/
theorem trivHits_scal (P : Par) : ∀ k p (s : St) hc {r : St × Nat}, trivHits P k p (s, hc) = some r →
    r.1.nactive = s.nactive ∧ r.1.numcells = s.numcells ∧ r.1.mv1 = s.mv1 ∧ r.1.mv2 = s.mv2 ∧
      r.1.longcode = s.longcode := by
  intro k
  induction k with
  | zero => intro p s hc r h; simp only [trivHits, Option.some.injEq] at h; subst h; simp
  | succ k ih =>
    intro p s hc r h
    simp only [trivHits] at h
    split at h
    · split at h
      · have := ih (p + 1) _ (hc + 1) h; exact this
      · cases h
    · have := ih (p + 1) _ hc h; exact this

/-- The shellsort only moves values within `[0, len)`. -/
theorem shellShift_pres (R : Int → Prop) {h len : Nat} (hh : 0 < h) (v : Int) :
    ∀ f j (x : Nat → Int), j < len → (∀ k < len, R (x k)) →
      (shellShift h v f j x).1 ≤ j ∧ (∀ k < len, R ((shellShift h v f j x).2 k)) ∧
        ∀ k, len ≤ k → (shellShift h v f j x).2 k = x k := by
  intro f
  induction f with
  | zero => intro j x _ hx; exact ⟨Nat.le_refl _, hx, fun _ _ => rfl⟩
  | succ f ih =>
    intro j x hj hx
    simp only [shellShift]
    split
    · rename_i hc
      have hx' : ∀ k < len, R (upd x j (x (j - h)) k) := fun k hk => by
        simp only [upd]; split
        · exact hx _ (by omega)
        · exact hx k hk
      obtain ⟨h1, h2, h3⟩ := ih (j - h) _ (by omega) hx'
      refine ⟨by omega, h2, fun k hk => ?_⟩
      rw [h3 k hk]; simp only [upd]; rw [if_neg (by omega)]
    · exact ⟨Nat.le_refl _, hx, fun _ _ => rfl⟩

theorem shellPass_pres (R : Int → Prop) {h len : Nat} (hh : 0 < h) :
    ∀ f i (x : Nat → Int), (∀ k < len, R (x k)) →
      (∀ k < len, R (shellPass h len f i x k)) ∧ ∀ k, len ≤ k → shellPass h len f i x k = x k := by
  intro f
  induction f with
  | zero => intro i x hx; exact ⟨hx, fun _ _ => rfl⟩
  | succ f ih =>
    intro i x hx
    simp only [shellPass]
    split
    · rename_i hi
      obtain ⟨h1, h2, h3⟩ := shellShift_pres R hh (x i) (i / h + 1) i x hi hx
      have hx' : ∀ k < len, R (upd (shellShift h (x i) (i / h + 1) i x).2
          (shellShift h (x i) (i / h + 1) i x).1 (x i) k) := fun k hk => by
        simp only [upd]; split
        · exact hx i hi
        · exact h2 k hk
      obtain ⟨g1, g2⟩ := ih (i + 1) _ hx'
      refine ⟨g1, fun k hk => ?_⟩
      rw [g2 k hk]; simp only [upd]; rw [if_neg (by omega)]; exact h3 k hk
    · exact ⟨hx, fun _ _ => rfl⟩

theorem shellPasses_pres (R : Int → Prop) {len : Nat} :
    ∀ f h (x : Nat → Int), (∀ k < len, R (x k)) →
      (∀ k < len, R (shellPasses len f h x k)) ∧ ∀ k, len ≤ k → shellPasses len f h x k = x k := by
  intro f
  induction f with
  | zero => intro h x hx; exact ⟨hx, fun _ _ => rfl⟩
  | succ f ih =>
    intro h x hx
    simp only [shellPasses]
    split
    · rename_i hh
      obtain ⟨h1, h2⟩ := shellPass_pres R hh len h x hx
      obtain ⟨g1, g2⟩ := ih (h / 3) _ h1
      exact ⟨g1, fun k hk => (g2 k hk).trans (h2 k hk)⟩
    · exact ⟨hx, fun _ _ => rfl⟩

theorem shellsort_pres (R : Int → Prop) {len : Nat} {x : Nat → Int} (hx : ∀ k < len, R (x k)) :
    (∀ k < len, R (shellsort x len k)) ∧ ∀ k, len ≤ k → shellsort x len k = x k :=
  shellPasses_pres R _ _ x hx

theorem shell_facts (hD : Dims P) {r : St × Nat} (hI : Inv P r.1) (hc : r.2 ≤ P.n)
    (hcl : ∀ i < r.2, 0 ≤ r.1.hcl i ∧ r.1.hcl i < P.n) :
    Inv P (shellSt r) ∧ ∀ i < r.2, 0 ≤ (shellSt r).hcl i ∧ (shellSt r).hcl i < P.n := by
  have hn : P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  obtain ⟨h1, h2⟩ := shellsort_pres (fun v => 0 ≤ v ∧ v < P.n) hcl
  refine ⟨{ hI with
    hcl := fun k => by
      show NautyVerified.Word.InInt (shellsort r.1.hcl r.2 k)
      rcases Nat.lt_or_ge k r.2 with hk | hk
      · have := h1 k hk; exact ⟨by omega, by omega⟩
      · rw [h2 k hk]; exact hI.hcl k
    code := by have := mash_lt r.1.longcode r.2; show _ < _; simp only [shellSt]; omega }, h1⟩

theorem upd_all {R : Int → Prop} {f : Nat → Int} (hf : ∀ i, R (f i)) (c : Nat) {x : Int} (hx : R x) :
    ∀ i, R (upd f c x i) := fun i => by
  simp only [upd]; split
  · exact hx
  · exact hf i

theorem upd_below {R : Int → Prop} {N : Nat} {f : Nat → Int} (hf : ∀ i < N, R (f i)) (c : Nat) {x : Int}
    (hx : R x) : ∀ i < N, R (upd f c x i) := fun i hi => by
  simp only [upd]; split
  · exact hx
  · exact hf i hi

theorem upd_ext {R : Int → Prop} {k : Nat} {f : Nat → Int} (hf : ∀ i < k, R (f i)) {x : Int}
    (hx : R x) : ∀ i < k + 1, R (upd f k x i) := fun i hi => by
  simp only [upd]; split
  · exact hx
  · exact hf i (by omega)

/-- The scan keeps the ranges and ends at a cell end `j' ≤ n` with `v2' + k' = j'`. -/
theorem trivScan_facts (hD : Dims P) {ptn vm2 : Nat → Int} {mv2 : Int} (hlast : ptn (P.n - 1) ≤ P.level) :
    ∀ f j (lab hits : Nat → Int) (v2 k : Nat), j < P.n → P.n - j ≤ f → v2 + k = j →
      (∀ i < P.n, 0 ≤ lab i ∧ lab i < P.n) → (∀ i < k, 0 ≤ hits i ∧ hits i < P.n) →
      (∀ i, NautyVerified.Word.InInt (lab i)) → (∀ i, NautyVerified.Word.InInt (hits i)) →
      ∀ {lab' hits' : Nat → Int} {v2' k' j' : Nat},
      trivScan P ptn vm2 mv2 f j (lab, hits, v2, k) = ((lab', hits', v2', k'), j') →
      v2 ≤ v2' ∧ v2' + k' = j' ∧ j' ≤ P.n ∧ (∀ i < P.n, 0 ≤ lab' i ∧ lab' i < P.n) ∧
        (∀ i < k', 0 ≤ hits' i ∧ hits' i < P.n) ∧ (∀ i, NautyVerified.Word.InInt (lab' i)) ∧ (∀ i, NautyVerified.Word.InInt (hits' i)) := by
  have hn : P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  intro f
  induction f with
  | zero => intro j _ _ _ _ hj hf; omega
  | succ f ih =>
    intro j lab hits v2 k hj hf hvk hlab hhits hlI hhI lab' hits' v2' k' j' h
    have hl := hlab j hj
    have hlI' : NautyVerified.Word.InInt (lab j) := ⟨by omega, by omega⟩
    have hnext : P.level < ptn j → j + 1 < P.n := fun hgt => by
      rcases Nat.lt_or_ge (j + 1) P.n with h | h
      · exact h
      · have : j = P.n - 1 := by omega
        subst this; omega
    simp only [trivScan] at h
    by_cases hv : vm2 (lab j).toNat = mv2
    · simp only [hv, ite_true] at h
      split at h
      · rename_i hgt
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := ih (j + 1) lab (upd hits k (lab j)) v2 (k + 1) (hnext hgt)
          (by omega) (by omega) hlab (upd_ext (R := fun c : Int => 0 ≤ c ∧ c < (P.n : Int)) hhits hl) hlI (upd_all (R := NautyVerified.Word.InInt) hhI k hlI') h
        exact ⟨g1, g2, g3, g4, g5, g6, g7⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
        exact ⟨Nat.le_refl _, by omega, by omega, hlab, upd_ext (R := fun c : Int => 0 ≤ c ∧ c < (P.n : Int)) hhits hl, hlI, upd_all (R := NautyVerified.Word.InInt) hhI k hlI'⟩
    · simp only [hv, ite_false] at h
      split at h
      · rename_i hgt
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := ih (j + 1) (upd lab v2 (lab j)) hits (v2 + 1) k (hnext hgt)
          (by omega) (by omega) (upd_below (R := fun c : Int => 0 ≤ c ∧ c < (P.n : Int)) hlab v2 hl) hhits (upd_all (R := NautyVerified.Word.InInt) hlI v2 hlI') hhI h
        exact ⟨by omega, g2, g3, g4, g5, g6, g7⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
        exact ⟨by omega, by omega, by omega, upd_below (R := fun c : Int => 0 ≤ c ∧ c < (P.n : Int)) hlab v2 hl, hhits, upd_all (R := NautyVerified.Word.InInt) hlI v2 hlI', hhI⟩

/-- The write-back keeps the ranges; `cst` gets `v2 ≤ n`. -/
theorem trivBack_facts {hits : Nat → Int} {v2 : Nat} (hv2 : v2 ≤ P.n) :
    ∀ k v3 (lab cst : Nat → Int), (∀ i < k, 0 ≤ hits i ∧ hits i < P.n) →
      (∀ i < P.n, 0 ≤ lab i ∧ lab i < P.n) → (∀ i, NautyVerified.Word.InInt (lab i)) →
      (∀ i < P.n, 0 ≤ cst i ∧ cst i ≤ P.n) → (∀ i, NautyVerified.Word.InInt (cst i)) → P.n < 2147483648 →
      (∀ i < P.n, 0 ≤ (trivBack hits v2 k v3 (lab, cst)).1 i ∧ (trivBack hits v2 k v3 (lab, cst)).1 i < P.n) ∧
      (∀ i, NautyVerified.Word.InInt ((trivBack hits v2 k v3 (lab, cst)).1 i)) ∧
      (∀ i < P.n, 0 ≤ (trivBack hits v2 k v3 (lab, cst)).2 i ∧ (trivBack hits v2 k v3 (lab, cst)).2 i ≤ P.n) ∧
      (∀ i, NautyVerified.Word.InInt ((trivBack hits v2 k v3 (lab, cst)).2 i)) := by
  intro k
  induction k with
  | zero => intro v3 lab cst _ h1 h2 h3 h4 _; exact ⟨h1, h2, h3, h4⟩
  | succ k ih =>
    intro v3 lab cst hh h1 h2 h3 h4 hn
    simp only [trivBack]
    have hk := hh k (by omega)
    exact ih (v3 + 1) _ _ (fun i hi => hh i (by omega)) (upd_below (R := fun c : Int => 0 ≤ c ∧ c < (P.n : Int)) h1 v3 hk)
      (upd_all h2 v3 (R := NautyVerified.Word.InInt) ⟨by omega, by omega⟩)
      (upd_below h3 _ (R := fun c => 0 ≤ c ∧ c ≤ P.n) ⟨by omega, by omega⟩)
      (upd_all h4 _ (R := NautyVerified.Word.InInt) ⟨by omega, by omega⟩) hn

/-- A conditional singleton `cst[lab[v]] = n` keeps the `cst` ranges. -/
theorem cstN_cases (c : Prop) [Decidable c] (t : St) (v : Nat)
    (h1 : ∀ i < P.n, 0 ≤ t.cst i ∧ t.cst i ≤ P.n) (h2 : ∀ i, NautyVerified.Word.InInt (t.cst i))
    (hn : P.n < 2147483648) :
    ∃ c2 : Nat → Int, (∀ i < P.n, 0 ≤ c2 i ∧ c2 i ≤ P.n) ∧ (∀ i, NautyVerified.Word.InInt (c2 i)) ∧
      (if c then { t with cst := upd t.cst (t.lab v).toNat P.n } else t) = { t with cst := c2 } := by
  split
  · exact ⟨_, upd_below (R := fun x : Int => 0 ≤ x ∧ x ≤ (P.n : Int)) h1 _ ⟨by omega, by omega⟩,
      upd_all (R := NautyVerified.Word.InInt) h2 _ ⟨by omega, by omega⟩, rfl⟩
  · exact ⟨t.cst, h1, h2, rfl⟩

theorem trivCell_facts (hD : Dims P) (hI : Inv P s) {v1 : Nat} (hv : v1 < P.n) {t : St}
    (ht : trivCell P v1 s = some t) : Inv P t ∧ t.hcl = s.hcl := by
  have hn : P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  simp only [trivCell] at ht
  generalize hsc : trivScan P s.ptn s.vm2 s.mv2 (P.n - v1) v1 (s.lab, s.hits, v1, 0) = sc at ht
  obtain ⟨⟨lab, hits, v2, k⟩, j⟩ := sc
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := trivScan_facts hD hI.last _ v1 s.lab s.hits v1 0 hv
    (by omega) rfl hI.lab (fun i h => absurd h (by omega)) hI.labI hI.hits hsc
  obtain ⟨b1, b2, b3, b4⟩ := trivBack_facts (hits := hits) (v2 := v2) (by omega) k v2 lab s.cst g5 g4 g6
    hI.cst hI.cstI hn
  generalize hbk : trivBack hits (v2 : Int) k v2 (lab, s.cst) = bk at ht b1 b2 b3 b4
  obtain ⟨L, Cs⟩ := bk
  simp only at ht b1 b2 b3 b4
  have hcode := fun (l : Nat) (i : Int) => mash_lt l i
  split at ht
  · rename_i hcond
    obtain ⟨c2, h21, h22, e2⟩ := cstN_cases (P := P) (v2 = v1 + 1)
      { s with lab := L, hits := hits, longcode := mash (mash s.longcode v1) k, cst := Cs, numcells := i32 (s.numcells + 1) } v1 b3 b4 hn
    rw [e2] at ht
    obtain ⟨c3, h31, h32, e3⟩ := cstN_cases (P := P) (v2 + k = v2 + 1)
      { s with lab := L, hits := hits, longcode := mash (mash s.longcode v1) k, cst := c2, numcells := i32 (s.numcells + 1) } v2 h21 h22 hn
    rw [e3] at ht
    simp only [pushSmaller, enqueue] at ht
    split at ht
    · rename_i hna
      simp only [Option.some.injEq] at ht
      subst ht
      refine ⟨{ ptn := ?_, last := ?_, lab := b1, labI := b2, cst := h31, cstI := h32, hits := g7,
                hcl := hI.hcl, act := ?_, actI := ?_, nact := ?_, nc := ?_,
                mv1 := hI.mv1, mv2 := hI.mv2, vm1 := hI.vm1, vm2 := hI.vm2, stk := hI.stk, code := ?_ }, rfl⟩
      · exact upd_all (R := NautyVerified.Word.InInt) hI.ptn _ hD.lev
      · show upd s.ptn (v2 - 1) P.level (P.n - 1) ≤ P.level
        simp only [upd]; split
        · omega
        · exact hI.last
      · intro i hi
        show 0 ≤ upd s.act s.nactive _ i ∧ upd s.act s.nactive _ i < P.n
        simp only [upd]; split
        · split <;> omega
        · exact hI.act i (by have : i < s.nactive + 1 := hi; omega)
      · intro i
        show NautyVerified.Word.InInt (upd s.act s.nactive _ i)
        simp only [upd]; split
        · split <;> omega
        · exact hI.actI i
      · show _ + 1 ≤ _; omega
      · show NautyVerified.Word.InInt (i32 _); simp only [i32]; omega
      · dsimp only; have := mash_lt (mash (mash s.longcode v1) k) v2; omega
    · cases ht
  · simp only [Option.some.injEq] at ht
    subst ht
    refine ⟨{ hI with lab := b1, labI := b2, cst := b3, cstI := b4, hits := g7, code := ?_ }, rfl⟩
    dsimp only; have := mash_lt (mash s.longcode v1) k; omega

/-- One cell's nontrivial division keeps `Inv` and the hit cells. -/
theorem ntCell_facts (hD : Dims P) (hI : Inv P s) {v1 : Nat} (hv : v1 < P.n) {t : St}
    (ht : ntCell P v1 s = some t) : Inv P t ∧ t.hcl = s.hcl :=
  ntCell_inv hD hI hv ht

/-- One cell's division keeps `Inv` and the hit cells. -/
theorem cell_facts (hD : Dims P) (hI : Inv P s) (triv : Bool) {v1 : Nat} (hv : v1 < P.n)
    {t : St} (ht : (if triv then trivCell P v1 s else ntCell P v1 s) = some t) :
    Inv P t ∧ t.hcl = s.hcl := by
  cases triv
  · exact ntCell_facts hD hI hv ht
  · exact trivCell_facts hD hI hv ht

theorem divide_facts (hD : Dims P) (triv : Bool) {hc : Nat} (hcn : hc ≤ P.n) :
    ∀ f i (s : St), Inv P s → (∀ i < hc, 0 ≤ s.hcl i ∧ s.hcl i < P.n) → ∀ {s' : St},
      divide P triv f i hc s = some s' → Inv P s' ∧ s'.hcl = s.hcl := by
  intro f
  induction f with
  | zero => intro i s hI _ s' hd; simp only [divide, Option.some.injEq] at hd; subst hd; exact ⟨hI, rfl⟩
  | succ f ih =>
    intro i s hI hcl s' hd
    simp only [divide] at hd
    split at hd
    · rename_i hi
      split at hd
      · cases hd
      · rename_i t ht
        have hv : (s.hcl i).toNat < P.n := by have := hcl i hi; omega
        obtain ⟨hIt, hht⟩ := cell_facts hD hI triv hv ht
        obtain ⟨h1, h2⟩ := ih (i + 1) t hIt (by rw [hht]; exact hcl) hd
        exact ⟨h1, h2.trans hht⟩
    · simp only [Option.some.injEq] at hd; subst hd; exact ⟨hI, rfl⟩

theorem div_inv (hD : Dims P) (hI : Inv P s) {triv : Bool} {hc : Nat} (hcn : hc ≤ P.n)
    (hcl : ∀ i < hc, 0 ≤ s.hcl i ∧ s.hcl i < P.n) {s' : St} (hd : divide P triv hc 0 hc s = some s') :
    Inv P s' :=
  (divide_facts hD triv hcn hc 0 s hI hcl hd).1

end

end NautyVerified.Proofs.RefineSg
