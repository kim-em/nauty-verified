import NautyVerified.Proofs.BestcellCore.Model

/-!
# The result of `bestcell_core` does not depend on the zeroing

`run_zeroWB`: the model's result on the state with `workperm[0..n)` and `bucket[0..n)`
zeroed (`zeroWB`, what `bestcell_core` does first since check39) is its result on the
state itself. `run` reads `workperm` only where it wrote it first (the starts below `nnt`, the
cached labels below `2 nnt`) and `bucket` only below `nnt`, which `zeroDown` clears; so two
states that agree on `workset` give the same result (`run_fst_agree`).
-/

namespace NautyVerified.BestcellCore

open NautyVerified.RefineCells (upd bit addElt)

/-- `s` and `t` agree on `workset`, on `workperm` below `W` and on `bucket` below `B`. -/
def AgreeWB (W B : Nat) (s t : St) : Prop :=
  s.workset = t.workset ∧ (∀ i < W, s.workperm i = t.workperm i) ∧
    (∀ i < B, s.bucket i = t.bucket i)

/-- Both `none`, or both `some` and related. -/
def ORel {α : Type} (R : α → α → Prop) : Option α → Option α → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

theorem ORel.cases {α : Type} {R : α → α → Prop} {a b : Option α} (h : ORel R a b) :
    (a = none ∧ b = none) ∨ ∃ x y, a = some x ∧ b = some y ∧ R x y := by
  cases a <;> cases b <;> simp_all [ORel]

theorem AgreeWB.mono {W B W' B' : Nat} {s t : St} (h : AgreeWB W B s t) (hW : W' ≤ W)
    (hB : B' ≤ B) : AgreeWB W' B' s t :=
  ⟨h.1, fun i hi => h.2.1 i (by omega), fun i hi => h.2.2 i (by omega)⟩

theorem starts_agree (P : Par) : ∀ k i nnt (s t : St), AgreeWB nnt 0 s t →
    ORel (fun a b => a.1 = b.1 ∧ AgreeWB a.1 0 a.2 b.2) (starts P k i nnt s) (starts P k i nnt t) := by
  intro k
  induction k with
  | zero =>
    intro i nnt s t h
    simp only [starts]
    split
    · trivial
    · exact ⟨rfl, h⟩
  | succ k ih =>
    intro i nnt s t h
    simp only [starts]
    split
    · split
      · split
        · rename_i j _
          refine ih _ _ _ _ ⟨h.1, fun q hq => ?_, fun q hq => absurd hq (by omega)⟩
          simp only [upd]
          split
          · rfl
          · exact h.2.1 q (by omega)
        · trivial
      · exact ih _ _ _ _ h
    · exact ⟨rfl, h⟩

theorem zeroDown_eq : ∀ k (s : St), (zeroDown k s).workperm = s.workperm ∧
    (zeroDown k s).workset = s.workset ∧
    ∀ i, (zeroDown k s).bucket i = if i < k then 0 else s.bucket i := by
  intro k
  induction k with
  | zero => intro s; simp [zeroDown]
  | succ k ih =>
    intro s
    obtain ⟨h1, h2, h3⟩ := ih { s with bucket := upd s.bucket k 0 }
    refine ⟨h1, h2, fun i => ?_⟩
    simp only [zeroDown, h3, upd]
    by_cases hi : i < k
    · simp [hi, show i < k + 1 by omega]
    · by_cases he : i = k
      · simp [he]
      · simp [hi, he, show ¬ i < k + 1 by omega]

theorem zeroDown_agree {W k : Nat} {s t : St} (h : AgreeWB W 0 s t) :
    AgreeWB W k (zeroDown k s) (zeroDown k t) := by
  obtain ⟨a1, a2, a3⟩ := zeroDown_eq k s
  obtain ⟨b1, b2, b3⟩ := zeroDown_eq k t
  refine ⟨by rw [a2, b2]; exact h.1, fun i hi => by rw [a1, b1]; exact h.2.1 i hi,
    fun i hi => by rw [a3, b3]; simp [hi]⟩

theorem cache_agree (P : Par) (nnt : Nat) (hn : 0 < nnt) : ∀ k i (s t : St) B,
    i + k ≤ nnt → AgreeWB (nnt + i) B s t →
    AgreeWB (nnt + i + k) B (cache P nnt k i s) (cache P nnt k i t) := by
  intro k
  induction k with
  | zero => intro i s t B _ h; exact h
  | succ k ih =>
    intro i s t B hk h
    simp only [cache]
    have e := h.2.1 i (by omega)
    have := ih (i + 1)
      { s with workperm := upd s.workperm (nnt + i) (P.lab (s.workperm i).toNat) }
      { t with workperm := upd t.workperm (nnt + i) (P.lab (t.workperm i).toNat) } B (by omega)
      ⟨h.1, fun q hq => by
        simp only [upd]
        split
        · rw [e]
        · exact h.2.1 q (by omega), h.2.2⟩
    rwa [show nnt + (i + 1) + k = nnt + i + (k + 1) by omega] at this

theorem bump_agree {W B v1 v2 : Nat} {s t : St} (h : AgreeWB W B s t) (h1 : v1 < B) (h2 : v2 < B) :
    AgreeWB W B (bump v1 v2 s) (bump v1 v2 t) := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  simp only [bump, upd]
  have e1 := h.2.2 v1 h1
  have e2 := h.2.2 v2 h2
  have ei := h.2.2 i hi
  split <;> split <;> simp_all

theorem pairs_agree (P : Par) (nnt v2 a b : Nat) : ∀ k v1 (s t : St) W B,
    nnt + v1 + k ≤ W → v1 + k ≤ B → v2 < B → AgreeWB W B s t →
    AgreeWB W B (pairs P nnt v2 a b k v1 s) (pairs P nnt v2 a b k v1 t) := by
  intro k
  induction k with
  | zero => intro v1 s t W B _ _ _ h; exact h
  | succ k ih =>
    intro v1 s t W B hW hB hv h
    simp only [pairs]
    rw [h.2.1 (nnt + v1) (by omega)]
    refine ih _ _ _ W B (by omega) (by omega) hv ?_
    split
    · exact bump_agree h (by omega) hv
    · exact h

theorem clear_agree : ∀ k i (s t : St) W B, AgreeWB W B s t →
    AgreeWB W B (clear k i s) (clear k i t) := by
  intro k
  induction k with
  | zero => intro i s t W B h; exact h
  | succ k ih =>
    intro i s t W B h
    simp only [clear]
    exact ih _ _ _ W B ⟨by simp only [h.1], h.2.1, h.2.2⟩

theorem addCell_agree (P : Par) : ∀ k i (s t : St) W B, AgreeWB W B s t →
    ORel (AgreeWB W B) (addCell P k i s) (addCell P k i t) := by
  intro k
  induction k with
  | zero => intro i s t W B _; trivial
  | succ k ih =>
    intro i s t W B h
    have h' : AgreeWB W B { s with workset := addElt s.workset (P.lab i).toNat }
        { t with workset := addElt t.workset (P.lab i).toNat } := ⟨by simp only [h.1], h.2.1, h.2.2⟩
    simp only [addCell]
    split
    · exact ih _ _ _ W B h'
    · exact h'

theorem pairsW_agree (P : Par) (nnt v2 wlo wn : Nat) : ∀ k v1 (s t : St) W B,
    nnt + v1 + k ≤ W → v1 + k ≤ B → v2 < B → AgreeWB W B s t →
    AgreeWB W B (pairsW P nnt v2 wlo wn k v1 s) (pairsW P nnt v2 wlo wn k v1 t) := by
  intro k
  induction k with
  | zero => intro v1 s t W B _ _ _ h; exact h
  | succ k ih =>
    intro v1 s t W B hW hB hv h
    simp only [pairsW]
    rw [h.2.1 (nnt + v1) (by omega), h.1]
    refine ih _ _ _ W B (by omega) (by omega) hv ?_
    split
    · exact bump_agree h (by omega) hv
    · exact h

theorem round_agree (P : Par) {nnt v2 : Nat} {s t : St} (hv : v2 < nnt)
    (h : AgreeWB (2 * nnt) nnt s t) :
    ORel (AgreeWB (2 * nnt) nnt) (round P nnt v2 s) (round P nnt v2 t) := by
  simp only [round]
  rw [h.2.1 v2 (by omega)]
  split
  · exact pairs_agree P nnt v2 _ _ v2 0 s t _ _ (by omega) (by omega) hv h
  · rcases (addCell_agree P P.n (t.workperm v2).toNat _ _ _ _
        (clear_agree P.m 0 s t _ _ h)).cases with ⟨ha, hb⟩ | ⟨a, b, ha, hb, hc⟩
    · rw [ha, hb]; trivial
    · rw [ha, hb]
      dsimp only
      rw [hc.1]
      cases firstNz b.workset P.m 0 <;> cases lastNz b.workset P.m P.m
      all_goals first
        | trivial
        | exact pairsW_agree P nnt v2 _ _ v2 0 a b _ _ (by omega) (by omega) hv hc

theorem rows_agree (P : Par) (nnt : Nat) : ∀ k v2 (s t : St), v2 + k ≤ nnt →
    AgreeWB (2 * nnt) nnt s t →
    ORel (AgreeWB (2 * nnt) nnt) (rows P nnt k v2 s) (rows P nnt k v2 t) := by
  intro k
  induction k with
  | zero => intro v2 s t _ h; exact h
  | succ k ih =>
    intro v2 s t hk h
    simp only [rows]
    rcases (round_agree P (v2 := v2) (by omega) h).cases with ⟨ha, hb⟩ | ⟨a, b, ha, hb, hr⟩
    · rw [ha, hb]; trivial
    · rw [ha, hb]; exact ih _ _ _ (by omega) hr

theorem argmax_agree {b c : Nat → Int} : ∀ k i v1 v2, (∀ q, i ≤ q → q < i + k → b q = c q) →
    argmax b k i v1 v2 = argmax c k i v1 v2 := by
  intro k
  induction k with
  | zero => intro i v1 v2 _; rfl
  | succ k ih =>
    intro i v1 v2 h
    simp only [argmax]
    rw [h i (Nat.le_refl _) (by omega)]
    split
    · exact ih _ _ _ fun q h1 h2 => h q (by omega) (by omega)
    · exact ih _ _ _ fun q h1 h2 => h q (by omega) (by omega)

theorem argmax_lt {b : Nat → Int} {N : Nat} : ∀ k i v1 v2, v1 < N → i + k ≤ N →
    argmax b k i v1 v2 < N := by
  intro k
  induction k with
  | zero => intro i v1 v2 h _; exact h
  | succ k ih =>
    intro i v1 v2 h hk
    simp only [argmax]
    split
    · exact ih _ _ _ (by omega) (by omega)
    · exact ih _ _ _ h (by omega)

/-- Two states that agree on `workset` give the same result. -/
theorem run_fst_agree (P : Par) {s t : St} (h : s.workset = t.workset) :
    (run P s).map (·.1) = (run P t).map (·.1) := by
  simp only [run]
  split
  · rcases (starts_agree P (P.n + 1) 0 0 s t ⟨h, fun _ hi => absurd hi (by omega),
      fun _ hi => absurd hi (by omega)⟩).cases with ⟨ha, hb⟩ | ⟨⟨nnt, sa⟩, ⟨nnt', sb⟩, ha, hb, hs⟩
    · rw [ha, hb]
    · rw [ha, hb]
      obtain ⟨rfl, hab⟩ := hs
      dsimp only
      split
      · rfl
      · rename_i hn
        have hc := cache_agree P nnt (by omega) nnt 0 _ _ nnt (by omega)
          (zeroDown_agree (k := nnt) hab)
        rw [show nnt + 0 + nnt = 2 * nnt by omega] at hc
        rcases (rows_agree P nnt (nnt - 1) 1 _ _ (by omega) hc).cases with
          ⟨ha, hb⟩ | ⟨x, y, ha, hb, hr⟩
        · rw [ha, hb]
        · rw [ha, hb]
          simp only [Option.map_some]
          rw [hr.2.2 0 (by omega), argmax_agree (b := x.bucket) (c := y.bucket) _ _ _ _
            fun q _ hq => hr.2.2 q (by omega)]
          exact congrArg _ (hr.2.1 _ (by
            have := argmax_lt (b := y.bucket) (N := nnt) (nnt - 1) 1 0 (y.bucket 0) (by omega)
              (by omega)
            omega))
  · rfl

/-- The zeroing does not change the result. -/
theorem run_zeroWB (P : Par) (n : Nat) (s : St) :
    (run P (zeroWB n s)).map (·.1) = (run P s).map (·.1) :=
  run_fst_agree P rfl

end NautyVerified.BestcellCore
