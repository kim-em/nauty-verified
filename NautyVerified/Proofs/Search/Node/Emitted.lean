import NautyVerified.Proofs.Search.Node.Laws
import HexGraphIso.Nauty.Policy.Emission
import HexGraphIso.Nauty.Policy.Scatter
import HexGraphIso.Nauty.Policy.Preserve
import HexGraphIso.Nauty.Sparse.Search

/-!
# The emission of a node: HexGraphIso's `emitted`

HexGraphIso's search records, in `SearchState.emitted`, each permutation nauty
passes to `userautomproc`: `leafExit` pushes `workperm` exactly where it
increments `numgenerators` (every code-1 automorphism, and each code-2
automorphism that merges orbits). Every other step of the search leaves
`emitted` unchanged (`EmSteps`), so a node's run only appends to it.

For a policy `P` with `EmSteps ctx`, `emWordsG ctx first level numcells st`
is the `gensWords` of what the node's run appends; `emLawOffG` and
`emLawFirstG` prove the generic emission laws for it. `denseSteps` and
`sparseSteps` are the dense and sparse instances. For the dense policy,
`emWords` (through `hexNode`) is `emWordsG`, so `emLawOff` and `emLawFirst`
give `EmLawOff` and `EmLawFirst`.
-/

namespace NautyVerified.Proofs.Search

open NautyVerified NautyVerified.Spec
open Hex.GraphIso.Nauty
open Generic (Policy)

variable {n : Nat}

theorem gensWords_append (a b : List (Array Nat)) :
    gensWords (a ++ b) n = gensWords a n ++ gensWords b n := by
  simp [gensWords, List.flatMap_append]

section Log

variable {κ : Type}

/-- The emissions appended between the states `a` and `b`. -/
abbrev added (a b : SearchState n κ) : List (Array Nat) := b.emitted.toList.drop a.emitted.size

theorem added_trans {a b c : SearchState n κ} (hab : a.emitted.toList <+: b.emitted.toList)
    (hbc : b.emitted.toList <+: c.emitted.toList) : added a c = added a b ++ added b c := by
  obtain ⟨x, hx⟩ := hab
  obtain ⟨y, hy⟩ := hbc
  simp only [added, ← Array.length_toList]
  rw [← hy, ← hx]
  generalize a.emitted.toList = A
  rw [show List.drop (A ++ x).length ((A ++ x) ++ y) = y from List.drop_left ..,
    show List.drop A.length (A ++ x) = x from List.drop_left ..,
    List.append_assoc, List.drop_left]

theorem added_self (a : SearchState n κ) : added a a = [] := by
  simp [added]

theorem added_congr {a a' b b' : SearchState n κ} (ha : a'.emitted = a.emitted)
    (hb : b'.emitted = b.emitted) : added a' b' = added a b := by
  simp only [added, ha, hb]

theorem emitted_of_log {a b : SearchState n κ} (h : Emission.log a = Emission.log b) :
    a.emitted = b.emitted :=
  congrArg Emission.Log.emitted h

theorem gens_of_log {a b : SearchState n κ} (h : Emission.log a = Emission.log b) :
    a.numgenerators = b.numgenerators :=
  congrArg Emission.Log.numgenerators h

theorem leafExit_workperm (leaf : Leaf) (level : Nat) (st : SearchState n κ)
    (h : leaf = .autoFirst ∨ leaf = .autoCanon) :
    (leafExit leaf level st).2.workperm = st.workperm := by
  rcases h with rfl | rfl <;> unfold leafExit admit pushAuto <;>
    simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd] <;>
    repeat' first | rfl | split

/-- A leaf appends `workperm` exactly when it counts a new generator. -/
theorem leaf_added (leaf : Leaf) (level : Nat) (st : SearchState n κ) :
    added st (leafExit leaf level st).2 =
      if (leafExit leaf level st).2.numgenerators = st.numgenerators + 1 then
        [(leafExit leaf level st).2.workperm] else [] := by
  have hl := Emission.leaf_log leaf level st
  have hw := leafExit_workperm leaf level st
  cases leaf with
  | autoFirst =>
    have he := congrArg Emission.Log.emitted hl
    have hg := congrArg Emission.Log.numgenerators hl
    simp only [Emission.log, Emission.Log.emit, Emission.Log.join] at he hg
    rw [added, he, hg, hw (.inl rfl)]
    simp
  | autoCanon =>
    dsimp only at hl
    split at hl
    · have he := congrArg Emission.Log.emitted hl
      have hg := congrArg Emission.Log.numgenerators hl
      simp only [Emission.log, Emission.Log.join] at he hg
      rw [added, he, hg]
      simp
    · have he := congrArg Emission.Log.emitted hl
      have hg := congrArg Emission.Log.numgenerators hl
      simp only [Emission.log, Emission.Log.emit, Emission.Log.join] at he hg
      rw [added, he, hg, hw (.inr rfl)]
      simp
  | _ =>
    have he := congrArg Emission.Log.emitted hl
    have hg := congrArg Emission.Log.numgenerators hl
    simp only [Emission.log] at he hg
    rw [added, he, hg]
    simp

theorem leaf_prefix (E : List (Array Nat)) (leaf : Leaf) (level : Nat) (st : SearchState n κ)
    (h : E <+: st.emitted.toList) : E <+: (leafExit leaf level st).2.emitted.toList := by
  change E <+: (Emission.log (leafExit leaf level st).2).emitted.toList
  rw [Emission.leaf_log]
  have hj : ((Emission.log st).join st.workperm n).emitted = (Emission.log st).emitted := rfl
  have he : E <+: (((Emission.log st).join st.workperm n).emit st.workperm).emitted.toList := by
    simp only [Emission.Log.emit, Array.toList_push, hj]
    exact h.trans (List.prefix_append _ _)
  cases leaf
  all_goals first | exact h | exact he | (dsimp only; split <;> first | exact he | exact h)

end Log

/-! ## Policies whose steps other than `leafExit` leave `emitted` alone -/

section Generic

variable {κ γ : Type} [P : Generic.Policy (SearchState n κ) n (γ := γ)]

/-- Every step of `P` but `leafExit` leaves `emitted` alone, `classify` also
`numgenerators`, and `leafExit` is HexGraphIso's. -/
structure EmSteps (ctx : γ) : Prop where
  visit : ∀ level nc (st : SearchState n κ), (P.visit ctx level nc st).2.2.emitted = st.emitted
  record : ∀ level code (st : SearchState n κ), (P.recordFirst level code st).emitted = st.emitted
  compare : ∀ level code (st : SearchState n κ), (P.compareCodes level code st).emitted = st.emitted
  target : ∀ first tl level nc (st : SearchState n κ),
    (P.chooseTarget first ctx tl level nc st).2.2.2.emitted = st.emitted
  terminal : ∀ level (st : SearchState n κ), (P.firstterminal level st).emitted = st.emitted
  classify : ∀ level nc (st : SearchState n κ), (P.classify ctx level nc st).2.emitted = st.emitted
  classifyGens : ∀ level nc (st : SearchState n κ),
    (P.classify ctx level nc st).2.numgenerators = st.numgenerators
  leaf : ∀ leaf level (st : SearchState n κ), P.leafExit leaf level st = leafExit leaf level st
  cheap : ∀ first level (st : SearchState n κ), (P.cheapCheck first level st).emitted = st.emitted
  child : ∀ first level tc tv (st : SearchState n κ),
    (P.child first level tc tv st).emitted = st.emitted
  afterChild : ∀ level tv (st : SearchState n κ),
    (P.afterChildFirst level tv st).emitted = st.emitted
  leave : ∀ tv (st : SearchState n κ), (P.leaveChild tv st).emitted = st.emitted
  recover : ∀ inf level (st : SearchState n κ), (P.recover inf level st).emitted = st.emitted
  afterSweep : ∀ first level size index (st : SearchState n κ),
    (P.afterSweep first level size index st).emitted = st.emitted

variable {ctx : γ}

theorem EmSteps.preserve (h : EmSteps (n := n) (κ := κ) ctx) (inf tl : Nat) (E : List (Array Nat)) :
    Generic.Preserve ctx inf tl (fun s : SearchState n κ => E <+: s.emitted.toList) where
  visit := fun l nc st hp => by rw [h.visit]; exact hp
  record := fun l c st hp => by rw [h.record]; exact hp
  compare := fun l c st hp => by rw [h.compare]; exact hp
  target := fun f l nc st hp => by rw [h.target]; exact hp
  terminal := fun l st hp => by rw [h.terminal]; exact hp
  classify := fun l nc st hp => by rw [h.classify]; exact hp
  leaf := fun v l st hp => by rw [h.leaf]; exact leaf_prefix E v l st hp
  cheap := fun f l st hp => by rw [h.cheap]; exact hp
  child := fun f l tc tv st hp => by rw [h.child]; exact hp
  afterChild := fun l tv st hp => by rw [h.afterChild]; exact hp
  leave := fun tv st hp => by rw [h.leave]; exact hp
  recover := fun l st hp => by rw [h.recover]; exact hp
  afterSweep := fun f l s i st hp => by rw [h.afterSweep]; exact hp

/-- The words a node at `level` emits: those of the permutations its run
appends to `emitted`. -/
def emWordsG (ctx : γ) (first : Bool) (level numcells : Nat) (st : SearchState n κ) :
    List Int :=
  gensWords (added st (Generic.node first ctx nautyInf 100 (nodeFuel n level) level numcells
    st).2) n

theorem node_prefixG (h : EmSteps (n := n) (κ := κ) ctx) (first : Bool) (inf tl fuel level nc : Nat)
    (st : SearchState n κ) :
    st.emitted.toList <+: (Generic.node first ctx inf tl fuel level nc st).2.emitted.toList :=
  Generic.node_sound (h.preserve inf tl _).sound first fuel level nc st (List.prefix_refl _)

theorem sweep_prefixG (h : EmSteps (n := n) (κ := κ) ctx) (first : Bool) (inf tl fuel cfuel level nc tc tv1 : Nat)
    (tv? : Option Nat) (tcell : VSet n) (index : Nat) (st : SearchState n κ) :
    st.emitted.toList <+: (Generic.sweep first ctx inf tl fuel cfuel level nc tc tv1 tv? tcell
      index st).2.2.emitted.toList :=
  Generic.sweep_sound (h.preserve inf tl _).sound first fuel cfuel level nc tc tv1 tv? tcell index
    st (List.prefix_refl _)

theorem otherChildG_emitted (h : EmSteps (n := n) (κ := κ) ctx) (inf tl fuel level nc tc tv1 tv : Nat)
    (tcell : VSet n) (st : SearchState n κ) :
    (otherChildG ctx inf tl fuel level nc tc tv1 tv tcell st).2.2.emitted =
      (Generic.node false ctx inf tl fuel (level + 1) (nc + 1)
        (P.child false level tc tv st)).2.emitted := by
  unfold otherChildG
  generalize Generic.node false ctx inf tl fuel (level + 1) (nc + 1)
    (P.child false level tc tv st) = r
  obtain ⟨e, s⟩ := r
  cases e with
  | fuel => exact h.leave _ _
  | unwind target short =>
    dsimp only
    split
    · exact h.leave _ _
    · exact (h.recover _ _ _).trans (h.leave _ _)
  | done => exact (h.recover _ _ _).trans (h.leave _ _)

theorem firstChildG_emitted (h : EmSteps (n := n) (κ := κ) ctx) (inf tl fuel level nc tc tv1 tv : Nat)
    (tcell : VSet n) (st : SearchState n κ) :
    (firstChildG ctx inf tl fuel level nc tc tv1 tv tcell st).2.2.emitted =
      if P.orbit st tv == tv then
        (Generic.node (tv == tv1) ctx inf tl fuel (level + 1) (nc + 1)
          (P.child true level tc tv st)).2.emitted
      else st.emitted := by
  unfold firstChildG
  split
  · generalize Generic.node (tv == tv1) ctx inf tl fuel (level + 1) (nc + 1)
      (P.child true level tc tv st) = r
    obtain ⟨e, s⟩ := r
    have hs : (P.leaveChild tv (if (tv == tv1) = true then P.afterChildFirst level tv1 s
        else s)).emitted = s.emitted := by
      rw [h.leave]; split
      · exact h.afterChild _ _ _
      · rfl
    cases e with
    | fuel => exact hs
    | unwind target short =>
      dsimp only
      split
      · exact hs
      · exact (h.recover _ _ _).trans hs
    | done => exact (h.recover _ _ _).trans hs
  · rfl

/-- What an off-path sweep appends is `sweepEmG` of `emWordsG`. -/
theorem sweep_false_addedG (h : EmSteps (n := n) (κ := κ) ctx) (level nc tc tv1 : Nat) :
    ∀ (cfuel : Nat) (tv? : Option Nat) (tcell : VSet n) (index : Nat) (st : SearchState n κ),
      gensWords (added st (Generic.sweep false ctx nautyInf 100 (nodeFuel n (level + 1)) cfuel
        level nc tc tv1 tv? tcell index st).2.2) n =
        sweepEmG (emWordsG ctx) ctx level nc tc tv1 cfuel tv? tcell st
  | _, none, tcell, index, st => by
    rw [sweep_false_noneG, sweepEmG, added_self]; rfl
  | 0, some tv, tcell, index, st => by
    rw [Generic.sweep, sweepEmG, added_self]; rfl
  | cfuel + 1, some tv, tcell, index, st => by
    rw [sweep_false_someG, sweepEmG]
    have hc : (P.child false level tc tv st).emitted = st.emitted := h.child _ _ _ _ _
    have hnode := node_prefixG h false nautyInf 100 (nodeFuel n (level + 1)) (level + 1) (nc + 1)
      (P.child false level tc tv st)
    rw [hc] at hnode
    have hEm : emWordsG ctx false (level + 1) (nc + 1) (P.child false level tc tv st) =
        gensWords (added st (otherChildG ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc
          tv1 tv tcell st).2.2) n := by
      rw [emWordsG, added_congr hc (otherChildG_emitted h ..).symm]
    rw [hEm]
    have hpre : st.emitted.toList <+: (otherChildG ctx nautyInf 100 (nodeFuel n (level + 1)) level
        nc tc tv1 tv tcell st).2.2.emitted.toList := by
      rw [otherChildG_emitted h]; exact hnode
    generalize otherChildG ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell
      st = r at hpre ⊢
    obtain ⟨e, tcell', st'⟩ := r
    cases e with
    | done =>
      dsimp only
      rw [added_trans hpre (sweep_prefixG h ..), gensWords_append,
        sweep_false_addedG h level nc tc tv1 cfuel]
    | _ => simp

/-- What a first-path sweep appends is `sweepEmFirstG` of `emWordsG`. -/
theorem sweep_true_addedG (h : EmSteps (n := n) (κ := κ) ctx) (level nc tc tv1 : Nat) :
    ∀ (cfuel : Nat) (tv? : Option Nat) (tcell : VSet n) (index : Nat) (st : SearchState n κ),
      gensWords (added st (Generic.sweep true ctx nautyInf 100 (nodeFuel n (level + 1)) cfuel
        level nc tc tv1 tv? tcell index st).2.2) n =
        sweepEmFirstG (emWordsG ctx) ctx level nc tc tv1 cfuel tv? tcell st
  | _, none, tcell, index, st => by
    rw [sweep_true_noneG, sweepEmFirstG, added_self]; rfl
  | 0, some tv, tcell, index, st => by
    rw [Generic.sweep, sweepEmFirstG, added_self]; rfl
  | cfuel + 1, some tv, tcell, index, st => by
    rw [sweep_true_someG, sweepEmFirstG]
    have hc : (P.child true level tc tv st).emitted = st.emitted := h.child _ _ _ _ _
    have hpre : st.emitted.toList <+: (firstChildG ctx nautyInf 100 (nodeFuel n (level + 1)) level
        nc tc tv1 tv tcell st).2.2.emitted.toList := by
      rw [firstChildG_emitted h]
      split
      · have hnode := node_prefixG h (tv == tv1) nautyInf 100 (nodeFuel n (level + 1)) (level + 1)
          (nc + 1) (P.child true level tc tv st)
        rwa [hc] at hnode
      · exact List.prefix_refl _
    have hEm : (if P.orbit st tv == tv then
          emWordsG ctx (tv == tv1) (level + 1) (nc + 1) (P.child true level tc tv st) else []) =
        gensWords (added st (firstChildG ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc
          tv1 tv tcell st).2.2) n := by
      have he := firstChildG_emitted h nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv
        tcell st
      split
      · rename_i ho
        rw [ho, ite_eq_left rfl] at he
        rw [emWordsG, added_congr hc he.symm]
      · rename_i ho
        rw [ite_eq_right ho] at he
        rw [added_congr rfl he, added_self]; rfl
    rw [hEm]
    generalize firstChildG ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell
      st = r at hpre ⊢
    obtain ⟨e, tcell', st'⟩ := r
    cases e with
    | done =>
      dsimp only
      rw [added_trans hpre (sweep_prefixG h ..), gensWords_append,
        sweep_true_addedG h level nc tc tv1 cfuel]
    | _ => simp

theorem nodeFuel_succ {level : Nat} (hn : level ≤ n) :
    nodeFuel n level = nodeFuel n (level + 1) + 1 := by
  simp only [nodeFuel]; omega

/-- `processnode` appends what it writes. -/
theorem procExitG_added (h : EmSteps (n := n) (κ := κ) ctx) (level nc : Nat) (s : SearchState n κ) :
    gensWords (added s (procExitG ctx level nc s).2) n = procWordsG ctx level nc s := by
  unfold procWordsG procExitG
  rw [h.leaf, added_congr (h.classify level nc s).symm rfl, leaf_added, h.classifyGens]
  split <;> simp [gensWords]

theorem procExitG_prefix (h : EmSteps (n := n) (κ := κ) ctx) (level nc : Nat) (s : SearchState n κ) :
    s.emitted.toList <+: (procExitG ctx level nc s).2.emitted.toList := by
  unfold procExitG
  rw [h.leaf]
  exact leaf_prefix _ _ _ _ (by rw [h.classify]; exact List.prefix_refl _)

theorem emLawOffG (h : EmSteps (n := n) (κ := κ) ctx) : EmLawOffG (emWordsG (n := n) (κ := κ) ctx) ctx := by
  intro level nc st h1 hn
  rw [emWordsG, nodeFuel_succ hn, node_false_succG]
  dsimp only
  have e0 : (P.chooseTarget false ctx 100 level (P.visit ctx level nc st).1
      (P.compareCodes level (P.visit ctx level nc st).2.1 (P.visit ctx level nc st).2.2)).2.2.2.emitted =
      st.emitted :=
    (h.target ..).trans ((h.compare ..).trans (h.visit ..))
  rw [added_congr (a := (P.chooseTarget false ctx 100 level (P.visit ctx level nc st).1
      (P.compareCodes level (P.visit ctx level nc st).2.1 (P.visit ctx level nc st).2.2)).2.2.2)
      e0.symm rfl]
  generalize (P.chooseTarget false ctx 100 level (P.visit ctx level nc st).1
      (P.compareCodes level (P.visit ctx level nc st).2.1 (P.visit ctx level nc st).2.2)) = ct
  generalize (P.visit ctx level nc st).1 = nc1
  obtain ⟨tc, tcell, size, s⟩ := ct
  dsimp only
  rw [← procExitG_added h]
  have hpre := procExitG_prefix h level nc1 s
  simp only [procExitG] at hpre ⊢
  generalize P.leafExit (P.classify ctx level nc1 s).1 level (P.classify ctx level nc1 s).2 = x
    at hpre ⊢
  obtain ⟨e, s'⟩ := x
  cases e with
  | done =>
    dsimp only
    have hc : (P.cheapCheck false level s').emitted = s'.emitted := h.cheap ..
    have hsw := sweep_prefixG h false nautyInf 100 (nodeFuel n (level + 1)) (n + 1) level nc1
      tc.toNat ((tcell.nextElem none).getD 0) (tcell.nextElem none) tcell 0
      (P.cheapCheck false level s')
    rw [hc] at hsw
    dsimp only at hpre
    rw [ite_eq_left rfl]
    rw [← sweep_false_addedG h level nc1 tc.toNat ((tcell.nextElem none).getD 0) (n + 1)
      (tcell.nextElem none) tcell 0, added_congr hc rfl, ← gensWords_append, ← added_trans hpre hsw]
    generalize Generic.sweep false ctx nautyInf 100 (nodeFuel n (level + 1)) (n + 1) level nc1
      tc.toNat ((tcell.nextElem none).getD 0) (tcell.nextElem none) tcell 0
      (P.cheapCheck false level s') = out
    obtain ⟨e2, idx, s2⟩ := out
    cases e2 with
    | done => exact congrArg (gensWords · n) (added_congr rfl (h.afterSweep ..))
    | _ => rfl
  | _ => simp

theorem emLawFirstG (h : EmSteps (n := n) (κ := κ) ctx) : EmLawFirstG (emWordsG (n := n) (κ := κ) ctx) ctx := by
  intro level nc st h1 hn
  rw [emWordsG, nodeFuel_succ hn, node_true_succG]
  dsimp only
  have e0 : (P.chooseTarget true ctx 100 level (P.visit ctx level nc st).1
      (P.recordFirst level (P.visit ctx level nc st).2.1 (P.visit ctx level nc st).2.2)).2.2.2.emitted =
      st.emitted :=
    (h.target ..).trans ((h.record ..).trans (h.visit ..))
  rw [added_congr (a := (P.chooseTarget true ctx 100 level (P.visit ctx level nc st).1
      (P.recordFirst level (P.visit ctx level nc st).2.1 (P.visit ctx level nc st).2.2)).2.2.2)
      e0.symm rfl]
  generalize (P.chooseTarget true ctx 100 level (P.visit ctx level nc st).1
      (P.recordFirst level (P.visit ctx level nc st).2.1 (P.visit ctx level nc st).2.2)) = ct
  generalize (P.visit ctx level nc st).1 = nc1
  obtain ⟨tc, tcell, size, s⟩ := ct
  dsimp only
  by_cases hnc : nc1 = n
  · rw [ite_eq_left hnc, ite_eq_left hnc]
    rw [added_congr rfl (h.terminal level s), added_self]
    rfl
  · rw [ite_eq_right hnc, ite_eq_right hnc]
    have hc : (P.cheapCheck true level s).emitted = s.emitted := h.cheap ..
    rw [← sweep_true_addedG h level nc1 tc.toNat ((tcell.nextElem none).getD 0) (n + 1)
      (tcell.nextElem none) tcell 0, added_congr hc rfl]
    generalize Generic.sweep true ctx nautyInf 100 (nodeFuel n (level + 1)) (n + 1) level nc1
      tc.toNat ((tcell.nextElem none).getD 0) (tcell.nextElem none) tcell 0
      (P.cheapCheck true level s) = out
    obtain ⟨e2, idx, s2⟩ := out
    cases e2 with
    | done => exact congrArg (gensWords · n) (added_congr rfl (h.afterSweep ..))
    | _ => rfl

/-- At a state that has emitted nothing, `emWordsG` is the words of the run's
`emitted`. -/
theorem emWordsG_empty (ctx : γ) (first : Bool) (level nc : Nat) (st : SearchState n κ)
    (h0 : st.emitted = #[]) :
    emWordsG ctx first level nc st =
      gensWords (Generic.node first ctx nautyInf 100 (nodeFuel n level) level nc
        st).2.emitted.toList n := by
  rw [emWordsG, added, h0, Array.size_empty, List.drop_zero]

end Generic

/-! ## The dense policy -/

section Dense

theorem target_log (first : Bool) (ctx : Ctx n) (tcLevel level numcells : Nat) (st : Search n) :
    Emission.log (chooseTarget first ctx tcLevel level numcells st).2.2.2 = Emission.log st := by
  unfold chooseTarget
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd, apply_ite Emission.log]
  repeat' first | rfl | split

theorem classify_log (ctx : Ctx n) (level numcells : Nat) (st : Search n) :
    Emission.log (classify ctx level numcells st).2 = Emission.log st := by
  unfold classify
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd, apply_ite Emission.log,
    Hex.GraphIso.Nauty.scatter_eq]
  simp only [Emission.log, ite_self]

/-- The dense policy's steps leave `emitted` alone. -/
theorem denseSteps (ctx : Ctx n) : EmSteps (P := Hex.GraphIso.Nauty.policy) ctx where
  visit _ _ _ := rfl
  record _ _ _ := rfl
  compare _ _ _ := emitted_of_log (Emission.compare_log ..)
  target _ _ _ _ _ := emitted_of_log (target_log ..)
  terminal _ _ := rfl
  classify _ _ _ := emitted_of_log (classify_log ..)
  classifyGens _ _ _ := gens_of_log (classify_log ..)
  leaf _ _ _ := rfl
  cheap _ _ _ := emitted_of_log (Emission.cheap_log ..)
  child _ _ _ _ _ := emitted_of_log (Emission.child_log ..)
  afterChild _ _ _ := rfl
  leave _ _ := rfl
  recover _ _ _ := emitted_of_log (Emission.recover_log ..)
  afterSweep _ _ _ _ _ := emitted_of_log (Emission.afterSweep_log ..)

/-- The words a dense node at `level` emits. -/
def emWords (ctx : Ctx n) (first : Bool) (level numcells : Nat) (st : Search n) : List Int :=
  gensWords (added st (hexNode first ctx level numcells st).2) n

theorem emWords_eq (ctx : Ctx n) : emWords ctx = emWordsG ctx := by
  funext first level numcells st
  rw [emWords, emWordsG, hexNode, node_eq_generic]

theorem EmLawOff.ofG {Em : Bool → Nat → Nat → Search n → List Int} {ctx : Ctx n}
    (h : EmLawOffG Em ctx) : EmLawOff Em ctx := by
  intro level nc st h1 h2
  rw [h level nc st h1 h2]
  dsimp only
  rw [sweepEmG_dense]
  rfl

theorem EmLawFirst.ofG {Em : Bool → Nat → Nat → Search n → List Int} {ctx : Ctx n}
    (h : EmLawFirstG Em ctx) : EmLawFirst Em ctx := by
  intro level nc st h1 h2
  rw [h level nc st h1 h2]
  dsimp only
  rw [sweepEmFirstG_dense]
  rfl

theorem emLawOff (ctx : Ctx n) : EmLawOff (emWords ctx) ctx :=
  EmLawOff.ofG (emWords_eq ctx ▸ emLawOffG (denseSteps ctx))

theorem emLawFirst (ctx : Ctx n) : EmLawFirst (emWords ctx) ctx :=
  EmLawFirst.ofG (emWords_eq ctx ▸ emLawFirstG (denseSteps ctx))

end Dense

/-! ## The sparse policy -/

section Sparse

theorem sparse_target_emitted (first : Bool) (g : Sparse.Graph n) (tcLevel level numcells : Nat)
    (st : Sparse.State n) :
    (Sparse.chooseTarget first g tcLevel level numcells st).2.2.2.emitted = st.emitted := by
  unfold Sparse.chooseTarget
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd]
  repeat' first | rfl | split

theorem sparse_classify_log (g : Sparse.Graph n) (level numcells : Nat) (st : Sparse.State n) :
    Emission.log (Sparse.classify g level numcells st).2 = Emission.log st := by
  unfold Sparse.classify
  simp only [Id.run_pure, apply_ite Id.run, apply_ite Prod.snd, apply_ite Emission.log,
    Hex.GraphIso.Nauty.scatter_eq]
  simp only [Emission.log, ite_self]

/-- The sparse policy's steps leave `emitted` alone. -/
theorem sparseSteps (g : Sparse.Graph n) : EmSteps (P := Sparse.policy) g where
  visit _ _ _ := rfl
  record _ _ _ := rfl
  compare _ _ _ := emitted_of_log (Emission.compare_log ..)
  target _ _ _ _ _ := sparse_target_emitted ..
  terminal _ _ := rfl
  classify _ _ _ := emitted_of_log (sparse_classify_log ..)
  classifyGens _ _ _ := gens_of_log (sparse_classify_log ..)
  leaf _ _ _ := rfl
  cheap _ _ _ := emitted_of_log (Emission.cheap_log ..)
  child _ _ _ _ st := emitted_of_log (Emission.child_log _ _ _ _ st)
  afterChild _ _ _ := rfl
  leave _ _ := rfl
  recover inf level st := emitted_of_log (Emission.recover_log inf level st)
  afterSweep first level size index st := by
    show (if first then _ else _ : Sparse.State n).emitted = _
    split
    · exact emitted_of_log (Emission.afterSweep_log first level size index st)
    · exact emitted_of_log (Emission.afterSweep_log first level size index st)

end Sparse

end NautyVerified.Proofs.Search
