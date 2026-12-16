import HexGraphIso.Nauty.Policy.Emission
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.Bestcell
import NautyVerified.Spec.Firstterminal
import NautyVerified.Spec.InvPerm
import NautyVerified.Spec.NodeOkOff
import NautyVerified.Spec.PartOk
import NautyVerified.Spec.Processnode
import NautyVerified.Spec.Recover
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.WordCmp
import Track4.Shared.Fn.Search.Spec
import Track4.Shared.Fn.Search.Sweep
import Track4.Shared.Lib.NautyState
import Track4.Shared.Lib.NautyStateSpec

/-! Declarations of `Track4.Fn.Search.Emit` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.Search.Emit` imports this module. -/

namespace Track4Emit

open Hex.GraphIso.Nauty

open Generic (Policy)

open Track4Sweep

open Track4.NautyState (nautyInf nodeFuel)

open Track4.Search (genWords gensWords)

variable {n : Nat}

/-- `processnode`'s exit at an off-path node. -/
abbrev procExit {n : Nat} (ctx : Ctx n) (level numcells : Nat) (st : Search n) : Exit × Search n :=
  leafExit (classify ctx level numcells st).1 level (classify ctx level numcells st).2

/-- What `processnode` writes. -/
abbrev procWords {n : Nat} (ctx : Ctx n) (level numcells : Nat) (st : Search n) : List Int :=
  if (procExit ctx level numcells st).2.numgenerators = st.numgenerators + 1 then
    genWords (procExit ctx level numcells st).2.workperm n else []

/-- What an off-path sweep emits from vertex `tv` on. -/
def sweepEm (Em : Bool → Nat → Nat → Search n → List Int) (ctx : Ctx n)
    (level nc tc tv1 : Nat) : Nat → Option Nat → VSet n → Search n → List Int
  | _, none, _, _ => []
  | 0, some _, _, _ => []
  | cfuel + 1, some tv, tcell, st =>
    Em false (level + 1) (nc + 1) (child false level tc tv st) ++
      match otherChild ctx nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell st with
      | (.done, tcell', st') => sweepEm Em ctx level nc tc tv1 cfuel (tcell'.nextElem (some tv)) tcell' st'
      | _ => []

/-- `Em` at off-path nodes: `processnode`'s words, then, at an internal node,
the sweep's. -/
def EmLawOff (Em : Bool → Nat → Nat → Search n → List Int) (ctx : Ctx n) : Prop :=
  ∀ level nc st, 1 ≤ level → level ≤ n →
    Em false level nc st =
      let v := visit ctx level nc st
      let st₁ := compareCodes level v.2.1 v.2.2
      let ct := chooseTarget false ctx 100 level v.1 st₁
      let lx := procExit ctx level v.1 ct.2.2.2
      procWords ctx level v.1 ct.2.2.2 ++
        if lx.1 matches .done then
          sweepEm Em ctx level v.1 ct.1.toNat ((ct.2.1.nextElem none).getD 0) (n + 1)
            (ct.2.1.nextElem none) ct.2.1 (cheapCheck false level lx.2)
        else []

section Em

variable {κ γ : Type} [P : Generic.Policy (SearchState n κ) n (γ := γ)]

/-- `procExit` for the policy `P`. -/
abbrev procExitG (G : γ) (level numcells : Nat) (st : SearchState n κ) :
    Exit × SearchState n κ :=
  P.leafExit (P.classify G level numcells st).1 level (P.classify G level numcells st).2

/-- `procWords` for the policy `P`. -/
abbrev procWordsG (G : γ) (level numcells : Nat) (st : SearchState n κ) : List Int :=
  if (procExitG G level numcells st).2.numgenerators = st.numgenerators + 1 then
    genWords (procExitG G level numcells st).2.workperm n else []

/-- `sweepEm` for the policy `P`. -/
def sweepEmG (Em : Bool → Nat → Nat → SearchState n κ → List Int) (G : γ)
    (level nc tc tv1 : Nat) : Nat → Option Nat → VSet n → SearchState n κ → List Int
  | _, none, _, _ => []
  | 0, some _, _, _ => []
  | cfuel + 1, some tv, tcell, st =>
    Em false (level + 1) (nc + 1) (P.child false level tc tv st) ++
      match otherChildG G nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell st with
      | (.done, tcell', st') =>
        sweepEmG Em G level nc tc tv1 cfuel (tcell'.nextElem (some tv)) tcell' st'
      | _ => []

/-- `sweepEmFirst` for the policy `P`. -/
def sweepEmFirstG (Em : Bool → Nat → Nat → SearchState n κ → List Int) (G : γ)
    (level nc tc tv1 : Nat) : Nat → Option Nat → VSet n → SearchState n κ → List Int
  | _, none, _, _ => []
  | 0, some _, _, _ => []
  | cfuel + 1, some tv, tcell, st =>
    (if P.orbit st tv == tv then Em (tv == tv1) (level + 1) (nc + 1) (P.child true level tc tv st)
      else []) ++
      match firstChildG G nautyInf 100 (nodeFuel n (level + 1)) level nc tc tv1 tv tcell st with
      | (.done, tcell', st') =>
        sweepEmFirstG Em G level nc tc tv1 cfuel (tcell'.nextElem (some tv)) tcell' st'
      | _ => []

/-- `EmLawOff` for the policy `P`. -/
def EmLawOffG (Em : Bool → Nat → Nat → SearchState n κ → List Int) (G : γ) : Prop :=
  ∀ level nc st, 1 ≤ level → level ≤ n →
    Em false level nc st =
      let v := P.visit G level nc st
      let st₁ := P.compareCodes level v.2.1 v.2.2
      let ct := P.chooseTarget false G 100 level v.1 st₁
      let lx := procExitG G level v.1 ct.2.2.2
      procWordsG G level v.1 ct.2.2.2 ++
        if lx.1 matches .done then
          sweepEmG Em G level v.1 ct.1.toNat ((ct.2.1.nextElem none).getD 0) (n + 1)
            (ct.2.1.nextElem none) ct.2.1 (P.cheapCheck false level lx.2)
        else []

/-- `EmLawFirst` for the policy `P`. -/
def EmLawFirstG (Em : Bool → Nat → Nat → SearchState n κ → List Int) (G : γ) : Prop :=
  ∀ level nc st, 1 ≤ level → level ≤ n →
    Em true level nc st =
      let v := P.visit G level nc st
      let st₁ := P.recordFirst level v.2.1 v.2.2
      let ct := P.chooseTarget true G 100 level v.1 st₁
      if v.1 = n then [] else
        sweepEmFirstG Em G level v.1 ct.1.toNat ((ct.2.1.nextElem none).getD 0) (n + 1)
          (ct.2.1.nextElem none) ct.2.1 (P.cheapCheck true level ct.2.2.2)

end Em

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

end Generic

end Track4Emit
