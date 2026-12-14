import NautyVerified.Proofs.BestcellCore.Hex

/-!
# The model's final state

`run_final`: on `Inputs`, `BestcellCore.run` returns HexGraphIso's `bestcell` and a final state
the C walk of `bestcell_core` can match: `workperm` holds the starts `S` of the nonsingleton
cells, then their first labels, then its entry contents; `bucket` holds the counts below
`|S|` and its entry contents above; `workset` holds its entry words if no round took the
window path, else the set of the last such round's cell (`MW`, by `Bestcell.lastWin`).
-/

namespace NautyVerified.BestcellCore

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Spec.Bestcell
open NautyVerified.RefineCells (upd)
open NautyVerified.Proofs.Bestcell (lastWin)

theorem bump_bucket {v1 v2 x : Nat} (s : St) (h1 : x ≠ v1) (h2 : x ≠ v2) :
    (bump v1 v2 s).bucket x = s.bucket x := by
  simp only [bump, upd, h1, h2, ite_false]

theorem pairs_keep (P : Par) (nnt v2 a b : Nat) : ∀ k j (s : St), j + k ≤ v2 →
    (pairs P nnt v2 a b k j s).workset = s.workset ∧
    (pairs P nnt v2 a b k j s).workperm = s.workperm ∧
    ∀ x, v2 < x → (pairs P nnt v2 a b k j s).bucket x = s.bucket x
  | 0, _, _, _ => ⟨rfl, rfl, fun _ _ => rfl⟩
  | k + 1, j, s, hk => by
    rw [pairs]
    obtain ⟨h1, h2, h3⟩ := pairs_keep P nnt v2 a b k (j + 1)
      (if pairTest (row P (s.workperm (nnt + j)).toNat) a b then bump j v2 s else s) (by omega)
    refine ⟨h1.trans ?_, h2.trans ?_, fun x hx => (h3 x hx).trans ?_⟩
    · split <;> rfl
    · split <;> rfl
    · split
      · exact bump_bucket s (by omega) (by omega)
      · rfl

theorem pairsW_keep (P : Par) (nnt v2 wlo wn : Nat) : ∀ k j (s : St), j + k ≤ v2 →
    (pairsW P nnt v2 wlo wn k j s).workset = s.workset ∧
    (pairsW P nnt v2 wlo wn k j s).workperm = s.workperm ∧
    ∀ x, v2 < x → (pairsW P nnt v2 wlo wn k j s).bucket x = s.bucket x
  | 0, _, _, _ => ⟨rfl, rfl, fun _ _ => rfl⟩
  | k + 1, j, s, hk => by
    rw [pairsW]
    obtain ⟨h1, h2, h3⟩ := pairsW_keep P nnt v2 wlo wn k (j + 1) _ (by omega)
    refine ⟨h1.trans ?_, h2.trans ?_, fun x hx => (h3 x hx).trans ?_⟩
    · split <;> rfl
    · split <;> rfl
    · split
      · exact bump_bucket s (by omega) (by omega)
      · rfl

section
variable {n : Nat} {ctx : Ctx n} {lab ptn : Array Nat} {level : Nat} {P : Par}

/-- The model's `workset` against the C's description (`Bestcell.WsIs`): the entry words
`ws0` if no round took the window path, else the last such round's cell. -/
def MW (n : Nat) (lab ptn : Array Nat) (level : Nat) (S : List Nat) (M : Nat)
    (ws0 : Nat → BitVec 64) : Option Nat → (Nat → BitVec 64) → Prop
  | none, ws => ∀ w < M, ws w = ws0 w
  | some v, ws => SetRep ws M (worksetOf n lab S[v]! (cellEnd ptn level S[v]!))

theorem round_keep (h : Inputs ctx lab ptn level P) {S : List Nat} {W : Nat → Int}
    (hS : ∀ v < S.length, S[v]! < n ∧ level < ptn[S[v]!]!)
    (hW1 : ∀ v < S.length, W v = (S[v]! : Int)) {v2 : Nat} (hv2 : v2 < S.length) {s s' : St}
    (hw : s.workperm = W) (hr : round P S.length v2 s = some s') :
    s'.workperm = W ∧ (∀ x, S.length ≤ x → s'.bucket x = s.bucket x) ∧
      (ptn[S[v2]! + 1]! ≤ level → s'.workset = s.workset) ∧
      (¬ ptn[S[v2]! + 1]! ≤ level →
        SetRep s'.workset P.m (worksetOf n lab S[v2]! (cellEnd ptn level S[v2]!))) := by
  obtain ⟨hin, hgt⟩ := hS v2 hv2
  have sp := cellEnd_spec h.ptn_size hin h.last
  have hi1 : S[v2]! + 1 < n := by
    have := h.last; have := h.n_pos
    rcases Nat.lt_or_ge (S[v2]! + 1) n with e | e
    · exact e
    · have : S[v2]! = n - 1 := by omega
      rw [this] at hgt; omega
  unfold round at hr
  dsimp only at hr
  rw [hw, hW1 v2 hv2, Int.toNat_natCast, h.ptnEq _ hi1, h.level_eq] at hr
  by_cases hp : ptn[S[v2]! + 1]! ≤ level
  · rw [if_pos (show ((ptn[S[v2]! + 1]! : Nat) : Int) ≤ level by omega)] at hr
    cases hr
    obtain ⟨k1, k2, k3⟩ := pairs_keep P S.length v2 (P.lab S[v2]!).toNat (P.lab (S[v2]! + 1)).toNat
      v2 0 s (by omega)
    exact ⟨k2.trans hw, fun x hx => k3 x (by omega), fun _ => k1, fun h' => absurd hp h'⟩
  · rw [if_neg (show ¬ (((ptn[S[v2]! + 1]! : Nat) : Int) ≤ level) by omega)] at hr
    obtain ⟨c1, c2, c3⟩ := clear_spec P.m 0 s
    have hz : SetRep (clear P.m 0 s).workset P.m
        (NautyVerified.Proofs.Bestcell.part n lab S[v2]! (S[v2]! - S[v2]!)) := by
      rw [Nat.sub_self]
      exact setRep_zero h.n_le fun w hw' => by rw [c3 w, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
    obtain ⟨s2, e2, w2, b2, r2⟩ := addCell_sim h hin P.n S[v2]! (clear P.m 0 s) (Nat.le_refl _)
      sp.1 (by rw [h.n_eq]; omega) hz
    rw [e2] at hr
    dsimp only at hr
    split at hr
    · rename_i wlo wn _ _
      cases hr
      obtain ⟨k1, k2, k3⟩ := pairsW_keep P S.length v2 wlo wn v2 0 s2 (by omega)
      refine ⟨k2.trans (w2.trans (c1.trans hw)), fun x hx => (k3 x (by omega)).trans (by rw [b2, c2]),
        fun h' => absurd h' hp, fun _ => ?_⟩
      rw [k1]; exact r2
    · cases hr

theorem rows_keep (h : Inputs ctx lab ptn level P) {S : List Nat} {W : Nat → Int}
    (hS : ∀ v < S.length, S[v]! < n ∧ level < ptn[S[v]!]!)
    (hW1 : ∀ v < S.length, W v = (S[v]! : Int)) (ws0 : Nat → BitVec 64) :
    ∀ k v2 (s s' : St), 1 ≤ v2 → v2 + k ≤ S.length → s.workperm = W →
      MW n lab ptn level S P.m ws0 (lastWin ptn level S v2) s.workset →
      rows P S.length k v2 s = some s' →
      s'.workperm = W ∧ (∀ x, S.length ≤ x → s'.bucket x = s.bucket x) ∧
        MW n lab ptn level S P.m ws0 (lastWin ptn level S (v2 + k)) s'.workset
  | 0, v2, s, s', _, _, hw, hm, hr => by
    cases hr; exact ⟨hw, fun _ _ => rfl, hm⟩
  | k + 1, v2, s, s', h1, hk, hw, hm, hr => by
    rw [rows] at hr
    split at hr
    · rename_i s1 e1
      obtain ⟨a1, a2, a3, a4⟩ := round_keep h hS hW1 (show v2 < S.length by omega) hw e1
      have hm1 : MW n lab ptn level S P.m ws0 (lastWin ptn level S (v2 + 1)) s1.workset := by
        simp only [lastWin]
        by_cases hp : ptn[S[v2]! + 1]! ≤ level
        · rw [if_neg (fun h' => h'.2 hp), a3 hp]; exact hm
        · rw [if_pos ⟨h1, hp⟩]; exact a4 hp
      obtain ⟨b1, b2, b3⟩ := rows_keep h hS hW1 ws0 k (v2 + 1) s1 s' (by omega) (by omega) a1 hm1 hr
      refine ⟨b1, fun x hx => (b2 x hx).trans (a2 x hx), ?_⟩
      rw [show v2 + (k + 1) = v2 + 1 + k by omega]; exact b3
    · cases hr

/-- The run of the model on `Inputs`, with its final state. -/
theorem run_final (h : Inputs ctx lab ptn level P) (s : St) :
    let S := startsOf (cells.go ptn level n (n - 0) 0)
    ∃ sF, run P s = some (((bestcell ctx lab ptn level : Nat) : Int), sF) ∧
      (∀ j, sF.workperm j = if j < S.length then (S[j]! : Int)
        else if j < 2 * S.length then (lab[S[j - S.length]!]! : Int) else s.workperm j) ∧
      (∀ j < S.length, sF.bucket j = (((List.range' 1 (S.length - 1)).foldl
        (rowsStep ctx lab ptn level S.toArray) (Array.replicate S.length 0))[j]! : Int)) ∧
      (∀ j, S.length ≤ j → sF.bucket j = s.bucket j) ∧
      MW n lab ptn level S P.m s.workset (lastWin ptn level S S.length) sF.workset := by
  intro S
  obtain ⟨sF, hrun⟩ := run_bestcell s h
  refine ⟨sF, hrun, ?_⟩
  unfold run at hrun
  rw [ite_eq_left h.dom, h.n_eq, starts_sim h (n + 1) 0 0 s (Nat.zero_le _) (by omega)] at hrun
  dsimp only at hrun
  rw [Nat.zero_add] at hrun
  have hSm : ∀ v < S.length, S[v]! < n ∧ level < ptn[S[v]!]! := by
    intro v hv
    rw [getElem!_pos S v hv]
    have := mem_starts h.ptn_size h.last (n - 0) 0 S[v] (List.getElem_mem hv)
    exact ⟨this.2.1, this.2.2⟩
  by_cases h0 : S.length = 0
  · rw [if_pos h0] at hrun
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
    have hS0 : S = [] := List.eq_nil_of_length_eq_zero h0
    refine ⟨fun j => ?_, fun j hj => absurd hj (by omega), fun j _ => rfl, ?_⟩
    · show placed s.workperm 0 S j = _
      rw [hS0, placed_nil]; simp
    · rw [h0]; exact fun w _ => rfl
  · rw [if_neg h0] at hrun
    obtain ⟨z1, z2, z3⟩ := zeroDown_spec S.length { s with workperm := placed s.workperm 0 S }
    obtain ⟨k1, k2, k3⟩ := cache_spec P S.length S.length 0
      (zeroDown S.length { s with workperm := placed s.workperm 0 S }) (by omega)
    generalize hs1 : cache P S.length S.length 0
      (zeroDown S.length { s with workperm := placed s.workperm 0 S }) = s1 at k1 k2 k3 hrun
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
    rw [e2] at hrun
    dsimp only at hrun
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
    have hm0 : MW n lab ptn level S P.m s.workset (lastWin ptn level S 1) s1.workset := by
      rw [NautyVerified.Proofs.Bestcell.lastWin_one]
      intro w _
      rw [k2, z2]
    obtain ⟨c1, c2, c3⟩ := rows_keep h hSm hW1 s.workset (S.length - 1) 1 s1 s2 (Nat.le_refl _)
      (by omega) rfl hm0 e2
    refine ⟨fun j => ?_, fun j hj => b2.2 j hj, fun j hj => ?_, ?_⟩
    · rw [c1, k3 j, z1]
      by_cases hj : j < S.length
      · rw [ite_eq_right (by omega), if_pos hj]
        simp only [placed]; rw [ite_eq_left (by omega), Nat.sub_zero]
      · rw [if_neg hj]
        by_cases hj2 : j < 2 * S.length
        · rw [ite_eq_left (by omega), if_pos hj2]
          simp only [placed]
          rw [ite_eq_left (by omega), Nat.sub_zero, Int.toNat_natCast,
            h.labEq _ (hSm _ (by omega)).1]
        · rw [ite_eq_right (by omega), if_neg hj2]
          simp only [placed]; rw [ite_eq_right (by omega)]
    · rw [c2 j hj, k1, z3 j, ite_eq_right (by omega)]
    · rw [show 1 + (S.length - 1) = S.length by omega] at c3; exact c3

end

end NautyVerified.BestcellCore
