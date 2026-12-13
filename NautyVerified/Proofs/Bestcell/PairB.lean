import NautyVerified.Proofs.Bestcell.Pair
import NautyVerified.Proofs.Set.Elem
import HexGraphIso.Nauty.Equitable.Basic

/-!
# Two-member cells in `bestcell`

For a cell `{lab[s], lab[s+1]}` the optimized `bestcell` (track 1, candidate `bcpair`) does
not build the cell's set: a row splits the cell exactly when it holds one of `a = lab[s]` and
`b = lab[s+1]` and not the other (`pairCell_test`), tested as
`ISELEMENT(gp, a) != ISELEMENT(gp, b)`. If `a = b` both tests agree, as the set `{a}` is never
split. `wp_pairsB`: the loop over `v1 < v2` with that test is the fold of `rowStep` over the
cell's set, as `wp_pairs` is for the word loop.
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Spec.Bestcell
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Alloc (Keep gat)
open NautyVerified.Proofs.Updatecan (tv labAt row)
open Hex.GraphIso.Nauty (VSet Ctx worksetOf worksetOf_split worksetOf_singleton)

variable {xi : ExternalCalls}

/-! ## The cell's set -/

theorem pairCell_mem {n : Nat} (lab : Array Nat) (s : Nat) (ha : lab[s]! < n) (hb : lab[s + 1]! < n)
    (v : Nat) : (worksetOf n lab s (s + 1)).mem v = (v == lab[s]! || v == lab[s + 1]!) := by
  rw [worksetOf_split (j := s) (Nat.le_refl s) (by omega), worksetOf_singleton,
    worksetOf_singleton, VSet.mem_union, VSet.mem_insert, VSet.mem_insert, VSet.mem_empty]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_or]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> simp
  · rintro (rfl | rfl)
    · exact .inl ⟨rfl, ha⟩
    · exact .inr ⟨rfl, hb⟩

/-- A row splits the set `{lab[s], lab[s+1]}` exactly when it holds one member and not the
other. -/
theorem pairCell_test {n : Nat} (lab : Array Nat) (s : Nat) (r : VSet n) (ha : lab[s]! < n)
    (hb : lab[s + 1]! < n) :
    (¬ (worksetOf n lab s (s + 1)).interIsEmpty r = true ∧
      ¬ (worksetOf n lab s (s + 1)).subset r = true) ↔ r.mem lab[s]! ≠ r.mem lab[s + 1]! := by
  have hW := pairCell_mem lab s ha hb
  have e1 : (worksetOf n lab s (s + 1)).interIsEmpty r = true ↔
      (r.mem lab[s]! = false ∧ r.mem lab[s + 1]! = false) := by
    rw [VSet.interIsEmpty_eq, VSet.isEmpty_iff, VSet.eq_empty_iff]
    simp only [VSet.mem_inter, hW]
    constructor
    · intro h; exact ⟨by simpa using h lab[s]!, by simpa using h lab[s + 1]!⟩
    · rintro ⟨h1, h2⟩ v
      by_cases e : v = lab[s]!
      · subst e; simp [h1]
      · by_cases e' : v = lab[s + 1]!
        · subst e'; simp [h2]
        · simp [e, e']
  have e2 : (worksetOf n lab s (s + 1)).subset r = true ↔
      (r.mem lab[s]! = true ∧ r.mem lab[s + 1]! = true) := by
    rw [VSet.subset_iff]
    simp only [hW]
    constructor
    · intro h; exact ⟨h _ (by simp), h _ (by simp)⟩
    · rintro ⟨h1, h2⟩ v hv
      simp only [Bool.or_eq_true, beq_iff_eq] at hv
      rcases hv with rfl | rfl <;> assumption
  rw [e1, e2]
  cases r.mem lab[s]! <;> cases r.mem lab[s + 1]! <;> simp

section
variable {n : Nat} {bg : block} {gofs : ptrofs}
  {gw : Nat → Lib.Integers.int64} {grows : Array (VSet n)} {bl : block} {lofs : ptrofs}
  {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level M : Nat}
  {bP bS bB : block}

theorem rowStep_eqB {S : List Nat} {W : VSet n} {B : Array Nat} {j v2 a b : Nat}
    (hcond : ∀ r : VSet n, (¬ W.interIsEmpty r = true ∧ ¬ W.subset r = true) ↔ r.mem a ≠ r.mem b) :
    (if grows[lab[S[j]!]!]!.mem a ≠ grows[lab[S[j]!]!]!.mem b then bumped B j v2 else B) =
      rowStep ⟨grows⟩ lab S.toArray W v2 B j := by
  unfold rowStep
  simp only [List.getElem!_toArray]
  by_cases hc : grows[lab[S[j]!]!]!.mem a ≠ grows[lab[S[j]!]!]!.mem b
  · rw [ite_eq_left hc, ite_eq_left ((hcond _).2 hc)]; rfl
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc ((hcond _).1 h))]

theorem wp_testB {Q : Post} {le : temp_env} {m : mem}
    (h : Frame m le bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    {bv : Nat → val} (hb : ArrayAt m .Mint32 bB 0 bv (n + 2)) {B : Array Nat}
    (hbv : ∀ x < B.size, bv x = .Vint (ir (B[x]! : Int))) (hBn : B.size ≤ n)
    {j v2 : Nat} (hj : j < v2) (hv2 : v2 < B.size)
    (hv1v : PTree.get id.v1 le = some (.Vint (ir j)))
    (hv2v : PTree.get id.v2 le = some (.Vint (ir v2)))
    {u a b : Nat} (hu : u < n) (ha : a < n) (hb' : b < n)
    (hgp : PTree.get id.gp le =
      some (.Vptr bg (ptrTo (intOfZ (Ptrofs.unsigned gofs)) 8 (M * u))))
    (hav : PTree.get Source.dense.id.wlo le = some (.Vint (ir a)))
    (hbvv : PTree.get Source.dense.id.wn le = some (.Vint (ir b)))
    (hQ : ∀ m' bv', ArrayAt m' .Mint32 bB 0 bv' (n + 2) →
      (∀ x < B.size, bv' x = .Vint (ir ((if grows[u]!.mem a ≠ grows[u]!.mem b then bumped B j v2
        else B)[x]! : Int))) →
      Unch m m' (· = bB) → Keep m m' bB → Q.normal E0 empty_env le m') :
    Wp xi ge Source.dense.fn.«naugraph:bestcell» testB Q empty_env le m := by
  have hnlt := h.nlt
  have hMlt := h.Mlt
  have hnM := h.nM
  have hrow := h.graph.row hu
  have hrep := setRep_row h hu
  have hea := Set.eval_isElement (e := empty_env) (le := le) (s := id.gp)
    (bitId := id.bit) (a := tv Source.dense.id.wlo) hrow (by omega) hgp
    (by simp only [Exec.evalExpr]; exact hav) rfl (by omega) (by omega) h.bit rfl find_naugraphBit
  have heb := Set.eval_isElement (e := empty_env) (le := le) (s := id.gp)
    (bitId := id.bit) (a := tv Source.dense.id.wn) hrow (by omega) hgp
    (by simp only [Exec.evalExpr]; exact hbvv) rfl (by omega) (by omega) h.bit rfl find_naugraphBit
  rw [hrep.2 a (by omega)] at hea
  rw [hrep.2 b (by omega)] at heb
  simp only [testB]
  wp_step; wp_step
  apply wp_if_eval
  simp only [Exec.evalExpr] at hea heb ⊢
  rw [hea, heb]
  have key : ∀ p q : Bool, Cfrontend.Cop.sem_binary_operation ge.genv_cenv .One
      (if p = true then Vtrue else Vfalse) tint (if q = true then Vtrue else Vfalse) tint m =
      some (if p ≠ q then Vtrue else Vfalse) := by
    intro p q; cases p <;> cases q <;> rfl
  simp only [Val.of_bool, typeof]
  rw [key]
  by_cases hc : grows[u]!.mem a ≠ grows[u]!.mem b
  · rw [ite_eq_left hc]
    simp only [Vtrue, cop,
      show Lib.Integers.Int.eq Lib.Integers.Int.one Lib.Integers.Int.zero = false from rfl,
      Bool.not_false]
    wp_step
    refine wp_bump h hb id.v1 j B[j]! (by omega) hv1v (hbv j (by omega)) ?_
    intro m1 hb1 hu1 hk1
    simp only [E0_append]
    have hf3 := h.unch (m' := m1) (hu1.mono fun _ hz => .inr (.inr hz))
    refine wp_bump hf3 hb1 id.v2 v2 B[v2]! (by omega) hv2v
      (by simp only [upd]; rw [ite_eq_right (by omega)]; exact hbv v2 hv2) ?_
    intro m2 hb2 hu2 hk2
    refine hQ m2 _ hb2 (fun x hx => ?_) (hu1.trans hu2) (hk1.trans hk2)
    rw [ite_eq_left hc]
    exact bumped_get B hbv (by omega) (by omega) hv2 hx
  · rw [ite_eq_right hc]
    simp only [Vfalse, cop,
      show Lib.Integers.Int.eq Lib.Integers.Int.zero Lib.Integers.Int.zero = true from rfl,
      Bool.not_true]
    apply wp_skip
    refine hQ m bv hb (fun x hx => ?_) (Unch.refl _ _) (Keep.refl _ _)
    rw [ite_eq_right hc]; exact hbv x hx

theorem wp_pairB {Q : Post} {le : temp_env} {m : mem}
    (h : Frame m le bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    {wv : Nat → val} (hw : ArrayAt m .Mint32 bP 0 wv n) {S : List Nat}
    (hwS : ∀ k < S.length, wv k = .Vint (ir (S[k]! : Int))) (hSn : ∀ k < S.length, S[k]! < n)
    {W : VSet n} {a b : Nat} (ha : a < n) (hb' : b < n)
    (hcond : ∀ r : VSet n, (¬ W.interIsEmpty r = true ∧ ¬ W.subset r = true) ↔ r.mem a ≠ r.mem b)
    (hav : PTree.get Source.dense.id.wlo le = some (.Vint (ir a)))
    (hbvv : PTree.get Source.dense.id.wn le = some (.Vint (ir b)))
    {bv : Nat → val} (hb : ArrayAt m .Mint32 bB 0 bv (n + 2)) {B : Array Nat}
    (hbv : ∀ x < B.size, bv x = .Vint (ir (B[x]! : Int))) (hBs : B.size = S.length)
    (hSlen : S.length ≤ n) {j v2 : Nat} (hj : j < v2) (hv2 : v2 < S.length)
    (hv1v : PTree.get id.v1 le = some (.Vint (ir j)))
    (hv2v : PTree.get id.v2 le = some (.Vint (ir v2)))
    (hQ : ∀ le' m' bv', ArrayAt m' .Mint32 bB 0 bv' (n + 2) →
      (∀ x < B.size, bv' x = .Vint (ir ((rowStep ⟨grows⟩ lab S.toArray W v2 B j)[x]! : Int))) →
      Unch m m' (· = bB) → Keep m m' bB →
      (∀ x, x ≠ id.gp → PTree.get x le' = PTree.get x le) →
      Q.normal E0 empty_env le' m') :
    Wp xi ge Source.dense.fn.«naugraph:bestcell» pairB Q empty_env le m := by
  have hnlt := h.nlt
  have hMlt := h.Mlt
  have hjS : S[j]! < n := hSn j (by omega)
  have hu : lab[S[j]!]! < n := h.lsmall _ hjS
  let u := lab[S[j]!]!
  let baseg := intOfZ (Ptrofs.unsigned gofs)
  have ewp := eval_wp h hw (tv id.v1) j (by omega) hv1v rfl
  rw [hwS j (by omega)] at ewp
  have hlab := eval_lab h (gat id.wp (tv id.v1)) S[j]! hjS ewp rfl
  have hrowg : Exec.evalExpr ge empty_env le m (row id.g (labAt (gat id.wp (tv id.v1)))) =
      some (.Vptr bg (ptrTo baseg 8 (M * u))) := by
    have e1 : Exec.evalExpr ge empty_env le m (.Ecast (Set.pv id.g) (tptr tulong)) =
        some (.Vptr bg gofs) := by simp only [Exec.evalExpr, h.hg, typeof, cop]
    have e3 : Exec.evalExpr ge empty_env le m (.Ecast (labAt (gat id.wp (tv id.v1))) tulong) =
        some (.Vlong (lr (u : Int))) := by
      rw [Exec.evalExpr, hlab]
      simp only [typeof, cop]
      rw [cast_int_long_ir (a := (lab[S[j]!]! : Int)) ⟨by omega, by omega⟩]
    rw [Exec.evalExpr, e1, Exec.evalExpr, show Exec.evalExpr ge empty_env le m (tv id.m) = _ from h.hm, e3]
    simp only [typeof, cop, Graph.mul_lr (show M < 2147483648 by omega)]
    rw [show ((M : Int) * (u : Int)) = ((M * u : Nat) : Int) by push_cast; rfl,
      Graph.add_ptrTo_long]
  simp only [pairB]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [hrowg]
  simp only [E0_append]
  let le1 := PTree.set id.gp (.Vptr bg (ptrTo baseg 8 (M * u))) le
  have hf1 := h.temps (le' := le1) fun x hx => temps_gso _ _ (by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  refine wp_testB hf1 hb hbv (by omega) hj (by omega)
    (by rw [temps_gso _ _ (by decide)]; exact hv1v) (by rw [temps_gso _ _ (by decide)]; exact hv2v)
    hu ha hb' (temps_gss _ _ _) (by rw [temps_gso _ _ (by decide)]; exact hav)
    (by rw [temps_gso _ _ (by decide)]; exact hbvv) ?_
  intro m2 bv2 hb2 hbv2 hu2 hk2
  refine hQ le1 m2 bv2 hb2 (fun x hx => ?_) hu2 hk2 fun x hx => temps_gso _ _ hx
  rw [hbv2 x hx, rowStep_eqB hcond]

/-- The temporaries the two-member `v1` loop sets. -/
def PairBT (x : Common.AST.ident) : Prop := x ≠ id.v1 ∧ x ≠ id.gp

theorem wp_pairsB {Q : Post} {le : temp_env} {m : mem}
    (h : Frame m le bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    {wv : Nat → val} (hw : ArrayAt m .Mint32 bP 0 wv n) {S : List Nat}
    (hwS : ∀ k < S.length, wv k = .Vint (ir (S[k]! : Int))) (hSn : ∀ k < S.length, S[k]! < n)
    {W : VSet n} {a b : Nat} (ha : a < n) (hb' : b < n)
    (hcond : ∀ r : VSet n, (¬ W.interIsEmpty r = true ∧ ¬ W.subset r = true) ↔ r.mem a ≠ r.mem b)
    (hav : PTree.get Source.dense.id.wlo le = some (.Vint (ir a)))
    (hbvv : PTree.get Source.dense.id.wn le = some (.Vint (ir b)))
    {bv : Nat → val} (hb : ArrayAt m .Mint32 bB 0 bv (n + 2)) {B : Array Nat}
    (hbv : ∀ x < B.size, bv x = .Vint (ir (B[x]! : Int))) (hBs : B.size = S.length)
    (hSlen : S.length ≤ n) {v2 : Nat} (hv2 : v2 < S.length)
    (hv2v : PTree.get id.v2 le = some (.Vint (ir v2)))
    (hQ : ∀ le' m' bv', ArrayAt m' .Mint32 bB 0 bv' (n + 2) →
      (∀ x < B.size, bv' x =
        .Vint (ir (((List.range v2).foldl (rowStep ⟨grows⟩ lab S.toArray W v2) B)[x]! : Int))) →
      Unch m m' (· = bB) → Keep m m' bB → (∀ x, PairBT x → PTree.get x le' = PTree.get x le) →
      Q.normal E0 empty_env le' m') :
    Wp xi ge Source.dense.fn.«naugraph:bestcell» pairsB Q empty_env le m := by
  have hnlt := h.nlt
  let R := fun k => (List.range k).foldl (rowStep ⟨grows⟩ lab S.toArray W v2) B
  have hRs : ∀ k, (R k).size = B.size := fun k => size_row _ _ _ _ _ _ _
  let Inv := fun (k : Nat) (le' : temp_env) (m' : mem) => k ≤ v2 ∧
    PTree.get id.v1 le' = some (.Vint (ir k)) ∧ ∃ bv', ArrayAt m' .Mint32 bB 0 bv' (n + 2) ∧
      (∀ x < B.size, bv' x = .Vint (ir ((R k)[x]! : Int))) ∧ Unch m m' (· = bB) ∧
      Keep m m' bB ∧ ∀ x, PairBT x → PTree.get x le' = PTree.get x le
  let Mid := fun (k : Nat) (le' : temp_env) (m' : mem) =>
    PTree.get id.v1 le' = some (.Vint (ir k)) ∧ k < v2 ∧ ∃ bv', ArrayAt m' .Mint32 bB 0 bv' (n + 2) ∧
      (∀ x < B.size, bv' x = .Vint (ir ((R (k + 1))[x]! : Int))) ∧ Unch m m' (· = bB) ∧
      Keep m m' bB ∧ ∀ x, PairBT x → PTree.get x le' = PTree.get x le
  have hv2' : ∀ le', (∀ x, PairBT x → PTree.get x le' = PTree.get x le) →
      PTree.get id.v2 le' = some (.Vint (ir v2)) := fun le' ho => by
    rw [ho _ (by unfold PairBT; decide)]; exact hv2v
  refine wp_forLoop id.v1 id.v2 pairB v2 (by omega) Inv Mid ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hv1, -, -, -, -, -, ho⟩
    exact ⟨hk, hv1, hv2' le' ho⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, bv, hb, hbv, Unch.refl _ _, Keep.refl _ _,
      fun x hx => temps_gso _ _ hx.1⟩
  · rintro k le' m' hk ⟨-, hv1, bv', hbA, hbv', hu, hkp, ho⟩
    have hf := (h.unch (m' := m') (hu.mono fun _ hz => .inr (.inr hz))).temps (le' := le')
      fun x hx => ho x (by unfold PairBT; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    refine wp_pairB hf (hw.unch hu h.dPB) hwS hSn ha hb' hcond
      (by rw [ho _ (by unfold PairBT; decide)]; exact hav)
      (by rw [ho _ (by unfold PairBT; decide)]; exact hbvv) hbA
      (fun x hx => by rw [hRs] at hx; exact hbv' x hx) (by rw [hRs]; exact hBs) hSlen hk hv2 hv1
      (hv2' le' ho) ?_
    intro le2 m2 bv2 hb2 hbv2 hu2 hk2 ho2
    refine ⟨rfl, by rw [ho2 _ (by decide)]; exact hv1, hk, bv2, hb2, fun x hx => ?_,
      hu.trans hu2, hkp.trans hk2, fun x hx => by rw [ho2 x hx.2, ho x hx]⟩
    rw [hbv2 x (by rw [hRs]; exact hx)]
    simp only [R]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · rintro k le' m' ⟨hv1, hk, bv', hb', hbv', hu, hkp, ho⟩
    exact ⟨hv1, by omega, temps_gss _ _ _, bv', hb', hbv', hu, hkp,
      fun x hx => by rw [temps_gso _ _ hx.1, ho x hx]⟩
  · rintro le' m' ⟨-, -, bv', hb', hbv', hu, hkp, ho⟩
    exact hQ le' m' bv' hb' hbv' hu hkp ho

end

end NautyVerified.Proofs.Bestcell
