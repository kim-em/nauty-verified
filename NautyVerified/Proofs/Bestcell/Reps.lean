import NautyVerified.Proofs.Bestcell.Starts

/-!
# The representatives in `workperm[nnt..2*nnt)`

The optimized `bestcell` (track 1, candidate `bcrep`) stores each nontrivial cell's
representative row index `lab[workperm[v]]` in `workperm[nnt+v]`, so the row loops read one
array element instead of two. Every nontrivial cell has at least two members, so there are at
most `n/2` of them (`starts_len2`) and the copies fit in `workperm`. `wp_reps`: the copy loop
leaves the starts in place and writes the representatives above them (`repW`).
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Spec.Bestcell
open NautyVerified.Proofs.Alloc (Keep)
open NautyVerified.Proofs.Updatecan (tv labAt)
open Hex.GraphIso.Nauty (VSet cellEnd cells)

variable {xi : ExternalCalls}

/-- From `c`, the nontrivial cells number at most `(n - c) / 2`. -/
theorem starts_len2 {ptn : Array Nat} {level n : Nat} (hs : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) :
    ∀ F c, n - c ≤ F → 2 * (startsOf (cells.go ptn level n (n - c) c)).length ≤ n - c := by
  intro F
  induction F with
  | zero =>
    intro c hd
    rw [starts_end _ _ (by omega)]
    simp
  | succ F ih =>
    intro c hd
    by_cases hc : c < n
    · rw [starts_step hs hlast hc]
      have sp := cellEnd_spec hs hc hlast
      have hr := ih (cellEnd ptn level c + 1) (by omega)
      by_cases hp : level < ptn[c]!
      · have hne := cellEnd_ne hs hlast hc hp
        rw [ite_eq_left hp, List.length_append, List.length_singleton]
        omega
      · rw [ite_eq_right hp, List.nil_append]
        omega
    · rw [starts_end _ _ (by omega)]
      simp

/-- `workperm` after the copy loop has run `k` times. -/
def repW (wv : Nat → val) (lab : Array Nat) (S : List Nat) (k : Nat) : Nat → val := fun p =>
  if S.length ≤ p ∧ p < S.length + k then .Vint (ir (lab[S[p - S.length]!]! : Int)) else wv p

theorem repW_lo (wv : Nat → val) (lab : Array Nat) (S : List Nat) (k : Nat) {p : Nat}
    (hp : p < S.length) : repW wv lab S k p = wv p := by
  simp only [repW]; rw [ite_eq_right (by omega)]

theorem repW_hi (wv : Nat → val) (lab : Array Nat) (S : List Nat) {k : Nat}
    (hk : k < S.length) :
    repW wv lab S S.length (S.length + k) = .Vint (ir (lab[S[k]!]! : Int)) := by
  simp only [repW]; rw [ite_eq_left (by omega), show S.length + k - S.length = k by omega]

theorem repW_succ (wv : Nat → val) (lab : Array Nat) (S : List Nat) (k p : Nat) :
    upd (repW wv lab S k) (S.length + k) (.Vint (ir (lab[S[k]!]! : Int))) p =
      repW wv lab S (k + 1) p := by
  simp only [upd, repW]
  by_cases hp : p = S.length + k
  · subst hp; rw [ite_eq_left rfl, ite_eq_left (by omega), show S.length + k - S.length = k by omega]
  · rw [ite_eq_right hp]
    by_cases hq : S.length ≤ p ∧ p < S.length + k
    · rw [ite_eq_left hq, ite_eq_left (by omega)]
    · rw [ite_eq_right hq, ite_eq_right (by omega)]

section
variable {n : Nat} {bg : block} {gofs : ptrofs}
  {gw : Nat → Lib.Integers.int64} {grows : Array (VSet n)} {bl : block} {lofs : ptrofs}
  {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level M : Nat}
  {bP bS bB : block}

theorem wp_reps {Q : Post} {le : temp_env} {m : mem}
    (h : Frame m le bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    {wv : Nat → val} (hw : ArrayAt m .Mint32 bP 0 wv n) {S : List Nat}
    (hwS : ∀ k < S.length, wv k = .Vint (ir (S[k]! : Int))) (hSn : ∀ k < S.length, S[k]! < n)
    (hS2 : 2 * S.length ≤ n)
    (hnnt : PTree.get id.nnt le = some (.Vint (ir (S.length : Int))))
    {ls : List Hybrid.Footprint.Loc} {KP : Nat}
    (hlP : (⟨bP, Ptrofs.zero, 4 * KP, true, false⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (hKP : 2 * S.length ≤ KP)
    (hQ : ∀ le' m', ArrayAt m' .Mint32 bP 0 (repW wv lab S S.length) n →
      Unch m m' (· = bP) → Keep m m' bP → Hybrid.Footprint.AgreesB m ls m' →
      (∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi ge Source.dense.fn.bestcell_core reps Q empty_env le m := by
  have hnlt := h.nlt
  let Inv := fun (k : Nat) (le' : temp_env) (m' : mem) => k ≤ S.length ∧
    PTree.get id.i le' = some (.Vint (ir k)) ∧
    PTree.get id.nnt le' = some (.Vint (ir (S.length : Int))) ∧
    ArrayAt m' .Mint32 bP 0 (repW wv lab S k) n ∧ Unch m m' (· = bP) ∧
    Keep m m' bP ∧ Hybrid.Footprint.AgreesB m ls m' ∧ ∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le
  let Mid := fun (k : Nat) (le' : temp_env) (m' : mem) =>
    PTree.get id.i le' = some (.Vint (ir k)) ∧ k < S.length ∧
    PTree.get id.nnt le' = some (.Vint (ir (S.length : Int))) ∧
    ArrayAt m' .Mint32 bP 0 (repW wv lab S (k + 1)) n ∧ Unch m m' (· = bP) ∧
    Keep m m' bP ∧ Hybrid.Footprint.AgreesB m ls m' ∧ ∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le
  refine wp_forLoop id.i id.nnt _ S.length (by omega) Inv Mid ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, hn', -⟩
    exact ⟨hk, hi, hn'⟩
  · refine ⟨Nat.zero_le _, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hnnt,
      hw.congr fun p _ => ?_, Unch.refl _ _, Keep.refl _ _, Hybrid.Footprint.AgreesB.refl _ _,
      fun x hx => temps_gso _ _ hx⟩
    simp only [repW]; rw [ite_eq_right (by omega)]
  · rintro k le' m' hk ⟨-, hi, hn', harr, hu, hkp, hag, ho⟩
    have hf := (h.unch (m' := m') (hu.mono fun _ hz => .inl hz)).temps (le' := le')
      fun x hx => ho x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hsk := hSn k hk
    have ewp := eval_wp hf harr (tv id.i) k (by omega) hi rfl
    rw [repW_lo _ _ _ _ hk, hwS k hk] at ewp
    have hl := eval_lab hf (wat (tv id.i)) S[k]! hsk ewp rfl
    have ha : Exec.evalExpr ge empty_env le' m' (.Ebinop .Oadd (tv id.nnt) (tv id.i) tint) =
        some (.Vint (ir ((S.length + k : Nat) : Int))) := by
      simp only [Exec.evalExpr, hn', hi, typeof, cop, ir_add]; push_cast; rfl
    wp_step; wp_step
    refine wp_tstoreA hf.wpP harr (by omega)
      _ (S.length + k) (by omega) ha rfl _ _ hl rfl hlP (by omega) ?_
    intro m'' harr' hu' hk' hag'
    exact ⟨rfl, hi, hk, hn', harr'.congr fun p _ => repW_succ wv lab S k p, hu.trans hu',
      hkp.trans hk', hag.trans hag', ho⟩
  · rintro k le' m' ⟨hi, hk, hn', harr, hu, hkp, hag, ho⟩
    exact ⟨hi, by omega, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hn', harr, hu,
      hkp, hag, fun x hx => by rw [temps_gso _ _ hx, ho x hx]⟩
  · rintro le' m' ⟨-, -, -, harr, hu, hkp, hag, ho⟩
    exact hQ le' m' harr hu hkp hag ho

end

end NautyVerified.Proofs.Bestcell
