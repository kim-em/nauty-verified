import NautyVerified.Proofs.Bestcell.PairB
import NautyVerified.Proofs.Bestcell.Starts
import NautyVerified.Proofs.Bestcell.Window

/-!
# The row loop of `bestcell`

`wp_addCell`: `do { ++i; ADDELEMENT(workset, lab[i]); } while (ptn[i] > level);`
from the start `s` of a cell builds HexGraphIso's `worksetOf n lab s (cellEnd …)`.
`wp_rows`: the loop over `v2 = 1 .. nnt-1` computes the counts as
`bestcellRows`, unrolled into `rowsStep`.
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Spec.Bestcell
open NautyVerified.Proofs.Set (longs addW)
open NautyVerified.Proofs.Alloc (Keep)
open NautyVerified.Proofs.Updatecan (tv labAt row)
open Hex.GraphIso.Nauty (VSet Ctx cellEnd worksetOf)

variable {xi : ExternalCalls}

/-- The first `k` members `lab[s], …, lab[s+k-1]` of a cell. -/
def part (n : Nat) (lab : Array Nat) (s k : Nat) : VSet n :=
  (List.range k).foldl (fun w o => w.insert lab[s + o]!) .empty

theorem part_succ (n : Nat) (lab : Array Nat) (s k : Nat) :
    part n lab s (k + 1) = (part n lab s k).insert lab[s + k]! := by
  simp only [part, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

section
variable {n : Nat} {bg : block} {gofs : ptrofs}
  {gw : Nat → Lib.Integers.int64} {grows : Array (VSet n)} {bl : block} {lofs : ptrofs}
  {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level M : Nat}
  {bP bS bB : block}

theorem wp_addCell {Q : Post} {le : temp_env} {m : mem}
    (h : Frame m le bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    {ws : Nat → Lib.Integers.int64} (hws : ArrayAt m .Mint64 bS 0 (longs ws) M)
    (hW : SetRep (fun w => bv64 (ws w)) M (VSet.empty : VSet n))
    {s : Nat} (hs : s < n) (hi : PTree.get id.i le = some (.Vint (ir ((s : Int) - 1))))
    {ls : List Hybrid.Footprint.Loc}
    (hlS : (⟨bS, Ptrofs.zero, 8 * M, true, true⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (hQ : ∀ le' m' ws', ArrayAt m' .Mint64 bS 0 (longs ws') M →
      SetRep (fun w => bv64 (ws' w)) M (worksetOf n lab s (cellEnd ptn level s)) →
      Unch m m' (· = bS) → Keep m m' bS → Hybrid.Footprint.AgreesB m ls m' →
      (∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi ge Source.dense.fn.bestcell_core addCell Q empty_env le m := by
  have hnlt := h.nlt
  have hnM := h.nM
  have hMlt := h.Mlt
  have sp := cellEnd_spec h.psize hs h.plast
  obtain ⟨e, he⟩ : ∃ e, e = cellEnd ptn level s := ⟨_, rfl⟩
  rw [← he] at sp hQ
  have hown := h.owned bS (.inr (.inl rfl))
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k ws', s + k ≤ e ∧ v = e - s - k ∧
      PTree.get id.i le' = some (.Vint (ir ((s : Int) + k - 1))) ∧
      ArrayAt m' .Mint64 bS 0 (longs ws') M ∧ SetRep (fun w => bv64 (ws' w)) M (part n lab s k) ∧
      Unch m m' (· = bS) ∧ Keep m m' bS ∧ Hybrid.Footprint.AgreesB m ls m' ∧
      ∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k ws', s + k ≤ e ∧ v = e - s - k ∧
      PTree.get id.i le' = some (.Vint (ir ((s + k : Nat) : Int))) ∧
      ArrayAt m' .Mint64 bS 0 (longs ws') M ∧
      SetRep (fun w => bv64 (ws' w)) M (part n lab s (k + 1)) ∧
      Unch m m' (· = bS) ∧ Keep m m' bS ∧ Hybrid.Footprint.AgreesB m ls m' ∧
      ∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := e - s - 0)
    ⟨rfl, rfl, 0, ws, by omega, rfl, by simpa using hi, hws, by simpa [part] using hW,
      Unch.refl _ _, Keep.refl _ _, Hybrid.Footprint.AgreesB.refl _ _, fun _ _ => rfl⟩
  · rintro v t e' le' m' ⟨rfl, rfl, k, ws', hk, rfl, hik, hws', hW', hu, hkp, hag, ho⟩
    have hf := (h.unch (m' := m') (hu.mono fun _ hz => .inr (.inl hz))).temps (le' := le')
      fun x hx => ho x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hik, typeof, cop, ir_add]
    simp only [E0_append]
    have hsk : s + k < n := by have := sp.2.1; omega
    let le2 := PTree.set id.i (.Vint (ir ((s : Int) + k - 1 + 1))) le'
    have hi2 : Exec.evalExpr ge empty_env le2 m' (tv id.i) = some (.Vint (ir ((s + k : Nat) : Int))) := by
      show PTree.get _ _ = _
      rw [temps_gss]; congr 3; push_cast; omega
    have hf2 := hf.temps (le' := le2) fun x hx => temps_gso _ _ (by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hl := eval_lab hf2 (tv id.i) (s + k) hsk hi2 rfl
    have hlk := h.lsmall (s + k) hsk
    refine Refine.wp_nvAdd hws' (by omega) hf2.wsP hl rfl (by omega) (by omega) ?_
    intro m2 hws2 hu2 hk2A hag2
    have hk2 := hk2A bS
    refine ⟨rfl, rfl, k, addW ws' lab[s + k]!, hk, rfl, by rw [temps_gss]; congr 3; push_cast; omega,
      hws2, by rw [part_succ]; exact Set.setRep_add hW' hlk, hu.trans hu2, hkp.trans hk2,
      hag.trans (hag2.widen (Hybrid.Footprint.inWritten_mem hlS)),
      fun x hx => by rw [temps_gso _ _ hx, ho x hx]⟩
  · rintro v t e' le' m' ⟨rfl, rfl, k, ws', hk, rfl, hik, hws', hW', hu, hkp, hag, ho⟩
    have hf := (h.unch (m' := m') (hu.mono fun _ hz => .inr (.inl hz))).temps (le' := le')
      fun x hx => ho x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hsk : s + k < n := by have := sp.2.1; omega
    wp_step; wp_step
    apply wp_if_eval
    rw [eval_ptnGt hf (s + k) hsk hik]
    simp only [typeof, cop]
    by_cases hend : s + k = e
    · rw [ite_eq_right (by simp; have := sp.2.2.1; rw [← hend] at this; omega)]
      apply wp_break
      refine hQ le' m' ws' hws' ?_ hu hkp hag ho
      rw [show worksetOf n lab s e = part n lab s (k + 1) by
        simp only [worksetOf, part]; rw [show e + 1 - s = k + 1 by omega]]
      exact hW'
    · have hgt := sp.2.2.2 (s + k) (by omega) (by omega)
      rw [ite_eq_left (by simpa using hgt)]
      apply wp_skip
      refine ⟨e - s - (k + 1), by omega, by simp, rfl, k + 1, ws', by omega, rfl, ?_, hws', hW', hu,
        hkp, hag, ho⟩
      rw [hik]; congr 3; push_cast; omega

/-- The temporaries one row sets. -/
def RowT (x : Common.AST.ident) : Prop :=
  PairT x ∧ x ≠ id.es ∧ x ≠ id.t12 ∧ x ≠ Source.dense.id.wlo ∧ x ≠ Source.dense.id.wn

theorem wp_rowWin {Q : Post} {le : temp_env} {m : mem}
    (h : Frame m le bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    {wv : Nat → val} (hw : ArrayAt m .Mint32 bP 0 wv n) {S : List Nat}
    (hwS : ∀ k < S.length, wv k = .Vint (ir (S[k]! : Int))) (hSn : ∀ k < S.length, S[k]! < n)
    (hwR : ∀ k < S.length, wv (S.length + k) = .Vint (ir (lab[S[k]!]! : Int)))
    (hS2 : 2 * S.length ≤ n) (hnnt : PTree.get id.nnt le = some (.Vint (ir (S.length : Int))))
    {vals : Nat → val} (hws : ArrayAt m .Mint64 bS 0 vals M)
    {bv : Nat → val} (hb : ArrayAt m .Mint32 bB 0 bv (n + 2)) {B : Array Nat}
    (hbv : ∀ x < B.size, bv x = .Vint (ir (B[x]! : Int))) (hBs : B.size = S.length)
    (hSlen : S.length ≤ n) {k : Nat} (hk : k < S.length)
    (hv2v : PTree.get id.v2 le = some (.Vint (ir k)))
    {ls : List Hybrid.Footprint.Loc}
    (hlS : (⟨bS, Ptrofs.zero, 8 * M, true, true⟩ : Hybrid.Footprint.Loc) ∈ ls)
    {KB : Nat} (hlB : (⟨bB, Ptrofs.zero, 4 * KB, true, false⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (hKB : S.length ≤ KB)
    (hQ : ∀ le' m' ws' bv', ArrayAt m' .Mint64 bS 0 (longs ws') M → ArrayAt m' .Mint32 bB 0 bv' (n + 2) →
      (∀ x < B.size, bv' x =
        .Vint (ir ((rowsStep ⟨grows⟩ lab ptn level S.toArray B k)[x]! : Int))) →
      Unch m m' (fun z => z = bS ∨ z = bB) → Keep m m' bS → Keep m m' bB →
      SetRep (fun w => bv64 (ws' w)) M (worksetOf n lab S[k]! (cellEnd ptn level S[k]!)) →
      Hybrid.Footprint.AgreesB m ls m' → (∀ x, RowT x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi ge Source.dense.fn.bestcell_core rowWin Q empty_env le m := by
  have hnlt := h.nlt
  have hMlt := h.Mlt
  have hown := h.owned bS (.inr (.inl rfl))
  simp only [rowWin]
  wp_step
  refine Set.wp_emptySetA (by decide) (by decide) (by decide) hws h.M1 (by omega) h.wsP h.hm ?_
  intro le1 m1 hws1 hu1 hout1 hag1 ho1
  have hk1 : Keep m m1 bS := Keep.of_outside' hout1 (by decide)
  have hf1 := (h.unch (m' := m1) (hu1.mono fun _ hz => .inr (.inl hz))).temps (le' := le1)
    fun x hx => ho1 x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hw1 := hw.unch hu1 h.dPS
  have hb1 := hb.unch hu1 h.dSB.symm
  have hv2' : PTree.get id.v2 le1 = some (.Vint (ir k)) := by
    rw [ho1 _ (by decide) (by decide)]; exact hv2v
  have hsk := hSn k hk
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [Exec.evalExpr, eval_wp hf1 hw1 (tv id.v2) k (by omega) hv2' rfl, hwS k hk]
  simp only [Exec.evalExpr, typeof, cop, ir_sub, E0_append]
  let le2 := PTree.set id.i (.Vint (ir ((S[k]! : Int) - 1))) le1
  have hf2 := hf1.temps (le' := le2) fun x hx => temps_gso _ _ (by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  wp_step
  refine wp_addCell hf2 hws1 (Set.setRep_zero h.nM) hsk (temps_gss _ _ _) hlS ?_
  intro le3 m3 ws3 hws3 hW3 hu3 hk3 hag3 ho3
  have hf3 := (hf2.unch (m' := m3) (hu3.mono fun _ hz => .inr (.inl hz))).temps (le' := le3)
    fun x hx => ho3 x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  -- The cell's set is nonempty, so it has a word window; the two scans find it.
  have hz0 : bv64 (lr 0) = 0 := rfl
  obtain ⟨lo, hi, hlh, hhM, hslo, shi, glo, ghi⟩ := Refine.window_exists
    (Refine.worksetOf_words_ne (cellEnd_spec h.psize hsk h.plast).1 (h.lsmall _ hsk) hW3)
  have nlw : Source.dense.id.wlo ≠ Source.dense.id.wn := by decide
  wp_step
  refine wp_scanLo hf3.wsP hws3 (by omega) (by omega) hslo glo ?_
  intro le4 h4 o4
  have hf4 := hf3.temps (le' := le4) fun x hx => o4 x (by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  wp_step
  refine wp_scanHi hf4.wsP hws3 (by omega) (by decide) hf4.hm (by omega) hhM shi ghi ?_
  intro le5 h5 o5
  have hf5 := hf4.temps (le' := le5) fun x hx => o5 x (by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  refine wp_pairs hf5 (hw1.unch hu3 h.dPS) hwR hS2
    (by rw [o5 _ (by decide), o4 _ (by decide), ho3 _ (by decide), temps_gso _ _ (by decide),
      ho1 _ (by decide) (by decide)]; exact hnnt) hSn hws3 hW3 (by rw [o5 _ nlw]; exact h4) h5
    (by omega) hhM (fun w hw hout => by
      rw [← hz0]; rcases hout with hout | hout
      · exact glo w hout
      · exact ghi w hout hw)
    (hb1.unch hu3 h.dSB.symm) hbv hBs hSlen
    hk (by
      rw [o5 _ (by decide), o4 _ (by decide), ho3 _ (by decide), temps_gso _ _ (by decide)]
      exact hv2') hlB hKB ?_
  intro le6 m6 bv6 hb6 hbv6 hu6 hk6 hag6 ho6
  refine hQ le6 m6 ws3 bv6 (hws3.unch hu6 h.dSB) hb6 (fun x hx => ?_)
    (((hu1.mono fun _ hz => .inl hz).trans (hu3.mono fun _ hz => .inl hz)).trans
      (hu6.mono fun _ hz => .inr hz))
    ((hk1.trans hk3).trans (Keep.unch hu6 h.dSB))
    ((Keep.unch hu1 h.dSB.symm).trans ((Keep.unch hu3 h.dSB.symm).trans hk6)) hW3
    ((hag1.widen (Hybrid.Footprint.inWritten_mem hlS)).trans (hag3.trans hag6)) fun x hx => ?_
  · rw [hbv6 x hx]; simp only [rowsStep, List.getElem!_toArray]
  · rw [ho6 x hx.1, o5 x hx.2.2.2.2, o4 x hx.2.2.2.1, ho3 x hx.1.2.2.2.2.2.1,
      temps_gso _ _ hx.1.2.2.2.2.2.1, ho1 x hx.2.1 hx.2.2.1]

/-- A nontrivial cell starting at `s` whose second position ends it is `{s, s+1}`. -/
theorem cellEnd_pair {n : Nat} (hs : ptn.size = n) (hlast : ptn[n - 1]! ≤ level) {s : Nat}
    (hsn : s < n) (h1 : level < ptn[s]!) (h2 : ptn[s + 1]! ≤ level) :
    cellEnd ptn level s = s + 1 := by
  have sp := cellEnd_spec hs hsn hlast
  rcases Nat.lt_or_ge (cellEnd ptn level s) (s + 1) with h | h
  · have : cellEnd ptn level s = s := by omega
    rw [this] at sp; omega
  · rcases Nat.lt_or_ge (s + 1) (cellEnd ptn level s) with h' | h'
    · have := sp.2.2.2 (s + 1) (by omega) h'; omega
    · omega

/-- `setword = 63 - SETBT(x)`: the right shift that brings bit `x & 63` (from the top) down. -/
theorem eval_sw {le : temp_env} {m : mem} {x : Common.AST.ident} {c : Nat} (hc : c < 2147483648)
    (hx : PTree.get x le = some (.Vint (ir c))) :
    Exec.evalExpr ge empty_env le m (.Ecast (.Ebinop .Osub (ci 63 tint)
      (.Ebinop .Oand (tv x) (ci 63 tint) tint) tint) tulong) =
      some (.Vlong (lr ((63 - c % 64 : Nat) : Int))) := by
  have hand : Lib.Integers.Int.and (ir c) (ir 63) = ir ((c % 64 : Nat) : Int) := by
    rw [ir_and63 (by omega) (by omega)]; congr 1
  have hm := Nat.mod_lt c (show 0 < 64 by decide)
  simp only [Exec.evalExpr, hx, typeof, cop, hand, ir_sub]
  rw [cast_int_long_ir ⟨by omega, by omega⟩]
  congr 3; omega

/-- `SETWD(x)`, the word of `x`. -/
theorem eval_wd {le : temp_env} {m : mem} {x : Common.AST.ident} {c : Nat} (hc : c < 2147483648)
    (hx : PTree.get x le = some (.Vint (ir c))) :
    Exec.evalExpr ge empty_env le m (.Ebinop .Oshr (tv x) (ci 6 tint) tint) =
      some (.Vint (ir ((c / 64 : Nat) : Int))) := by
  have h6 : Lib.Integers.Int.ltu (ir 6) Lib.Integers.Int.iwordsize = true := by decide
  have hshr : Lib.Integers.Int.shr (ir c) (ir 6) = ir ((c / 64 : Nat) : Int) := by
    rw [ir_shr6 ⟨by omega, by omega⟩]; congr 1
  simp only [Exec.evalExpr, hx, typeof, cop, h6, hshr, ite_true]

/-- `workset` after round `k` whose cell starts at `s`: unchanged on the pair path, the cell's
set on the window path. -/
def WsAfter (n M : Nat) (lab ptn : Array Nat) (level s : Nat) (vals vals' : Nat → val) : Prop :=
  if ptn[s + 1]! ≤ level then ∀ w < M, vals' w = vals w
  else ∃ ws', (∀ w < M, vals' w = longs ws' w) ∧
    SetRep (fun w => bv64 (ws' w)) M (worksetOf n lab s (cellEnd ptn level s))

/-- The last round `v2 ∈ [1, k)` that took the window path. -/
def lastWin (ptn : Array Nat) (level : Nat) (S : List Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if 1 ≤ k ∧ ¬ ptn[S[k]! + 1]! ≤ level then some k else lastWin ptn level S k

theorem lastWin_one (ptn : Array Nat) (level : Nat) (S : List Nat) : lastWin ptn level S 1 = none := by
  simp [lastWin]

/-- `workset` after the rounds before `k`: as on entry (`vals0`) if no round took the window
path, else the set of the last one's cell. -/
def WsIs (n M : Nat) (lab ptn : Array Nat) (level : Nat) (S : List Nat) (vals0 : Nat → val) :
    Option Nat → (Nat → val) → Prop
  | none, vals => ∀ w < M, vals w = vals0 w
  | some v, vals => ∃ ws, (∀ w < M, vals w = longs ws w) ∧
    SetRep (fun w => bv64 (ws w)) M (worksetOf n lab S[v]! (cellEnd ptn level S[v]!))

theorem wsIs_step {n M : Nat} {lab ptn : Array Nat} {level : Nat} {S : List Nat}
    {vals0 vals vals' : Nat → val} {k : Nat} (hk : 1 ≤ k)
    (h : WsIs n M lab ptn level S vals0 (lastWin ptn level S k) vals)
    (ha : WsAfter n M lab ptn level S[k]! vals vals') :
    WsIs n M lab ptn level S vals0 (lastWin ptn level S (k + 1)) vals' := by
  unfold WsAfter at ha
  simp only [lastWin]
  by_cases hp : ptn[S[k]! + 1]! ≤ level
  · rw [if_pos hp] at ha
    rw [if_neg (fun h' => h'.2 hp)]
    generalize lastWin ptn level S k = o at h
    cases o with
    | none => exact fun w hw => (ha w hw).trans (h w hw)
    | some v =>
      obtain ⟨ws, h1, h2⟩ := h
      exact ⟨ws, fun w hw => (ha w hw).trans (h1 w hw), h2⟩
  · rw [if_neg hp] at ha
    rw [if_pos ⟨hk, hp⟩]
    exact ha

theorem wp_rowBody {Q : Post} {le : temp_env} {m : mem}
    (h : Frame m le bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    {wv : Nat → val} (hw : ArrayAt m .Mint32 bP 0 wv n) {S : List Nat}
    (hwS : ∀ k < S.length, wv k = .Vint (ir (S[k]! : Int))) (hSn : ∀ k < S.length, S[k]! < n)
    (hwR : ∀ k < S.length, wv (S.length + k) = .Vint (ir (lab[S[k]!]! : Int)))
    (hS2 : 2 * S.length ≤ n) (hnnt : PTree.get id.nnt le = some (.Vint (ir (S.length : Int))))
    (hSp : ∀ k < S.length, level < ptn[S[k]!]!)
    {vals : Nat → val} (hws : ArrayAt m .Mint64 bS 0 vals M)
    {bv : Nat → val} (hb : ArrayAt m .Mint32 bB 0 bv (n + 2)) {B : Array Nat}
    (hbv : ∀ x < B.size, bv x = .Vint (ir (B[x]! : Int))) (hBs : B.size = S.length)
    (hSlen : S.length ≤ n) {k : Nat} (hk : k < S.length)
    (hv2v : PTree.get id.v2 le = some (.Vint (ir k)))
    {ls : List Hybrid.Footprint.Loc}
    (hlS : (⟨bS, Ptrofs.zero, 8 * M, true, true⟩ : Hybrid.Footprint.Loc) ∈ ls)
    {KB : Nat} (hlB : (⟨bB, Ptrofs.zero, 4 * KB, true, false⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (hKB : S.length ≤ KB)
    (hQ : ∀ le' m' vals' bv', ArrayAt m' .Mint64 bS 0 vals' M → ArrayAt m' .Mint32 bB 0 bv' (n + 2) →
      (∀ x < B.size, bv' x =
        .Vint (ir ((rowsStep ⟨grows⟩ lab ptn level S.toArray B k)[x]! : Int))) →
      Unch m m' (fun z => z = bS ∨ z = bB) → Keep m m' bS → Keep m m' bB →
      WsAfter n M lab ptn level S[k]! vals vals' → Hybrid.Footprint.AgreesB m ls m' →
      (∀ x, RowT x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi ge Source.dense.fn.bestcell_core rowBody Q empty_env le m := by
  have hnlt := h.nlt
  have hsk := hSn k hk
  have hsp := hSp k hk
  have hs1 : S[k]! + 1 < n := by
    have := h.plast
    rcases Nat.lt_or_ge (S[k]! + 1) n with h' | h'
    · exact h'
    · rw [show n - 1 = S[k]! by omega] at this; omega
  simp only [rowBody]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_wp h hw (tv id.v2) k (by omega) hv2v rfl, hwS k hk]
  simp only [E0_append]
  let le1 := PTree.set id.i (.Vint (ir (S[k]! : Int))) le
  have hf1 := h.temps (le' := le1) fun x hx => temps_gso _ _ (by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hi1 : PTree.get id.i le1 = some (.Vint (ir (S[k]! : Int))) := temps_gss _ _ _
  have hv21 : PTree.get id.v2 le1 = some (.Vint (ir k)) := by
    rw [temps_gso _ _ (by decide)]; exact hv2v
  have hi1e : Exec.evalExpr ge empty_env le1 m (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint) =
      some (.Vint (ir ((S[k]! + 1 : Nat) : Int))) := by
    simp only [Exec.evalExpr, hi1, typeof, cop, ir_add]; push_cast; rfl
  have hpe := eval_ptn hf1 _ (S[k]! + 1) hs1 hi1e rfl
  have := h.psmall (S[k]! + 1) hs1
  have := h.levlt
  wp_step; wp_step
  apply wp_if_eval
  rw [Exec.evalExpr, hpe, show Exec.evalExpr ge empty_env le1 m (tv id.level) = _ from hf1.hlev]
  simp only [typeof, cop]
  rw [ir_lt (a := (level : Int)) (b := (ptn[S[k]! + 1]! : Int)) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩]
  by_cases hp : ptn[S[k]! + 1]! ≤ level
  · rw [show decide ((level : Int) < (ptn[S[k]! + 1]! : Int)) = false from decide_eq_false (by omega)]
    simp only [Bool.not_false, ite_true, cop]
    have hce := cellEnd_pair h.psize h.plast hsk hsp hp
    have ha := h.lsmall _ hsk
    have hb' := h.lsmall _ hs1
    simp only [rowPair]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_lab hf1 (tv id.i) S[k]! hsk hi1 rfl]
    simp only [E0_append]
    let le2 := PTree.set Source.dense.id.wlo (.Vint (ir (lab[S[k]!]! : Int))) le1
    have hf2 := hf1.temps (le' := le2) fun x hx => temps_gso _ _ (by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hi1e2 : Exec.evalExpr ge empty_env le2 m (.Ebinop .Oadd (tv id.i) (ci 1 tint) tint) =
        some (.Vint (ir ((S[k]! + 1 : Nat) : Int))) := by
      simp only [Exec.evalExpr, le2]; rw [temps_gso _ _ (by decide)]
      simp only [hi1, typeof, cop, ir_add]; push_cast; rfl
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_lab hf2 _ (S[k]! + 1) hs1 hi1e2 rfl]
    simp only [E0_append]
    let le3 := PTree.set Source.dense.id.wn (.Vint (ir (lab[S[k]! + 1]! : Int))) le2
    have hwlo3 : PTree.get Source.dense.id.wlo le3 = some (.Vint (ir (lab[S[k]!]! : Int))) := by
      rw [temps_gso _ _ (by decide), temps_gss]
    have hwn3 : PTree.get Source.dense.id.wn le3 = some (.Vint (ir (lab[S[k]! + 1]! : Int))) :=
      temps_gss _ _ _
    -- `setword1 = 63 - SETBT(wlo); setword2 = 63 - SETBT(wn);`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_sw (x := Source.dense.id.wlo) (c := lab[S[k]!]!) (by omega) hwlo3]
    simp only [E0_append]
    let le4 := PTree.set id.sw1 (.Vlong (lr ((63 - lab[S[k]!]! % 64 : Nat) : Int))) le3
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_sw (le := le4) (x := Source.dense.id.wn) (c := lab[S[k]! + 1]!) (by omega) (by rw [temps_gso _ _ (by decide)]; exact hwn3)]
    simp only [E0_append]
    let le5 := PTree.set id.sw2 (.Vlong (lr ((63 - lab[S[k]! + 1]! % 64 : Nat) : Int))) le4
    -- `wlo = SETWD(wlo); wn = SETWD(wn);`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_wd (le := le5) (x := Source.dense.id.wlo) (c := lab[S[k]!]!) (by omega)
      (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hwlo3)]
    simp only [E0_append]
    let le6 := PTree.set Source.dense.id.wlo (.Vint (ir ((lab[S[k]!]! / 64 : Nat) : Int))) le5
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_wd (le := le6) (x := Source.dense.id.wn) (c := lab[S[k]! + 1]!) (by omega)
      (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]
          exact hwn3)]
    simp only [E0_append]
    let le7 := PTree.set Source.dense.id.wn (.Vint (ir ((lab[S[k]! + 1]! / 64 : Nat) : Int))) le6
    have ho7 : ∀ x, x ≠ Source.dense.id.wn → x ≠ Source.dense.id.wlo → x ≠ id.sw1 → x ≠ id.sw2 →
        x ≠ id.i → PTree.get x le7 = PTree.get x le := fun x h1 h2 h3 h4 h5 => by
      simp only [le7, le6, le5, le4, le3, le2, le1]
      rw [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h4, temps_gso _ _ h3, temps_gso _ _ h1,
        temps_gso _ _ h2, temps_gso _ _ h5]
    have hf7 := h.temps (le' := le7) fun x hx => ho7 x
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    refine wp_pairsB hf7 hw hwR hS2
      (by rw [ho7 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hnnt) hSn ha hb'
      (W := worksetOf n lab S[k]! (cellEnd ptn level S[k]!))
      (fun r => by rw [hce]; exact pairCell_test lab S[k]! r ha hb')
      (by rw [temps_gso _ _ (by decide), temps_gss])
      (temps_gss _ _ _)
      (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
        temps_gss])
      (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss])
      hb hbv hBs hSlen hk
      (by rw [ho7 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hv2v) hlB hKB ?_
    intro le8 m8 bv8 hb8 hbv8 hu8 hk8 hag8 ho8
    refine hQ le8 m8 vals bv8 (hws.unch hu8 h.dSB) hb8 (fun x hx => ?_) (hu8.mono fun _ hz => .inr hz)
      (Keep.unch hu8 h.dSB) hk8 (by unfold WsAfter; rw [if_pos hp]; exact fun _ _ => rfl) hag8
      fun x hx => ?_
    · rw [hbv8 x hx]; simp only [rowsStep, List.getElem!_toArray]
    · rw [ho8 x ⟨hx.1.1, hx.1.2.1⟩, ho7 x hx.2.2.2.2 hx.2.2.2.1 hx.1.2.2.2.1 hx.1.2.2.2.2.1
        hx.1.2.2.2.2.2.1]
  · rw [show decide ((level : Int) < (ptn[S[k]! + 1]! : Int)) = true from decide_eq_true (by omega)]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, cop]
    refine wp_rowWin hf1 hw hwS hSn hwR hS2 (by rw [temps_gso _ _ (by decide)]; exact hnnt) hws hb
      hbv hBs hSlen hk hv21 hlS hlB hKB ?_
    intro le' m' ws' bv' hws' hb' hbv' hu hkS hkB hW' hag ho
    refine hQ le' m' (longs ws') bv' hws' hb' hbv' hu hkS hkB
      (by unfold WsAfter; rw [if_neg hp]; exact ⟨ws', fun _ _ => rfl, hW'⟩) hag fun x hx => ?_
    rw [ho x hx, temps_gso _ _ hx.1.2.2.2.2.2.1]

theorem size_rows (ctx : Ctx n) (startArr : Array Nat) :
    ∀ (l : List Nat) (B : Array Nat),
      (l.foldl (rowsStep ctx lab ptn level startArr) B).size = B.size
  | [], _ => rfl
  | v2 :: l, B => by
    rw [List.foldl_cons, size_rows ctx startArr l, rowsStep, size_row]

theorem wp_rows {Q : Post} {le : temp_env} {m : mem}
    (h : Frame m le bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    {wv : Nat → val} (hw : ArrayAt m .Mint32 bP 0 wv n) {S : List Nat}
    (hwS : ∀ k < S.length, wv k = .Vint (ir (S[k]! : Int))) (hSn : ∀ k < S.length, S[k]! < n)
    (hwR : ∀ k < S.length, wv (S.length + k) = .Vint (ir (lab[S[k]!]! : Int)))
    (hS2 : 2 * S.length ≤ n)
    {vals : Nat → val} (hws : ArrayAt m .Mint64 bS 0 vals M)
    {bv : Nat → val} (hb : ArrayAt m .Mint32 bB 0 bv (n + 2))
    (hbv : ∀ x < S.length, bv x = .Vint (ir 0)) (hSlen : S.length ≤ n) (hS1 : 1 ≤ S.length)
    (hSp : ∀ k < S.length, level < ptn[S[k]!]!)
    (hnnt : PTree.get id.nnt le = some (.Vint (ir (S.length : Int))))
    {ls : List Hybrid.Footprint.Loc}
    (hlS : (⟨bS, Ptrofs.zero, 8 * M, true, true⟩ : Hybrid.Footprint.Loc) ∈ ls)
    {KB : Nat} (hlB : (⟨bB, Ptrofs.zero, 4 * KB, true, false⟩ : Hybrid.Footprint.Loc) ∈ ls)
    (hKB : S.length ≤ KB)
    (hQ : ∀ le' m' vals' bv', ArrayAt m' .Mint64 bS 0 vals' M →
      WsIs n M lab ptn level S vals (lastWin ptn level S S.length) vals' →
      ArrayAt m' .Mint32 bB 0 bv' (n + 2) →
      (∀ x < S.length, bv' x = .Vint (ir (((List.range' 1 (S.length - 1)).foldl
        (rowsStep ⟨grows⟩ lab ptn level S.toArray) (Array.replicate S.length 0))[x]! : Int))) →
      Unch m m' (fun z => z = bS ∨ z = bB) → Keep m m' bS → Keep m m' bB → Hybrid.Footprint.AgreesB m ls m' →
      (∀ x, RowT x → x ≠ id.v2 → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi ge Source.dense.fn.bestcell_core rows Q empty_env le m := by
  have hnlt := h.nlt
  let K := S.length
  let Bk := fun k => (List.range' 1 (k - 1)).foldl (rowsStep ⟨grows⟩ lab ptn level S.toArray)
    (Array.replicate K 0)
  have hBk : ∀ k, (Bk k).size = K := fun k => by simp only [Bk]; rw [size_rows]; simp
  let Inv := fun (k : Nat) (le' : temp_env) (m' : mem) => 1 ≤ k ∧ k ≤ K ∧
    PTree.get id.v2 le' = some (.Vint (ir k)) ∧ (∃ vals', ArrayAt m' .Mint64 bS 0 vals' M ∧
      WsIs n M lab ptn level S vals (lastWin ptn level S k) vals') ∧
    ∃ bv', ArrayAt m' .Mint32 bB 0 bv' (n + 2) ∧ (∀ x < K, bv' x = .Vint (ir ((Bk k)[x]! : Int))) ∧
      Unch m m' (fun z => z = bS ∨ z = bB) ∧ Keep m m' bS ∧ Keep m m' bB ∧ Hybrid.Footprint.AgreesB m ls m' ∧
      ∀ x, RowT x → x ≠ id.v2 → PTree.get x le' = PTree.get x le
  let Mid := fun (k : Nat) (le' : temp_env) (m' : mem) =>
    PTree.get id.v2 le' = some (.Vint (ir k)) ∧ 1 ≤ k ∧ k < K ∧
    (∃ vals', ArrayAt m' .Mint64 bS 0 vals' M ∧
      WsIs n M lab ptn level S vals (lastWin ptn level S (k + 1)) vals') ∧
    ∃ bv', ArrayAt m' .Mint32 bB 0 bv' (n + 2) ∧
      (∀ x < K, bv' x = .Vint (ir ((Bk (k + 1))[x]! : Int))) ∧
      Unch m m' (fun z => z = bS ∨ z = bB) ∧ Keep m m' bS ∧ Keep m m' bB ∧ Hybrid.Footprint.AgreesB m ls m' ∧
      ∀ x, RowT x → x ≠ id.v2 → PTree.get x le' = PTree.get x le
  have hR : RowT id.nnt := by unfold RowT PairT; decide
  refine wp_forLoopFrom id.v2 id.nnt rowBody 1 K hS1 (by omega) Inv Mid ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk1, hk, hv2, -, -, -, -, -, -, -, -, ho⟩
    exact ⟨hk1, hk, hv2, by rw [ho _ hR (by decide)]; exact hnnt⟩
  · refine ⟨Nat.le_refl _, hS1, temps_gss _ _ _,
      ⟨vals, hws, by rw [lastWin_one]; exact fun _ _ => rfl⟩, bv, hb, fun x hx => ?_, Unch.refl _ _,
      Keep.refl _ _, Keep.refl _ _, Hybrid.Footprint.AgreesB.refl _ _, fun x _ hx => temps_gso _ _ hx⟩
    rw [hbv x hx]; simp only [Bk, Nat.sub_self, List.range'_zero, List.foldl_nil, get_rep]; rfl
  · rintro k le' m' hk1 hk ⟨-, -, hv2, ⟨vals', hws', hWs'⟩, bv', hb', hbv', hu, hk2, hk3, hag, ho⟩
    have hf := (h.unch (m' := m') (hu.mono fun _ hz => .inr hz)).temps (le' := le')
      fun x hx => ho x (by
        unfold RowT PairT; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    refine wp_rowBody hf (hw.unch hu (by rintro (h1 | h1); exact h.dPS h1; exact h.dPB h1)) hwS hSn
      hwR hS2 (by rw [ho _ hR (by decide)]; exact hnnt) hSp hws' hb' (B := Bk k) (fun x hx => by rw [hBk] at hx; exact hbv' x hx) (hBk k) hSlen hk hv2 hlS hlB hKB ?_
    intro le2 m2 ws2 bv2 hws2 hb2 hbv2 hu2 hk2' hk3' hWa hag2 ho2
    refine ⟨rfl, by rw [ho2 _ (by unfold RowT PairT; decide)]; exact hv2, hk1, hk,
      ⟨_, hws2, wsIs_step hk1 hWs' hWa⟩, bv2, hb2,
      fun x hx => ?_, hu.trans hu2, hk2.trans hk2', hk3.trans hk3', hag.trans hag2, fun x hx hx2 => by
        rw [ho2 x hx, ho x hx hx2]⟩
    rw [hbv2 x (by rw [hBk]; exact hx)]
    simp only [Bk]
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, List.range'_concat, List.foldl_append,
      List.foldl_cons, List.foldl_nil, show 1 + 1 * (k - 1) = k by omega]
  · rintro k le' m' ⟨hv2, hk1, hk, hws', bv', hb', hbv', hu, hk2, hk3, hag, ho⟩
    exact ⟨hv2, by omega, by omega, temps_gss _ _ _, hws', bv', hb', hbv', hu, hk2, hk3, hag,
      fun x hx hx2 => by rw [temps_gso _ _ hx2, ho x hx hx2]⟩
  · rintro le' m' ⟨-, -, -, ⟨vals', hws', hWs'⟩, bv', hb', hbv', hu, hk2, hk3, hag, ho⟩
    exact hQ le' m' vals' bv' hws' hWs' hb' hbv' hu hk2 hk3 hag ho

end

end NautyVerified.Proofs.Bestcell
