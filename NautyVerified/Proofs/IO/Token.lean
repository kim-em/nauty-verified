import NautyVerified.Proofs.IO.BlockIn

/-!
# Input tokens and what the `nv_read` calls consume

`consumes_of_input`: for an input text `s` of the numbers `ins`, delivered by
`read` in chunks `cs`, the first cursor (`pos = len = 0`, nothing known in the
buffer, all of `cs` to come) is a `Cursor` over `s`, and `nv_read`s of `ins` in
turn consume a prefix of `s` (`ConsumesL`). `inputText_render`: the text
`render ins` is an input text of `ins`.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Word

theorem token_ne_nil {x : Int} {w : List Nat} (h : Statement.Token x w) : w ≠ [] := by
  obtain ⟨sp, sg, ds, rfl, -, -, hds, -⟩ := h
  simp [hds]

theorem not_digit_of_space {b : Nat} (h : Statement.IsSpace b) : ¬ Statement.IsDigit b := by
  unfold Statement.IsSpace at h; unfold Statement.IsDigit; omega

/-- The numbers at the start of a text are consumed by `nv_read`s of them. -/
theorem consumesL_of_tokens : ∀ (ins : List Int) (s : List Nat), Statement.Tokens ins s →
    ∃ r, ConsumesL ins s r
  | [], s, _ => ⟨s, rfl⟩
  | [x], s, h => by
    obtain ⟨w, r, rfl, htok, hr⟩ := h
    cases r with
    | nil => exact ⟨[], [], ⟨w, htok, .inr ⟨by simp, rfl⟩⟩, rfl⟩
    | cons b r => exact ⟨r, r, ⟨w, htok, .inl ⟨b, rfl, hr b r rfl⟩⟩, rfl⟩
  | x :: y :: l, s, h => by
    obtain ⟨w, b, r, rfl, htok, hsp, hrest⟩ := h
    obtain ⟨r', hr'⟩ := consumesL_of_tokens (y :: l) r hrest
    exact ⟨r', r, ⟨w, htok, .inl ⟨b, rfl, not_digit_of_space hsp⟩⟩, hr'⟩

/-- The first cursor over an input text of `ins` delivered in chunks `cs`, and
the text the `nv_read`s of `ins` leave. -/
theorem consumes_of_input {ins : List Int} {s : List Nat} {cs : List (List Nat)} (ib : Common.AST.ident)
    (h : Statement.InputText ins s) (hc : Statement.Chunks s cs) :
    Cursor ib ⟨Statement.Cells.none, cs⟩ 0 0 s ∧ ∃ r, ConsumesL ins s r :=
  ⟨⟨Nat.le_refl _, Nat.zero_le _, hc.2, h.1, [], rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
    by simp [hc.1]⟩, consumesL_of_tokens ins s h.2⟩

/-! ## The text `render ins` -/

theorem digitsValue_map (D : List Nat) :
    Statement.digitsValue (D.map (48 + ·)) = val D := by
  have : ∀ a, (D.map (48 + ·)).foldl (fun v b => 10 * v + (b - 48)) a =
      D.foldl (fun v d => v * 10 + d) a := by
    induction D with
    | nil => intro a; rfl
    | cons d D ih =>
      intro a
      simp only [List.map_cons, List.foldl_cons]
      rw [ih]; congr 1; omega
  exact this 0

theorem dig_cons (n : Nat) : ∃ d0 ds', dig n = d0 :: ds' := by
  have h := lsb_ne_nil n
  rw [dig_eq_reverse_lsb]
  cases hr : (lsb n).reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.1 hr) h
  | cons d0 ds' => exact ⟨d0, ds', rfl⟩

/-- The line of `x` without its newline is a token of `x`. -/
theorem token_line (x : Int) :
    Statement.Token x ((if x < 0 then [45] else []) ++ (dig x.natAbs).map (48 + ·)) := by
  refine ⟨[], if x < 0 then [45] else [], (dig x.natAbs).map (48 + ·), by simp, by simp, ?_, ?_, ?_, ?_⟩
  · split <;> simp
  · obtain ⟨d0, ds', hdd⟩ := dig_cons x.natAbs
    simp [hdd]
  · intro b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
    have := dig_lt _ d hd
    unfold Statement.IsDigit; omega
  · rw [digitsValue_map, val_dig]
    split <;> rename_i h
    · simp; omega
    · simp; omega

theorem lineD_split (x : Int) :
    lineD x = ((if x < 0 then [45] else []) ++ (dig x.natAbs).map (48 + ·)) ++ [10] := rfl

theorem tokens_render : ∀ ins : List Int, Statement.Tokens ins (ins.flatMap lineD)
  | [] => trivial
  | [x] => ⟨_, [10], by simp [lineD_split], token_line x, fun b r' h => by
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      unfold Statement.IsDigit; omega⟩
  | x :: y :: l => ⟨_, 10, (y :: l).flatMap lineD,
      by rw [List.flatMap_cons, lineD_split]; simp, token_line x,
      .inr ⟨by omega, by omega⟩, tokens_render (y :: l)⟩

/-- The text `render ins`, each number in decimal on its own line, is an input
text of `ins`. -/
theorem inputText_render (ins : List Int) : Statement.InputText ins (Statement.render ins) := by
  rw [render_eq]
  refine ⟨fun b hb => ?_, tokens_render ins⟩
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 hb
  exact lineD_lt x b hx

end NautyVerified.Proofs.IO
