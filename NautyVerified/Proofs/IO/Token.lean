import NautyVerified.Proofs.IO.Trace

/-!
# Input tokens and what one `nv_read` call reads

`Seg x w`: the values `w` that the `nv_getc` calls of one `nv_read` call
return when it reads `x`: the bytes of a `Statement.Token x`, then one more
value, which is -1 (the end of the input) or a byte that is not a digit.
`segs_of_input`: an input text `s` of the numbers `ins` splits into such
segments `W 0, W 1, ...`, one per number, and together they are a prefix of
what `nv_getc` returns on `s`. `inputText_render`: the text `render ins` is an
input text of `ins`.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Word

/-- `nv_getc` returning `c`: a byte, or -1 at the end of the input. -/
abbrev getcEvI (c : Int) : event :=
  .Event_syscall Statement.nameGetc [] (.EVint (Lib.Integers.Int.repr (zOfInt c)))

/-- `nv_getc` returning the values `cs`, in order. -/
def getcTrI (cs : List Int) : trace := cs.map getcEvI

theorem getcTrI_append (a b : List Int) : getcTrI (a ++ b) = getcTrI a ++ getcTrI b := List.map_append

theorem getcTr_eq (bs : List Nat) : getcTr bs = getcTrI (bs.map (fun b : Nat => (b : Int))) := by
  simp only [getcTr, getcTrI, List.map_map]; rfl

/-- A value `nv_getc` returns: a byte, or -1. -/
abbrev GetcVal (c : Int) : Prop := -1 ≤ c ∧ c < 256

theorem signed_ir_getc {c : Int} (h : GetcVal c) :
    intOfZ (Lib.Integers.Int.signed (Lib.Integers.Int.repr (zOfInt c))) = c := by
  rw [intOfZ_Int_signed, show Lib.Integers.Int.repr (zOfInt c) = ir c from rfl,
    toInt_ir (by unfold InInt; omega)]

theorem reads_getcTrI : ∀ (cs : List Int), (∀ c ∈ cs, GetcVal c) → ∀ s : trace,
    Statement.reads (getcTrI cs ++ s) = cs.map some ++ Statement.reads s
  | [], _, _ => rfl
  | c :: cs, h, s => by
    show Statement.reads (getcEvI c :: (getcTrI cs ++ s)) = _
    simp only [Statement.reads, List.map_cons, List.cons_append]
    rw [signed_ir_getc (h c (by simp)), reads_getcTrI cs (fun x hx => h x (by simp [hx])) s]
    simp

theorem writes_getcTrI : ∀ (cs : List Int) (s : trace),
    Statement.writes (getcTrI cs ++ s) = Statement.writes s
  | [], _ => rfl
  | _ :: cs, s => writes_getcTrI cs s

/-- What ends a number: the end of the input (-1), or a byte that is not a digit. -/
def Term (c : Int) : Prop := c = -1 ∨ (0 ≤ c ∧ c < 256 ∧ ¬ (48 ≤ c ∧ c ≤ 57))

/-- The values the `nv_getc` calls of one `nv_read` call return when it reads
`x`: the bytes of a token of `x`, then the end of the input or a byte that is
not a digit. -/
def Seg (x : Int) (w : List Int) : Prop :=
  ∃ tok c, w = tok.map (fun b : Nat => (b : Int)) ++ [c] ∧ (∀ b ∈ tok, b < 256) ∧
    Statement.Token x tok ∧ Term c

theorem Seg.getcVal {x : Int} {w : List Int} (h : Seg x w) : ∀ c ∈ w, GetcVal c := by
  obtain ⟨tok, c, rfl, hb, -, hc⟩ := h
  intro a ha
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at ha
  rcases ha with ⟨b, hb', rfl⟩ | rfl
  · have := hb b hb'; omega
  · unfold Term at hc; omega

/-- `W o, W (o + 1), ...` are segments of the numbers `l`, in order. -/
def SegsFor (W : Nat → List Int) (o : Nat) (l : List Int) : Prop :=
  ∀ i (h : i < l.length), Seg l[i] (W (o + i))

/-- The values of the `n` segments `W o, ..., W (o + n - 1)`. -/
def segsAt (W : Nat → List Int) (o : Nat) : Nat → List Int
  | 0 => []
  | n + 1 => W o ++ segsAt W (o + 1) n

theorem segsAt_succ (W : Nat → List Int) (o n : Nat) :
    segsAt W o (n + 1) = W o ++ segsAt W (o + 1) n := rfl

theorem SegsFor.left {W : Nat → List Int} {o : Nat} {l₁ l₂ : List Int} (h : SegsFor W o (l₁ ++ l₂)) :
    SegsFor W o l₁ := fun i hi => by
  have := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at this

theorem SegsFor.right {W : Nat → List Int} {o : Nat} {l₁ l₂ : List Int} (h : SegsFor W o (l₁ ++ l₂)) :
    SegsFor W (o + l₁.length) l₂ := fun i hi => by
  have := h (l₁.length + i) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simpa [Nat.add_assoc] using this

theorem SegsFor.head {W : Nat → List Int} {o : Nat} {x : Int} {l : List Int} (h : SegsFor W o (x :: l)) :
    Seg x (W o) :=
  h 0 (by simp)

theorem SegsFor.tail {W : Nat → List Int} {o : Nat} {x : Int} {l : List Int} (h : SegsFor W o (x :: l)) :
    SegsFor W (o + 1) l :=
  SegsFor.right (l₁ := [x]) h

theorem SegsFor.prefix {W : Nat → List Int} {o : Nat} {l L : List Int} (h : SegsFor W o L)
    (hp : l <+: L) : SegsFor W o l := by
  obtain ⟨r, rfl⟩ := hp
  exact h.left

/-! ## From the input text to segments -/

theorem token_ne_nil {x : Int} {w : List Nat} (h : Statement.Token x w) : w ≠ [] := by
  obtain ⟨sp, sg, ds, rfl, -, -, hds, -⟩ := h
  simp [hds]

theorem not_digit_of_space {b : Nat} (h : Statement.IsSpace b) : ¬ Statement.IsDigit b := by
  unfold Statement.IsSpace at h; unfold Statement.IsDigit; omega

/-- The numbers `ins` at the start of the bytes `s` (each below 256) are read
by segments `W 0, W 1, ...` whose values, followed by the rest, are what
`nv_getc` returns on `s`. -/
theorem segs_of_tokens : ∀ (ins : List Int) (s : List Nat), (∀ b ∈ s, b < 256) →
    Statement.Tokens ins s →
    ∃ W, SegsFor W 0 ins ∧ segsAt W 0 ins.length <+: s.map (fun b : Nat => (b : Int)) ++ [-1]
  | [], _, _, _ => ⟨fun _ => [], fun i h => absurd h (Nat.not_lt_zero _), List.nil_prefix⟩
  | [x], s, hs, h => by
    obtain ⟨w, r, rfl, htok, hr⟩ := h
    have hw : ∀ b ∈ w, b < 256 := fun b hb => hs b (List.mem_append_left _ hb)
    cases r with
    | nil =>
      refine ⟨fun _ => w.map (fun b : Nat => (b : Int)) ++ [-1], ?_, ?_⟩
      · intro i hi
        obtain rfl : i = 0 := by simp at hi; omega
        exact ⟨w, -1, rfl, hw, htok, .inl rfl⟩
      · exact ⟨[], by simp [segsAt]⟩
    | cons b r =>
      have hb : b < 256 := hs b (by simp)
      have hnd := hr b r rfl
      refine ⟨fun _ => w.map (fun b : Nat => (b : Int)) ++ [(b : Int)], ?_, ?_⟩
      · intro i hi
        obtain rfl : i = 0 := by simp at hi; omega
        refine ⟨w, b, rfl, hw, htok, .inr ⟨by omega, by omega, fun h => hnd ?_⟩⟩
        unfold Statement.IsDigit; omega
      · exact ⟨r.map (fun b : Nat => (b : Int)) ++ [-1], by simp [segsAt]⟩
  | x :: y :: l, s, hs, h => by
    obtain ⟨w, b, r, rfl, htok, hsp, hrest⟩ := h
    have hw : ∀ b ∈ w, b < 256 := fun b hb => hs b (List.mem_append_left _ hb)
    have hb : b < 256 := hs b (by simp)
    obtain ⟨W', hW', hpre⟩ := segs_of_tokens (y :: l) r (fun c hc => hs c (by simp [hc])) hrest
    let W : Nat → List Int := fun i => match i with
      | 0 => w.map (fun b : Nat => (b : Int)) ++ [(b : Int)]
      | i + 1 => W' i
    refine ⟨W, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        refine ⟨w, b, rfl, hw, htok, .inr ⟨by omega, by omega, fun h => not_digit_of_space hsp ?_⟩⟩
        unfold Statement.IsDigit; omega
      | succ i =>
        have := hW' i (by simp at hi ⊢; omega)
        simpa [W] using this
    · have e : ∀ o n, segsAt W (o + 1) n = segsAt W' o n := by
        intro o n
        induction n generalizing o with
        | zero => rfl
        | succ n ih => simp only [segsAt_succ, ih]; rfl
      rw [List.length_cons, segsAt_succ, e]
      obtain ⟨X, hX⟩ := hpre
      exact ⟨X, by rw [List.append_assoc, hX]; simp [W]⟩

/-- An input text of `ins` is read by segments `W 0, W 1, ...` of the numbers
`ins`, whose values are a prefix of what `nv_getc` returns on the text. -/
theorem segs_of_input {ins : List Int} {s : List Nat} (h : Statement.InputText ins s) :
    ∃ W, SegsFor W 0 ins ∧ (segsAt W 0 ins.length).map some <+: Statement.stream s := by
  obtain ⟨W, hW, hp⟩ := segs_of_tokens ins s h.1 h.2
  refine ⟨W, hW, ?_⟩
  have := hp.map some
  simpa [Statement.stream, List.map_append, List.map_map, Function.comp_def] using this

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
