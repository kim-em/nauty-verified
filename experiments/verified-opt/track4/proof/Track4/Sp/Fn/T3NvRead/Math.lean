import Track4.Sp.Fn.NvRead

/-!
# `t3s_nv_read`: the fast path's input facts (pure)

On the fast path the window `buf[pos .. pos + i]` is one whitespace byte, `i - 1 ≥ 1` digits
(`seg buf pos (i - 1)`, value `V`) and a non-digit. `fast_reads`: then `ReadsAs I x rest` (for
the view `I` of the input at `pos`) forces `x = V` and `rest` to be the view at `pos + i`.
-/

namespace Track3.SpNvRead

open Track4.Sp.IO Track4.Sp.Fn
open Track4 (decimal)

/-- The `j` bytes after `pos`. -/
def seg (buf : List UInt8) (pos j : Nat) : List UInt8 := (buf.drop (pos + 1)).take j

/-- The `j` bytes after `pos` are digits with value `V`. -/
def Acc (buf : List UInt8) (pos j V : Nat) : Prop :=
  (∀ b ∈ seg buf pos j, IsDigit b) ∧ digVal 0 (seg buf pos j) = V

theorem seg_succ {buf : List UInt8} {pos j : Nat} (h : pos + 1 + j < buf.length) :
    seg buf pos (j + 1) = seg buf pos j ++ [buf[pos + 1 + j]] := by
  unfold seg
  rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h]
  rfl

theorem seg_length {buf : List UInt8} {pos j : Nat} (h : pos + 1 + j ≤ buf.length) :
    (seg buf pos j).length = j := by
  simp only [seg, List.length_take, List.length_drop]; omega

theorem acc_zero (buf : List UInt8) (pos : Nat) : Acc buf pos 0 0 := by
  simp [Acc, seg, digVal]

theorem acc_succ {buf : List UInt8} {pos j V : Nat} (h : Acc buf pos j V)
    (hlt : pos + 1 + j < buf.length) (hd : IsDigit buf[pos + 1 + j]) :
    Acc buf pos (j + 1) (10 * V + (buf[pos + 1 + j].toNat - 48)) := by
  obtain ⟨h1, h2⟩ := h
  rw [Acc, seg_succ hlt]
  refine ⟨fun b hb => ?_, ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact h1 b hb
    · simp only [List.mem_singleton] at hb; subst hb; exact hd
  · simp only [digVal, List.foldl_append, List.foldl_cons, List.foldl_nil] at h2 ⊢
    rw [h2]

theorem acc_next {buf : List UInt8} {pos j V : Nat} (h : Acc buf pos j V)
    (hlt : pos + (j + 1) < buf.length) (hd : IsDigit buf[pos + (j + 1)]!) :
    Acc buf pos (j + 1) (10 * V + (buf[pos + (j + 1)]!.toNat - 48)) := by
  have e : buf[pos + (j + 1)]! = buf[pos + 1 + j]'(by omega) := by
    rw [getElem!_pos buf _ hlt]; congr 1; omega
  rw [e] at hd ⊢
  exact acc_succ h (by omega) hd

theorem acc_one {buf : List UInt8} {pos : Nat} (hlt : pos + 1 < buf.length)
    (hd : IsDigit buf[pos + 1]!) : Acc buf pos 1 (buf[pos + 1]!.toNat - 48) := by
  have := acc_next (acc_zero buf pos) hlt hd
  simpa using this

/-- A run of digits followed by a non-digit is determined. -/
theorem dig_prefix : ∀ (A C B D : List UInt8), (∀ b ∈ A, IsDigit b) → (∀ b ∈ C, IsDigit b) →
    (∀ c ∈ B.head?, ¬ IsDigit c) → (∀ c ∈ D.head?, ¬ IsDigit c) → A ++ B = C ++ D →
    A = C ∧ B = D
  | [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], c :: C, B, D, _, hC, hB, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    subst h
    exact absurd (hC c (List.mem_cons_self ..)) (hB c rfl)
  | a :: A, [], B, D, hA, _, _, hD, h => by
    simp only [List.nil_append, List.cons_append] at h
    subst h
    exact absurd (hA a (List.mem_cons_self ..)) (hD a rfl)
  | a :: A, c :: C, B, D, hA, hC, hB, hD, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := dig_prefix A C B D (fun b hb => hA b (List.mem_cons_of_mem _ hb))
      (fun b hb => hC b (List.mem_cons_of_mem _ hb)) hB hD h
    exact ⟨by rw [h1], h2⟩

/-- The view at `pos`: the whitespace byte, the digits, then the view at `pos + i`. -/
theorem view_split {buf : List UInt8} {pos len i : Nat} (hl : len ≤ buf.length)
    (hpi : pos + i ≤ len) (hi : 1 ≤ i) (st : List UInt8) :
    (buf.drop pos).take (len - pos) ++ st =
      buf[pos]'(by omega) :: (seg buf pos (i - 1) ++ ((buf.drop (pos + i)).take (len - (pos + i)) ++ st)) := by
  rw [view_cons (by omega) hl st]
  congr 1
  rw [← List.append_assoc]
  congr 1
  unfold seg
  rw [show len - (pos + 1) = (i - 1) + (len - (pos + i)) by omega, List.take_add, List.drop_drop,
    show pos + 1 + (i - 1) = pos + i by omega]

theorem decimal_head (x : Int) : ∃ d L, decimal x = d :: L ∧ (d = 45 ∨ IsDigit d) ∧
    (0 ≤ x → decimal x = digitsOf x.natAbs) ∧ (x < 0 → d = 45) := by
  obtain ⟨hne, hdig, -⟩ := digitsOf_spec x.natAbs
  rw [decimal_eq]
  by_cases hx : x < 0
  · exact ⟨45, digitsOf x.natAbs, by simp [hx], Or.inl rfl, fun h => absurd h (by omega),
      fun _ => rfl⟩
  · obtain ⟨d, L, hdL⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨d, L, by simp [hx, hdL], Or.inr (hdig d (by rw [hdL]; exact List.mem_cons_self ..)),
      fun _ => by simp [hx], fun h => absurd h hx⟩

/-- **The fast path's reading**: whitespace, the digits `seg buf pos (i - 1)` of value `V`, and a
non-digit at `pos + i` make `x = V`, with `rest` the view at `pos + i`. -/
theorem fast_reads {buf stdin I rest : List UInt8} {x : Int} {pos len i V : Nat}
    (hl : len ≤ buf.length) (hpi : pos + i < len) (hi : 2 ≤ i)
    (hview : (buf.drop pos).take (len - pos) ++ stdin = I) (hR : ReadsAs I x rest)
    (hsp : IsSpace (buf[pos]'(by omega))) (hacc : Acc buf pos (i - 1) V)
    (hnd : ¬ IsDigit (buf[pos + i]'(by omega))) :
    x = V ∧ rest = (buf.drop (pos + i)).take (len - (pos + i)) ++ stdin := by
  obtain ⟨ws, hws, hI, hrest, -, -⟩ := hR
  obtain ⟨hdig, hval⟩ := hacc
  rw [view_split hl (by omega) (by omega : 1 ≤ i) stdin] at hview
  have hL := view_cons (st := stdin) (show pos + i < len from hpi) hl
  generalize hLd : (buf.drop (pos + i)).take (len - (pos + i)) ++ stdin = L at hview hL
  have hLh : ∀ c ∈ L.head?, ¬ IsDigit c := by
    intro c hc; rw [hL] at hc; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
    subst hc; exact hnd
  have hsl : (seg buf pos (i - 1)).length = i - 1 := seg_length (by omega)
  obtain ⟨s0, S, hS⟩ := List.exists_cons_of_ne_nil (l := seg buf pos (i - 1))
    (fun h => by rw [h] at hsl; simp at hsl; omega)
  have hs0 : IsDigit s0 := hdig s0 (by rw [hS]; exact List.mem_cons_self ..)
  obtain ⟨d, D, hdD, hd, hpos, hneg⟩ := decimal_head x
  rw [← hview, List.append_assoc] at hI
  cases ws with
  | nil =>
    rw [List.nil_append, hdD, List.cons_append, List.cons.injEq] at hI
    rw [hI.1] at hsp
    rcases hd with hd | hd
    · subst hd; exact absurd hsp not_space_45
    · exact absurd hsp (not_space_of_digit hd)
  | cons w ws' =>
    rw [List.cons_append, List.cons.injEq] at hI
    obtain ⟨-, hI⟩ := hI
    cases ws' with
    | cons w' ws'' =>
      rw [hS, List.cons_append, List.cons_append, List.cons.injEq] at hI
      rw [hI.1] at hs0
      exact absurd (hws w' (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (not_space_of_digit hs0)
    | nil =>
      rw [List.nil_append] at hI
      by_cases hx : x < 0
      · rw [hdD, hS, List.cons_append, List.cons_append, List.cons.injEq, hneg hx] at hI
        rw [hI.1] at hs0
        exact absurd hs0 not_digit_45
      · have hx0 : 0 ≤ x := by omega
        rw [hpos hx0] at hI
        obtain ⟨_, hdv, hdn⟩ := digitsOf_spec x.natAbs
        obtain ⟨h1, h2⟩ := dig_prefix _ _ _ _ hdv hdig hrest hLh hI.symm
        refine ⟨?_, h2⟩
        rw [← hval, ← h1, hdn]; omega

end Track3.SpNvRead
