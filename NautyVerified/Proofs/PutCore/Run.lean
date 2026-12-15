import NautyVerified.Proofs.PutCore.Text

/-!
# What `nv_put_core`'s loop writes

`loop_text`: from a state `s` inside the domain, the loop's final state `R` keeps `buf`'s
length, converts the numbers `a[j + i]` for `s.k ≤ i < R.k` (each in `[0, 9999]`), and its first
`R.len` bytes are `s`'s followed by their texts. `loop_progress`: if `a[j + s.k]` is in range,
the loop converts it.
-/

namespace NautyVerified.PutCore

theorem length_put' {B c : List Nat} {o : Nat} (h : o + c.length ≤ B.length) :
    (put B o c).length = B.length := by
  simp [put]; omega

theorem length_text_le' (x : Nat) : (text x).length ≤ 5 := by
  unfold text; repeat' split
  all_goals simp

theorem length_word (x : Nat) (hx : x < 10000) : (word x).length = 8 := by
  have : (text x).length ≤ 8 := Nat.le_trans (length_text_le' x) (by decide)
  simp [word]; omega

theorem take_put_word {B : List Nat} {L X : Nat} (h : L + 8 ≤ B.length) (hX : X < 10000) :
    (put B L (word X)).take (L + (text X).length) = B.take L ++ text X := by
  have hw := length_word X hX
  have ht : (text X).length ≤ 8 := Nat.le_trans (length_text_le' X) (by decide)
  have hl : (B.take L).length = L := by simp; omega
  unfold put
  rw [List.append_assoc, List.take_append, hl, Nat.add_sub_cancel_left,
    List.take_of_length_le (by omega : (B.take L).length ≤ L + (text X).length)]
  congr 1
  rw [List.take_append_of_le_length (by omega)]
  unfold word
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

/-- The texts of `a[j + i]`, `k ≤ i < k + c`. -/
def texts (P : Par) (k c : Nat) : List Nat :=
  (List.range' k c).flatMap fun i => text (P.a (P.j + i)).toNat

theorem texts_zero (P : Par) (k : Nat) : texts P k 0 = [] := by simp [texts]

theorem texts_succ (P : Par) (k c : Nat) :
    texts P k (c + 1) = text (P.a (P.j + k)).toNat ++ texts P (k + 1) c := by
  simp [texts, List.range'_succ]

theorem loop_text (P : Par) : ∀ (F : Nat) (s : St), s.buf.length = cap → P.pos + s.len ≤ limit →
    P.j + s.k < P.n →
    (loop P F s).buf.length = cap ∧ s.k ≤ (loop P F s).k ∧ P.j + (loop P F s).k ≤ P.n ∧
      P.pos + (loop P F s).len ≤ limit + 5 ∧
      (∀ i, s.k ≤ i → i < (loop P F s).k → Small (P.a (P.j + i))) ∧
      (loop P F s).buf.take (loop P F s).len =
        s.buf.take s.len ++ texts P s.k ((loop P F s).k - s.k)
  | 0, s, h1, h2, h3 => by
    simp only [loop, Nat.sub_self, texts_zero, List.append_nil]
    exact ⟨h1, by omega, by omega, by omega, fun i a b => (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt a b)).elim, by simp⟩
  | F + 1, s, h1, h2, h3 => by
    have hcap : cap = 32768 := rfl
    have hlim : limit = 32744 := rfl
    simp only [loop]
    by_cases hs : Small (P.a (P.j + s.k))
    case neg =>
      rw [if_pos hs]
      simp only [Nat.sub_self, texts_zero, List.append_nil]
      exact ⟨h1, by omega, by omega, by omega, fun i a b => (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt a b)).elim, by simp⟩
    rw [if_neg (fun h => h hs)]
    have hX : (P.a (P.j + s.k)).toNat < 10000 := by have := hs.2; omega
    have ht := length_text_le' (P.a (P.j + s.k)).toNat
    have hb' : (put s.buf s.len (word (P.a (P.j + s.k)).toNat)).length = cap := by
      rw [length_put' (by rw [length_word _ hX]; omega), h1]
    have htk := take_put_word (B := s.buf) (L := s.len) (by omega) hX
    by_cases hc : limit < P.pos + (s.len + (text (P.a (P.j + s.k)).toNat).length) ∨ P.n ≤ P.j + (s.k + 1)
    · rw [if_pos hc]
      simp only
      refine ⟨hb', by omega, by omega, by omega, fun i a b => by
        rw [show i = s.k by omega]; exact hs, ?_⟩
      rw [htk, show s.k + 1 - s.k = 1 by omega, texts_succ, texts_zero, List.append_nil]
    · rw [if_neg hc]
      have ih := loop_text P F ⟨s.k + 1, s.len + (text (P.a (P.j + s.k)).toNat).length,
        put s.buf s.len (word (P.a (P.j + s.k)).toNat)⟩ hb' (by simp only; omega) (by simp only; omega)
      generalize hR : loop P F ⟨s.k + 1, s.len + (text (P.a (P.j + s.k)).toNat).length, put s.buf s.len (word (P.a (P.j + s.k)).toNat)⟩ = R at ih
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
      simp only at i2 i5 i6
      refine ⟨i1, by omega, i3, i4, fun i a b => ?_, ?_⟩
      · by_cases e : i = s.k
        · rw [e]; exact hs
        · exact i5 i (by omega) b
      · rw [i6, htk, List.append_assoc]
        congr 1
        rw [show R.k - s.k = (R.k - (s.k + 1)) + 1 by omega, texts_succ]

theorem loop_progress (P : Par) {F : Nat} {s : St} (hF : 0 < F) (hs : Small (P.a (P.j + s.k))) :
    s.k < (loop P F s).k := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp only [loop]
  rw [if_neg (fun h => h hs)]
  split
  · simp only; omega
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (loop_mono P F ⟨s.k + 1, s.len + (text (P.a (P.j + s.k)).toNat).length, put s.buf s.len (word (P.a (P.j + s.k)).toNat)⟩)
where
  loop_mono (P : Par) : ∀ (F : Nat) (s : St), s.k ≤ (loop P F s).k
    | 0, s => by simp [loop]
    | F + 1, s => by
      simp only [loop]
      split
      · exact Nat.le_refl _
      · split
        · simp only; omega
        · exact Nat.le_trans (Nat.le_succ _) (loop_mono P F ⟨s.k + 1, s.len + (text (P.a (P.j + s.k)).toNat).length, put s.buf s.len (word (P.a (P.j + s.k)).toNat)⟩)

end NautyVerified.PutCore
