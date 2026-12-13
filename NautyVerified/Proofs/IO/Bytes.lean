import Init.Data.Nat.ToString

/-!
# Decimal digits

`dig n`, the decimal digits of `n` most significant first (the values of
`Nat.toDigits 10 n`), and `lsb n`, the same digits least significant first.
`nv_read` reads `dig`; `nv_write` builds the value of `lsb` and writes it back
out digit by digit, which is `dig`.
-/

namespace NautyVerified.Proofs.IO

/-- The value of a digit list, most significant first. -/
def val (l : List Nat) : Nat := l.foldl (fun v d => v * 10 + d) 0

theorem val_append_one (l : List Nat) (d : Nat) : val (l ++ [d]) = val l * 10 + d := by
  simp [val, List.foldl_append]

theorem val_nil : val [] = 0 := rfl

/-- The digits of `n`, least significant first. -/
def lsb (n : Nat) : List Nat := if n < 10 then [n] else n % 10 :: lsb (n / 10)
termination_by n
decreasing_by omega

theorem lsb_lt : ∀ (n : Nat), ∀ d ∈ lsb n, d < 10 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hd
    rw [lsb] at hd
    split at hd
    · simp at hd; omega
    · rcases List.mem_cons.1 hd with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact ih _ (by omega) d h

theorem lsb_ne_nil (n : Nat) : lsb n ≠ [] := by
  rw [lsb]; split <;> simp

theorem length_lsb_pos (n : Nat) : 0 < (lsb n).length := by
  have := lsb_ne_nil n
  cases h : lsb n <;> simp_all

/-- The `j`th digit, from the least significant. -/
theorem lsb_get : ∀ (n j : Nat) (hj : j < (lsb n).length), (lsb n)[j] = n / 10 ^ j % 10 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j hj
    by_cases hn : n < 10
    · have e : lsb n = [n] := by rw [lsb, ite_eq_left hn]
      have hj' : j = 0 := by simp [e] at hj; omega
      subst hj'
      simp [e, Nat.mod_eq_of_lt hn]
    · have e : lsb n = n % 10 :: lsb (n / 10) := by rw [lsb, ite_eq_right hn]
      cases j with
      | zero => simp [e]
      | succ j =>
        have hj2 : j < (lsb (n / 10)).length := by simp [e] at hj; omega
        simp only [e, List.getElem_cons_succ]
        rw [ih _ (by omega) j hj2, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

/-- After `j ≥ 1` divisions by 10, nothing is left exactly when all digits are used. -/
theorem div_pow_eq_zero : ∀ (n j : Nat), 0 < j → (n / 10 ^ j = 0 ↔ (lsb n).length ≤ j) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j hj
    by_cases hn : n < 10
    · have e : lsb n = [n] := by rw [lsb, ite_eq_left hn]
      simp only [e, List.length_singleton]
      have : n / 10 ^ j = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn
        (by have := Nat.pow_le_pow_right (show 0 < 10 by decide) hj; simpa using this))
      simp [this]; omega
    · have e : lsb n = n % 10 :: lsb (n / 10) := by rw [lsb, ite_eq_right hn]
      simp only [e, List.length_cons]
      cases j with
      | zero => omega
      | succ j =>
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        by_cases hj1 : j = 0
        · subst hj1
          simp only [Nat.pow_zero, Nat.div_one]
          have := length_lsb_pos (n / 10)
          constructor
          · intro h; omega
          · intro h; omega
        · rw [ih _ (by omega) j (by omega)]; omega

/-- Few digits for a small number. -/
theorem length_lsb_le : ∀ (n k : Nat), 0 < k → n < 10 ^ k → (lsb n).length ≤ k := by
  intro n k hk hn
  have h := (div_pow_eq_zero n k hk).1 (Nat.div_eq_of_lt hn)
  exact h

/-- The digits of `n`, most significant first: `Nat.toDigits 10 n` as values. -/
def dig (n : Nat) : List Nat := (Nat.toDigits 10 n).map (fun c => c.toNat - 48)

theorem toNat_digitChar {d : Nat} (h : d < 10) : (Nat.digitChar d).toNat = 48 + d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem toDigits_eq_map (n : Nat) : Nat.toDigits 10 n = (dig n).map (fun d => Nat.digitChar d) ∧
    ∀ d ∈ dig n, d < 10 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [dig, Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i h
      refine ⟨?_, ?_⟩
      · simp [toNat_digitChar h]
      · simp [toNat_digitChar h]; omega
    · rename_i h
      obtain ⟨ih1, ih2⟩ := ih (n / 10) (by omega)
      have hm : n % 10 < 10 := Nat.mod_lt _ (by decide)
      refine ⟨?_, ?_⟩
      · rw [List.map_append, List.map_append, ← dig, List.map_map]
        conv => lhs; rw [ih1]
        simp [toNat_digitChar hm]
      · intro d hd
        rw [List.map_append, ← dig] at hd
        rcases List.mem_append.1 hd with h1 | h1
        · exact ih2 d h1
        · simp [toNat_digitChar hm] at h1; omega

theorem dig_lt (n : Nat) : ∀ d ∈ dig n, d < 10 := (toDigits_eq_map n).2

theorem dig_eq_reverse_lsb : ∀ (n : Nat), dig n = (lsb n).reverse := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [dig, Nat.toDigits_eq_ite (by decide), lsb]
    split
    · rename_i h; simp [toNat_digitChar h]
    · rename_i h
      have hm : n % 10 < 10 := Nat.mod_lt _ (by decide)
      rw [List.map_append, ← dig, ih _ (by omega)]
      simp [toNat_digitChar hm]

theorem foldl_digitChar : ∀ (l : List Nat) (init : Nat), (∀ d ∈ l, d < 10) →
    (l.map (fun d => Nat.digitChar d)).foldl (fun sofar c => 10 * sofar + (c.toNat - '0'.toNat)) init =
      l.foldl (fun v d => v * 10 + d) init
  | [], _, _ => rfl
  | d :: l, init, h => by
    simp only [List.map_cons, List.foldl_cons]
    rw [toNat_digitChar (h d (by simp)), show '0'.toNat = 48 from rfl,
      show 48 + d - 48 = d by omega, Nat.mul_comm 10 init]
    exact foldl_digitChar l _ fun x hx => h x (by simp [hx])

theorem val_dig (n : Nat) : val (dig n) = n := by
  have h := Nat.ofDigitChars_ten_toDigits (n := n)
  rw [(toDigits_eq_map n).1, Nat.ofDigitChars_eq_foldl, foldl_digitChar _ _ (dig_lt n)] at h
  exact h

end NautyVerified.Proofs.IO
