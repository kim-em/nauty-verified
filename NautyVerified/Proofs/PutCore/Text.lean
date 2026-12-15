import NautyVerified.Proofs.PutCore.Model
import NautyVerified.Proofs.IO.Trace

/-!
# `nv_put_core`'s text is `nv_put`'s line

`text_eq`: for `x` in `[0, 9999]`, the model's `text x` is `IO.lineD x`, the bytes `nv_put`
writes for `x`. So the text of a run of such numbers is the `flatMap lineD` of the run.
-/

namespace NautyVerified.PutCore

open NautyVerified.Proofs.IO (lineD dig lsb dig_eq_reverse_lsb)

theorem lsb_small (n : Nat) (h : n < 10000) :
    lsb n = if n < 10 then [n] else if n < 100 then [n % 10, n / 10]
      else if n < 1000 then [n % 10, n / 10 % 10, n / 100]
      else [n % 10, n / 10 % 10, n / 100 % 10, n / 1000] := by
  rw [lsb]
  by_cases h1 : n < 10
  · simp [h1]
  rw [ite_eq_right h1, ite_eq_right h1, lsb]
  by_cases h2 : n < 100
  · rw [ite_eq_left (by omega), ite_eq_left h2]
  rw [ite_eq_right (by omega), ite_eq_right h2, lsb]
  by_cases h3 : n < 1000
  · rw [ite_eq_left (by omega), ite_eq_left h3]
    simp only [List.cons.injEq, and_true, true_and]
    omega
  rw [ite_eq_right (by omega), ite_eq_right h3, lsb, ite_eq_left (by omega)]
  simp only [List.cons.injEq, and_true, true_and]
  omega

/-- `text x` is `nv_put`'s line of `x`, for `x` in `[0, 9999]`. -/
theorem text_eq {x : Int} (h : Small x) : text x.toNat = lineD x := by
  obtain ⟨h0, h1⟩ := h
  have hn : x.natAbs = x.toNat := by omega
  have hlt : x.toNat < 10000 := by omega
  simp only [lineD, ite_eq_right (show ¬ x < 0 by omega), List.nil_append, hn, dig_eq_reverse_lsb,
    lsb_small _ hlt, text]
  generalize x.toNat = n at hlt
  by_cases a1 : n < 10
  · simp [a1]
  by_cases a2 : n < 100
  · simp [a1, a2]
  by_cases a3 : n < 1000
  · simp [a1, a2, a3]
  · simp [a1, a2, a3]

end NautyVerified.PutCore
