import NautyVerified.Statement.Harness
import NautyVerified.Proofs.IO.Bytes
import NautyVerified.Logic.Triple
import NautyVerified.Word.Repr

/-!
# Byte traces

`lineD x`, the bytes of `Statement.line x` through `dig`.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word

/-- The line of `x`: a minus sign if negative, the digits of `|x|`, a newline. -/
def lineD (x : Int) : List Nat := (if x < 0 then [45] else []) ++ (dig x.natAbs).map (48 + ·) ++ [10]

theorem toList_natRepr (n : Nat) : (toString n).toList.map Char.toNat = (dig n).map (48 + ·) := by
  show (Nat.repr n).toList.map Char.toNat = _
  rw [Nat.toList_repr, (toDigits_eq_map n).1, List.map_map]
  apply List.map_congr_left
  intro d hd
  simp [toNat_digitChar (dig_lt n d hd)]

theorem line_eq (x : Int) : Statement.line x = lineD x := by
  rw [Statement.line, lineD]
  cases x with
  | ofNat n =>
    show ((Nat.repr n ++ "\n").toList.map Char.toNat) = _
    rw [String.toList_append, List.map_append, show Nat.repr n = toString n from rfl,
      toList_natRepr]
    simp
  | negSucc n =>
    show (("-" ++ Nat.repr (n + 1)) ++ "\n").toList.map Char.toNat = _
    rw [String.toList_append, String.toList_append, List.map_append, List.map_append,
      show Nat.repr (n + 1) = toString (n + 1) from rfl, toList_natRepr]
    simp [Int.natAbs_negSucc]

theorem tapp_assoc (a b c : trace) : a ++ b ++ c = a ++ (b ++ c) := List.append_assoc a b c

theorem tapp_nil (a : trace) : a ++ (show trace from []) = a := List.append_nil a

theorem lineD_lt (x : Int) : ∀ b ∈ lineD x, b < 256 := by
  intro b hb
  simp only [lineD, List.mem_append, List.mem_map] at hb
  rcases hb with (hb | ⟨d, hd, rfl⟩) | hb
  · split at hb <;> simp_all
  · have := dig_lt _ d hd; omega
  · simp_all

theorem render_eq (l : List Int) : Statement.render l = l.flatMap lineD := by
  simp only [Statement.render]
  exact congrArg (fun g => List.flatMap g l) (funext line_eq)

end NautyVerified.Proofs.IO
