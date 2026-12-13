import NautyVerified.Statement.Harness
import NautyVerified.Proofs.IO.Bytes
import NautyVerified.Logic.Triple
import NautyVerified.Word.Repr

/-!
# Byte traces

`lineD x`, the bytes of `Statement.line x` through `dig`; `getcTr bs`, the
`nv_getc` events returning the bytes `bs`; `Putcs t bs`, `t` is `nv_putc`
events of the bytes `bs` (with any results); and what `Statement.reads` and
`Statement.writes` make of them.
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

/-- `nv_getc` returning the byte `b`. -/
abbrev getcEv (b : Nat) : event :=
  .Event_syscall Statement.nameGetc [] (.EVint (Lib.Integers.Int.repr (zOfInt b)))

/-- `nv_getc` returning the bytes `bs`, in order. -/
def getcTr (bs : List Nat) : trace := bs.map getcEv

theorem tapp_assoc (a b c : trace) : a ++ b ++ c = a ++ (b ++ c) := List.append_assoc a b c

theorem tapp_nil (a : trace) : a ++ (show trace from []) = a := List.append_nil a

theorem getcTr_append (a b : List Nat) : getcTr (a ++ b) = getcTr a ++ getcTr b := List.map_append

theorem signed_ir_byte {b : Nat} (hb : b < 256) :
    intOfZ (Lib.Integers.Int.signed (Lib.Integers.Int.repr (zOfInt b))) = b := by
  rw [intOfZ_Int_signed, show Lib.Integers.Int.repr (zOfInt (b : Int)) = ir (b : Int) from rfl,
    toInt_ir (by unfold InInt; omega)]

theorem reads_getcTr : ∀ (bs : List Nat), (∀ b ∈ bs, b < 256) → ∀ s : trace,
    Statement.reads (getcTr bs ++ s) = bs.map (fun b : Nat => some (b : Int)) ++ Statement.reads s
  | [], _, _ => rfl
  | b :: bs, h, s => by
    show Statement.reads (getcEv b :: (getcTr bs ++ s)) = _
    simp only [Statement.reads, List.map_cons, List.cons_append]
    rw [signed_ir_byte (h b (by simp)), reads_getcTr bs (fun x hx => h x (by simp [hx])) s]
    simp

/-- `t` is `nv_putc` events of the bytes `bs`. -/
inductive Putcs : trace → List Nat → Prop
  | nil : Putcs [] []
  | cons (b : Nat) (r : Lib.Integers.int) {t : trace} {bs : List Nat} :
      Putcs t bs →
      Putcs (.Event_syscall Statement.namePutc [.EVint (Lib.Integers.Int.repr (zOfInt b))] (.EVint r) :: t)
        (b :: bs)

theorem Putcs.append {t₁ t₂ : trace} {l₁ l₂ : List Nat} (h₁ : Putcs t₁ l₁) (h₂ : Putcs t₂ l₂) :
    Putcs (t₁ ++ t₂) (l₁ ++ l₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons b r _ ih => exact .cons b r ih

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

theorem unsigned_ir_byte {b : Nat} (hb : b < 256) :
    (intOfZ (Lib.Integers.Int.unsigned (Lib.Integers.Int.repr (zOfInt b)))).toNat % 256 = b := by
  rw [intOfZ_Int_unsigned, show Lib.Integers.Int.repr (zOfInt (b : Int)) = ir (b : Int) from rfl,
    toNat_ir (by omega) (by omega)]
  simp; omega

theorem writes_Putcs {t : trace} {bs : List Nat} (h : Putcs t bs) (hb : ∀ b ∈ bs, b < 256) (s : trace) :
    Statement.writes (t ++ s) = bs ++ Statement.writes s := by
  induction h with
  | nil => rfl
  | @cons b r t bs _ ih =>
    show Statement.writes (.Event_syscall Statement.namePutc _ _ :: (t ++ s)) = _
    simp only [Statement.writes, ite_true, List.cons_append]
    rw [unsigned_ir_byte (hb b (by simp)), ih (fun x hx => hb x (by simp [hx]))]

theorem reads_Putcs {t : trace} {bs : List Nat} (h : Putcs t bs) (s : trace) :
    Statement.reads (t ++ s) = Statement.reads s := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact ih

theorem writes_getcTr : ∀ (bs : List Nat) (s : trace),
    Statement.writes (getcTr bs ++ s) = Statement.writes s
  | [], _ => rfl
  | b :: bs, s => writes_getcTr bs s

end NautyVerified.Proofs.IO
