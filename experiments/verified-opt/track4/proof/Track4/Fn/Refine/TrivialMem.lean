import Track4.Fn.Refine.State

/-!
# The trivial pass: memory helpers

The trivial pass saves `r15d` (`m - 1`) in the low half of the 8-byte slot `0x08` and reloads it
at the end: a 4-byte store into, and a 4-byte load from, an 8-byte frame cell.
-/

namespace Track4.Fn.RefineP

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)

theorem tr_toBytes_add (b : Nat) : ∀ (a : Nat) (v : Int),
    Int.toBytes (a + b) v = Int.toBytes a v ++ Int.toBytes b (v / 256 ^ a)
  | 0, v => by simp [Int.toBytes]
  | a + 1, v => by
    rw [Nat.add_right_comm, Int.toBytes, Int.toBytes, tr_toBytes_add b a (v / 256),
      Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm 256]
    rfl

/-- The address of slot `0x08`. -/
abbrev tr_a08 (P : RP) : BitVec 64 := P.r - 248#64 + BitVec.ofNat 64 RF.s08.off

/-- The rest of the body around the low half of slot `0x08`. -/
def tr_rest08 (P : RP) (V : BV) : Mem 64 → Prop :=
  Eq ((Int.toBytes 4 (V.fr .s08 / 256 ^ 4)).At (tr_a08 P + 4#64)) ⋆
    ((frameR P.r).rest V.fr .s08 ⋆ rest P V 1)

/-- The low half of slot `0x08`, for a 4-byte load or store. -/
theorem tr_s08_win {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    m =⋆ Eq ((Int.toBytes 4 (V.fr .s08)).At (tr_a08 P)) ⋆ tr_rest08 P V := by
  have h1 := body_get h 1 (by decide)
  have h2 := (frameR P.r).load h1 .s08
  have e : (frameR P.r).width RF.s08 = 4 + 4 := rfl
  rw [e, tr_toBytes_add 4 4, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Int.toBytes_length, sep_assoc] at h2
  exact h2

/-- The value a 4-byte store `x` leaves in slot `0x08`. -/
def tr_v08 (V : BV) (x : Int) : Int :=
  Int.ofBytes (Int.toBytes 4 x ++ Int.toBytes 4 (V.fr .s08 / 256 ^ 4))

theorem tr_v08_low (V : BV) (x : Int) : BitVec.ofInt 32 (tr_v08 V x) = BitVec.ofInt 32 x := by
  unfold tr_v08
  rw [BitVec.ofInt_ofBytes_take 32 4 rfl, List.take_left' (Int.toBytes_length _ _),
    ofInt_ofBytes_toBytes 32 4 rfl]

/-- A 4-byte store into the low half of slot `0x08`. -/
theorem tr_s08_store {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) {a : BitVec 64}
    (ha : a = tr_a08 P) (x : Int) :
    m.storeInt a 4 x =⋆ Body P { V with fr := setF V.fr .s08 (tr_v08 V x) } := by
  subst ha
  have hw := Mem.storeInt_sep _ 4 _ _ m ⟨tr_s08_win h, Int.toBytes_length _ _⟩ x
  unfold tr_rest08 at hw
  have eA : Eq ((Int.toBytes 4 x ++ Int.toBytes 4 (V.fr .s08 / 256 ^ 4)).At (tr_a08 P)) =
      Eq ((Int.toBytes 4 x).At (tr_a08 P)) ⋆
        Eq ((Int.toBytes 4 (V.fr .s08 / 256 ^ 4)).At (tr_a08 P + 4#64)) := by
    rw [Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), Int.toBytes_length]
  rw [← sep_assoc, ← eA] at hw
  have e : Int.toBytes 4 x ++ Int.toBytes 4 (V.fr .s08 / 256 ^ 4) = Int.toBytes 8 (tr_v08 V x) := by
    have := Int.toBytes_ofBytes_all (Int.toBytes 4 x ++ Int.toBytes 4 (V.fr .s08 / 256 ^ 4))
    simp only [List.length_append, Int.toBytes_length] at this
    exact this.symm
  rw [e] at hw
  rw [body_focus _ _ 1 (by decide), rest_fr]
  show m.storeInt _ 4 x =⋆ (frameR P.r).At (setF V.fr .s08 (tr_v08 V x)) ⋆ rest P V 1
  rw [(frameR P.r).focus _ .s08, Track4.NautyState.setF_self, (frameR P.r).rest_update, sep_assoc]
  exact hw

end Track4.Fn.RefineP
