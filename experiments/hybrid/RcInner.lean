import CellsNative
import TrivNative
import NautyVerified.Proofs.RefineCells.Bytes

/-!
# The inner passes on bytes

`refine_core` calls `refine_cells` and `refine_trivial` on regions whose bytes encode model
states: `cellsIns P s` and `trivIns P s` are the region byte lists (in the order of
`RefineCells.encode`, `RefineTrivial.encode`) of the parameters `P` and state `s`. Decoding
them gives back `P` and `s` cut to the encoded ranges (`cutI`, `cutW`: zero past the
range), when every encoded `int` is within `int` (`CellsInts`, `TrivInts`). So the callee's
`onBytes` on encoded bytes is the model's `run` on the cut state, re-encoded
(`cells_onBytes`, `triv_onBytes`); `encode` gives the encoding of the new state.
These facts depend only on the frozen callee models.
-/

namespace NautyVerified.Hybrid.RcAsm

open NautyVerified.RefineCells (intAt wordAt intBytes ints words)
open NautyVerified.Proofs.RefineCells (intAt_ints wordAt_words ints_one ints_succ length_ints length_words
  length_intBytes)

/-- `f` below `n`, zero from `n` on. -/
def cutI (f : Nat → Int) (n : Nat) : Nat → Int := fun i => if i < n then f i else 0
/-- `f` below `n`, zero from `n` on. -/
def cutW (f : Nat → BitVec 64) (n : Nat) : Nat → BitVec 64 := fun i => if i < n then f i else 0

/-- Every entry below `n` is within `int`. -/
def Ints (f : Nat → Int) (n : Nat) : Prop := ∀ i < n, NautyVerified.Word.InInt (f i)

theorem intAt_nil_of_le {bs : List Nat} {i : Nat} (h : bs.length ≤ 4 * i) : intAt bs i = 0 := by
  unfold intAt
  rw [List.drop_eq_nil_of_le h]
  rfl

theorem wordAt_nil_of_le {bs : List Nat} {i : Nat} (h : bs.length ≤ 8 * i) : wordAt bs i = 0 := by
  unfold wordAt
  rw [List.drop_eq_nil_of_le h]
  rfl

theorem intAt_ints_cut {f : Nat → Int} {n : Nat} (h : Ints f n) : intAt (ints f n) = cutI f n := by
  funext i
  unfold cutI
  split
  · exact intAt_ints (by assumption) (h i (by assumption))
  · exact intAt_nil_of_le (by rw [length_ints]; omega)

theorem wordAt_words_cut (f : Nat → BitVec 64) (n : Nat) : wordAt (words f n) = cutW f n := by
  funext i
  unfold cutW
  split
  · exact wordAt_words (by assumption)
  · exact wordAt_nil_of_le (by rw [length_words]; omega)

theorem intAt_intBytes {v : Int} (h : NautyVerified.Word.InInt v) : intAt (intBytes v) 0 = v := by
  rw [← ints_one (fun _ => v)]
  exact intAt_ints (by decide) h

theorem intBytes_pair (a b : Int) :
    intBytes a ++ intBytes b = ints (fun i => if i = 0 then a else b) 2 := by
  rw [ints_succ, ints_one]
  rfl

theorem intAt_pair0 {a b : Int} (h : NautyVerified.Word.InInt a) : intAt (intBytes a ++ intBytes b) 0 = a := by
  rw [intBytes_pair]
  exact intAt_ints (f := fun i => if i = 0 then a else b) (by decide) h

theorem intAt_pair1 {a b : Int} (h : NautyVerified.Word.InInt b) : intAt (intBytes a ++ intBytes b) 1 = b := by
  rw [intBytes_pair]
  exact intAt_ints (f := fun i => if i = 0 then a else b) (by decide) h

/-! ## `refine_cells` -/

/-- The region bytes of `refine_cells`'s parameters and state, in the order of
    `RefineCells.encode`. -/
def cellsIns (P : RefineCells.Par) (s : RefineCells.St) : List (List Nat) :=
  [words P.g (P.m * P.n), ints s.lab P.n, ints s.ptn P.n, intBytes s.numcells, ints s.count P.n,
   words s.active P.m, words P.ws P.m, ints s.bucket (P.n + 2), ints s.workperm P.n,
   intBytes s.hint ++ intBytes s.maxpos, ints s.posp P.n]

/-- The parameters cut to their encoded ranges. -/
def cellsCutP (P : RefineCells.Par) : RefineCells.Par :=
  { P with g := cutW P.g (P.m * P.n), ws := cutW P.ws P.m }

/-- The state cut to its encoded ranges. -/
def cellsCut (P : RefineCells.Par) (s : RefineCells.St) : RefineCells.St :=
  { s with lab := cutI s.lab P.n, ptn := cutI s.ptn P.n, count := cutI s.count P.n,
           bucket := cutI s.bucket (P.n + 2), workperm := cutI s.workperm P.n,
           active := cutW s.active P.m, posp := cutI s.posp P.n }

/-- Every encoded `int` of a `refine_cells` state is within `int`. -/
structure CellsInts (P : RefineCells.Par) (s : RefineCells.St) : Prop where
  lab : Ints s.lab P.n
  ptn : Ints s.ptn P.n
  count : Ints s.count P.n
  bucket : Ints s.bucket (P.n + 2)
  workperm : Ints s.workperm P.n
  posp : Ints s.posp P.n
  numcells : NautyVerified.Word.InInt s.numcells
  hint : NautyVerified.Word.InInt s.hint
  maxpos : NautyVerified.Word.InInt s.maxpos

theorem cellsIns_lengths (P : RefineCells.Par) (s : RefineCells.St) :
    (cellsIns P s).map List.length = CellsAsm.lengths P.m P.n := by
  simp only [cellsIns, List.map_cons, List.map_nil, CellsAsm.lengths, length_ints, length_words,
    List.length_append, length_intBytes, Nat.mul_assoc]

theorem cells_decode (P : RefineCells.Par) (s : RefineCells.St) (h : CellsInts P s) :
    RefineCells.decode P.level P.m P.n P.wlo P.wn s.longcode (cellsIns P s) =
      some (cellsCutP P, cellsCut P s) := by
  simp only [cellsIns, RefineCells.decode, Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast,
    intAt_ints_cut h.lab, intAt_ints_cut h.ptn, intAt_ints_cut h.count, intAt_ints_cut h.bucket,
    intAt_ints_cut h.workperm, intAt_ints_cut h.posp, wordAt_words_cut, intAt_intBytes h.numcells,
    intAt_pair0 h.hint, intAt_pair1 h.maxpos]
  rfl

/-- `refine_cells` on the encoded bytes is the model on the cut state, re-encoded. -/
theorem cells_onBytes (P : RefineCells.Par) (s : RefineCells.St) (h : CellsInts P s) :
    RefineCells.onBytes P.level P.m P.n P.wlo P.wn s.longcode (cellsIns P s) =
      (RefineCells.run (cellsCutP P) (cellsCut P s)).map fun s' => (s'.longcode, cellsIns P s') := by
  unfold RefineCells.onBytes
  rw [cells_decode P s h]
  rfl

/-! ## `refine_trivial` -/

/-- The region bytes of `refine_trivial`'s parameters and state, in the order of
    `RefineTrivial.encode`. -/
def trivIns (P : RefineTrivial.Par) (s : RefineTrivial.St) : List (List Nat) :=
  [words P.g (P.m * P.n), ints s.lab P.n, ints s.ptn P.n, intBytes s.numcells, ints s.count P.n,
   words s.active P.m, intBytes s.hint, ints s.posp P.n]

/-- The parameters cut to their encoded ranges. -/
def trivCutP (P : RefineTrivial.Par) : RefineTrivial.Par := { P with g := cutW P.g (P.m * P.n) }

/-- The state cut to its encoded ranges. -/
def trivCut (P : RefineTrivial.Par) (s : RefineTrivial.St) : RefineTrivial.St :=
  { s with lab := cutI s.lab P.n, ptn := cutI s.ptn P.n, count := cutI s.count P.n,
           active := cutW s.active P.m, posp := cutI s.posp P.n }

/-- Every encoded `int` of a `refine_trivial` state is within `int`. -/
structure TrivInts (P : RefineTrivial.Par) (s : RefineTrivial.St) : Prop where
  lab : Ints s.lab P.n
  ptn : Ints s.ptn P.n
  count : Ints s.count P.n
  posp : Ints s.posp P.n
  numcells : NautyVerified.Word.InInt s.numcells
  hint : NautyVerified.Word.InInt s.hint

theorem trivIns_lengths (P : RefineTrivial.Par) (s : RefineTrivial.St) :
    (trivIns P s).map List.length = TrivAsm.lengths P.m P.n := by
  simp only [trivIns, List.map_cons, List.map_nil, TrivAsm.lengths, length_ints, length_words,
    length_intBytes, Nat.mul_assoc]

theorem triv_decode (P : RefineTrivial.Par) (s : RefineTrivial.St) (h : TrivInts P s) :
    RefineTrivial.decode P.level P.m P.n P.split1 s.longcode (trivIns P s) =
      some (trivCutP P, trivCut P s) := by
  simp only [trivIns, RefineTrivial.decode, Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast,
    intAt_ints_cut h.lab, intAt_ints_cut h.ptn, intAt_ints_cut h.count, intAt_ints_cut h.posp,
    wordAt_words_cut, intAt_intBytes h.numcells, intAt_intBytes h.hint]
  rfl

/-- `refine_trivial` on the encoded bytes is the model on the cut state, re-encoded. -/
theorem triv_onBytes (P : RefineTrivial.Par) (s : RefineTrivial.St) (h : TrivInts P s) :
    RefineTrivial.onBytes P.level P.m P.n P.split1 s.longcode (trivIns P s) =
      (RefineTrivial.run (trivCutP P) (trivCut P s)).map fun s' => (s'.longcode, trivIns P s') := by
  unfold RefineTrivial.onBytes
  rw [triv_decode P s h]
  rfl

end NautyVerified.Hybrid.RcAsm
