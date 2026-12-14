import RcInner

/-!
# The inner passes on bytes, without range hypotheses

`RcInner.cells_onBytes` and `triv_onBytes` need every encoded `int` within `int`
(`CellsInts`, `TrivInts`). Here decoding the encoded bytes is computed for any state: each `int`
entry is wrapped to `int` (`wrapI`) and cut to its range (`normI`), each word cut (`cutW`).
So the callee's `onBytes` on the encoding of any state is the model's `run` on its
normalized state (`cellsNorm`, `trivNorm`), re-encoded (`cells_onBytes_norm`,
`triv_onBytes_norm`).
-/

namespace NautyVerified.Hybrid.RcAsm

open NautyVerified.RefineCells (intAt wordAt intBytes ints words le)
open NautyVerified.Proofs.RefineCells (intAt_ints wordAt_words ints_one ints_succ length_ints length_words
  length_intBytes ints_chunk le_intBytes)

/-- `x` wrapped to a signed 32-bit `int`. -/
def wrapI (x : Int) : Int := if x % 2 ^ 32 < 2 ^ 31 then x % 2 ^ 32 else x % 2 ^ 32 - 2 ^ 32

/-- `f` below `n`, each entry wrapped to `int`; zero from `n` on. -/
def normI (f : Nat → Int) (n : Nat) : Nat → Int := fun i => if i < n then wrapI (f i) else 0

theorem wrapI_of_inInt {x : Int} (h : NautyVerified.Word.InInt x) : wrapI x = x := by
  unfold NautyVerified.Word.InInt at h
  unfold wrapI
  split <;> omega

theorem normI_of_ints {f : Nat → Int} {n : Nat} (h : Ints f n) : normI f n = cutI f n := by
  funext i
  unfold normI cutI
  split
  · exact wrapI_of_inInt (h i (by assumption))
  · rfl

theorem intAt_ints_norm (f : Nat → Int) (n : Nat) : intAt (ints f n) = normI f n := by
  funext i
  unfold normI
  split
  · rename_i hi
    unfold intAt
    rw [ints_chunk hi]
    have e := le_intBytes (f i)
    unfold wrapI
    dsimp only
    split <;> split <;> omega
  · exact intAt_nil_of_le (by rw [length_ints]; omega)

theorem intAt_intBytes_wrap (v : Int) : intAt (intBytes v) 0 = wrapI v := by
  rw [← ints_one (fun _ => v), intAt_ints_norm]
  rfl

theorem intAt_pair0_wrap (a b : Int) : intAt (intBytes a ++ intBytes b) 0 = wrapI a := by
  rw [intBytes_pair, intAt_ints_norm]
  rfl

theorem intAt_pair1_wrap (a b : Int) : intAt (intBytes a ++ intBytes b) 1 = wrapI b := by
  rw [intBytes_pair, intAt_ints_norm]
  rfl

/-! ## `refine_cells` -/

/-- The state as `refine_cells` decodes it from its encoding. -/
def cellsNorm (P : RefineCells.Par) (s : RefineCells.St) : RefineCells.St :=
  { s with lab := normI s.lab P.n, ptn := normI s.ptn P.n, count := normI s.count P.n,
           bucket := normI s.bucket (P.n + 2), workperm := normI s.workperm P.n,
           active := cutW s.active P.m, posp := normI s.posp P.n, numcells := wrapI s.numcells,
           hint := wrapI s.hint, maxpos := wrapI s.maxpos }

theorem cells_decode_norm (P : RefineCells.Par) (s : RefineCells.St) :
    RefineCells.decode P.level P.m P.n P.wlo P.wn s.longcode (cellsIns P s) =
      some (cellsCutP P, cellsNorm P s) := by
  simp only [cellsIns, RefineCells.decode, Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast,
    intAt_ints_norm, wordAt_words_cut, intAt_intBytes_wrap, intAt_pair0_wrap, intAt_pair1_wrap]
  rfl

/-- `refine_cells` on the encoding of any state is the model on its normalized state, re-encoded. -/
theorem cells_onBytes_norm (P : RefineCells.Par) (s : RefineCells.St) :
    RefineCells.onBytes P.level P.m P.n P.wlo P.wn s.longcode (cellsIns P s) =
      (RefineCells.run (cellsCutP P) (cellsNorm P s)).map fun s' => (s'.longcode, cellsIns P s') := by
  unfold RefineCells.onBytes
  rw [cells_decode_norm P s]
  rfl

theorem cellsNorm_of_ints {P : RefineCells.Par} {s : RefineCells.St} (h : CellsInts P s) :
    cellsNorm P s = cellsCut P s := by
  simp only [cellsNorm, cellsCut, normI_of_ints h.lab, normI_of_ints h.ptn, normI_of_ints h.count,
    normI_of_ints h.bucket, normI_of_ints h.workperm, normI_of_ints h.posp, wrapI_of_inInt h.numcells,
    wrapI_of_inInt h.hint, wrapI_of_inInt h.maxpos]

/-! ## `refine_trivial` -/

/-- The state as `refine_trivial` decodes it from its encoding. -/
def trivNorm (P : RefineTrivial.Par) (s : RefineTrivial.St) : RefineTrivial.St :=
  { s with lab := normI s.lab P.n, ptn := normI s.ptn P.n, count := normI s.count P.n,
           active := cutW s.active P.m, posp := normI s.posp P.n, numcells := wrapI s.numcells,
           hint := wrapI s.hint }

theorem triv_decode_norm (P : RefineTrivial.Par) (s : RefineTrivial.St) :
    RefineTrivial.decode P.level P.m P.n P.split1 s.longcode (trivIns P s) =
      some (trivCutP P, trivNorm P s) := by
  simp only [trivIns, RefineTrivial.decode, Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast,
    intAt_ints_norm, wordAt_words_cut, intAt_intBytes_wrap]
  rfl

/-- `refine_trivial` on the encoding of any state is the model on its normalized state, re-encoded. -/
theorem triv_onBytes_norm (P : RefineTrivial.Par) (s : RefineTrivial.St) :
    RefineTrivial.onBytes P.level P.m P.n P.split1 s.longcode (trivIns P s) =
      (RefineTrivial.run (trivCutP P) (trivNorm P s)).map fun s' => (s'.longcode, trivIns P s') := by
  unfold RefineTrivial.onBytes
  rw [triv_decode_norm P s]
  rfl

theorem trivNorm_of_ints {P : RefineTrivial.Par} {s : RefineTrivial.St} (h : TrivInts P s) :
    trivNorm P s = trivCut P s := by
  simp only [trivNorm, trivCut, normI_of_ints h.lab, normI_of_ints h.ptn, normI_of_ints h.count,
    normI_of_ints h.posp, wrapI_of_inInt h.numcells, wrapI_of_inInt h.hint]

end NautyVerified.Hybrid.RcAsm
