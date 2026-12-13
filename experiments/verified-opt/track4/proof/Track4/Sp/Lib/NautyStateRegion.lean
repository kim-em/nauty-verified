import Track4.Sp.Lib.Heap

/-!
# Regions of fixed-layout cells

The C statics of one translation unit, and the members of a C struct, are cells of fixed widths
at fixed addresses. A `Region α` describes them: the fields `α` (an enumeration), listed in
`Region.all`, each with a width and an address. `Region.At R b` is the separating conjunction
of the cells, field `f` holding the integer `b f` (`cell`, as for arrays: little-endian, two's
complement).

* `Region.focus`: field `f`'s cell and a frame that does not depend on `b f`;
* `Region.load`, `Region.store`: the form `kstep` consumes (`Eq (bytes.At a) ⋆ F`), and storing
  `v` into field `f` (`setF b f v`);
* `Region.zeros`: when the fields tile `[a, a + Region.size)` in list order, the zeroed bytes are
  the region with every field `0` (the `.bss` at entry).

Also the separation-logic plumbing for predicates with existential or pure parts
(`sep_ex`, `sep_pure`).
-/

namespace Track4.Sp.NautyState

open Std Std.ExtHashMap
open Kraken.Stack (Owned)

/-! ## Existential and pure parts -/

theorem sep_ex {α : Sort _} {P : α → Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ (fun m' => ∃ x, P x m') ⋆ R) ↔ ∃ x, m =⋆ P x ⋆ R := by
  constructor
  · rintro ⟨a, b, hu, hd, ⟨x, hx⟩, hb⟩
    exact ⟨x, a, b, hu, hd, hx, hb⟩
  · rintro ⟨x, a, b, hu, hd, hx, hb⟩
    exact ⟨a, b, hu, hd, ⟨x, hx⟩, hb⟩

theorem sep_pure {p : Prop} {P R : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ (fun m' => p ∧ P m') ⋆ R) ↔ p ∧ (m =⋆ P ⋆ R) := by
  constructor
  · rintro ⟨a, b, hu, hd, ⟨hp, hx⟩, hb⟩
    exact ⟨hp, a, b, hu, hd, hx, hb⟩
  · rintro ⟨hp, a, b, hu, hd, hx, hb⟩
    exact ⟨a, b, hu, hd, ⟨hp, hx⟩, hb⟩

/-! ## Separating conjunction of a list -/

/-- `b` with value `v` at field `f`. -/
def setF {α : Type} [DecidableEq α] (b : α → Int) (f : α) (v : Int) : α → Int :=
  fun g => if g = f then v else b g

@[simp] theorem setF_self {α : Type} [DecidableEq α] (b : α → Int) (f : α) (v : Int) :
    setF b f v f = v := by simp [setF]

theorem setF_ne {α : Type} [DecidableEq α] (b : α → Int) {f g : α} (v : Int) (h : g ≠ f) :
    setF b f v g = b g := by simp [setF, h]

/-- `p₁ ⋆ (p₂ ⋆ (… ⋆ emp))`. -/
def sepList : List (Mem 64 → Prop) → Mem 64 → Prop
  | [] => emp
  | p :: ps => p ⋆ sepList ps

/-- A region of cells: the fields, in address order, with their widths and addresses. -/
structure Region (α : Type) [DecidableEq α] where
  all : List α
  width : α → Nat
  addr : α → BitVec 64
  nodup : all.Nodup
  complete : ∀ f, f ∈ all

namespace Region

variable {α : Type} [DecidableEq α] (R : Region α)

/-- The cells of the fields `l`, field `f` holding `b f`. -/
def cells (l : List α) (b : α → Int) : Mem 64 → Prop :=
  sepList (l.map fun f => cell (R.width f) (R.addr f) (b f))

/-- The region, field `f` holding `b f`. -/
def At (b : α → Int) : Mem 64 → Prop := R.cells R.all b

/-- The region's size in bytes. -/
def size : Nat := (R.all.map R.width).sum

theorem cells_congr {l : List α} {b b' : α → Int} (h : ∀ f ∈ l, b f = b' f) :
    R.cells l b = R.cells l b' := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [cells, List.map_cons, sepList] at ih ⊢
    rw [h g (List.mem_cons_self ..), ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]

theorem cells_focus {l : List α} (b : α → Int) {f : α} (hf : f ∈ l) (hl : l.Nodup) :
    R.cells l b = cell (R.width f) (R.addr f) (b f) ⋆ R.cells (l.erase f) b := by
  induction l with
  | nil => simp at hf
  | cons g l ih =>
    by_cases hg : g = f
    · subst hg
      simp [cells, sepList, List.erase_cons_head]
    · have hf' : f ∈ l := by
        rcases List.mem_cons.1 hf with h | h
        · exact absurd h.symm hg
        · exact h
      have he : (g :: l).erase f = g :: l.erase f := by
        rw [List.erase_cons_tail (by simpa using hg)]
      have ih' := ih hf' (List.nodup_cons.1 hl).2
      simp only [cells, List.map_cons, sepList] at ih' ⊢
      rw [he, List.map_cons, sepList, ih', sep_comm_l]

/-- The rest of the region once field `f` is split out. -/
def rest (b : α → Int) (f : α) : Mem 64 → Prop := R.cells (R.all.erase f) b

/-- Field `f` and a frame that does not depend on `b f`. -/
theorem focus (b : α → Int) (f : α) :
    R.At b = cell (R.width f) (R.addr f) (b f) ⋆ R.rest b f :=
  R.cells_focus b (R.complete f) R.nodup

/-- The frame of `focus` does not see field `f`. -/
theorem rest_update (b : α → Int) (f : α) (v : Int) :
    R.rest (setF b f v) f = R.rest b f :=
  R.cells_congr fun g hg => by
    have : g ≠ f := fun h => (List.Nodup.not_mem_erase R.nodup) (h ▸ hg)
    simp [setF, this]

/-- The bytes of field `f`, with a frame, for a load. -/
theorem load {b : α → Int} {F : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ R.At b ⋆ F) (f : α) :
    m =⋆ Eq ((Int.toBytes (R.width f) (b f)).At (R.addr f)) ⋆ (R.rest b f ⋆ F) := by
  rw [R.focus b f, sep_assoc] at h; exact h

/-- The value a load of field `f` reads. -/
theorem loadInt {b : α → Int} {F : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ R.At b ⋆ F) (f : α)
    (hw : R.width f ≤ 2 ^ 64) :
    m.loadInt (R.addr f) (R.width f) = some (Int.ofBytes (Int.toBytes (R.width f) (b f))) :=
  Mem.loadInt_sep _ _ _ _ m (R.load h f) (Int.toBytes_length _ _) hw

/-- Storing `v` into field `f`. -/
theorem store {b : α → Int} {F : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ R.At b ⋆ F) (f : α)
    (v : Int) : m.storeInt (R.addr f) (R.width f) v =⋆ R.At (setF b f v) ⋆ F := by
  have hs := Mem.storeInt_sep _ (R.width f) _ _ m ⟨R.load h f, Int.toBytes_length _ _⟩ v
  rw [R.focus (setF b f v) f, setF_self, R.rest_update, sep_assoc]
  exact hs

/-- Equal values on every field give the same region. -/
theorem At_congr {b b' : α → Int} (h : ∀ f, b f = b' f) : R.At b = R.At b' :=
  R.cells_congr fun f _ => h f

/-! ### Zeroed regions -/

/-- The fields `l` tile the bytes from `a` in order. -/
def tiles (l : List α) (a : BitVec 64) : Bool :=
  match l with
  | [] => true
  | f :: l => R.addr f == a && tiles l (a + BitVec.ofNat 64 (R.width f))

theorem cells_zeros : ∀ (l : List α) (a : BitVec 64), R.tiles l a = true →
    (l.map R.width).sum ≤ 2 ^ 64 → R.cells l (fun _ => 0) = Zeros (l.map R.width).sum a
  | [], a, _, _ => by
    funext m; simp [cells, sepList, Zeros, emp, List.At, eq_comm]
  | f :: l, a, ht, hs => by
    simp only [tiles, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    have ih := cells_zeros l _ ht.2 (by omega)
    simp only [cells, List.map_cons, sepList] at ih ⊢
    rw [ih, ht.1, cell, toBytes_zero, Zeros, Zeros, ← List.replicate_append_replicate,
      eqAt_append _ _ _ (by simp; omega), List.length_replicate]

/-- A zeroed region: when the fields tile `[a, a + R.size)`, its zero bytes are the region with
every field `0`. -/
theorem zeros {a : BitVec 64} (ht : R.tiles R.all a = true) (hs : R.size ≤ 2 ^ 64) :
    Zeros R.size a = R.At (fun _ => 0) :=
  (R.cells_zeros R.all a ht hs).symm

end Region

end Track4.Sp.NautyState
