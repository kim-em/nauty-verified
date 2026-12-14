import RcPrologue
import RcBlocksD
import RcLoopsB
import RcCall
import RcNorm

/-!
# Frames: what each phase of `refine_core` may write

`Frame X m m'`: `m'` agrees with `m` outside the addresses `X` and keeps every address of `m`
mapped. A store inside `X` is a frame (`Frame.store`); frames compose (`Frame.trans`). A load
outside `X` reads the same (`Frame.load`); a mapped load stays mapped (`Frame.mapped`).

`Lay` fixes the thirteen areas of a run: the struct's fields `[A, A + 84)` (not its padding), the scratch
`[A + 88, A + 416)`, the eleven model regions but the scratch (the graph, `lab`, `ptn`,
`*numcells`, `count`, `active`, `workset`, `bucket`, `workperm`, `posp`) and the return slot
`[RSP, RSP + 8)`. `Lay.Ok` says they are pairwise apart. `L.In S` is the union of the areas
with indices in `S`; a load in an area not in `S` misses it (`Lay.Ok.notIn`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false

/-- `m'` agrees with `m` outside `X` and keeps every address of `m`. -/
structure Frame (X : BitVec 64 → Prop) (m m' : DataMem) : Prop where
  out : ∀ a, ¬ X a → m'[a]? = m[a]?
  keep : ∀ a, a ∈ m → a ∈ m'

section
variable {X Y : BitVec 64 → Prop} {m m₁ m₂ m₃ m' : DataMem}

theorem Frame.refl (X : BitVec 64 → Prop) (m : DataMem) : Frame X m m := ⟨fun _ _ => rfl, fun _ h => h⟩

theorem Frame.trans (h1 : Frame X m₁ m₂) (h2 : Frame X m₂ m₃) : Frame X m₁ m₃ :=
  ⟨fun a ha => (h2.out a ha).trans (h1.out a ha), fun a h => h2.keep a (h1.keep a h)⟩

theorem Frame.mono (h : Frame X m m') (hXY : ∀ a, X a → Y a) : Frame Y m m' :=
  ⟨fun a ha => h.out a fun hx => ha (hXY a hx), h.keep⟩

theorem mem_iff_load1 (m : DataMem) (a : BitVec 64) : a ∈ m ↔ (Mem.loadInt m a 1).isSome := by
  rw [mapped_iff]
  constructor
  · intro h j hj
    rw [show j = 0 by omega]; simpa using h
  · intro h; simpa using h 0 (by decide)

/-- A store inside `X`, after a frame. -/
theorem Frame.store (h : Frame X m m') (a : BitVec 64) (k : Nat) (v : Int) (hk : k ≤ 2 ^ 64)
    (hX : ∀ j < k, X (a + BitVec.ofNat 64 j)) : Frame X m (Mem.storeInt m' a k v) := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rw [getElem?_storeInt _ _ _ _ _ hk, if_neg, h.out b hb]
    intro hlt
    apply hb
    have := hX _ hlt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show a + (b - a) = b by bv_omega] at this
  · rw [mem_iff_load1] at hb ⊢
    exact mapped_store ((mem_iff_load1 _ _).mp (h.keep b ((mem_iff_load1 _ _).mpr hb))) _ _ _

theorem Frame.store' (a : BitVec 64) (k : Nat) (v : Int) (hk : k ≤ 2 ^ 64)
    (hX : ∀ j < k, X (a + BitVec.ofNat 64 j)) : Frame X m (Mem.storeInt m a k v) :=
  (Frame.refl X m).store a k v hk hX

theorem Frame.load (h : Frame X m m') {a : BitVec 64} {n : Nat} (hX : ∀ j < n, ¬ X (a + BitVec.ofNat 64 j)) :
    Mem.loadInt m' a n = Mem.loadInt m a n :=
  loadInt_congr _ _ _ _ fun j hj => h.out _ (hX j hj)

theorem Frame.mapped (h : Frame X m m') {a : BitVec 64} {n : Nat} (hm : (Mem.loadInt m a n).isSome) :
    (Mem.loadInt m' a n).isSome := by
  rw [mapped_iff] at hm ⊢
  exact fun j hj => h.keep _ (hm j hj)

end

/-! ## The areas -/

/-- The bases of a run's areas, and `m`, `n`. -/
structure Lay where
  A : BitVec 64
  G : BitVec 64
  LAB : BitVec 64
  PT : BitVec 64
  NC : BitVec 64
  CNT : BitVec 64
  ACT : BitVec 64
  WS : BitVec 64
  BK : BitVec 64
  WP : BitVec 64
  RSP : BitVec 64
  m : Nat
  n : Nat

/-- `posp = bucket + (n + 2)`. -/
def Lay.PP (L : Lay) : BitVec 64 := L.BK + BitVec.ofNat 64 (4 * (L.n + 2))

/-- The areas (base, length): 0 the struct's fields, 1 the scratch, 2 the graph, 3 `lab`,
    4 `ptn`, 5 `*numcells`, 6 `count`, 7 `active`, 8 `workset`, 9 `bucket`, 10 `workperm`,
    11 `posp`, 12 the return slot. -/
def Lay.areas (L : Lay) : List (BitVec 64 × Nat) :=
  [(L.A, 84), (L.A + 88#64, 328), (L.G, 8 * L.m * L.n), (L.LAB, 4 * L.n), (L.PT, 4 * L.n), (L.NC, 4),
   (L.CNT, 4 * L.n), (L.ACT, 8 * L.m), (L.WS, 8 * L.m), (L.BK, 4 * (L.n + 2)), (L.WP, 4 * L.n),
   (L.PP, 4 * L.n), (L.RSP, 8)]

/-- Area `i` (empty past 12). -/
def Lay.area (L : Lay) (i : Nat) : BitVec 64 × Nat := L.areas.getD i (0, 0)

/-- Two areas share no address. -/
def Sep (x y : BitVec 64 × Nat) : Prop := ∀ a, Inside x.1 x.2 a → ¬ Inside y.1 y.2 a

/-- The union of the areas with indices in `S`. -/
def Lay.In (L : Lay) (S : List Nat) (a : BitVec 64) : Prop := ∃ i ∈ S, Inside (L.area i).1 (L.area i).2 a

structure Lay.Ok (L : Lay) : Prop where
  sep : L.areas.Pairwise Sep
  n_pos : 0 < L.n
  n_lt : L.n < 2 ^ 30
  n_le : L.n ≤ 64 * L.m
  m_lt : 64 * L.m < 2 ^ 31

theorem inside_ofNat (b : BitVec 64) (len t : Nat) (ht : t < len) (hl : len ≤ 2 ^ 64) :
    Inside b len (b + BitVec.ofNat 64 t) := by
  simp only [Inside]
  rw [show b + BitVec.ofNat 64 t - b = BitVec.ofNat 64 t by bv_omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact ht

theorem add_ofNat_ofNat (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable {L : Lay} (h : L.Ok)
include h

theorem Lay.Ok.m_lt' : L.m < 2 ^ 25 := by have := h.m_lt; omega

theorem Lay.Ok.mn_lt : 8 * L.m * L.n < 2 ^ 63 := by
  have := h.m_lt'; have := h.n_lt
  calc 8 * L.m * L.n ≤ 8 * 2 ^ 25 * 2 ^ 30 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ < 2 ^ 63 := by decide

theorem Lay.Ok.len_lt (i : Nat) : (L.area i).2 < 2 ^ 63 := by
  have := h.mn_lt; have := h.n_lt; have := h.m_lt
  unfold Lay.area Lay.areas
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|i <;> simp <;> omega

/-- A byte of area `i ∈ S` is in `L.In S`. -/
theorem Lay.Ok.inA {S : List Nat} {i : Nat} (hi : i ∈ S) {b : BitVec 64} (hb : (L.area i).1 = b) {t : Nat}
    (ht : t < (L.area i).2) : L.In S (b + BitVec.ofNat 64 t) :=
  ⟨i, hi, by rw [hb]; exact inside_ofNat _ _ _ ht (by have := h.len_lt i; omega)⟩

/-- Areas `i ≠ j` are apart. -/
theorem Lay.Ok.sep' {i j : Nat} (hij : i ≠ j) : Sep (L.area i) (L.area j) := by
  intro a hi hj
  have hlen : L.areas.length = 13 := rfl
  by_cases hi' : i < 13
  · by_cases hj' : j < 13
    · have pw := List.pairwise_iff_getElem.mp h.sep
      have ei : L.area i = L.areas[i] := by
        unfold Lay.area; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have ej : L.area j = L.areas[j] := by
        unfold Lay.area; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [ei] at hi; rw [ej] at hj
      rcases Nat.lt_or_gt_of_ne hij with hl | hl
      · exact pw i j (by omega) (by omega) hl a hi hj
      · exact pw j i (by omega) (by omega) hl a hj hi
    · have : L.area j = (0, 0) := by unfold Lay.area; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this] at hj; simp [Inside] at hj
  · have : L.area i = (0, 0) := by unfold Lay.area; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this] at hi; simp [Inside] at hi

/-- A byte of area `j ∉ S` is not in `L.In S`. -/
theorem Lay.Ok.notIn {S : List Nat} {j : Nat} (hj : j ∉ S) {a : BitVec 64}
    (ha : Inside (L.area j).1 (L.area j).2 a) : ¬ L.In S a := by
  rintro ⟨i, hi, hin⟩
  exact h.sep' (show i ≠ j by rintro rfl; exact hj hi) a hin ha

/-- A load inside area `j ∉ S` misses a frame of `L.In S`. -/
theorem Lay.Ok.load {S : List Nat} {j : Nat} (hj : j ∉ S) {m m' : DataMem} (hf : Frame (L.In S) m m')
    {b : BitVec 64} (hb : (L.area j).1 = b) {o w : Nat} (hw : o + w ≤ (L.area j).2) :
    Mem.loadInt m' (b + BitVec.ofNat 64 o) w = Mem.loadInt m (b + BitVec.ofNat 64 o) w :=
  hf.load fun t ht => h.notIn hj (by
    rw [add_ofNat_ofNat, ← hb]
    exact inside_ofNat _ _ _ (by omega) (by have := h.len_lt j; omega))

end

/-! ## The areas, one by one -/

@[simp] theorem Lay.area0 (L : Lay) : L.area 0 = (L.A, 84) := rfl
@[simp] theorem Lay.area1 (L : Lay) : L.area 1 = (L.A + 88#64, 328) := rfl
@[simp] theorem Lay.area2 (L : Lay) : L.area 2 = (L.G, 8 * L.m * L.n) := rfl
@[simp] theorem Lay.area3 (L : Lay) : L.area 3 = (L.LAB, 4 * L.n) := rfl
@[simp] theorem Lay.area4 (L : Lay) : L.area 4 = (L.PT, 4 * L.n) := rfl
@[simp] theorem Lay.area5 (L : Lay) : L.area 5 = (L.NC, 4) := rfl
@[simp] theorem Lay.area6 (L : Lay) : L.area 6 = (L.CNT, 4 * L.n) := rfl
@[simp] theorem Lay.area7 (L : Lay) : L.area 7 = (L.ACT, 8 * L.m) := rfl
@[simp] theorem Lay.area8 (L : Lay) : L.area 8 = (L.WS, 8 * L.m) := rfl
@[simp] theorem Lay.area9 (L : Lay) : L.area 9 = (L.BK, 4 * (L.n + 2)) := rfl
@[simp] theorem Lay.area10 (L : Lay) : L.area 10 = (L.WP, 4 * L.n) := rfl
@[simp] theorem Lay.area11 (L : Lay) : L.area 11 = (L.PP, 4 * L.n) := rfl
@[simp] theorem Lay.area12 (L : Lay) : L.area 12 = (L.RSP, 8) := rfl

section
variable {L : Lay} (h : L.Ok)
include h

/-- A byte of the struct at offset `o + j` with `88 ≤ o + j < 416` is in the scratch. -/
theorem Lay.Ok.inScr {S : List Nat} (hS : 1 ∈ S) (o j : Nat) (h1 : 88 ≤ o) (h2 : o + j < 416) :
    L.In S (L.A + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have := h.inA hS (b := L.A + 88#64) rfl (t := o - 88 + j) (by simp; omega)
  rwa [show L.A + 88#64 + BitVec.ofNat 64 (o - 88 + j) = L.A + BitVec.ofNat 64 o + BitVec.ofNat 64 j by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega] at this

/-- A byte of `bucket .. bucket + 4(2n+2)` (`bucket` then `posp`). -/
theorem Lay.Ok.inBK {S : List Nat} (h9 : 9 ∈ S) (h11 : 11 ∈ S) (t : Nat) (ht : t < 8 * (L.n + 1)) :
    L.In S (L.BK + BitVec.ofNat 64 t) := by
  by_cases hlt : t < 4 * (L.n + 2)
  · exact h.inA h9 rfl (by simpa using hlt)
  · have := h.inA h11 (b := L.PP) rfl (t := t - 4 * (L.n + 2)) (by simp; omega)
    rwa [Lay.PP, add_ofNat_ofNat, show 4 * (L.n + 2) + (t - 4 * (L.n + 2)) = t by omega] at this

end

end NautyVerified.Hybrid.RcAsm
