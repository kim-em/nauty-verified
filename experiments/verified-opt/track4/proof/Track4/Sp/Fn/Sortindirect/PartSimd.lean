import Track4.Sp.Fn.Sortindirect.PartPiv

/-!
# `sortindirect`'s block swaps: several consecutive `int` cells as one wide access

`blk f i k` is the byte image of the `k` cells `f i, …, f (i + k - 1)` (4 bytes each). Inside
`CellsAt 4 p f N` these cells are one `Eq` points-to of `blk f i k` at `cellAddr 4 p i`
(`cells_focus`), so a 16-byte (`movdqu`/`movups`) or 8-byte (`movq`, `mov` of a 64-bit register)
access to them is a load or store of one byte list (`blk_load`, `blk_store`). Two such stores
of the swapped blocks give the array of `swapRun` (`ovl_swap`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortindirect.Part

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath Track4.Sp.Fn.Sortindirect
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC

/-- The bytes of the cells `f i, …, f (i + k - 1)`. -/
def blk (f : Nat → Int) (i : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => blk f i k ++ Int.toBytes 4 (f (i + k))

theorem blk_length (f : Nat → Int) (i : Nat) : ∀ k, (blk f i k).length = 4 * k
  | 0 => rfl
  | k + 1 => by rw [blk, List.length_append, blk_length f i k, Int.toBytes_length]; omega

theorem blk_congr {f g : Nat → Int} {i j : Nat} : ∀ {k : Nat}, (∀ t < k, f (i + t) = g (j + t)) →
    blk f i k = blk g j k
  | 0, _ => rfl
  | k + 1, h => by
    rw [blk, blk, blk_congr (fun t ht => h t (by omega)), h k (by omega)]

theorem cellAddr_add (p : BitVec 64) (i k : Nat) :
    cellAddr 4 (cellAddr 4 p i) k = cellAddr 4 p (i + k) := by
  unfold cellAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

/-- `n + k` cells split after `i`. -/
theorem cells_split (p : BitVec 64) (f : Nat → Int) (i : Nat) : ∀ k,
    CellsAt 4 p f (i + k) = CellsAt 4 p f i ⋆ CellsAt 4 (cellAddr 4 p i) (fun t => f (i + t)) k
  | 0 => by simp only [Nat.add_zero, CellsAt, sep_emp]
  | k + 1 => by
    rw [← Nat.add_assoc, CellsAt, cells_split p f i k, CellsAt, cellAddr_add, sep_assoc]

/-- The cells of a block are the points-to of its bytes. -/
theorem blk_cells (q : BitVec 64) (f : Nat → Int) (i : Nat) : ∀ k, 4 * k ≤ 2 ^ 64 →
    Eq ((blk f i k).At q) = CellsAt 4 q (fun t => f (i + t)) k
  | 0, _ => by
    funext m; simp only [blk, CellsAt, emp, List.At, List.mapIdx_nil]
    apply propext; constructor <;> intro h <;> exact h.symm
  | k + 1, hk => by
    rw [blk, Mem.At_append_sep _ _ _ (by rw [blk_length, Int.toBytes_length]; omega), blk_cells q f i k (by omega),
      CellsAt, blk_length]
    rfl

/-- The block `[i, i + k)` and a frame not depending on its values. -/
theorem cells_focus (p : BitVec 64) (f : Nat → Int) {N i k : Nat} (h : i + k ≤ N) (hk : 4 * k ≤ 2 ^ 64) :
    ∃ F, ∀ g : Nat → Int, (∀ t, t < i ∨ i + k ≤ t → g t = f t) →
      CellsAt 4 p g N = Eq ((blk g i k).At (cellAddr 4 p i)) ⋆ F := by
  refine ⟨CellsAt 4 p f i ⋆ CellsAt 4 (cellAddr 4 p (i + k)) (fun t => f (i + k + t)) (N - (i + k)),
    fun g hg => ?_⟩
  have e := cells_split p g (i + k) (N - (i + k))
  rw [show i + k + (N - (i + k)) = N by omega] at e
  rw [e, cells_split p g i k, blk_cells _ g i k hk,
    CellsAt.congr (n := i) (fun t ht => hg t (Or.inl ht)),
    CellsAt.congr (n := N - (i + k)) (fun t _ => hg _ (Or.inr (by omega)))]
  rw [sep_assoc, sep_comm_l]

theorem blk_load {m : Mem 64} {p : BitVec 64} {f : Nat → Int} {N : Nat} {R : Mem 64 → Prop}
    (h : m =⋆ CellsAt 4 p f N ⋆ R) {i k : Nat} (hik : i + k ≤ N) (hk : 4 * k ≤ 2 ^ 64) :
    ∃ F, m =⋆ Eq ((blk f i k).At (cellAddr 4 p i)) ⋆ F := by
  obtain ⟨F, hF⟩ := cells_focus p f hik hk
  rw [hF f (fun _ _ => rfl), sep_assoc] at h
  exact ⟨_, h⟩

/-- `f` with the block `[i, i + k)` replaced by `g 0, …, g (k - 1)`. -/
def ovl (f : Nat → Int) (i k : Nat) (g : Nat → Int) : Nat → Int :=
  fun t => if i ≤ t ∧ t < i + k then g (t - i) else f t

theorem blk_store {m : Mem 64} {p : BitVec 64} {f : Nat → Int} {N : Nat} {R : Mem 64 → Prop}
    (h : m =⋆ CellsAt 4 p f N ⋆ R) {i k : Nat} (hik : i + k ≤ N) (hk : 4 * k ≤ 2 ^ 64)
    (n : Nat) (hn : n = 4 * k) (v : Int) (g : Nat → Int) (j : Nat) (hv : Int.toBytes n v = blk g j k) :
    m.storeInt (cellAddr 4 p i) n v =⋆ CellsAt 4 p (ovl f i k (fun t => g (j + t))) N ⋆ R := by
  obtain ⟨F, hF⟩ := cells_focus p f hik hk
  have h' := h
  rw [hF f (fun _ _ => rfl), sep_assoc] at h'
  have hs := Mem.storeInt_sep _ n _ _ m ⟨h', by rw [blk_length]; omega⟩ v
  rw [hF _ (fun t ht => by unfold ovl; rw [if_neg (by omega)]), sep_assoc]
  rw [hv] at hs
  rwa [blk_congr (f := g) (g := ovl f i k (fun t => g (j + t))) (i := j) (j := i)
    (fun t ht => by unfold ovl; rw [if_pos (by omega)]; congr 1; omega)] at hs

/-- The two stores of a block swap. -/
theorem ovl_swap (x : Array Nat) (i j k : Nat) (hd : i + k ≤ j ∨ j + k ≤ i) (hi : i + k ≤ x.size)
    (hj : j + k ≤ x.size) :
    ovl (ovl (arrInt x) i k (fun t => arrInt x (j + t))) j k (fun t => arrInt x (i + t)) =
      arrInt (swapRun i j k x) := by
  funext t
  unfold ovl arrInt
  rw [swapRun_get i j k x hd hi hj t]
  by_cases h1 : j ≤ t ∧ t < j + k
  · rw [if_pos h1, if_neg (by omega), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : i ≤ t ∧ t < i + k
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg h1]

/-! The same inside the sort's frame. -/

theorem xblk_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {p : BitVec 64} {f : Nat → Int} {N : Nat} {Rest : Mem 64 → Prop}
    (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra (CellsAt 4 p f N ⋆ Rest)) {i k : Nat} (hik : i + k ≤ N)
    (hk : 4 * k ≤ 2 ^ 64) :
    ∃ F, m =⋆ Eq ((blk f i k).At (cellAddr 4 p i)) ⋆ F := by
  rw [fr_rest] at h
  exact blk_load h hik hk

theorem xblk_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {p : BitVec 64} {f : Nat → Int} {N : Nat} {Rest : Mem 64 → Prop}
    (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra (CellsAt 4 p f N ⋆ Rest)) {i k : Nat} (hik : i + k ≤ N)
    (hk : 4 * k ≤ 2 ^ 64) (n : Nat) (hn : n = 4 * k) (v : Int) (g : Nat → Int) (j : Nat)
    (hv : Int.toBytes n v = blk g j k) :
    m.storeInt (cellAddr 4 p i) n v =⋆
      SortFrame.Fr r vs l0 l1 l2 A L ra (CellsAt 4 p (ovl f i k (fun t => g (j + t))) N ⋆ Rest) := by
  rw [fr_rest] at h ⊢
  exact blk_store h hik hk n hn v g j hv

end Track4.Sp.Fn.Sortindirect.Part
