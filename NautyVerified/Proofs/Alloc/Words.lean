import NautyVerified.Proofs.Alloc.Zero
import NautyVerified.Proofs.Alloc.Keep
import NautyVerified.Proofs.Alloc.Slots

/-!
# Work arrays holding plain `int`s or `long`s up to their capacity

`IntsOk m c b` (`LongsOk m c b`): block `b` holds `c` `int`s (`long`s) from offset 0, each
some `Vint` (`Vlong`). A footprint external reads such an array as plain bytes. naugraph.c's
`workperm` and `bucket` are `IntsOk`, `workset` `LongsOk`, up to their capacities
(`IntsAt`, `LongsAt`): `DYNALLOC1` either keeps the block or moves it to a zero-filled one
(`IntsOk.zeros`), and every writer stores `int`s (`long`s) into a prefix and nothing else of
the block (`IntsOk.after`).
-/

namespace NautyVerified.Proofs.Alloc

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word

/-- Block `b` holds `c` `int`s from offset 0. -/
def IntsOk (m : mem) (c : Nat) (b : block) : Prop :=
  ∃ v : Nat → Lib.Integers.int, ArrayAt m .Mint32 b 0 (fun i => .Vint (v i)) c

/-- Block `b` holds `c` `long`s from offset 0. -/
def LongsOk (m : mem) (c : Nat) (b : block) : Prop :=
  ∃ v : Nat → Lib.Integers.int64, ArrayAt m .Mint64 b 0 (fun i => .Vlong (v i)) c

theorem IntsOk.unch {m m' : mem} {S : block → Prop} {c : Nat} {b : block} (h : IntsOk m c b)
    (hu : Unch m m' S) (hb : ¬ S b) : IntsOk m' c b :=
  let ⟨v, ha⟩ := h; ⟨v, ha.unch hu hb⟩

theorem LongsOk.unch {m m' : mem} {S : block → Prop} {c : Nat} {b : block} (h : LongsOk m c b)
    (hu : Unch m m' S) (hb : ¬ S b) : LongsOk m' c b :=
  let ⟨v, ha⟩ := h; ⟨v, ha.unch hu hb⟩

theorem IntsOk.zero (m : mem) (b : block) : IntsOk m 0 b :=
  ⟨fun _ => ir 0, ⟨Int.le_refl _, by decide, fun _ h => absurd h (by omega),
    fun _ h => absurd h (by omega)⟩⟩

theorem LongsOk.zero (m : mem) (b : block) : LongsOk m 0 b :=
  ⟨fun _ => lr 0, ⟨Int.le_refl _, by decide, fun _ h => absurd h (by omega),
    fun _ h => absurd h (by omega)⟩⟩

/-- A zero-filled block of `4 * c` bytes. -/
theorem IntsOk.zeros {m : mem} {c : Nat} {b : block} (hz : Zeros m b (4 * c))
    (hmal : Malloced m b (4 * c)) : IntsOk m c b :=
  ⟨fun _ => ir 0, Zeros.array hz (fun o h1 h2 => hmal.perm o (by omega) h2)
    (by have := hmal.small; omega) .Mint32 4 rfl rfl (.Vint (ir 0)) rfl c (Nat.le_refl _)⟩

/-- A zero-filled block of `8 * c` bytes. -/
theorem LongsOk.zeros {m : mem} {c : Nat} {b : block} (hz : Zeros m b (8 * c))
    (hmal : Malloced m b (8 * c)) : LongsOk m c b :=
  ⟨fun _ => lr 0, Zeros.array hz (fun o h1 h2 => hmal.perm o (by omega) h2)
    (by have := hmal.small; omega) .Mint64 8 rfl rfl (.Vlong (lr 0)) rfl c (Nat.le_refl _)⟩

/-- An array of `int`-valued entries. -/
theorem IntsOk.of_vals {m : mem} {c : Nat} {b : block} {w : Nat → val}
    (h : ArrayAt m .Mint32 b 0 w c) (hw : ∀ i < c, ∃ x, w i = .Vint x) : IntsOk m c b := by
  refine ⟨fun i => if hi : i < c then Classical.choose (hw i hi) else ir 0, h.congr fun i hi => ?_⟩
  simp only [dite_eq_left hi]
  exact Classical.choose_spec (hw i hi)

/-- An array of `long`-valued entries. -/
theorem LongsOk.of_vals {m : mem} {c : Nat} {b : block} {w : Nat → val}
    (h : ArrayAt m .Mint64 b 0 w c) (hw : ∀ i < c, ∃ x, w i = .Vlong x) : LongsOk m c b := by
  refine ⟨fun i => if hi : i < c then Classical.choose (hw i hi) else lr 0, h.congr fun i hi => ?_⟩
  simp only [dite_eq_left hi]
  exact Classical.choose_spec (hw i hi)

/-- The entries `off .. off + len - 1`. -/
theorem IntsOk.slice {m : mem} {c : Nat} {b : block} (h : IntsOk m c b) (off len : Nat)
    (hle : off + len ≤ c) :
    ∃ v : Nat → Lib.Integers.int, ArrayAt m .Mint32 b (4 * off) (fun i => .Vint (v i)) len := by
  obtain ⟨v, ha⟩ := h
  have hs := ha.slice off len hle
  simp only [Int.zero_add, show csize .Mint32 = 4 from rfl] at hs
  exact ⟨fun i => v (off + i), hs⟩

theorem LongsOk.slice {m : mem} {c : Nat} {b : block} (h : LongsOk m c b) (off len : Nat)
    (hle : off + len ≤ c) :
    ∃ v : Nat → Lib.Integers.int64, ArrayAt m .Mint64 b (8 * off) (fun i => .Vlong (v i)) len := by
  obtain ⟨v, ha⟩ := h
  have hs := ha.slice off len hle
  simp only [Int.zero_add, show csize .Mint64 = 8 from rfl] at hs
  exact ⟨fun i => v (off + i), hs⟩

/-- After a step that wrote `int`s into the entries `off .. off + len - 1` and nothing else of
the block: the array is again `IntsOk` up to its capacity. -/
theorem IntsOk.after {m m' : mem} {c : Nat} {b : block} (h : IntsOk m c b) (off len : Nat)
    {w : Nat → val} (ha : ArrayAt m' .Mint32 b (4 * off) w len)
    (hw : ∀ i < len, ∃ x, w i = .Vint x) (ho : Outside m m' b (4 * off) (4 * (off + len))) :
    IntsOk m' c b := by
  obtain ⟨v, hv⟩ := h
  have h' := hv.outside off len (vals' := w) (by simpa [show csize .Mint32 = 4 from rfl] using ha)
    (by simpa [show csize .Mint32 = 4 from rfl] using ho)
  refine IntsOk.of_vals h' fun i _ => ?_
  by_cases hi : off ≤ i ∧ i < off + len
  · simp only [ite_eq_left hi]; exact hw (i - off) (by omega)
  · simp only [ite_eq_right hi]; exact ⟨v i, rfl⟩

theorem LongsOk.after {m m' : mem} {c : Nat} {b : block} (h : LongsOk m c b) (off len : Nat)
    {w : Nat → val} (ha : ArrayAt m' .Mint64 b (8 * off) w len)
    (hw : ∀ i < len, ∃ x, w i = .Vlong x) (ho : Outside m m' b (8 * off) (8 * (off + len))) :
    LongsOk m' c b := by
  obtain ⟨v, hv⟩ := h
  have h' := hv.outside off len (vals' := w) (by simpa [show csize .Mint64 = 8 from rfl] using ha)
    (by simpa [show csize .Mint64 = 8 from rfl] using ho)
  refine LongsOk.of_vals h' fun i _ => ?_
  by_cases hi : off ≤ i ∧ i < off + len
  · simp only [ite_eq_left hi]; exact hw (i - off) (by omega)
  · simp only [ite_eq_right hi]; exact ⟨v i, rfl⟩

/-- A pair whose array holds `int`s up to its capacity. -/
def IntsAt (m : mem) (bp bs : block) : Prop := ∃ c b, DynAt m bp bs 4 c b ∧ IntsOk m c b

/-- A pair whose array holds `long`s up to its capacity. -/
def LongsAt (m : mem) (bp bs : block) : Prop := ∃ c b, DynAt m bp bs 8 c b ∧ LongsOk m c b

/-- An `IntsAt` pair's array, at any `DynAt` of the pair. -/
theorem IntsAt.at {m : mem} {bp bs : block} (h : IntsAt m bp bs) {c : Nat} {b : block}
    (d : DynAt m bp bs 4 c b) : IntsOk m c b := by
  obtain ⟨c0, b0, d0, h0⟩ := h
  have e := d.same_cap d0
  by_cases hc : 0 < c
  · rw [← d.same_block d0 hc, ← e]; exact h0
  · rw [show c = 0 by omega]; exact IntsOk.zero _ _

theorem LongsAt.at {m : mem} {bp bs : block} (h : LongsAt m bp bs) {c : Nat} {b : block}
    (d : DynAt m bp bs 8 c b) : LongsOk m c b := by
  obtain ⟨c0, b0, d0, h0⟩ := h
  have e := d.same_cap d0
  by_cases hc : 0 < c
  · rw [← d.same_block d0 hc, ← e]; exact h0
  · rw [show c = 0 by omega]; exact LongsOk.zero _ _

/-- A pair's array after a step that reallocated it to `b'` (the old block, or a new
zero-filled one) or left it alone. -/
theorem IntsOk.next {m m' : mem} {c c' : Nat} {b b' : block} (h : IntsOk m c b)
    (hr : (c' = c ∧ b' = b) ∨ (¬ Mem.valid_block m b' ∧ Zeros m' b' (4 * c')))
    (hmal : 0 < c' → Malloced m' b' (4 * c'))
    (hk : c' = c ∧ b' = b → IntsOk m c b → IntsOk m' c b) : IntsOk m' c' b' := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨-, hz⟩
  · exact hk ⟨rfl, rfl⟩ h
  · by_cases hc : 0 < c'
    · exact IntsOk.zeros hz (hmal hc)
    · rw [show c' = 0 by omega]; exact IntsOk.zero _ _

theorem LongsOk.next {m m' : mem} {c c' : Nat} {b b' : block} (h : LongsOk m c b)
    (hr : (c' = c ∧ b' = b) ∨ (¬ Mem.valid_block m b' ∧ Zeros m' b' (8 * c')))
    (hmal : 0 < c' → Malloced m' b' (8 * c'))
    (hk : c' = c ∧ b' = b → LongsOk m c b → LongsOk m' c b) : LongsOk m' c' b' := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨-, hz⟩
  · exact hk ⟨rfl, rfl⟩ h
  · by_cases hc : 0 < c'
    · exact LongsOk.zeros hz (hmal hc)
    · rw [show c' = 0 by omega]; exact LongsOk.zero _ _

/-- An `IntsAt` pair across a step that leaves the pair and its block in use alone. -/
theorem IntsAt.unch {m m' : mem} {S : block → Prop} {bp bs : block} (h : IntsAt m bp bs)
    (hu : Unch m m' S) (hp : ¬ S bp) (hs : ¬ S bs)
    (hk : ∀ c b, 0 < c → DynAt m bp bs 4 c b → ¬ S b) : IntsAt m' bp bs := by
  obtain ⟨c, b, d, hI⟩ := h
  refine ⟨c, b, d.keep hu hp hs fun hc => Keep.unch hu (hk c b hc d), ?_⟩
  by_cases hc : 0 < c
  · exact hI.unch hu (hk c b hc d)
  · rw [show c = 0 by omega]; exact IntsOk.zero _ _

theorem LongsAt.unch {m m' : mem} {S : block → Prop} {bp bs : block} (h : LongsAt m bp bs)
    (hu : Unch m m' S) (hp : ¬ S bp) (hs : ¬ S bs)
    (hk : ∀ c b, 0 < c → DynAt m bp bs 8 c b → ¬ S b) : LongsAt m' bp bs := by
  obtain ⟨c, b, d, hI⟩ := h
  refine ⟨c, b, d.keep hu hp hs fun hc => Keep.unch hu (hk c b hc d), ?_⟩
  by_cases hc : 0 < c
  · exact hI.unch hu (hk c b hc d)
  · rw [show c = 0 by omega]; exact LongsOk.zero _ _

/-- `IntsOk` moves to another block of a `DynAt` with the same capacity. -/
theorem IntsOk.reblock {m : mem} {c : Nat} {b b' : block} (h : IntsOk m c b)
    (e : 0 < c → b' = b) : IntsOk m c b' := by
  by_cases hc : 0 < c
  · rw [e hc]; exact h
  · rw [show c = 0 by omega]; exact IntsOk.zero _ _

theorem LongsOk.reblock {m : mem} {c : Nat} {b b' : block} (h : LongsOk m c b)
    (e : 0 < c → b' = b) : LongsOk m c b' := by
  by_cases hc : 0 < c
  · rw [e hc]; exact h
  · rw [show c = 0 by omega]; exact LongsOk.zero _ _

/-- `IntsOk` across a step that leaves the block alone when it is in use. -/
theorem IntsOk.unchPos {m m' : mem} {S : block → Prop} {c : Nat} {b : block} (h : IntsOk m c b)
    (hu : Unch m m' S) (hb : 0 < c → ¬ S b) : IntsOk m' c b := by
  by_cases hc : 0 < c
  · exact h.unch hu (hb hc)
  · rw [show c = 0 by omega]; exact IntsOk.zero _ _

theorem LongsOk.unchPos {m m' : mem} {S : block → Prop} {c : Nat} {b : block} (h : LongsOk m c b)
    (hu : Unch m m' S) (hb : 0 < c → ¬ S b) : LongsOk m' c b := by
  by_cases hc : 0 < c
  · exact h.unch hu (hb hc)
  · rw [show c = 0 by omega]; exact LongsOk.zero _ _

end NautyVerified.Proofs.Alloc
