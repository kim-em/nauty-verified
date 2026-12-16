import Track4.Lib.Cells
import Track4.Sp.Fn.Nextelement
import Kraken.ToBytes
import Track4.Contract
import Track4.Shared.Lib.Nauty

/-!
# Representation lemmas for the nauty function contracts

nauty's data in memory, in `CellsAt` form (`Track4/Lib/Cells.lean`):

* an `int` array holding the `Array Nat` `o` (`n` entries): `CellsAt 4 a (arrInt o) n`;
* a set of `M` setwords `ws : Nat → BitVec 64`: `CellsAt 8 a (words ws) M`, which is
  `nextelement`'s `WordsAt a ws M` (`wordsAt_eq`);
* a graph of `n` rows of `M` setwords, `gw : Nat → BitVec 64` with row `v` the words
  `gw (M * v + w)`: `CellsAt 8 g (words gw) (M * n)`; `CellsAt.row` splits out row `v`;
* a table in `.rodata` (nauty's `bit[]`), read from Kraken's read-only memory: `RomCells`
  (with `Absent`: data memory holds none of its bytes, so loads fall through to `rom`).

Then the loads and stores (`CellsAt.load`, `CellsAt.store`, `ofInt_ofBytes_toBytes` for the value
read back), the address arithmetic of indexed operands, and the status-flag conditions of `cmp`
followed by a signed or unsigned `jcc` (`cond_*`, with `gen_status` for a `cmp` with a memory
operand). Calls: `call_step1` and `call_proc`; `eventually_rom` (no instruction writes `rom`),
which a caller needs since callee contracts do not mention `rom`; `load_rom` and `use_load_rom`
for loads from `.rodata`.
-/

namespace Track4.Sp

open Kraken.X64
open Kraken.Stack (Owned)
open Std.ExtHashMap

/-! ## Arrays and sets -/

/-- An `Array Nat` as the values of an `int` array. -/
def arrInt (o : Array Nat) : Nat → Int := fun i => (o[i]! : Int)

/-- Setwords as the values of `CellsAt 8`. -/
def words (ws : Nat → BitVec 64) : Nat → Int := fun i => (ws i).toInt

theorem wordsAt_eq (a : BitVec 64) (ws : Nat → BitVec 64) :
    ∀ n, Fn.WordsAt a ws n = CellsAt 8 a (words ws) n
  | 0 => rfl
  | n + 1 => by rw [Fn.WordsAt, CellsAt, wordsAt_eq a ws n]; rfl

/-! ## Splitting arrays -/

theorem cellAddr_add (k : Nat) (a : BitVec 64) (i j : Nat) :
    cellAddr k (cellAddr k a i) j = cellAddr k a (i + j) := by
  simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

/-- `i + j` cells are the first `i` and the next `j`. -/
theorem CellsAt.append (k : Nat) (a : BitVec 64) (vs : Nat → Int) (i : Nat) :
    ∀ j, CellsAt k a vs (i + j) =
      CellsAt k a vs i ⋆ CellsAt k (cellAddr k a i) (fun x => vs (i + x)) j
  | 0 => by rw [Nat.add_zero, CellsAt, sep_emp]
  | j + 1 => by
    rw [← Nat.add_assoc, CellsAt, CellsAt.append k a vs i j, CellsAt, cellAddr_add, sep_assoc]

/-- Row `v` of a graph of `n` rows of `M` words, with a frame. -/
theorem CellsAt.row (a : BitVec 64) (vs : Nat → Int) {M n v : Nat} (hv : v < n) :
    ∃ F, CellsAt 8 a vs (M * n) =
      CellsAt 8 (cellAddr 8 a (M * v)) (fun x => vs (M * v + x)) M ⋆ F := by
  have h : M * n = M * v + (M + M * (n - v - 1)) := by
    have e : n = v + (1 + (n - v - 1)) := by omega
    rw [congrArg (M * ·) e, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  refine ⟨CellsAt 8 a vs (M * v) ⋆ CellsAt 8 (cellAddr 8 (cellAddr 8 a (M * v)) M)
    (fun x => vs (M * v + (M + x))) (M * (n - v - 1)), ?_⟩
  rw [h, CellsAt.append, CellsAt.append 8 (cellAddr 8 a (M * v)) _ M, sep_comm_l]

/-! ## Loads and stores -/

/-- A cell of an array in memory, with a frame. -/
theorem CellsAt.load {m : Mem 64} {k : Nat} {a : BitVec 64} {vs : Nat → Int} {n i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt k a vs n ⋆ R) (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes k (vs i)).At (cellAddr k a i)) ⋆ F := by
  obtain ⟨F, hF⟩ := CellsAt.extract (k := k) (a := a) (vs := vs) hi
  rw [hF, sep_assoc] at h
  exact ⟨_, h⟩

/-- Storing into a cell of an array in memory. -/
theorem CellsAt.store {m : Mem 64} {k : Nat} {a : BitVec 64} {vs : Nat → Int} {n i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt k a vs n ⋆ R) (hi : i < n) (v : Int) :
    m.storeInt (cellAddr k a i) k v =⋆ CellsAt k a (upd vs i v) n ⋆ R := by
  obtain ⟨F, hF⟩ := CellsAt.focus k a vs n i hi
  have h' : m =⋆ Eq ((Int.toBytes k (vs i)).At (cellAddr k a i)) ⋆ (F ⋆ R) := by
    have := hF (vs i); rw [upd_self] at this; rw [this, sep_assoc] at h; exact h
  have hs := Mem.storeInt_sep _ k _ _ m ⟨h', Int.toBytes_length _ _⟩ v
  rw [hF v, sep_assoc]
  exact hs

/-- A cell of an array behind the return address and stack reservation of `SysV.Call`. -/
theorem CellsAt.load₃ {m : Mem 64} {k : Nat} {a : BitVec 64} {vs : Nat → Int} {n i : Nat}
    {A B R : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ (CellsAt k a vs n ⋆ R))) (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes k (vs i)).At (cellAddr k a i)) ⋆ F := by
  rw [sep_comm_l B, sep_comm_l A] at h
  exact CellsAt.load h hi

/-! ## Values -/

theorem ofInt_ofBytes_toBytes (w k : Nat) (h : w = 8 * k) (v : Int) :
    BitVec.ofInt w (Int.ofBytes (Int.toBytes k v)) = BitVec.ofInt w v := by
  rw [ofBytes_toBytes, Int.take, ← h]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt]
  exact_mod_cast Int.emod_bmod v (2 ^ w)

theorem toInt_ofNat32 {x : Nat} (h : x < 2^31) : (BitVec.ofNat 32 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

theorem toInt_ofNat64 {x : Nat} (h : x < 2^63) : (BitVec.ofNat 64 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

@[simp] theorem setWidth_setWidth32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

theorem one_add_ofNat32 (x : Nat) : 1#32 + BitVec.ofNat 32 x = BitVec.ofNat 32 (x + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega

theorem one_add_ofNat64 (x : Nat) : 1#64 + BitVec.ofNat 64 x = BitVec.ofNat 64 (x + 1) := by
  rw [BitVec.add_comm, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem ofNat64_add_one (x : Nat) : BitVec.ofNat 64 x + 1#64 = BitVec.ofNat 64 (x + 1) := by
  rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem ofNat32_add_one (x : Nat) : BitVec.ofNat 32 x + 1#32 = BitVec.ofNat 32 (x + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega

theorem ofNat32_sub_one (x : Nat) (h : 0 < x) :
    BitVec.ofNat 32 x - 1#32 = BitVec.ofNat 32 (x - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; try omega

/-- The address of an indexed operand `base + idx * k`, for a small index. -/
theorem idx_addrK (k j : Nat) (hj : j < 2^63) :
    BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * (k : Int)) = BitVec.ofNat 64 (k * j) := by
  rw [toInt_ofNat64 hj, show (j : Int) * k = ((k * j : Nat) : Int) by push_cast; exact Int.mul_comm _ _]
  exact BitVec.ofInt_natCast _ _

/-- `base + (c + 1) * 4 - 4`, cell `c` of an `int` array. -/
theorem addr_succ_m4 (p : BitVec 64) (c : Nat) (hc : c + 1 < 2^61) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 ((c + 1) % 18446744073709551616)).toInt * 4) +
      18446744073709551612#64 = cellAddr 4 p c := by
  rw [Nat.mod_eq_of_lt (by omega), show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    idx_addrK 4 (c + 1) (by omega), cellAddr, BitVec.add_assoc]
  have h1 : (18446744073709551612#64) = -(4#64) := by rfl
  have h2 : BitVec.ofNat 64 (4 * (c + 1)) = BitVec.ofNat 64 (4 * c) + 4#64 := by
    rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
  rw [h1, h2, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

/-- `base + c * 4`, cell `c` of an `int` array. -/
theorem addr_4 (p : BitVec 64) (c : Nat) (hc : c < 2^61) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * 4) = cellAddr 4 p c := by
  rw [show ((4 : Int)) = ((4 : Nat) : Int) from rfl, idx_addrK 4 c (by omega), cellAddr]

theorem signExtend_ofNat32' {j : Nat} (hj : j < 2^31) :
    (BitVec.ofNat 32 j).signExtend 64 = BitVec.ofNat 64 j := Fn.signExtend_ofNat32 hj

theorem toInt_ofInt32_nat {y : Nat} (h : y < 2^31) : (BitVec.ofInt 32 (y : Int)).toInt = y := by
  rw [BitVec.ofInt_natCast, toInt_ofNat32 h]

theorem toInt_ofInt64_nat {y : Nat} (h : y < 2^63) : (BitVec.ofInt 64 (y : Int)).toInt = y := by
  rw [BitVec.ofInt_natCast, toInt_ofNat64 h]

/-! ## Stepping past a memory-operand `cmp`

After `kstep` executes a `cmp` (or `test`) with a memory operand, the status flags are an explicit
record whose fields mention the loaded bytes; `kstep`ping the following `jcc` on that state can
time out. `gen_status` replaces the flags by a variable `st` with an equation, so `kstep` sees
`st.sf`, `st.zf`, … and the condition is computed from the equation separately. Use it after
`simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]`:
`refine gen_status _ _ fun st hst => ?_; simp only at hst ⊢`. -/

theorem gen_status {q : Program} [Kraken.WellFormedLayout q] {P : MachineState → Prop}
    (d : MachineData) (pc : Int64)
    (h : ∀ st : StatusFlags, d.status = st →
      Eventually (step1 q.toExecutable) P ⟨{ d with status := st }, pc⟩) :
    Eventually (step1 q.toExecutable) P ⟨d, pc⟩ := h _ rfl

/-! ## Status flags after `cmp`

After `cmp b, a` (Kraken: `cmp a b`, flags of `a - b`), the condition of a following `jcc`,
as `kstep` leaves it, decides the corresponding comparison of `a` and `b`. -/

theorem sub_toInt32 (a b : BitVec 32) :
    (a - b).toInt = a.toInt - b.toInt ∧ -2^(31) ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < 2^(31) ∨
    (a - b).toInt = a.toInt - b.toInt - 2^32 ∧ 2^(31) ≤ a.toInt - b.toInt ∨
    (a - b).toInt = a.toInt - b.toInt + 2^32 ∧ a.toInt - b.toInt < -2^(31) := by
  have h1 : (a - b).toInt = (a.toInt - b.toInt).bmod (2 ^ 32) := BitVec.toInt_sub
  have ha := @BitVec.toInt_lt 32 a; have ha' := @BitVec.le_toInt 32 a
  have hb := @BitVec.toInt_lt 32 b; have hb' := @BitVec.le_toInt 32 b
  rw [h1, Int.bmod_def]
  split <;> omega

theorem zero_iff32 (v : BitVec 32) : (v == BitVec.zero 32) = decide (v.toInt = 0) := by
  by_cases h : v = 0#32
  · subst h; rfl
  · have : v.toInt ≠ 0 := fun h' => h (BitVec.toInt_inj.1 (by simpa using h'))
    simp only [this, decide_false]
    simpa [BitVec.zero] using h

/-- `cmp b, a; jle`: `a ≤ b` signed. -/
theorem cond_le32 (a b : BitVec 32) :
    (((a - b).msb != ((a - b).toInt != a.toInt - b.toInt)) || (a - b) == BitVec.zero 32) =
      decide (a.toInt ≤ b.toInt) := by
  have h2 := @BitVec.msb_eq_toInt 32 (a - b)
  have ha := @BitVec.toInt_lt 32 a; have ha' := @BitVec.le_toInt 32 a
  have hb := @BitVec.toInt_lt 32 b; have hb' := @BitVec.le_toInt 32 b
  have hs := sub_toInt32 a b
  rw [zero_iff32, h2]
  generalize (a - b).toInt = d at *
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  by_cases hh : x ≤ y <;> by_cases hd : d < 0 <;> by_cases hd0 : d = 0 <;>
    by_cases ho : d = x - y <;> simp [hh, hd, hd0, ho] <;> omega

/-- `cmp b, a; jl`: `a < b` signed. -/
theorem cond_l32 (a b : BitVec 32) :
    ((a - b).msb != ((a - b).toInt != a.toInt - b.toInt)) = decide (a.toInt < b.toInt) := by
  have h2 := @BitVec.msb_eq_toInt 32 (a - b)
  have ha := @BitVec.toInt_lt 32 a; have ha' := @BitVec.le_toInt 32 a
  have hb := @BitVec.toInt_lt 32 b; have hb' := @BitVec.le_toInt 32 b
  have hs := sub_toInt32 a b
  rw [h2]
  generalize (a - b).toInt = d at *
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  by_cases hh : x < y <;> by_cases hd : d < 0 <;> by_cases ho : d = x - y <;>
    simp [hh, hd, ho] <;> omega

/-- `cmp b, a; jge`: `b ≤ a` signed. -/
theorem cond_ge32 (a b : BitVec 32) :
    ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt)) = decide (b.toInt ≤ a.toInt) := by
  have h := cond_l32 a b
  revert h
  cases (a - b).msb <;> cases ((a - b).toInt != a.toInt - b.toInt) <;>
    by_cases hh : b.toInt ≤ a.toInt <;> simp [hh] <;> omega

/-- `cmp b, a; jg`: `b < a` signed. -/
theorem cond_g32 (a b : BitVec 32) :
    (!((a - b) == BitVec.zero 32) && ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt))) =
      decide (b.toInt < a.toInt) := by
  have h := cond_le32 a b
  revert h
  cases (a - b).msb <;> cases ((a - b).toInt != a.toInt - b.toInt) <;>
    cases ((a - b) == BitVec.zero 32) <;> by_cases hh : b.toInt < a.toInt <;> simp [hh] <;> omega

/-- The carry of `cmp b, a`: `a < b` unsigned. -/
theorem cond_b32 (a b : BitVec 32) :
    (((a - b).toNat : Int) != (a.toNat : Int) - (b.toNat : Int)) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_sub]
  by_cases hh : a.toNat < b.toNat <;> simp [hh] <;> omega

/-- `cmp b, a; je`: `a = b`. -/
theorem cond_z32 (a b : BitVec 32) : ((a - b) == BitVec.zero 32) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [BitVec.zero]
  · have : a - b ≠ 0#32 := fun h' => h (by bv_omega)
    simp only [h, decide_false]
    simpa [BitVec.zero] using this
theorem sub_toInt64 (a b : BitVec 64) :
    (a - b).toInt = a.toInt - b.toInt ∧ -2^(63) ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < 2^(63) ∨
    (a - b).toInt = a.toInt - b.toInt - 2^64 ∧ 2^(63) ≤ a.toInt - b.toInt ∨
    (a - b).toInt = a.toInt - b.toInt + 2^64 ∧ a.toInt - b.toInt < -2^(63) := by
  have h1 : (a - b).toInt = (a.toInt - b.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  have ha := @BitVec.toInt_lt 64 a; have ha' := @BitVec.le_toInt 64 a
  have hb := @BitVec.toInt_lt 64 b; have hb' := @BitVec.le_toInt 64 b
  rw [h1, Int.bmod_def]
  split <;> omega

theorem zero_iff64 (v : BitVec 64) : (v == BitVec.zero 64) = decide (v.toInt = 0) := by
  by_cases h : v = 0#64
  · subst h; rfl
  · have : v.toInt ≠ 0 := fun h' => h (BitVec.toInt_inj.1 (by simpa using h'))
    simp only [this, decide_false]
    simpa [BitVec.zero] using h

/-- `cmp b, a; jle`: `a ≤ b` signed. -/
theorem cond_le64 (a b : BitVec 64) :
    (((a - b).msb != ((a - b).toInt != a.toInt - b.toInt)) || (a - b) == BitVec.zero 64) =
      decide (a.toInt ≤ b.toInt) := by
  have h2 := @BitVec.msb_eq_toInt 64 (a - b)
  have ha := @BitVec.toInt_lt 64 a; have ha' := @BitVec.le_toInt 64 a
  have hb := @BitVec.toInt_lt 64 b; have hb' := @BitVec.le_toInt 64 b
  have hs := sub_toInt64 a b
  rw [zero_iff64, h2]
  generalize (a - b).toInt = d at *
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  by_cases hh : x ≤ y <;> by_cases hd : d < 0 <;> by_cases hd0 : d = 0 <;>
    by_cases ho : d = x - y <;> simp [hh, hd, hd0, ho] <;> omega

/-- `cmp b, a; jl`: `a < b` signed. -/
theorem cond_l64 (a b : BitVec 64) :
    ((a - b).msb != ((a - b).toInt != a.toInt - b.toInt)) = decide (a.toInt < b.toInt) := by
  have h2 := @BitVec.msb_eq_toInt 64 (a - b)
  have ha := @BitVec.toInt_lt 64 a; have ha' := @BitVec.le_toInt 64 a
  have hb := @BitVec.toInt_lt 64 b; have hb' := @BitVec.le_toInt 64 b
  have hs := sub_toInt64 a b
  rw [h2]
  generalize (a - b).toInt = d at *
  generalize a.toInt = x at *
  generalize b.toInt = y at *
  by_cases hh : x < y <;> by_cases hd : d < 0 <;> by_cases ho : d = x - y <;>
    simp [hh, hd, ho] <;> omega

/-- `cmp b, a; jge`: `b ≤ a` signed. -/
theorem cond_ge64 (a b : BitVec 64) :
    ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt)) = decide (b.toInt ≤ a.toInt) := by
  have h := cond_l64 a b
  revert h
  cases (a - b).msb <;> cases ((a - b).toInt != a.toInt - b.toInt) <;>
    by_cases hh : b.toInt ≤ a.toInt <;> simp [hh] <;> omega

/-- `cmp b, a; jg`: `b < a` signed. -/
theorem cond_g64 (a b : BitVec 64) :
    (!((a - b) == BitVec.zero 64) && ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt))) =
      decide (b.toInt < a.toInt) := by
  have h := cond_le64 a b
  revert h
  cases (a - b).msb <;> cases ((a - b).toInt != a.toInt - b.toInt) <;>
    cases ((a - b) == BitVec.zero 64) <;> by_cases hh : b.toInt < a.toInt <;> simp [hh] <;> omega

/-- The carry of `cmp b, a`: `a < b` unsigned. -/
theorem cond_b64 (a b : BitVec 64) :
    (((a - b).toNat : Int) != (a.toNat : Int) - (b.toNat : Int)) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_sub]
  by_cases hh : a.toNat < b.toNat <;> simp [hh] <;> omega

/-- `cmp b, a; je`: `a = b`. -/
theorem cond_z64 (a b : BitVec 64) : ((a - b) == BitVec.zero 64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [BitVec.zero]
  · have : a - b ≠ 0#64 := fun h' => h (by bv_omega)
    simp only [h, decide_false]
    simpa [BitVec.zero] using this

/-! ## Calls

A chunk proof cannot step through a `call` to another chunk: the callee's code is not in the
chunk's program. The pattern for a call at chunk index `k` of chunk `NNN`:

1. prove, on the chunk, the segment up to and including the `call` instruction (which pushes the
   return address `chunk.addrOf (k + 1)` and jumps), ending in `.done` at the callee's entry with
   the facts `Q` the callee's precondition and the rest of the caller need;
2. transfer the segment to the sparse program with `chunkNNN_eventually`;
3. relate the call target (`chunk.addrOf (k + 1) + d` for `call (.rel (.int64 d))`, as `kstep`
   leaves it) to the callee's entry (e.g. `sparseProg.toExecutable.addrOf 4830` for
   `nextelement`), via `chunkNNN_addrOf` and the concrete addresses `chunkNNN_start`;
4. apply `call_step1` (callee proved in Kraken) or `call_proc` (callee a `ProcSpec`), whose
   continuation starts at the return address, again a chunk proof transferred with
   `chunkNNN_eventually` and `chunkNNN_addrOf (k + 1)`. -/

/-- **A call, in Kraken.** The caller's segment reaches the callee's `entry` with `Q`; the callee's
contract (in `step1` form, for the same executable) takes `Pre` to its return address `ra` with
`Post`; the caller continues from `ra`. -/
theorem call_step1 {exe : Kraken.Executable Instr ConstExpr} {P : MachineState → Prop}
    {init : MachineState} {entry ra : Int64} {Q Pre : MachineData → Prop}
    {Post : MachineData → MachineData → Prop}
    (hseg : Eventually (step1 exe) (fun st => st.pc = entry ∧ Q st.data) init)
    (hspec : ∀ t, Pre t → Eventually (step1 exe) (fun st => st.pc = ra ∧ Post t st.data) ⟨t, entry⟩)
    (hpre : ∀ t, Q t → Pre t)
    (hk : ∀ t s, Q t → Post t s → Eventually (step1 exe) P ⟨s, ra⟩) :
    Eventually (step1 exe) P init := by
  refine eventually_trans _ _ _ _ hseg fun ⟨t, pc⟩ ⟨hpc, hq⟩ => ?_
  simp only at hpc hq
  subst hpc
  refine eventually_trans _ _ _ _ (hspec t (hpre t hq)) fun ⟨s, pc'⟩ ⟨hpc', hpost⟩ => ?_
  simp only at hpc' hpost
  subst hpc'
  exact hk t s hq hpost

/-- **A call, in the process.** The caller's Kraken segment reaches the callee's `entry` with
`Q`; the callee is a `ProcSpec` (it may make system calls); the caller continues, in the process,
from the return address `ra` with whatever operating-system state the callee left. -/
theorem call_proc {img : Image} {P : Proc → Prop} {init : MachineState} {os : OS}
    {entry ra : Int64} {Q : MachineData → Prop} {Pre : OS → MachineData → Prop}
    {Post : OS → MachineData → OS → MachineData → Prop}
    (hseg : Eventually (step1 img.exe) (fun st => st.pc = entry ∧ Q st.data) init)
    (hspec : ProcSpec img entry ra Pre Post)
    (hpre : ∀ t, Q t → Pre os t)
    (hk : ∀ t os' s, Q t → Post os t os' s → Eventually (Proc.step img) P ⟨⟨s, ra⟩, os', none⟩) :
    Eventually (Proc.step img) P ⟨init, os, none⟩ :=
  lift hseg fun ⟨t, pc⟩ ⟨hpc, hq⟩ => by
    simp only at hpc hq
    subst hpc
    exact ProcSpec.call hspec (hpre t hq) fun os' s hpost => hk t os' s hq hpost

/-! ## Read-only memory

nauty's `bit[]` tables are in `.rodata`, Kraken's read-only memory `MachineData.rom`. A load
reads `dmem` first and `rom` only where `dmem` has no bytes. `load_rom` is the `kspec` lemma for
such a load; it is not a global `kspec` (it would make every load ambiguous with `load_sep`): a
proof installs it in a `section` with `use_load_rom`, which swaps it for `load_sep` until the end
of the section. -/

/-- A load from read-only memory, at an address data memory does not hold. -/
theorem load_rom (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (v : Int)
    (h_none : Mem.loadInt s.dmem addr w.bytes = none)
    (h_rom : Mem.loadInt s.rom addr w.bytes = some v) :
    MachineData.load s addr w ret =
      Kraken.require_access Kraken.Effects.require_read_access addr (UInt64.ofNat w.bytes)
        (fun _ => ret (.ofInt w.bits v) s) := by
  simp only [MachineData.load, h_none, h_rom]

/-- Swap `load_sep` for `load_rom` as `kstep`'s spec lemma for loads, until the end of the
current section. -/
syntax (name := useLoadRom) "use_load_rom" : command

open Lean Elab Command in
@[command_elab useLoadRom] def elabUseLoadRom : CommandElab := fun _ =>
  modifyEnv fun env => kspecExtension.modifyState env fun s =>
    (s.erase ``load_sep).insert ``load_rom

/-- `n` bytes from `a` that data memory does not hold. -/
def Absent (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop := ∀ i < n, a + BitVec.ofNat 64 i ∉ m

theorem loadInt_none {m : Mem 64} {a : BitVec 64} {k : Nat} (hk : 0 < k) (h : a ∉ m) :
    m.loadInt a k = none := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hg : m[a]? = none := Std.ExtHashMap.getElem?_eq_none h
  simp [Mem.loadInt, Mem.loadBytes, List.range_succ_eq_map, hg]

/-- A store into bytes memory holds adds no key. -/
theorem mem_of_mem_storeInt {m : Mem 64} {a x : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Nat} (h : m =⋆ Eq (bs.At a) ⋆ R) (hl : bs.length = k) (v : Int)
    (hx : x ∈ m.storeInt a k v) : x ∈ m := by
  simp only [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.mem_union_iff] at hx
  rcases hx with hx | hx
  · exact hx
  · obtain ⟨m1, m2, hu, -, rfl, -⟩ := h
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    left
    rw [mem_At_iff] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨i, by rw [Int.toBytes_length] at hi; omega, rfl⟩

theorem Absent.store {m : Mem 64} {a b : BitVec 64} {n : Nat} {bs : List UInt8}
    {R : Mem 64 → Prop} {k : Nat} (habs : Absent b n m) (h : m =⋆ Eq (bs.At a) ⋆ R)
    (hl : bs.length = k) (v : Int) : Absent b n (m.storeInt a k v) :=
  fun i hi hx => habs i hi (mem_of_mem_storeInt h hl v hx)

/-- `n` cells of `k` bytes from `a` in read-only memory `rom`, holding `vs`. `Mem.loadInt` is
unsigned: `vs i` is the cell's unsigned value. -/
def RomCells (k : Nat) (a : BitVec 64) (vs : Nat → Int) (n : Nat) (rom : Mem 64) : Prop :=
  ∀ i < n, rom.loadInt (cellAddr k a i) k = some (vs i)

/-! ## Owned bytes as cells -/

theorem cell_of_owned {k : Nat} {a : BitVec 64} {m : Mem 64} (h : Owned k a m) :
    ∃ v, cell k a v m := by
  obtain ⟨bs, hl, rfl⟩ := h
  refine ⟨Int.ofBytes bs, ?_⟩
  unfold cell
  rw [Int.toBytes_ofBytes k bs (by omega), List.take_of_length_le (by omega)]

theorem owned_of_cell {k : Nat} {a : BitVec 64} {v : Int} {m : Mem 64} (h : cell k a v m) :
    Owned k a m := ⟨_, Int.toBytes_length k v, h⟩

theorem CellsAt.of_owned (k : Nat) (a : BitVec 64) :
    ∀ (n : Nat) (m : Mem 64), k * n ≤ 2 ^ 64 → Owned (k * n) a m → ∃ vs, CellsAt k a vs n m
  | 0, m, _, h => ⟨fun _ => 0, by
      obtain ⟨bs, hl, rfl⟩ := h
      simp only [Nat.mul_zero, List.length_eq_zero_iff] at hl
      subst hl; rfl⟩
  | n + 1, m, hb, h => by
    rw [Nat.mul_succ, Owned.split _ _ _ (by omega)] at h
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    obtain ⟨vs, hvs⟩ := CellsAt.of_owned k a n m1 (by rw [Nat.mul_succ] at hb; omega) h1
    obtain ⟨v, hv⟩ := cell_of_owned h2
    refine ⟨upd vs n v, m1, m2, hu, hd, ?_, ?_⟩
    · rw [CellsAt.congr (ws := vs) (fun i hi => by simp [upd, Nat.ne_of_lt hi])]; exact hvs
    · simp only [upd, ↓reduceIte, cellAddr]; exact hv

theorem CellsAt.owned (k : Nat) (a : BitVec 64) (vs : Nat → Int) :
    ∀ (n : Nat) (m : Mem 64), k * n ≤ 2 ^ 64 → CellsAt k a vs n m → Owned (k * n) a m
  | 0, m, _, h => by
    show Owned 0 a m
    rw [Owned.zero]; exact h
  | n + 1, m, hb, h => by
    rw [Nat.mul_succ, Owned.split _ _ _ (by omega)]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    exact ⟨m1, m2, hu, hd, CellsAt.owned k a vs n m1 (by rw [Nat.mul_succ] at hb; omega) h1,
      owned_of_cell h2⟩

/-! ## Executions leave read-only memory alone

Kraken's semantics never stores into `MachineData.rom`, but a contract's postcondition need not
say so (`sparse_nextelement_spec`'s does not). `eventually_rom` recovers it for any execution:
`RomSafe r e` (every outcome of `e` that meets a postcondition has read-only memory `r`) is shown
for every directive's effects by `rom_safe`, which follows the semantics' combinators. -/

/-- Every outcome of `e` that satisfies a postcondition also has read-only memory `r`. -/
structure RomSafe (r : DataMem) (e : Effects) : Prop where
  all : ∀ Q : MachineState → Prop, e.All Q → e.All (fun st => Q st ∧ st.data.rom = r)

namespace RomSafe
variable {r : DataMem}

theorem done {st : MachineState} (h : st.data.rom = r) : RomSafe r (.done st) :=
  ⟨fun _ hq => ⟨hq, h⟩⟩
theorem unimplemented (m : String) : RomSafe r (.unimplemented m) := ⟨fun _ h => h⟩
theorem gp_unaligned (a : BitVec 64) (w : Nat) : RomSafe r (.gp_unaligned a w) := ⟨fun _ h => h⟩
theorem divide_error : RomSafe r .divide_error := ⟨fun _ h => h⟩
theorem unaligned_sp (a : BitVec 64) : RomSafe r (.unaligned_sp a) := ⟨fun _ h => h⟩
theorem nonmem_load {d a b k} : RomSafe r (.nonmem_load d a b k) := ⟨fun _ h => h⟩
theorem nonmem_store {d a b v k} : RomSafe r (@Kraken.Effects.nonmem_store _ d a b v k) :=
  ⟨fun _ h => h⟩
theorem syscall {d k} : RomSafe r (.syscall d k) := ⟨fun _ h => h.elim⟩
theorem undefined {α : Type} [Kraken.NondetSupportingType α] {k : α → Effects}
    (h : ∀ v, RomSafe r (k v)) : RomSafe r (.undefined k) := ⟨fun Q hq v => (h v).all Q (hq v)⟩
theorem read {sp ok} (h : RomSafe r (ok ())) : RomSafe r (.require_read_access sp ok) :=
  ⟨fun Q hq => h.all Q hq⟩
theorem write {sp ok} (h : RomSafe r (ok ())) : RomSafe r (.require_write_access sp ok) :=
  ⟨fun Q hq => h.all Q hq⟩
theorem exec {sp ok} (h : RomSafe r (ok ())) : RomSafe r (.require_exec_access sp ok) :=
  ⟨fun Q hq => h.all Q hq⟩
theorem access {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    {a : BitVec 64} {n : UInt64} {ok : Unit → Effects}
    (hacc : ∀ sp (k : Unit → Effects), RomSafe r (k ()) → RomSafe r (acc sp k))
    (h : RomSafe r (ok ())) : RomSafe r (Kraken.require_access acc a n ok) := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact hacc _ _ h
  · exact hacc _ _ (hacc _ _ h)
theorem ite {c : Prop} [Decidable c] {a b : Effects} (ha : c → RomSafe r a) (hb : ¬c → RomSafe r b) :
    RomSafe r (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›


theorem load {s : MachineData} {a : BitVec 64} {w : Width} {ret : w.type → MachineData → Effects}
    (hs : s.rom = r) (hk : ∀ v s', s'.rom = r → RomSafe r (ret v s')) :
    RomSafe r (s.load a w ret) := by
  unfold MachineData.load
  refine access (fun _ _ h => read h) ?_
  split
  · exact hk _ _ hs
  · split
    · exact hk _ _ hs
    · exact nonmem_load

theorem loadAvx {s : MachineData} {a : BitVec 64} {w : AvxWidth}
    {ret : w.type → MachineData → Effects} {c : Bool}
    (hs : s.rom = r) (hk : ∀ v s', s'.rom = r → RomSafe r (ret v s')) :
    RomSafe r (s.loadAvx a w ret c) := by
  unfold MachineData.loadAvx
  split
  · exact gp_unaligned _ _
  · refine access (fun _ _ h => read h) ?_
    split
    · exact hk _ _ hs
    · split
      · exact hk _ _ hs
      · exact unimplemented _

theorem store {s : MachineData} {a : BitVec 64} {w : Width} {v : w.type}
    {ret : MachineData → Effects}
    (hs : s.rom = r) (hk : ∀ s', s'.rom = r → RomSafe r (ret s')) :
    RomSafe r (s.store a v ret) := by
  unfold MachineData.store
  refine access (fun _ _ h => write h) ?_
  split
  · exact hk _ hs
  · exact nonmem_store

theorem storeAvx {s : MachineData} {a : BitVec 64} {w : AvxWidth} {v : w.type}
    {ret : MachineData → Effects} {c : Bool}
    (hs : s.rom = r) (hk : ∀ s', s'.rom = r → RomSafe r (ret s')) :
    RomSafe r (s.storeAvx a v ret c) := by
  unfold MachineData.storeAvx
  split
  · exact gp_unaligned _ _
  · refine access (fun _ _ h => write h) ?_
    split
    · exact hk _ hs
    · exact unimplemented _

theorem set [Kraken.Labels] [AddressSize] {s : MachineData} {w : Width} {d : Dst w} {v : w.type} {p : Std.Rco Int64}
    {ret : MachineData → Effects}
    (hs : s.rom = r) (hk : ∀ s', s'.rom = r → RomSafe r (ret s')) :
    RomSafe r (s.set d v p ret) := by
  cases d with
  | reg => exact hk _ hs
  | mem a => exact store hs hk

theorem setAvx [Kraken.Labels] [AddressSize] {s : MachineData} {w : AvxWidth} {d : AvxDst w} {v : w.type} {p : Std.Rco Int64}
    {ret : MachineData → Effects} {c : Bool}
    (hs : s.rom = r) (hk : ∀ s', s'.rom = r → RomSafe r (ret s')) :
    RomSafe r (s.setAvx d v p ret c) := by
  cases d with
  | avx => exact hk _ hs
  | mem a => exact storeAvx hs hk

theorem setAvxLegacy [Kraken.Labels] [AddressSize] {s : MachineData} {w : AvxWidth} {d : AvxDst w} {v : w.type}
    {p : Std.Rco Int64} {ret : MachineData → Effects} {c : Bool}
    (hs : s.rom = r) (hk : ∀ s', s'.rom = r → RomSafe r (ret s')) :
    RomSafe r (s.setAvxLegacy d v p ret c) := by
  cases d with
  | avx => exact hk _ hs
  | mem a => exact storeAvx hs hk

theorem regOrMem [Kraken.Labels] [AddressSize] {s : MachineData} {w : Width} {o : RegOrMem w} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects}
    (hs : s.rom = r) (hk : ∀ v s', s'.rom = r → RomSafe r (ret v s')) :
    RomSafe r (o.interp s p ret) := by
  cases o with
  | reg => exact hk _ _ hs
  | mem a => exact load hs hk

theorem operand [Kraken.Labels] [AddressSize] {s : MachineData} {w : Width} {o : Operand w} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects}
    (hs : s.rom = r) (hk : ∀ v s', s'.rom = r → RomSafe r (ret v s')) :
    RomSafe r (o.interp s p ret) := by
  cases o with
  | regOrMem o => exact regOrMem hs hk
  | imm => exact hk _ _ hs

theorem relRegOrMem [Kraken.Labels] [AddressSize] {s : MachineData} {o : RelRegOrMem} {p : Std.Rco Int64}
    {ret : BitVec 64 → MachineData → Effects}
    (hs : s.rom = r) (hk : ∀ v s', s'.rom = r → RomSafe r (ret v s')) :
    RomSafe r (o.interp s p ret) := by
  cases o with
  | rel => exact hk _ _ hs
  | reg => exact hk _ _ hs
  | mem a => exact load hs hk

theorem avxRegOrMem [Kraken.Labels] [AddressSize] {s : MachineData} {w : AvxWidth} {o : AvxRegOrMem w} {p : Std.Rco Int64}
    {ret : w.type → MachineData → Effects} {c : Bool}
    (hs : s.rom = r) (hk : ∀ v s', s'.rom = r → RomSafe r (ret v s')) :
    RomSafe r (o.interp s p ret c) := by
  cases o with
  | avx => exact hk _ _ hs
  | mem a => exact loadAvx hs hk

theorem avxRegOrMemLow [Kraken.Labels] [AddressSize] {s : MachineData} {w : AvxWidth} {o : AvxRegOrMem w} {n : Width}
    {p : Std.Rco Int64} {ret : n.type → MachineData → Effects}
    (hs : s.rom = r) (hk : ∀ v s', s'.rom = r → RomSafe r (ret v s')) :
    RomSafe r (o.interpLow n s p ret) := by
  cases o with
  | avx => exact hk _ _ hs
  | mem a => exact load hs hk

theorem repeatString [AddressSize] {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ s k, s.rom = r → (∀ s', s'.rom = r → RomSafe r (k s')) → RomSafe r (step s k)) :
    ∀ (n : Nat) (s : MachineData) (k : MachineData → Effects), s.rom = r →
      (∀ s', s'.rom = r → RomSafe r (k s')) → RomSafe r (MachineData.repeatString step n s k)
  | 0, s, k, hs, hk => hk s hs
  | n + 1, s, k, hs, hk => by
    unfold MachineData.repeatString
    exact hstep s _ hs fun s' hs' => repeatString hstep n _ k hs' hk

theorem foldl_stepString_rom [AddressSize] :
    ∀ (l : List Reg64) (s : MachineData), (l.foldl (fun s r => s.stepString r 0) s).rom = s.rom
  | [], _ => rfl
  | x :: xs, s => by rw [List.foldl, foldl_stepString_rom xs]; rfl

theorem repString [AddressSize] {step : MachineData → (MachineData → Effects) → Effects} {rs : List Reg64}
    {s : MachineData} {k : MachineData → Effects}
    (hstep : ∀ s k, s.rom = r → (∀ s', s'.rom = r → RomSafe r (k s')) → RomSafe r (step s k))
    (hs : s.rom = r) (hk : ∀ s', s'.rom = r → RomSafe r (k s')) :
    RomSafe r (MachineData.repString step rs s k) := by
  unfold MachineData.repString
  dsimp only
  split
  · refine undefined fun c => hk _ ?_
    split
    · rw [foldl_stepString_rom]; exact hs
    · exact hs
  · exact repeatString hstep _ s k hs hk

end RomSafe

set_option hygiene false in
macro "rom_safe" : tactic => `(tactic| repeat' (first
  | (intro _)
  | (dsimp only)
  | assumption
  | exact RomSafe.done ‹_›
  | (apply hn; assumption) | (apply hj; assumption)
  | apply RomSafe.load | apply RomSafe.loadAvx | apply RomSafe.store | apply RomSafe.storeAvx
  | apply RomSafe.set | apply RomSafe.setAvx | apply RomSafe.setAvxLegacy
  | apply RomSafe.regOrMem | apply RomSafe.operand | apply RomSafe.relRegOrMem
  | apply RomSafe.avxRegOrMem | apply RomSafe.avxRegOrMemLow | apply RomSafe.repString
  | apply RomSafe.undefined | apply RomSafe.ite
  | exact RomSafe.divide_error | exact RomSafe.unimplemented _ | exact RomSafe.gp_unaligned _ _
  | exact RomSafe.unaligned_sp _ | exact RomSafe.syscall
  | split
  | solve_by_elim))

set_option maxHeartbeats 4000000 in
theorem RomSafe.operation [Kraken.Labels] [AddressSize] {w : Width} (op : Operation w)
    (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) {r : DataMem} (hs : s.rom = r)
    (hn : ∀ s', s'.rom = r → RomSafe r (next s'))
    (hj : ∀ a s', s'.rom = r → RomSafe r (jmp a s')) :
    RomSafe r (op.interp p s next jmp) := by
  cases op <;> simp only [Operation.interp] <;> rom_safe
  done

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem RomSafe.avxOperation [Kraken.Labels] [AddressSize] {w : AvxWidth} (op : AvxOperation w)
    (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects)
    {r : DataMem} (hs : s.rom = r)
    (hn : ∀ s', s'.rom = r → RomSafe r (next s')) :
    RomSafe r (op.interp p s next) := by
  cases op <;> simp only [AvxOperation.interp] <;> rom_safe
  done

theorem RomSafe.instr [Kraken.Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) {r : DataMem}
    (hs : s.rom = r) (hn : ∀ s', s'.rom = r → RomSafe r (next s'))
    (hj : ∀ a s', s'.rom = r → RomSafe r (jmp a s')) :
    RomSafe r (i.interp s p next jmp) := by
  unfold Instr.interp
  refine RomSafe.exec ?_
  cases i with
  | regular a _ op => exact @RomSafe.operation _ ⟨a⟩ _ op p s next jmp _ hs hn hj
  | avx a _ op => exact @RomSafe.avxOperation _ ⟨a⟩ _ op p s next _ hs hn

theorem RomSafe.directive [Kraken.Labels] (d : Directive) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) {r : DataMem}
    (hs : s.rom = r) (hn : ∀ s', s'.rom = r → RomSafe r (next s'))
    (hj : ∀ a s', s'.rom = r → RomSafe r (jmp a s')) :
    RomSafe r (d.interp s p next jmp) := by
  cases d with
  | label => exact hn s hs
  | instr i => exact RomSafe.instr i s p next jmp hs hn hj
  | byteArray bs =>
    simp only [Directive.interp]
    split
    · exact hn s hs
    · exact RomSafe.unimplemented _
  | word n _ =>
    cases n with
    | zero => exact hn s hs
    | succ => exact RomSafe.unimplemented _

theorem RomSafe.directives [Kraken.Labels] :
    ∀ (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64)
      (ret : Int64 → MachineData → Effects) {r : DataMem}, s.rom = r →
      (∀ a s', s'.rom = r → RomSafe r (ret a s')) → RomSafe r (Directives.interp ds s pc ret)
  | [], s, pc, _, _, hs, hr => hr pc s hs
  | c :: ds, s, pc, ret, _, hs, hr => by
    unfold Directives.interp
    exact RomSafe.directive _ s _ _ _ hs
      (fun s' hs' => RomSafe.directives ds s' _ ret hs' hr) hr

/-- **A step leaves read-only memory alone.** -/
theorem step1_rom {e : Executable} {st : MachineState} {Q : MachineState → Prop}
    (h : step1 e st Q) : step1 e st (fun st' => Q st' ∧ st'.data.rom = st.data.rom) := by
  unfold step1 Executable.step at *
  exact (@RomSafe.directives e.labels _ st.data st.pc _ st.data.rom rfl
    (fun a s' hs' => RomSafe.done (st := ⟨s', a⟩) hs')).all Q h

/-- **Kraken executions leave read-only memory alone**: whatever an execution reaches, it
reaches with the read-only memory it started with. -/
theorem eventually_rom {e : Executable} {P : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 e) P init) :
    Eventually (step1 e) (fun st => P st ∧ st.data.rom = init.data.rom) init := by
  induction h with
  | done st hp => exact .done _ ⟨hp, rfl⟩
  | step st mid ht _ ih =>
    refine .step _ _ (step1_rom ht) fun m ⟨hm, hr⟩ => ?_
    exact eventually_weaken _ _ _ _ (fun x ⟨hx, hx'⟩ => ⟨hx, hx'.trans hr⟩) (ih m hm)

end Track4.Sp
