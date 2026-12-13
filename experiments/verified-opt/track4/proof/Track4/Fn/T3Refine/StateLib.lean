import Track4.Fn.KStep
import Track4.Lib.Cells
import Track4.Lib.NautyStateRegion

/-!
# Tier-A helpers for `t3_refine`'s Kraken proofs

Generic lemmas the block proofs of `t3_refine` need, copied (renamed into `Track3.Refine`) from
track 4's `Lib/Nauty.lean`, `Fn/Nextelement.lean` and `Fn/Refine/TrivialInv.lean`, which cannot
be imported here: they sit on top of the dense program (`Track4.Dense.*`), which changes with
every L0. Nothing here mentions a program.

* arrays: `CellsAt.load`/`store` (the forms `kstep` consumes), `CellsAt.append`, `CellsAt.row`;
* values: `toInt_ofNat64`, `signExtend_ofNat32`, `ofInt_ofBytes_toBytes`, ...;
* flags: `cond_*64`/`cond_*32` (the `jcc` condition after `cmp`), `gen_status`;
* `THide` (a hypothesis `sym` does not look into), `tsimp` (normalise `kstep`'s values).
-/

namespace Track3.Refine

open Kraken.X64
open Kraken.Stack (Owned)
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)

/-! ## Arrays -/

theorem cellAddr_add (k : Nat) (a : BitVec 64) (i j : Nat) :
    cellAddr k (cellAddr k a i) j = cellAddr k a (i + j) := by
  simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

/-- `i + j` cells are the first `i` and the next `j`. -/
theorem CellsAt.append (k : Nat) (a : BitVec 64) (vs : Nat → Int) (i : Nat) :
    ∀ j, CellsAt k a vs (i + j) =
      CellsAt k a vs i ⋆ CellsAt k (cellAddr k a i) (fun x => vs (i + x)) j
  | 0 => by rw [Nat.add_zero, Track4.CellsAt, sep_emp]
  | j + 1 => by
    rw [← Nat.add_assoc, Track4.CellsAt, CellsAt.append k a vs i j, Track4.CellsAt, cellAddr_add,
      sep_assoc]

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

/-- A cell of an array in memory, with a frame. -/
theorem CellsAt.load {m : Mem 64} {k : Nat} {a : BitVec 64} {vs : Nat → Int} {n i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt k a vs n ⋆ R) (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes k (vs i)).At (cellAddr k a i)) ⋆ F := by
  obtain ⟨F, hF⟩ := Track4.CellsAt.extract (k := k) (a := a) (vs := vs) hi
  rw [hF, sep_assoc] at h
  exact ⟨_, h⟩

/-- Storing into a cell of an array in memory. -/
theorem CellsAt.store {m : Mem 64} {k : Nat} {a : BitVec 64} {vs : Nat → Int} {n i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt k a vs n ⋆ R) (hi : i < n) (v : Int) :
    m.storeInt (cellAddr k a i) k v =⋆ CellsAt k a (Track4.upd vs i v) n ⋆ R := by
  obtain ⟨F, hF⟩ := Track4.CellsAt.focus k a vs n i hi
  have h' : m =⋆ Eq ((Int.toBytes k (vs i)).At (cellAddr k a i)) ⋆ (F ⋆ R) := by
    have := hF (vs i); rw [Track4.upd_self] at this; rw [this, sep_assoc] at h; exact h
  have hs := Mem.storeInt_sep _ k _ _ m ⟨h', Int.toBytes_length _ _⟩ v
  rw [hF v, sep_assoc]
  exact hs

theorem toBytes_add (v : Int) : ∀ i j : Nat,
    Int.toBytes (i + j) v = Int.toBytes i v ++ Int.toBytes j (v / 256 ^ i)
  | 0, j => by simp [Int.toBytes]
  | i + 1, j => by
    rw [show i + 1 + j = (i + j) + 1 by omega, Int.toBytes, Int.toBytes, toBytes_add (v / 256) i j,
      Int.ediv_ediv_of_nonneg (by omega), show (256 : Int) * 256 ^ i = 256 ^ (i + 1) by
        rw [Int.pow_succ, Int.mul_comm]]
    rfl

/-- The low 4 bytes of an 8-byte cell. -/
theorem cell8_split (a : BitVec 64) (x : Int) :
    cell 8 a x = cell 4 a x ⋆ cell 4 (a + 4#64) (x / 256 ^ 4) := by
  unfold Track4.cell
  rw [show (8 : Nat) = 4 + 4 from rfl, toBytes_add,
    Track4.eqAt_append _ _ _ (by simp only [Int.toBytes_length]; omega), Int.toBytes_length]

theorem ofInt32_toInt (v : BitVec 64) : BitVec.ofInt 32 v.toInt = v.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

/-- A store at an address proved equal to the lemma's. -/
theorem store_eq {m : Mem 64} {a a' : BitVec 64} {k : Nat} {v : Int} {Q : Mem 64 → Prop}
    (h : m.storeInt a k v =⋆ Q) (e : a = a') : m.storeInt a' k v =⋆ Q := e ▸ h

theorem at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-! ## Values -/

theorem toInt_ofNat32 {x : Nat} (h : x < 2^31) : (BitVec.ofNat 32 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

theorem toInt_ofNat64 {x : Nat} (h : x < 2^63) : (BitVec.ofNat 64 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

theorem msb_ofNat32 {j : Nat} (hj : j < 2^31) : (BitVec.ofNat 32 j).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega

theorem signExtend_ofNat32 {j : Nat} (hj : j < 2^31) :
    (BitVec.ofNat 32 j).signExtend 64 = BitVec.ofNat 64 j := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (msb_ofNat32 hj)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ofNat32_toNat (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem setWidth32_ofNat (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide)

theorem ofInt_ofBytes_toBytes (w k : Nat) (h : w = 8 * k) (v : Int) :
    BitVec.ofInt w (Int.ofBytes (Int.toBytes k v)) = BitVec.ofInt w v := by
  rw [ofBytes_toBytes, Int.take, ← h]
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt]
  exact_mod_cast Int.emod_bmod v (2 ^ w)

theorem toInt_ofInt32_nat {y : Nat} (h : y < 2^31) : (BitVec.ofInt 32 (y : Int)).toInt = y := by
  rw [BitVec.ofInt_natCast, toInt_ofNat32 h]

theorem toInt_ofInt64_nat {y : Nat} (h : y < 2^63) : (BitVec.ofInt 64 (y : Int)).toInt = y := by
  rw [BitVec.ofInt_natCast, toInt_ofNat64 h]

/-- A 32-bit `int` value, as `BitVec.ofInt 32` reads it back. -/
theorem toInt_ofInt32 {y : Int} (h1 : -2^31 ≤ y) (h2 : y < 2^31) : (BitVec.ofInt 32 y).toInt = y := by
  rw [BitVec.toInt_ofInt]; rw [Int.bmod_def]; split <;> omega

/-- `movslq` of a 32-bit `int` value. -/
theorem toInt_sx32 {y : Int} (h1 : -2^31 ≤ y) (h2 : y < 2^31) :
    (BitVec.signExtend 64 (BitVec.ofInt 32 y)).toInt = y := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofInt32 h1 h2]

theorem one_add_ofNat64 (x : Nat) : 1#64 + BitVec.ofNat 64 x = BitVec.ofNat 64 (x + 1) := by
  rw [BitVec.add_comm, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem ofNat64_add_one (x : Nat) : BitVec.ofNat 64 x + 1#64 = BitVec.ofNat 64 (x + 1) := by
  rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

/-- The address of an indexed operand `base + idx * k`, for a small index. -/
theorem idx_addrK (k j : Nat) (hj : j < 2^63) :
    BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * (k : Int)) = BitVec.ofNat 64 (k * j) := by
  rw [toInt_ofNat64 hj, show (j : Int) * k = ((k * j : Nat) : Int) by push_cast; exact Int.mul_comm _ _]
  exact BitVec.ofInt_natCast _ _

/-- `base + c * 4`, cell `c` of an `int` array. -/
theorem addr_4 (p : BitVec 64) (c : Nat) (hc : c < 2^61) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * 4) = cellAddr 4 p c := by
  rw [show ((4 : Int)) = ((4 : Nat) : Int) from rfl, idx_addrK 4 c (by omega), cellAddr]

/-- `base + c * 8`, cell `c` of a `setword` array. -/
theorem addr_8 (p : BitVec 64) (c : Nat) (hc : c < 2^60) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * 8) = cellAddr 8 p c := by
  rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, idx_addrK 8 c (by omega), cellAddr]

/-! ## Status flags -/

/-- Replace the status flags by a variable (see track 4's `Lib/Nauty.gen_status`). -/
theorem gen_status {q : Program} [Kraken.WellFormedLayout q] {P : MachineState → Prop}
    (d : MachineData) (pc : Int64)
    (h : ∀ st : StatusFlags, d.status = st →
      Eventually (step1 q.toExecutable) P ⟨{ d with status := st }, pc⟩) :
    Eventually (step1 q.toExecutable) P ⟨d, pc⟩ := h _ rfl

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

/-- `cmp b, a; je`: `a = b`. -/
theorem cond_z64 (a b : BitVec 64) : ((a - b) == BitVec.zero 64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [BitVec.zero]
  · have : a - b ≠ 0#64 := fun h' => h (by bv_omega)
    simp only [h, decide_false]
    simpa [BitVec.zero] using this

/-! ## Hiding hypotheses, normalising values -/

/-- A hypothesis kept out of `sym`'s sight. -/
def THide (p : Prop) : Prop := p

theorem THide.mk {p : Prop} (h : p) : THide p := h
theorem THide.out {p : Prop} (h : THide p) : p := h

/-- Normalise the values `kstep` leaves. -/
macro "tsimp" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [address_size,
  Track4.Fn.ofNat_toNat_u64, ofNat32_toNat, BitVec.ofInt_toInt, Track4.Fn.ofInt_zero64,
  Track4.Fn.ofInt_disp_zero, BitVec.add_zero, Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat,
  BitVec.setWidth_eq, Nat.shiftRight_zero])

end Track3.Refine
