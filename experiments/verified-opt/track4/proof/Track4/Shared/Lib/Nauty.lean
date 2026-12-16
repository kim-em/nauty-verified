import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import Track4.Lib.Cells
import Track4.Shared.Fn.Nextelement

/-! Declarations of `Track4.Lib.Nauty` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Lib.Nauty` imports this module. -/

namespace Track4

open Kraken.X64

open Kraken.Stack (Owned)

open Std.ExtHashMap

/-- An `Array Nat` as the values of an `int` array. -/
def arrInt (o : Array Nat) : Nat → Int := fun i => (o[i]! : Int)

/-- Setwords as the values of `CellsAt 8`. -/
def words (ws : Nat → BitVec 64) : Nat → Int := fun i => (ws i).toInt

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

/-- The address of an indexed operand `base + idx * k`, for a small index. -/
theorem idx_addrK (k j : Nat) (hj : j < 2^63) :
    BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * (k : Int)) = BitVec.ofNat 64 (k * j) := by
  rw [toInt_ofNat64 hj, show (j : Int) * k = ((k * j : Nat) : Int) by push_cast; exact Int.mul_comm _ _]
  exact BitVec.ofInt_natCast _ _

theorem signExtend_ofNat32' {j : Nat} (hj : j < 2^31) :
    (BitVec.ofNat 32 j).signExtend 64 = BitVec.ofNat 64 j := Fn.signExtend_ofNat32 hj

theorem toInt_ofInt32_nat {y : Nat} (h : y < 2^31) : (BitVec.ofInt 32 (y : Int)).toInt = y := by
  rw [BitVec.ofInt_natCast, toInt_ofNat32 h]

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

/-- A load from read-only memory, at an address data memory does not hold. -/
theorem load_rom (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (v : Int)
    (h_none : Mem.loadInt s.dmem addr w.bytes = none)
    (h_rom : Mem.loadInt s.rom addr w.bytes = some v) :
    MachineData.load s addr w ret =
      Kraken.require_access Kraken.Effects.require_read_access addr (UInt64.ofNat w.bytes)
        (fun _ => ret (.ofInt w.bits v) s) := by
  simp only [MachineData.load, h_none, h_rom]

/-- `n` bytes from `a` that data memory does not hold. -/
def Absent (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop := ∀ i < n, a + BitVec.ofNat 64 i ∉ m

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

end Track4
