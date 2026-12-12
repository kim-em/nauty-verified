import NautyVerified.Logic.Array
import NautyVerified.Proofs.RefineCells.Spec

/-!
# Bytes of `refine_cells`'s regions

The bytes of `int` and `long` arrays, as the footprint semantics reads and writes
them, against the model's `ints`, `words`, `intAt` and `wordAt`.
-/

namespace NautyVerified.RefineCells.CB

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Logic

theorem byteNat_eq (x : byte) : byteNat x = (toBV x).toNat := by
  simp [byteNat, Byte.unsigned]

theorem byteNat_lt (x : byte) : byteNat x < 256 := by
  rw [byteNat_eq]; exact (toBV x).isLt

theorem byteNat_natByte (v : Nat) : byteNat (natByte v) = v % 256 := by
  rw [byteNat_eq, natByte, Byte.repr, toBV_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]
  simp [Byte.wordsize]; omega

theorem natByte_byteNat (x : byte) : natByte (byteNat x) = x := by
  apply toBV_inj.1
  simp only [natByte, Byte.repr, byteNat_eq, toBV_repr, intOfZ_zOfInt]
  exact ofInt_toNat _


/-! ## Little-endian digits -/

theorem leBytes_succ (k v : Nat) : leBytes (k + 1) v = v % 256 :: leBytes k (v / 256) := by
  simp only [leBytes, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero,
    Nat.div_one, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm]

theorem le_lt : ∀ (l : List Nat), (∀ x ∈ l, x < 256) → le l < 256 ^ l.length
  | [], _ => by simp [le]
  | b :: r, h => by
    have hb := h b (by simp)
    have hr := le_lt r fun x hx => h x (by simp [hx])
    simp only [le, List.length_cons, Nat.pow_succ]
    have : 256 * le r + 256 ≤ 256 * 256 ^ r.length := by
      have := Nat.mul_le_mul_left 256 hr; omega
    rw [Nat.mul_comm (256 ^ r.length)]; omega

theorem leBytes_le : ∀ (l : List Nat), (∀ x ∈ l, x < 256) → leBytes l.length (le l) = l
  | [], _ => by simp [leBytes]
  | b :: r, h => by
    have hb := h b (by simp)
    rw [List.length_cons, leBytes_succ, le]
    rw [show (b + 256 * le r) % 256 = b by omega, show (b + 256 * le r) / 256 = le r by omega,
      leBytes_le r fun x hx => h x (by simp [hx])]

theorem le_leBytes : ∀ (k v : Nat), v < 256 ^ k → le (leBytes k v) = v
  | 0, v, h => by simp [leBytes, le] at h ⊢; omega
  | k + 1, v, h => by
    rw [leBytes_succ, le, le_leBytes k (v / 256) (by
      rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h))]
    omega

theorem length_leBytes (k v : Nat) : (leBytes k v).length = k := by simp [leBytes]

theorem leBytes_lt (k v : Nat) : ∀ x ∈ leBytes k v, x < 256 := by
  intro x hx
  simp only [leBytes, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact Nat.mod_lt _ (by decide)

/-! ## CompCert's integer encoding -/

theorem intOfZ_int_of_bytes : ∀ (l : List byte), intOfZ (int_of_bytes l) = (le (l.map byteNat) : Int)
  | [] => rfl
  | b :: r => by
    simp only [int_of_bytes, List.map_cons, le]
    show intOfZ (ZArith.BinInt.Z.add _ (ZArith.BinInt.Z.mul _ (ZArith.BinInt.Z.of_nat 256))) = _
    rw [intOfZ_add, intOfZ_mul, intOfZ_int_of_bytes r]
    have h1 : intOfZ (WordCore.unsigned b) = (byteNat b : Int) := by
      rw [byteNat_eq, intOfZ_unsigned]
    rw [h1, show intOfZ (ZArith.BinInt.Z.of_nat 256) = 256 from intOfZ_of_nat 256]
    rw [Int.natCast_add, Int.natCast_mul]; omega


theorem intOfZ_div256 (x : Z) : intOfZ (ZArith.BinInt.Z.div x (ZArith.BinInt.Z.of_nat 256)) = intOfZ x / 256 := by
  show intOfZ (zOfInt _) = _
  rw [intOfZ_zOfInt, intOfZ_of_nat]
  rfl

theorem bytes_of_int_map : ∀ (k : Nat) (x : Z), 0 ≤ intOfZ x →
    (bytes_of_int k x).map byteNat = leBytes k (intOfZ x).toNat
  | 0, _, _ => by simp [bytes_of_int, leBytes]
  | k + 1, x, hx => by
    simp only [bytes_of_int, List.map_cons, leBytes_succ]
    have h1 : byteNat (Byte.repr x) = (intOfZ x).toNat % 256 := by
      rw [byteNat_eq, Byte.repr, toBV_repr, BitVec.toNat_ofInt]
      simp [Byte.wordsize]; omega
    have h2 := bytes_of_int_map k (ZArith.BinInt.Z.div x (ZArith.BinInt.Z.of_nat 256))
      (by rw [intOfZ_div256]; omega)
    rw [intOfZ_div256] at h2
    show byteNat (Byte.repr x) :: _ = _
    rw [h1, h2, show (intOfZ x / 256).toNat = (intOfZ x).toNat / 256 by omega]


/-! ## Loads from plain bytes -/

/-- Byte values as memory contents. -/
def toMem (l : List Nat) : List memval := l.map fun x => .Byte (natByte x)

theorem proj_bytes_toMem : ∀ l : List Nat, proj_bytes (toMem l) = some (l.map natByte)
  | [] => rfl
  | x :: l => by simp [toMem, proj_bytes] at *; rw [show proj_bytes (List.map (fun x => memval.Byte (natByte x)) l) = _ from proj_bytes_toMem l]

theorem proj_bytes_some : ∀ {vl : List memval} {bl : List byte}, proj_bytes vl = some bl →
    vl = bl.map .Byte
  | [], bl, h => by simp [proj_bytes] at h; simp [← h]
  | .Byte b :: rest, bl, h => by
    simp only [proj_bytes] at h
    split at h
    · cases h
    · rename_i bl' hr
      cases h
      simp [proj_bytes_some hr]
  | .Undef :: _, _, h => by simp [proj_bytes] at h
  | .Fragment .. :: _, _, h => by simp [proj_bytes] at h

theorem map_byteNat_natByte {l : List Nat} (h : ∀ x ∈ l, x < 256) :
    (l.map natByte).map byteNat = l := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  simp [Function.comp, byteNat_natByte, Nat.mod_eq_of_lt (h x hx)]

theorem toMem_map_byteNat (bl : List byte) : toMem (bl.map byteNat) = bl.map .Byte := by
  simp [toMem, natByte_byteNat]

theorem decode_int_le {l : List Nat} (h : ∀ x ∈ l, x < 256) :
    decode_int (l.map natByte) = zOfInt (le l) := by
  apply intOfZ_injective
  show intOfZ (int_of_bytes (rev_if_be _)) = _
  rw [show rev_if_be (l.map natByte) = l.map natByte from rfl, intOfZ_int_of_bytes,
    map_byteNat_natByte h, intOfZ_zOfInt]


theorem load32_of_bytes {m : mem} {b : block} {o : Z} {l : List Nat} (hb : ∀ x ∈ l, x < 256)
    (h : Mem.loadbytes m b o (size_chunk .Mint32) = some (toMem l))
    (ha : ZArith.BinInt.Z.divide (align_chunk .Mint32) o) :
    Mem.load .Mint32 m b o = some (.Vint (Lib.Integers.Int.repr (zOfInt (le l)))) := by
  rw [Mem.loadbytes_load _ _ _ _ _ h ha]
  simp only [decode_val, proj_bytes_toMem]
  rw [decode_int_le hb]

theorem load64_of_bytes {m : mem} {b : block} {o : Z} {l : List Nat} (hb : ∀ x ∈ l, x < 256)
    (h : Mem.loadbytes m b o (size_chunk .Mint64) = some (toMem l))
    (ha : ZArith.BinInt.Z.divide (align_chunk .Mint64) o) :
    Mem.load .Mint64 m b o = some (.Vlong (Int64.repr (zOfInt (le l)))) := by
  rw [Mem.loadbytes_load _ _ _ _ _ h ha]
  simp only [decode_val, proj_bytes_toMem]
  rw [decode_int_le hb]

theorem bytes_of_load32 {m : mem} {b : block} {o : Z} {x : Lib.Integers.int}
    (h : Mem.load .Mint32 m b o = some (.Vint x)) :
    Mem.loadbytes m b o (size_chunk .Mint32) = some (toMem (leBytes 4 (bv32 x).toNat)) := by
  obtain ⟨bytes, hl, hv⟩ := Mem.load_loadbytes _ _ _ _ _ h
  have hlen := Mem.loadbytes_length _ _ _ _ _ hl
  rw [hl]
  unfold decode_val at hv
  split at hv
  · rename_i bl hp
    have he := proj_bytes_some hp
    subst he
    simp only [List.length_map] at hlen
    have h4 : bl.length = 4 := hlen
    simp only [val.Vint.injEq] at hv
    subst hv
    congr 1
    have hlt := le_lt (bl.map byteNat) (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact byteNat_lt y)
    rw [List.length_map, h4] at hlt
    have hv : (bv32 (Lib.Integers.Int.repr (decode_int bl))).toNat = le (bl.map byteNat) := by
      show (toBV (WordCore.repr 32 (decode_int bl))).toNat = _
      rw [toBV_repr, BitVec.toNat_ofInt]
      have : intOfZ (decode_int bl) = le (bl.map byteNat) := by
        show intOfZ (int_of_bytes (rev_if_be bl)) = _
        rw [show rev_if_be bl = bl from rfl, intOfZ_int_of_bytes]
      rw [this]; omega
    rw [hv, ← toMem_map_byteNat]
    congr 1
    have := leBytes_le (bl.map byteNat) (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact byteNat_lt y)
    rw [List.length_map, h4] at this
    exact this.symm
  · simp [CompCert4Lean.X86_64.Archi.ptr64] at hv


/-! ## Splitting and joining byte ranges -/

theorem loadbytes_sub {m : mem} {b : block} {o : Int} {len : Nat} {L : List memval}
    (h : Mem.loadbytes m b (zOfInt o) (zOfInt len) = some L) {s k : Nat} (hs : s + k ≤ len) :
    Mem.loadbytes m b (zOfInt (o + s)) (zOfInt k) = some ((L.drop s).take k) := by
  have e1 : zOfInt len = ZArith.BinInt.Z.add (zOfInt s) (zOfInt (len - s : Nat)) := by
    apply intOfZ_injective; simp [intOfZ_zOfInt]; omega
  rw [e1] at h
  obtain ⟨b1, b2, h1, h2, rfl⟩ := Mem.loadbytes_split _ _ _ _ _ _ h
    (by simp [intOfZ_zOfInt]) (by simp [intOfZ_zOfInt])
  have hl1 := Mem.loadbytes_length _ _ _ _ _ h1
  have e2 : zOfInt (len - s : Nat) = ZArith.BinInt.Z.add (zOfInt k) (zOfInt (len - s - k : Nat)) := by
    apply intOfZ_injective; simp [intOfZ_zOfInt]; omega
  rw [e2] at h2
  obtain ⟨c1, c2, h3, _, rfl⟩ := Mem.loadbytes_split _ _ _ _ _ _ h2
    (by simp [intOfZ_zOfInt]) (by simp [intOfZ_zOfInt])
  have hl3 := Mem.loadbytes_length _ _ _ _ _ h3
  have hb1 : b1.length = s := by
    rw [hl1]; show (intOfZ (zOfInt (s : Int))).toNat = s; rw [intOfZ_zOfInt]; simp
  have hc1 : c1.length = k := by
    rw [hl3]; show (intOfZ (zOfInt (k : Int))).toNat = k; rw [intOfZ_zOfInt]; simp
  have eo : zOfInt (o + s) = ZArith.BinInt.Z.add (zOfInt o) (zOfInt s) := by
    apply intOfZ_injective; simp [intOfZ_zOfInt]
  rw [eo, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
    List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact h3

theorem loadbytes_join {m : mem} {b : block} {o : Int} {k l : Nat} {L1 L2 : List memval}
    (h1 : Mem.loadbytes m b (zOfInt o) (zOfInt k) = some L1)
    (h2 : Mem.loadbytes m b (zOfInt (o + k)) (zOfInt l) = some L2) :
    Mem.loadbytes m b (zOfInt o) (zOfInt (k + l : Nat)) = some (L1 ++ L2) := by
  have e1 : zOfInt (k + l : Nat) = ZArith.BinInt.Z.add (zOfInt k) (zOfInt l) := by
    apply intOfZ_injective; simp [intOfZ_zOfInt]
  have eo : zOfInt (o + k) = ZArith.BinInt.Z.add (zOfInt o) (zOfInt k) := by
    apply intOfZ_injective; simp [intOfZ_zOfInt]
  rw [eo] at h2
  rw [e1]
  exact Mem.loadbytes_concat _ _ _ _ _ _ _ h1 h2 (by simp [intOfZ_zOfInt]) (by simp [intOfZ_zOfInt])

/-! ## Arrays and their bytes -/

theorem intBytes_bv32 (x : Lib.Integers.int) : intBytes (bv32 x).toInt = leBytes 4 (bv32 x).toNat := by
  unfold intBytes
  congr 1
  have := BitVec.toInt_eq_toNat_cond (bv32 x)
  have := (bv32 x).isLt
  split at * <;> omega

/-- The bytes of `ints`, element by element. -/
theorem ints_succ (f : Nat → Int) (n : Nat) : ints f (n + 1) = ints f n ++ intBytes (f n) := by
  simp [ints, List.range_succ, List.flatMap_append]

theorem words_succ (f : Nat → BitVec 64) (n : Nat) :
    words f (n + 1) = words f n ++ leBytes 8 (f n).toNat := by
  simp [words, List.range_succ, List.flatMap_append]

theorem length_ints (f : Nat → Int) (n : Nat) : (ints f n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ints_succ, List.length_append, ih]; simp [intBytes, length_leBytes]; omega

theorem length_words (f : Nat → BitVec 64) (n : Nat) : (words f n).length = 8 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words_succ, List.length_append, ih, length_leBytes]; omega

theorem toMem_append (a b : List Nat) : toMem (a ++ b) = toMem a ++ toMem b := List.map_append

theorem bytes_of_array32 {m : mem} {b : block} {base : Int} {x : Nat → Lib.Integers.int} {n : Nat}
    (h : ArrayAt m .Mint32 b base (fun i => .Vint (x i)) n) :
    Mem.loadbytes m b (zOfInt base) (zOfInt (4 * n : Nat)) =
      some (toMem (ints (fun i => (bv32 (x i)).toInt) n)) := by
  suffices ∀ k ≤ n, Mem.loadbytes m b (zOfInt base) (zOfInt (4 * k : Nat)) =
      some (toMem (ints (fun i => (bv32 (x i)).toInt) k)) from this n (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact Mem.loadbytes_empty _ _ _ _ (by simp [intOfZ_zOfInt])
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := bytes_of_load32 (h.load k (by omega))
    rw [ints_succ, toMem_append, intBytes_bv32, show 4 * (k + 1) = 4 * k + 4 by omega]
    refine loadbytes_join h1 ?_
    have : zOfInt (base + ((4 * k : Nat) : Int)) = elemOfs .Mint32 base k := by
      simp only [elemOfs, csize]; congr 1
    rw [this]
    exact h2

theorem zofNat (k : Nat) : ZArith.BinInt.Z.of_nat k = zOfInt k := by
  apply intOfZ_injective; rw [intOfZ_of_nat, intOfZ_zOfInt]

/-! ## Fixed-width chunks of a concatenation -/

theorem chunk_flatMap {α : Type} (w : Nat) (g : Nat → List α) (hg : ∀ i, (g i).length = w) :
    ∀ (n i : Nat), i < n → (((List.range n).flatMap g).drop (w * i)).take w = g i := by
  have hlen : ∀ n, ((List.range n).flatMap g).length = w * n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.flatMap_append, ih, hg, Nat.mul_succ]
  intro n i hi
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases h : i < n
    · rw [List.drop_append_of_le_length (by rw [hlen]; exact Nat.mul_le_mul_left _ (by omega)),
        List.take_append_of_le_length (by
          rw [List.length_drop, hlen]
          have : w * i + w ≤ w * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
          omega)]
      exact ih h
    · have e : i = n := by omega
      subst e
      rw [List.drop_left' (hlen i), List.take_of_length_le (by rw [hg]; exact Nat.le_refl _)]

theorem length_intBytes (v : Int) : (intBytes v).length = 4 := length_leBytes _ _

theorem ints_chunk {f : Nat → Int} {n i : Nat} (hi : i < n) :
    (((ints f n).drop (4 * i)).take 4) = intBytes (f i) :=
  chunk_flatMap 4 (fun i => intBytes (f i)) (fun _ => length_intBytes _) n i hi

theorem words_chunk {f : Nat → BitVec 64} {n i : Nat} (hi : i < n) :
    (((words f n).drop (8 * i)).take 8) = leBytes 8 (f i).toNat :=
  chunk_flatMap 8 (fun i => leBytes 8 (f i).toNat) (fun _ => length_leBytes _ _) n i hi

theorem le_intBytes (v : Int) : (le (intBytes v) : Int) = v % 2 ^ 32 := by
  unfold intBytes
  rw [le_leBytes _ _ (by have := Int.emod_lt_of_pos v (show (0 : Int) < 2 ^ 32 by decide); omega)]
  have := Int.emod_nonneg v (show (2 : Int) ^ 32 ≠ 0 by decide); omega

theorem intAt_ints {f : Nat → Int} {n i : Nat} (hi : i < n) (h : InInt (f i)) :
    intAt (ints f n) i = f i := by
  unfold intAt
  rw [ints_chunk hi]
  have e := le_intBytes (f i)
  dsimp only
  split <;> omega

theorem wordAt_words {f : Nat → BitVec 64} {n i : Nat} (hi : i < n) : wordAt (words f n) i = f i := by
  unfold wordAt
  rw [words_chunk hi, le_leBytes _ _ (by have := (f i).isLt; simpa using this)]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem intBytes_lt (v : Int) : ∀ x ∈ intBytes v, x < 256 := leBytes_lt _ _

theorem ints_lt (f : Nat → Int) (n : Nat) : ∀ x ∈ ints f n, x < 256 := by
  intro x hx
  simp only [ints, List.mem_flatMap] at hx
  obtain ⟨_, _, hx⟩ := hx
  exact intBytes_lt _ x hx

theorem words_lt (f : Nat → BitVec 64) (n : Nat) : ∀ x ∈ words f n, x < 256 := by
  intro x hx
  simp only [words, List.mem_flatMap] at hx
  obtain ⟨_, _, hx⟩ := hx
  exact leBytes_lt _ _ x hx

theorem ints_one (f : Nat → Int) : ints f 1 = intBytes (f 0) := by
  simp [ints]

/-! ## `long`s in wide regions -/

theorem longBytes_map (i : Lib.Integers.int64) :
    (Hybrid.Footprint.longBytes i).map byteNat = leBytes 8 (bv64 i).toNat := by
  unfold Hybrid.Footprint.longBytes encode_int
  rw [show rev_if_be (bytes_of_int 8 (Int64.unsigned i)) = bytes_of_int 8 (Int64.unsigned i) from rfl,
    bytes_of_int_map _ _ (by rw [intOfZ_Int64_unsigned]; omega), intOfZ_Int64_unsigned]
  simp

theorem longs_map (k : Nat) (w : Nat → Lib.Integers.int64) :
    ((List.range k).flatMap fun i => Hybrid.Footprint.longBytes (w i)).map byteNat =
      words (fun i => bv64 (w i)) k := by
  rw [List.map_flatMap]
  simp only [longBytes_map, words]

/-! ## Arrays from bytes -/

theorem toMem_drop_take (l : List Nat) (s k : Nat) : ((toMem l).drop s).take k = toMem ((l.drop s).take k) := by
  simp [toMem, List.map_drop, List.map_take]

theorem ir_emod (v : Int) : Lib.Integers.Int.repr (zOfInt ((v % 2 ^ 32 : Int))) = ir v := by
  apply bv32_inj.1
  show bv32 (ir _) = bv32 (ir _)
  rw [bv32_ir, bv32_ir]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  congr 1
  simp

theorem array32_of_bytes {m : mem} {b : block} {base : Int} {f : Nat → Int} {n : Nat}
    (h : Mem.loadbytes m b (zOfInt base) (zOfInt (4 * n : Nat)) = some (toMem (ints f n)))
    (hw : ∀ i < n, Mem.valid_access m .Mint32 b (elemOfs .Mint32 base i) .Writable)
    (h0 : 0 ≤ base) (hfit : base + 4 * n < 2 ^ 64) :
    ArrayAt m .Mint32 b base (fun i => .Vint (ir (f i))) n := by
  have c4 : intOfZ (size_chunk .Mint32) = 4 := rfl
  refine ⟨h0, by simpa [csize, c4] using hfit, fun i hi => ?_, hw⟩
  have hs := loadbytes_sub h (s := 4 * i) (k := 4) (by omega)
  rw [toMem_drop_take, ints_chunk hi] at hs
  have hl := load32_of_bytes (intBytes_lt (f i)) (o := elemOfs .Mint32 base i) (m := m) (b := b)
    (by simp only [elemOfs, csize, c4]; exact hs) (hw i hi).2
  rw [hl]
  have e : (zOfInt (le (intBytes (f i)) : Int)) = zOfInt (f i % 2 ^ 32) := by rw [le_intBytes]
  simp only [Option.some.injEq, val.Vint.injEq]
  rw [show ((le (intBytes (f i)) : Nat) : Int) = (le (intBytes (f i)) : Int) from rfl, e, ir_emod]

theorem array64_of_bytes {m : mem} {b : block} {base : Int} {f : Nat → BitVec 64} {n : Nat}
    (h : Mem.loadbytes m b (zOfInt base) (zOfInt (8 * n : Nat)) = some (toMem (words f n)))
    (hw : ∀ i < n, Mem.valid_access m .Mint64 b (elemOfs .Mint64 base i) .Writable)
    (h0 : 0 ≤ base) (hfit : base + 8 * n < 2 ^ 64) :
    ArrayAt m .Mint64 b base (fun i => .Vlong (Int64.repr (zOfInt (f i).toNat))) n := by
  have c8 : intOfZ (size_chunk .Mint64) = 8 := rfl
  refine ⟨h0, by simpa [csize, c8] using hfit, fun i hi => ?_, hw⟩
  have hs := loadbytes_sub h (s := 8 * i) (k := 8) (by omega)
  rw [toMem_drop_take, words_chunk hi] at hs
  have hl := load64_of_bytes (leBytes_lt 8 (f i).toNat) (o := elemOfs .Mint64 base i) (m := m) (b := b)
    (by simp only [elemOfs, csize, c8]; exact hs) (hw i hi).2
  rw [hl, le_leBytes _ _ (by have := (f i).isLt; simpa using this)]

theorem bv64_toNat_repr (x : BitVec 64) : bv64 (Int64.repr (zOfInt x.toNat)) = x := by
  rw [bv64_repr, intOfZ_zOfInt]
  apply BitVec.eq_of_toNat_eq
  simp

end NautyVerified.RefineCells.CB
