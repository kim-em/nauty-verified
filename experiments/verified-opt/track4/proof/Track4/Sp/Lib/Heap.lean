import Track4.Lib.Cells
import Kraken.X64.Stack
import Kraken.SeparationTactics
import Track4.Mem

/-!
# Bytes and the heap

Byte-level memory predicates shared by `memset`, `memcpy`, `malloc` and `calloc`, and the heap
predicate `Heap` that every allocating contract threads through.

* `Prefix bs d i`: the first `i` of the bytes `bs` are at `d`, and the remaining
  `bs.length - i` bytes from `d + i` are owned (contents unknown). `memset` and `memcpy` fill a
  buffer by advancing `i` (`Prefix.store`).
* `CellsAt.eq_bytes`: an array of cells is its bytes; `CellsAt.zeros`: zero bytes are an array of
  zero cells of any width dividing their length.
* `Heap`: the allocator's state (`arena`, `arena_end` in `.bss`, and the unused tail of the
  current chunk as owned bytes). `Heap.init` gives it from the two zeroed `.bss` cells.
-/

namespace Track4.Sp

open Std Std.ExtHashMap
open Kraken.Stack (Owned)

/-! ## Byte lists -/

theorem eqAt_append (bs1 bs2 : List UInt8) (a : BitVec 64) (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    Eq ((bs1 ++ bs2).At a) = Eq (bs1.At a) ⋆ Eq (bs2.At (a + BitVec.ofNat 64 bs1.length)) :=
  Mem.At_append_sep bs1 bs2 a h

theorem ofNat_add_add (a : BitVec 64) (i k : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (i + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem Owned.of_eq {bs : List UInt8} {a : BitVec 64} {m : Mem 64} (h : Eq (bs.At a) m) :
    Owned bs.length a m := ⟨bs, rfl, h⟩

theorem Owned.of_sep_eq {bs : List UInt8} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {n : Nat} (hn : bs.length = n) (h : m =⋆ Eq (bs.At a) ⋆ R) : m =⋆ Owned n a ⋆ R :=
  sep_mono (fun _ hx => ⟨bs, hn, hx⟩) (fun _ h => h) h

/-- The window `[a + i, a + i + k)` of the bytes at `a`, with a frame. -/
theorem eqAt_window (bs : List UInt8) (a : BitVec 64) (i k : Nat) (hik : i + k ≤ bs.length)
    (hn : bs.length ≤ 2 ^ 64) :
    Eq (bs.At a) = Eq (((bs.drop i).take k).At (a + BitVec.ofNat 64 i)) ⋆
      (Eq ((bs.take i).At a) ⋆ Eq ((bs.drop (i + k)).At (a + BitVec.ofNat 64 (i + k)))) := by
  have h1 : bs = bs.take i ++ ((bs.drop i).take k ++ bs.drop (i + k)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hti : (bs.take i).length = i := by simp; omega
  have htk : ((bs.drop i).take k).length = k := by simp; omega
  conv => lhs; rw [h1]
  rw [eqAt_append _ _ _ (by simp; omega), hti,
    eqAt_append _ _ _ (by simp; omega), htk, ofNat_add_add, sep_comm_l]

/-! ## Filling a buffer -/

/-- The first `i` of the bytes `bs` at `d`, and the rest of `bs.length` bytes from `d` owned. -/
def Prefix (bs : List UInt8) (d : BitVec 64) (i : Nat) : Mem 64 → Prop :=
  Eq ((bs.take i).At d) ⋆ Owned (bs.length - i) (d + BitVec.ofNat 64 i)

theorem Prefix.start (bs : List UInt8) (d : BitVec 64) :
    Owned bs.length d = Prefix bs d 0 := by
  have he : (Eq (∅ : Mem 64)) = emp := by funext m; simp [emp, eq_comm]
  simp [Prefix, List.At, he, emp_sep]

theorem Prefix.start' {n : Nat} {bs : List UInt8} (d : BitVec 64) (h : bs.length = n) :
    Owned n d = Prefix bs d 0 := h ▸ Prefix.start bs d

theorem Prefix.done (bs : List UInt8) (d : BitVec 64) :
    Prefix bs d bs.length = Eq (bs.At d) := by
  simp [Prefix, sep_emp]

/-- Store the next `k` bytes of `bs` at `d + i`: the store sees `k` owned bytes there, and
afterwards the prefix is `i + k` long. -/
theorem Prefix.store {bs : List UInt8} {d : BitVec 64} {i k : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ Prefix bs d i ⋆ R) (hik : i + k ≤ bs.length)
    (hn : bs.length ≤ 2 ^ 64) :
    ∃ old : List UInt8, old.length = k ∧ ∃ F : Mem 64 → Prop,
      (m =⋆ Eq (old.At (d + BitVec.ofNat 64 i)) ⋆ F) ∧
      ∀ m', (m' =⋆ Eq (((bs.drop i).take k).At (d + BitVec.ofNat 64 i)) ⋆ F) →
        m' =⋆ Prefix bs d (i + k) ⋆ R := by
  unfold Prefix at h ⊢
  rw [show bs.length - i = k + (bs.length - (i + k)) by omega,
    Owned.split k _ _ (by omega), ofNat_add_add] at h
  have h' : m =⋆ Owned k (d + BitVec.ofNat 64 i) ⋆
      (Eq ((bs.take i).At d) ⋆ Owned (bs.length - (i + k)) (d + BitVec.ofNat 64 (i + k)) ⋆ R) := by
    ecancel
  obtain ⟨old, hl, hm⟩ := Owned.elim h'
  refine ⟨old, hl, _, hm, fun m' hm' => ?_⟩
  rw [List.take_add, eqAt_append _ _ _ (by simp; omega),
    show (bs.take i).length = i by simp; omega]
  ecancel

/-- Move the address of a separated byte block along an equation (to feed `kstep`'s `h_mem`). -/
theorem sep_at_eq {bs : List UInt8} {a b : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (hab : a = b) : m =⋆ Eq (bs.At b) ⋆ F := hab ▸ h

/-- The `k` bytes at `d + i` of a prefix being filled are owned, for `kstep`'s `h_mem`. -/
theorem Prefix.owned {bs : List UInt8} {d : BitVec 64} {i k : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ Prefix bs d i ⋆ R) (hik : i + k ≤ bs.length)
    (hn : bs.length ≤ 2 ^ 64) :
    ∃ old : List UInt8, old.length = k ∧ ∃ F : Mem 64 → Prop,
      m =⋆ Eq (old.At (d + BitVec.ofNat 64 i)) ⋆ F :=
  let ⟨old, hl, F, hm, _⟩ := Prefix.store h hik hn
  ⟨old, hl, F, hm⟩

/-- Storing the next `k` bytes of `bs` at `d + i` advances the prefix. -/
theorem Prefix.step {bs : List UInt8} {d : BitVec 64} {i k : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ Prefix bs d i ⋆ R) (hik : i + k ≤ bs.length)
    (hn : bs.length ≤ 2 ^ 64) {addr : BitVec 64} (haddr : addr = d + BitVec.ofNat 64 i) {v : Int}
    (hv : Int.toBytes k v = (bs.drop i).take k) :
    Mem.storeInt m addr k v =⋆ Prefix bs d (i + k) ⋆ R := by
  obtain ⟨old, hl, F, hm, hk⟩ := Prefix.store h hik hn
  subst haddr
  apply hk
  rw [← hv]
  exact Mem.storeInt_sep _ k old F m ⟨hm, hl⟩ v

theorem drop_take_replicate {n i k : Nat} (c : UInt8) (h : i + k ≤ n) :
    ((List.replicate n c).drop i).take k = List.replicate k c := by
  rw [List.drop_replicate, List.take_replicate]; congr 1; omega

/-! ## Repeated bytes -/

/-- `1 + 256 + … + 256^(n-1)`. -/
def byteOnes : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + 256 * byteOnes n

theorem toBytes_ones (c : Nat) (hc : c < 256) :
    ∀ n, Int.toBytes n ((c * byteOnes n : Nat) : Int) = List.replicate n c.toUInt8
  | 0 => rfl
  | n + 1 => by
    rw [Int.toBytes, List.replicate_succ, ← toBytes_ones c hc n]
    have e : c * byteOnes (n + 1) = c + 256 * (c * byteOnes n) := by
      rw [show byteOnes (n+1) = 1 + 256 * byteOnes n from rfl, Nat.mul_add, Nat.mul_one,
        Nat.mul_left_comm]
    rw [e]
    generalize c * byteOnes n = q
    have h1 : (((c + 256 * q : Nat) : Int).take 8).toNat = c := by
      rw [Int.take, show (2:Int)^8 = 256 by rfl]; omega
    have h2 : ((c + 256 * q : Nat) : Int) / 256 = (q : Int) := by omega
    rw [h1, h2]

/-- The bytes of a bit vector of `n` bytes depend only on its value as a natural number. -/
theorem toBytes_toInt {n : Nat} (v : BitVec (8 * n)) :
    Int.toBytes n v.toInt = Int.toBytes n (v.toNat : Int) := by
  rw [← Int.toBytes_emod n v.toInt, ← Int.toBytes_emod n (v.toNat : Int)]
  congr 1
  simp only [Int.take]
  rw [BitVec.toInt_eq_toNat_bmod]
  simp only [Int.bmod]
  split <;> simp

theorem toBytes_replicate {n : Nat} (v : BitVec (8 * n)) (c : UInt8)
    (h : v.toNat = c.toNat * byteOnes n) :
    Int.toBytes n v.toInt = List.replicate n c := by
  rw [toBytes_toInt, h, toBytes_ones _ c.toNat_lt n]; congr 1; exact UInt8.ofNat_toNat

theorem toBytes_zero : ∀ n, Int.toBytes n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by rw [Int.toBytes]; simp [toBytes_zero n]; rfl

/-! ## Arrays of cells as bytes -/

/-- The bytes of `n` cells of `k` bytes. -/
def cellBytes (k : Nat) (vs : Nat → Int) : Nat → List UInt8
  | 0 => []
  | n + 1 => cellBytes k vs n ++ Int.toBytes k (vs n)

theorem cellBytes_length (k : Nat) (vs : Nat → Int) : ∀ n, (cellBytes k vs n).length = k * n
  | 0 => rfl
  | n + 1 => by simp [cellBytes, cellBytes_length k vs n, Int.toBytes_length, Nat.mul_succ]

/-- An array of cells is its bytes. -/
theorem CellsAt.eq_bytes (k : Nat) (a : BitVec 64) (vs : Nat → Int) :
    ∀ n, k * n ≤ 2 ^ 64 → CellsAt k a vs n = Eq ((cellBytes k vs n).At a)
  | 0, _ => by
    funext m; simp [CellsAt, cellBytes, emp, List.At]
  | n + 1, h => by
    rw [CellsAt, CellsAt.eq_bytes k a vs n (by rw [Nat.mul_succ] at h; omega), cellBytes,
      eqAt_append _ _ _ (by rw [cellBytes_length, Int.toBytes_length, ← Nat.mul_succ]; exact h),
      cellBytes_length]
    rfl

theorem cellBytes_zero (k : Nat) : ∀ n, cellBytes k (fun _ => 0) n = List.replicate (k * n) 0
  | 0 => rfl
  | n + 1 => by
    rw [cellBytes, cellBytes_zero k n, toBytes_zero, Nat.mul_succ, List.replicate_append_replicate]

/-- `n` zero bytes at `a`. -/
def Zeros (n : Nat) (a : BitVec 64) : Mem 64 → Prop := Eq ((List.replicate n 0).At a)

/-- Zero bytes are an array of zero cells, of any cell width. -/
theorem CellsAt.zeros (k n : Nat) (a : BitVec 64) (h : k * n ≤ 2 ^ 64) :
    Zeros (k * n) a = CellsAt k a (fun _ => 0) n := by
  rw [CellsAt.eq_bytes k a _ n h, cellBytes_zero]; rfl

/-- Zero bytes are an array of zero cells, for a width dividing the length. -/
theorem CellsAt.zeros_of_dvd {k sz : Nat} (a : BitVec 64) (_hk : 0 < k) (hd : k ∣ sz)
    (h : sz ≤ 2 ^ 64) :
    Zeros sz a = CellsAt k a (fun _ => 0) (sz / k) := by
  rw [← CellsAt.zeros k (sz / k) a (by rw [Nat.mul_div_cancel' hd]; exact h),
    Nat.mul_div_cancel' hd]

/-- An array of cells is owned bytes. -/
theorem CellsAt.owned_sep {k : Nat} {a : BitVec 64} {vs : Nat → Int} {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hkn : k * n ≤ 2 ^ 64) (h : m =⋆ CellsAt k a vs n ⋆ R) :
    m =⋆ Owned (k * n) a ⋆ R := by
  rw [CellsAt.eq_bytes k a vs n hkn] at h
  exact Owned.of_sep_eq (cellBytes_length k vs n) h

/-! ## The heap -/

/-- The address of `freestanding.c`'s `static unsigned char *arena` (in `.bss`). -/
def arenaAddr : BitVec 64 := 0x414140#64

/-- The address of `static unsigned char *arena_end` (in `.bss`). -/
def arenaEndAddr : BitVec 64 := 0x414138#64

/-- Memory the allocator has given up for good: the tails of earlier chunks and the padding
of blocks. It holds anything. -/
def Junk : Mem 64 → Prop := fun _ => True

/-- The allocator with `arena = a` and `arena_end = e`: the two pointers, the unused rest
`[a, e)` of the current chunk as owned bytes, and junk. -/
def HeapAt (a e : Nat) : Mem 64 → Prop :=
  cell 8 arenaAddr (a : Int) ⋆ cell 8 arenaEndAddr (e : Int) ⋆
    Owned (e - a) (BitVec.ofNat 64 a) ⋆ Junk

/-- The allocator's state: `arena ≤ arena_end ≤ 2^47`, `arena` 16-byte aligned, and
`arena = 0` only before the first chunk (when `arena_end = 0` too). -/
def Heap : Mem 64 → Prop := fun m =>
  ∃ a e : Nat, a ≤ e ∧ e ≤ 2 ^ 47 ∧ a % 16 = 0 ∧ (a = 0 → e = 0) ∧ HeapAt a e m

theorem Junk.absorb {P : Mem 64 → Prop} {m : Mem 64} (_h : (Junk ⋆ P) m) : Junk m := trivial

theorem Junk.emp {m : Mem 64} : Junk m := trivial

theorem sep_junk {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : (P ⋆ Junk) m := by
  rw [← sep_emp P] at h
  exact sep_mono (fun _ h => h) (fun _ _ => trivial) h

theorem HeapAt.absorb {a e : Nat} {P : Mem 64 → Prop} {m : Mem 64} (h : (HeapAt a e ⋆ P) m) :
    HeapAt a e m := by
  unfold HeapAt at h ⊢
  rw [sep_assoc] at h
  exact sep_mono (fun _ h => h) (fun _ h => Junk.absorb h) h

/-- The heap of the entry state: both pointers zero (`.bss`), nothing owned. -/
theorem Heap.init {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ cell 8 arenaAddr 0 ⋆ cell 8 arenaEndAddr 0 ⋆ R) : m =⋆ Heap ⋆ R := by
  refine sep_mono (fun m hm => ⟨0, 0, Nat.le_refl _, by decide, rfl, fun _ => rfl, ?_⟩)
    (fun _ h => h) h
  unfold HeapAt
  simp only [Nat.sub_self, Owned.zero, sep_emp]
  exact sep_junk hm

/-- The heap absorbs any memory handed back to it (`free` is a no-op). -/
theorem Heap.absorb {P R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ Heap ⋆ P ⋆ R) :
    m =⋆ Heap ⋆ R := by
  refine sep_mono (fun m hm => ?_) (fun _ h => h) h
  obtain ⟨m1, m2, hu, hd, ⟨a, e, h1, h2, h3, h4, hA⟩, hP⟩ := hm
  exact ⟨a, e, h1, h2, h3, h4, HeapAt.absorb ⟨m1, m2, hu, hd, hA, hP⟩⟩

/-- Storing zeros over `len` bytes the memory does not hold (as `mmap` does) adds them as a
separate part. -/
theorem storeZeros_fresh {m : Mem 64} {a len : Nat} {P : Mem 64 → Prop} (hm : m =⋆ P)
    (hfresh : ∀ i < len, m.get? (BitVec.ofNat 64 (a + i)) = none) :
    Mem.storeBytes m (BitVec.ofNat 64 a) (List.replicate len 0) =⋆
      Zeros len (BitVec.ofNat 64 a) ⋆ P := by
  refine storeBytes_fresh hm fun k hk hkm => ?_
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).1 hk
  rw [List.length_replicate] at hi
  have := hfresh i hi
  rw [← BitVec.ofNat_add] at hkm
  exact (_root_.getElem?_eq_none_iff m _).mp this hkm

/-! ## Allocating -/

/-- A cell holding a 64-bit value stored as a signed integer holds its natural value. -/
theorem cell_toInt (A : BitVec 64) (x : BitVec 64) {n : Nat} (hx : x.toNat = n) :
    cell 8 A x.toInt = cell 8 A (n : Int) := by
  unfold cell
  rw [toBytes_toInt (n := 8) x, hx]

theorem sep_absorb {P Q J : Mem 64 → Prop} {m : Mem 64} (hJ : ∀ m, J m) (h : m =⋆ P ⋆ Q) :
    m =⋆ J ⋆ Q :=
  sep_mono (fun m _ => hJ m) (fun _ h => h) h

theorem deep_absorb {X1 X2 X3 P Q J : Mem 64 → Prop} {m : Mem 64} (hJ : ∀ m, J m)
    (h : m =⋆ X1 ⋆ (X2 ⋆ (X3 ⋆ (P ⋆ Q)))) : m =⋆ X1 ⋆ (X2 ⋆ (X3 ⋆ (J ⋆ Q))) :=
  sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
    sep_mono (fun _ h => h) (fun _ h => sep_absorb hJ h) h) h) h

/-- `len` owned bytes at `p` are `sz` bytes, then `size - sz`, then the rest from `p + size`. -/
theorem Owned.carve (len sz size p : Nat) (hs : sz ≤ size) (hl : size ≤ len) (h64 : len ≤ 2 ^ 64) :
    Owned len (BitVec.ofNat 64 p) = Owned sz (BitVec.ofNat 64 p) ⋆
      (Owned (size - sz) (BitVec.ofNat 64 (p + sz)) ⋆ Owned (len - size) (BitVec.ofNat 64 (p + size))) := by
  conv => lhs; rw [show len = sz + ((size - sz) + (len - size)) by omega]
  rw [Owned.split sz ((size - sz) + (len - size)) _ (by omega),
    Owned.split (size - sz) (len - size) _ (by omega), ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    show p + sz + (size - sz) = p + size by omega]

/-- Taking `size ≥ sz` bytes from the current chunk: the cell `arena` is separate, and storing
`a + size` there gives the heap and the first `sz` bytes. -/
theorem HeapAt.alloc {a e sz size : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ HeapAt a e ⋆ R) (hs : sz ≤ size) (hse : a + size ≤ e) (he : e ≤ 2 ^ 47) :
    ∃ F : Mem 64 → Prop, (m =⋆ cell 8 arenaAddr (a : Int) ⋆ F) ∧
      ∀ m', (m' =⋆ cell 8 arenaAddr ((a + size : Nat) : Int) ⋆ F) →
        m' =⋆ HeapAt (a + size) e ⋆ (Owned sz (BitVec.ofNat 64 a) ⋆ R) := by
  unfold HeapAt at h ⊢
  generalize hJ : Junk = J at h ⊢
  have hJt : ∀ m, J m := fun m => hJ ▸ trivial
  rw [Owned.carve (e - a) sz size a hs (by omega) (by omega),
    show e - a - size = e - (a + size) by omega] at h
  refine ⟨cell 8 arenaEndAddr (e : Int) ⋆ (Owned sz (BitVec.ofNat 64 a) ⋆
    (Owned (size - sz) (BitVec.ofNat 64 (a + sz)) ⋆
      (Owned (e - (a + size)) (BitVec.ofNat 64 (a + size)) ⋆ (J ⋆ R)))), by ecancel, fun m' hm' => ?_⟩
  have h3 : m' =⋆ cell 8 arenaAddr ((a + size : Nat) : Int) ⋆ (cell 8 arenaEndAddr (e : Int) ⋆
      (Owned (e - (a + size)) (BitVec.ofNat 64 (a + size)) ⋆
        ((Owned (size - sz) (BitVec.ofNat 64 (a + sz)) ⋆ J) ⋆ (Owned sz (BitVec.ofNat 64 a) ⋆ R)))) := by
    ecancel
  simpa only [sep_assoc] using deep_absorb hJt h3

/-- A fresh chunk of `len` zero bytes at `p` replaces the current one: the two cells are
separate, and storing `p + len` and `p + size` there gives the heap and the first `sz` bytes. -/
theorem HeapAt.refill {a e p len sz size : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Zeros len (BitVec.ofNat 64 p) ⋆ (HeapAt a e ⋆ R)) (hs : sz ≤ size)
    (hl : size ≤ len) (hp : p + len ≤ 2 ^ 47) :
    ∃ F : Mem 64 → Prop, (m =⋆ cell 8 arenaEndAddr (e : Int) ⋆ (cell 8 arenaAddr (a : Int) ⋆ F)) ∧
      ∀ m', (m' =⋆ cell 8 arenaEndAddr ((p + len : Nat) : Int) ⋆
          (cell 8 arenaAddr ((p + size : Nat) : Int) ⋆ F)) →
        m' =⋆ HeapAt (p + size) (p + len) ⋆ (Owned sz (BitVec.ofNat 64 p) ⋆ R) := by
  have h0 : m =⋆ Owned len (BitVec.ofNat 64 p) ⋆ (HeapAt a e ⋆ R) :=
    Owned.of_sep_eq (List.length_replicate ..) h
  unfold HeapAt at h0 ⊢
  generalize hJ : Junk = J at h0 ⊢
  have hJt : ∀ m, J m := fun m => hJ ▸ trivial
  rw [Owned.carve len sz size p hs hl (by omega)] at h0
  rw [show p + len - (p + size) = len - size by omega]
  refine ⟨Owned sz (BitVec.ofNat 64 p) ⋆ (Owned (size - sz) (BitVec.ofNat 64 (p + sz)) ⋆
    (Owned (len - size) (BitVec.ofNat 64 (p + size)) ⋆
      (Owned (e - a) (BitVec.ofNat 64 a) ⋆ (J ⋆ R)))), by ecancel, fun m' hm' => ?_⟩
  have h3 : m' =⋆ cell 8 arenaAddr ((p + size : Nat) : Int) ⋆
      (cell 8 arenaEndAddr ((p + len : Nat) : Int) ⋆
      (Owned (len - size) (BitVec.ofNat 64 (p + size)) ⋆
        ((Owned (size - sz) (BitVec.ofNat 64 (p + sz)) ⋆ (Owned (e - a) (BitVec.ofNat 64 a) ⋆ J)) ⋆
          (Owned sz (BitVec.ofNat 64 p) ⋆ R)))) := by
    ecancel
  simpa only [sep_assoc] using deep_absorb hJt h3

/-- A heap with a nonzero, aligned `arena`. -/
theorem Heap.intro {a e : Nat} {P : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ HeapAt a e ⋆ P)
    (hae : a ≤ e) (he : e ≤ 2 ^ 47) (ha : a % 16 = 0) (hpos : 0 < a) : m =⋆ Heap ⋆ P :=
  sep_mono (fun _ h => ⟨a, e, hae, he, ha, fun h => by omega, h⟩) (fun _ h => h) h

/-- The invariants and state of a heap. -/
theorem Heap.elim {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ Heap ⋆ R) :
    ∃ a e : Nat, a ≤ e ∧ e ≤ 2 ^ 47 ∧ a % 16 = 0 ∧ (a = 0 → e = 0) ∧ (m =⋆ HeapAt a e ⋆ R) :=
  let ⟨x, y, hu, hd, ⟨a, e, h1, h2, h3, h4, hA⟩, hy⟩ := h
  ⟨a, e, h1, h2, h3, h4, x, y, hu, hd, hA, hy⟩

end Track4.Sp
