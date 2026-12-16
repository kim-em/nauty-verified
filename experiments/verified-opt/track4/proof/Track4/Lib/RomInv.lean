import Track4.Lib.Memset
import Track4.Syscall
import Track4.Fn.Calloc
import Track4.Fn.Malloc
import Track4.Shared.Lib.RomInv

/-!
# Read-only tables stay readable across the whole process

nauty's `bit[]` tables are in `.rodata` (Kraken's read-only memory `rom`), and loads from them
work only while data memory holds none of their bytes (`Absent`). Kraken-level callees keep both
facts (`eventually_rom`, `Absent.post`), but a callee proved at the process level, such as
`malloc`, `calloc` or `nauty_zalloc` (whose `mmap`s add data memory), says nothing about them, and
its postcondition cannot give them back by separation (`Heap` holds `Junk`).

They hold anyway, for every execution of any image: no step changes `rom`; a store is carried out
only where data memory already holds every byte (`MachineData.store`), so it adds no address;
`read` stores into bytes that are mapped already; and `mmap` returns bytes that are in neither data
nor read-only memory, so not the table's (`InRom`).

* `RomInv r b n s`: `rom = r` and data memory holds none of the `n` bytes at `b`.
* `eventually_romInv`: every process execution keeps `RomInv r b n` when `r` holds the bytes.
* `ProcSpec.romInv`: so any process contract may be strengthened with it, with no change to the
  callee's contract.
* `RomCells.inRom`, `dense_nautilBit_inRom`: tables in the dense image's read-only memory.
* `dense_malloc_romInv`, `dense_calloc_romInv`, `dense_nauty_zalloc_romInv`,
  `dense_nauty_zalloc_cells_romInv`: the allocators' contracts with `RomInv`.
-/

namespace Track4

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense

/-! ## Memory facts -/

/-! ## Effects that keep the invariant -/

/-! ## Executions keep the invariant -/

/-! ## Tables in the dense image's read-only memory -/

theorem mem_of_loadInt {m : DataMem} {a : BitVec 64} {k : Nat} {v : Int}
    (h : Mem.loadInt m a k = some v) : ∀ i < k, a + BitVec.ofNat 64 i ∈ m :=
  mem_of_loadBytes_isSome (by unfold Mem.loadInt at h; cases e : Mem.loadBytes m a k <;> simp_all)

/-- A table of `n` cells of `k` bytes in read-only memory holds its `k * n` bytes. -/
theorem RomCells.inRom {k : Nat} {a : BitVec 64} {vs : Nat → Int} {n : Nat} {rom : DataMem}
    (h : RomCells k a vs n rom) : InRom rom a (k * n) := by
  intro i hi
  have hq : i / k < n := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hi
    · exact (Nat.div_lt_iff_lt_mul hk).2 (by rw [Nat.mul_comm]; exact hi)
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have := mem_of_loadInt (h _ hq) (i % k) (Nat.mod_lt _ hk)
  rwa [cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- nautil.c's `bit[]` is in the dense image's read-only memory. -/
theorem dense_nautilBit_inRom : InRom denseImage.romMem nautilBit 512 :=
  RomCells.inRom dense_nautilBit

/-! ## The allocators keep the invariant -/

open Fn in
/-- `malloc`, keeping `RomInv`. -/
theorem dense_malloc_romInv (b : BitVec 64) (n : Nat) (hb : InRom denseImage.romMem b n)
    (sz : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage denseMalloc ra
      (fun _ t => (SysV.Call 16 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = sz ∧ sz ≤ 2 ^ 40) ∧
        RomInv denseImage.romMem b n t)
      (fun os t os' s => (os' = os ∧ MallocPost sz R ra t s) ∧
        RomInv denseImage.romMem b n s) :=
  ProcSpec.romInv (dense_malloc_spec sz R ra) hb

open Fn in
/-- `calloc`, keeping `RomInv`. -/
theorem dense_calloc_romInv (b : BitVec 64) (n : Nat) (hb : InRom denseImage.romMem b n)
    (cnt size : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage denseCalloc ra
      (fun _ t => (SysV.Call 24 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = cnt ∧
        t.regs.rsi.toNat = size ∧ cnt * size ≤ 2 ^ 40) ∧ RomInv denseImage.romMem b n t)
      (fun os t os' s => (os' = os ∧ ∃ p : Nat, s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧
        p % 16 = 0 ∧ 0 < p ∧ p + cnt * size ≤ 2 ^ 47 ∧
        SysV.Ret 24 (Heap ⋆ (Zeros (cnt * size) (BitVec.ofNat 64 p) ⋆ R)) ra t s) ∧
        RomInv denseImage.romMem b n s) :=
  ProcSpec.romInv (dense_calloc_spec cnt size R ra) hb

open Fn in
/-- `nauty_zalloc`, keeping `RomInv`. -/
theorem dense_nauty_zalloc_romInv (b : BitVec 64) (n : Nat) (hb : InRom denseImage.romMem b n)
    (sz : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage denseNautyZalloc ra
      (fun _ t => (SysV.Call 24 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = sz ∧ sz ≤ 2 ^ 40) ∧
        RomInv denseImage.romMem b n t)
      (fun os t os' s => (os' = os ∧ ∃ p : Nat, s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧
        p % 16 = 0 ∧ 0 < p ∧ p + sz ≤ 2 ^ 47 ∧
        SysV.Ret 24 (Heap ⋆ (Zeros sz (BitVec.ofNat 64 p) ⋆ R)) ra t s) ∧
        RomInv denseImage.romMem b n s) :=
  ProcSpec.romInv (dense_nauty_zalloc_spec sz R ra) hb

open Fn in
/-- `nauty_zalloc(k * c)` as `c` zero cells of `k` bytes, keeping `RomInv`. -/
theorem dense_nauty_zalloc_cells_romInv (b : BitVec 64) (n : Nat)
    (hb : InRom denseImage.romMem b n) (k c : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage denseNautyZalloc ra
      (fun _ t => (SysV.Call 24 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = k * c ∧ k * c ≤ 2 ^ 40) ∧
        RomInv denseImage.romMem b n t)
      (fun os t os' s => (os' = os ∧ ∃ p : Nat, s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧
        p % 16 = 0 ∧ 0 < p ∧ p + k * c ≤ 2 ^ 47 ∧
        SysV.Ret 24 (Heap ⋆ (CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ R)) ra t s) ∧
        RomInv denseImage.romMem b n s) :=
  ProcSpec.romInv (dense_nauty_zalloc_cells k c R ra) hb

end Track4
