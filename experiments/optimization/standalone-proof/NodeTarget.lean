import DenseRows
import SplitMemory
import LinkedSearch
import Kraken.Tactics
import Kraken.X64.Parser

namespace NautyVerified.Standalone.NodeTarget

open Std Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
local instance : AddressSize := ⟨.W64⟩

/-- The consecutive setwords of the node's mutable target. -/
def clear (n : Nat) (base : UInt64) (mem : DataMem) : DataMem :=
  match n with
  | 0 => mem
  | k+1 => clear k (base+8) (Mem.storeInt mem base.toBitVec 8 0)

def cursor (p : UInt64) (j : Nat) := p + UInt64.ofNat (8*j)

private theorem cursor_next (p : UInt64) (j : Nat) :
    cursor (p+8) j = cursor p (j+1) := by
  simp only [cursor, show 8*(j+1) = 8+8*j by omega, UInt64.ofNat_add, UInt64.add_assoc]
  rfl

private def writeWord (s : MachineData) (next : MachineData → Effects) : Effects :=
  s.store (s.stringPtr .rdi) s.regs.rax.toBitVec
    (fun t => next (t.stepString .rdi 8))

private theorem advance (s : MachineData) :
    (s.stepString .rdi 8).stepString .rcx (-1) =
      { s with regs := {s.regs with rdi := s.regs.rdi + 8, rcx := s.regs.rcx - 1} } := by
  simp [MachineData.stepString, address_size, Reg64s.get, Reg64s.set, Reg.base, Reg.offset,
    Width.bits, BitVec.take, BitVec.drop, Reg64s.get64, Reg64s.set64]
  apply UInt64.toBitVec_inj.mp
  change s.regs.rcx.toBitVec + 18446744073709551615#64 = s.regs.rcx.toBitVec - 1#64
  rw [BitVec.sub_eq_add_neg]
  rfl

private theorem fill (s : MachineData) (n : Nat) (post : MachineState → Prop)
    (next : MachineData → Effects) (count : s.regs.rcx = .ofNat n) (zero : s.regs.rax = 0)
    (room : ∀ j < n, ∃ old, Mem.loadInt s.dmem (cursor s.regs.rdi j).toBitVec 8 = some old)
    (apart : ∀ j < n, ∀ k < n, j < k → ByteDisjoint (cursor s.regs.rdi k).toBitVec 8
      (cursor s.regs.rdi j).toBitVec 8)
    (cont : ∀ t : MachineData, t.regs = {s.regs with rdi := cursor s.regs.rdi n, rcx := 0} →
      t.dmem = clear n s.regs.rdi s.dmem → (next t).All post) :
    (MachineData.repeatString writeWord n s next).All post := by
  induction n generalizing s with
  | zero =>
    apply cont s
    · cases s with
      | mk regs zmms flags df mem =>
        cases regs
        simp_all [cursor]
    · rfl
  | succ k ih =>
    obtain ⟨old, mapped⟩ := room 0 (by omega)
    simp [cursor] at mapped
    simp only [MachineData.repeatString, writeWord, MachineData.store, MachineData.stringPtr,
      Reg64s.get, Reg.base, Reg.offset, address_size, Width.bits, Width.bytes,
      Reg64s.get64, BitVec.drop, BitVec.take, BitVec.setWidth_eq,
      Kraken.Effects.All_require_write_access]
    simp only [BitVec.extractLsb'_eq_self, mapped]
    rw [advance]
    apply ih
    · change s.regs.rcx - 1 = .ofNat k
      rw [count, UInt64.ofNat_add]
      change UInt64.ofNat k + 1 - 1 = _
      simp
    · exact zero
    · intro j hj
      have v := room (j+1) (by omega)
      change ∃ old, Mem.loadInt (Mem.storeInt s.dmem s.regs.rdi.toBitVec 8 _)
        (cursor (s.regs.rdi+8) j).toBitVec 8 = some old
      rw [cursor_next, load_store_other]
      · exact v
      · simpa [cursor] using apart 0 (by omega) (j+1) (by omega) (by omega)
    · intro j hj l hl less
      change ByteDisjoint (cursor (s.regs.rdi+8) l).toBitVec 8 (cursor (s.regs.rdi+8) j).toBitVec 8
      simpa only [cursor_next] using apart (j+1) (by omega) (l+1) (by omega) (by omega)
    · intro t regs mem
      apply cont t
      · rw [regs]
        change {s.regs with rdi := cursor (s.regs.rdi+8) k, rcx := 0} = _
        rw [cursor_next]
      · simpa [clear,zero] using mem

private theorem cleared (base : UInt64) (n : Nat) (mem : DataMem)
    (sep : ∀ j < n, ∀ k < n, j < k → ByteDisjoint (cursor base k).toBitVec 8 (cursor base j).toBitVec 8)
    (i : Nat) (hi : i < n) : Mem.loadInt (clear n base mem) (cursor base i).toBitVec 8 = some 0 := by
  have outside (m : Nat) (p : UInt64) (d : DataMem) (a : BitVec 64)
      (disjoint : ∀ j < m, ByteDisjoint a 8 (cursor p j).toBitVec 8) :
      Mem.loadInt (clear m p d) a 8 = Mem.loadInt d a 8 := by
    induction m generalizing d p with
    | zero => rfl
    | succ k ih =>
      rw [clear, ih, load_store_other]
      · simpa [cursor] using disjoint 0 (by omega)
      · intro j hj
        rw [cursor_next]
        exact disjoint _ (by omega)
  induction n generalizing base mem i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp only [clear]
      rw [outside]
      · simpa [cursor] using load_store_same mem base.toBitVec 8 0 (by decide) (by decide) (by decide)
      · intro j hj
        rw [cursor_next]
        exact fun a ha b hb eq => (sep 0 (by omega) (j+1) (by omega) (by omega)) b hb a ha eq.symm
    | succ i =>
      rw [clear, ← cursor_next]
      apply ih _ _ _ _ (by omega)
      intro u hu v hv lt
      simpa only [cursor_next] using sep (u+1) (by omega) (v+1) (by omega) (by omega)

/-- The linked REP STOSQ before refinement writes every word of the new
    recursive node's target set, including on off-path nodes. -/
private theorem clear_target_at {p : Program} [Kraken.WellFormedLayout p] {i : Nat}
    (step : p[i]? = some ⸨dir| rep stosq ⸩) (s : MachineData) (n : Nat) (fit : n < 2^64)
    (count : s.regs.rcx = .ofNat n) (zero : s.regs.rax = 0) (forward : s.df = false)
    (room : ∀ j < n, ∃ old, Mem.loadInt s.dmem (cursor s.regs.rdi j).toBitVec 8 = some old)
    (apart : ∀ j < n, ∀ k < n, j < k → ByteDisjoint (cursor s.regs.rdi k).toBitVec 8
      (cursor s.regs.rdi j).toBitVec 8) :
    Eventually (step1 p.toExecutable) (fun t => t.pc = p.toExecutable.addrOf (i+1) ∧
      t.data.regs = {s.regs with rdi := cursor s.regs.rdi n, rcx := 0} ∧
      t.data.dmem = clear n s.regs.rdi s.dmem ∧
      ∀ i < n, Mem.loadInt t.data.dmem (cursor s.regs.rdi i).toBitVec 8 = some 0)
      ⟨s, p.toExecutable.addrOf i⟩ := by
  apply step_at step
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.repString, forward,
    Kraken.Effects.All, show (Width.W64 == Width.W32) = false by decide,
    Bool.false_eq_true, ↓reduceIte, address_size, Width.bytes, Width.bits, Bool.and_false,
    Reg64s.get, Reg.base, Reg.offset, Reg64s.get64, BitVec.drop, BitVec.take, BitVec.extractLsb'_eq_self]
  have iterations : s.regs.rcx.toBitVec.toNat = n := by
    rw [count]
    exact Nat.mod_eq_of_lt fit
  rw [iterations]
  apply fill s n _ _ count zero room apart
  intro t regs mem
  apply Eventually.done
  exact ⟨rfl, regs, mem, fun i hi => mem ▸ cleared _ n _ apart i hi⟩

/-- The new target represents the reference empty vertex set before target
    selection, for every word count arising from the harness. -/
theorem node_target_empty (s : MachineData) (vertices m : Nat) (fit : m < 2^32)
    (count : s.regs.rcx = .ofNat m) (zero : s.regs.rax = 0) (forward : s.df = false)
    (room : ∀ j < m, ∃ old, Mem.loadInt s.dmem (cursor s.regs.rdi j).toBitVec 8 = some old) :
    Eventually (step1 executable) (fun t => t.pc = executable.addrOf 635 ∧
      t.data.regs = {s.regs with rdi := cursor s.regs.rdi m, rcx := 0} ∧
      t.data.dmem = clear m s.regs.rdi s.dmem ∧
      DenseRowAt t.data.dmem s.regs.rdi m (VSet.empty : VSet vertices))
      ⟨s, executable.addrOf 634⟩ := by
  have apart : ∀ j < m, ∀ k < m, j < k → ByteDisjoint (cursor s.regs.rdi k).toBitVec 8
      (cursor s.regs.rdi j).toBitVec 8 := by
    intro j hj k hk lt a ha b hb eq
    change s.regs.rdi.toBitVec + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 a =
      s.regs.rdi.toBitVec + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 b at eq
    have off : BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 a =
        BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 b := by bv_omega
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add] at off
    have val := congrArg BitVec.toNat off
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8*k+a < 2^64),
      Nat.mod_eq_of_lt (by omega : 8*j+b < 2^64)] at val
    omega
  apply eventually_weaken _ _ _ _ _ (@clear_target_at search layout 634 rfl s m (by omega) count zero forward room apart)
  intro t data
  refine ⟨data.1, data.2.1, data.2.2.1, ?_⟩
  intro i hi
  simpa [denseRowWord, VSet.toNat_empty, cursor, show (0#64).reverse = 0#64 by decide] using data.2.2.2 i hi

end NautyVerified.Standalone.NodeTarget
