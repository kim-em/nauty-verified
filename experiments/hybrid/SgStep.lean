import SgState
import SgPrograms

/-!
# Stepping `refine_sg_pure`

The program `sgProgram` is decoded from the linked ELF (as `cellsProgram` in `check.sh`).
Every theorem holds for every well-formed layout of it. This module sets up `kstep` for
the routine's AVX moves and memory accesses, as `CellsStep` does for `refine_cells`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

attribute [kstep] AvxOperation.interp MachineData.setAvxReg RegZmms.set RegZmms.get RegZmms.set512
  RegZmms.get512 AvxReg.base

abbrev sg := sgProgram

/-- Execution of the routine from instruction `pc`. -/
abbrev At [Kraken.WellFormedLayout sg] (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 sg.toExecutable) P ⟨s, sg.toExecutable.addrOf pc⟩

theorem ofInt_toNat_w (w : Width) (x : w.type) : (BitVec.ofInt _ (x.toNat : Int) : w.type) = x := by
  cases w <;> exact (by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq])

/-- A load of known bits. The loaded value is stated as a bit vector, so that no
    `Int` arithmetic on it is left for `kstep` to reduce. It is wrapped in `ULift`
    so that `kstep` does not fill it with some local of the same type; the side
    goal is closed with `kread`. -/
@[kspec] theorem loadKnown (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (x : ULift.{1} w.type)
    (hread : Mem.loadInt s.dmem addr w.bytes = some (x.down.toNat : Int)) :
    s.load addr w ret = Kraken.require_access .require_read_access addr (UInt64.ofNat w.bytes)
      (fun _ => ret x.down s) := by
  simp only [MachineData.load, hread, ofInt_toNat_w]

theorem kread {m : DataMem} {a : BitVec 64} {n k : Nat} {x : BitVec k}
    (h : Mem.loadInt m a n = some (x.toNat : Int)) :
    Mem.loadInt m a n = some ((ULift.up.{1} x).down.toNat : Int) := h

@[kspec] theorem storeMapped (s : MachineData) (addr : BitVec 64) (w : Width)
    (v : w.type) (ret : MachineData → Effects) (mapped : (Mem.loadInt s.dmem addr w.bytes).isSome) :
    s.store addr v ret = Kraken.require_access .require_write_access addr (UInt64.ofNat w.bytes)
      (fun _ => ret {s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt}) := by
  obtain ⟨old, read⟩ := Option.isSome_iff_exists.mp mapped
  simp only [MachineData.store, read]

/-! ## Address normal forms -/

theorem mulOfInt (x : BitVec 64) (k : Int) : BitVec.ofInt 64 (x.toInt * k) = x * BitVec.ofInt 64 k := by
  apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_mul, BitVec.toInt_ofInt]

theorem ofInt_nat (k : Nat) : BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 k := BitVec.ofInt_natCast ..

theorem ofNat_mul (i k : Nat) : BitVec.ofNat 64 i * BitVec.ofNat 64 k = BitVec.ofNat 64 (k * i) := by
  rw [BitVec.ofNat_mul, BitVec.mul_comm]

/-- Sign extension of a small 32-bit value. -/
theorem signExtend_ofNat (c : Nat) (h : c < 2 ^ 31) :
    (BitVec.ofNat 32 c).signExtend 64 = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), CellsAsm.toInt_ofNat32 c h, CellsAsm.toInt_ofNat64 c (by omega)]

theorem setWidth_ofNat (c : Nat) (h : c < 2 ^ 32) :
    (BitVec.ofNat 64 c).setWidth 32 = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq; simp

theorem setWidth_ofNat' (c : Nat) (h : c < 2 ^ 32) :
    (BitVec.ofNat 32 c).setWidth 64 = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem ofNat_toNat_u64 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp

theorem zero_bv (w : Nat) : BitVec.zero w = 0#w := rfl

/-- Normalize the terms `kstep` leaves: let-bound address sizes, register reads and
    address arithmetic, plus the given facts. -/
syntax "knorm" "[" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| knorm [$args,*]) => `(tactic| simp (config := { zetaDelta := true }) only
      [BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt, mulOfInt, BitVec.setWidth_eq, Int64.toInt_zero,
       BitVec.add_zero, BitVec.ofInt_ofNat, Int.cast_ofNat_Int, ofNat_mul, Nat.shiftRight_zero,
       BitVec.ofNat_toNat, ofNat_toNat_u64, zero_bv, $args,*])

/-- The state after a block: the next instruction and the exact machine data. -/
def Post [Kraken.WellFormedLayout sg] (K : Nat) (r : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool)
    (st : MachineState) : Prop :=
  st.pc = sg.toExecutable.addrOf K ∧ st.data.regs = r ∧ st.data.zmms = z ∧ st.data.dmem = m ∧
    st.data.df = df

/-- A 64-bit register image of a 128-bit move. -/
abbrev vx (x : BitVec 64) : BitVec 512 := BitVec.setWidth 512 (BitVec.setWidth 128 x)

theorem vx_low (x : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 128 (vx x)) = x := by
  simp only [vx]; apply BitVec.eq_of_toNat_eq; simp

theorem ofInt_toNat (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofInt_toNat32 (x : BitVec 32) : BitVec.ofInt 32 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem sext_ofInt (c : Nat) (h : c < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (c : Int)) = BitVec.ofNat 64 c := by
  rw [BitVec.ofInt_natCast, signExtend_ofNat c h]

theorem uint64_ext {a b : UInt64} (h : a.toBitVec = b.toBitVec) : a = b := UInt64.toBitVec_inj.mp h

/-- Close a block: the post holds of the final state, register by register. -/
macro "kfin" : tactic => `(tactic| (
  refine Eventually.done _ ⟨rfl, ?_, ?_, rfl, rfl⟩ <;>
  (try simp only [Reg64s.mk.injEq, RegZmms.mk.injEq, true_and, and_true]) <;>
  (try and_intros) <;> (try apply uint64_ext) <;> (try simp only [UInt64.toBitVec_ofBitVec]) <;>
  (try rw [BitVec.ofNat_add]) <;> (try bv_omega)))

/-- Hide the status flags (the last let-bound local) behind a variable, so that
    `kstep` does not try to evaluate a branch condition; `rw [← h]` restores it. -/
syntax "khide" ident : tactic
macro_rules
  | `(tactic| khide $h) => `(tactic| (rename_i st; obtain ⟨S, $h⟩ : ∃ S, st = S := ⟨_, rfl⟩; rw [$h:ident]))

/-- Sequencing a block with what follows it. -/
theorem At.seq [Kraken.WellFormedLayout sg] {pc K : Nat} {s : MachineData} {r : Reg64s} {z : RegZmms}
    {m : DataMem} {df : Bool} {P : MachineState → Prop} (h1 : At pc s (Post K r z m df))
    (h2 : ∀ d : MachineData, d.regs = r → d.zmms = z → d.dmem = m → d.df = df → At K d P) :
    At pc s P := by
  unfold At at *
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨d, pc'⟩ ⟨hpc, hr, hz, hm, hdf⟩
  simp only at hpc hr hz hm hdf
  subst hpc
  exact h2 d hr hz hm hdf

end NautyVerified.Hybrid.SgAsm
