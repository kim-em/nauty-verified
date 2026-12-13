import CellsMem
import Kraken.X64.OmniSemantics
import NautyVerified.Proofs.RefineCells.Model

/-!
# The native contract of `refine_cells`

`CellsNative exe` is what the Kraken proof establishes for the linked bytes of
`refine_cells` (`exe`). From a native entry state, with `RDI` pointing to the
struct and the eleven regions (in the order of `RefineCells.encode`; the last, `posp`, lies
`4(n+2)` bytes past `bucket`'s base) laid out as
`CellsMem` views, pairwise apart, apart from the struct's read-only fields and
from the return-address slot, every execution returns to the pushed address.
It returns `longcode` in `RAX`, preserves `RSP`, the callee-saved registers
and DF, and writes the new contents of the regions given by
`RefineCells.onBytes`, and nothing else.

The CompCert half of the bridge (`CellsBridge.lean`) supplies these hypotheses
from `Abi.AtCall` and turns the conclusion into `Abi.NativeReturn`.
-/

namespace NautyVerified.Hybrid.CellsAsm

/-- The region bytes, as the model's byte lists. -/
def regionBytes (r : Region) : List Nat := (List.range r.2.1).map fun j => (r.2.2 j).toNat

/-- The regions with the new contents `outs`. -/
def written (R : List Region) (outs : List (List Nat)) : List Region :=
  (R.zip outs).map fun (r, o) => (r.1, r.2.1, fun j => UInt8.ofNat (o.getD j 0))

/-- The region lengths for `m` and `n`, in the order of `RefineCells.encode`. -/
def lengths (m n : Nat) : List Nat :=
  [8 * m * n, 4 * n, 4 * n, 4, 4 * n, 8 * m, 8 * m, 4 * (n + 2), 4 * n, 8, 4 * n]

/-- The native contract of the routine `exe`. -/
def CellsNative (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (sa : BitVec 64) (R : List Region)
    (level m n wlo wn : BitVec 32) (lc : BitVec 64) (lc' : Nat) (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    s.data.regs.get64 .rdi = sa →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    -- the struct: nine region pointers, five `int`s and `longcode`
    R.length = 11 →
    (∀ k < 9, Mem.loadInt s.data.dmem (sa + BitVec.ofNat 64 (8 * k)) 8 =
      some (R[k]!.1.toNat : Int)) →
    R[9]!.1 = sa + 92 →
    R[10]!.1 = R[7]!.1 + BitVec.ofNat 64 (4 * (n.toInt.toNat + 2)) →
    Mem.loadInt s.data.dmem (sa + 72) 4 = some (level.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 76) 4 = some (m.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 80) 4 = some (n.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 84) 4 = some (wlo.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 88) 4 = some (wn.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 104) 8 = some (lc.toNat : Int) →
    -- the regions
    R.map (·.2.1) = lengths m.toInt.toNat n.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → ¬ Inside sa 92 a ∧ ¬ Inside (sa + 104) 8 a) →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat) →
    (∀ r ∈ R, r.2.1 < 2 ^ 63) →
    RefineCells.onBytes level.toInt m.toInt n.toInt wlo.toInt wn.toInt lc.toInt (R.map regionBytes) =
      some (lc', outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofNat 64 lc' ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      Holds u.data.dmem (view (written R outs) (s.data.dmem[·]?))) s

end NautyVerified.Hybrid.CellsAsm
