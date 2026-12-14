import CellsNative
import NautyVerified.Proofs.Sparse.BestcellSgCore.Model

/-!
# The native contract of `bestcell_sg_core`

`BsNative exe` is what the Kraken proof establishes for the linked bytes of
`bestcell_sg_core` (`exe`). From a native entry state, with `RDI` pointing to the struct
`nv_bcsg` and the nine regions (in the order of `BestcellSgCore.encode`: `v`, `d`, `e`,
`lab`, `ptn`, `w1 .. w4`) laid out as `CellsMem` views, pairwise apart, apart from the
struct's fields and from the return-address slot, every execution returns to the pushed
address. It returns the model's result in `RAX`, preserves `RSP`, the callee-saved registers
and DF, and writes the new contents of the regions given by `BestcellSgCore.onBytes`, and
nothing else.

The struct is `struct nv_bcsg` (`BestcellSgCore.fields`): nine region pointers at
`0, 8, ..., 64`, the `size_t` `elen` at `72` and the `int`s `level 80, n 84`. The regions
must avoid the fields (`0..87`).
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse

/-- The region lengths for `elen` and `n`, in the order of `BestcellSgCore.encode`. -/
def lengths (elen n : Nat) : List Nat :=
  [8 * n, 4 * n, 4 * elen, 4 * n, 4 * n, 4 * n, 4 * n, 4 * n, 4 * n]

/-- The native contract of the routine `exe`. -/
def BsNative (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (sa : BitVec 64) (R : List Region)
    (elen : BitVec 64) (level n : BitVec 32) (res : Int) (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    s.data.regs.get64 .rdi = sa →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    -- the struct: nine region pointers, a `size_t` and two `int`s
    R.length = 9 →
    (∀ k < 9, Mem.loadInt s.data.dmem (sa + BitVec.ofNat 64 (8 * k)) 8 =
      some (R[k]!.1.toNat : Int)) →
    Mem.loadInt s.data.dmem (sa + 72) 8 = some (elen.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 80) 4 = some (level.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 84) 4 = some (n.toNat : Int) →
    -- the regions
    R.map (·.2.1) = lengths elen.toInt.toNat n.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → ¬ Inside sa 88 a) →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat) →
    (∀ r ∈ R, r.2.1 < 2 ^ 64) →
    BestcellSgCore.onBytes elen.toInt level.toInt n.toInt (R.map regionBytes) = some (res, outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 res ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      Holds u.data.dmem (view (written R outs) (s.data.dmem[·]?))) s

end NautyVerified.Hybrid.BsAsm
