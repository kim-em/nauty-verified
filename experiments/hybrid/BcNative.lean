import CellsNative
import NautyVerified.Proofs.BestcellCore.Model

/-!
# The native contract of `bestcell_core`

`BcNative exe` is what the Kraken proof establishes for the linked bytes of `bestcell_core`
(`exe`). From a native entry state, with `RDI` pointing to the struct and the six regions (in
the order of `BestcellCore.encode`: the graph, `lab`, `ptn`, `workperm`, `workset`, `bucket`)
laid out as `CellsMem` views, pairwise apart, apart from the struct's fields and from the
return-address slot, every execution returns to the pushed address. It returns the model's
result in `RAX`, preserves `RSP`, the callee-saved registers and DF, and writes the new
contents of the regions given by `BestcellCore.onBytesZ`, and nothing else.

The struct is `struct nv_bc` (`BestcellCore.fields`): six region pointers at `0, 8, ..., 40`
and the `int`s `level 48, m 52, n 56`. The regions must avoid the fields (`0..59`).
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm

/-- The region lengths for `m` and `n`, in the order of `BestcellCore.encode`. -/
def lengths (m n : Nat) : List Nat := [8 * m * n, 4 * n, 4 * n, 4 * n, 8 * m, 4 * n]

/-- The native contract of the routine `exe`. -/
def BcNative (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (sa : BitVec 64) (R : List Region)
    (level m n : BitVec 32) (res : Int) (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    s.data.regs.get64 .rdi = sa →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    -- the struct: six region pointers and three `int`s
    R.length = 6 →
    (∀ k < 6, Mem.loadInt s.data.dmem (sa + BitVec.ofNat 64 (8 * k)) 8 =
      some (R[k]!.1.toNat : Int)) →
    Mem.loadInt s.data.dmem (sa + 48) 4 = some (level.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 52) 4 = some (m.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 56) 4 = some (n.toNat : Int) →
    -- the regions
    R.map (·.2.1) = lengths m.toInt.toNat n.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → ¬ Inside sa 60 a) →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat) →
    (∀ r ∈ R, r.2.1 < 2 ^ 63) →
    BestcellCore.onBytesZ level.toInt m.toInt n.toInt (R.map regionBytes) = some (res, outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 res ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      Holds u.data.dmem (view (written R outs) (s.data.dmem[·]?))) s

end NautyVerified.Hybrid.BcAsm
