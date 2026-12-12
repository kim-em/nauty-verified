import Track4.Lib.Nauty
import Track4.Fn.DenseNextelement
import Track4.Fn.IOInit
import NautyVerified.Spec.Setwords
import HexGraphIso.Nauty.Cert.Translator
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `isautom`

`isautom(g, perm, digraph, m, n)` (naugraph.c): for an undirected graph (`digraph = FALSE`),
whether `perm` maps every edge `{i, pos}` with `i < pos` to an edge. Row `i` is scanned with
`nextelement`; the bit `perm[pos]` of row `perm[i]` is tested against naugraph.c's `bit[]`
table, in read-only memory. The result is HexGraphIso's `isautom ⟨rows⟩ perm`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn

open Track4.Dense

/-- `isautom`, decoded from the dense ELF (chunk 44, 0x4078a0..0x407980). -/
def isautomProg : Program := [
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 40))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 4 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L407943"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 3))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.label "L4078e2"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 4 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.r15, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4294967295))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.imul none (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmovcc (CondCode.z) (Reg.low (Reg64.rdx) (Width.W32)) (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L407923") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 3))),
  (Kraken.Directive.label "L407900"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r13)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rcx, scale := Width.W64 }, disp := ConstExpr.int64 4250528 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L407960"))),
  (Kraken.Directive.label "L407923"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-8253)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ns) "L407900"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L4078e2"))),
  (Kraken.Directive.label "L407943"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 40))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 9))),
  (Kraken.Directive.label "L407960"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 40))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 11))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 4)))]

/-! ## The pure specification

`RowOK` and `isautom_iff_rows` are NautyVerified's (`Proofs/Isautom/Scan.lean`,
`Proofs/Isautom/Satisfies.lean`), copied here because those modules depend on CompCert. -/

open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open NautyVerified.Proofs.Nextelement (InSet NextSpec)
open Hex.GraphIso.Nauty (VSet)

namespace Iso

/-- Row `v` maps into row `perm[v]` at every member above `v` (NautyVerified's `RowOK`). -/
def RowOK {n : Nat} (rows : Array (VSet n)) (perm : Array Nat) (v : Nat) : Prop :=
  ∀ pos, rows[v]!.mem pos = true → v < pos → rows[perm[v]!]!.mem perm[pos]! = true

theorem isautom_iff_rows {n : Nat} (rows : Array (VSet n)) (perm : Array Nat) :
    Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm = true ↔ ∀ i < n, RowOK rows perm i := by
  rw [Hex.GraphIso.Nauty.isautom_iff]
  constructor
  · intro h i hi pos hm hlt
    exact h i hi pos (VSet.mem_toList.2 hm) hlt
  · intro h i hi pos hm hlt
    exact h i hi pos (VSet.mem_toList.1 hm) hlt

theorem inSet_iff {n M v : Nat} {ws : Nat → BitVec 64} {s : VSet n} (hs : SetRep ws M s) :
    InSet ws M v ↔ s.mem v = true := by
  constructor
  · rintro ⟨hv, hb⟩
    rw [← hs.2 v hv]; exact hb
  · intro hm
    have hv : v < 64 * M := Nat.lt_of_lt_of_le (VSet.mem_lt hm) hs.1
    exact ⟨hv, by rw [← hs.2 v hv] at hm; exact hm⟩

theorem and_bitAt {x : BitVec 64} {j : Nat} (hj : j < 64) :
    (x &&& bitAt j == BitVec.zero 64) = !x.getMsbD j := by
  by_cases h : x.getMsbD j = true
  · have : x &&& bitAt j ≠ 0#64 := fun h0 => by
      have := congrArg (·.getMsbD j) h0
      simp only [BitVec.getMsbD_and, NautyVerified.Spec.getMsbD_bitAt hj hj, h,
        decide_true, Bool.and_self, BitVec.getMsbD_zero] at this
      exact absurd this (by decide)
    simp only [h, Bool.not_true, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    exact this
  · have h' : x.getMsbD j = false := by simpa using h
    have : x &&& bitAt j = 0#64 := by
      apply BitVec.eq_of_getMsbD_eq
      intro i hi
      simp only [BitVec.getMsbD_and, NautyVerified.Spec.getMsbD_bitAt hj hi, BitVec.getMsbD_zero]
      by_cases hij : i = j
      · subst hij; simp [h']
      · simp [hij]
    rw [this, h']; rfl

end Iso

/-! ## Memory

`isautom` pushes six registers and reserves 40 bytes (with the `call`'s return address, 96 bytes
of stack): from the entry `rsp` `r`, the frame is the callee's return address at `r - 96`, 4
unused bytes at `r - 88`, `digraph` at `r - 84`, and ten 8-byte slots from `r - 80`: `m`, `8 m`
and `n` (sign-extended), an unused one, and the saved `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15`. -/

/-- naugraph.c's `bit[]` table, in `.rodata`. -/
abbrev bitTbl : BitVec 64 := 0x40dba0#64

/-- Its entries as `Mem.loadInt` reads them (unsigned): `bit[i] = bitAt i`. -/
def bitsU (i : Nat) : Int := ((bitAt i).toNat : Int)

theorem reserve96 (r : BitVec 64) :
    Reserve 96 r = Owned 8 (r - 96) ⋆ (Owned 4 (r - 88) ⋆ (Owned 4 (r - 84) ⋆ Owned 80 (r - 80))) := by
  rw [Reserve, show (96 : Nat) = 8 + (4 + (4 + 80)) from rfl, Owned.split 8 _ _ (by omega),
    Owned.split 4 _ _ (by omega), Owned.split 4 _ _ (by omega),
    show r - BitVec.ofNat 64 (8 + (4 + (4 + 80))) = r - 96 from rfl,
    show r - 96 + 8#64 = r - 88 by bv_omega, show r - 88 + 4#64 = r - 84 by bv_omega,
    show r - 84 + 4#64 = r - 80 by bv_omega]

/-- The saved registers in the frame's slots. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 4 = t.regs.rbx.toBitVec.toInt ∧
  vs 5 = t.regs.rbp.toBitVec.toInt ∧ vs 6 = t.regs.r12.toBitVec.toInt ∧
  vs 7 = t.regs.r13.toBitVec.toInt ∧ vs 8 = t.regs.r14.toBitVec.toInt ∧
  vs 9 = t.regs.r15.toBitVec.toInt

/-- The saved registers and argument copies in the frame's slots. -/
def SlotsOk (t : MachineData) (M n : Nat) (vs : Nat → Int) : Prop :=
  vs 0 = M ∧ vs 1 = 8 * M ∧ vs 2 = n ∧ SavedOk t vs

/-- The frame below the entry `rsp` `r` (without the callee's return-address cell), above it
the return address `ra`, and the caller's memory `Rest`. -/
def FrD (r : BitVec 64) (vs : Nat → Int) (d : Int) (ra : Int64) (Rest : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) d ⋆ (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ Rest)))

/-- The frame once `digraph = 0` is stored. -/
abbrev Fr (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  FrD r vs 0 ra Rest

/-- Back to the caller's view: the frame is the reservation again. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ Owned 8 (r - 96) ⋆ Fr r vs ra Rest) :
    m =⋆ Owned 8 r ⋆ (Reserve 96 r ⋆ Rest) := by
  unfold Fr FrD at h
  have h' : m =⋆ Owned 8 (r - 96) ⋆ (Owned 80 (r - 80) ⋆ (Owned 4 (r - 84) ⋆
      (Owned 4 (r - 88) ⋆ (Owned 8 r ⋆ Rest)))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun m' h => CellsAt.owned 8 _ vs 10 m' (by omega) h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h) h) h
  rw [reserve96]
  have e : (Owned 8 r ⋆ ((Owned 8 (r - 96) ⋆ (Owned 4 (r - 88) ⋆ (Owned 4 (r - 84) ⋆
      Owned 80 (r - 80)))) ⋆ Rest)) = (Owned 8 (r - 96) ⋆ (Owned 80 (r - 80) ⋆ (Owned 4 (r - 84) ⋆
      (Owned 4 (r - 88) ⋆ (Owned 8 r ⋆ Rest))))) := by ac_rfl
  rw [e]; exact h'


/-- The final state: returned to `ra` under the SysV convention (96 bytes of stack), with `eax`
the boolean `b`. -/
def IsoDone (t : MachineData) (Rest : Mem 64 → Prop) (ra : Int64) (b : Bool)
    (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 96 Rest ra t st.data ∧
  st.data.regs.rax.toBitVec.setWidth 32 = (if b then 1#32 else 0#32)

theorem ofInt_toInt_bytes (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- Slot `i` of the frame. -/
theorem slot_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {d : Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ A ⋆ FrD r vs d ra Rest) {i : Nat} (hi : i < 10) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 80) i)) ⋆ F := by
  unfold FrD at h
  rw [sep_comm_l] at h
  exact CellsAt.load h hi

/-- The return address above the frame. -/
theorem ret_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {d : Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ A ⋆ FrD r vs d ra Rest) :
    ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold FrD at h
  refine ⟨A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) d ⋆ (Owned 4 (r - 88) ⋆ Rest))), ?_⟩
  have e : (RetCell ra r ⋆ (A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) d ⋆
      (Owned 4 (r - 88) ⋆ Rest))))) = (A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) d ⋆
      (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ Rest))))) := by ac_rfl
  rw [e]; exact h

/-- The registers restored from the slots. -/
theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 4)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 5)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 6)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 7)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 8)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 9)))) = t.regs.r15 := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h
  rw [h4, h5, h6, h7, h8, h9]
  exact ⟨ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _,
    ofInt_toInt_bytes _, ofInt_toInt_bytes _⟩

/-- The caller's memory: the graph (`n` rows of `M` setwords), `perm`, and the rest. -/
abbrev IsoRest (R : Mem 64 → Prop) (n : Nat) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pp : BitVec 64) (perm : Array Nat) (M : Nat) : Mem 64 → Prop :=
  CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R)

/-- At `nextelement`'s entry, from row `c`'s scan at `pos = p`: the frame, the registers, and the
rows checked so far. -/
structure AtCall (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (vs : Nat → Int) (retA : Int64) (c p : Nat) (s : MachineData) :
    Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 96
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent bitTbl 512 s.dmem
  mem : s.dmem =⋆ RetCell retA (t.regs.rsp.toBitVec - 96) ⋆
    Fr t.regs.rsp.toBitVec vs ra (IsoRest R n g gw pp perm M)
  rdi : s.regs.rdi.toBitVec = cellAddr 8 g (M * c)
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 M
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 p
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (M * perm[c]!)
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 M
  r12 : s.regs.r12.toBitVec = pp
  r13 : s.regs.r13.toBitVec = g
  r14 : s.regs.r14.toBitVec = cellAddr 8 g (M * c)
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 c
  cn : c < n
  cp : c ≤ p
  pM : p < 64 * M
  ok : ∀ v < c, Iso.RowOK rows perm v
  chk : ∀ q, c < q → q ≤ p → rows[c]!.mem q = true → rows[perm[c]!]!.mem perm[q]! = true

/-- Where a chunk segment stops: returned (with HexGraphIso's answer), or at the `call` to
`nextelement` (`retA + d`, `retA` the return address). -/
def Stop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop) (retA : Int64) (st : MachineState) :
    Prop :=
  IsoDone t (IsoRest R n g gw pp perm M) ra (Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm) st ∨
  (st.pc = retA + -8253 ∧ ∃ vs c p, K c p ∧ SlotsOk t M n vs ∧
    AtCall t ra R rows g gw pp perm M vs retA c p st.data)

/-- A store into slot `i`. -/
theorem slot_store {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {d : Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ A ⋆ FrD r vs d ra Rest) {i : Nat} (hi : i < 10)
    {a : BitVec 64} (ha : a = cellAddr 8 (r - 80) i) (v : Int) :
    m.storeInt a 8 v =⋆ A ⋆ FrD r (upd vs i v) d ra Rest := by
  subst ha
  unfold FrD at h ⊢
  rw [sep_comm_l] at h ⊢
  exact CellsAt.store h hi v

/-- The store of `digraph`. -/
theorem dig_store {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {d : Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ A ⋆ FrD r vs d ra Rest)
    {a : BitVec 64} (ha : a = r - 84) (v : Int) :
    m.storeInt a 4 v =⋆ A ⋆ FrD r vs v ra Rest := by
  subst ha
  unfold FrD at h ⊢
  have e : ∀ x : Int, (A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) x ⋆ (Owned 4 (r - 88) ⋆
      (RetCell ra r ⋆ Rest))))) = (cell 4 (r - 84) x ⋆ (A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆
      (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ Rest))))) := fun x => by ac_rfl
  rw [e] at h ⊢
  exact Mem.storeInt_sep _ 4 _ _ _ ⟨h, Int.toBytes_length _ _⟩ v

/-- The caller's view at the entry, as the frame with unknown contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 96 r ⋆ Rest)) :
    ∃ vs d, m =⋆ Owned 8 (r - 96) ⋆ FrD r vs d ra Rest := by
  rw [reserve96] at h
  have e : (RetCell ra r ⋆ ((Owned 8 (r - 96) ⋆ (Owned 4 (r - 88) ⋆ (Owned 4 (r - 84) ⋆
      Owned 80 (r - 80)))) ⋆ Rest)) = (Owned 80 (r - 80) ⋆ (Owned 4 (r - 84) ⋆
      (Owned 8 (r - 96) ⋆ (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ Rest))))) := by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 80) 10 m1 (by omega) h1
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := h2
  obtain ⟨d, hdd⟩ := cell_of_owned h3
  refine ⟨vs, d, ?_⟩
  have e' : (Owned 8 (r - 96) ⋆ FrD r vs d ra Rest) = (CellsAt 8 (r - 80) vs 10 ⋆
      (cell 4 (r - 84) d ⋆ (Owned 8 (r - 96) ⋆ (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ Rest))))) := by
    unfold FrD; ac_rfl
  rw [e']
  exact ⟨m1, m2, hu, hd, hvs, m3, m4, hu', hd', hdd, h4⟩

theorem ofNat_toNat_u64' (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The address of `disp(%reg)`. -/
theorem disp_addr (x : UInt64) (y : BitVec 64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 + y) =
      x.toBitVec + y := by
  rw [BitVec.setWidth_eq, ofNat_toNat_u64', BitVec.ofInt_toInt]
  simp

theorem disp_addr' (x y : BitVec 64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 + y) =
      x + y := by
  rw [BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
  simp

/-- The address of `(%reg, %idx, k)`. -/
theorem sib_addr (x z : UInt64) (k : Nat) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 z.toNat).toInt * (k : Int))) =
      x.toBitVec + BitVec.ofInt 64 (z.toBitVec.toInt * (k : Int)) := by
  rw [BitVec.setWidth_eq, ofNat_toNat_u64', ofNat_toNat_u64', BitVec.ofInt_toInt]

theorem disp4 : BitVec.ofInt 64 (Int64.toInt 4) = 4#64 := by decide
theorem disp8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide
theorem disp16 : BitVec.ofInt 64 (Int64.toInt 16) = 16#64 := by decide
theorem disp24 : BitVec.ofInt 64 (Int64.toInt 24) = 24#64 := by decide
theorem disp0 : BitVec.ofInt 64 (Int64.toInt 0) = 0#64 := by decide

theorem perm_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {R : Mem 64 → Prop} {n : Nat} {g : BitVec 64} {gw : Nat → BitVec 64} {pp : BitVec 64}
    {perm : Array Nat} {M : Nat} (h : m =⋆ A ⋆ Fr r vs ra (IsoRest R n g gw pp perm M))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt perm i)).At (cellAddr 4 pp i)) ⋆ F := by
  unfold Fr FrD IsoRest at h
  have e : (A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) 0 ⋆ (Owned 4 (r - 88) ⋆
      (RetCell ra r ⋆ (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))))))) =
      (CellsAt 4 pp (arrInt perm) n ⋆ (A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) 0 ⋆
      (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ (CellsAt 8 g (words gw) (M * n) ⋆ R))))))) := by ac_rfl
  rw [e] at h
  exact CellsAt.load h hi

theorem g_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {R : Mem 64 → Prop} {n : Nat} {g : BitVec 64} {gw : Nat → BitVec 64} {pp : BitVec 64}
    {perm : Array Nat} {M : Nat} (h : m =⋆ A ⋆ Fr r vs ra (IsoRest R n g gw pp perm M))
    {i : Nat} (hi : i < M * n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words gw i)).At (cellAddr 8 g i)) ⋆ F := by
  unfold Fr FrD IsoRest at h
  have e : (A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) 0 ⋆ (Owned 4 (r - 88) ⋆
      (RetCell ra r ⋆ (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))))))) =
      (CellsAt 8 g (words gw) (M * n) ⋆ (A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) 0 ⋆
      (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))))))) := by ac_rfl
  rw [e] at h
  exact CellsAt.load h hi

theorem dig_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int} {d : Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ A ⋆ FrD r vs d ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 d).At (r - 84)) ⋆ F := by
  unfold FrD at h
  refine ⟨A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ Rest))), ?_⟩
  have e : (cell 4 (r - 84) d ⋆ (A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (Owned 4 (r - 88) ⋆
      (RetCell ra r ⋆ Rest))))) = (A ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) d ⋆
      (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ Rest))))) := by ac_rfl
  rw [← e] at h; exact h

section Blocks
variable [WellFormedLayout isautomProg]

/-- `add $40, %rsp; mov $1, %eax`, the six `pop`s and `ret`. -/
theorem exit1_spec (t : MachineData) (Rest : Mem 64 → Prop) (ra : Int64) (M n : Nat)
    (vs : Nat → Int) (hsl : SavedOk t vs) (b : Bool) (hb : b = true) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 96) ⋆ Fr t.regs.rsp.toBitVec vs ra Rest) :
    Eventually (step1 isautomProg.toExecutable) (IsoDone t Rest ra b)
      ⟨s, isautomProg.toExecutable.addrOf 52⟩ := by
  have h4 := slot_load hmem (i := 4) (by omega)
  have h5 := slot_load hmem (i := 5) (by omega)
  have h6 := slot_load hmem (i := 6) (by omega)
  have h7 := slot_load hmem (i := 7) (by omega)
  have h8 := slot_load hmem (i := 8) (by omega)
  have h9 := slot_load hmem (i := 9) (by omega)
  obtain ⟨F4, h4⟩ := h4
  obtain ⟨F5, h5⟩ := h5
  obtain ⟨F6, h6⟩ := h6
  obtain ⟨F7, h7⟩ := h7
  obtain ⟨F8, h8⟩ := h8
  obtain ⟨F9, h9⟩ := h9
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := slots_regs hsl
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h8 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h9 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e4, e5, e6, e7, e8, e9⟩, ret_mem hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · subst hb; rfl

/-- `add $40, %rsp; xor %eax, %eax`, the six `pop`s and `ret`. -/
theorem exit0_spec (t : MachineData) (Rest : Mem 64 → Prop) (ra : Int64) (M n : Nat)
    (vs : Nat → Int) (hsl : SavedOk t vs) (b : Bool) (hb : b = false) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 96) ⋆ Fr t.regs.rsp.toBitVec vs ra Rest) :
    Eventually (step1 isautomProg.toExecutable) (IsoDone t Rest ra b)
      ⟨s, isautomProg.toExecutable.addrOf 63⟩ := by
  have h4 := slot_load hmem (i := 4) (by omega)
  have h5 := slot_load hmem (i := 5) (by omega)
  have h6 := slot_load hmem (i := 6) (by omega)
  have h7 := slot_load hmem (i := 7) (by omega)
  have h8 := slot_load hmem (i := 8) (by omega)
  have h9 := slot_load hmem (i := 9) (by omega)
  obtain ⟨F4, h4⟩ := h4
  obtain ⟨F5, h5⟩ := h5
  obtain ⟨F6, h6⟩ := h6
  obtain ⟨F7, h7⟩ := h7
  obtain ⟨F8, h8⟩ := h8
  obtain ⟨F9, h9⟩ := h9
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := slots_regs hsl
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h8 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h9 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e4, e5, e6, e7, e8, e9⟩, ret_mem hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · subst hb; simp (config := { zetaDelta := true })

/-- `L407923: mov %ebp, %esi; mov %r14, %rdi; call nextelement`. -/
theorem callblk_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop) (vs : Nat → Int) (hsl : SlotsOk t M n vs) (c p : Nat)
    (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hrom : s.rom = t.rom) (habs : Absent bitTbl 512 s.dmem)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 96) ⋆
      Fr t.regs.rsp.toBitVec vs ra (IsoRest R n g gw pp perm M))
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 p)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (M * perm[c]!))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 M) (hr12 : s.regs.r12.toBitVec = pp)
    (hr13 : s.regs.r13.toBitVec = g) (hr14 : s.regs.r14.toBitVec = cellAddr 8 g (M * c))
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 c) (hcn : c < n) (hcp : c ≤ p)
    (hpM : p < 64 * M) (hM64 : 64 * M < 2 ^ 31) (hok : ∀ v < c, Iso.RowOK rows perm v)
    (hchk : ∀ q, c < q → q ≤ p → rows[c]!.mem q = true → rows[perm[c]!]!.mem perm[q]! = true)
    (hK : K c p) :
    Eventually (step1 isautomProg.toExecutable)
      (Stop t ra R rows g gw pp perm M K (isautomProg.toExecutable.addrOf 45))
      ⟨s, isautomProg.toExecutable.addrOf 41⟩ := by
  obtain ⟨bs, hbs, hm⟩ := Owned.elim hmem
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hm (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr : r = t.regs.rsp.toBitVec - 96 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r; subst hr
  refine .done _ (.inr ⟨rfl, vs, c, p, hK, hsl, ⟨rfl, hdf, hrom, habs.store hm hbs _, ?_, hr14, ?_, hrdx, hrbx,
    hrbp, hr12, hr13, hr14, hr15, hcn, hcp, hpM, hok, hchk⟩⟩)
  · exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩ _
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbp.toBitVec.toNat)) = _
    rw [setWidth_setWidth32, hrbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `L4078e2`: row `c`'s start, `pos = c`, then `callblk_spec`. -/
theorem row_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop) (vs : Nat → Int) (hsl : SlotsOk t M n vs)
    (hperm : ∀ x < n, perm[x]! < n) (hM64 : 64 * M < 2 ^ 31) (hnM : n ≤ 64 * M)
    (c : Nat) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hrom : s.rom = t.rom) (habs : Absent bitTbl 512 s.dmem)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 96) ⋆
      Fr t.regs.rsp.toBitVec vs ra (IsoRest R n g gw pp perm M))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 M) (hr12 : s.regs.r12.toBitVec = pp)
    (hr13 : s.regs.r13.toBitVec = g) (hr14 : s.regs.r14.toBitVec = cellAddr 8 g (M * c))
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 c) (hcn : c < n)
    (hok : ∀ v < c, Iso.RowOK rows perm v)
    (hK : K c c) :
    Eventually (step1 isautomProg.toExecutable)
      (Stop t ra R rows g gw pp perm M K (isautomProg.toExecutable.addrOf 45))
      ⟨s, isautomProg.toExecutable.addrOf 21⟩ := by
  obtain ⟨Fd, hd⟩ := dig_load hmem
  obtain ⟨Fp, hp⟩ := perm_load hmem hcn
  obtain ⟨F0, h0⟩ := slot_load hmem (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hd ?_
    simp (config := { zetaDelta := true }) only [disp_addr, hrsp, disp4]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hp ?_
    simp (config := { zetaDelta := true }) only [disp0, BitVec.add_zero, sib_addr, hr12, hr15]
    rw [idx_addrK 4 c (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h0 ?_
    simp (config := { zetaDelta := true }) only [disp_addr, hrsp, disp8, cellAddr]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vb cf _ _ _ _
  have hpc : perm[c]! < 2 ^ 31 := by have := hperm c hcn; omega
  have hvb : vb = BitVec.ofNat 64 (M * perm[c]!) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      ofInt_ofBytes_toBytes 32 4 rfl, ofInt_ofBytes_toBytes 64 8 rfl, arrInt, hsl.1,
      BitVec.ofInt_natCast, signExtend_ofNat32' hpc]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  clear_value vb; subst hvb
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_ofNat]
  sym => kstep 3; tactic =>
  rename_i v2 _ vd
  have hvd : vd = BitVec.ofNat 32 c := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq]
    rw [if_pos (by rfl), hr15, setWidth32_ofNat]
  clear_value vd v2; subst hvd
  refine callblk_spec t ra R rows g gw pp perm M K vs hsl c c _ hrsp hdf hrom habs hmem ?_ rfl hrbp hr12
    hr13 hr14 hr15 hcn (Nat.le_refl _) (by omega) hM64 hok (fun q h1 h2 => absurd h2 (by omega)) hK
  simp

/-- From the `test` of `n`: no row (`n = 0`), or the argument copies and row 0. -/
theorem pro2_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop)
    (hperm : ∀ x < n, perm[x]! < n) (hM64 : 64 * M < 2 ^ 31) (hnM : n ≤ 64 * M)
    (vs : Nat → Int) (hsav : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hrom : s.rom = t.rom) (habs : Absent bitTbl 512 s.dmem)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 96) ⋆
      Fr t.regs.rsp.toBitVec vs ra (IsoRest R n g gw pp perm M))
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hK : K 0 0) :
    Eventually (step1 isautomProg.toExecutable)
      (Stop t ra R rows g gw pp perm M K (isautomProg.toExecutable.addrOf 45))
      ⟨s, isautomProg.toExecutable.addrOf 8⟩ := by
  have hn31 : n < 2 ^ 31 := by omega
  sym => kstep 1; tactic =>
  rename_i vn _
  have hvn : vn = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr8,
      BitVec.and_self]
  clear_value vn; subst hvn
  have hmsb : (BitVec.ofNat 32 n).msb = false := msb_ofNat32 hn31
  simp only [hmsb]
  sym => kstep 1; tactic =>
  by_cases hn0 : n = 0
  · subst hn0
    simp only [show (false || BitVec.ofNat 32 0 == BitVec.zero 32) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hiso : Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm = true :=
      (Iso.isautom_iff_rows rows perm).2 fun i hi => absurd hi (Nat.not_lt_zero _)
    refine eventually_weaken _ _ _ _ (fun _ h => Or.inl h) ?_
    exact exit1_spec t _ ra M 0 vs hsav _ hiso _ hrsp hdf hmem
  · have hz : (false || BitVec.ofNat 32 n == BitVec.zero 32) = false := by
      simp only [Bool.false_or, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro h
      have := congrArg BitVec.toNat h
      simp at this; omega
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    obtain ⟨F0, hF0⟩ := slot_load hmem (i := 0) (by omega)
    sym =>
    kstep 5
    case h_mem => tactic =>
      refine sep_at_eq hF0 ?_
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat_toNat_u64', disp_addr', disp8, cellAddr, hrsp,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, show BitVec.ofInt 64 0 = 0#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hM31 : M < 2 ^ 31 := by omega
    have hc : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 M := by
      rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hrcx]
    have h8 : BitVec.ofNat 32 s.regs.r8.toNat = BitVec.ofNat 32 n := by
      rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hr8]
    have hb : (BitVec.ofNat 32 M).setWidth 64 = BitVec.ofNat 64 M := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    simp only [hc, hb, signExtend_ofNat32' hM31, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      toInt_ofNat64 (show M < 2 ^ 63 by omega)]
    generalize ha0 : (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsp.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 8)) = a0
    have ha0' : a0 = cellAddr 8 (t.regs.rsp.toBitVec - 80) 0 := by
      rw [← ha0]
      simp only [ofNat_toNat_u64', disp_addr', disp8, cellAddr, hrsp,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, show BitVec.ofInt 64 0 = 0#64 from rfl]
      bv_omega
    subst ha0'
    have habs1 := habs.store hF0 (Int.toBytes_length _ _) (M : Int)
    have hm1 := slot_store hmem (i := 0) (by omega) rfl (M : Int)
    generalize Mem.storeInt _ _ _ _ = dm1 at habs1 hm1 ⊢
    obtain ⟨F1, hF1⟩ := slot_load hm1 (i := 1) (by omega)
    sym =>
    kstep 1
    tactic =>
    rename_i cnt
    have hcnt : cnt = 3 := by
      simp (config := { zetaDelta := true })
    clear_value cnt; subst hcnt
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, show ((3 : Nat) == 0) = false from rfl,
      show ((3 : Nat) == 1) = false from rfl, show (3 : Nat) < 64 from by decide,
      Bool.false_eq_true, ↓reduceIte]
    have hsh : BitVec.ofNat 64 M <<< 3 = BitVec.ofNat 64 (8 * M) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    simp only [hsh]
    sym =>
    kstep 3
    case h_mem => tactic =>
      refine sep_at_eq hF1 ?_
      simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', disp16, cellAddr, hrsp,
        BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i vx _
    have hvx : vx = 0#32 := by
      simp (config := { zetaDelta := true }) only [BitVec.xor_self]
    clear_value vx; subst hvx
    simp only [show BitVec.setWidth 64 0#32 = 0#64 from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      toInt_ofNat64 (show 8 * M < 2 ^ 63 by omega)]
    generalize ha1 : (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsp.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 16)) = a1
    have ha1' : a1 = cellAddr 8 (t.regs.rsp.toBitVec - 80) 1 := by
      rw [← ha1]
      simp only [ofNat_toNat_u64', disp16, cellAddr, hrsp, BitVec.ofInt_toInt,
        show BitVec.ofInt 64 0 = 0#64 from rfl]
      bv_omega
    subst ha1'
    have habs2 := habs1.store hF1 (Int.toBytes_length _ _) ((8 * M : Nat) : Int)
    have hm2 := slot_store hm1 (i := 1) (by omega) rfl ((8 * M : Nat) : Int)
    generalize Mem.storeInt _ _ _ _ = dm2 at habs2 hm2 ⊢
    obtain ⟨F2, hF2⟩ := slot_load hm2 (i := 2) (by omega)
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine sep_at_eq hF2 ?_
      simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', disp24, cellAddr, hrsp,
        BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [h8, signExtend_ofNat32' hn31, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      toInt_ofNat64 (show n < 2 ^ 63 by omega)]
    generalize ha2 : (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsp.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 24)) = a2
    have ha2' : a2 = cellAddr 8 (t.regs.rsp.toBitVec - 80) 2 := by
      rw [← ha2]
      simp only [ofNat_toNat_u64', disp24, cellAddr, hrsp, BitVec.ofInt_toInt,
        show BitVec.ofInt 64 0 = 0#64 from rfl]
      bv_omega
    subst ha2'
    have habs3 := habs2.store hF2 (Int.toBytes_length _ _) (n : Int)
    have hm3 := slot_store hm2 (i := 2) (by omega) rfl (n : Int)
    generalize Mem.storeInt _ _ _ _ = dm3 at habs3 hm3 ⊢
    have hsl : SlotsOk t M n (upd (upd (upd vs 0 (M : Int)) 1 ((8 * M : Nat) : Int)) 2 (n : Int)) := by
      refine ⟨by simp [upd], by simp [upd], by simp [upd], ?_⟩
      have := hsav
      simp only [SavedOk, upd] at this ⊢
      simpa using this
    refine row_spec t ra R rows g gw pp perm M K _ hsl hperm hM64 hnM 0 _ hrsp hdf hrom habs3 hm3
      rfl (by simp [hrsi]) (by simp [hrdi]) (by simp [hrdi, cellAddr]) rfl (by omega)
      (fun v hv => absurd hv (Nat.not_lt_zero _)) hK

/-- The entry: the prologue, then no row (`n = 0`) or row 0. -/
theorem entry_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop)
    (hperm : ∀ x < n, perm[x]! < n) (hM64 : 64 * M < 2 ^ 31) (hnM : n ≤ 64 * M)
    (hcall : SysV.Call 96 (IsoRest R n g gw pp perm M) ra t)
    (habs : Absent bitTbl 512 t.dmem)
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hK : K 0 0) :
    Eventually (step1 isautomProg.toExecutable)
      (Stop t ra R rows g gw pp perm M K (isautomProg.toExecutable.addrOf 45))
      ⟨t, isautomProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨vs0, d0, hm0⟩ := entry_mem hmem
  obtain ⟨F9, hF9⟩ := slot_load hm0 (i := 9) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF9 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a9
  have ha9 : a9 = cellAddr 8 (t.regs.rsp.toBitVec - 80) 9 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a9; subst ha9
  have habs1 := habs.store hF9 (Int.toBytes_length _ _) t.regs.r15.toBitVec.toInt
  have hm1 := slot_store hm0 (i := 9) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at habs1 hm1 ⊢
  obtain ⟨F8, hF8⟩ := slot_load hm1 (i := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF8 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a8
  have ha8 : a8 = cellAddr 8 (t.regs.rsp.toBitVec - 80) 8 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a8; subst ha8
  have habs2 := habs1.store hF8 (Int.toBytes_length _ _) t.regs.r14.toBitVec.toInt
  have hm2 := slot_store hm1 (i := 8) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at habs2 hm2 ⊢
  obtain ⟨F7, hF7⟩ := slot_load hm2 (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF7 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a7
  have ha7 : a7 = cellAddr 8 (t.regs.rsp.toBitVec - 80) 7 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a7; subst ha7
  have habs3 := habs2.store hF7 (Int.toBytes_length _ _) t.regs.r13.toBitVec.toInt
  have hm3 := slot_store hm2 (i := 7) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at habs3 hm3 ⊢
  obtain ⟨F6, hF6⟩ := slot_load hm3 (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF6 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a6
  have ha6 : a6 = cellAddr 8 (t.regs.rsp.toBitVec - 80) 6 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a6; subst ha6
  have habs4 := habs3.store hF6 (Int.toBytes_length _ _) t.regs.r12.toBitVec.toInt
  have hm4 := slot_store hm3 (i := 6) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at habs4 hm4 ⊢
  obtain ⟨F5, hF5⟩ := slot_load hm4 (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (t.regs.rsp.toBitVec - 80) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a5; subst ha5
  have habs5 := habs4.store hF5 (Int.toBytes_length _ _) t.regs.rbp.toBitVec.toInt
  have hm5 := slot_store hm4 (i := 5) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at habs5 hm5 ⊢
  obtain ⟨F4, hF4⟩ := slot_load hm5 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (t.regs.rsp.toBitVec - 80) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have habs6 := habs5.store hF4 (Int.toBytes_length _ _) t.regs.rbx.toBitVec.toInt
  have hm6 := slot_store hm5 (i := 4) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at habs6 hm6 ⊢
  have hsav : SavedOk t (upd (upd (upd (upd (upd (upd vs0 9 t.regs.r15.toBitVec.toInt) 8
      t.regs.r14.toBitVec.toInt) 7 t.regs.r13.toBitVec.toInt) 6 t.regs.r12.toBitVec.toInt) 5
      t.regs.rbp.toBitVec.toInt) 4 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedOk, upd]
  generalize upd (upd (upd (upd (upd (upd vs0 9 t.regs.r15.toBitVec.toInt) 8
      t.regs.r14.toBitVec.toInt) 7 t.regs.r13.toBitVec.toInt) 6 t.regs.r12.toBitVec.toInt) 5
      t.regs.rbp.toBitVec.toInt) 4 t.regs.rbx.toBitVec.toInt = vs1 at hsav hm6
  clear hF4 hF5 hF6 hF7 hF8 hF9 F4 F5 F6 F7 F8 F9
  obtain ⟨Fd, hFd⟩ := dig_load hm6
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hFd ?_
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, disp_addr', disp4, cellAddr]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v6 _
  have hv6 : v6 = t.regs.rsp.toBitVec - 88 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, cellAddr]; bv_omega
  clear_value v6; subst hv6
  generalize ha7 : BitVec.setWidth 64 _ = a7
  have ha7' : a7 = t.regs.rsp.toBitVec - 84 := by
    rw [← ha7]
    simp only [disp_addr', disp4]
    bv_omega
  subst ha7'
  have habs7 := habs6.store hFd (Int.toBytes_length _ _) (BitVec.ofNat 32 t.regs.rdx.toNat).toInt
  have hm7 := dig_store hm6 rfl (BitVec.ofNat 32 t.regs.rdx.toNat).toInt
  have hd0 : (BitVec.ofNat 32 t.regs.rdx.toNat).toInt = 0 := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hrdx]; rfl
  rw [hd0] at hm7 habs7 ⊢
  generalize Mem.storeInt _ _ _ _ = dm7 at habs7 hm7 ⊢
  exact pro2_spec t ra R rows g gw pp perm M K hperm hM64 hnM vs1 hsav _ rfl hdf rfl habs7 hm7 hrdi
    hrsi hrcx hr8 hK

end Blocks

section Bit
variable [WellFormedLayout isautomProg]
use_load_rom

theorem bit_addr {j : Nat} (hj : j < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4250528) = cellAddr 8 bitTbl j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4250528 = 4250528 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4250528 : Int) = 4250528#64 from rfl]
  bv_omega

/-- `and bit(,%rcx,8), %rax; je`: the test of `perm[v]` in row `perm[c]`, a `bit[]` load from
`.rodata`. -/
theorem bit_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop) (vs : Nat → Int) (hsl : SlotsOk t M n vs) (c v : Nat)
    (w : BitVec 64) (j : Nat) (hj : j < 64)
    (hbit : RomCells 8 bitTbl bitsU 64 t.rom)
    (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hrom : s.rom = t.rom) (habs : Absent bitTbl 512 s.dmem)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 96) ⋆
      Fr t.regs.rsp.toBitVec vs ra (IsoRest R n g gw pp perm M))
    (hrax : s.regs.rax.toBitVec = w) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (M * perm[c]!))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 M) (hr12 : s.regs.r12.toBitVec = pp)
    (hr13 : s.regs.r13.toBitVec = g) (hr14 : s.regs.r14.toBitVec = cellAddr 8 g (M * c))
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 c) (hcn : c < n) (hcv : c ≤ v)
    (hvM : v < 64 * M) (hM64 : 64 * M < 2 ^ 31) (hok : ∀ u < c, Iso.RowOK rows perm u)
    (hyes : w.getMsbD j = true → ∀ q, c < q → q ≤ v → rows[c]!.mem q = true →
      rows[perm[c]!]!.mem perm[q]! = true)
    (hno : w.getMsbD j = false → Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm = false)
    (hK : K c v) :
    Eventually (step1 isautomProg.toExecutable)
      (Stop t ra R rows g gw pp perm M K (isautomProg.toExecutable.addrOf 45))
      ⟨s, isautomProg.toExecutable.addrOf 39⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrcx, BitVec.setWidth_eq]
    rw [bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrcx, BitVec.setWidth_eq]
    rw [bit_addr hj, hrom]
    exact hbit j hj
  kstep 0
  tactic =>
  rename_i va _
  have hva : va = w &&& bitAt j := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrax, BitVec.setWidth_eq, bitsU,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  clear_value va; subst hva
  simp only [Iso.and_bitAt hj]
  sym => kstep 1; tactic =>
  cases hb : w.getMsbD j
  · simp only [Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine eventually_weaken _ _ _ _ (fun _ h => Or.inl h) ?_
    exact exit0_spec t _ ra M n vs hsl.2.2.2 _ (hno hb) _ hrsp hdf hmem
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact callblk_spec t ra R rows g gw pp perm M K vs hsl c v _ hrsp hdf hrom habs hmem hrdx hrbx
      hrbp hr12 hr13 hr14 hr15 hcn hcv hvM hM64 hok (hyes hb) hK

end Bit

section Loop
variable [WellFormedLayout isautomProg]

theorem sw32 (x : Nat) : (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem sw64 {x : Nat} (h : x < 2 ^ 32) : (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- `L407900`: `v` found in row `c`; load `perm[v]` and the word of row `perm[c]` holding it,
then `bit_spec`. -/
theorem probe_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop) (vs : Nat → Int) (hsl : SlotsOk t M n vs) (c v : Nat)
    (hperm : ∀ x < n, perm[x]! < n) (hnM : n ≤ 64 * M)
    (hrow : SetRep (fun i => gw (M * perm[c]! + i)) M rows[perm[c]!]!)
    (hbit : RomCells 8 bitTbl bitsU 64 t.rom)
    (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hrom : s.rom = t.rom) (habs : Absent bitTbl 512 s.dmem)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 96) ⋆
      Fr t.regs.rsp.toBitVec vs ra (IsoRest R n g gw pp perm M))
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (M * perm[c]!))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 M) (hr12 : s.regs.r12.toBitVec = pp)
    (hr13 : s.regs.r13.toBitVec = g) (hr14 : s.regs.r14.toBitVec = cellAddr 8 g (M * c))
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 c) (hcn : c < n) (hcv : c ≤ v)
    (hvn : v < n) (hM64 : 64 * M < 2 ^ 31) (hok : ∀ u < c, Iso.RowOK rows perm u)
    (hyes : rows[perm[c]!]!.mem perm[v]! = true → ∀ q, c < q → q ≤ v → rows[c]!.mem q = true →
      rows[perm[c]!]!.mem perm[q]! = true)
    (hno : rows[perm[c]!]!.mem perm[v]! = false → Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm = false)
    (hK : K c v) :
    Eventually (step1 isautomProg.toExecutable)
      (Stop t ra R rows g gw pp perm M K (isautomProg.toExecutable.addrOf 45))
      ⟨s, isautomProg.toExecutable.addrOf 30⟩ := by
  have hv31 : v < 2 ^ 31 := by omega
  have hpv : perm[v]! < n := hperm v hvn
  have hpc : perm[c]! < n := hperm c hcn
  obtain ⟨Fp, hp⟩ := perm_load hmem hvn
  have hd : BitVec.ofNat 32 s.regs.rdx.toNat = BitVec.ofNat 32 v := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hrdx]
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hp ?_
    simp (config := { zetaDelta := true }) only [disp0, BitVec.add_zero, hd,
      signExtend_ofNat32' hv31, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat_toNat_u64', hr12,
      BitVec.ofInt_toInt]
    rw [idx_addrK 4 v (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast, sw64 (by omega : perm[v]! < 2 ^ 32),
    hd, signExtend_ofNat32' hv31]
  sym => kstep 3; tactic =>
  rename_i va _ cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  have hp32 : perm[v]! < 2 ^ 31 := by omega
  have hva : va = BitVec.ofNat 32 (perm[v]! % 64) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      sw64 (by omega : perm[v]! < 2 ^ 32)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value va; subst hva
  have hsar : (BitVec.ofNat 32 perm[v]!).sshiftRight 6 = BitVec.ofNat 32 (perm[v]! / 64) := by
    rw [BitVec.sshiftRight_eq_of_msb_false (msb_ofNat32 hp32)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sw64 (by omega : perm[v]! < 2 ^ 32),
    show ((6 : Nat) == 0) = false from rfl, show ((6 : Nat) == 1) = false from rfl,
    show (6 : Nat) < 32 from by decide, Bool.false_eq_true, ↓reduceIte]
  simp only [sw32, setWidth_setWidth32, hsar, sw64 (by omega : perm[v]! / 64 < 2 ^ 32),
    sw64 (by omega : perm[v]! % 64 < 2 ^ 32)]
  sym => kstep 2; tactic =>
  rename_i vr _
  have hvr : vr = BitVec.ofNat 64 (M * perm[c]! + perm[v]! / 64) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrbx, sw32,
      signExtend_ofNat32' (by omega : perm[v]! / 64 < 2 ^ 31), ofNat_toNat_u64']
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw32,
      signExtend_ofNat32' (by omega : perm[v]! / 64 < 2 ^ 31)]
    rw [BitVec.add_comm, ← BitVec.ofNat_add, Nat.add_comm]
  clear_value vr; subst hvr
  have hwi : M * perm[c]! + perm[v]! / 64 < M * n := by
    have : M * (perm[c]! + 1) ≤ M * n := Nat.mul_le_mul_left _ hpc
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hMn : M * n ≤ 2 ^ 25 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨Fg, hg⟩ := g_load hmem hwi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hg ?_
    simp (config := { zetaDelta := true }) only [disp0, BitVec.add_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofNat_toNat_u64', hr13, BitVec.ofInt_toInt]
    rw [idx_addrK 8 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hbm : (gw (M * perm[c]! + perm[v]! / 64)).getMsbD (perm[v]! % 64) =
      rows[perm[c]!]!.mem perm[v]! := hrow.2 _ (by omega)
  refine bit_spec t ra R rows g gw pp perm M K vs hsl c v _ (perm[v]! % 64) (by omega) hbit _ hrsp hdf
    hrom habs hmem ?_ rfl hrdx hrbx hrbp hr12 hr13 hr14 hr15 hcn hcv (by omega) hM64 hok
    (fun h => hyes (hbm ▸ h)) (fun h => hno (hbm ▸ h)) hK
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt]

/-- Row `c` done: `g += m`, `++c`, then the next row or `return 1`. -/
theorem endrow_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop) (vs : Nat → Int) (hsl : SlotsOk t M n vs) (c : Nat)
    (hperm : ∀ x < n, perm[x]! < n) (hnM : n ≤ 64 * M) (hM64 : 64 * M < 2 ^ 31)
    (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hrom : s.rom = t.rom) (habs : Absent bitTbl 512 s.dmem)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 96) ⋆
      Fr t.regs.rsp.toBitVec vs ra (IsoRest R n g gw pp perm M))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 M) (hr12 : s.regs.r12.toBitVec = pp)
    (hr13 : s.regs.r13.toBitVec = g) (hr14 : s.regs.r14.toBitVec = cellAddr 8 g (M * c))
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 c) (hcn : c < n)
    (hok : ∀ u < c + 1, Iso.RowOK rows perm u)
    (hK : c + 1 < n → K (c + 1) (c + 1)) :
    Eventually (step1 isautomProg.toExecutable)
      (Stop t ra R rows g gw pp perm M K (isautomProg.toExecutable.addrOf 45))
      ⟨s, isautomProg.toExecutable.addrOf 48⟩ := by
  obtain ⟨F1, hF1⟩ := slot_load hmem (i := 1) (by omega)
  obtain ⟨F2, hF2⟩ := slot_load hmem (i := 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp (config := { zetaDelta := true }) only [disp_addr, hrsp, disp16, cellAddr]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp (config := { zetaDelta := true }) only [disp_addr, hrsp, disp24, cellAddr]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  rename_i v14 _ v15 _
  have hv14 : v14 = cellAddr 8 g (M * (c + 1)) := by
    simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, hsl.2.1, hr14]
    rw [show (8 * (M : Int)) = ((8 * M : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast,
      cellAddr, cellAddr, Nat.mul_succ, Nat.mul_add, BitVec.ofNat_add]
    ac_rfl
  have hv15 : v15 = BitVec.ofNat 64 (c + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr15,
      one_add_ofNat64, Nat.shiftRight_zero, BitVec.ofNat_toNat]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  clear_value v14 v15; subst hv14 hv15
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hz : (!st.zf) = decide (n ≠ c + 1) := by
    rw [← hst]
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, hsl.2.2.1, BitVec.ofInt_natCast, cond_z64]
    by_cases h : n = c + 1
    · simp [h]
    · have : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 (c + 1) := fun e => h (by
        have := congrArg BitVec.toNat e; simp at this; omega)
      simp [h, this]
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases h : n = c + 1
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hiso : Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm = true :=
      (Iso.isautom_iff_rows rows perm).2 fun i hi => hok i (by omega)
    refine eventually_weaken _ _ _ _ (fun _ h => Or.inl h) ?_
    exact exit1_spec t _ ra M n vs hsl.2.2.2 _ hiso _ hrsp hdf hmem
  · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact row_spec t ra R rows g gw pp perm M K vs hsl hperm hM64 hnM (c + 1) _ hrsp hdf hrom habs hmem
      hrbp hr12 hr13 rfl rfl (by omega) hok (hK (by omega))

/-- Back from `nextelement` with `res`: `res < 0` ends row `c` (next row, or `return 1`);
otherwise `probe_spec` at `res`. -/
theorem back_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop) (vs : Nat → Int) (hsl : SlotsOk t M n vs) (c p : Nat)
    (hperm : ∀ x < n, perm[x]! < n) (hnM : n ≤ 64 * M) (hM64 : 64 * M < 2 ^ 31)
    (hrowc : SetRep (fun i => gw (M * c + i)) M rows[c]!)
    (hrowp : SetRep (fun i => gw (M * perm[c]! + i)) M rows[perm[c]!]!)
    (hbit : RomCells 8 bitTbl bitsU 64 t.rom)
    (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hrom : s.rom = t.rom) (habs : Absent bitTbl 512 s.dmem)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 96) ⋆
      Fr t.regs.rsp.toBitVec vs ra (IsoRest R n g gw pp perm M))
    (hnext : NextSpec (fun i => gw (M * c + i)) M p (s.regs.rax.toBitVec.setWidth 32).toInt)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (M * perm[c]!))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 M) (hr12 : s.regs.r12.toBitVec = pp)
    (hr13 : s.regs.r13.toBitVec = g) (hr14 : s.regs.r14.toBitVec = cellAddr 8 g (M * c))
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 c) (hcn : c < n) (hcp : c ≤ p)
    (hpM : p < 64 * M) (hok : ∀ u < c, Iso.RowOK rows perm u)
    (hchk : ∀ q, c < q → q ≤ p → rows[c]!.mem q = true → rows[perm[c]!]!.mem perm[q]! = true)
    (hK1 : c + 1 < n → K (c + 1) (c + 1)) (hK2 : ∀ v, p < v → K c v) :
    Eventually (step1 isautomProg.toExecutable)
      (Stop t ra R rows g gw pp perm M K (isautomProg.toExecutable.addrOf 45))
      ⟨s, isautomProg.toExecutable.addrOf 45⟩ := by
  have hx : BitVec.ofNat 32 s.regs.rax.toNat = s.regs.rax.toBitVec.setWidth 32 := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]
  rcases hnext with ⟨hm1, hnone⟩ | ⟨v, hv, hpv, hin, hmin⟩
  · have hnone' : ∀ u : Nat, p < u → ¬ InSet (fun i => gw (M * c + i)) M u :=
      fun u h => hnone u (by omega)
    clear hnone
    have hxe : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) := by
      have := BitVec.ofInt_toInt (x := s.regs.rax.toBitVec.setWidth 32)
      rw [hm1] at this; exact this.symm
    rw [hxe] at hx
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofInt 32 (-1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hx, hxe,
        BitVec.and_self]
    clear_value vt; subst hvt
    simp only [hx, show (BitVec.ofInt 32 (-1)).msb = true from rfl]
    sym => kstep 1; tactic =>
    simp only [ite_false]
    sym => kstep 0; tactic =>
    refine endrow_spec t ra R rows g gw pp perm M K vs hsl c hperm hnM hM64 _ hrsp hdf hrom habs hmem
      hrbp hr12 hr13 hr14 hr15 hcn (fun u hu => ?_) hK1
    by_cases huc : u < c
    · exact hok u huc
    · have hu' : u = c := by omega
      subst hu'
      intro q hq hcq
      by_cases hqp : q ≤ p
      · exact hchk q hcq hqp hq
      · exact absurd ((Iso.inSet_iff hrowc).2 hq) (hnone' q (by omega))
  · have hpv' : p < v := by omega
    have hmin' : ∀ u : Nat, p < u → u < v → ¬ InSet (fun i => gw (M * c + i)) M u :=
      fun u h1 h2 => hmin u (by omega) (by omega)
    clear hpv hmin
    have hv31 : v < 2 ^ 31 := by have := hin.1; omega
    have hxe : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v := by
      have := BitVec.ofInt_toInt (x := s.regs.rax.toBitVec.setWidth 32)
      rw [hv, BitVec.ofInt_natCast] at this; exact this.symm
    rw [hxe] at hx
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 32 v := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hx, hxe,
        BitVec.and_self]
    clear_value vt; subst hvt
    simp only [hx, msb_ofNat32 hv31]
    sym => kstep 1; tactic =>
    simp only [Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hmv : rows[c]!.mem v = true := (Iso.inSet_iff hrowc).1 hin
    have hvn : v < n := VSet.mem_lt hmv
    refine probe_spec t ra R rows g gw pp perm M K vs hsl c v hperm hnM hrowp hbit _ hrsp hdf hrom
      habs hmem (by simp) hrbx hrbp hr12 hr13 hr14 hr15 hcn (by omega) hvn hM64 hok ?_ ?_ (hK2 v hpv')
    · intro hyes q hcq hqv hq
      by_cases hqp : q ≤ p
      · exact hchk q hcq hqp hq
      · by_cases hqv' : q = v
        · subst hqv'; exact hyes
        · exact absurd ((Iso.inSet_iff hrowc).2 hq) (hmin' q (by omega) (by omega))
    · intro hno
      cases hiso : Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm
      · rfl
      · have := ((Iso.isautom_iff_rows rows perm).1 hiso c hcn) v hmv (by omega)
        rw [this] at hno; exact absurd hno (by decide)

end Loop

/-! ## The bit table in the dense image -/

theorem bit_bytes : ∀ i < 64,
    Int.ofBytes ((densePiece_d000.drop (0xba0 + 8 * i)).take 8) = bitsU i := by
  decide +kernel

/-- naugraph.c's `bit[]` is in the dense image's read-only memory. -/
theorem dense_bitTbl : RomCells 8 bitTbl bitsU 64 denseImage.romMem := by
  intro i hi
  have hl := densePiece_d000_length
  have hL : ((densePiece_d000.drop (0xba0 + 8 * i)).take 8).length = 8 := by
    simp [hl]; omega
  have key := loadBytes_of_get (m := ((∅ : Mem 64).storeBytes (BitVec.ofNat 64 0x400000)
      densePiece_0000).storeBytes (BitVec.ofNat 64 0x40d000)
      (densePiece_d000 ++ (densePiece_e000 ++ densePiece_f000)))
    (a := cellAddr 8 bitTbl i) (bs := (densePiece_d000.drop (0xba0 + 8 * i)).take 8) (by
      intro j hj
      have hj' : j < 8 := by omega
      have ha : cellAddr 8 bitTbl i + BitVec.ofNat 64 j =
          BitVec.ofNat 64 0x40d000 + BitVec.ofNat 64 (0xba0 + 8 * i + j) := by
        rw [cellAddr, BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
      rw [ha, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union, ← Std.ExtHashMap.get?_eq_getElem?,
        get?_At_idx _ _ _ (by omega) (by simp [hl, densePiece_e000_length, densePiece_f000_length])]
      rw [List.getElem?_append_left (by omega)]
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem?_eq_getElem (by omega : 0xba0 + 8 * i + j < densePiece_d000.length)]
      rfl)
  rw [hL] at key
  rw [Mem.loadInt, dense_romMem, key, Option.map_some, bit_bytes i hi]

/-! ## The chunk -/

theorem chunk044_eq : chunk044 = isautomProg := by decide

theorem chunk044_entry [WellFormedLayout chunk044] (t : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop)
    (hperm : ∀ x < n, perm[x]! < n) (hM64 : 64 * M < 2 ^ 31) (hnM : n ≤ 64 * M)
    (hcall : SysV.Call 96 (IsoRest R n g gw pp perm M) ra t)
    (habs : Absent bitTbl 512 t.dmem)
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hK : K 0 0) :
    Eventually (step1 chunk044.toExecutable)
      (Stop t ra R rows g gw pp perm M K (chunk044.toExecutable.addrOf 45))
      ⟨t, chunk044.toExecutable.addrOf 0⟩ := by
  have key : ∀ (q : Program), q = isautomProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (Stop t ra R rows g gw pp perm M K (q.toExecutable.addrOf 45))
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact entry_spec t ra R rows g gw pp perm M K hperm hM64 hnM hcall habs hrdi hrsi hrdx hrcx
      hr8 hK
  exact key chunk044 chunk044_eq

theorem chunk044_back [WellFormedLayout chunk044] (t : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat) (K : Nat → Nat → Prop) (vs : Nat → Int) (hsl : SlotsOk t M n vs)
    (c p : Nat)
    (hperm : ∀ x < n, perm[x]! < n) (hnM : n ≤ 64 * M) (hM64 : 64 * M < 2 ^ 31)
    (hrowc : SetRep (fun i => gw (M * c + i)) M rows[c]!)
    (hrowp : SetRep (fun i => gw (M * perm[c]! + i)) M rows[perm[c]!]!)
    (hbit : RomCells 8 bitTbl bitsU 64 t.rom)
    (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88) (hdf : s.df = false)
    (hrom : s.rom = t.rom) (habs : Absent bitTbl 512 s.dmem)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 96) ⋆
      Fr t.regs.rsp.toBitVec vs ra (IsoRest R n g gw pp perm M))
    (hnext : NextSpec (fun i => gw (M * c + i)) M p (s.regs.rax.toBitVec.setWidth 32).toInt)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (M * perm[c]!))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 M) (hr12 : s.regs.r12.toBitVec = pp)
    (hr13 : s.regs.r13.toBitVec = g) (hr14 : s.regs.r14.toBitVec = cellAddr 8 g (M * c))
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 c) (hcn : c < n) (hcp : c ≤ p)
    (hpM : p < 64 * M) (hok : ∀ u < c, Iso.RowOK rows perm u)
    (hchk : ∀ q, c < q → q ≤ p → rows[c]!.mem q = true → rows[perm[c]!]!.mem perm[q]! = true)
    (hK1 : c + 1 < n → K (c + 1) (c + 1)) (hK2 : ∀ v, p < v → K c v) :
    Eventually (step1 chunk044.toExecutable)
      (Stop t ra R rows g gw pp perm M K (chunk044.toExecutable.addrOf 45))
      ⟨s, chunk044.toExecutable.addrOf 45⟩ := by
  have key : ∀ (q : Program), q = isautomProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (Stop t ra R rows g gw pp perm M K (q.toExecutable.addrOf 45))
        ⟨s, q.toExecutable.addrOf 45⟩ := by
    intro q hq; subst hq; intro _
    exact back_spec t ra R rows g gw pp perm M K vs hsl c p hperm hnM hM64 hrowc hrowp hbit s hrsp
      hdf hrom habs hmem hnext hrbx hrbp hr12 hr13 hr14 hr15 hcn hcp hpM hok hchk hK1 hK2
  exact key chunk044 chunk044_eq

/-! ## The call to `nextelement`, in the dense program -/

/-- The return address of the `call` (`chunk044`'s index 45). -/
noncomputable abbrev isoRet : Int64 := (letI := chunk044_WF; chunk044.toExecutable.addrOf 45)

/-- `call nextelement`'s target (`.rel (.int64 (-8253))` from the return address) is
`nextelement`'s entry (`chunk027`'s index 0, `0x4058f0`). -/
theorem isoRet_target :
    isoRet + -8253 = (letI := chunk027_WF; chunk027.toExecutable.addrOf 0) := by
  rw [isoRet, chunk044_exe, chunk027_exe]
  decide +kernel

/-- `nextelement`'s contract in the dense program, with `rom` unchanged. -/
theorem next_dense (ws : Nat → BitVec 64) (m : Nat) (pos : Int) (p : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (WordsAt p ws m ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = p)
    (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos)
    (hm : 1 ≤ m) (hM : 64 * m < 2 ^ 31) (hpos : -1 ≤ pos) (hpos' : pos < 64 * m) :
    Eventually (step1 denseProg.toExecutable)
      (fun st => st.pc = ra ∧ (SysV.Ret 0 (WordsAt p ws m ⋆ R) ra t st.data ∧
        NextSpec ws m pos (st.data.regs.rax.toBitVec.setWidth 32).toInt ∧ st.data.dmem = t.dmem ∧
        st.data.rom = t.rom))
      ⟨t, (letI := chunk027_WF; chunk027.toExecutable.addrOf 0)⟩ :=
  eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩)
    (eventually_rom (chunk027_eventually
      (@chunk027_spec chunk027_WF ws m pos p R ra t hcall hrdi hrsi hrdx hm hM hpos hpos')))

/-- At the `call`: row `c` of `g` is `nextelement`'s set, the rest is its frame. -/
theorem call_mem {m : Mem 64} {retA : Int64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {R : Mem 64 → Prop} {n : Nat} {g : BitVec 64} {gw : Nat → BitVec 64} {pp : BitVec 64}
    {perm : Array Nat} {M c : Nat}
    (h : m =⋆ RetCell retA (r - 96) ⋆ Fr r vs ra (IsoRest R n g gw pp perm M)) (hc : c < n) :
    ∃ Rn, m =⋆ RetCell retA (r - 96) ⋆ (Reserve 0 (r - 96) ⋆
      (WordsAt (cellAddr 8 g (M * c)) (fun i => gw (M * c + i)) M ⋆ Rn)) := by
  obtain ⟨F, hF⟩ := CellsAt.row (M := M) g (words gw) hc
  unfold Fr FrD IsoRest at h
  rw [hF] at h
  simp only [Reserve, Owned.zero, emp_sep, wordsAt_eq]
  refine ⟨CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) 0 ⋆ (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆
    (F ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))))), ?_⟩
  have e : (RetCell retA (r - 96) ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) 0 ⋆
      (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ ((CellsAt 8 (cellAddr 8 g (M * c))
        (fun x => words gw (M * c + x)) M ⋆ F) ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))))))) =
      (RetCell retA (r - 96) ⋆ (CellsAt 8 (cellAddr 8 g (M * c))
        (fun x => words gw (M * c + x)) M ⋆ (CellsAt 8 (r - 80) vs 10 ⋆ (cell 4 (r - 84) 0 ⋆
        (Owned 4 (r - 88) ⋆ (RetCell ra r ⋆ (F ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R)))))))) := by
    ac_rfl
  rw [e] at h
  exact h

/-! ## The loop, in the dense program -/

/-- The measure: rows left, then positions left in the row. -/
def isoMeas (n M c p : Nat) : Nat := (n - c) * (64 * M + 1) + (64 * M - p)

theorem isoMeas_row {n M c p : Nat} (h : c + 1 < n) :
    isoMeas n M (c + 1) (c + 1) < isoMeas n M c p := by
  unfold isoMeas
  have e : n - c = (n - (c + 1)) + 1 := by omega
  rw [e, Nat.add_mul, Nat.one_mul]
  omega

theorem isoMeas_pos {n M c p v : Nat} (hp : p < 64 * M) (h : p < v) :
    isoMeas n M c v < isoMeas n M c p := by
  unfold isoMeas; omega

theorem loop_dense (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat}
    (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64)
    (perm : Array Nat) (M : Nat)
    (hperm : ∀ x < n, perm[x]! < n) (hnM : n ≤ 64 * M) (hM64 : 64 * M < 2 ^ 31)
    (hrows : ∀ v < n, SetRep (fun i => gw (M * v + i)) M rows[v]!)
    (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hal : EntryAligned t) :
    ∀ N vs c p (s : MachineData), isoMeas n M c p = N → SlotsOk t M n vs →
      AtCall t ra R rows g gw pp perm M vs isoRet c p s →
      Eventually (step1 denseProg.toExecutable)
        (IsoDone t (IsoRest R n g gw pp perm M) ra (Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm))
        ⟨s, isoRet + -8253⟩ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro vs c p s hN hsl ha
  have hcn := ha.cn
  have hM1 : 1 ≤ M := by have := ha.cn; omega
  obtain ⟨Rn, hRn⟩ := call_mem ha.mem hcn
  have hcall : SysV.Call 0 (WordsAt (cellAddr 8 g (M * c)) (fun i => gw (M * c + i)) M ⋆ Rn)
      isoRet s := by
    refine ⟨?_, ha.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      have h1 := ha.rsp
      have h2 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
      rw [h1]; bv_omega
    · rw [ha.rsp]; exact hRn
  rw [isoRet_target]
  -- The call site: `call_step1` with the segment already at the callee's entry.
  refine call_step1 (Q := fun d => d = s) (ra := isoRet)
    (Post := fun t' d' => SysV.Ret 0 (WordsAt (cellAddr 8 g (M * c)) (fun i => gw (M * c + i)) M ⋆
      Rn) isoRet t' d' ∧ NextSpec (fun i => gw (M * c + i)) M p
        (d'.regs.rax.toBitVec.setWidth 32).toInt ∧ d'.dmem = t'.dmem ∧ d'.rom = t'.rom)
    (.done _ ⟨rfl, rfl⟩)
    (fun d (hd : d = s) => by
      subst hd
      exact next_dense _ M p _ Rn isoRet d hcall ha.rdi ha.rsi
        (by rw [ha.rdx, BitVec.ofInt_natCast]) hM1 hM64 (by omega) (by have := ha.pM; omega))
    (fun _ h => h) fun _ d (hd : _ = s) ⟨hret, hns, hdm, hrm⟩ => ?_
  subst hd
  obtain ⟨hrsp', hdf', ⟨hbx, hbp, h12, h13, h14, h15⟩, -⟩ := hret
  have hK := chunk044_eventually (@chunk044_back chunk044_WF t ra R n rows g gw pp perm M
    (fun c' p' => isoMeas n M c' p' < N) vs hsl c p hperm hnM hM64 (hrows c hcn)
    (hrows _ (hperm c hcn)) hbit d
    (by rw [hrsp', ha.rsp]; bv_omega) hdf' (by rw [hrm, ha.rom]) (by rw [hdm]; exact ha.absent)
    (by rw [hdm]; exact Owned.intro ha.mem (Int.toBytes_length _ _)) hns
    (by rw [hbx]; exact ha.rbx) (by rw [hbp]; exact ha.rbp) (by rw [h12]; exact ha.r12)
    (by rw [h13]; exact ha.r13) (by rw [h14]; exact ha.r14) (by rw [h15]; exact ha.r15)
    hcn ha.cp ha.pM ha.ok ha.chk (fun h => hN ▸ isoMeas_row h)
    (fun v h => hN ▸ isoMeas_pos ha.pM h))
  refine eventually_trans _ _ _ _ hK fun st hst => ?_
  rcases hst with hd | ⟨hpc, vs', c', p', hlt, hsl', ha'⟩
  · exact .done _ hd
  · obtain ⟨d', pc'⟩ := st
    simp only at hpc
    subst hpc
    exact ih _ hlt vs' c' p' d' rfl hsl' ha'

/-! ## The contract -/

/-- `isautom`'s entry in the dense image. -/
noncomputable def denseIsautom : Int64 := denseProg.toExecutable.addrOf 7288

/-- **`isautom` in the dense image.** For an undirected graph (`digraph = 0`): `g` is `n` rows of
`M` setwords (`gw`, row `v` from word `M * v`, representing `rows[v]`), `perm` an `int` array
of `n` vertices; naugraph.c's `bit[]` is read from `.rodata`, which data memory must not shadow.
It makes no system call; `eax` is HexGraphIso's `isautom ⟨rows⟩ perm`. -/
theorem dense_isautom_spec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat) (M : Nat) (R : Mem 64 → Prop)
    (ra : Int64) :
    ProcSpec denseImage denseIsautom ra
      (fun _ t => SysV.Call 96 (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))
          ra t ∧
        t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = pp ∧
        t.regs.rdx.toBitVec.setWidth 32 = 0#32 ∧
        t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
        t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
        (∀ v < n, SetRep (fun i => gw (M * v + i)) M rows[v]!) ∧ (∀ x < n, perm[x]! < n) ∧
        n ≤ 64 * M ∧ 64 * M < 2 ^ 31 ∧
        t.rom = denseImage.romMem ∧ Absent bitTbl 512 t.dmem)
      (fun os t os' s => os' = os ∧
        SysV.Ret 96 (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R)) ra t s ∧
        s.regs.rax.toBitVec.setWidth 32 =
          (if Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm then 1#32 else 0#32)) := by
  refine ProcSpec.of_step1 fun t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hrows, hperm, hnM, hM64,
    hrom, habs⟩ => ?_
  have hbit : RomCells 8 bitTbl bitsU 64 t.rom := hrom ▸ dense_bitTbl
  rw [denseImage_exe, denseIsautom, ← show (letI := chunk044_WF;
    chunk044.toExecutable.addrOf 0) = denseProg.toExecutable.addrOf 7288 from chunk044_addrOf 0
    (by omega)]
  have h0 := chunk044_eventually (@chunk044_entry chunk044_WF t ra R n rows g gw pp perm M
    (fun _ _ => True) hperm hM64 hnM hcall habs hrdi hrsi hrdx hrcx hr8 trivial)
  refine eventually_trans _ _ _ _ h0 fun st hst => ?_
  rcases hst with hd | ⟨hpc, vs, c, p, -, hsl, ha⟩
  · exact .done _ hd
  · obtain ⟨d, pc⟩ := st
    simp only at hpc
    subst hpc
    exact loop_dense t ra R rows g gw pp perm M hperm hnM hM64 hrows hbit hcall.1 _ vs c p d rfl
      hsl ha

end Track4.Fn
