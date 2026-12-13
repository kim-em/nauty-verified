import Track4.Sp.Lib.Memset
import NautyVerified.Spec.Setwords
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `permset`

`permset(set1, set2, m, perm)` (nautil.c): `set2` becomes the image of the set `set1` under
`perm`. For `m = 1` gcc keeps the image word in `rsi` and stores it at the end; otherwise it
clears `set2` with `memset` (guarded by `set2 < set2 + 8 m`) and or-s `bit[perm[64 w + b] & 63]`
into word `perm[64 w + b] >> 6` for each set bit `b` of each word `w`. Set bits are taken from the
most significant end: `bsr; xor $63` is `clz`, and `setw ^= bit[b]` clears it.
The result is HexGraphIso's `s.permset perm`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open NautyVerified.Proofs.Nextelement (LeadBit)
open Hex.GraphIso.Nauty (VSet)

def permsetProg : Program := [
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L405a9f"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := none, idx := some { reg := Reg64.r13, scale := Width.W64 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rdx, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nc) "L405a2b"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-16603)))))),
  (Kraken.Directive.label "L405a2b"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L405a96"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 5))),
  (Kraken.Directive.label "L405a38"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.r9, scale := Width.W64 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L405a8d"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 8))),
  (Kraken.Directive.label "L405a50"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.bsr (Reg.low (Reg64.rax) (Width.W64)) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 63))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rcx, scale := Width.W64 }, disp := ConstExpr.int64 4266112 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rcx, scale := Width.W64 }, disp := ConstExpr.int64 4266112 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L405a50"))),
  (Kraken.Directive.label "L405a8d"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L405a38"))),
  (Kraken.Directive.label "L405a96"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.label "L405a9f"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := none, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L405a96"))),
  (Kraken.Directive.label "L405ab0"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.bsr (Reg.low (Reg64.rax) (Width.W64)) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 63))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 4266112 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 4266112 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L405ab0"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 10)))]

namespace Permset

/-! ## The pure specification

`Inv w1 perm M wi x w2`: while scanning word `wi` of `set1` (`w1`), with `x` the bits of that word
not yet taken, `set2`'s words `w2` hold exactly the images of the members taken so far: those in
earlier words, and those of word `wi` no longer in `x`. -/

/-- Taken members: in an earlier word, or in word `wi` and cleared from `x`. -/
def Taken (w1 : Nat → BitVec 64) (M wi : Nat) (x : BitVec 64) (u : Nat) : Prop :=
  u < 64 * M ∧ SetwordsMem w1 u = true ∧ (u / 64 < wi ∨ (u / 64 = wi ∧ x.getMsbD (u % 64) = false))

/-- The loop invariant. -/
def Inv (w1 : Nat → BitVec 64) (perm : Array Nat) (M wi : Nat) (x : BitVec 64)
    (w2 : Nat → BitVec 64) : Prop :=
  (∀ v < 64 * M, SetwordsMem w2 v = true ↔ ∃ u, Taken w1 M wi x u ∧ perm[u]! = v) ∧
  (∀ j < 64, x.getMsbD j = true → (w1 wi).getMsbD j = true)

theorem setwordsMem_addW (ws : Nat → BitVec 64) (y v : Nat) :
    SetwordsMem (addW ws y) v = (SetwordsMem ws v || decide (v = y)) := by
  simp only [SetwordsMem, addW]
  by_cases hw : v / 64 = y / 64
  · rw [ite_eq_left hw, BitVec.getMsbD_or,
      NautyVerified.Spec.getMsbD_bitAt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    congr 1
    by_cases hvy : v = y
    · subst hvy; simp
    · have : v % 64 ≠ y % 64 := fun h' => hvy (by omega)
      simp [this, hvy]
  · rw [ite_eq_right hw]
    have : v ≠ y := fun h' => hw (by rw [h'])
    simp [this]

theorem Inv.congr {w1 : Nat → BitVec 64} {perm : Array Nat} {M wi : Nat} {x : BitVec 64}
    {w2 w2' : Nat → BitVec 64} (h : Inv w1 perm M wi x w2)
    (he : ∀ v < 64 * M, SetwordsMem w2' v = SetwordsMem w2 v) : Inv w1 perm M wi x w2' :=
  ⟨fun v hv => by rw [he v hv]; exact h.1 v hv, h.2⟩

/-- The empty `set2` before word 0. -/
theorem inv_start (w1 : Nat → BitVec 64) (perm : Array Nat) (M : Nat) :
    Inv w1 perm M 0 (w1 0) (fun _ => 0) := by
  refine ⟨fun v _ => ⟨fun h => by simp [SetwordsMem] at h, ?_⟩, fun _ _ h => h⟩
  rintro ⟨u, ⟨-, hs, h | ⟨h1, h2⟩⟩, -⟩
  · omega
  · simp only [SetwordsMem, h1] at hs; rw [hs] at h2; exact absurd h2 (by decide)

/-- Word `wi` done (`x = 0`): the next word starts. -/
theorem inv_next {w1 : Nat → BitVec 64} {perm : Array Nat} {M wi : Nat} {w2 : Nat → BitVec 64}
    (h : Inv w1 perm M wi 0 w2) : Inv w1 perm M (wi + 1) (w1 (wi + 1)) w2 := by
  refine ⟨fun v hv => (h.1 v hv).trans ?_, fun _ _ h => h⟩
  constructor
  · rintro ⟨u, ⟨hu, hs, hw⟩, hp⟩
    exact ⟨u, ⟨hu, hs, .inl (by rcases hw with hw | ⟨hw, -⟩ <;> omega)⟩, hp⟩
  · rintro ⟨u, ⟨hu, hs, hw⟩, hp⟩
    refine ⟨u, ⟨hu, hs, ?_⟩, hp⟩
    rcases hw with hw | ⟨hw, h2⟩
    · by_cases e : u / 64 = wi
      · exact .inr ⟨e, by simp⟩
      · exact .inl (by omega)
    · simp only [SetwordsMem, hw] at hs; rw [hs] at h2; exact absurd h2 (by decide)

theorem getMsbD_xor_bitAt (x : BitVec 64) {c j : Nat} (hc : c < 64) (hj : j < 64) :
    (x ^^^ bitAt c).getMsbD j = (x.getMsbD j ^^ decide (j = c)) := by
  rw [BitVec.getMsbD_xor, NautyVerified.Spec.getMsbD_bitAt hc hj]

/-- One bit taken: `c` the leading bit of `x`, member `64 wi + c` of `set1`, its image added. -/
theorem inv_step {w1 : Nat → BitVec 64} {perm : Array Nat} {M wi : Nat} {x : BitVec 64}
    {w2 : Nat → BitVec 64} (h : Inv w1 perm M wi x w2) (hwi : wi < M) {c : Nat}
    (hc : LeadBit x c) :
    Inv w1 perm M wi (x ^^^ bitAt c) (addW w2 perm[64 * wi + c]!) := by
  obtain ⟨hc64, hcx, -⟩ := hc
  have hu : (64 * wi + c) / 64 = wi := by omega
  have hu' : (64 * wi + c) % 64 = c := by omega
  refine ⟨fun v hv => ?_, fun j hj hx => ?_⟩
  · rw [setwordsMem_addW, Bool.or_eq_true, h.1 v hv, decide_eq_true_eq]
    constructor
    · rintro (⟨u, ⟨hu1, hs, hw⟩, hp⟩ | rfl)
      · refine ⟨u, ⟨hu1, hs, ?_⟩, hp⟩
        rcases hw with hw | ⟨hw, h2⟩
        · exact .inl hw
        · refine .inr ⟨hw, ?_⟩
          rw [getMsbD_xor_bitAt x hc64 (Nat.mod_lt _ (by decide)), h2]
          have : u % 64 ≠ c := fun e => by rw [e, hcx] at h2; exact absurd h2 (by decide)
          simp [this]
      · refine ⟨64 * wi + c, ⟨by omega, ?_, .inr ⟨hu, ?_⟩⟩, rfl⟩
        · simp only [SetwordsMem, hu, hu']; exact h.2 c hc64 hcx
        · rw [hu', getMsbD_xor_bitAt x hc64 hc64, hcx]; simp
    · rintro ⟨u, ⟨hu1, hs, hw⟩, hp⟩
      rcases hw with hw | ⟨hw, h2⟩
      · exact .inl ⟨u, ⟨hu1, hs, .inl hw⟩, hp⟩
      · rw [getMsbD_xor_bitAt x hc64 (Nat.mod_lt _ (by decide))] at h2
        by_cases e : u % 64 = c
        · right; rw [← hp]; congr 1; omega
        · left
          refine ⟨u, ⟨hu1, hs, .inr ⟨hw, ?_⟩⟩, hp⟩
          simpa [e] using h2
  · rw [getMsbD_xor_bitAt x hc64 hj] at hx
    by_cases e : j = c
    · subst e; exact h.2 j hj hcx
    · simp [e] at hx; exact h.2 j hj hx

/-- All words done: `set2` represents the image. -/
theorem inv_done {n : Nat} {w1 : Nat → BitVec 64} {s : VSet n} {perm : Array Nat} {M : Nat}
    {w2 : Nat → BitVec 64} (hs : SetRep w1 M s) (hp : ∀ u < n, perm[u]! < n) {x : BitVec 64}
    (h : Inv w1 perm M M x w2) : SetRep w2 M (s.permset perm) := by
  refine ⟨hs.1, fun v hv => ?_⟩
  rw [VSet.permset, VSet.mem_image]
  apply Bool.eq_iff_iff.2
  rw [h.1 v hv, List.any_eq_true]
  constructor
  · rintro ⟨u, ⟨hu1, hsu, hw⟩, rfl⟩
    have hmu : s.mem u = true := by rw [← hs.2 u hu1]; exact hsu
    have hun := VSet.mem_lt hmu
    refine ⟨u, List.mem_range.2 hun, ?_⟩
    simp [hmu, hp u hun]
  · rintro ⟨u, hu, hb⟩
    have hun := List.mem_range.1 hu
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    obtain ⟨⟨hmu, rfl⟩, -⟩ := hb
    have hu1 : u < 64 * M := Nat.lt_of_lt_of_le hun hs.1
    refine ⟨u, ⟨hu1, by rw [hs.2 u hu1]; exact hmu, .inl (by omega)⟩, rfl⟩

/-- `x ^^^ bitAt c` clears a set bit: the measure decreases. -/
theorem xor_lt {x : BitVec 64} {c : Nat} (hc : LeadBit x c) : (x ^^^ bitAt c).toNat < x.toNat := by
  obtain ⟨hc64, hcx, -⟩ := hc
  have e : x ^^^ bitAt c = x &&& ~~~ bitAt c := by
    apply BitVec.eq_of_getMsbD_eq
    intro j hj
    rw [getMsbD_xor_bitAt x hc64 hj, BitVec.getMsbD_and, BitVec.getMsbD_not,
      NautyVerified.Spec.getMsbD_bitAt hc64 hj]
    by_cases e : j = c
    · subst e; simp [hcx, hj]
    · simp [e, hj]
  have hne : x ^^^ bitAt c ≠ x := fun h' => by
    have := congrArg (·.getMsbD c) h'
    simp only [getMsbD_xor_bitAt x hc64 hc64, hcx] at this
    simp at this
  have hle : (x ^^^ bitAt c).toNat ≤ x.toNat := by
    rw [e, BitVec.toNat_and]; exact Nat.and_le_left
  have : (x ^^^ bitAt c).toNat ≠ x.toNat := fun h' => hne (BitVec.eq_of_toNat_eq h')
  omega

theorem xor_eq_zero_iff (x y : BitVec 64) : x ^^^ y = 0#64 ↔ x = y := by
  constructor
  · intro h; have := congrArg (· ^^^ y) h; simpa [BitVec.xor_assoc] using this
  · rintro rfl; simp

/-! ## Memory

`permset` pushes five registers; with `memset`'s return address that is 48 bytes of stack. From
the entry `rsp` `r`: the saved `rbx`, `rbp`, `r12`, `r13`, `r14` in five slots from `r - 40`, and
`memset`'s return-address slot at `r - 48`. -/

/-- The saved registers in the slots. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 0 = t.regs.rbx.toBitVec.toInt ∧ vs 1 = t.regs.rbp.toBitVec.toInt ∧
  vs 2 = t.regs.r12.toBitVec.toInt ∧ vs 3 = t.regs.r13.toBitVec.toInt ∧
  vs 4 = t.regs.r14.toBitVec.toInt

/-- The caller's memory: `set1`, `set2` (words `w2`), `perm`, and the rest `R`. -/
abbrev Rest (R : Mem 64 → Prop) (p1 p2 pp : BitVec 64) (w1 w2 : Nat → BitVec 64)
    (perm : Array Nat) (M n : Nat) : Mem 64 → Prop :=
  CellsAt 8 p1 (words w1) M ⋆ (CellsAt 8 p2 (words w2) M ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))

/-- The frame: the slots, the return address `ra` at `r`, and the caller's memory. -/
def Fr (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (Q : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆ Q)

theorem reserve48 (r : BitVec 64) : Reserve 48 r = Owned 8 (r - 48) ⋆ Owned 40 (r - 40) := by
  rw [Reserve, show (48 : Nat) = 8 + 40 from rfl, Owned.split 8 _ _ (by omega),
    show r - BitVec.ofNat 64 (8 + 40) = r - 48 from rfl, show r - 48 + 8#64 = r - 40 by bv_omega]

theorem sep_at_eq' {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- The caller's view at the entry, as the frame with unknown slots. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {Q : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 48 r ⋆ Q)) :
    ∃ vs, m =⋆ Owned 8 (r - 48) ⋆ Fr r vs ra Q := by
  rw [reserve48] at h
  have e : (RetCell ra r ⋆ ((Owned 8 (r - 48) ⋆ Owned 40 (r - 40)) ⋆ Q)) =
      (Owned 40 (r - 40) ⋆ (Owned 8 (r - 48) ⋆ (RetCell ra r ⋆ Q))) := by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 40) 5 m1 (by omega) h1
  refine ⟨vs, ?_⟩
  have e' : (Owned 8 (r - 48) ⋆ Fr r vs ra Q) =
      (CellsAt 8 (r - 40) vs 5 ⋆ (Owned 8 (r - 48) ⋆ (RetCell ra r ⋆ Q))) := by
    unfold Fr; ac_rfl
  rw [e']
  exact ⟨m1, m2, hu, hd, hvs, h2⟩

/-- Back to the caller's view: the frame is the reservation again. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {Q : Mem 64 → Prop} (h : m =⋆ Owned 8 (r - 48) ⋆ Fr r vs ra Q) :
    m =⋆ Owned 8 r ⋆ (Reserve 48 r ⋆ Q) := by
  unfold Fr at h
  have h' : m =⋆ Owned 8 (r - 48) ⋆ (Owned 40 (r - 40) ⋆ (Owned 8 r ⋆ Q)) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun m' h => CellsAt.owned 8 _ vs 5 m' (by omega) h) (fun _ h => sep_mono
      (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h
  rw [reserve48]
  have e : (Owned 8 r ⋆ ((Owned 8 (r - 48) ⋆ Owned 40 (r - 40)) ⋆ Q)) =
      (Owned 8 (r - 48) ⋆ (Owned 40 (r - 40) ⋆ (Owned 8 r ⋆ Q))) := by ac_rfl
  rw [e]; exact h'

/-- Slot `i` of the frame. -/
theorem slot_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int}
    {ra : Int64} {Q : Mem 64 → Prop} (h : m =⋆ A ⋆ Fr r vs ra Q) {i : Nat} (hi : i < 5) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 40) i)) ⋆ F := by
  unfold Fr at h
  rw [sep_comm_l] at h
  exact CellsAt.load h hi

/-- A store into slot `i`. -/
theorem slot_store {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int}
    {ra : Int64} {Q : Mem 64 → Prop} (h : m =⋆ A ⋆ Fr r vs ra Q) {i : Nat} (hi : i < 5)
    {a : BitVec 64} (ha : a = cellAddr 8 (r - 40) i) (v : Int) :
    m.storeInt a 8 v =⋆ A ⋆ Fr r (upd vs i v) ra Q := by
  subst ha
  unfold Fr at h ⊢
  rw [sep_comm_l] at h ⊢
  exact CellsAt.store h hi v

/-- The return address above the frame. -/
theorem ret_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int}
    {ra : Int64} {Q : Mem 64 → Prop} (h : m =⋆ A ⋆ Fr r vs ra Q) :
    ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold Fr at h
  refine ⟨A ⋆ (CellsAt 8 (r - 40) vs 5 ⋆ Q), ?_⟩
  have e : (RetCell ra r ⋆ (A ⋆ (CellsAt 8 (r - 40) vs 5 ⋆ Q))) =
      (A ⋆ (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆ Q))) := by ac_rfl
  rw [e]; exact h

theorem ofInt_toInt_bytes' (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 0)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 1)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 2)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 3)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 4)))) = t.regs.r14 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  rw [h0, h1, h2, h3, h4]
  exact ⟨ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _,
    ofInt_toInt_bytes' _⟩

/-- Returned to `ra` with `set2` representing the image. -/
def PDone (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 : Nat → BitVec 64) {n : Nat} (s : VSet n) (perm : Array Nat) (M : Nat)
    (st : MachineState) : Prop :=
  st.pc = ra ∧ ∃ w2', SetRep w2' M (s.permset perm) ∧
    SysV.Ret 48 (Rest R p1 p2 pp w1 w2' perm M n) ra t st.data ∧ st.data.rom = t.rom

/-- After the entry (`rsp = r - 40`, the five registers saved): what every block keeps, with
`set2`'s words `w2`. -/
structure Body (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (s : MachineData) :
    Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40
  df : s.df = false
  r15 : s.regs.r15 = t.regs.r15
  rom : s.rom = t.rom
  absent : Absent nautilBit 512 s.dmem
  mem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 48) ⋆
    Fr t.regs.rsp.toBitVec vs ra (Rest R p1 p2 pp w1 w2 perm M n)
  saved : SavedOk t vs
  rbx : s.regs.rbx.toBitVec = p2
  rbp : s.regs.rbp.toBitVec = pp
  r12 : s.regs.r12.toBitVec = p1

section Blocks
variable [WellFormedLayout permsetProg]

/-- The five `pop`s and `ret` (from `L405a46`, index 53, or the copy at index 78). -/
theorem exit_spec (k : Nat) (hk : k = 53 ∨ k = 78) (t : MachineData) (R : Mem 64 → Prop)
    (ra : Int64) (p1 p2 pp : BitVec 64) (w1 w2 : Nat → BitVec 64) {n : Nat} (sv : VSet n)
    (perm : Array Nat) (M : Nat) (vs : Nat → Int) (hsl : SavedOk t vs)
    (hrep : SetRep w2 M (sv.permset perm)) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40) (hdf : s.df = false)
    (hr15 : s.regs.r15 = t.regs.r15) (hrom : s.rom = t.rom)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 48) ⋆
      Fr t.regs.rsp.toBitVec vs ra (Rest R p1 p2 pp w1 w2 perm M n)) :
    Eventually (step1 permsetProg.toExecutable) (PDone t R ra p1 p2 pp w1 sv perm M)
      ⟨s, permsetProg.toExecutable.addrOf k⟩ := by
  obtain ⟨F0, h0⟩ := slot_load hmem (i := 0) (by omega)
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := slot_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 4) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e0, e1, e2, e3, e4⟩ := slots_regs hsl
  rcases hk with rfl | rfl <;>
  · sym =>
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' h0 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp] <;> bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' h1 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp] <;> bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' h2 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp] <;> bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp] <;> bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp] <;> bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hr (by simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    refine .done _ ⟨?_, w2, hrep, ⟨?_, hdf, ⟨e0, e1, e2, e3, e4, hr15⟩, ret_mem hmem⟩, hrom⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega


/-- The entry: five `push`es and the copies of the arguments, then `cmp $1, %edx; je`. -/
theorem pro_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) {n : Nat} (perm : Array Nat) (M : Nat)
    (P : MachineState → Prop)
    (hcall : SysV.Call 48 (Rest R p1 p2 pp w1 w2 perm M n) ra t)
    (habs : Absent nautilBit 512 t.dmem)
    (hrdi : t.regs.rdi.toBitVec = p1) (hrsi : t.regs.rsi.toBitVec = p2)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hrcx : t.regs.rcx.toBitVec = pp)
    (hM : 0 < M) (hM2 : M < 33554432)
    (hone : M = 1 → ∀ vs s, Body t R ra p1 p2 pp w1 w2 perm M n vs s →
      s.regs.rsi.toBitVec = p2 → s.regs.rdi.toBitVec = p1 →
      Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 60⟩)
    (hmany : M ≠ 1 → ∀ vs s, Body t R ra p1 p2 pp w1 w2 perm M n vs s →
      s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M →
      s.regs.rsi.toBitVec = p2 →
      Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 10⟩) :
    Eventually (step1 permsetProg.toExecutable) P
      ⟨t, permsetProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨vs0, hm0⟩ := entry_mem hmem
  obtain ⟨F4, hF4⟩ := slot_load hm0 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF4 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (t.regs.rsp.toBitVec - 40) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega
  clear_value a4; subst ha4
  have habs1 := habs.store hF4 (Int.toBytes_length _ _) t.regs.r14.toBitVec.toInt
  have hm1 := slot_store hm0 (i := 4) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at habs1 hm1 ⊢
  obtain ⟨F3, hF3⟩ := slot_load hm1 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF3 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (t.regs.rsp.toBitVec - 40) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega
  clear_value a3; subst ha3
  have habs2 := habs1.store hF3 (Int.toBytes_length _ _) t.regs.r13.toBitVec.toInt
  have hm2 := slot_store hm1 (i := 3) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at habs2 hm2 ⊢
  obtain ⟨F2, hF2⟩ := slot_load hm2 (i := 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF2 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (t.regs.rsp.toBitVec - 40) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega
  clear_value a2; subst ha2
  have habs3 := habs2.store hF2 (Int.toBytes_length _ _) t.regs.r12.toBitVec.toInt
  have hm3 := slot_store hm2 (i := 2) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at habs3 hm3 ⊢
  obtain ⟨F1, hF1⟩ := slot_load hm3 (i := 1) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF1 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = cellAddr 8 (t.regs.rsp.toBitVec - 40) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega
  clear_value a1; subst ha1
  have habs4 := habs3.store hF1 (Int.toBytes_length _ _) t.regs.rbp.toBitVec.toInt
  have hm4 := slot_store hm3 (i := 1) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at habs4 hm4 ⊢
  obtain ⟨F0, hF0⟩ := slot_load hm4 (i := 0) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF0 (by simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have ha0 : a0 = cellAddr 8 (t.regs.rsp.toBitVec - 40) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr] <;> bv_omega
  clear_value a0; subst ha0
  have habs5 := habs4.store hF0 (Int.toBytes_length _ _) t.regs.rbx.toBitVec.toInt
  have hm5 := slot_store hm4 (i := 0) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at habs5 hm5 ⊢
  sym => kstep 3; tactic =>
  rename_i v _
  have hv : v = BitVec.setWidth 32 t.regs.rdx.toBitVec - 1#32 := by
    simp (config := { zetaDelta := true })
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]
  clear_value v; subst hv
  have hsav : SavedOk t (upd (upd (upd (upd (upd vs0 4 t.regs.r14.toBitVec.toInt) 3
      t.regs.r13.toBitVec.toInt) 2 t.regs.r12.toBitVec.toInt) 1 t.regs.rbp.toBitVec.toInt) 0
      t.regs.rbx.toBitVec.toInt) := by
    simp [SavedOk, upd]
  generalize upd (upd (upd (upd (upd vs0 4 t.regs.r14.toBitVec.toInt) 3
      t.regs.r13.toBitVec.toInt) 2 t.regs.r12.toBitVec.toInt) 1 t.regs.rbp.toBitVec.toInt) 0
      t.regs.rbx.toBitVec.toInt = vs1 at hsav hm5
  have hrsp : cellAddr 8 (t.regs.rsp.toBitVec - 40) 0 = t.regs.rsp.toBitVec - 40 := by
    simp [cellAddr]
  by_cases h1 : M = 1
  · subst h1
    have hz : (BitVec.setWidth 32 t.regs.rdx.toBitVec - 1#32 == BitVec.zero 32) = true := by
      rw [hrdx]; rfl
    simp only [hz, ↓reduceIte]
    refine hone rfl vs1 _ ?_ hrsi hrdi
    exact ⟨hrsp, hdf, rfl, rfl, habs5, hm5, hsav, hrsi, hrcx, hrdi⟩
  · have hc : (BitVec.setWidth 32 t.regs.rdx.toBitVec - 1#32 == BitVec.zero 32) = false := by
      rw [hrdx]
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro h; apply h1
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub] at this
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine hmany h1 vs1 _ ?_ hrdx hrsi
    exact ⟨hrsp, hdf, rfl, rfl, habs5, hm5, hsav, hrsi, hrcx, hrdi⟩



/-- At `memset`'s entry: `memset(set2, 0, 8 m)`, with the return address `retA` at `r - 48`. -/
structure AtMemset (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (retA : Int64)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 48
  df : s.df = false
  r15 : s.regs.r15 = t.regs.r15
  rom : s.rom = t.rom
  absent : Absent nautilBit 512 s.dmem
  mem : s.dmem =⋆ RetCell retA (t.regs.rsp.toBitVec - 48) ⋆
    Fr t.regs.rsp.toBitVec vs ra (Rest R p1 p2 pp w1 w2 perm M n)
  saved : SavedOk t vs
  rbx : s.regs.rbx.toBitVec = p2
  rbp : s.regs.rbp.toBitVec = pp
  r12 : s.regs.r12.toBitVec = p1
  r13 : s.regs.r13.toBitVec = BitVec.ofNat 64 M
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 M
  rdi : s.regs.rdi.toBitVec = p2
  rsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8
  rdx : s.regs.rdx.toBitVec.toNat = 8 * M

/-- `m > 1`: `movslq %edx, %r13; mov %edx, %r14d; lea (,%r13,8), %rdx; lea (%rsi,%rdx), %rdi;
cmp %rdi, %rsi; jae` (not taken: `set2` does not wrap), `sub %rdx, %rdi; xor %esi, %esi;
call memset`. -/
theorem pre_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (s : MachineData)
    (hb : Body t R ra p1 p2 pp w1 w2 perm M n vs s)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hrsi : s.regs.rsi.toBitVec = p2)
    (hM : 0 < M) (hM2 : M < 33554432) (hp2 : p2.toNat + 8 * M < 2 ^ 64) :
    Eventually (step1 permsetProg.toExecutable)
      (fun st => st.pc = permsetProg.toExecutable.addrOf 19 + -16603 ∧
        AtMemset t R ra p1 p2 pp w1 w2 perm M n vs (permsetProg.toExecutable.addrOf 19) st.data)
      ⟨s, permsetProg.toExecutable.addrOf 10⟩ := by
  have hd : BitVec.ofNat 32 s.regs.rdx.toNat = BitVec.ofNat 32 M := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hrdx]
  have h8 : 0#64 + BitVec.ofNat 64 M * BitVec.ofInt 64 ((8 : Nat) : Int) = BitVec.ofNat 64 (8 * M) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
  have h1 : ∀ x : BitVec 64, x * BitVec.ofInt 64 ((1 : Nat) : Int) = x := fun x => by
    simp
  sym => kstep 4; tactic =>
  kaddr
  simp only [hd, signExtend_ofNat32' (by omega : M < 2 ^ 31), h8, h1, hrsi]
  sym => kstep 2; tactic =>
  rename_i v _
  have hv : v = s.regs.rsi.toBitVec - (p2 + BitVec.ofNat 64 (8 * M)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0']
  clear_value v; subst hv
  have hlt : (p2 + BitVec.ofNat 64 (8 * M)).toNat = p2.toNat + 8 * M := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * M < 2 ^ 64),
      Nat.mod_eq_of_lt hp2]
  have hc : (!((s.regs.rsi.toBitVec - (p2 + BitVec.ofNat 64 (8 * M))).unsigned !=
      s.regs.rsi.toBitVec.unsigned -
        (BitVec.ofNat 64 (BitVec.ofNat 64 (p2 + BitVec.ofNat 64 (8 * M)).toNat).toNat).unsigned)) =
      false := by
    have := p2.isLt
    simp only [ofNat_toNat_bv, hrsi, BitVec.unsigned, hlt]
    simp [BitVec.toNat_sub]
    omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨bs, hbs, hm⟩ := Owned.elim hb.mem
  have hr := hb.rsp
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' hm (by simp (config := { zetaDelta := true }) only [hr] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i vdi _ vsi _ vr
  have hvr : vr = t.regs.rsp.toBitVec - 48 := by
    simp (config := { zetaDelta := true }) only [hr] <;> bv_omega
  have hvdi : vdi = p2 := by
    simp (config := { zetaDelta := true }) only; bv_omega
  have hvsi : vsi = 0#32 := by
    simp (config := { zetaDelta := true })
  clear_value vr vdi vsi; subst hvr hvdi hvsi
  refine .done _ ⟨rfl, ?_⟩
  exact { rsp := rfl, df := hb.df, r15 := hb.r15, rom := hb.rom,
          absent := hb.absent.store hm hbs _,
          mem := Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩ _,
          saved := hb.saved, rbx := hb.rbx, rbp := hb.rbp, r12 := hb.r12, r13 := rfl,
          r14 := by simp, rdi := rfl, rsi := by simp, rdx := by simp; omega }







end Blocks

/-- In the loops of `m > 1`: word index `wi` in `r9`, `m` in `r13`. -/
structure Loop (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (wi : Nat)
    (s : MachineData) : Prop where
  body : Body t R ra p1 p2 pp w1 w2 perm M n vs s
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 wi
  r13 : s.regs.r13.toBitVec = BitVec.ofNat 64 M

theorem p1_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {R : Mem 64 → Prop}
    {p1 p2 pp : BitVec 64} {w1 w2 : Nat → BitVec 64} {perm : Array Nat} {M n : Nat}
    (h : m =⋆ Owned 8 (r - 48) ⋆ Fr r vs ra (Rest R p1 p2 pp w1 w2 perm M n)) {i : Nat}
    (hi : i < M) : ∃ F, m =⋆ Eq ((Int.toBytes 8 (words w1 i)).At (cellAddr 8 p1 i)) ⋆ F := by
  unfold Fr at h
  have e : (Owned 8 (r - 48) ⋆ (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆
      Rest R p1 p2 pp w1 w2 perm M n))) = (CellsAt 8 p1 (words w1) M ⋆ (Owned 8 (r - 48) ⋆
      (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆ (CellsAt 8 p2 (words w2) M ⋆
      (CellsAt 4 pp (arrInt perm) n ⋆ R)))))) := by unfold Rest; ac_rfl
  rw [e] at h
  exact CellsAt.load h hi

theorem perm_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {R : Mem 64 → Prop}
    {p1 p2 pp : BitVec 64} {w1 w2 : Nat → BitVec 64} {perm : Array Nat} {M n : Nat}
    (h : m =⋆ Owned 8 (r - 48) ⋆ Fr r vs ra (Rest R p1 p2 pp w1 w2 perm M n)) {i : Nat}
    (hi : i < n) : ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt perm i)).At (cellAddr 4 pp i)) ⋆ F := by
  unfold Fr at h
  have e : (Owned 8 (r - 48) ⋆ (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆
      Rest R p1 p2 pp w1 w2 perm M n))) = (CellsAt 4 pp (arrInt perm) n ⋆ (Owned 8 (r - 48) ⋆
      (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆ (CellsAt 8 p1 (words w1) M ⋆
      (CellsAt 8 p2 (words w2) M ⋆ R)))))) := by unfold Rest; ac_rfl
  rw [e] at h
  exact CellsAt.load h hi

theorem p2_split {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {R : Mem 64 → Prop}
    {p1 p2 pp : BitVec 64} {w1 w2 : Nat → BitVec 64} {perm : Array Nat} {M n : Nat}
    (h : m =⋆ Owned 8 (r - 48) ⋆ Fr r vs ra (Rest R p1 p2 pp w1 w2 perm M n)) :
    m =⋆ CellsAt 8 p2 (words w2) M ⋆ (Owned 8 (r - 48) ⋆ (CellsAt 8 (r - 40) vs 5 ⋆
      (RetCell ra r ⋆ (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))))) := by
  unfold Fr at h
  have e : (Owned 8 (r - 48) ⋆ (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆
      Rest R p1 p2 pp w1 w2 perm M n))) = (CellsAt 8 p2 (words w2) M ⋆ (Owned 8 (r - 48) ⋆
      (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆ (CellsAt 8 p1 (words w1) M ⋆
      (CellsAt 4 pp (arrInt perm) n ⋆ R)))))) := by unfold Rest; ac_rfl
  rw [e] at h; exact h

theorem p2_join {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {R : Mem 64 → Prop}
    {p1 p2 pp : BitVec 64} {w1 w2 : Nat → BitVec 64} {perm : Array Nat} {M n : Nat}
    (h : m =⋆ CellsAt 8 p2 (words w2) M ⋆ (Owned 8 (r - 48) ⋆ (CellsAt 8 (r - 40) vs 5 ⋆
      (RetCell ra r ⋆ (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R)))))) :
    m =⋆ Owned 8 (r - 48) ⋆ Fr r vs ra (Rest R p1 p2 pp w1 w2 perm M n) := by
  unfold Fr
  have e : (Owned 8 (r - 48) ⋆ (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆
      Rest R p1 p2 pp w1 w2 perm M n))) = (CellsAt 8 p2 (words w2) M ⋆ (Owned 8 (r - 48) ⋆
      (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆ (CellsAt 8 p1 (words w1) M ⋆
      (CellsAt 4 pp (arrInt perm) n ⋆ R)))))) := by unfold Rest; ac_rfl
  rw [e]; exact h

section Loops
variable [WellFormedLayout permsetProg]

/-- A label takes no space: its address is the next directive's. -/
theorem label_addr (k : Nat) (l : String) (h : permsetProg[k]? = some (.label l)) :
    permsetProg.toExecutable.addrOf k = permsetProg.toExecutable.addrOf (k + 1) := by
  have hc : permsetProg.toExecutable.program[k]? =
      some ⟨.label l, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, h, Option.map_some]
    congr
    simp only [Kraken.Layout.size, h]
  rw [Kraken.Executable.addrOf_succ _ hc]
  simp

/-- `L4059db`, after
 `memset`: `xor %r9d, %r9d; test %r14d, %r14d; jle` (not taken), into the
word loop with `wi = 0`. -/
theorem back_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (s : MachineData)
    (P : MachineState → Prop)
    (hb : Body t R ra p1 p2 pp w1 w2 perm M n vs s)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 M)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hM : 0 < M) (hM2 : M < 33554432)
    (hk : ∀ s', Loop t R ra p1 p2 pp w1 w2 perm M n vs 0 s' →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 24⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 19⟩ := by
  rw [show permsetProg.toExecutable.addrOf 19 = permsetProg.toExecutable.addrOf 20 from
    label_addr 19 "L405a2b" (by decide)]
  sym => kstep 2; tactic =>
  rename_i v9 _ vt _
  have hv9 : v9 = 0#32 := by simp (config := { zetaDelta := true })
  have hvt : vt = BitVec.ofNat 32 M := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self]
    rw [Nat.shiftRight_zero, BitVec.ofNat_toNat, hr14]


  clear_value v9 vt; subst hv9 hvt
  have hz : (BitVec.ofNat 32 M == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hs : (BitVec.ofNat 32 M).msb = false := Fn.msb_ofNat32 (by omega)
  simp only [hz, hs]
  sym => kstep 1; tactic =>
  simp only [ite_False']
  sym => kstep 1; tactic =>
  exact hk _ ⟨{ hb with }, rfl, hr13⟩

/-- `L405a00` up to the first `bit[]` load: `bsr %rdx, %rax; mov %rdx, %rdi; xor $63, %rax;
movslq %eax, %rcx; add %r8d, %eax; cltq`: `rcx = c` (the leading bit of `x`), `rax = 64 wi + c`. -/
theorem bsr_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (wi : Nat)
    (x : BitVec 64) (s : MachineData) (P : MachineState → Prop)
    (hl : Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (64 * wi))
    (hrdx : s.regs.rdx.toBitVec = x) (hx : x ≠ 0#64) (hwi : wi < M) (hM2 : M < 33554432)
    (hk : ∀ s', Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s' →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (64 * wi) →
      s'.regs.rdx.toBitVec = x → s'.regs.rdi.toBitVec = x →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 x.clz.toNat →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (64 * wi + x.clz.toNat) →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 38⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 31⟩ := by
  rw [show permsetProg.toExecutable.addrOf 31 = permsetProg.toExecutable.addrOf 32 from
    label_addr 31 "L405a50" (by decide)]
  sym => kstep 6; tactic =>
  rename_i _ zf s1 vx _ va _ vr
  have hzf : zf = false := by simp (config := { zetaDelta := true }) [hrdx, hx]
  have hc := Fn.clz_lt _ hx
  clear_value zf
  subst hzf
  have hvx : vx = BitVec.ofNat 64 x.clz.toNat := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', Bool.false_eq_true, ite_false,
      hrdx]
    rw [Fn.xor63' _ (by simpa using hc)]; simp
  have hva : va = BitVec.ofNat 32 (64 * wi + x.clz.toNat) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', Bool.false_eq_true, ite_false,
      hvx]
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, hr8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  clear_value vx va
  subst hvx hva
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11, h12⟩ := hl
  refine hk _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ <;>
    simp (config := { zetaDelta := true }) only [Bool.false_eq_true, ite_false, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10, h11, h12, hr8, hrdx]
  · simp only [ofNat_toNat_bv]
    rw [signExtend_ofNat32' (j := x.clz.toNat) (by omega), ofNat_toNat_bv]

  · simp only [ofNat_toNat_shr0', setWidth_setWidth32]
    exact signExtend_ofNat32' (j := 64 * wi + x.clz.toNat) (by omega)







end Loops

theorem cell8_addr (p : BitVec 64) (q : Nat) :
    cellAddr 8 p q = p + BitVec.ofNat 64 q * BitVec.ofInt 64 ((8 : Nat) : Int) := by
  rw [cellAddr, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega

theorem or_val' (ws : Nat → BitVec 64) (i : Nat) (x : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (words ws i))) ||| x = ws i ||| x := by
  rw [words, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem sw64' {x : Nat}

 (h : x < 2 ^ 32) : (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section Loops2
variable [WellFormedLayout permsetProg]


/-- Indices 39–43: `mov (%rbp,%rax,4), %ecx` (`v = perm[u]`); `xor %rsi, %rdx`; `mov %ecx, %eax;
and $63, %ecx; sar $6, %eax`. -/
theorem perm_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (wi : Nat)
    (x y : BitVec 64) (u : Nat) (s : MachineData) (P : MachineState → Prop)
    (hl : Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 u) (hun : u < n) (hpu : perm[u]! < n)
    (hn : n < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = x) (hrsi : s.regs.rsi.toBitVec = y)
    (hk : ∀ s', Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s' →
      s'.regs.r8 = s.regs.r8 → s'.regs.rdi = s.regs.rdi → s'.regs.rsi = s.regs.rsi →
      s'.regs.rdx.toBitVec = x ^^^ y →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 (perm[u]! % 64) →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (perm[u]! / 64) →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 44⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 39⟩ := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11, h12⟩ := hl
  obtain ⟨Fp, hp⟩ := perm_load h6 hun
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hp ?_
    kaddr
    rw [h9, hrax, cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv32 : perm[u]! < 2 ^ 31 := by omega
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast,
    sw64' (by omega : perm[u]! < 2 ^ 32)]
  sym => kstep 4; tactic =>
  rename_i vx _ va _ cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  have hvx : vx = x ^^^ y := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrdx, hrsi]
  have hva : va = BitVec.ofNat 32 (perm[u]! % 64) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : perm[u]! < 2 ^ 64)]
    exact and63_ofNat32 _
  clear_value cnt vx va; subst hcnt hvx hva
  simp only [ofNat_toNat_bv, show ((6 : Nat) == 0) = false from rfl,
    show ((6 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : perm[u]! < 2 ^ 64)]
  simp only [sw64' (by omega : perm[u]! % 64 < 2 ^ 32)]
  sym => kstep 0; tactic =>
  refine hk _ ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11, h12⟩ rfl rfl rfl rfl rfl ?_
  simp only [setWidth_setWidth32]
  rw [sw64' (by omega : perm[u]! < 2 ^ 32), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : perm[u]! < 2 ^ 64)]
  exact sar6_ofNat32 hv32








/-- Indices 45–48: `cltq; or %rcx, (%rbx,%rax,8)` (`ADDELEMENT(set2, v)`); `cmp %rdi, %rsi; jne`. -/
theorem or_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (wi : Nat)
    (y z : BitVec 64) (v : Nat) (s : MachineData) (P : MachineState → Prop)
    (hl : Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (v / 64)) (hvM : v / 64 < M)
    (hM2 : M < 33554432)
    (hrcx : s.regs.rcx.toBitVec = bitAt (v % 64)) (hrsi : s.regs.rsi.toBitVec = y)
    (hrdi : s.regs.rdi.toBitVec = z)
    (hne : y ≠ z → ∀ s', Loop t R ra p1 p2 pp w1 (addW w2 v) perm M n vs wi s' →
      s'.regs.rdx = s.regs.rdx → s'.regs.r8 = s.regs.r8 →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 31⟩)
    (heq : y = z → ∀ s', Loop t R ra p1 p2 pp w1 (addW w2 v) perm M n vs wi s' →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 49⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 45⟩ := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11, h12⟩ := hl
  have hsp := p2_split h6
  obtain ⟨F, hF⟩ := CellsAt.load hsp hvM
  sym => kstep 1; tactic =>
  rename_i va
  have hva : va = s.regs.rax.toBitVec := by simp (config := { zetaDelta := true })
  clear_value va; subst hva
  simp only [hrax, signExtend_ofNat32' (j := v / 64) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [h8]
    exact cell8_addr p2 (q := v / 64)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [h8]
    exact cell8_addr p2 (q := v / 64)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  simp only [h8, ← cell8_addr p2 (q := v / 64), or_val', hrcx]
  have hm1 := p2_join (CellsAt.addW hsp hvM)
  have hab1 := h5.store hF (Int.toBytes_length _ _) (w2 (v / 64) ||| bitAt (v % 64)).toInt
  generalize Mem.storeInt s.dmem (cellAddr 8 p2 (v / 64)) 8
    (w2 (v / 64) ||| bitAt (v % 64)).toInt = dm1 at hm1 hab1 ⊢
  sym => kstep 1; tactic =>
  rename_i vc st
  have hzf : st.zf = decide (y = z) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrsi, hrdi]
    exact cond_z64 y z
  clear_value st vc
  sym => kstep 1; tactic =>
  by_cases hyz : y = z
  · simp only [hzf, hyz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact heq hyz _ ⟨⟨h1, h2, h3, h4, hab1, hm1, h7, h8, h9, h10⟩, h11, h12⟩
  · simp only [hzf, hyz, decide_false, Bool.not_false, ↓reduceIte]
    exact hne hyz _ ⟨⟨h1, h2, h3, h4, hab1, hm1, h7, h8, h9, h10⟩, h11, h12⟩ rfl rfl






/-- `L4059e8`: `mov (%r12,%r9,8), %rdx` (word `wi` of `set1`); `mov %r9d, %r8d; shl $6, %r8d;
test %rdx, %rdx; je L405a3d`, else `nop` into the bit loop. -/
theorem word_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (wi : Nat)
    (s : MachineData) (P : MachineState → Prop)
    (hl : Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s) (hwi : wi < M)
    (hz : w1 wi = 0#64 → ∀ s', Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s' →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 49⟩)
    (hnz : w1 wi ≠ 0#64 → ∀ s', Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s' →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (64 * wi) →
      s'.regs.rdx.toBitVec = w1 wi →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 31⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 24⟩ := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11, h12⟩ := hl
  obtain ⟨F, hF⟩ := p1_load h6 hwi
  rw [show permsetProg.toExecutable.addrOf 24 = permsetProg.toExecutable.addrOf 25 from
    label_addr 24 "L405a38" (by decide)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [h10, h11]
    exact cell8_addr p1 (q := wi)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [words, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  sym => kstep 2; tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  have hr9 : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64
      (BitVec.ofNat 32 s.regs.r9.toNat)).toNat).toNat <<< 6 = BitVec.ofNat 32 (64 * wi) := by
    rw [← UInt64.toNat_toBitVec, h11]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  simp only [show ((6 : Nat) == 0) = false from rfl, show ((6 : Nat) == 1) = false from rfl,
    show (6 : Nat) < 32 from by decide, Bool.false_eq_true, ↓reduceIte, hr9]
  sym => kstep 0; tactic =>
  sym => kstep 1; tactic =>
  rename_i _ _ vt _
  have hvt : vt = w1 wi := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self]
  clear_value vt; subst hvt
  have hr8 : (BitVec.setWidth 64 (BitVec.ofNat 32 (64 * wi))).setWidth 32 =
      BitVec.ofNat 32 (64 * wi) := setWidth_setWidth32 _
  by_cases hw : w1 wi = 0#64
  · have hc : (w1 wi == BitVec.zero 64) = true := by simp [hw, BitVec.zero]
    simp only [hc]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    exact hz hw _ ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11, h12⟩
  · have hc : (w1 wi == BitVec.zero 64) = false := by simpa [BitVec.zero] using hw
    simp only [hc]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    sym => kstep 1; tactic =>
    exact hnz hw _ ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11, h12⟩ hr8 rfl




/-- `L405a3d`: `add $1, %r9; cmp %r13, %r9; jne L4059e8`, else on to the exit. -/
theorem next_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (wi : Nat)
    (s : MachineData) (P : MachineState → Prop)
    (hl : Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s) (hwi : wi < M) (hM2 : M < 33554432)
    (hmore : wi + 1 < M → ∀ s', Loop t R ra p1 p2 pp w1 w2 perm M n vs (wi + 1) s' →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 24⟩)
    (hdone : wi + 1 = M → ∀ s', Body t R ra p1 p2 pp w1 w2 perm M n vs s' →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 53⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 49⟩ := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11, h12⟩ := hl
  rw [show permsetProg.toExecutable.addrOf 49 = permsetProg.toExecutable.addrOf 50 from
    label_addr 49 "L405a8d" (by decide)]
  sym => kstep 2; tactic =>
  rename_i v9 _ vc st
  have hv9 : v9 = BitVec.ofNat 64 (wi + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', h11]
    rw [BitVec.add_comm, ← BitVec.ofNat_add]
  have hzf : st.zf = decide (wi + 1 = M) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hv9, h12]
    rw [cond_z64, decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · rintro rfl; rfl
  clear_value st vc v9
  subst hv9
  sym => kstep 1; tactic =>
  by_cases he : wi + 1 = M
  · simp only [hzf, he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hdone he _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · simp only [hzf, he, decide_false, Bool.not_false, ↓reduceIte]
    exact hmore (by omega) _ ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, rfl, h12⟩

omit [WellFormedLayout permsetProg] in
theorem setWidth_ofNat64_32 (j : Nat) : (BitVec.ofNat 64 j).setWidth 32 = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq; simp

/-- Word 0 of `set2` set to `x`. -/
def set0 (ws : Nat → BitVec 64) (x : BitVec 64) : Nat → BitVec 64 :=
  fun w => if w = 0 then x else ws w

omit [WellFormedLayout permsetProg] in
theorem p2_store0 {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {R : Mem 64 → Prop}
    {p1 p2 pp : BitVec 64} {w1 w2 : Nat → BitVec 64} {perm : Array Nat} {M n : Nat}
    (h : m =⋆ Owned 8 (r - 48) ⋆ Fr r vs ra (Rest R p1 p2 pp w1 w2 perm M n)) (hM : 0 < M)
    (x : BitVec 64) :
    m.storeInt (cellAddr 8 p2 0) 8 x.toInt =⋆
      Owned 8 (r - 48) ⋆ Fr r vs ra (Rest R p1 p2 pp w1 (set0 w2 x) perm M n) := by
  have := CellsAt.store (p2_split h) hM x.toInt
  rw [upd_words] at this
  exact p2_join this

/-- `L405a4f` (`m = 1`): `movq $0, (%rsi)`; `mov (%rdi), %rdx` (`x = set1[0]`); `xor %esi, %esi;
test %rdx, %rdx; je` the exit, else into the loop `L405a60` with the image in `rsi`. -/
theorem one_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (n : Nat) (vs : Nat → Int)
    (s : MachineData) (P : MachineState → Prop)
    (hb : Body t R ra p1 p2 pp w1 w2 perm 1 n vs s)
    (hrsi : s.regs.rsi.toBitVec = p2) (hrdi : s.regs.rdi.toBitVec = p1)
    (hz : w1 0 = 0#64 → ∀ s', Body t R ra p1 p2 pp w1 (set0 w2 0#64) perm 1 n vs s' →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 53⟩)
    (hnz : w1 0 ≠ 0#64 → ∀ s', Body t R ra p1 p2 pp w1 (set0 w2 0#64) perm 1 n vs s' →
      s'.regs.rdx.toBitVec = w1 0 → s'.regs.rsi.toBitVec = 0#64 →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 66⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 60⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hb
  obtain ⟨F, hF⟩ := CellsAt.load (p2_split h6) (i := 0) (by omega)
  rw [show permsetProg.toExecutable.addrOf 60 = permsetProg.toExecutable.addrOf 61 from
    label_addr 60 "L405a9f" (by decide)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [hrsi, cellAddr]; simp
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  have hc0 : cellAddr 8 p2 0 = p2 := by simp [cellAddr]
  have hm1 := p2_store0 h6 (by omega) 0#64
  simp only [BitVec.toInt_zero, hc0] at hm1
  have hab1 := h5.store hF (Int.toBytes_length _ _) 0
  rw [hc0] at hab1
  simp only [hrsi]
  generalize Mem.storeInt s.dmem p2 8 0 = dm1 at hm1 hab1 ⊢
  obtain ⟨F1, hF1⟩ := p1_load hm1 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    kaddr
    simp [hrdi, cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [words, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  sym => kstep 2; tactic =>
  rename_i vs32 _ vt _
  have hvs : vs32 = 0#32 := by simp (config := { zetaDelta := true })
  have hvt : vt = w1 0 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self]
  clear_value vs32 vt; subst hvs hvt
  have hb1 : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.df = s.df →
      s'.regs.r15 = s.regs.r15 → s'.rom = s.rom → s'.dmem = dm1 → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      Body t R ra p1 p2 pp w1 (set0 w2 0#64) perm 1 n vs s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7 e8
    exact ⟨e1 ▸ h1, e2 ▸ h2, e3 ▸ h3, e4 ▸ h4, e5 ▸ hab1, e5 ▸ hm1, h7, e6 ▸ h8, e7 ▸ h9, e8 ▸ h10⟩
  by_cases hw : w1 0 = 0#64
  · have hc : (w1 0 == BitVec.zero 64) = true := by simp [hw, BitVec.zero]
    simp only [hc]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    exact hz hw _ (hb1 _ rfl rfl rfl rfl rfl rfl rfl rfl)
  · have hc : (w1 0 == BitVec.zero 64) = false := by simpa [BitVec.zero] using hw
    simp only [hc]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    exact hnz hw _ (hb1 _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl (by simp)

omit [WellFormedLayout permsetProg] in
theorem Body.of_eq {t : MachineData} {R : Mem 64 → Prop} {ra : Int64} {p1 p2 pp : BitVec 64}
    {w1 w2 : Nat → BitVec 64} {perm : Array Nat} {M n : Nat} {vs : Nat → Int}
    {s : MachineData} (h : Body t R ra p1 p2 pp w1 w2 perm M n vs s) (s' : MachineData)
    (e1 : s'.regs.rsp = s.regs.rsp) (e2 : s'.df = s.df) (e3 : s'.regs.r15 = s.regs.r15)
    (e4 : s'.rom = s.rom) (e5 : s'.dmem = s.dmem) (e6 : s'.regs.rbx = s.regs.rbx)
    (e7 : s'.regs.rbp = s.regs.rbp) (e8 : s'.regs.r12 = s.regs.r12) :
    Body t R ra p1 p2 pp w1 w2 perm M n vs s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨e1 ▸ h1, e2 ▸ h2, e3 ▸ h3, e4 ▸ h4, e5 ▸ h5, e5 ▸ h6, h7, e6 ▸ h8, e7 ▸ h9, e8 ▸ h10⟩

/-- `L405a60` (`m = 1`): `bsr %rdx, %rax; mov %rdx, %rdi; xor $63, %rax; cltq`. -/
theorem one_bsr_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (n : Nat) (vs : Nat → Int)
    (x : BitVec 64) (s : MachineData) (P : MachineState → Prop)
    (hb : Body t R ra p1 p2 pp w1 w2 perm 1 n vs s)
    (hrdx : s.regs.rdx.toBitVec = x) (hx : x ≠ 0#64)
    (hk : ∀ s', Body t R ra p1 p2 pp w1 w2 perm 1 n vs s' →
      s'.regs.rsi = s.regs.rsi → s'.regs.rdx.toBitVec = x → s'.regs.rdi.toBitVec = x →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 x.clz.toNat →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 71⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 66⟩ := by
  rw [show permsetProg.toExecutable.addrOf 66 = permsetProg.toExecutable.addrOf 67 from
    label_addr 66 "L405ab0" (by decide)]
  sym => kstep 4; tactic =>
  rename_i _ zf s1 vx _ va
  have hzf : zf = false := by simp (config := { zetaDelta := true }) [hrdx, hx]
  have hc := Fn.clz_lt _ hx
  clear_value zf
  subst hzf
  have hvx : vx = BitVec.ofNat 64 x.clz.toNat := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', Bool.false_eq_true, ite_false,
      hrdx]
    rw [Fn.xor63' _ (by simpa using hc)]; simp
  have hva : va = BitVec.ofNat 64 x.clz.toNat := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hvx]
  clear_value va vx
  subst hva
  refine hk _ (hb.of_eq _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ <;>
    simp (config := { zetaDelta := true }) only [Bool.false_eq_true, ite_false, hrdx]
  simp only [setWidth_ofNat64_32]
  rw [signExtend_ofNat32' (j := x.clz.toNat) (by omega)]

/-- Indices 72–73 (`m = 1`): `movslq (%rbp,%rax,4), %rax` (`perm[c]`); `xor %rcx, %rdx`. -/
theorem one_perm_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (n : Nat) (vs : Nat → Int)
    (x y : BitVec 64) (c : Nat) (s : MachineData) (P : MachineState → Prop)
    (hb : Body t R ra p1 p2 pp w1 w2 perm 1 n vs s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c) (hcn : c < n) (hpc : perm[c]! < n)
    (hn : n < 2 ^ 31) (hrdx : s.regs.rdx.toBitVec = x) (hrcx : s.regs.rcx.toBitVec = y)
    (hk : ∀ s', Body t R ra p1 p2 pp w1 w2 perm 1 n vs s' →
      s'.regs.rsi = s.regs.rsi → s'.regs.rcx = s.regs.rcx → s'.regs.rdi = s.regs.rdi →
      s'.regs.rdx.toBitVec = x ^^^ y → s'.regs.rax.toBitVec = BitVec.ofNat 64 perm[c]! →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 74⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 72⟩ := by
  obtain ⟨Fp, hp⟩ := perm_load hb.mem hcn
  have h9 := hb.rbp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hp ?_
    kaddr
    rw [h9, hrax, cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast,
    signExtend_ofNat32' (j := perm[c]!) (by omega)]
  sym => kstep 1; tactic =>
  rename_i vx _
  have hvx : vx = x ^^^ y := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrdx, hrcx]
  clear_value vx; subst hvx
  exact hk _ (hb.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl rfl rfl

/-- Indices 75–77 (`m = 1`): `cmp %rdi, %rcx; jne L405a60`, else `mov %rsi, (%rbx)`. -/
theorem one_tail_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (n : Nat) (vs : Nat → Int)
    (y z acc : BitVec 64) (s : MachineData) (P : MachineState → Prop)
    (hb : Body t R ra p1 p2 pp w1 w2 perm 1 n vs s)
    (hrcx : s.regs.rcx.toBitVec = y) (hrdi : s.regs.rdi.toBitVec = z)
    (hrsi : s.regs.rsi.toBitVec = acc)
    (hne : y ≠ z → ∀ s', Body t R ra p1 p2 pp w1 w2 perm 1 n vs s' →
      s'.regs.rsi = s.regs.rsi → s'.regs.rdx = s.regs.rdx →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 66⟩)
    (heq : y = z → ∀ s', Body t R ra p1 p2 pp w1 (set0 w2 acc) perm 1 n vs s' →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 78⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 75⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hb
  sym => kstep 1; tactic =>
  rename_i vc st
  have hzf : st.zf = decide (y = z) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrcx, hrdi]
    exact cond_z64 y z
  clear_value st vc
  sym => kstep 1; tactic =>
  by_cases hyz : y = z
  · simp only [hzf, hyz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F, hF⟩ := CellsAt.load (p2_split h6) (i := 0) (by omega)
    have hc0 : cellAddr 8 p2 0 = p2 := by simp [cellAddr]
    rw [hc0] at hF
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF ?_
      kaddr
      simp [h8]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    kaddr
    have hm1 := p2_store0 h6 (by omega) acc
    have hab1 := h5.store hF (Int.toBytes_length _ _) acc.toInt
    rw [hc0] at hm1
    simp only [h8, hrsi]
    exact heq hyz _ ⟨h1, h2, h3, h4, hab1, hm1, h7, h8, h9, h10⟩
  · simp only [hzf, hyz, decide_false, Bool.not_false, ↓reduceIte]
    exact hne hyz _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ rfl rfl

end Loops2



/-! ## The `bit[]` loads (from `.rodata`) -/


section Rom
variable [WellFormedLayout permsetProg]
use_load_rom

/-- Index 38, `mov bit(,%rcx,8), %rsi`. -/
theorem bit38_spec (t s : MachineData) (P : MachineState → Prop) (c : Nat) (hc : c < 64)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom) (hrom : s.rom = t.rom)
    (habs : Absent nautilBit 512 s.dmem) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hk : Eventually (step1 permsetProg.toExecutable) P
      ⟨{ s with regs := { s.regs with rsi := UInt64.ofBitVec (bitAt c) } },
        permsetProg.toExecutable.addrOf 39⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 38⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrcx]
    rw [nautilBit_addr hc]
    exact loadInt_none (by decide) (habs (8 * c) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrcx]
    rw [nautilBit_addr hc, hrom]
    exact hbit c hc
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  exact hk

/-- Index 44, `mov bit(,%rcx,8), %rcx`. -/
theorem bit44_spec (t s : MachineData) (P : MachineState → Prop) (c : Nat) (hc : c < 64)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom) (hrom : s.rom = t.rom)
    (habs : Absent nautilBit 512 s.dmem) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hk : Eventually (step1 permsetProg.toExecutable) P
      ⟨{ s with regs := { s.regs with rcx := UInt64.ofBitVec (bitAt c) } },
        permsetProg.toExecutable.addrOf 45⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 44⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrcx]
    rw [nautilBit_addr hc]
    exact loadInt_none (by decide) (habs (8 * c) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrcx]
    rw [nautilBit_addr hc, hrom]
    exact hbit c hc
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  exact hk

/-- Index 71 (`m = 1`), `mov bit(,%rax,8), %rcx`. -/
theorem bit71_spec (t s : MachineData) (P : MachineState → Prop) (c : Nat) (hc : c < 64)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom) (hrom : s.rom = t.rom)
    (habs : Absent nautilBit 512 s.dmem) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hk : Eventually (step1 permsetProg.toExecutable) P
      ⟨{ s with regs := { s.regs with rcx := UInt64.ofBitVec (bitAt c) } },
        permsetProg.toExecutable.addrOf 72⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 71⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrax]
    rw [nautilBit_addr hc]
    exact loadInt_none (by decide) (habs (8 * c) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrax]
    rw [nautilBit_addr hc, hrom]
    exact hbit c hc
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  exact hk

/-- Index 74 (`m = 1`), `or bit(,%rax,8), %rsi`. -/
theorem bit74_spec (t s : MachineData) (P : MachineState → Prop) (c : Nat) (hc : c < 64)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom) (hrom : s.rom = t.rom)
    (habs : Absent nautilBit 512 s.dmem) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hk : ∀ s', s'.regs.rsi.toBitVec = s.regs.rsi.toBitVec ||| bitAt c →
      s'.regs.rcx = s.regs.rcx → s'.regs.rdx = s.regs.rdx → s'.regs.rdi = s.regs.rdi →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.dmem = s.dmem → s'.rom = s.rom →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 75⟩) :
    Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 74⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrax]
    rw [nautilBit_addr hc]
    exact loadInt_none (by decide) (habs (8 * c) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrax]
    rw [nautilBit_addr hc, hrom]
    exact hbit c hc
  kstep 0
  tactic =>
  refine hk _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp (config := { zetaDelta := true }) only [ofInt_bitU]

end Rom

theorem Loop.of_eq {t : MachineData} {R : Mem 64 → Prop} {ra : Int64} {p1 p2 pp : BitVec 64}
    {w1 w2 : Nat → BitVec 64} {perm : Array Nat} {M n : Nat} {vs : Nat → Int} {wi : Nat}
    {s : MachineData} (h : Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s) (s' : MachineData)
    (e1 : s'.regs.rsp = s.regs.rsp) (e2 : s'.df = s.df) (e3 : s'.regs.r15 = s.regs.r15)
    (e4 : s'.rom = s.rom) (e5 : s'.dmem = s.dmem) (e6 : s'.regs.rbx = s.regs.rbx)
    (e7 : s'.regs.rbp = s.regs.rbp) (e8 : s'.regs.r12 = s.regs.r12) (e9 : s'.regs.r9 = s.regs.r9)
    (e10 : s'.regs.r13 = s.regs.r13) : Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11, h12⟩ := h
  exact ⟨⟨e1 ▸ h1, e2 ▸ h2, e3 ▸ h3, e4 ▸ h4, e5 ▸ h5, e5 ▸ h6, h7, e6 ▸ h8, e7 ▸ h9, e8 ▸ h10⟩,
    e9 ▸ h11, e10 ▸ h12⟩

section Compose
variable [WellFormedLayout permsetProg]

/-- The bit loop `L405a00` over word `wi`, by induction on the bits left in `x`. -/
theorem bit_loop (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (wi : Nat)
    (sv : VSet n) (P : MachineState → Prop)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom) (hs : SetRep w1 M sv)
    (hp : ∀ u < n, perm[u]! < n) (hwi : wi < M) (hM2 : M < 33554432)
    (hk : ∀ w2 s', Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s' → Inv w1 perm M wi 0#64 w2 →
      Eventually (step1 permsetProg.toExecutable) P ⟨s', permsetProg.toExecutable.addrOf 49⟩) :
    ∀ (d : Nat) (x : BitVec 64) (w2 : Nat → BitVec 64) (s : MachineData), x.toNat < d →
      Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s →
      s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (64 * wi) →
      s.regs.rdx.toBitVec = x → x ≠ 0#64 → Inv w1 perm M wi x w2 →
      Eventually (step1 permsetProg.toExecutable) P ⟨s, permsetProg.toExecutable.addrOf 31⟩ := by
  intro d
  induction d with
  | zero => intro x _ _ h; omega
  | succ d ih =>
  intro x w2 s hd hl hr8 hrdx hx hinv
  have hc := Fn.leadBit_clz x hx
  have hc64 := Fn.clz_lt x hx
  have hcx := hc.2.1
  have hn : n ≤ 64 * M := hs.1
  have hmem : sv.mem (64 * wi + x.clz.toNat) = true := by
    rw [← hs.2 _ (by omega), SetwordsMem, show (64 * wi + x.clz.toNat) / 64 = wi by omega,
      show (64 * wi + x.clz.toNat) % 64 = x.clz.toNat by omega]
    exact hinv.2 _ hc64 hcx
  have hun := VSet.mem_lt hmem
  have hpu := hp _ hun
  refine bsr_spec t R ra p1 p2 pp w1 w2 perm M n vs wi x s P hl hr8 hrdx hx hwi hM2
    (fun s1 hl1 hr81 hrdx1 hrdi1 hrcx1 hrax1 => ?_)
  refine bit38_spec t s1 P x.clz.toNat hc64 hbit hl1.body.rom hl1.body.absent hrcx1 ?_
  refine perm_spec t R ra p1 p2 pp w1 w2 perm M n vs wi x (bitAt x.clz.toNat)
    (64 * wi + x.clz.toNat) _ P (hl1.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hrax1 hun hpu
    (by omega) hrdx1 rfl (fun s3 hl3 hr83 hrdi3 hrsi3 hrdx3 hrcx3 hrax3 => ?_)
  refine bit44_spec t s3 P (perm[64 * wi + x.clz.toNat]! % 64) (by omega) hbit hl3.body.rom
    hl3.body.absent hrcx3 ?_
  refine or_spec t R ra p1 p2 pp w1 w2 perm M n vs wi (bitAt x.clz.toNat) x
    perm[64 * wi + x.clz.toNat]! _ P (hl3.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hrax3
    (by omega) hM2 rfl (congrArg UInt64.toBitVec hrsi3) ((congrArg UInt64.toBitVec hrdi3).trans hrdi1)
    (fun hne s5 hl5 hrdx5 hr85 => ?_) (fun heq s5 hl5 => ?_)
  · have hx' : x ^^^ bitAt x.clz.toNat ≠ 0#64 := fun h => hne ((xor_eq_zero_iff _ _).1 h).symm
    refine ih _ _ s5 (by have := xor_lt hc; omega) hl5 ?_ ?_ hx' (inv_step hinv hwi hc)
    · rw [hr85]; exact (congrArg (fun r : UInt64 => r.toBitVec.setWidth 32) hr83).trans hr81
    · rw [hrdx5]; exact hrdx3
  · refine hk _ s5 hl5 ?_
    have := inv_step hinv hwi hc
    rwa [(xor_eq_zero_iff _ _).2 heq.symm] at this

/-- The word loop `L4059e8`, by induction on the words left; then the exit. -/
theorem word_loop (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) (vs : Nat → Int) (sv : VSet n)
    (hsl : SavedOk t vs)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom) (hs : SetRep w1 M sv)
    (hp : ∀ u < n, perm[u]! < n) (hM2 : M < 33554432) :
    ∀ (d wi : Nat) (w2 : Nat → BitVec 64) (s : MachineData), M - wi = d → wi < M →
      Loop t R ra p1 p2 pp w1 w2 perm M n vs wi s → Inv w1 perm M wi (w1 wi) w2 →
      Eventually (step1 permsetProg.toExecutable) (PDone t R ra p1 p2 pp w1 sv perm M)
        ⟨s, permsetProg.toExecutable.addrOf 24⟩ := by
  intro d
  induction d with
  | zero => intro wi _ _ h hwi; omega
  | succ d ih =>
  intro wi w2 s hd hwi hl hinv
  have h49 : ∀ w2' s', Loop t R ra p1 p2 pp w1 w2' perm M n vs wi s' →
      Inv w1 perm M wi 0#64 w2' →
      Eventually (step1 permsetProg.toExecutable) (PDone t R ra p1 p2 pp w1 sv perm M)
        ⟨s', permsetProg.toExecutable.addrOf 49⟩ := by
    intro w2' s' hl' hinv'
    refine next_spec t R ra p1 p2 pp w1 w2' perm M n vs wi s' _ hl' hwi hM2
      (fun hm s'' hl'' => ih (wi + 1) w2' s'' (by omega) hm hl'' (inv_next hinv'))
      (fun he s'' hb => ?_)
    have hinvM := inv_next hinv'
    rw [he] at hinvM
    exact exit_spec 53 (.inl rfl) t R ra p1 p2 pp w1 w2' sv perm M vs hsl
      (inv_done hs hp hinvM) s'' hb.rsp hb.df hb.r15 hb.rom hb.mem
  refine word_spec t R ra p1 p2 pp w1 w2 perm M n vs wi s _ hl hwi
    (fun hz s' hl' => h49 w2 s' hl' (hz ▸ hinv)) (fun hnz s' hl' hr8 hrdx => ?_)
  exact bit_loop t R ra p1 p2 pp w1 perm M n vs wi sv _ hbit hs hp hwi hM2 h49
    ((w1 wi).toNat + 1) (w1 wi) w2 s' (by omega) hl' hr8 hrdx hnz hinv

omit [WellFormedLayout permsetProg] in
theorem setRep_set0 {n : Nat} {sv : VSet n} {ws : Nat → BitVec 64} {acc : BitVec 64}
    (h : SetRep (fun _ => acc) 1 sv) : SetRep (set0 ws acc) 1 sv :=
  ⟨h.1, fun v hv => by
    rw [← h.2 v hv]; simp only [SetwordsMem, set0, show v / 64 = 0 by omega, ↓reduceIte]⟩

omit [WellFormedLayout permsetProg] in
/-- `m = 1` done: the accumulated word represents the image. -/
theorem one_done {n : Nat} {w1 : Nat → BitVec 64} {sv : VSet n} {perm : Array Nat}
    (hs : SetRep w1 1 sv) (hp : ∀ u < n, perm[u]! < n) {acc : BitVec 64} (ws : Nat → BitVec 64)
    (h : Inv w1 perm 1 0 0#64 (fun _ => acc)) : SetRep (set0 ws acc) 1 (sv.permset perm) :=
  setRep_set0 (inv_done hs hp (inv_next h))

/-- The `m = 1` bit loop `L405a60`, the image accumulating in `rsi`. -/
theorem one_loop (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (n : Nat) (vs : Nat → Int) (sv : VSet n)
    (hsl : SavedOk t vs)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom) (hs : SetRep w1 1 sv)
    (hp : ∀ u < n, perm[u]! < n) :
    ∀ (d : Nat) (x acc : BitVec 64) (s : MachineData), x.toNat < d →
      Body t R ra p1 p2 pp w1 w2 perm 1 n vs s →
      s.regs.rdx.toBitVec = x → s.regs.rsi.toBitVec = acc → x ≠ 0#64 →
      Inv w1 perm 1 0 x (fun _ => acc) →
      Eventually (step1 permsetProg.toExecutable) (PDone t R ra p1 p2 pp w1 sv perm 1)
        ⟨s, permsetProg.toExecutable.addrOf 66⟩ := by
  intro d
  induction d with
  | zero => intro x _ _ h; omega
  | succ d ih =>
  intro x acc s hd hb hrdx hrsi hx hinv
  have hc := Fn.leadBit_clz x hx
  have hc64 := Fn.clz_lt x hx
  have hcx := hc.2.1
  have hn : n ≤ 64 * 1 := hs.1
  have hmem : sv.mem x.clz.toNat = true := by
    rw [← hs.2 _ (by omega), SetwordsMem, Nat.div_eq_of_lt hc64, Nat.mod_eq_of_lt hc64]
    exact hinv.2 _ hc64 hcx
  have hun := VSet.mem_lt hmem
  have hpu := hp _ hun
  refine one_bsr_spec t R ra p1 p2 pp w1 w2 perm n vs x s _ hb hrdx hx
    (fun s1 hb1 hrsi1 hrdx1 hrdi1 hrax1 => ?_)
  refine bit71_spec t s1 _ x.clz.toNat hc64 hbit hb1.rom hb1.absent hrax1 ?_
  refine one_perm_spec t R ra p1 p2 pp w1 w2 perm n vs x (bitAt x.clz.toNat) x.clz.toNat _ _
    (hb1.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl) hrax1 hun hpu (by omega) hrdx1 rfl
    (fun s3 hb3 hrsi3 hrcx3 hrdi3 hrdx3 hrax3 => ?_)
  refine bit74_spec t s3 _ perm[x.clz.toNat]! (by omega) hbit hb3.rom hb3.absent hrax3
    (fun s4 hrsi4 hrcx4 hrdx4 hrdi4 e6 e7 e8 _ _ e3 e1 e2 e5 e4 => ?_)
  have hb4 := hb3.of_eq s4 e1 e2 e3 e4 e5 e6 e7 e8
  have hacc : s4.regs.rsi.toBitVec = acc ||| bitAt perm[x.clz.toNat]! := by
    rw [hrsi4, hrsi3]; show s1.regs.rsi.toBitVec ||| _ = _; rw [hrsi1, hrsi]
  have hinv' : Inv w1 perm 1 0 (x ^^^ bitAt x.clz.toNat)
      (fun _ => acc ||| bitAt perm[x.clz.toNat]!) := by
    refine (inv_step hinv (by omega) hc).congr fun v hv => ?_
    rw [show 64 * 0 + x.clz.toNat = x.clz.toNat by omega]
    simp only [SetwordsMem, addW, show v / 64 = 0 by omega,
      Nat.div_eq_of_lt (by omega : perm[x.clz.toNat]! < 64),
      Nat.mod_eq_of_lt (by omega : perm[x.clz.toNat]! < 64), ↓reduceIte]
  refine one_tail_spec t R ra p1 p2 pp w1 w2 perm n vs (bitAt x.clz.toNat) x _ s4 _ hb4
    ((congrArg UInt64.toBitVec hrcx4).trans (congrArg UInt64.toBitVec hrcx3))
    ((congrArg UInt64.toBitVec hrdi4).trans ((congrArg UInt64.toBitVec hrdi3).trans hrdi1)) hacc
    (fun hne s5 hb5 hrsi5 hrdx5 => ?_) (fun heq s5 hb5 => ?_)
  · have hx' : x ^^^ bitAt x.clz.toNat ≠ 0#64 := fun h => hne ((xor_eq_zero_iff _ _).1 h).symm
    refine ih _ _ s5 (by have := xor_lt hc; omega) hb5 ?_ ?_ hx' hinv'
    · rw [hrdx5, hrdx4]; exact hrdx3
    · rw [hrsi5]; exact hacc
  · rw [(xor_eq_zero_iff _ _).2 heq.symm] at hinv'
    exact exit_spec 78 (.inr rfl) t R ra p1 p2 pp w1 _ sv perm 1 vs hsl
      (one_done hs hp w2 hinv') s5 hb5.rsp hb5.df hb5.r15 hb5.rom hb5.mem

/-- From the entry: either the `m = 1` path returns, or `m > 1` reaches `memset`'s entry. -/
theorem entry_full (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) {n : Nat} (sv : VSet n) (perm : Array Nat) (M : Nat)
    (hcall : SysV.Call 48 (Rest R p1 p2 pp w1 w2 perm M n) ra t)
    (habs : Absent nautilBit 512 t.dmem)
    (hrdi : t.regs.rdi.toBitVec = p1) (hrsi : t.regs.rsi.toBitVec = p2)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hrcx : t.regs.rcx.toBitVec = pp)
    (hs : SetRep w1 M sv) (hp : ∀ u < n, perm[u]! < n)
    (hM : 0 < M) (hM2 : M < 33554432) (hp2 : p2.toNat + 8 * M < 2 ^ 64)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom) :
    Eventually (step1 permsetProg.toExecutable)
      (fun st => PDone t R ra p1 p2 pp w1 sv perm M st ∨
        (st.pc = permsetProg.toExecutable.addrOf 19 + -16603 ∧ ∃ vs,
          AtMemset t R ra p1 p2 pp w1 w2 perm M n vs (permsetProg.toExecutable.addrOf 19) st.data))
      ⟨t, permsetProg.toExecutable.addrOf 0⟩ := by
  refine pro_spec t R ra p1 p2 pp w1 w2 perm M _ hcall habs hrdi hrsi hrdx hrcx hM hM2 ?_ ?_
  · rintro rfl vs s hb hrsi' hrdi'
    refine eventually_weaken _ _ _ _ (fun _ h => Or.inl h) ?_
    refine one_spec t R ra p1 p2 pp w1 w2 perm n vs s _ hb hrsi' hrdi'
      (fun hz s' hb' => ?_) (fun hnz s' hb' hrdx' hrsi'' => ?_)
    · have h0 := inv_start w1 perm 1
      rw [hz] at h0
      exact exit_spec 53 (.inl rfl) t R ra p1 p2 pp w1 _ sv perm 1 vs hb'.saved
        (one_done hs hp w2 h0) s' hb'.rsp hb'.df hb'.r15 hb'.rom hb'.mem
    · exact one_loop t R ra p1 p2 pp w1 _ perm n vs sv hb'.saved hbit hs hp ((w1 0).toNat + 1)
        (w1 0) 0#64 s' (by omega) hb' hrdx' hrsi'' hnz (inv_start w1 perm 1)
  · intro _ vs s hb hrdx' hrsi'
    exact eventually_weaken _ _ _ _ (fun st ⟨h1, h2⟩ => Or.inr ⟨h1, vs, h2⟩)
      (pre_spec t R ra p1 p2 pp w1 w2 perm M n vs s hb hrdx' hrsi' hM hM2 hp2)

/-- After `memset`: `set2` is empty; the word loop, then the exit. -/
theorem back_full (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 : Nat → BitVec 64) {n : Nat} (sv : VSet n) (perm : Array Nat) (M : Nat) (vs : Nat → Int)
    (s : MachineData)
    (hb : Body t R ra p1 p2 pp w1 (fun _ => 0#64) perm M n vs s)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 M)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hs : SetRep w1 M sv) (hp : ∀ u < n, perm[u]! < n)
    (hM : 0 < M) (hM2 : M < 33554432) (hbit : RomCells 8 nautilBit bitU 64 t.rom) :
    Eventually (step1 permsetProg.toExecutable) (PDone t R ra p1 p2 pp w1 sv perm M)
      ⟨s, permsetProg.toExecutable.addrOf 19⟩ :=
  back_spec t R ra p1 p2 pp w1 _ perm M n vs s _ hb hr13 hr14 hM hM2 fun s' hl =>
    word_loop t R ra p1 p2 pp w1 perm M n vs sv hb.saved hbit hs hp hM2 M 0 _ s' (by omega) hM hl
      (inv_start w1 perm M)

end Compose







/-! ## The chunk and the call to `memset` -/

/-- The rest of memory during `memset`: the slots, the return address, `set1`, `perm`, `R`. -/
abbrev MsRest (R : Mem 64 → Prop) (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (p1 pp : BitVec 64)
    (w1 : Nat → BitVec 64) (perm : Array Nat) (M n : Nat) : Mem 64 → Prop :=
  CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆ (CellsAt 8 p1 (words w1) M ⋆
    (CellsAt 4 pp (arrInt perm) n ⋆ R)))

theorem memset_pre {m : Mem 64} {retA : Int64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {R : Mem 64 → Prop} {p1 p2 pp : BitVec 64} {w1 w2 : Nat → BitVec 64} {perm : Array Nat}
    {M n : Nat} (h : m =⋆ RetCell retA (r - 48) ⋆ Fr r vs ra (Rest R p1 p2 pp w1 w2 perm M n)) :
    m =⋆ RetCell retA (r - 48) ⋆ (Reserve 0 (r - 48) ⋆
      (CellsAt 8 p2 (words w2) M ⋆ MsRest R r vs ra p1 pp w1 perm M n)) := by
  simp only [Reserve, Owned.zero, emp_sep]
  unfold Fr at h
  have e : (RetCell retA (r - 48) ⋆ (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆
      Rest R p1 p2 pp w1 w2 perm M n))) = (RetCell retA (r - 48) ⋆
      (CellsAt 8 p2 (words w2) M ⋆ MsRest R r vs ra p1 pp w1 perm M n)) := by
    unfold Rest MsRest; ac_rfl
  rw [e] at h; exact h

theorem memset_post {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {R : Mem 64 → Prop} {p1 p2 pp : BitVec 64} {w1 : Nat → BitVec 64} {perm : Array Nat}
    {M n : Nat} (h : m =⋆ Owned 8 (r - 48) ⋆ (Reserve 0 (r - 48) ⋆
      (CellsAt 8 p2 (fun _ => 0) M ⋆ MsRest R r vs ra p1 pp w1 perm M n))) :
    m =⋆ Owned 8 (r - 48) ⋆ Fr r vs ra (Rest R p1 p2 pp w1 (fun _ => 0#64) perm M n) := by
  simp only [Reserve, Owned.zero, emp_sep, words_zero] at h
  unfold Fr
  have e : (Owned 8 (r - 48) ⋆ (CellsAt 8 (r - 40) vs 5 ⋆ (RetCell ra r ⋆
      Rest R p1 p2 pp w1 (fun _ => 0#64) perm M n))) = (Owned 8 (r - 48) ⋆
      (CellsAt 8 p2 (words fun _ => 0#64) M ⋆ MsRest R r vs ra p1 pp w1 perm M n)) := by
    unfold Rest MsRest; ac_rfl
  rw [e]; exact h

theorem chunk028_eq : chunk028 = permsetProg := by decide

theorem chunk028_entry [WellFormedLayout chunk028] (t : MachineData) (R : Mem 64 → Prop)
    (ra : Int64) (p1 p2 pp : BitVec 64) (w1 w2 : Nat → BitVec 64) {n : Nat} (sv : VSet n)
    (perm : Array Nat) (M : Nat)
    (hcall : SysV.Call 48 (Rest R p1 p2 pp w1 w2 perm M n) ra t)
    (habs : Absent nautilBit 512 t.dmem)
    (hrdi : t.regs.rdi.toBitVec = p1) (hrsi : t.regs.rsi.toBitVec = p2)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hrcx : t.regs.rcx.toBitVec = pp)
    (hs : SetRep w1 M sv) (hp : ∀ u < n, perm[u]! < n)
    (hM : 0 < M) (hM2 : M < 33554432) (hp2 : p2.toNat + 8 * M < 2 ^ 64)
    (hbit : RomCells 8 nautilBit bitU 64 t.rom) :
    Eventually (step1 chunk028.toExecutable)
      (fun st => PDone t R ra p1 p2 pp w1 sv perm M st ∨
        (st.pc = chunk028.toExecutable.addrOf 19 + -16603 ∧ ∃ vs,
          AtMemset t R ra p1 p2 pp w1 w2 perm M n vs (chunk028.toExecutable.addrOf 19) st.data))
      ⟨t, chunk028.toExecutable.addrOf 0⟩ := by
  have key : ∀ (q : Program), q = permsetProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (fun st => PDone t R ra p1 p2 pp w1 sv perm M st ∨
          (st.pc = q.toExecutable.addrOf 19 + -16603 ∧ ∃ vs,
            AtMemset t R ra p1 p2 pp w1 w2 perm M n vs (q.toExecutable.addrOf 19) st.data))
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact entry_full t R ra p1 p2 pp w1 w2 sv perm M hcall habs hrdi hrsi hrdx hrcx hs hp hM hM2
      hp2 hbit
  exact key chunk028 chunk028_eq

theorem chunk028_back [WellFormedLayout chunk028] (t : MachineData) (R : Mem 64 → Prop)
    (ra : Int64) (p1 p2 pp : BitVec 64) (w1 : Nat → BitVec 64) {n : Nat} (sv : VSet n)
    (perm : Array Nat) (M : Nat) (vs : Nat → Int) (s : MachineData)
    (hb : Body t R ra p1 p2 pp w1 (fun _ => 0#64) perm M n vs s)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 M)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hs : SetRep w1 M sv) (hp : ∀ u < n, perm[u]! < n)
    (hM : 0 < M) (hM2 : M < 33554432) (hbit : RomCells 8 nautilBit bitU 64 t.rom) :
    Eventually (step1 chunk028.toExecutable) (PDone t R ra p1 p2 pp w1 sv perm M)
      ⟨s, chunk028.toExecutable.addrOf 19⟩ := by
  have key : ∀ (q : Program), q = permsetProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (PDone t R ra p1 p2 pp w1 sv perm M)
        ⟨s, q.toExecutable.addrOf 19⟩ := by
    intro q hq; subst hq; intro _
    exact back_full t R ra p1 p2 pp w1 sv perm M vs s hb hr13 hr14 hs hp hM hM2 hbit
  exact key chunk028 chunk028_eq

/-- The return address of `call memset` (`chunk028`'s index 19). -/
noncomputable abbrev permRet : Int64 := (letI := chunk028_WF; chunk028.toExecutable.addrOf 19)

/-- `call memset`'s target (`.rel (.int64 (-16603))` from the return address) is `memset`'s entry
(`chunk004`'s index 0). -/
theorem permRet_target :
    permRet + -16603 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [permRet, chunk028_exe, chunk004_exe]
  decide +kernel

end Permset

/-- `permset`'s entry in the sparse image. -/
noncomputable def sparsePermset : Int64 := sparseProg.toExecutable.addrOf 4898

open Permset in
/-- **`permset` in the sparse image.** `set1` (`M` setwords at `p1`, representing `s`) mapped
through `perm` (an `int` array of `n` vertices, all `< n`) into `set2` (`M` setwords at `p2`):
`set2` afterwards represents `s.permset perm`, the image of `s`. `m = 1` is computed inline;
`m > 1` clears `set2` with `memset` first. nautil.c's `bit[]` is read from `.rodata`, which data
memory must not shadow. It makes no system call. -/
theorem sparse_permset_spec {n : Nat} (s : VSet n) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparsePermset ra
      (fun _ t => SysV.Call 48 (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 8 p2 (words w2) M ⋆
          (CellsAt 4 pp (arrInt perm) n ⋆ R))) ra t ∧
        t.regs.rdi.toBitVec = p1 ∧ t.regs.rsi.toBitVec = p2 ∧
        t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧ t.regs.rcx.toBitVec = pp ∧
        SetRep w1 M s ∧ (∀ u < n, perm[u]! < n) ∧ 0 < M ∧ M < 33554432 ∧
        p2.toNat + 8 * M < 2 ^ 64 ∧ t.rom = sparseImage.romMem ∧ Absent nautilBit 512 t.dmem)
      (fun os t os' st => os' = os ∧ ∃ w2', SetRep w2' M (s.permset perm) ∧
        SysV.Ret 48 (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 8 p2 (words w2') M ⋆
          (CellsAt 4 pp (arrInt perm) n ⋆ R))) ra t st ∧ st.rom = t.rom) := by
  refine ProcSpec.of_step1 fun t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hs, hp, hM, hM2, hp2, hrom,
    habs⟩ => ?_
  have hbit : RomCells 8 nautilBit bitU 64 t.rom := hrom ▸ sparse_nautilBit
  rw [sparseImage_exe, sparsePermset, ← show (letI := chunk028_WF;
    chunk028.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 4898 from chunk028_addrOf 0
    (by omega)]
  have h0 := chunk028_eventually (@chunk028_entry chunk028_WF t R ra p1 p2 pp w1 w2 n s perm M
    hcall habs hrdi hrsi hrdx hrcx hs hp hM hM2 hp2 hbit)
  refine eventually_trans _ _ _ _ h0 fun st hst => ?_
  rcases hst with hd | ⟨hpc, vs, ha⟩
  · exact .done _ hd
  obtain ⟨d, pc⟩ := st
  simp only at hpc ha
  subst hpc
  rw [permRet_target]
  have hcall' : SysV.Call 0 (CellsAt 8 p2 (words w2) M ⋆
      MsRest R t.regs.rsp.toBitVec vs ra p1 pp w1 perm M n) permRet d := by
    refine ⟨?_, ha.df, ?_⟩
    · show d.regs.rsp.toBitVec.toNat % 16 = 8
      have h2 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hcall.1
      rw [ha.rsp]; bv_omega
    · rw [ha.rsp]; exact memset_pre ha.mem
  refine call_step1 (Q := fun d' => d' = d) (ra := permRet)
    (Post := fun t' d' => d'.regs.rsp.toBitVec = t'.regs.rsp.toBitVec + 8 ∧ d'.df = false ∧
      SysV.SavedRegs t' d' ∧
      (d'.dmem =⋆ Owned 8 t'.regs.rsp.toBitVec ⋆ (Reserve 0 t'.regs.rsp.toBitVec ⋆
        (CellsAt 8 p2 (fun _ => 0) M ⋆ MsRest R t.regs.rsp.toBitVec vs ra p1 pp w1 perm M n))) ∧
      d'.rom = t'.rom ∧ Absent nautilBit 512 d'.dmem)
    (.done _ ⟨rfl, rfl⟩)
    (fun d' (hd : d' = d) => by
      subst hd
      refine eventually_weaken _ _ _ _ ?_ (memset_cells_sparse 8 M p2 (words w2) _ permRet d'
        hcall' ha.rdi ha.rsi ha.rdx (by omega) nautilBit 512 ha.absent)
      rintro _ ⟨h1, ⟨h2, h3, h4, h5⟩, _, h6, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩)
    (fun _ h => h) fun _ d' (hd : _ = d) ⟨hrsp', hdf', ⟨hbx, hbp, h12, h13, h14, h15⟩, hm', hrm,
      hab'⟩ => ?_
  subst hd
  refine chunk028_eventually (@chunk028_back chunk028_WF t R ra p1 p2 pp w1 n s perm M vs d'
    ⟨by rw [hrsp', ha.rsp]; bv_omega, hdf', by rw [h15]; exact ha.r15, by rw [hrm]; exact ha.rom,
      hab', by rw [ha.rsp] at hm'; exact memset_post hm', ha.saved, by rw [hbx]; exact ha.rbx,
      by rw [hbp]; exact ha.rbp, by rw [h12]; exact ha.r12⟩
    (by rw [h13]; exact ha.r13) (by rw [h14]; exact ha.r14) hs hp hM hM2 hbit)

end Track4.Sp.Fn
