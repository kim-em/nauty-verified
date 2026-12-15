import Track4.Sp.Fn.T3Distvals.Prog
import Track4.Sp.Fn.T3Distvals.Pure

/-!
# `t3s_distvals`: the registers and the frame (any layout)

The frame is gcc's `BodyMem` (`Track4.Sp.Fn.Distvals`, six 8-byte slots from `r - 48`): the five
pushes (`rbx`, `rbp`, `r12`, `r13`, `r14`) go to slots 5, 4, 3, 2, 1; slot 0 and the 56 bytes below
are not written. So gcc's loads and stores of the body's memory (`DX`) are reused as they are.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals.T3
open Track4 (CellsAt cellAddr upd)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn Track4.Sp.Fn.Distvals

/-- The saved registers in the frame's slots (slot `k` at `r - 48 + 8k`). -/
def SavedT (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 5 = t.regs.rbx.toBitVec.toInt ∧ vs 4 = t.regs.rbp.toBitVec.toInt ∧
  vs 3 = t.regs.r12.toBitVec.toInt ∧ vs 2 = t.regs.r13.toBitVec.toInt ∧
  vs 1 = t.regs.r14.toBitVec.toInt

/-- The registers after the prologue (`r` the entry `rsp`, `r15` the entry's). -/
structure B (r pd : BitVec 64) (L : SgLoc) (n : Nat) (q : Int) (r15 : UInt64) (s : MachineData) :
    Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = r - 40
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n
  rbx : s.regs.rbx.toBitVec = pd
  r13 : s.regs.r13.toBitVec = L.v
  r14 : s.regs.r14.toBitVec = L.d
  r12 : s.regs.r12.toBitVec = L.e
  r9 : s.regs.r9.toBitVec = BitVec.ofInt 64 q
  r15 : s.regs.r15 = r15

theorem B.of_regs' {r pd : BitVec 64} {L : SgLoc} {n : Nat} {q : Int} {r15 : UInt64}
    {s s' : MachineData} (h : B r pd L n q r15 s)
    (e1 : s'.regs.rbx = s.regs.rbx) (e2 : s'.regs.rbp = s.regs.rbp)
    (e3 : s'.regs.rsp = s.regs.rsp) (e4 : s'.regs.r15 = s.regs.r15) (e5 : s'.regs.r13 = s.regs.r13)
    (e6 : s'.regs.r14 = s.regs.r14) (e7 : s'.regs.r12 = s.regs.r12) (e8 : s'.regs.r9 = s.regs.r9)
    (e9 : s'.df = s.df) : B r pd L n q r15 s' :=
  ⟨e9 ▸ h.df, e3 ▸ h.rsp, e2 ▸ h.rbp, e1 ▸ h.rbx, e5 ▸ h.r13, e6 ▸ h.r14, e7 ▸ h.r12,
    e8 ▸ h.r9, e4 ▸ h.r15⟩

/-- The loop head (index 39): head `h` in `r10`, tail `t` in `rdi`. -/
structure H (r pd : BitVec 64) (L : SgLoc) (n : Nat) (q : Int) (r15 : UInt64) (h t : Nat)
    (s : MachineData) : Prop where
  base : B r pd L n q r15 s
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 h
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 t

/-- In a row scan (indices 55, 59, 75): `r10 = h` (the head, already incremented), `rdi = t`,
`rax = &e[j]`, `r8 = &e[E]`, `r11d = next`. -/
structure IL (r pd : BitVec 64) (L : SgLoc) (n : Nat) (q : Int) (r15 : UInt64)
    (h j E t next : Nat) (s : MachineData) : Prop where
  base : B r pd L n q r15 s
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 h
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 t
  rax : s.regs.rax.toBitVec = L.e + BitVec.ofNat 64 (4 * j)
  r8 : s.regs.r8.toBitVec = L.e + BitVec.ofNat 64 (4 * E)
  r11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 next

end Track4.Sp.Fn.Distvals.T3
