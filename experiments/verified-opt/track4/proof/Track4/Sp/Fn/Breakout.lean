import Track4.Sp.Lib.Memset
import HexGraphIso.Nauty.Search.Refine
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics
import HexGraphIso.Nauty.Spec.Equivariance

/-!
# Functional correctness of gcc's `breakout`

`breakout(lab, ptn, level, tc, tv, active, m)` (nautil.c): `EMPTYSET(active, m)` (a `memset`),
`ADDELEMENT(active, tc)`, then rotate `lab[tc..]` one place right up to the position holding
`tv`, putting `tv` at `tc`, and `ptn[tc] = level`. The result is HexGraphIso's
`breakout n lab ptn level tc tv`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn

open Track4.Sparse

namespace Breakout

/-- `breakout`, decoded from the sparse ELF (chunk 35, 0x406210..0x4062a0). -/
def breakoutProg : Program := [
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 8))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 64 })))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 3))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r9)), idx := some { reg := Reg64.rdx, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nc) "L40624c"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-18684)))))),
  (Kraken.Directive.label "L40624c"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 4266112 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rbp, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6))),
  (Kraken.Directive.label "L406270"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 4))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L406270"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rbp, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 8))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 11))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 3)))]

theorem chunk035_eq : chunk035 = breakoutProg := by decide

/-! ## Memory

`breakout` pushes six registers and reserves 8 bytes; with `memset`'s return address that is 64
bytes of stack. From the entry `rsp` `r`: `memset`'s return address at `r - 64`, 8 unused bytes at
`r - 56`, and six 8-byte slots from `r - 48`: the saved `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15`.
Above `r`: the return address, then the 7th argument `m` at `r + 8`. -/

/-- The caller's memory: the stack argument `m`, `lab`, `ptn`, `active` and the rest. -/
abbrev BRest (r : BitVec 64) (R : Mem 64 → Prop) (n M : Nat) (pl pp pa : BitVec 64)
    (lab ptn : Array Nat) (ws : Nat → BitVec 64) : Mem 64 → Prop :=
  StackInt (r + 8) M ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆
    (CellsAt 8 pa (words ws) M ⋆ R)))

/-- The frame below the entry `rsp` `r` (without `memset`'s return-address cell), the return
address `ra`, and the caller's memory `Rest`. -/
def Fr (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Rest))

/-- The saved registers in the frame's slots. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 0 = t.regs.rbx.toBitVec.toInt ∧ vs 1 = t.regs.rbp.toBitVec.toInt ∧
  vs 2 = t.regs.r12.toBitVec.toInt ∧ vs 3 = t.regs.r13.toBitVec.toInt ∧
  vs 4 = t.regs.r14.toBitVec.toInt ∧ vs 5 = t.regs.r15.toBitVec.toInt

theorem reserve64 (r : BitVec 64) :
    Reserve 64 r = Owned 8 (r - 64) ⋆ (Owned 8 (r - 56) ⋆ Owned 48 (r - 48)) := by
  show Owned (8 + (8 + 48)) (r - 64) = _
  rw [Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
    show r - 64 + BitVec.ofNat 64 8 = r - 56 by bv_omega,
    show r - 56 + BitVec.ofNat 64 8 = r - 48 by bv_omega]

/-- The caller's view at the entry, as the frame with unknown contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 64 r ⋆ Rest)) :
    ∃ vs, m =⋆ Owned 8 (r - 64) ⋆ Fr r vs ra Rest := by
  rw [reserve64] at h
  have e : (RetCell ra r ⋆ ((Owned 8 (r - 64) ⋆ (Owned 8 (r - 56) ⋆ Owned 48 (r - 48))) ⋆
      Rest)) = (Owned 48 (r - 48) ⋆ (Owned 8 (r - 64) ⋆ (Owned 8 (r - 56) ⋆
      (RetCell ra r ⋆ Rest)))) := by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 48) 6 m1 (by omega) h1
  refine ⟨vs, ?_⟩
  have e' : (Owned 8 (r - 64) ⋆ Fr r vs ra Rest) = (CellsAt 8 (r - 48) vs 6 ⋆
      (Owned 8 (r - 64) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Rest)))) := by
    unfold Fr; ac_rfl
  rw [e']
  exact ⟨m1, m2, hu, hd, hvs, h2⟩

/-- Back to the caller's view: the frame is the reservation again. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ Owned 8 (r - 64) ⋆ Fr r vs ra Rest) :
    m =⋆ Owned 8 r ⋆ (Reserve 64 r ⋆ Rest) := by
  unfold Fr at h
  have h' : m =⋆ Owned 8 (r - 64) ⋆ (Owned 48 (r - 48) ⋆ (Owned 8 (r - 56) ⋆
      (Owned 8 r ⋆ Rest))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun m' h => CellsAt.owned 8 _ vs 6 m' (by omega) h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h) h
  rw [reserve64]
  have e : (Owned 8 r ⋆ ((Owned 8 (r - 64) ⋆ (Owned 8 (r - 56) ⋆ Owned 48 (r - 48))) ⋆ Rest)) =
      (Owned 8 (r - 64) ⋆ (Owned 48 (r - 48) ⋆ (Owned 8 (r - 56) ⋆ (Owned 8 r ⋆ Rest)))) := by
    ac_rfl
  rw [e]; exact h'

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- Slot `i` of the frame. -/
theorem slot_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ A ⋆ Fr r vs ra Rest) {i : Nat} (hi : i < 6) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 48) i)) ⋆ F := by
  unfold Fr at h
  rw [sep_comm_l] at h
  exact CellsAt.load h hi

/-- A store into slot `i`. -/
theorem slot_store {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ A ⋆ Fr r vs ra Rest) {i : Nat} (hi : i < 6)
    {a : BitVec 64} (ha : a = cellAddr 8 (r - 48) i) (v : Int) :
    m.storeInt a 8 v =⋆ A ⋆ Fr r (upd vs i v) ra Rest := by
  subst ha
  unfold Fr at h ⊢
  rw [sep_comm_l] at h ⊢
  exact CellsAt.store h hi v

/-- The return address above the frame. -/
theorem ret_load {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ A ⋆ Fr r vs ra Rest) :
    ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold Fr at h
  refine ⟨A ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ Rest)), ?_⟩
  have e : (RetCell ra r ⋆ (A ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ Rest)))) =
      (A ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Rest)))) := by ac_rfl
  rw [e]; exact h

/-- A part `X` of the caller's memory, with a frame. -/
theorem rest_part {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int}
    {ra : Int64} {X Y : Mem 64 → Prop} (h : m =⋆ A ⋆ Fr r vs ra (X ⋆ Y)) :
    m =⋆ X ⋆ (A ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Y)))) := by
  unfold Fr at h
  have e : (A ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ (X ⋆ Y))))) =
      (X ⋆ (A ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Y))))) := by
    ac_rfl
  rw [← e]; exact h

/-- Back from `rest_part` after changing `X` to `X'`. -/
theorem rest_part_back {m : Mem 64} {A : Mem 64 → Prop} {r : BitVec 64} {vs : Nat → Int}
    {ra : Int64} {X' Y : Mem 64 → Prop}
    (h : m =⋆ X' ⋆ (A ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Y))))) :
    m =⋆ A ⋆ Fr r vs ra (X' ⋆ Y) := by
  unfold Fr
  have e : (A ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ (X' ⋆ Y))))) =
      (X' ⋆ (A ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Y))))) := by
    ac_rfl
  rw [e]; exact h

theorem ofNat_u64 (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofInt_mul1 (x : BitVec 64) : BitVec.ofInt 64 (x.toInt * ((1 : Nat) : Int)) = x := by
  simp

theorem disp0' : BitVec.ofInt 64 (Int64.toInt 0) = 0#64 := by decide

theorem dispm4 : BitVec.ofInt 64 (Int64.toInt (-4)) = -4#64 := by decide

theorem storeInt_congr {m : Mem 64} {a a' : BitVec 64} {k : Nat} {v v' : Int} (h1 : a = a')
    (h2 : v = v') : Mem.storeInt m a k v = Mem.storeInt m a' k v' := by subst h1 h2; rfl

theorem ofInt64_zero : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl

theorem signExtend_ofInt32 {x : Nat} (hx : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (x : Int)) = BitVec.ofNat 64 x := by
  rw [BitVec.ofInt_natCast]; exact Fn.signExtend_ofNat32 hx

/-- The final state: returned to `ra` under the SysV convention (64 bytes of stack), with `lab`,
`ptn` and `active` holding `lab'`, `ptn'`, `aw`. -/
def BDone (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat) (pl pp pa : BitVec 64)
    (lab' ptn' : Array Nat) (aw : Nat → BitVec 64) (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 64 (BRest t.regs.rsp.toBitVec R n M pl pp pa lab' ptn' aw) ra t st.data

theorem fr_lab (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (lab ptn : Array Nat) (ws : Nat → BitVec 64) :
    Fr r vs ra (BRest r R n M pl pp pa lab ptn ws) = CellsAt 4 pl (arrInt lab) n ⋆
      (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ (StackInt (r + 8) M ⋆
        (CellsAt 4 pp (arrInt ptn) n ⋆ (CellsAt 8 pa (words ws) M ⋆ R)))))) := by
  unfold Fr BRest; ac_rfl

theorem fr_ptn (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (lab ptn : Array Nat) (ws : Nat → BitVec 64) :
    Fr r vs ra (BRest r R n M pl pp pa lab ptn ws) = CellsAt 4 pp (arrInt ptn) n ⋆
      (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ (StackInt (r + 8) M ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 8 pa (words ws) M ⋆ R)))))) := by
  unfold Fr BRest; ac_rfl

theorem fr_act (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (lab ptn : Array Nat) (ws : Nat → BitVec 64) :
    Fr r vs ra (BRest r R n M pl pp pa lab ptn ws) = CellsAt 8 pa (words ws) M ⋆
      (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ (StackInt (r + 8) M ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆ R)))))) := by
  unfold Fr BRest; ac_rfl

theorem arrInt_set (o : Array Nat) {i : Nat} (hi : i < o.size) (v : Nat) :
    arrInt (o.set! i v) = upd (arrInt o) i (v : Int) := by
  funext j
  simp only [arrInt, upd]
  by_cases h : j = i
  · subst h; rw [Array.getElem!_set!_self _ _ _ hi]; simp
  · rw [if_neg h, Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]

theorem ofInt_toInt_bytes (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

/-- The registers restored from the slots. -/
theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 0)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 1)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 2)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 3)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 4)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 5)))) = t.regs.r15 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  rw [h0, h1, h2, h3, h4, h5]
  exact ⟨ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _,
    ofInt_toInt_bytes _, ofInt_toInt_bytes _⟩

/-- At `memset`'s entry: the frame, the registers `breakout` keeps across the call, and the
arguments of `memset(active, 0, 8 m)`. -/
structure AtCall (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (lab ptn : Array Nat) (ws : Nat → BitVec 64) (level tc tv : Nat)
    (vs : Nat → Int) (retA : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 64
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent nautilBit 512 s.dmem
  mem : s.dmem =⋆ RetCell retA (t.regs.rsp.toBitVec - 64) ⋆
    Fr t.regs.rsp.toBitVec vs ra (BRest t.regs.rsp.toBitVec R n M pl pp pa lab ptn ws)
  saved : SavedOk t vs
  rdi : s.regs.rdi.toBitVec = pa
  rsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8
  rdx : s.regs.rdx.toBitVec.toNat = 8 * M
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 tv
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 tc
  r12 : s.regs.r12.toBitVec = pp
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  r14 : s.regs.r14.toBitVec = pl
  r15 : s.regs.r15.toBitVec = pa

section Blocks
variable [WellFormedLayout breakoutProg]

theorem entry_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (lab ptn : Array Nat) (ws : Nat → BitVec 64)
    (hcall : SysV.Call 64 (BRest t.regs.rsp.toBitVec R n M pl pp pa lab ptn ws) ra t)
    (habs : Absent nautilBit 512 t.dmem) (hM31 : M < 2 ^ 31) (hM0 : 0 < M)
    (hr9 : t.regs.r9.toBitVec = pa) (hpa : pa.toNat + 8 * M < 2 ^ 64)
    (level tc tv : Nat) (htc : tc < 2 ^ 31)
    (hrdi : t.regs.rdi.toBitVec = pl) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 tc)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tv) :
    Eventually (step1 breakoutProg.toExecutable)
      (fun st => st.pc = breakoutProg.toExecutable.addrOf 21 + -18684 ∧ ∃ vs,
        AtCall t ra R n M pl pp pa lab ptn ws level tc tv vs (breakoutProg.toExecutable.addrOf 21)
          st.data)
      ⟨t, breakoutProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨vs0, hm0⟩ := entry_mem hmem
  generalize hr : t.regs.rsp.toBitVec = r at hm0
  obtain ⟨F5, hF5⟩ := slot_load hm0 (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (r - 48) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a5; subst ha5
  have habs1 := habs.store hF5 (Int.toBytes_length _ _) t.regs.r15.toBitVec.toInt
  have hm1 := slot_store hm0 (i := 5) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at habs1 hm1 ⊢
  sym => kstep 1; tactic =>
  obtain ⟨F4, hF4⟩ := slot_load hm1 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (r - 48) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have habs2 := habs1.store hF4 (Int.toBytes_length _ _) t.regs.r14.toBitVec.toInt
  have hm2 := slot_store hm1 (i := 4) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at habs2 hm2 ⊢
  sym => kstep 1; tactic =>
  obtain ⟨F3, hF3⟩ := slot_load hm2 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (r - 48) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  have habs3 := habs2.store hF3 (Int.toBytes_length _ _) t.regs.r13.toBitVec.toInt
  have hm3 := slot_store hm2 (i := 3) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at habs3 hm3 ⊢
  sym => kstep 1; tactic =>
  obtain ⟨F2, hF2⟩ := slot_load hm3 (i := 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF2 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (r - 48) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a2; subst ha2
  have habs4 := habs3.store hF2 (Int.toBytes_length _ _) t.regs.r12.toBitVec.toInt
  have hm4 := slot_store hm3 (i := 2) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at habs4 hm4 ⊢
  sym => kstep 1; tactic =>
  obtain ⟨F1, hF1⟩ := slot_load hm4 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF1 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = cellAddr 8 (r - 48) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a1; subst ha1
  have habs5 := habs4.store hF1 (Int.toBytes_length _ _) t.regs.rbp.toBitVec.toInt
  have hm5 := slot_store hm4 (i := 1) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at habs5 hm5 ⊢
  sym => kstep 1; tactic =>
  obtain ⟨F0, hF0⟩ := slot_load hm5 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF0 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have ha0 : a0 = cellAddr 8 (r - 48) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a0; subst ha0
  have habs6 := habs5.store hF0 (Int.toBytes_length _ _) t.regs.rbx.toBitVec.toInt
  have hm6 := slot_store hm5 (i := 0) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at habs6 hm6 ⊢
  have hsav : SavedOk t (upd (upd (upd (upd (upd (upd vs0 5 t.regs.r15.toBitVec.toInt) 4
      t.regs.r14.toBitVec.toInt) 3 t.regs.r13.toBitVec.toInt) 2 t.regs.r12.toBitVec.toInt) 1
      t.regs.rbp.toBitVec.toInt) 0 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedOk, upd]
  generalize upd (upd (upd (upd (upd (upd vs0 5 t.regs.r15.toBitVec.toInt) 4
      t.regs.r14.toBitVec.toInt) 3 t.regs.r13.toBitVec.toInt) 2 t.regs.r12.toBitVec.toInt) 1
      t.regs.rbp.toBitVec.toInt) 0 t.regs.rbx.toBitVec.toInt = vs1 at hsav hm6
  clear hF0 hF1 hF2 hF3 hF4 hF5 F0 F1 F2 F3 F4 F5
  obtain ⟨bs, Fs, hbl, hbv, hbs⟩ := StackInt.load (rest_part hm6)
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hbs ?_
    simp (config := { zetaDelta := true }) [address_size, cellAddr]
    bv_omega
  case h_len => exact hbl
  kstep 0
  tactic =>
  rename_i vsp _
  have hvsp : vsp = r - 56 := by
    simp (config := { zetaDelta := true }) [cellAddr]; bv_omega
  clear_value vsp; subst hvsp
  rw [hbv, signExtend_ofInt32 hM31]
  sym => kstep 1; tactic =>
  rename_i _ cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; tactic =>
  have h8 : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat).toNat <<< 3 =
      BitVec.ofNat 64 (8 * M) := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  simp only [h8]
  sym => kstep 2; kstep 1; tactic =>
  rw [if_neg ?hc]
  case hc =>
    intro hc
    simp (config := { zetaDelta := true }) only [address_size, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, ofNat_u64, Fn.ofNat_toNat_shr0, ofInt_mul1, disp0', BitVec.add_zero,
      BitVec.unsigned, hr9, cond_b64] at hc
    have := ofNat_lt_add (k := 8 * M) (by omega) hpa
    simp [BitVec.lt_def] at hc this
    omega
  obtain ⟨bsr, hbsr, hmr⟩ := Owned.elim hm6
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hmr (by simp (config := { zetaDelta := true }); bv_omega)
  case h_len => exact hbsr
  kstep 0
  tactic =>
  rename_i vdi _ vsi _ vsp
  have hvsp : vsp = r - 64 := by simp (config := { zetaDelta := true }); bv_omega
  have hvdi : vdi = pa := by
    simp (config := { zetaDelta := true }) only [address_size, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat_u64, Fn.ofNat_toNat_shr0, ofInt_mul1, disp0',
      BitVec.add_zero, hr9]
    bv_omega
  have hvsi : vsi = 0#32 := by simp (config := { zetaDelta := true })
  clear_value vsp vdi vsi; subst hvsp hvdi hvsi
  refine .done _ ⟨rfl, vs1, ⟨by rw [hr], hdf, rfl, habs6.store hmr hbsr _, ?_, hsav, rfl, rfl,
    ?_, ?_, ?_, by simpa using hrsi, ?_, by simpa using hrdi, by simpa using hr9⟩⟩
  · rw [hr]; exact Mem.storeInt_sep _ 8 bsr _ _ ⟨hmr, hbsr⟩ _
  · show (BitVec.ofNat 64 (8 * M)).toNat = 8 * M
    simp; omega
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 t.regs.r8.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, Fn.ofNat32_toNat, hr8]
  · show BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.rcx.toNat) = _
    rw [Fn.ofNat32_toNat, hrcx, Fn.signExtend_ofNat32 htc]
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 t.regs.rdx.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, Fn.ofNat32_toNat, hrdx]

set_option maxHeartbeats 1000000 in
/-- `mov %r13d, (%r12,%rbp,4)` (`ptn[tc] = level`), `add $8, %rsp`, the six `pop`s and `ret`. -/
theorem exit_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (lab ptn : Array Nat) (aw : Nat → BitVec 64) (level tc : Nat)
    (vs : Nat → Int) (hsav : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56) (hdf : s.df = false)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 64) ⋆
      Fr t.regs.rsp.toBitVec vs ra (BRest t.regs.rsp.toBitVec R n M pl pp pa lab ptn aw))
    (hr12 : s.regs.r12.toBitVec = pp) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 tc)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (htc : tc < n) (hsz : ptn.size = n) (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) :
    Eventually (step1 breakoutProg.toExecutable)
      (BDone t ra R n M pl pp pa lab (ptn.set! tc level) aw)
      ⟨s, breakoutProg.toExecutable.addrOf 39⟩ := by
  generalize hr : t.regs.rsp.toBitVec = r at hmem hrsp
  have hm := hmem
  rw [fr_ptn, sep_comm_l] at hm
  obtain ⟨F, hpt⟩ := CellsAt.load hm htc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hpt ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_u64,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, disp0', BitVec.add_zero, hr12, hrbp]
    rw [idx_addrK 4 tc (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize ha : BitVec.setWidth 64 _ = a
  have ha' : a = cellAddr 4 pp tc := by
    rw [← ha]
    simp only [address_size, ofNat_u64, BitVec.setWidth_eq, BitVec.ofInt_toInt, disp0',
      BitVec.add_zero, hr12, hrbp]
    rw [idx_addrK 4 tc (by omega), cellAddr]
  subst ha'
  have hv : (BitVec.ofNat 32 s.regs.r13.toNat).toInt = (level : Int) := by
    rw [Fn.ofNat32_toNat, hr13, toInt_ofNat32 hlev]
  rw [hv]
  have hm2 := CellsAt.store hm htc (level : Int)
  rw [← arrInt_set ptn (by omega) level, sep_comm_l, ← fr_ptn] at hm2
  generalize Mem.storeInt _ _ _ _ = dm at hm2 ⊢
  obtain ⟨F0, h0⟩ := slot_load hm2 (i := 0) (by omega)
  obtain ⟨F1, h1⟩ := slot_load hm2 (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := slot_load hm2 (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := slot_load hm2 (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := slot_load hm2 (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hm2 (i := 5) (by omega)
  obtain ⟨Fr', hret⟩ := ret_load hm2
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := slots_regs hsav
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq h0 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h1 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hret (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, hdf, ⟨e0, e1, e2, e3, e4, e5⟩, by rw [hr]; exact ret_mem hm2⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp, hr]; bv_omega

omit [WellFormedLayout breakoutProg] in
theorem arrInt_lt {o : Array Nat} {i : Nat} (_h : o[i]! < 2 ^ 31) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt o i))) = BitVec.ofNat 32 o[i]! := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]

set_option maxHeartbeats 1000000 in
/-- The rotation loop at `L406220`: `ecx = prev; edx = lab[i]; lab[i] = ecx; i++` until
`edx = tv`, then `exit_spec`. `labF` is HexGraphIso's result, reached by `breakout.go` from the
current state. -/
theorem loop_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (ptn : Array Nat) (aw : Nat → BitVec 64) (level tc tv : Nat)
    (vs : Nat → Int) (hsav : SavedOk t vs) (labF : Array Nat) (J : Nat) (hJ : J < n)
    (hn : n < 2 ^ 31) (htc : tc < n) (hsz : ptn.size = n) (hlev : level < 2 ^ 31) :
    ∀ (d : Nat) (o : Array Nat) (i p : Nat) (s : MachineData), J - i = d → i ≤ J →
      o.size = n → o[J]! = tv → (∀ x < n, o[x]! < n) → p < n →
      (∃ F, J - i + 1 ≤ F ∧ Hex.GraphIso.Nauty.breakout.go tv F o i p = labF) →
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56 → s.df = false →
      (s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 64) ⋆
        Fr t.regs.rsp.toBitVec vs ra (BRest t.regs.rsp.toBitVec R n M pl pp pa o ptn aw)) →
      s.regs.rax.toBitVec = cellAddr 4 pl i →
      s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 p →
      s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 tv →
      s.regs.r12.toBitVec = pp → s.regs.rbp.toBitVec = BitVec.ofNat 64 tc →
      s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
      Eventually (step1 breakoutProg.toExecutable)
        (BDone t ra R n M pl pp pa labF (ptn.set! tc level) aw)
        ⟨s, breakoutProg.toExecutable.addrOf 32⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro o i p s hd hiJ hos hoJ hsm hp hgo hrsp hdf hmem hrax hrdx hrbx hr12 hrbp hr13
  have hin : i < n := by omega
  have hoi : o[i]! < n := hsm i hin
  have hm := hmem
  rw [fr_lab, sep_comm_l] at hm
  obtain ⟨F, hl⟩ := CellsAt.load hm hin
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_u64,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, disp0', ofInt64_zero, BitVec.add_zero, hrax]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [arrInt_lt (by omega : o[i]! < 2 ^ 31), Fn.ofNat32_toNat, hrdx]
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    simp (config := { zetaDelta := true }) only [address_size, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, dispm4, ofInt64_zero, BitVec.add_zero, hrax, Fn.ofNat_toNat_shr0]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vax _
  have hvax : vax = cellAddr 4 pl (i + 1) := by
    simp (config := { zetaDelta := true }) only [hrax, cellAddr]; bv_omega
  clear_value vax; subst hvax
  generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 4 pl i) 4 (p : Int) := by
    rw [← hdm]
    refine storeInt_congr ?_ ?_
    · simp only [address_size, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, dispm4,
        ofInt64_zero, BitVec.add_zero, cellAddr]
      bv_omega
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32]
      exact toInt_ofNat32 (by omega)
  subst hdm'
  have hm2 := CellsAt.store hm hin (p : Int)
  rw [← arrInt_set o (by omega) p, sep_comm_l, ← fr_lab] at hm2
  generalize Mem.storeInt _ _ _ _ = dm at hm2 ⊢
  sym => kstep 2; tactic =>
  rename_i vz _
  have hvz : vz = BitVec.ofNat 32 tv - BitVec.ofNat 32 o[i]! := by
    simp (config := { zetaDelta := true }) only [Fn.ofNat_toNat_shr0, BitVec.setWidth_eq,
      setWidth_setWidth32, hrbx]
  obtain ⟨F, hF, hgo⟩ := hgo
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [Hex.GraphIso.Nauty.breakout.go] at hgo
  have hlt : ∀ x < n, (o.set! i p)[x]! < n := by
    intro x hx
    by_cases hxi : x = i
    · subst hxi; rw [Array.getElem!_set!_self _ _ _ (by omega)]; exact hp
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hxi)]; exact hsm x hx
  by_cases heq : o[i]! = tv
  · have hc : (vz == BitVec.zero 32) = true := by
      rw [hvz, heq]; simp [BitVec.zero]
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [heq, beq_self_eq_true, ↓reduceIte] at hgo
    subst hgo
    sym => kstep 0; tactic =>
    exact exit_spec t ra R n M pl pp pa _ ptn aw level tc vs hsav _ hrsp hdf hm2 hr12 hrbp hr13
      htc hsz hn hlev
  · have hc : (vz == BitVec.zero 32) = false := by
      rw [hvz, cond_z32]
      simp only [decide_eq_false_iff_not]
      intro h
      have htv : tv < n := hoJ ▸ hsm J hJ
      have := congrArg BitVec.toNat h
      simp at this
      omega
    simp only [hc, Bool.not_false, ↓reduceIte]
    have hne : (o[i]! == tv) = false := by simpa using heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hgo
    have hiJ' : i ≠ J := fun h => heq (h ▸ hoJ)
    sym => kstep 0; tactic =>
    refine ih (J - (i + 1)) (by omega) (o.set! i p) (i + 1) o[i]! _ rfl (by omega)
      (by rw [Array.size_set!, hos]) (by rw [Array.getElem!_set!_ne _ _ _ _ hiJ']; exact hoJ) hlt
      hoi ⟨F, by omega, hgo⟩ hrsp hdf hm2 rfl ?_ hrbx hr12 hrbp hr13
    show (BitVec.setWidth 64 (BitVec.ofNat 32 o[i]!)).setWidth 32 = _
    rw [setWidth_setWidth32]


set_option maxHeartbeats 1000000 in
/-- `or %rdx, (%r15,%rax,8)` (`ADDELEMENT(active, tc)` with `rdx = bit[tc % 64]`), `lea (%r14,%rbp,4),
%rax; mov %ebx, %edx`, then the loop from `i = tc`, `prev = tv`. -/
theorem or_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (lab ptn : Array Nat) (level tc tv : Nat) (vs : Nat → Int)
    (hsav : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56) (hdf : s.df = false)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 64) ⋆
      Fr t.regs.rsp.toBitVec vs ra (BRest t.regs.rsp.toBitVec R n M pl pp pa lab ptn
        (fun _ => 0#64)))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (tc / 64))
    (hrdx : s.regs.rdx.toBitVec = bitAt (tc % 64))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 tv)
    (hr12 : s.regs.r12.toBitVec = pp) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 tc)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr14 : s.regs.r14.toBitVec = pl) (hr15 : s.regs.r15.toBitVec = pa)
    (hsz : lab.size = n) (hpsz : ptn.size = n) (hsm : ∀ x < n, lab[x]! < n)
    (j : Nat) (hj : tc ≤ j ∧ j < n ∧ lab[j]! = tv)
    (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) (hnM : n ≤ 64 * M) :
    Eventually (step1 breakoutProg.toExecutable)
      (BDone t ra R n M pl pp pa (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).1
        (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).2.1 (addW (fun _ => 0#64) tc))
      ⟨s, breakoutProg.toExecutable.addrOf 28⟩ := by
  obtain ⟨hj1, hj2, hj3⟩ := hj
  have htc : tc < n := by omega
  have hw : tc / 64 < M := by omega
  have hm := hmem
  rw [fr_act, sep_comm_l] at hm
  obtain ⟨F, hl⟩ := CellsAt.load hm hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_u64, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, disp0', BitVec.add_zero, hrax, hr15]
    rw [idx_addrK 8 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_u64, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, disp0', BitVec.add_zero, hrax, hr15]
    rw [idx_addrK 8 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vor _ _
  have hv : vor = bitAt (tc % 64) := by
    simp (config := { zetaDelta := true }) [words, hrdx]
    rw [show (0 : Int) = (0#64).toInt from rfl, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    simp
  have hm2 := CellsAt.addW (ws := fun _ => 0#64) hm hw
  rw [sep_comm_l, ← fr_act] at hm2
  generalize hdm : Mem.storeInt s.dmem _ 8 vor.toInt = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 8 pa (tc / 64)) 8
      ((0#64 : BitVec 64) ||| bitAt (tc % 64)).toInt := by
    rw [← hdm]
    refine storeInt_congr ?_ (by rw [hv]; simp)
    simp (config := { zetaDelta := true }) only [address_size, ofNat_u64, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, disp0', BitVec.add_zero, hrax, hr15]
    rw [idx_addrK 8 _ (by omega), cellAddr]
  rw [← hdm'] at hm2
  clear hdm hdm'
  sym =>
  kstep 3
  tactic =>
  have htv : tv < n := hj3 ▸ hsm j hj2
  refine loop_spec t ra R n M pl pp pa ptn (addW (fun _ => 0#64) tc) level tc tv vs hsav _ j hj2
    hn htc hpsz hlev (j - tc) lab tc tv _ rfl hj1 hsz hj3 hsm htv ⟨n + 1, by omega, by
      simp only [Hex.GraphIso.Nauty.breakout, hsz]⟩ hrsp hdf hm2 ?_ ?_ hrbx hr12 hrbp hr13
  · simp (config := { zetaDelta := true }) only [address_size, ofNat_u64, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, disp0', BitVec.add_zero, hrbp, hr14]
    rw [idx_addrK 4 tc (by omega), cellAddr]
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbx.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, ← hrbx]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]

end Blocks

section Bit
variable [WellFormedLayout breakoutProg]
use_load_rom

/-- `mov bit(,%rdx,8), %rdx` (a `bit[]` load from `.rodata`), then `or_spec`. -/
theorem bit_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (lab ptn : Array Nat) (level tc tv : Nat) (vs : Nat → Int)
    (hsav : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56) (hdf : s.df = false)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 64) ⋆
      Fr t.regs.rsp.toBitVec vs ra (BRest t.regs.rsp.toBitVec R n M pl pp pa lab ptn
        (fun _ => 0#64)))
    (hbit : RomCells 8 nautilBit bitU 64 s.rom) (habs : Absent nautilBit 512 s.dmem)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (tc / 64))
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (tc % 64))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 tv)
    (hr12 : s.regs.r12.toBitVec = pp) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 tc)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr14 : s.regs.r14.toBitVec = pl) (hr15 : s.regs.r15.toBitVec = pa)
    (hsz : lab.size = n) (hpsz : ptn.size = n) (hsm : ∀ x < n, lab[x]! < n)
    (j : Nat) (hj : tc ≤ j ∧ j < n ∧ lab[j]! = tv)
    (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) (hnM : n ≤ 64 * M) :
    Eventually (step1 breakoutProg.toExecutable)
      (BDone t ra R n M pl pp pa (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).1
        (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).2.1 (addW (fun _ => 0#64) tc))
      ⟨s, breakoutProg.toExecutable.addrOf 27⟩ := by
  have hj64 : tc % 64 < 64 := Nat.mod_lt _ (by omega)
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_u64, hrdx, BitVec.setWidth_eq]
    rw [nautilBit_addr hj64]
    exact loadInt_none (by decide) (habs (8 * (tc % 64)) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_u64, hrdx, BitVec.setWidth_eq]
    rw [nautilBit_addr hj64]
    exact hbit _ hj64
  kstep 0
  tactic =>
  exact or_spec t ra R n M pl pp pa lab ptn level tc tv vs hsav _ hrsp hdf hmem hrax
    (ofInt_bitU _) hrbx hr12 hrbp hr13 hr14 hr15 hsz hpsz hsm j hj hn hlev hnM

/-- After `memset` returns (`L4061fc`): `ADDELEMENT(active, tc)` and the loop. -/
theorem back_spec (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (lab ptn : Array Nat) (level tc tv : Nat) (vs : Nat → Int)
    (hsav : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56) (hdf : s.df = false)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 64) ⋆
      Fr t.regs.rsp.toBitVec vs ra (BRest t.regs.rsp.toBitVec R n M pl pp pa lab ptn
        (fun _ => 0#64)))
    (hbit : RomCells 8 nautilBit bitU 64 s.rom) (habs : Absent nautilBit 512 s.dmem)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 tv)
    (hr12 : s.regs.r12.toBitVec = pp) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 tc)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr14 : s.regs.r14.toBitVec = pl) (hr15 : s.regs.r15.toBitVec = pa)
    (hsz : lab.size = n) (hpsz : ptn.size = n) (hsm : ∀ x < n, lab[x]! < n)
    (j : Nat) (hj : tc ≤ j ∧ j < n ∧ lab[j]! = tv)
    (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) (hnM : n ≤ 64 * M) :
    Eventually (step1 breakoutProg.toExecutable)
      (BDone t ra R n M pl pp pa (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).1
        (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).2.1 (addW (fun _ => 0#64) tc))
      ⟨s, breakoutProg.toExecutable.addrOf 21⟩ := by
  have htc : tc < 2 ^ 31 := by omega
  sym => kstep 3; tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False']
  sym => kstep 0; tactic =>
  sym => kstep 2; tactic =>
  rename_i vd _ va
  have hb : s.regs.rbp.toNat = tc := by
    have := congrArg BitVec.toNat hrbp
    simp at this; omega
  have e1 : (BitVec.setWidth 64 (BitVec.ofNat 32 tc)).toNat = tc := by simp; omega
  have hvd : vd = BitVec.ofNat 32 (tc % 64) := by
    simp (config := { zetaDelta := true }) only [hb, e1, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), and63_ofNat32]
  have hva : va.setWidth 32 = BitVec.ofNat 32 (tc / 64) := by
    simp (config := { zetaDelta := true }) only [hb, e1, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (show tc < 2 ^ 64 by omega)]
    rw [sar6_ofNat32 htc]
    apply BitVec.eq_of_toNat_eq; simp
  refine bit_spec t ra R n M pl pp pa lab ptn level tc tv vs hsav _ hrsp hdf hmem hbit habs ?_ ?_
    hrbx hr12 hrbp hr13 hr14 hr15 hsz hpsz hsm j hj hn hlev hnM
  · show BitVec.signExtend 64 (BitVec.setWidth 32 va) = _
    rw [hva, Fn.signExtend_ofNat32 (by omega)]
  · show BitVec.setWidth 64 vd = _
    rw [hvd]; apply BitVec.eq_of_toNat_eq; simp; omega

end Bit

/-! ## The chunk -/

theorem chunk035_entry [WellFormedLayout chunk035] (t : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (n M : Nat) (pl pp pa : BitVec 64) (lab ptn : Array Nat)
    (ws : Nat → BitVec 64)
    (hcall : SysV.Call 64 (BRest t.regs.rsp.toBitVec R n M pl pp pa lab ptn ws) ra t)
    (habs : Absent nautilBit 512 t.dmem) (hM31 : M < 2 ^ 31) (hM0 : 0 < M)
    (hr9 : t.regs.r9.toBitVec = pa) (hpa : pa.toNat + 8 * M < 2 ^ 64)
    (level tc tv : Nat) (htc : tc < 2 ^ 31)
    (hrdi : t.regs.rdi.toBitVec = pl) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 tc)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tv) :
    Eventually (step1 chunk035.toExecutable)
      (fun st => st.pc = chunk035.toExecutable.addrOf 21 + -18684 ∧ ∃ vs,
        AtCall t ra R n M pl pp pa lab ptn ws level tc tv vs (chunk035.toExecutable.addrOf 21)
          st.data)
      ⟨t, chunk035.toExecutable.addrOf 0⟩ := by
  have key : ∀ (q : Program), q = breakoutProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (fun st => st.pc = q.toExecutable.addrOf 21 + -18684 ∧ ∃ vs,
          AtCall t ra R n M pl pp pa lab ptn ws level tc tv vs (q.toExecutable.addrOf 21) st.data)
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact entry_spec t ra R n M pl pp pa lab ptn ws hcall habs hM31 hM0 hr9 hpa level tc tv htc
      hrdi hrsi hrdx hrcx hr8
  exact key chunk035 chunk035_eq

theorem chunk035_back [WellFormedLayout chunk035] (t : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (n M : Nat)
    (pl pp pa : BitVec 64) (lab ptn : Array Nat) (level tc tv : Nat) (vs : Nat → Int)
    (hsav : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56) (hdf : s.df = false)
    (hmem : s.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 64) ⋆
      Fr t.regs.rsp.toBitVec vs ra (BRest t.regs.rsp.toBitVec R n M pl pp pa lab ptn
        (fun _ => 0#64)))
    (hbit : RomCells 8 nautilBit bitU 64 s.rom) (habs : Absent nautilBit 512 s.dmem)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 tv)
    (hr12 : s.regs.r12.toBitVec = pp) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 tc)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr14 : s.regs.r14.toBitVec = pl) (hr15 : s.regs.r15.toBitVec = pa)
    (hsz : lab.size = n) (hpsz : ptn.size = n) (hsm : ∀ x < n, lab[x]! < n)
    (j : Nat) (hj : tc ≤ j ∧ j < n ∧ lab[j]! = tv)
    (hn : n < 2 ^ 31) (hlev : level < 2 ^ 31) (hnM : n ≤ 64 * M) :
    Eventually (step1 chunk035.toExecutable)
      (BDone t ra R n M pl pp pa (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).1
        (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).2.1 (addW (fun _ => 0#64) tc))
      ⟨s, chunk035.toExecutable.addrOf 21⟩ := by
  have key : ∀ (q : Program), q = breakoutProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (BDone t ra R n M pl pp pa (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).1
          (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).2.1 (addW (fun _ => 0#64) tc))
        ⟨s, q.toExecutable.addrOf 21⟩ := by
    intro q hq; subst hq; intro _
    exact back_spec t ra R n M pl pp pa lab ptn level tc tv vs hsav s hrsp hdf hmem hbit habs
      hrbx hr12 hrbp hr13 hr14 hr15 hsz hpsz hsm j hj hn hlev hnM
  exact key chunk035 chunk035_eq

/-! ## The call to `memset`, in the sparse program -/

/-- The return address of the `call` (`chunk035`'s index 21). -/
noncomputable abbrev brkRet : Int64 := (letI := chunk035_WF; chunk035.toExecutable.addrOf 21)

/-- `call memset`'s target (`.rel (.int64 (-18684))` from the return address) is `memset`'s
entry (`chunk004`'s index 0). -/
theorem brkRet_target :
    brkRet + -18684 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [brkRet, chunk035_exe, chunk004_exe]
  decide +kernel

end Breakout

open Breakout in
/-- `breakout`'s entry in the sparse image. -/
noncomputable def sparseBreakout : Int64 := sparseProg.toExecutable.addrOf 5576

set_option maxHeartbeats 1000000 in
open Breakout in
/-- **`breakout` in the sparse image.** `lab`, `ptn` are `int` arrays of `n` vertices, `active`
`M` setwords (any contents `ws`), `m = M` the 7th argument on the stack; `lab[tc..]` holds `tv`
at some `j`. It makes no system call; `lab`, `ptn` and `active` end as HexGraphIso's
`breakout n lab ptn level tc tv` (`active`'s words `addW (fun _ => 0) tc` represent its third
component). nautil.c's `bit[]` is read from `.rodata`, which data memory must not shadow. -/
theorem sparse_breakout_spec (n M : Nat) (pl pp pa : BitVec 64) (lab ptn : Array Nat)
    (ws : Nat → BitVec 64) (level tc tv : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseBreakout ra
      (fun _ t => SysV.Call 64 (BRest t.regs.rsp.toBitVec R n M pl pp pa lab ptn ws) ra t ∧
        t.regs.rdi.toBitVec = pl ∧ t.regs.rsi.toBitVec = pp ∧
        t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
        t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 tc ∧
        t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tv ∧ t.regs.r9.toBitVec = pa ∧
        lab.size = n ∧ ptn.size = n ∧ (∀ x < n, lab[x]! < n) ∧
        (∃ j, tc ≤ j ∧ j < n ∧ lab[j]! = tv) ∧ n < 2 ^ 31 ∧ level < 2 ^ 31 ∧
        0 < M ∧ M < 2 ^ 31 ∧ n ≤ 64 * M ∧ pa.toNat + 8 * M < 2 ^ 64 ∧
        t.rom = sparseImage.romMem ∧ Absent nautilBit 512 t.dmem)
      (fun os t os' s => os' = os ∧
        (SysV.Ret 64 (BRest t.regs.rsp.toBitVec R n M pl pp pa
          (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).1
          (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).2.1 (addW (fun _ => 0#64) tc))
          ra t s ∧
        SetRep (addW (fun _ => 0#64) tc) M (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).2.2))
    := by
  refine ProcSpec.of_step1 fun t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hsz, hpsz, hsm,
    ⟨j, hj⟩, hn, hlev, hM0, hM31, hnM, hpa, hrom, habs⟩ => ?_
  have htcn : tc < n := by omega
  have hset : SetRep (addW (fun _ => 0#64) tc) M
      (Hex.GraphIso.Nauty.breakout n lab ptn level tc tv).2.2 :=
    setRep_addW (NautyVerified.Spec.setRep_empty hnM) htcn
  have hbit : RomCells 8 nautilBit bitU 64 t.rom := hrom ▸ sparse_nautilBit
  rw [sparseImage_exe, sparseBreakout, ← show (letI := chunk035_WF;
    chunk035.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 5576 from chunk035_addrOf 0
    (by omega)]
  have h0 := chunk035_eventually (@chunk035_entry chunk035_WF t ra R n M pl pp pa lab ptn ws
    hcall habs hM31 hM0 hr9 hpa level tc tv (by omega) hrdi hrsi hrdx hrcx hr8)
  refine eventually_trans _ _ _ _ h0 fun st hst => ?_
  obtain ⟨s, pc⟩ := st
  obtain ⟨hpc, vs, ha⟩ := hst
  simp only at hpc ha
  subst hpc
  show Eventually _ _ ({ data := s, pc := brkRet + -18684 } : MachineState)
  rw [brkRet_target]
  have hcall' : SysV.Call 0 (CellsAt 8 pa (words ws) M ⋆
      (CellsAt 8 (t.regs.rsp.toBitVec - 48) vs 6 ⋆ (Owned 8 (t.regs.rsp.toBitVec - 56) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (StackInt (t.regs.rsp.toBitVec + 8) M ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆ R))))))) brkRet s := by
    refine ⟨?_, ha.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      have h2 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hcall.1
      rw [ha.rsp]; bv_omega
    · simp only [Reserve, Owned.zero, emp_sep]
      have hm := ha.mem
      rw [fr_act] at hm
      rw [ha.rsp]; exact hm
  refine call_step1 (Q := fun d => d = s) (ra := brkRet)
    (Post := fun t' d' => SysV.Ret 0 (CellsAt 8 pa (fun _ => 0) M ⋆
      (CellsAt 8 (t.regs.rsp.toBitVec - 48) vs 6 ⋆ (Owned 8 (t.regs.rsp.toBitVec - 56) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ (StackInt (t.regs.rsp.toBitVec + 8) M ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆ R))))))) brkRet t' d' ∧
      d'.regs.rax.toBitVec = pa ∧ d'.rom = t'.rom ∧ Absent nautilBit 512 d'.dmem)
    (.done _ ⟨rfl, rfl⟩)
    (fun d (hd : d = s) => by
      subst hd
      exact memset_cells_sparse 8 M pa (words ws) _ brkRet d hcall' ha.rdi ha.rsi ha.rdx
        (by omega) nautilBit 512 ha.absent)
    (fun _ h => h) fun _ d (hd : _ = s) ⟨hret, _, hrm, hab⟩ => ?_
  subst hd
  obtain ⟨hrsp', hdf', ⟨hbx, hbp, h12, h13, h14, h15⟩, hm'⟩ := hret
  have hmem : d.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 64) ⋆
      Fr t.regs.rsp.toBitVec vs ra (BRest t.regs.rsp.toBitVec R n M pl pp pa lab ptn
        (fun _ => 0#64)) := by
    simp only [Reserve, Owned.zero, emp_sep] at hm'
    rw [ha.rsp, words_zero] at hm'
    rw [fr_act]; exact hm'
  refine eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2, hset⟩)
    (chunk035_eventually (@chunk035_back chunk035_WF t ra R n M pl pp pa lab ptn level tc tv vs
      ha.saved d (by rw [hrsp', ha.rsp]; bv_omega) hdf' hmem
      (by rw [hrm, ha.rom]; exact hbit) hab (by rw [hbx]; exact ha.rbx)
      (by rw [h12]; exact ha.r12) (by rw [hbp]; exact ha.rbp) (by rw [h13]; exact ha.r13)
      (by rw [h14]; exact ha.r14) (by rw [h15]; exact ha.r15) hsz hpsz hsm j hj hn hlev hnM))

end Track4.Sp.Fn
