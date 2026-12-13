import Track4.Sp.Lib.Nauty
import Track4.Sparse.Program
import Track4.Sparse.All
import Track4.Contract
import NautyVerified.Spec.Orbjoin
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `orbjoin`

`orbjoin(orbits, map, n)` (nautil.c): join the orbits of the permutation `map` into the forest
`orbits` (each entry points at a smaller vertex or itself), then point every vertex at its root
and return the number of orbits. The result is HexGraphIso's `orbjoin orbits map n`, through its
unrolling `NautyVerified.Spec.orbjoin_eq` into the folds `join` and `compress`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

/-- `orbjoin`, decoded from the sparse ELF (chunk 31, 0x405ea0..0x405f60). -/
def orbjoinProg : Program := [
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L405f55"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L405ec9") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 10))),
  (Kraken.Directive.label "L405ec0"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L405f18"))),
  (Kraken.Directive.label "L405ec9"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.r9, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L405ec0"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.r9, scale := Width.W32 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 10))),
  (Kraken.Directive.label "L405ee0"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := none, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L405ee0"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6))),
  (Kraken.Directive.label "L405ef8"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L405ef8"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L405f48"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L405ec9"))),
  (Kraken.Directive.label "L405f18"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 3))),
  (Kraken.Directive.label "L405f20"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 })))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W8) (Operation.setcc (CondCode.z) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W8)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (@Operation.movzx (Width.W32) (Width.W8) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W8)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L405f20"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6))),
  (Kraken.Directive.label "L405f48"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L405ec0"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L405ec0") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.label "L405f55"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 4)))]

namespace Orb

open Hex.GraphIso.Nauty.Orbit (Descending)
open NautyVerified.Spec (chaseList join compress)

/-! ## The model -/

/-- The root reached by `orbjoin`'s chase loops from `j`. -/
def root (o : Array Nat) (n j : Nat) : Nat := chaseList o (List.range n) j

theorem root_spec {o : Array Nat} {n j : Nat} (hd : Descending o n) (hj : j < n) :
    o[root o n j]! = root o n j ∧ root o n j < n :=
  let h := NautyVerified.Spec.chaseList_root hd (List.range n) j hj (by simpa using hj)
  ⟨h.1, h.2.1⟩

theorem root_fix {o : Array Nat} {n j : Nat} (hd : Descending o n) (hj : j < n)
    (hr : o[j]! = j) : root o n j = j := by
  have h := (NautyVerified.Spec.chaseList_root hd (List.range n) j hj (by simpa using hj)).2.2
    (0 :: List.range n) (by simp; omega)
  rw [root, ← h]
  simp [chaseList, hr]

theorem root_step {o : Array Nat} {n j : Nat} (hd : Descending o n) (hj : j < n)
    (hr : o[j]! ≠ j) : root o n j = root o n o[j]! := by
  have h := (NautyVerified.Spec.chaseList_root hd (List.range n) j hj (by simpa using hj)).2.2
    (0 :: List.range n) (by simp; omega)
  rw [root, ← h]
  simp [chaseList, hr, root]

theorem setWidth64_ofNat32 {x : Nat} (h : x < 2^32) :
    (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- The low byte after `setcc` into a byte register. -/
theorem setWidth8_replaceLow (x : BitVec 64) (y : BitVec 8) :
    (x.replaceLow y).setWidth 8 = y := by
  unfold BitVec.replaceLow
  rw [BitVec.setWidth_setWidth_of_le _ (by omega)]
  exact BitVec.setWidth_append_eq_right

theorem ofNat32_inj {a b : Nat} (ha : a < 2^31) (hb : b < 2^31) :
    (BitVec.ofNat 32 a = BitVec.ofNat 32 b) = (a = b) := by
  apply propext; constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; rw [h]

theorem ofNat64_inj {a b : Nat} (ha : a < 2^63) (hb : b < 2^63) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = (a = b) := by
  apply propext; constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; rw [h]

theorem ofNat64_toNat (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofInt64_zero : BitVec.ofInt 64 0 = 0#64 := rfl

theorem join_self {mp O : Array Nat} {n i : Nat} (h : mp[i]! = i) : join mp n O i = O := by
  simp [join, h]

theorem join_lt {mp O : Array Nat} {n i : Nat} (h : mp[i]! ≠ i)
    (hab : root O n O[i]! < root O n O[mp[i]!]!) :
    join mp n O i = O.set! (root O n O[mp[i]!]!) (root O n O[i]!) := by
  simp only [root] at hab ⊢
  simp [join, h, hab]

theorem join_gt {mp O : Array Nat} {n i : Nat} (h : mp[i]! ≠ i)
    (hab : root O n O[mp[i]!]! < root O n O[i]!) :
    join mp n O i = O.set! (root O n O[i]!) (root O n O[mp[i]!]!) := by
  simp only [root] at hab ⊢
  simp [join, h, hab, Nat.not_lt.2 (Nat.le_of_lt hab)]

theorem join_eq {mp O : Array Nat} {n i : Nat} (h : mp[i]! ≠ i)
    (hab : root O n O[i]! = root O n O[mp[i]!]!) : join mp n O i = O := by
  simp only [root] at hab ⊢
  simp [join, h, hab]

theorem foldl_range_succ {β : Type} (f : β → Nat → β) (b : β) (i : Nat) :
    (List.range (i + 1)).foldl f b = f ((List.range i).foldl f b) i := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem arrInt_set {o : Array Nat} {i : Nat} (hi : i < o.size) (v : Nat) :
    arrInt (o.set! i v) = upd (arrInt o) i v := by
  funext j
  unfold arrInt upd
  by_cases h : j = i
  · subst h; simp [hi]
  · simp only [h, ite_false]; rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]

/-! ## Memory and final state -/

/-- The memory during `orbjoin`: the return address, the (empty) stack reservation, the forest
`o` at `po` and the permutation `mp` at `pm`. -/
def OMem (t : MachineData) (ra : Int64) (po pm : BitVec 64) (mp : Array Nat) (n : Nat)
    (R : Mem 64 → Prop) (o : Array Nat) (m : Mem 64) : Prop :=
  m =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆
    (CellsAt 4 po (arrInt o) n ⋆ (CellsAt 4 pm (arrInt mp) n ⋆ R)))

/-- The registers `orbjoin` must keep. -/
abbrev OFrame (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.df = false ∧ SavedRegs t s

/-- The final state: returned to `ra` under the SysV convention with the forest `res.1` in memory
and `eax = res.2`. -/
def ODone (t : MachineData) (ra : Int64) (po pm : BitVec 64) (mp : Array Nat) (n : Nat)
    (R : Mem 64 → Prop) (res : Array Nat × Nat) (st : MachineState) : Prop :=
  st.pc = ra ∧
  SysV.Ret 0 (CellsAt 4 po (arrInt res.1) n ⋆ CellsAt 4 pm (arrInt mp) n ⋆ R) ra t st.data ∧
  st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 res.2

section Mem
variable {t : MachineData} {ra : Int64} {po pm : BitVec 64} {mp : Array Nat} {n : Nat}
  {R : Mem 64 → Prop} {o : Array Nat} {m : Mem 64}

theorem OMem.loadO (h : OMem t ra po pm mp n R o m) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt o i)).At (cellAddr 4 po i)) ⋆ F :=
  CellsAt.load₃ h hi

theorem OMem.loadM (h : OMem t ra po pm mp n R o m) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt mp i)).At (cellAddr 4 pm i)) ⋆ F := by
  unfold OMem at h
  rw [sep_comm_l (CellsAt 4 po (arrInt o) n)] at h
  exact CellsAt.load₃ h hi

theorem OMem.store (h : OMem t ra po pm mp n R o m) {i : Nat} (hi : i < n) (hsz : o.size = n)
    (v : Nat) : OMem t ra po pm mp n R (o.set! i v) (m.storeInt (cellAddr 4 po i) 4 v) := by
  unfold OMem at h ⊢
  rw [sep_comm_l (Reserve 0 _), sep_comm_l (RetCell ra _)] at h
  have := CellsAt.store h hi v
  rw [arrInt_set (hsz ▸ hi), sep_comm_l (Reserve 0 _), sep_comm_l (RetCell ra _)]
  exact this

end Mem

section Blocks
variable [WellFormedLayout orbjoinProg]
variable {t : MachineData} {ra : Int64} {po pm : BitVec 64} {mp : Array Nat} {n : Nat}
  {R : Mem 64 → Prop}

/-- `mov %r8d, %eax; ret` (directive 55). -/
theorem ret_spec (o : Array Nat) (c : Nat) (s : MachineData) (hf : OFrame t s)
    (hm : OMem t ra po pm mp n R o s.dmem)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 c) :
    Eventually (step1 orbjoinProg.toExecutable) (ODone t ra po pm mp n R (o, c))
      ⟨s, orbjoinProg.toExecutable.addrOf 55⟩ := by
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  have hm' := hm
  unfold OMem at hm'
  rw [← hrsp] at hm'
  sym => kstep 2; tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, hsaved, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) [hrsp]
  · unfold OMem at hm; rw [← sep_assoc (CellsAt 4 po _ n)] at hm
    exact Owned.intro hm (Int.toBytes_length _ _)
  · simp [ofNat32_toNat, hr8]

/-- The second loop `L405ed0` (`for (i = 0; i < n; ++i) orbits[i] = orbits[orbits[i]]`, counting
the roots in `r8d`), at `i` with `rax = i`. -/
theorem compress_spec {J : Array Nat} (hJ : Descending J n) (hn : n < 2^31) :
    ∀ (d i : Nat) (s : MachineData), n - i = d → i < n → OFrame t s →
      s.regs.rcx.toBitVec = po → s.regs.r10.toBitVec = BitVec.ofNat 64 n →
      s.regs.rax.toBitVec = BitVec.ofNat 64 i →
      s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 ((List.range i).foldl compress (J, 0)).2 →
      OMem t ra po pm mp n R ((List.range i).foldl compress (J, 0)).1 s.dmem →
      Eventually (step1 orbjoinProg.toExecutable)
        (ODone t ra po pm mp n R ((List.range n).foldl compress (J, 0)))
        ⟨s, orbjoinProg.toExecutable.addrOf 44⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro i s hd hi hf hrcx hr10 hrax hr8 hm
  have hdi := NautyVerified.Spec.compresses_desc hJ i (by omega)
  generalize hst : (List.range i).foldl compress (J, 0) = st at hdi hr8 hm
  obtain ⟨o, c⟩ := st
  simp only at hdi hr8 hm
  obtain ⟨hdo, hc⟩ := hdi
  have hoi := hdo.2 i hi
  obtain ⟨F, hF⟩ := hm.loadO hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size, hrcx, hrax]
    rw [addr_4 _ i (by omega)]; exact hF
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hin : o[i]! < n := by omega
  have hooi := hdo.2 _ hin
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast,
    signExtend_ofNat32' (show o[i]! < 2^31 by omega)]
  obtain ⟨F2, hF2⟩ := hm.loadO hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size, hrcx]
    rw [Nat.mod_eq_of_lt (show o[i]! < 18446744073709551616 by omega), addr_4 _ _ (by omega)]; exact hF2
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 o[o[i]!]! - BitVec.ofNat 32 i := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax,
      setWidth_setWidth32]
    rw [setWidth32_ofNat]
  have hzf : st.zf = (v == BitVec.zero 32) := rfl
  clear_value st v; subst hv
  rw [cond_z32] at hzf
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size, hrcx, hrax]
    rw [addr_4 _ i (by omega)]; exact hF
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hm2 : Mem.storeInt _ _ _ _ = m2
  simp (config := { zetaDelta := true }) [hrcx, hrax,
    setWidth64_ofNat32 (show o[o[i]!]! < 2^32 by omega)] at hm2
  rw [addr_4 _ i (by omega), Nat.mod_eq_of_lt (show o[o[i]!]! < 18446744073709551616 by omega),
    toInt_ofNat32 (show o[o[i]!]! < 2^31 by omega)] at hm2
  have hm2' := hm.store hi hdo.1 o[o[i]!]!
  rw [hm2] at hm2'
  clear hm2
  simp only [ofNat32_inj (show o[o[i]!]! < 2^31 by omega) (show i < 2^31 by omega)] at hzf
  have hst' : (List.range (i + 1)).foldl compress (J, 0) =
      (o.set! i o[o[i]!]!, if o[o[i]!]! = i then c + 1 else c) := by
    rw [foldl_range_succ, hst]
    dsimp only [compress]
    rw [Array.getElem!_set!_self _ _ _ (hdo.1 ▸ hi)]
    simp
  sym => kstep 4; tactic =>
  rename_i vr _ v8 _
  have hvr : vr = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax,
      ]
    rw [one_add_ofNat64]
  have hv8 : v8 = BitVec.ofNat 32 (if o[o[i]!]! = i then c + 1 else c) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      BitVec.ofNat_toNat, hr8, hzf]
    rw [setWidth8_replaceLow]
    by_cases h : o[o[i]!]! = i <;> simp [h] <;> (apply BitVec.eq_of_toNat_eq; simp; omega)
  clear_value vr v8; subst hvr hv8
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 n - BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr10]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [cond_z64, ofNat64_inj (show n < 2^63 by omega) (show i + 1 < 2^63 by omega)]
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases hend : n = i + 1
  · simp only [decide_eq_true hend, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [← hend] at hst'
    rw [hst']
    refine ret_spec _ _ _ ⟨hrsp, hdf, hsaved⟩ hm2' ?_
    simp
  · simp only [decide_eq_false hend, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ih (n - (i + 1)) (by omega) (i + 1) _ rfl (by omega) ⟨hrsp, hdf, hsaved⟩ hrcx hr10 rfl
      ?_ ?_
    · rw [hst']; simp
    · rw [hst']; exact hm2'

/-- The continuation of the first chase loop (a definition, so that `kstep` leaves it alone). -/
def Exit1 (t : MachineData) (po : BitVec 64) (m : Mem 64) (e : Nat) (P : MachineState → Prop)
    (r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  ∀ s', OFrame t s' → s'.dmem = m → s'.regs.rcx.toBitVec = po →
    (s'.regs.rsi, s'.regs.r8, s'.regs.r9, s'.regs.r10, s'.regs.r11) = r →
    s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 e →
    s'.regs.rdi.toBitVec = cellAddr 4 po e →
    Eventually (step1 orbjoinProg.toExecutable) P ⟨s', orbjoinProg.toExecutable.addrOf 25⟩

/-- The first chase loop `L405e90` (`for (j1 = orbits[i]; orbits[j1] != j1; ) j1 = orbits[j1]`)
at `j` with `eax = j`: it leaves the root `e` in `edx` and its address in `rdi`. -/
theorem chase1_spec {o : Array Nat} (hd : Descending o n) (hn : n < 2^31) {m : Mem 64}
    (hmem : OMem t ra po pm mp n R o m) {e : Nat} {P : MachineState → Prop}
    (r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (hk : Exit1 t po m e P r) :
    ∀ (j : Nat) (s : MachineData), j < n → root o n j = e → OFrame t s → s.dmem = m →
      s.regs.rcx.toBitVec = po →
      (s.regs.rsi, s.regs.r8, s.regs.r9, s.regs.r10, s.regs.r11) = r →
      s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 j →
      Eventually (step1 orbjoinProg.toExecutable) P ⟨s, orbjoinProg.toExecutable.addrOf 18⟩ := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro s hj hre hf hdm hrcx hr hrax
  have hoj := hd.2 j hj
  obtain ⟨F, hF⟩ := hmem.loadO hj
  sym => kstep 3; tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, ofNat32_toNat, ofNat64_toNat, hrax, hrcx,
      signExtend_ofNat32' (show j < 2^31 by omega), BitVec.setWidth_eq, BitVec.ofInt_toInt,
      Int64.toInt_zero, ofInt64_zero, BitVec.add_zero, BitVec.ofNat_toNat]
    rw [idx_addrK 4 j (by omega), hdm]
    exact hF
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 o[j]! - BitVec.ofNat 32 j := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      setWidth_setWidth32, ofNat32_toNat, hrax]
    done
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [cond_z32, ofNat32_inj (show o[j]! < 2^31 by omega) (show j < 2^31 by omega)]
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases hroot : o[j]! = j
  · simp only [decide_eq_true hroot, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [root_fix hd hj hroot] at hre
    subst hre
    refine hk _ ⟨hrsp, hdf, hsaved⟩ hdm hrcx hr ?_ ?_
    · simp [ofNat32_toNat, hrax]
    · simp only [ofNat32_toNat, hrax, hrcx,
        signExtend_ofNat32' (show j < 2^31 by omega), BitVec.setWidth_eq,
        Int64.toInt_zero, ofInt64_zero, BitVec.add_zero, BitVec.ofNat_toNat]
      rw [idx_addrK 4 j (by omega)]; rfl
  · simp only [decide_eq_false hroot, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ih o[j]! (by omega) _ (by omega) ((root_step hd hj hroot).symm.trans hre)
      ⟨hrsp, hdf, hsaved⟩ hdm hrcx hr ?_
    simp

/-- The continuation of the second chase loop. -/
def Exit2 (t : MachineData) (po : BitVec 64) (m : Mem 64) (e : Nat) (P : MachineState → Prop)
    (r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) : Prop :=
  ∀ s', OFrame t s' → s'.dmem = m → s'.regs.rcx.toBitVec = po →
    (s'.regs.rdx, s'.regs.rdi, s'.regs.r9, s'.regs.r10, s'.regs.r11) = r →
    s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 e →
    s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 e →
    s'.regs.rsi.toBitVec = cellAddr 4 po e →
    Eventually (step1 orbjoinProg.toExecutable) P ⟨s', orbjoinProg.toExecutable.addrOf 34⟩

/-- The second chase loop `L405ea8` (`for (j2 = orbits[map[i]]; orbits[j2] != j2; ) j2 = …`)
at `j` with `eax = j`: it leaves the root `e` in `eax` and `r8d` and its address in `rsi`. -/
theorem chase2_spec {o : Array Nat} (hd : Descending o n) (hn : n < 2^31) {m : Mem 64}
    (hmem : OMem t ra po pm mp n R o m) {e : Nat} {P : MachineState → Prop}
    (r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (hk : Exit2 t po m e P r) :
    ∀ (j : Nat) (s : MachineData), j < n → root o n j = e → OFrame t s → s.dmem = m →
      s.regs.rcx.toBitVec = po →
      (s.regs.rdx, s.regs.rdi, s.regs.r9, s.regs.r10, s.regs.r11) = r →
      s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 j →
      Eventually (step1 orbjoinProg.toExecutable) P ⟨s, orbjoinProg.toExecutable.addrOf 27⟩ := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro s hj hre hf hdm hrcx hr hrax
  have hoj := hd.2 j hj
  obtain ⟨F, hF⟩ := hmem.loadO hj
  sym => kstep 3; tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, ofNat32_toNat, ofNat64_toNat, hrax, hrcx,
      signExtend_ofNat32' (show j < 2^31 by omega), BitVec.setWidth_eq, BitVec.ofInt_toInt,
      Int64.toInt_zero, ofInt64_zero, BitVec.add_zero, BitVec.ofNat_toNat]
    rw [idx_addrK 4 j (by omega), hdm]
    exact hF
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 o[j]! - BitVec.ofNat 32 j := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      setWidth_setWidth32, ofNat32_toNat, hrax]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [cond_z32, ofNat32_inj (show o[j]! < 2^31 by omega) (show j < 2^31 by omega)]
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases hroot : o[j]! = j
  · simp only [decide_eq_true hroot, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [root_fix hd hj hroot] at hre
    subst hre
    refine hk _ ⟨hrsp, hdf, hsaved⟩ hdm hrcx hr ?_ ?_ ?_
    · simp [ofNat32_toNat, hrax]
    · simp [hroot]
    · simp only [ofNat32_toNat, hrax, hrcx,
        signExtend_ofNat32' (show j < 2^31 by omega), BitVec.setWidth_eq,
        Int64.toInt_zero, ofInt64_zero, BitVec.add_zero, BitVec.ofNat_toNat]
      rw [idx_addrK 4 j (by omega)]; rfl
  · simp only [decide_eq_false hroot, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ih o[j]! (by omega) _ (by omega) ((root_step hd hj hroot).symm.trans hre)
      ⟨hrsp, hdf, hsaved⟩ hdm hrcx hr ?_
    simp

/-- `L405ec8: xor %eax, %eax; xor %r8d, %r8d`, then the second loop. -/
theorem compress0_spec {J : Array Nat} (hJ : Descending J n) (hn : n < 2^31) (hn0 : 0 < n)
    (s : MachineData) (hf : OFrame t s) (hrcx : s.regs.rcx.toBitVec = po)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 n) (hm : OMem t ra po pm mp n R J s.dmem) :
    Eventually (step1 orbjoinProg.toExecutable)
      (ODone t ra po pm mp n R ((List.range n).foldl compress (J, 0)))
      ⟨s, orbjoinProg.toExecutable.addrOf 40⟩ := by
  sym => kstep 3; tactic =>
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  refine compress_spec hJ hn n 0 _ (by omega) hn0 ⟨hrsp, hdf, hsaved⟩ hrcx hr10 ?_ ?_ hm
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })

/-- A continuation at directive `k` (a definition, so that `kstep` leaves it alone). -/
def Cont (k : Nat) (P : MachineState → Prop) (Q : MachineData → Prop) : Prop :=
  ∀ s, Q s → Eventually (step1 orbjoinProg.toExecutable) P ⟨s, orbjoinProg.toExecutable.addrOf k⟩

/-- The registers and memory of the first loop at `i` with `r9 = k`. -/
def JState (t : MachineData) (ra : Int64) (po pm : BitVec 64) (mp : Array Nat) (n : Nat)
    (R : Mem 64 → Prop) (J : Array Nat) (k : Nat) (s : MachineData) : Prop :=
  OFrame t s ∧ s.regs.rcx.toBitVec = po ∧ s.regs.r11.toBitVec = pm ∧
    s.regs.r9.toBitVec = BitVec.ofNat 64 k ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 n ∧
    OMem t ra po pm mp n R J s.dmem

/-- After both chase loops (`cmp %eax, %edx` with the roots `ja` in `edx`, `jb` in `eax`): link
the larger root to the smaller one. -/
theorem tail_spec {O : Array Nat} (hdO : Descending O n) (hn : n < 2^31) {i : Nat} (hi : i < n)
    (hfix : mp[i]! ≠ i) {P : MachineState → Prop}
    (adv : Cont 8 P (JState t ra po pm mp n R (join mp n O i) i))
    (next : Cont 12 P (fun s => JState t ra po pm mp n R (join mp n O i) (i + 1) s ∧ i + 1 < n))
    (fin : Cont 40 P (fun s => JState t ra po pm mp n R (join mp n O i) (i + 1) s ∧ i + 1 = n))
    (s : MachineData) (hf : OFrame t s) (hm : OMem t ra po pm mp n R O s.dmem)
    (hrcx : s.regs.rcx.toBitVec = po) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 i)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 n) (hr11 : s.regs.r11.toBitVec = pm)
    {ja jb : Nat} (hra : root O n O[i]! = ja) (hrb : root O n O[mp[i]!]! = jb)
    (hja : ja < n) (hjb : jb < n)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 ja)
    (hrdi : s.regs.rdi.toBitVec = cellAddr 4 po ja)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 jb)
    (hrsi : s.regs.rsi.toBitVec = cellAddr 4 po jb) :
    Eventually (step1 orbjoinProg.toExecutable) P ⟨s, orbjoinProg.toExecutable.addrOf 34⟩ := by
  have hsz := hdO.1
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 ja - BitVec.ofNat 32 jb := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx, hrax]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [ofNat32_toNat, hrdx, hrax]
  simp only [cond_ge32]
  simp only [toInt_ofNat32 (show ja < 2^31 by omega), toInt_ofNat32 (show jb < 2^31 by omega),
    Int.ofNat_le]
  by_cases hge : jb ≤ ja
  · simp only [decide_eq_true hge, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 1; tactic =>
    simp only [ofNat32_toNat, hrdx, hrax]
    simp only [cond_le32]
    simp only [toInt_ofNat32 (show ja < 2^31 by omega), toInt_ofNat32 (show jb < 2^31 by omega),
      Int.ofNat_le]
    by_cases hle : ja ≤ jb
    · simp only [decide_eq_true hle, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine adv _ ⟨⟨hrsp, hdf, hsaved⟩, hrcx, hr11, hr9, hr10, ?_⟩
      rw [join_eq hfix (by omega)]; exact hm
    · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨F3, hF3⟩ := hm.loadO hja
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp (config := { zetaDelta := true }) [hrdi]
        exact hF3
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      generalize hm3 : Mem.storeInt _ _ _ _ = m3
      simp (config := { zetaDelta := true }) [hrdi] at hm3
      rw [ofNat32_toNat, hrax, toInt_ofNat32 (show jb < 2^31 by omega)] at hm3
      have hm3' := hm.store hja hsz jb
      rw [hm3] at hm3'
      sym => kstep 1; tactic =>
      refine adv _ ⟨⟨hrsp, hdf, hsaved⟩, hrcx, hr11, hr9, hr10, ?_⟩
      rw [join_gt hfix (by omega), hra, hrb]; exact hm3'
  · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v1 _
    have hv1 : v1 = BitVec.ofNat 64 (i + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr9]
      rw [one_add_ofNat64]
    clear_value v1; subst hv1
    obtain ⟨F3, hF3⟩ := hm.loadO hjb
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true }) [hrsi]
      exact hF3
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hm3 : Mem.storeInt _ _ _ _ = m3
    simp (config := { zetaDelta := true }) [hrsi] at hm3
    rw [ofNat32_toNat, hrdx, toInt_ofNat32 (show ja < 2^31 by omega)] at hm3
    have hm3' := hm.store hjb hsz ja
    rw [hm3] at hm3'
    have hj : join mp n O i = O.set! jb ja := by rw [join_lt hfix (by omega), hra, hrb]
    rw [← hj] at hm3'
    sym => kstep 1; tactic =>
    rename_i v2 _
    have hv2 : v2 = BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 n := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr10]
    clear_value v2; subst hv2
    sym => kstep 1; tactic =>
    simp only [cond_z64, ofNat64_inj (show i + 1 < 2^63 by omega) (show n < 2^63 by omega)]
    by_cases hend : i + 1 = n
    · simp only [decide_eq_true hend, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact fin _ ⟨⟨⟨hrsp, hdf, hsaved⟩, hrcx, hr11, rfl, hr10, hm3'⟩, hend⟩
    · simp only [decide_eq_false hend, Bool.not_false, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact next _ ⟨⟨⟨hrsp, hdf, hsaved⟩, hrcx, hr11, rfl, hr10, hm3'⟩, by omega⟩

/-- The first loop `L405e79` (`for (i = 0; i < n; ++i) if (map[i] != i) { … }`), at `i` with
`r9 = i`. -/
theorem join_spec {o : Array Nat} (hd : Descending o n) (hn : n < 2^31)
    (hmp : ∀ i < n, mp[i]! < n) :
    ∀ (d i : Nat) (s : MachineData), n - i = d → i < n → OFrame t s →
      s.regs.rcx.toBitVec = po → s.regs.r11.toBitVec = pm →
      s.regs.r9.toBitVec = BitVec.ofNat 64 i → s.regs.r10.toBitVec = BitVec.ofNat 64 n →
      OMem t ra po pm mp n R ((List.range i).foldl (join mp n) o) s.dmem →
      Eventually (step1 orbjoinProg.toExecutable)
        (ODone t ra po pm mp n R (Hex.GraphIso.Nauty.orbjoin o mp n))
        ⟨s, orbjoinProg.toExecutable.addrOf 12⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro i s hd' hi hf hrcx hr11 hr9 hr10 hm
  have hdO := NautyVerified.Spec.joins_desc hd hmp i (by omega)
  have hJ := NautyVerified.Spec.joins_desc hd hmp n (Nat.le_refl _)
  have hsucc := foldl_range_succ (join mp n) o i
  generalize (List.range i).foldl (join mp n) o = O at hdO hm hsucc
  have next : Cont 12 (ODone t ra po pm mp n R (Hex.GraphIso.Nauty.orbjoin o mp n))
      (fun s => JState t ra po pm mp n R (join mp n O i) (i + 1) s ∧ i + 1 < n) := by
    rintro s' ⟨⟨hf', hrcx', hr11', hr9', hr10', hm'⟩, hlt⟩
    rw [← hsucc] at hm'
    exact ih _ (by omega) (i + 1) s' rfl hlt hf' hrcx' hr11' hr9' hr10' hm'
  have fin : Cont 40 (ODone t ra po pm mp n R (Hex.GraphIso.Nauty.orbjoin o mp n))
      (fun s => JState t ra po pm mp n R (join mp n O i) (i + 1) s ∧ i + 1 = n) := by
    rintro s' ⟨⟨hf', hrcx', -, -, hr10', hm'⟩, heq⟩
    rw [← hsucc, heq] at hm'
    rw [NautyVerified.Spec.orbjoin_eq]
    exact compress0_spec hJ hn (by omega) _ hf' hrcx' hr10' hm'
  clear ih
  have adv : Cont 8 (ODone t ra po pm mp n R (Hex.GraphIso.Nauty.orbjoin o mp n))
      (JState t ra po pm mp n R (join mp n O i) i) := by
    rintro s' ⟨hf', hrcx', hr11', hr9', hr10', hm'⟩
    sym => kstep 2; tactic =>
    rename_i v1 _ v2 _
    have hv1 : v1 = BitVec.ofNat 64 (i + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr9']
      rw [one_add_ofNat64]
    clear_value v1; subst hv1
    have hv2 : v2 = BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 n := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr10']
    clear_value v2; subst hv2
    sym => kstep 1; tactic =>
    simp only [cond_z64, ofNat64_inj (show i + 1 < 2^63 by omega) (show n < 2^63 by omega)]
    obtain ⟨hrsp, hdf, hsaved⟩ := hf'
    by_cases hend : i + 1 = n
    · simp only [decide_eq_true hend, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact fin _ ⟨⟨⟨hrsp, hdf, hsaved⟩, hrcx', hr11', rfl, hr10', hm'⟩, hend⟩
    · simp only [decide_eq_false hend, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact next _ ⟨⟨⟨hrsp, hdf, hsaved⟩, hrcx', hr11', rfl, hr10', hm'⟩, by omega⟩
  have hmi := hmp i hi
  obtain ⟨F, hF⟩ := hm.loadM hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size, hr11, hr9]
    rw [addr_4 _ i (by omega)]; exact hF
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast,
    signExtend_ofNat32' (show mp[i]! < 2^31 by omega)]
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 mp[i]! - BitVec.ofNat 32 i := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr9,
      setWidth32_ofNat]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [cond_z32, ofNat32_inj (show mp[i]! < 2^31 by omega) (show i < 2^31 by omega)]
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases hfix : mp[i]! = i
  · simp only [decide_eq_true hfix, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine adv _ ⟨⟨hrsp, hdf, hsaved⟩, hrcx, hr11, hr9, hr10, ?_⟩
    rw [join_self hfix]; exact hm
  · simp only [decide_eq_false hfix, Bool.false_eq_true, ↓reduceIte]
    have hoi := hdO.2 i hi
    obtain ⟨F1, hF1⟩ := hm.loadO hi
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true }) [address_size, hrcx, hr9]
      rw [addr_4 _ i (by omega)]; exact hF1
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
    sym => kstep 1; tactic =>
    have hoi' : O[i]! < n := by omega
    have hmo := hdO.2 _ hmi
    have ha := root_spec hdO hoi'
    have hb := root_spec hdO (show O[mp[i]!]! < n by omega)
    refine chase1_spec hdO hn hm _ ?_ O[i]! _ hoi' rfl ⟨hrsp, hdf, hsaved⟩ rfl hrcx rfl (by simp)
    intro s1 hf1 hdm1 hrcx1 hr1 hrdx1 hrdi1
    simp only [Prod.mk.injEq] at hr1
    obtain ⟨hrsi1, hr81, hr91, hr101, hr111⟩ := hr1
    have hrsi1' : s1.regs.rsi.toBitVec = BitVec.ofNat 64 mp[i]! := by rw [hrsi1]
    obtain ⟨F2, hF2⟩ := hm.loadO hmi
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp (config := { zetaDelta := true }) [address_size, hrcx1, hrsi1']
      rw [addr_4 _ _ (by omega), hdm1]; exact hF2
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
    sym => kstep 1; tactic =>
    obtain ⟨hrsp1, hdf1, hsaved1⟩ := hf1
    refine chase2_spec hdO hn hm _ ?_ O[mp[i]!]! _ (by omega) rfl ⟨hrsp1, hdf1, hsaved1⟩ hdm1
      hrcx1 rfl (by simp)
    intro s2 hf2 hdm2 hrcx2 hr2 hr82 hrax2 hrsi2
    simp only [Prod.mk.injEq] at hr2
    obtain ⟨hrdx2, hrdi2, hr92, hr102, hr112⟩ := hr2
    rw [← hrdx2] at hrdx1
    rw [← hrdi2] at hrdi1
    refine tail_spec hdO hn hi hfix adv next fin s2 hf2 (hdm2 ▸ hm) hrcx2
      (by rw [hr92, hr91]; exact hr9) (by rw [hr102, hr101]; exact hr10)
      (by rw [hr112, hr111]; exact hr11) rfl rfl ha.2 hb.2 hrdx1 hrdi1 hrax2 hrsi2

/-- `L405f05: xor %r8d, %r8d; mov %r8d, %eax; ret` (`n = 0`). -/
theorem empty_spec (o : Array Nat) (s : MachineData) (hf : OFrame t s)
    (hm : OMem t ra po pm mp n R o s.dmem) :
    Eventually (step1 orbjoinProg.toExecutable) (ODone t ra po pm mp n R (o, 0))
      ⟨s, orbjoinProg.toExecutable.addrOf 62⟩ := by
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  have hm' := hm
  unfold OMem at hm'
  rw [← hrsp] at hm'
  sym => kstep 3; tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, hsaved, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) [hrsp]
  · unfold OMem at hm; rw [← sep_assoc (CellsAt 4 po _ n)] at hm
    exact Owned.intro hm (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true })

/-- `orbjoin` from its entry. -/
theorem entry_spec {o : Array Nat} (hd : Descending o n) (hn : n < 2^31)
    (hmp : ∀ i < n, mp[i]! < n) (s : MachineData) (hf : OFrame t s)
    (hrdi : s.regs.rdi.toBitVec = po) (hrsi : s.regs.rsi.toBitVec = pm)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hm : OMem t ra po pm mp n R o s.dmem) :
    Eventually (step1 orbjoinProg.toExecutable)
      (ODone t ra po pm mp n R (Hex.GraphIso.Nauty.orbjoin o mp n))
      ⟨s, orbjoinProg.toExecutable.addrOf 0⟩ := by
  sym => kstep 3; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx,
      BitVec.and_self]
  clear_value vt; subst hvt
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hc : ((st.sf != st.of) || st.zf) = decide (n = 0) := by
    rw [← hst]
    simp only [msb_ofNat32 hn, zero_iff32, toInt_ofNat32 hn]
    simp
  sym => kstep 1; tactic =>
  simp only [hc]
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases h0 : n = 0
  · simp only [decide_eq_true h0, ↓reduceIte]
    sym => kstep 0; tactic =>
    subst h0
    rw [show Hex.GraphIso.Nauty.orbjoin o mp 0 = (o, 0) by
      rw [NautyVerified.Spec.orbjoin_eq]; rfl]
    exact empty_spec o _ ⟨hrsp, hdf, hsaved⟩ hm
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 3; tactic =>
    refine join_spec hd hn hmp n 0 _ (by omega) (by omega) ⟨hrsp, hdf, hsaved⟩ (by simpa using hrdi)
      (by simpa using hrsi) ?_ ?_ hm
    · simp (config := { zetaDelta := true })
    · simp only [ofNat32_toNat, hrdx]
      exact signExtend_ofNat32' hn

end Blocks

end Orb

open Hex.GraphIso.Nauty.Orbit (Descending)

/-- `orbjoin`'s contract, under any layout: called with the forest `o` at `po` and the
permutation `mp` at `pm` (both `n` `int`s), it returns with the forest `(orbjoin o mp n).1` at `po`,
`mp` unchanged, and `eax = (orbjoin o mp n).2`. -/
theorem orbjoin_spec [WellFormedLayout orbjoinProg] (o mp : Array Nat) (n : Nat)
    (po pm : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (CellsAt 4 po (arrInt o) n ⋆ CellsAt 4 pm (arrInt mp) n ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = po) (hrsi : t.regs.rsi.toBitVec = pm)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn : n < 2^31)
    (hmp : ∀ i < n, mp[i]! < n) (hd : Descending o n) :
    Eventually (step1 orbjoinProg.toExecutable)
      (fun st => st.pc = ra ∧
        SysV.Ret 0 (CellsAt 4 po (arrInt (Hex.GraphIso.Nauty.orbjoin o mp n).1) n ⋆
          CellsAt 4 pm (arrInt mp) n ⋆ R) ra t st.data ∧
        st.data.regs.rax.toBitVec.setWidth 32 =
          BitVec.ofNat 32 (Hex.GraphIso.Nauty.orbjoin o mp n).2)
      ⟨t, orbjoinProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  rw [sep_assoc (CellsAt 4 po _ n)] at hm
  exact Orb.entry_spec hd hn hmp t ⟨rfl, hdf, by simp [SavedRegs]⟩ hrdi hrsi hrdx hm

/-- The decoded `orbjoin` is the sparse ELF's chunk 31. -/
theorem chunk031_eq : chunk031 = orbjoinProg := by decide

/-- `orbjoin_spec` for any program equal to `orbjoinProg`, under any layout. -/
theorem orbjoin_spec_of_eq : ∀ (q : Program), q = orbjoinProg → ∀ [WellFormedLayout q]
    (o mp : Array Nat) (n : Nat) (po pm : BitVec 64) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData),
    SysV.Call 0 (CellsAt 4 po (arrInt o) n ⋆ CellsAt 4 pm (arrInt mp) n ⋆ R) ra t →
    t.regs.rdi.toBitVec = po → t.regs.rsi.toBitVec = pm →
    t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n → n < 2^31 →
    (∀ i < n, mp[i]! < n) → Descending o n →
    Eventually (step1 q.toExecutable)
      (fun st => st.pc = ra ∧
        SysV.Ret 0 (CellsAt 4 po (arrInt (Hex.GraphIso.Nauty.orbjoin o mp n).1) n ⋆
          CellsAt 4 pm (arrInt mp) n ⋆ R) ra t st.data ∧
        st.data.regs.rax.toBitVec.setWidth 32 =
          BitVec.ofNat 32 (Hex.GraphIso.Nauty.orbjoin o mp n).2)
      ⟨t, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  intro _ o mp n po pm R ra t h1 h2 h3 h4 h5 h6 h7
  exact orbjoin_spec o mp n po pm R ra t h1 h2 h3 h4 h5 h6 h7

/-- `orbjoin_spec` for the sparse image's own `orbjoin` chunk, under any layout. -/
theorem chunk031_spec : ∀ [WellFormedLayout chunk031] (o mp : Array Nat) (n : Nat)
    (po pm : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    SysV.Call 0 (CellsAt 4 po (arrInt o) n ⋆ CellsAt 4 pm (arrInt mp) n ⋆ R) ra t →
    t.regs.rdi.toBitVec = po → t.regs.rsi.toBitVec = pm →
    t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n → n < 2^31 →
    (∀ i < n, mp[i]! < n) → Descending o n →
    Eventually (step1 chunk031.toExecutable)
      (fun st => st.pc = ra ∧
        SysV.Ret 0 (CellsAt 4 po (arrInt (Hex.GraphIso.Nauty.orbjoin o mp n).1) n ⋆
          CellsAt 4 pm (arrInt mp) n ⋆ R) ra t st.data ∧
        st.data.regs.rax.toBitVec.setWidth 32 =
          BitVec.ofNat 32 (Hex.GraphIso.Nauty.orbjoin o mp n).2)
      ⟨t, chunk031.toExecutable.addrOf 0⟩ :=
  orbjoin_spec_of_eq chunk031 chunk031_eq

/-- `orbjoin`'s entry in the sparse image. -/
noncomputable def sparseOrbjoin : Int64 := sparseProg.toExecutable.addrOf 5291

/-- `orbjoin` in the sparse image. It makes no system call and leaves the operating system
alone. -/
theorem sparse_orbjoin_spec (o mp : Array Nat) (n : Nat) (po pm : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseOrbjoin ra
      (fun _ t => SysV.Call 0 (CellsAt 4 po (arrInt o) n ⋆ CellsAt 4 pm (arrInt mp) n ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = po ∧ t.regs.rsi.toBitVec = pm ∧
        t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧ n < 2^31 ∧
        (∀ i < n, mp[i]! < n) ∧ Descending o n)
      (fun os t os' s => os' = os ∧
        SysV.Ret 0 (CellsAt 4 po (arrInt (Hex.GraphIso.Nauty.orbjoin o mp n).1) n ⋆
          CellsAt 4 pm (arrInt mp) n ⋆ R) ra t s ∧
        s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (Hex.GraphIso.Nauty.orbjoin o mp n).2) := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
  rw [sparseImage_exe, sparseOrbjoin, ← show (letI := chunk031_WF;
    chunk031.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 5291 from chunk031_addrOf 0
    (by omega)]
  exact chunk031_eventually (@chunk031_spec chunk031_WF o mp n po pm R ra t h1 h2 h3 h4 h5 h6 h7)


end Track4.Sp.Fn
