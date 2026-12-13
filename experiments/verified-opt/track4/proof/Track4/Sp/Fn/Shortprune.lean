import Track4.Sp.Lib.Nauty
import Track4.Sparse.Program
import Track4.Sparse.All
import Track4.Contract
import NautyVerified.Spec.Setwords
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `shortprune`

`shortprune(set1, set2, m)` (nauty.c): `set1[i] &= set2[i]` for `i < m`. gcc vectorizes the loop
(two words per `movdqu`/`pand`/`movups`) unless `set1 == set2 + 1` or `m ≤ 2`, then finishes
with one scalar word when `m` is odd.
-/

open Kraken (Layout WellFormedLayout require_access)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

namespace Prune

/-! ## Stepping SSE instructions

As in `Track4/Fn/KStep.lean` (which cannot be imported together with `Track4.Sp.Fn.Nextelement`:
both define `Track4.Sp.Fn.ofNat_toNat_shr0`): let `kstep` unfold the SSE semantics, and discharge
16-byte accesses from a separation-logic hypothesis. -/

attribute [kstep] AvxOperation.interp AvxRegOrMem.interp
  MachineData.setAvxLegacy MachineData.setAvxLegacyReg RegZmms.setLegacy RegZmms.set512
  RegZmms.get512 RegZmms.get AvxReg.base

@[kspec]
theorem loadAvx_sep (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
    (ret : w.type → MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    MachineData.loadAvx s addr w ret false =
      require_access require_read_access addr (UInt64.ofNat w.bytes)
        (fun _ => ret (.ofInt w.bits (Int.ofBytes bs)) s) := by
  simp [MachineData.loadAvx,
    Mem.loadInt_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)]

@[kspec]
theorem storeAvx_sep (s : MachineData) (addr : BitVec 64) (w : AvxWidth) (v : w.type)
    (ret : MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    have mem' := Mem.storeInt s.dmem addr w.bytes v.toInt
    MachineData.storeAvx s addr v ret false =
      require_access require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret { s with dmem := mem' }) := by
  have h_load : Mem.loadInt s.dmem addr w.bytes = some (Int.ofBytes bs) :=
    Mem.loadInt_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)
  simp [MachineData.storeAvx, h_load]

theorem ofNat_toNat_u64 (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofInt_toInt_mul (x : BitVec 64) (k : Int) :
    BitVec.ofInt 64 (x.toInt * k) = x * BitVec.ofInt 64 k := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt]

theorem ofNat_toNat_bv {k : Nat} (x : BitVec k) : BitVec.ofNat k x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofInt_zero64 : BitVec.ofInt 64 0 = 0#64 := rfl
theorem ofInt_disp_zero : BitVec.ofInt 64 (Int64.toInt 0) = 0#64 := rfl

theorem mul_scale1 (x : BitVec 64) : x * BitVec.ofInt 64 ((1 : Nat) : Int) = x := by
  rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]

theorem mul_scale8 (x : BitVec 64) : x * BitVec.ofInt 64 ((8 : Nat) : Int) = x * 8#64 := rfl

/-! ## Two setwords as one 16-byte value -/

theorem toBytes_toInt' {n : Nat} (v : BitVec (8 * n)) :
    Int.toBytes n v.toInt = Int.toBytes n (v.toNat : Int) := by
  rw [← Int.toBytes_emod n v.toInt, ← Int.toBytes_emod n (v.toNat : Int)]
  congr 1
  simp only [Int.take]
  rw [BitVec.toInt_eq_toNat_bmod]
  simp only [Int.bmod]
  split <;> simp

theorem toBytes_add (b : Nat) : ∀ (a : Nat) (v : Int),
    Int.toBytes (a + b) v = Int.toBytes a v ++ Int.toBytes b (v / 256 ^ a)
  | 0, v => by simp [Int.toBytes]
  | a + 1, v => by
    rw [Nat.add_right_comm, Int.toBytes, Int.toBytes, toBytes_add b a (v / 256),
      Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm 256]
    rfl

theorem toNat_append64 (y x : BitVec 64) : (y ++ x).toNat = y.toNat * 2 ^ 64 + x.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt x.isLt, Nat.shiftLeft_eq]

/-- Two words loaded as one 16-byte value. -/
theorem ofBytes_pair (x0 x1 : BitVec 64) :
    BitVec.ofInt 128 (Int.ofBytes (Int.toBytes 8 x0.toInt ++ Int.toBytes 8 x1.toInt)) =
      x1 ++ x0 := by
  rw [toBytes_toInt' (n := 8) x0, toBytes_toInt' (n := 8) x1, Int.ofBytes_append,
    Int.toBytes_length, ofBytes_toBytes, ofBytes_toBytes]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_append64, BitVec.toNat_ofInt]
  have h0 := x0.isLt; have h1 := x1.isLt
  simp only [Int.take]
  omega

/-- A 16-byte value stored as two words. -/
theorem toBytes_pair (y x : BitVec 64) :
    Int.toBytes 16 (y ++ x).toInt = Int.toBytes 8 x.toInt ++ Int.toBytes 8 y.toInt := by
  rw [toBytes_toInt' (n := 16), toBytes_toInt' (n := 8) x, toBytes_toInt' (n := 8) y,
    toNat_append64, show 16 = 8 + 8 from rfl, toBytes_add]
  have h0 := x.isLt; have h1 := y.isLt
  congr 1
  · rw [← Int.toBytes_emod, ← Int.toBytes_emod 8 (x.toNat : Int)]
    congr 1; simp only [Int.take]; omega
  · congr 1; omega

theorem low128 (z : ZmmValue) (X : BitVec 128) :
    BitVec.ofNat 128 (BitVec.replaceLow (w := 512) z X).toNat = X := by
  simp only [BitVec.ofNat_toNat, BitVec.replaceLow, BitVec.drop]
  have : ∀ z : BitVec 512, BitVec.setWidth 128 (BitVec.setWidth 512 ((z >>> 128).setWidth (512 - 128) ++ X)) = X := by
    intro z; bv_decide
  exact this z

theorem low128' (z : BitVec 512) (X : BitVec 128) :
    BitVec.ofNat 128 (BitVec.replaceLow z X).toNat = X := low128 z X

theorem and_pair (x1 x0 y1 y0 : BitVec 64) :
    (x1 ++ x0) &&& (y1 ++ y0) = (x1 &&& y1) ++ (x0 &&& y0) := BitVec.and_append

/-! ## Two adjacent cells as one 16-byte block -/

theorem cellAddr_zero (k : Nat) (a : BitVec 64) : cellAddr k a 0 = a := by
  simp [cellAddr]

theorem CellsAt_two (k : Nat) (b : BitVec 64) (f : Nat → Int) :
    CellsAt k b f 2 = cell k b (f 0) ⋆ cell k (b + BitVec.ofNat 64 k) (f 1) := by
  show (CellsAt k b f 0 ⋆ _) ⋆ _ = _
  rw [CellsAt, sep_comm emp, sep_emp, cellAddr_zero, cellAddr, Nat.mul_one]

/-- The cells of an array other than `i` and `i + 1`. -/
def pairFrame (k : Nat) (a : BitVec 64) (vs : Nat → Int) (n i : Nat) : Mem 64 → Prop :=
  CellsAt k a vs i ⋆ CellsAt k (cellAddr k a (i + 2)) (fun x => vs (i + 2 + x)) (n - (i + 2))

theorem pairFrame_congr {k : Nat} {a : BitVec 64} {vs ws : Nat → Int} {n i : Nat}
    (h : ∀ x, x ≠ i → x ≠ i + 1 → vs x = ws x) : pairFrame k a vs n i = pairFrame k a ws n i := by
  rw [pairFrame, pairFrame, CellsAt.congr (fun x hx => h x (by omega) (by omega)),
    CellsAt.congr (n := n - (i + 2)) (fun x _ => h (i + 2 + x) (by omega) (by omega))]

/-- Cells `i` and `i + 1` of `8`-byte cells as one block of 16 bytes. -/
theorem CellsAt.pair (a : BitVec 64) (vs : Nat → Int) {n i : Nat} (h : i + 2 ≤ n) :
    CellsAt 8 a vs n = Eq ((Int.toBytes 8 (vs i) ++ Int.toBytes 8 (vs (i + 1))).At
      (cellAddr 8 a i)) ⋆ pairFrame 8 a vs n i := by
  obtain ⟨r, rfl⟩ : ∃ r, n = i + (2 + r) := ⟨n - (i + 2), by omega⟩
  rw [CellsAt.append 8 a vs i (2 + r), CellsAt.append 8 (cellAddr 8 a i) _ 2 r, CellsAt_two,
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), Int.toBytes_length, pairFrame,
    cellAddr_add, show i + (2 + r) - (i + 2) = r by omega, sep_comm_l]
  simp only [Nat.add_zero, Nat.add_assoc]
  rfl

theorem sep_pull3 (A B C R : Mem 64 → Prop) : A ⋆ (B ⋆ (C ⋆ R)) = C ⋆ (A ⋆ (B ⋆ R)) := by
  rw [sep_comm_l B, sep_comm_l A]

theorem sep_pull4 (A B C D R : Mem 64 → Prop) :
    A ⋆ (B ⋆ (C ⋆ (D ⋆ R))) = D ⋆ (A ⋆ (B ⋆ (C ⋆ R))) := by
  rw [sep_comm_l C, sep_comm_l B, sep_comm_l A]

/-- Storing a 16-byte value `v1 ++ v0` into cells `i`, `i + 1`. -/
theorem CellsAt.store_pair {m : Mem 64} {a : BitVec 64} {vs : Nat → Int} {n i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt 8 a vs n ⋆ R) (hi : i + 2 ≤ n) (v0 v1 : BitVec 64) :
    m.storeInt (cellAddr 8 a i) 16 (v1 ++ v0).toInt =⋆
      CellsAt 8 a (upd (upd vs i v0.toInt) (i + 1) v1.toInt) n ⋆ R := by
  rw [CellsAt.pair a vs hi, sep_assoc] at h
  have hs := Mem.storeInt_sep _ 16 _ _ m ⟨h, by simp [Int.toBytes_length]⟩ (v1 ++ v0).toInt
  rw [toBytes_pair] at hs
  rw [CellsAt.pair a _ hi, sep_assoc, pairFrame_congr (ws := vs) (fun x h1 h2 => by simp [upd, h1, h2])]
  simpa [upd] using hs

/-- Normalise a `kstep` address. -/
macro "paddr" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64,
  ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, mul_scale1, mul_scale8])

end Prune

/-- `shortprune`, decoded from the sparse ELF (chunk 34, 0x406190..0x406210). -/
def shortpruneProg : Program := [
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L406209"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 8 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L4061f0"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 (-1) }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.be) "L4061f0"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 4))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6))),
  (Kraken.Directive.label "L4061b8"),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movdqu (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm0))) (AvxRegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 })))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movdqu (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm1))) (AvxRegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 })))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.pand (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm0))) (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm1)))))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movups (AvxRegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rax, scale := Width.W8 }, disp := ConstExpr.int64 0 }) (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm0)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L4061b8"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 4294967294))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L406209"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 10))),
  (Kraken.Directive.label "L4061f0"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 4))),
  (Kraken.Directive.label "L4061f8"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L4061f8"))),
  (Kraken.Directive.label "L406209"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6)))]


namespace Prune

/-- `w1` with its first `j` words and-ed with `w2`. -/
def andUpto (w1 w2 : Nat → BitVec 64) (j : Nat) : Nat → BitVec 64 :=
  fun i => if i < j then w1 i &&& w2 i else w1 i

theorem andUpto_zero (w1 w2 : Nat → BitVec 64) : andUpto w1 w2 0 = w1 := by
  funext i; simp [andUpto]

theorem andUpto_succ (w1 w2 : Nat → BitVec 64) (j : Nat) :
    upd (words (andUpto w1 w2 j)) j (w1 j &&& w2 j).toInt = words (andUpto w1 w2 (j + 1)) := by
  funext i
  by_cases h : i = j
  · subst h; simp [upd, words, andUpto]
  · simp only [upd, h, ↓reduceIte, words, andUpto]
    by_cases h' : i < j
    · simp [h', show i < j + 1 by omega]
    · simp [h', show ¬ i < j + 1 by omega]

theorem andUpto_val (w1 w2 : Nat → BitVec 64) (j : Nat) : words (andUpto w1 w2 j) j = (w1 j).toInt := by
  simp [words, andUpto]

theorem andUpto_val' (w1 w2 : Nat → BitVec 64) {i j : Nat} (h : j ≤ i) :
    words (andUpto w1 w2 j) i = (w1 i).toInt := by
  simp [words, andUpto, show ¬ i < j by omega]

theorem andUpto_pair (w1 w2 : Nat → BitVec 64) (i : Nat) :
    upd (upd (words (andUpto w1 w2 i)) i (w1 i &&& w2 i).toInt) (i + 1)
      (w1 (i + 1) &&& w2 (i + 1)).toInt = words (andUpto w1 w2 (i + 2)) := by
  rw [andUpto_succ, andUpto_succ]

theorem andUpto_all (p : BitVec 64) (w1 w2 : Nat → BitVec 64) (M : Nat) :
    CellsAt 8 p (words (andUpto w1 w2 M)) M = CellsAt 8 p (words (fun i => w1 i &&& w2 i)) M :=
  CellsAt.congr fun i hi => by simp [words, andUpto, hi]

theorem ofNat_mul8 (j : Nat) : BitVec.ofNat 64 j * 8#64 = BitVec.ofNat 64 (8 * j) := by
  rw [show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- What every block preserves. -/
abbrev PFrame (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.df = false ∧ SavedRegs t s

/-- Returned to `ra` under the SysV convention, owning `R`. -/
def PDone (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 0 R ra t st.data

section Blocks
variable [WellFormedLayout shortpruneProg] {t : MachineData} {R : Mem 64 → Prop} {ra : Int64}
  {p1 p2 : BitVec 64} {w1 w2 : Nat → BitVec 64} {M : Nat}

/-- The memory while the loops run: the first `j` words done. -/
abbrev PInv (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (M j : Nat) (m : Mem 64) : Prop :=
  m =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆
    (CellsAt 8 p1 (words (andUpto w1 w2 j)) M ⋆ (CellsAt 8 p2 (words w2) M ⋆ R)))

/-- The postcondition's memory. -/
abbrev Post (R : Mem 64 → Prop) (p1 p2 : BitVec 64) (w1 w2 : Nat → BitVec 64) (M : Nat) :
    Mem 64 → Prop :=
  CellsAt 8 p1 (words (fun i => w1 i &&& w2 i)) M ⋆ (CellsAt 8 p2 (words w2) M ⋆ R)

theorem inv_step {m : Mem 64} {j : Nat} (hm : PInv t R ra p1 p2 w1 w2 M j m) (hj : j < M) :
    PInv t R ra p1 p2 w1 w2 M (j + 1) (m.storeInt (cellAddr 8 p1 j) 8 (w1 j &&& w2 j).toInt) := by
  simp only [PInv] at *
  rw [sep_pull3] at hm ⊢
  rw [← andUpto_succ]
  exact CellsAt.store hm hj _

theorem addr_idx8 (a x : BitVec 64) (j : Nat) (hx : x = BitVec.ofNat 64 j) :
    a + BitVec.ofInt 64 (x.toInt * ((8 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0) =
      cellAddr 8 a j := by
  subst hx
  rw [ofInt_toInt_mul, mul_scale8, ofInt_disp_zero, BitVec.add_zero, ofNat_mul8]; rfl

theorem inv_pair {m : Mem 64} {i : Nat} (hm : PInv t R ra p1 p2 w1 w2 M i m) (hi : i + 2 ≤ M) :
    PInv t R ra p1 p2 w1 w2 M (i + 2) (m.storeInt (cellAddr 8 p1 i) 16
      ((w1 (i + 1) &&& w2 (i + 1)) ++ (w1 i &&& w2 i)).toInt) := by
  simp only [PInv] at *
  rw [sep_pull3] at hm ⊢
  rw [← andUpto_pair]
  exact CellsAt.store_pair hm hi _ _

theorem addr_idx1 (a x : BitVec 64) (j : Nat) (hx : x = BitVec.ofNat 64 (16 * j)) :
    a + BitVec.ofInt 64 (x.toInt * ((1 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0) =
      cellAddr 8 a (2 * j) := by
  subst hx
  rw [ofInt_toInt_mul, mul_scale1, ofInt_disp_zero, BitVec.add_zero, cellAddr,
    show 8 * (2 * j) = 16 * j by omega]

/-- The two `ret`s. -/
theorem ret_spec (k : Nat) (hk : k = 28 ∨ k = 40) (s : MachineData) (hf : PFrame t s)
    (hm : PInv t R ra p1 p2 w1 w2 M M s.dmem) :
    Eventually (step1 shortpruneProg.toExecutable) (PDone t (Post R p1 p2 w1 w2 M) ra)
      ⟨s, shortpruneProg.toExecutable.addrOf k⟩ := by
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  simp only [PInv] at hm
  rw [andUpto_all] at hm
  have hm' : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ Post R p1 p2 w1 w2 M) := by rw [hrsp]; exact hm
  rcases hk with rfl | rfl <;>
  · sym =>
    kstep
    tactic =>
    refine .done _ ⟨?_, ?_, hdf, hsaved, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · exact Owned.intro hm (Int.toBytes_length _ _)

/-- The scalar loop `L4061a8`, at word `j`. -/
theorem scalar_spec (hM : M < 2^31) : ∀ (d j : Nat) (s : MachineData), M - j = d → j < M →
    PFrame t s → s.regs.rcx.toBitVec = p1 → s.regs.rsi.toBitVec = p2 →
    s.regs.rdx.toBitVec = BitVec.ofNat 64 M → s.regs.rax.toBitVec = BitVec.ofNat 64 j →
    PInv t R ra p1 p2 w1 w2 M j s.dmem →
    Eventually (step1 shortpruneProg.toExecutable) (PDone t (Post R p1 p2 w1 w2 M) ra)
      ⟨s, shortpruneProg.toExecutable.addrOf 34⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro j s hd hj hf hrcx hrsi hrdx hrax hm
  simp only [PInv] at hm
  obtain ⟨F2, hF2⟩ := CellsAt.extract (k := 8) (a := p2) (vs := words w2) hj
  obtain ⟨F1, hF1⟩ := CellsAt.extract (k := 8) (a := p1) (vs := words (andUpto w1 w2 j)) hj
  have h2 := hm
  rw [sep_pull4, hF2, sep_assoc] at h2
  have h1 := hm
  rw [sep_pull3, hF1, sep_assoc] at h1
  simp only [cell, cellAddr] at h1 h2
  sym =>
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hrsi, hrax, ofNat_mul8]; exact h2
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hrcx, hrax, ofNat_mul8]; exact h1
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [andUpto_val, show words w2 j = (w2 j).toInt from rfl, word_val]
  intro v
  sym =>
  kstep 0
  case h_mem => tactic =>
    paddr
    rw [hrcx, hrax, ofNat_mul8, andUpto_val] at *; exact h1
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i va _ vc _
  have hva : va = BitVec.ofNat 64 (j + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax]
    exact one_add_ofNat64 j
  clear_value va; subst hva
  have hvc : vc = BitVec.ofNat 64 M - BitVec.ofNat 64 (j + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]
  clear_value vc; subst hvc
  sym => kstep 1; tactic =>
  simp only [cond_z64]
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  have hm' := inv_step hm hj
  have hadr : s.regs.rcx.toBitVec + BitVec.ofInt 64 (s.regs.rax.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 p1 j := by rw [addr_idx8 _ _ j hrax, hrcx]
  rw [← hadr] at hm'
  by_cases hlast : j + 1 = M
  · have hc : BitVec.ofNat 64 M = BitVec.ofNat 64 (j + 1) := by rw [hlast]
    simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec 40 (by simp) _ ⟨hrsp, hdf, hsaved⟩ ?_
    · rw [hlast] at hm'; exact hm'
  · have hc : BitVec.ofNat 64 M ≠ BitVec.ofNat 64 (j + 1) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ih (M - (j + 1)) (by omega) (j + 1) _ rfl (by omega) ⟨hrsp, hdf, hsaved⟩ hrcx hrsi hrdx
      rfl hm'

theorem and_even (M : Nat) (hM : M < 2^31) :
    BitVec.ofNat 32 M &&& 4294967294#32 = BitVec.ofNat 32 (2 * (M / 2)) := by
  have hb : ∀ (i : Nat) (h : i < 32), (4294967294#32)[i] = decide (0 < i) := by decide
  have e : ∀ x : BitVec 32, x &&& 4294967294#32 = (x >>> 1) <<< 1 := by
    intro x; ext i hi
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [hb i hi, show 0 < i by omega, show ¬ i < 1 by omega,
        show 1 + (i - 1) = i by omega, BitVec.getLsbD_eq_getElem hi]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show M < 2^32 by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem and_odd (M : Nat) (hM : M < 2^31) :
    (BitVec.ofNat 32 M &&& 1#32 == BitVec.zero 32) = decide (M % 2 = 0) := by
  have h1 : (BitVec.ofNat 32 M &&& 1#32).toNat = M % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show M < 2^32 by omega),
      show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod]
  by_cases h : M % 2 = 0
  · have : BitVec.ofNat 32 M &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1, h]; rfl)
    simp [this, h, BitVec.zero]
  · have : BitVec.ofNat 32 M &&& 1#32 ≠ 0#32 := fun h' => h (by rw [← h1, h']; rfl)
    simpa [h, BitVec.zero] using this

/-- `L406186`, after the vectorized loop: the last word when `M` is odd. -/
theorem tail_spec (hM : M < 2^31) (s : MachineData) (hf : PFrame t s)
    (hrcx : s.regs.rcx.toBitVec = p1) (hrsi : s.regs.rsi.toBitVec = p2)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hm : PInv t R ra p1 p2 w1 w2 M (2 * (M / 2)) s.dmem) :
    Eventually (step1 shortpruneProg.toExecutable) (PDone t (Post R p1 p2 w1 w2 M) ra)
      ⟨s, shortpruneProg.toExecutable.addrOf 22⟩ := by
  sym => kstep 3; tactic =>
  rename_i va _ vd _
  have hva : va = BitVec.ofNat 32 (2 * (M / 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx,
      setWidth_setWidth32]
    rw [ofNat32_toNat, hrdx]; exact and_even M hM
  have hvd : vd = BitVec.ofNat 32 M &&& 1#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]
  clear_value va vd; subst hva hvd
  sym => kstep 1; tactic =>
  simp only [and_odd M hM]
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases hev : M % 2 = 0
  · simp only [hev, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec 40 (by simp) _ ⟨hrsp, hdf, hsaved⟩ ?_
    rw [show 2 * (M / 2) = M by omega] at hm; exact hm
  · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hj : 2 * (M / 2) < M := by omega
    have hrax : (BitVec.setWidth 64 (BitVec.ofNat 32 (2 * (M / 2)))) = BitVec.ofNat 64 (2 * (M / 2)) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hj1 : 2 * (M / 2) + 1 = M := by omega
    generalize 2 * (M / 2) = j at hj hj1 hrax hm ⊢
    obtain ⟨F2, hF2⟩ := CellsAt.extract (k := 8) (a := p2) (vs := words w2) hj
    obtain ⟨F1, hF1⟩ := CellsAt.extract (k := 8) (a := p1) (vs := words (andUpto w1 w2 j)) hj
    have h2 := hm
    rw [sep_pull4, hF2, sep_assoc] at h2
    have h1 := hm
    rw [sep_pull3, hF1, sep_assoc] at h1
    simp only [cell, cellAddr] at h1 h2
    sym =>
    kstep 1
    case h_mem => tactic =>
      paddr
      rw [hrsi, hrax, ofNat_mul8]; exact h2
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      paddr
      rw [hrcx, hrax, ofNat_mul8]; exact h1
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [andUpto_val, show words w2 j = (w2 j).toInt from rfl, word_val]
    intro v
    sym =>
    kstep 0
    case h_mem => tactic =>
      paddr
      rw [hrcx, hrax, ofNat_mul8, andUpto_val] at *; exact h1
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rw [hrax]
    have hm' := inv_step hm hj
    have hadr : s.regs.rcx.toBitVec + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
        BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 p1 j := by rw [addr_idx8 _ _ j rfl, hrcx]
    rw [← hadr, hj1] at hm'
    exact ret_spec 28 (by simp) _ ⟨hrsp, hdf, hsaved⟩ hm'

/-- The vectorized loop `L406168`, at the pair of words `2 j`, `2 j + 1`. -/
theorem sse_spec (hM : M < 2^31) : ∀ (d j : Nat) (s : MachineData), M / 2 - j = d → j < M / 2 →
    PFrame t s → s.regs.rcx.toBitVec = p1 → s.regs.rsi.toBitVec = p2 →
    s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M →
    s.regs.rdi.toBitVec = BitVec.ofNat 64 (16 * (M / 2)) →
    s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j) →
    PInv t R ra p1 p2 w1 w2 M (2 * j) s.dmem →
    Eventually (step1 shortpruneProg.toExecutable) (PDone t (Post R p1 p2 w1 w2 M) ra)
      ⟨s, shortpruneProg.toExecutable.addrOf 14⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro j s hd hj hf hrcx hrsi hrdx hrdi hrax hm
  simp only [PInv] at hm
  have hj2 : 2 * j + 2 ≤ M := by omega
  have h1 := hm
  rw [sep_pull3, CellsAt.pair p1 _ hj2, sep_assoc, andUpto_val, andUpto_val' _ _ (by omega)] at h1
  have h2 := hm
  rw [sep_pull4, CellsAt.pair p2 _ hj2, sep_assoc] at h2
  simp only [cellAddr] at h1 h2
  sym =>
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hrcx, hrax, show 16 * j = 8 * (2 * j) by omega]; exact h1
  case h_len => exact (by simp [Int.toBytes_length])
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hrsi, hrax, show 16 * j = 8 * (2 * j) by omega]; exact h2
  case h_len => exact (by simp [Int.toBytes_length])
  kstep 1
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hrcx, hrax, show 16 * j = 8 * (2 * j) by omega]; exact h1
  case h_len => exact (by simp [Int.toBytes_length])
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  simp only [low128, low128', ofBytes_pair, show ∀ i, words w2 i = (w2 i).toInt from fun _ => rfl, and_pair]
  rename_i va _ vc _
  have hva : va = BitVec.ofNat 64 (16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax]
    rw [BitVec.add_comm, show (16#64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
      Nat.mul_succ]
  clear_value va; subst hva
  have hvc : vc = BitVec.ofNat 64 (16 * (j + 1)) - BitVec.ofNat 64 (16 * (M / 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdi]
  clear_value vc; subst hvc
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  have hm' := inv_pair (t := t) (R := R) (ra := ra) (p2 := p2) hm hj2
  have hadr : s.regs.rcx.toBitVec + BitVec.ofInt 64 (s.regs.rax.toBitVec.toInt * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 p1 (2 * j) := by rw [addr_idx1 _ _ j hrax, hrcx]
  rw [← hadr] at hm'
  sym => kstep 1; tactic =>
  simp only [cond_z64]
  by_cases hlast : j + 1 = M / 2
  · have hc : BitVec.ofNat 64 (16 * (j + 1)) = BitVec.ofNat 64 (16 * (M / 2)) := by rw [hlast]
    simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail_spec hM _ ⟨hrsp, hdf, hsaved⟩ hrcx hrsi hrdx
      (by rw [show 2 * (M / 2) = 2 * j + 2 by omega]; exact hm')
  · have hc : BitVec.ofNat 64 (16 * (j + 1)) ≠ BitVec.ofNat 64 (16 * (M / 2)) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ih (M / 2 - (j + 1)) (by omega) (j + 1) _ rfl (by omega) ⟨hrsp, hdf, hsaved⟩ hrcx hrsi
      hrdx hrdi rfl (by rw [show 2 * (j + 1) = 2 * j + 2 by omega]; exact hm')

theorem setWidth64_ofNat32 {x : Nat} (hx : x < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem lea_m1 {M : Nat} (x : BitVec 64) (hx : x.setWidth 32 = BitVec.ofNat 32 M) (h : 0 < M) :
    BitVec.setWidth 32 (x + BitVec.ofInt 64 (-1 : Int64).toInt) = BitVec.ofNat 32 (M - 1) := by
  have e1 : BitVec.ofInt 64 (-1 : Int64).toInt = -1#64 := rfl
  have e2 : ∀ x : BitVec 64, BitVec.setWidth 32 (x + -1#64) = x.setWidth 32 - 1#32 := by
    intro x; bv_decide
  rw [e1, e2, hx, ofNat32_sub_one M h]

/-- The condition of `cmp $k, %x; jbe` (carry or zero): `x ≤ k`, unsigned. -/
theorem jbe_cond32 (x : BitVec 32) (k : Nat) (hk : k < 2 ^ 32) :
    ((x - BitVec.ofNat 32 k).unsigned != x.unsigned - (BitVec.ofNat 32 k).unsigned ||
      x - BitVec.ofNat 32 k == BitVec.zero 32) = decide (x.toNat ≤ k) := by
  have hx := x.isLt
  by_cases h : x.toNat ≤ k
  · simp only [h, decide_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases he : x.toNat = k
    · right; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
      ne_eq]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega

/-- `L4061a0: mov %edx, %edx; xor %eax, %eax`, entering the scalar loop. -/
theorem scalar_entry_spec (hM : M < 2^31) (hM0 : 0 < M) (s : MachineData) (hf : PFrame t s)
    (hrcx : s.regs.rcx.toBitVec = p1) (hrsi : s.regs.rsi.toBitVec = p2)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hm : PInv t R ra p1 p2 w1 w2 M 0 s.dmem) :
    Eventually (step1 shortpruneProg.toExecutable) (PDone t (Post R p1 p2 w1 w2 M) ra)
      ⟨s, shortpruneProg.toExecutable.addrOf 30⟩ := by
  sym => kstep 3; tactic =>
  rename_i v _
  have hv : v = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  refine scalar_spec hM M 0 _ (by omega) hM0 ⟨hrsp, hdf, hsaved⟩ hrcx hrsi ?_ rfl hm
  show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rdx.toNat) = _
  rw [ofNat32_toNat, hrdx, setWidth64_ofNat32 (by omega)]

end Blocks
end Prune

open Prune in
/-- **Functional correctness of gcc's `shortprune`**, for any placement of the code. Called
under the SysV convention with `rdi` pointing at the `M` setwords `w1`, `rsi` at the `M`
setwords `w2` (disjoint from `w1`) and `edx = M`, it returns to `ra` with the callee-saved
registers and stack intact, `w1` replaced by `w1 &&& w2` word by word, and `w2` unchanged. -/
theorem shortprune_spec [WellFormedLayout shortpruneProg] (w1 w2 : Nat → BitVec 64) (M : Nat)
    (p1 p2 : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (CellsAt 8 p1 (words w1) M ⋆ CellsAt 8 p2 (words w2) M ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = p1) (hrsi : t.regs.rsi.toBitVec = p2)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (hM : M < 2^31) :
    Eventually (step1 shortpruneProg.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (CellsAt 8 p1 (words fun i => w1 i &&& w2 i) M ⋆ CellsAt 8 p2 (words w2) M ⋆ R) ra t st.data)
      ⟨t, shortpruneProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  have hm : PInv t R ra p1 p2 w1 w2 M 0 t.dmem := by
    simp only [PInv]; rw [andUpto_zero, ← sep_assoc (CellsAt 8 p1 (words w1) M)]; exact hmem
  rw [sep_assoc]
  change Eventually _ (PDone t (Post R p1 p2 w1 w2 M) ra) _
  clear hmem
  sym => kstep 2; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 M := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx,
      ofNat32_toNat, BitVec.and_self]
  clear_value v; subst hv
  rw [msb_ofNat32 hM]
  sym => kstep 1; tactic =>
  by_cases hM0 : M = 0
  · subst hM0
    simp only [show (BitVec.ofNat 32 0 == BitVec.zero 32) = true from rfl, Bool.or_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact Prune.ret_spec 40 (by simp) _ ⟨rfl, hdf, rfl, rfl, rfl, rfl, rfl, rfl⟩ hm
  · have hz : (BitVec.ofNat 32 M == BitVec.zero 32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hz, Bool.or_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 3; tactic =>
    rename_i vz _
    by_cases hc : (vz == BitVec.zero 64) = true
    · simp only [hc, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact Prune.scalar_entry_spec hM (by omega) _ ⟨rfl, hdf, rfl, rfl, rfl, rfl, rfl, rfl⟩ hrdi
        hrsi hrdx hm
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; tactic =>
      paddr
      rw [lea_m1 _ hrdx (by omega)]
      sym => kstep 2; tactic =>
      rename_i vs _
      have hvs : vs = BitVec.ofNat 32 (M - 1) - 1#32 := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, setWidth_setWidth32]
      clear_value vs; subst hvs
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32]
      rw [jbe_cond32 _ 1 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases hle : M - 1 ≤ 1
      · simp only [hle, decide_true, ↓reduceIte]
        sym => kstep 0; tactic =>
        exact Prune.scalar_entry_spec hM (by omega) _ ⟨rfl, hdf, rfl, rfl, rfl, rfl, rfl, rfl⟩ hrdi
          hrsi hrdx hm
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        sym => kstep 3; tactic =>
        rename_i vx _ cnt
        have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
        have hcnt : cnt = 1 := by simp (config := { zetaDelta := true })
        clear_value vx cnt; subst hvx hcnt
        simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        sym => kstep 0; tactic =>
        simp only [ite_True']
        sym => kstep 0; kstep 1; tactic =>
        rename_i cnt
        have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
        clear_value cnt; subst hcnt
        simp only [show ((4 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        sym => kstep 0; tactic =>
        simp only [ite_True', ite_False']
        sym => kstep 0; kstep 1; tactic =>
        have hm0 : PInv t R ra p1 p2 w1 w2 M (2 * 0) t.dmem := hm
        refine Prune.sse_spec hM (M / 2) 0 _ (by omega) (by omega) ⟨rfl, hdf, rfl, rfl, rfl, rfl, rfl, rfl⟩
          hrdi hrsi hrdx ?_ rfl hm0
        show BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.setWidth 64 ((BitVec.ofNat 32 (BitVec.ofNat 64
          (BitVec.setWidth 64 (BitVec.ofNat 32 t.regs.rdx.toNat)).toNat).toNat).ushiftRight 1)).toNat).toNat
          <<< 4 = _
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat32_toNat, hrdx, setWidth_setWidth32]
        apply BitVec.eq_of_toNat_eq
        simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        omega


/-- The decoded `shortprune` is the sparse ELF's chunk 34. -/
theorem chunk034_eq : chunk034 = shortpruneProg := by decide

/-- `shortprune_spec` for any program equal to `shortpruneProg`, under any layout. -/
theorem shortprune_spec_of_eq : ∀ (q : Program), q = shortpruneProg → ∀ [WellFormedLayout q]
    (w1 w2 : Nat → BitVec 64) (M : Nat) (p1 p2 : BitVec 64) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData),
    SysV.Call 0 (CellsAt 8 p1 (words w1) M ⋆ CellsAt 8 p2 (words w2) M ⋆ R) ra t →
    t.regs.rdi.toBitVec = p1 → t.regs.rsi.toBitVec = p2 →
    t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M → M < 2^31 →
    Eventually (step1 q.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (CellsAt 8 p1 (words fun i => w1 i &&& w2 i) M ⋆ CellsAt 8 p2 (words w2) M ⋆ R) ra t st.data)
      ⟨t, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  intro _ w1 w2 M p1 p2 R ra t h1 h2 h3 h4 h5
  exact shortprune_spec w1 w2 M p1 p2 R ra t h1 h2 h3 h4 h5

/-- `shortprune_spec` for the sparse image's own `shortprune` chunk, under any layout. -/
theorem chunk034_spec : ∀ [WellFormedLayout chunk034]
    (w1 w2 : Nat → BitVec 64) (M : Nat) (p1 p2 : BitVec 64) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData),
    SysV.Call 0 (CellsAt 8 p1 (words w1) M ⋆ CellsAt 8 p2 (words w2) M ⋆ R) ra t →
    t.regs.rdi.toBitVec = p1 → t.regs.rsi.toBitVec = p2 →
    t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M → M < 2^31 →
    Eventually (step1 chunk034.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (CellsAt 8 p1 (words fun i => w1 i &&& w2 i) M ⋆ CellsAt 8 p2 (words w2) M ⋆ R) ra t st.data)
      ⟨t, chunk034.toExecutable.addrOf 0⟩ :=
  shortprune_spec_of_eq chunk034 chunk034_eq

/-- `shortprune`'s entry in the sparse image. -/
noncomputable def sparseShortprune : Int64 := sparseProg.toExecutable.addrOf 5533

/-- `shortprune` in the sparse image. It makes no system call and leaves the operating system
alone. -/
theorem sparse_shortprune_spec (w1 w2 : Nat → BitVec 64) (M : Nat) (p1 p2 : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseShortprune ra
      (fun _ t => SysV.Call 0 (CellsAt 8 p1 (words w1) M ⋆ CellsAt 8 p2 (words w2) M ⋆ R) ra t ∧
        t.regs.rdi.toBitVec = p1 ∧ t.regs.rsi.toBitVec = p2 ∧
        t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧ M < 2^31)
      (fun os t os' s => os' = os ∧ SysV.Ret 0
        (CellsAt 8 p1 (words fun i => w1 i &&& w2 i) M ⋆ CellsAt 8 p2 (words w2) M ⋆ R) ra t s) := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3, h4, h5⟩ => ?_
  rw [sparseImage_exe, sparseShortprune, ← show (letI := chunk034_WF;
    chunk034.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 5533 from chunk034_addrOf 0
    (by omega)]
  exact chunk034_eventually (@chunk034_spec chunk034_WF w1 w2 M p1 p2 R ra t h1 h2 h3 h4 h5)

end Track4.Sp.Fn
