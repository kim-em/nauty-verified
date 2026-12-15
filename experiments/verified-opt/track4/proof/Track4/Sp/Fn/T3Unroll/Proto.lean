import Track4.Sp.Lib.Nauty
import Track4.Sp.Fn.RefineSg.PickPure
import Track4.Sp.Fn.KStep
import Kraken.Tactics

/-!
# Prototype: a per-copy step proof parametric in the copy index

A synthetic x4-unrolled loop (`synProg`) in the shape of `t3s_ntc4`'s copies: copy `c` at
directive `1 + 5 c` is `.S{c}: movslq 4c(%rdx), %rax; cmpl %eax, %r13d; jne .S{c+1};
addq $1, %r8`. The block is a function `blk c` of the copy index; `synProg_blk` (one
`decide +kernel`) says the literal program holds `blk c` at `1 + 5 c` for every `c < 4`, and
`synProg_lbl` resolves every copy label. `copy_step` is proved once, for all `c < 4`, by
`step_at` with the fetch from `synProg_blk` and `kstep` only for the instruction semantics.
-/

namespace Track4.Sp.Fn.T3Unroll
open Kraken (Layout WellFormedLayout)
open Kraken.X64
open Std.ExtHashMap
open Track4.Sp.Fn.RefineSg (pk_sub_flags)

/-- The copy labels (a table, as the generated programs' hex labels would be). -/
def sL : Nat → String
  | 0 => "S0" | 1 => "S1" | 2 => "S2" | 3 => "S3" | _ => "S4"

/-- Copy `c` of the unrolled body. -/
def blk (c : Nat) : List Directive := [
  Kraken.Directive.label (sL c),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 (Int64.ofNat (4 * c)) }))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) (sL (c + 1)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))]

/-- The literal program, as a generator would emit it. -/
def synProg : Program := [
  Kraken.Directive.label "E",
  Kraken.Directive.label "S0",
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 }))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "S1")),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  Kraken.Directive.label "S1",
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 4 }))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "S2")),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  Kraken.Directive.label "S2",
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 8 }))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "S3")),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  Kraken.Directive.label "S3",
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 12 }))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "S4")),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  Kraken.Directive.label "S4",
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 16)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "S0")),
  Kraken.Directive.word 5 (ConstExpr.int64 0)]

/-- The directive index of copy `c`'s label. -/
abbrev sI (c : Nat) : Nat := 1 + 5 * c

/-- **The fetch, once for all copies**: `synProg` holds `blk c` at `sI c`. -/
theorem synProg_blk_all : ∀ c : Fin 4, ∀ i : Fin 5, synProg[sI c + i]? = (blk c)[i]? := by
  decide +kernel

theorem synProg_blk (c i : Nat) (hc : c < 4) (hi : i < 5) :
    synProg[sI c + i]? = some ((blk c)[i]'(by simp [blk]; omega)) := by
  rw [← List.getElem?_eq_getElem]; exact synProg_blk_all ⟨c, hc⟩ ⟨i, hi⟩

/-- Every copy label (and the end label `S4`) is first found at `sI c`. -/
theorem synProg_lbl_all : ∀ c : Fin 5,
    synProg.findIdx? (·.isLabel (sL c)) = some (sI c) := by
  decide +kernel

theorem synProg_lbl [WellFormedLayout synProg] (c : Nat) (hc : c ≤ 4) :
    @Kraken.Labels.label! synProg.toExecutable.labels (sL c) = synProg.toExecutable.addrOf (sI c) :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (synProg_lbl_all ⟨c, by omega⟩))

/-- The loop state at a copy boundary: `rdx` at cell `b`, `rbp` at the end cell `E`, `r13 = key`, `r8 = cnt`. -/
structure CS (A : BitVec 64) (w : Nat → Nat) (N : Nat) (R : Mem 64 → Prop) (key E b cnt : Nat)
    (s : MachineData) : Prop where
  rdx : s.regs.rdx.toBitVec = cellAddr 4 A b
  rbp : s.regs.rbp.toBitVec = cellAddr 4 A E
  r13 : s.regs.r13.toBitVec = BitVec.ofNat 64 key
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 cnt
  mem : s.dmem =⋆ CellsAt 4 A (fun j => (w j : Int)) N ⋆ R

theorem at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

theorem disp_c (c : Nat) (hc : c < 4) :
    BitVec.ofInt 64 (Int64.ofNat (4 * c)).toInt = BitVec.ofNat 64 (4 * c) := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem addr_c (A : BitVec 64) (b c : Nat) (hc : c < 4) :
    cellAddr 4 A b + BitVec.ofInt 64 (Int64.ofNat (4 * c)).toInt = cellAddr 4 A (b + c) := by
  rw [disp_c c hc, cellAddr, cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

section
variable [WellFormedLayout synProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 4000000 in
/-- **One copy, for every copy index `c < 4`**: compare cell `4 i + c` with `key`, count a
match in `r8`, go on to copy `c + 1` (or the loop end `S4`). -/
theorem copy_step (A : BitVec 64) (w : Nat → Nat) (N : Nat) (R : Mem 64 → Prop) (key E b cnt : Nat)
    (c : Nat) (hc : c < 4) (hj : b + c < N) (hw : w (b + c) < 2 ^ 31)
    (hkey : key < 2 ^ 31)
    (s : MachineData) (hS : CS A w N R key E b cnt s) :
    Eventually (step1 synProg.toExecutable) (fun m =>
      m.pc = synProg.toExecutable.addrOf (sI (c + 1)) ∧
      CS A w N R key E b (cnt + if w (b + c) = key then 1 else 0) m.data)
      ⟨s, synProg.toExecutable.addrOf (sI c)⟩ := by
  have hm := hS.mem
  obtain ⟨F, hl⟩ := CellsAt.load hm hj
  have ev : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      ((w (b + c) : Nat) : Int)))) = BitVec.ofNat 64 (w (b + c)) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    exact signExtend_ofNat32' hw
  have h13' : BitVec.setWidth 32 s.regs.r13.toBitVec = BitVec.ofNat 32 key := by
    rw [hS.r13]; apply BitVec.eq_of_toNat_eq; simp
  -- `.S{c}`
  refine step_at (synProg_blk c 0 hc (by omega)) ?_
  simp only [blk, List.getElem_cons_zero]
  sym =>
  kstep 0
  tactic =>
  -- `movslq 4c(%rdx), %rax`
  refine step_at (k := sI c + 1) (synProg_blk c 1 hc (by omega)) ?_
  simp only [blk, List.getElem_cons_zero, List.getElem_cons_succ]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hl ?_
    kaddr; rw [hS.rdx, addr_c A b c hc]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev]
  -- `cmpl %eax, %r13d`
  refine step_at (k := sI c + 2) (synProg_blk c 2 hc (by omega)) ?_
  simp only [blk, List.getElem_cons_zero, List.getElem_cons_succ]
  sym =>
  kstep 0
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have e32 : BitVec.ofNat 32 (BitVec.ofNat 64 (w (b + c))).toNat = BitVec.ofNat 32 (w (b + c)) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w (b + c) < 2 ^ 64 by omega)]
  have hcnd : sf.zf = decide (key = w (b + c)) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, h13', e32]
    exact (pk_sub_flags key (w (b + c)) hkey hw).2.2
  -- `jne .S{c+1}`
  refine step_at (k := sI c + 3) (synProg_blk c 3 hc (by omega)) ?_
  simp only [blk, List.getElem_cons_zero, List.getElem_cons_succ]
  sym =>
  kstep 0
  tactic =>
  have hS' := hS
  by_cases hk : w (b + c) = key
  · simp only [hcnd, decide_eq_true hk.symm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- `addq $1, %r8`
    refine step_at (k := sI c + 4) (synProg_blk c 4 hc (by omega)) ?_
    simp only [blk, List.getElem_cons_zero, List.getElem_cons_succ]
    sym =>
    kstep 0
    tactic =>
    refine .done _ ⟨?_, ⟨hS.rdx, hS.rbp, hS.r13, ?_, hS.mem⟩⟩
    · show _ = synProg.toExecutable.addrOf (1 + 5 * c + 5); rfl
    · simp (config := { zetaDelta := true }) only [hk, ite_true, hS.r8,
        Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact one_add_ofNat64 cnt
  · simp only [hcnd, decide_eq_false (Ne.symm hk), Bool.not_false, ↓reduceIte]
    rw [synProg_lbl (c + 1) (by omega)]
    refine .done _ ⟨rfl, ⟨hS.rdx, hS.rbp, hS.r13, ?_, hS.mem⟩⟩
    simp only [hk, ite_false, Nat.add_zero]; exact hS.r8

/-- Matches of `key` among `w a, …, w (a + n - 1)`. -/
def cntR (w : Nat → Nat) (key : Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if w a = key then 1 else 0) + cntR w key (a + 1) n

theorem cntR_add (w : Nat → Nat) (key : Nat) :
    ∀ (a m n : Nat), cntR w key a (m + n) = cntR w key a m + cntR w key (a + m) n
  | a, 0, n => by simp [cntR]
  | a, m + 1, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega, cntR, cntR, cntR_add w key (a + 1) m n,
      show a + 1 + m = a + (m + 1) by omega, Nat.add_assoc]

/-- **The copies compose by induction on the copy index**: from copy `c` to the loop end
`S4`, the copies `c, …, 3` count the matches among cells `b + c, …, b + 3`. -/
theorem copies_from (A : BitVec 64) (w : Nat → Nat) (N : Nat) (R : Mem 64 → Prop) (key E b : Nat)
    (hb : b + 4 ≤ N) (hw : ∀ j < N, w j < 2 ^ 31) (hkey : key < 2 ^ 31) :
    ∀ (n c cnt : Nat), c + n = 4 → ∀ (s : MachineData), CS A w N R key E b cnt s →
    Eventually (step1 synProg.toExecutable) (fun m =>
      m.pc = synProg.toExecutable.addrOf (sI 4) ∧
      CS A w N R key E b (cnt + cntR w key (b + c) n) m.data)
      ⟨s, synProg.toExecutable.addrOf (sI c)⟩
  | 0, c, cnt, hn, s, hS => by
    obtain rfl : c = 4 := by omega
    exact .done _ ⟨rfl, by simpa [cntR] using hS⟩
  | n + 1, c, cnt, hn, s, hS => by
    refine eventually_trans _ _ _ _ (copy_step A w N R key E b cnt c (by omega) (by omega)
      (hw _ (by omega)) hkey s hS) fun m ⟨hpc, hm⟩ => ?_
    obtain ⟨d, pc⟩ := m
    dsimp only at hpc hm; subst hpc
    have := copies_from A w N R key E b hb hw hkey n (c + 1) _ (by omega) d hm
    rw [show b + (c + 1) = b + c + 1 by omega, Nat.add_assoc] at this
    rw [cntR]; exact this

theorem sub_beq_zero (x y : BitVec 64) : (x - y == BitVec.zero 64) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp [BitVec.zero]
  · have : x - y ≠ 0#64 := fun h' => h (by bv_omega)
    simp [h, BitVec.zero, this]

theorem cellAddr_inj (A : BitVec 64) {x y : Nat} (hx : x < 2 ^ 60) (hy : y < 2 ^ 60) :
    cellAddr 4 A x = cellAddr 4 A y ↔ x = y := by
  constructor
  · intro h
    simp only [cellAddr] at h
    have h' : BitVec.ofNat 64 (4 * x) = BitVec.ofNat 64 (4 * y) := by
      have := congrArg (· - A) h; simpa using this
    have := congrArg BitVec.toNat h'
    simp at this; omega
  · rintro rfl; rfl

set_option maxHeartbeats 4000000 in
/-- The loop end `S4` (21): `rdx += 16`; on to `S0` or out to the trap (25). -/
theorem end_step (A : BitVec 64) (w : Nat → Nat) (N : Nat) (R : Mem 64 → Prop) (key E b cnt : Nat)
    (hbE : b + 4 ≤ E) (hE : E < 2 ^ 60) (s : MachineData) (hS : CS A w N R key E b cnt s) :
    Eventually (step1 synProg.toExecutable) (fun m =>
      (b + 4 = E ∧ m.pc = synProg.toExecutable.addrOf 25 ∧ CS A w N R key E (b + 4) cnt m.data) ∨
      (b + 4 < E ∧ m.pc = synProg.toExecutable.addrOf (sI 0) ∧ CS A w N R key E (b + 4) cnt m.data))
      ⟨s, synProg.toExecutable.addrOf (sI 4)⟩ := by
  have hrdx := hS.rdx
  have hrbp := hS.rbp
  have h16 : cellAddr 4 A b + 16#64 = cellAddr 4 A (b + 4) := by
    simp only [cellAddr]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  show Eventually _ _ (Kraken.MachineState.mk s (synProg.toExecutable.addrOf 21))
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (b + 4 = E) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrdx, hrbp, ofNat_toNat_bv]
    rw [BitVec.add_comm 16#64, h16, sub_beq_zero]
    by_cases h : b + 4 = E
    · subst h; simp
    · simp only [h, decide_false, decide_eq_false_iff_not]
      rw [cellAddr_inj A hE (by omega)]; omega
  sym =>
  kstep 1
  tactic =>
  have hS' := hS
  by_cases h : b + 4 = E
  · simp only [hcnd, decide_eq_true h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine .done _ (Or.inl ⟨h, rfl, ⟨?_, hS.rbp, hS.r13, hS.r8, hS.mem⟩⟩)
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrdx]
    rw [BitVec.add_comm, h16]
  · simp only [hcnd, decide_eq_false h, Bool.not_false, ↓reduceIte]
    refine .done _ (Or.inr ⟨by omega, rfl, ⟨?_, hS.rbp, hS.r13, hS.r8, hS.mem⟩⟩)
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrdx]
    rw [BitVec.add_comm, h16]

/-- **The whole loop, entered at any copy `c0`** (the dispatch's target): with `rdx` at cell
`b` (so copy `c0` reads cell `b + c0`) and `E = b + 4 (k + 1)`, the loop leaves at the trap
(25) having counted the matches among cells `b + c0, …, E - 1`. Induction on the iterations. -/
theorem loop_from (A : BitVec 64) (w : Nat → Nat) (N : Nat) (R : Mem 64 → Prop) (key E : Nat)
    (hEN : E ≤ N) (hE : E < 2 ^ 60) (hw : ∀ j < N, w j < 2 ^ 31) (hkey : key < 2 ^ 31) :
    ∀ (k b c0 cnt : Nat), c0 < 4 → b + 4 * (k + 1) = E → ∀ (s : MachineData),
    CS A w N R key E b cnt s →
    Eventually (step1 synProg.toExecutable) (fun m =>
      m.pc = synProg.toExecutable.addrOf 25 ∧
      CS A w N R key E E (cnt + cntR w key (b + c0) (E - (b + c0))) m.data)
      ⟨s, synProg.toExecutable.addrOf (sI c0)⟩ := by
  intro k
  induction k with
  | zero =>
    intro b c0 cnt hc0 hbE s hS
    refine eventually_trans _ _ _ _ (copies_from A w N R key E b (by omega) hw hkey (4 - c0) c0
      cnt (by omega) s hS) fun m ⟨hpc, hm⟩ => ?_
    obtain ⟨d, pc⟩ := m
    dsimp only at hpc hm; subst hpc
    refine eventually_trans _ _ _ _ (end_step A w N R key E b _ (by omega) hE d hm) ?_
    rintro m (⟨_, hpc, hm'⟩ | ⟨h, _, _⟩)
    · refine .done _ ⟨hpc, ?_⟩
      rw [show E - (b + c0) = 4 - c0 by omega]; rw [show b + 4 = E by omega] at hm'; exact hm'
    · omega
  | succ k ih =>
    intro b c0 cnt hc0 hbE s hS
    refine eventually_trans _ _ _ _ (copies_from A w N R key E b (by omega) hw hkey (4 - c0) c0
      cnt (by omega) s hS) fun m ⟨hpc, hm⟩ => ?_
    obtain ⟨d, pc⟩ := m
    dsimp only at hpc hm; subst hpc
    refine eventually_trans _ _ _ _ (end_step A w N R key E b _ (by omega) hE d hm) ?_
    rintro m (⟨h, _, _⟩ | ⟨_, hpc, hm'⟩)
    · omega
    · obtain ⟨d', pc'⟩ := m
      dsimp only at hpc hm'; subst hpc
      refine eventually_trans _ _ _ _ (ih (b + 4) 0 _ (by omega) (by omega) d' hm') fun m ⟨hpc, hm⟩ => .done _ ⟨hpc, ?_⟩
      have e : E - (b + c0) = (4 - c0) + (E - (b + 4 + 0)) := by omega
      rw [e, cntR_add, show b + c0 + (4 - c0) = b + 4 + 0 by omega, ← Nat.add_assoc]
      exact hm
end
end Track4.Sp.Fn.T3Unroll
#print axioms Track4.Sp.Fn.T3Unroll.copy_step
#print axioms Track4.Sp.Fn.T3Unroll.copies_from
#print axioms Track4.Sp.Fn.T3Unroll.end_step
#print axioms Track4.Sp.Fn.T3Unroll.loop_from
#print axioms Track4.Sp.Fn.T3Unroll.synProg_blk_all
#print axioms Track4.Sp.Fn.T3Unroll.synProg_lbl_all
#print axioms Track4.Sp.Fn.T3Unroll.synProg_lbl
#print axioms Track4.Sp.Fn.T3Unroll.cntR_add
