import Track4.Sp.Lib.Nauty
import Track4.Sparse.All
import Track4.Contract
import NautyVerified.Spec.Fmptn
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `cheapautom`

`cheapautom(ptn, level, digraph, n)` (nauty.c): for an undirected graph (`digraph = 0`),
whether the partition at `level` (cell ends are the positions `i` with `ptn[i] ≤ level`) is
"cheap": with `k` the number of cells and `nnt` the number of nontrivial ones, `k ≤ nnt + 1` or
`k ≤ 4`. The result is HexGraphIso's `cheapautom ptn level n`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

/-- `cheapautom`, decoded from the sparse ELF (chunk 50, 0x409530..0x4095b0). -/
def cheapautomProg : Program := [
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L409597"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L409598"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40954f") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6))),
  (Kraken.Directive.label "L409548"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.le) "L40957f"))),
  (Kraken.Directive.label "L40954f"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L409548"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 7))),
  (Kraken.Directive.label "L409568"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.l) "L409568"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40954f"))),
  (Kraken.Directive.label "L40957f"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmovcc (CondCode.l) (Reg.low (Reg64.r9) (Width.W32)) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  (Kraken.Directive.label "L40958f"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W8) (Operation.setcc (CondCode.le) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8)))))),
  (Kraken.Directive.label "L409597"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.label "L409598"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40958f") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 11))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 2)))]

/-! ## HexGraphIso's loop -/

open Hex.GraphIso.Nauty (cellEnd)

/-- The returned boolean, from `cheapautom.go`'s result. -/
def cheapRes (r : Nat × Nat) : Bool := decide (r.1 ≤ max (r.2 + 1) 4)

namespace Cheap

theorem go_ge {ptn : Array Nat} {level f i k nnt : Nat} (h : ptn.size ≤ i) :
    Hex.GraphIso.Nauty.cheapautom.go ptn level f i k nnt = (k, nnt) := by
  cases f <;> simp [Hex.GraphIso.Nauty.cheapautom.go, Nat.not_lt.2 h]

theorem go_le {ptn : Array Nat} {level f i k nnt : Nat} (h : i < ptn.size)
    (hle : ptn[i]! ≤ level) :
    Hex.GraphIso.Nauty.cheapautom.go ptn level (f + 1) i k nnt =
      Hex.GraphIso.Nauty.cheapautom.go ptn level f (i + 1) (k - 1) nnt := by
  simp only [getElem!_pos ptn i h] at hle
  simp [Hex.GraphIso.Nauty.cheapautom.go, h, Nat.not_lt.2 hle]

theorem go_gt {ptn : Array Nat} {level f i k nnt : Nat} (h : i < ptn.size)
    (hgt : level < ptn[i]!) :
    Hex.GraphIso.Nauty.cheapautom.go ptn level (f + 1) i k nnt =
      Hex.GraphIso.Nauty.cheapautom.go ptn level f (cellEnd ptn level (i + 1) + 1) (k - 1)
        (nnt + 1) := by
  simp only [getElem!_pos ptn i h] at hgt
  simp [Hex.GraphIso.Nauty.cheapautom.go, h, hgt]

end Cheap

theorem cheapRes_eq (ptn : Array Nat) (level n : Nat) :
    cheapRes (Hex.GraphIso.Nauty.cheapautom.go ptn level n 0 n 0) =
      Hex.GraphIso.Nauty.cheapautom ptn level n := by
  simp only [cheapRes, Hex.GraphIso.Nauty.cheapautom]
  generalize Hex.GraphIso.Nauty.cheapautom.go ptn level n 0 n 0 = r
  obtain ⟨k, nnt⟩ := r
  simp only [decide_eq_decide]; omega

namespace Cheap

/-- The final state: returned to `ra` under the SysV convention with `eax` the boolean `b`
and memory unchanged. -/
def CheapDone (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (b : Bool)
    (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 0 R ra t st.data ∧
  st.data.regs.rax.toBitVec.setWidth 32 = (if b then 1#32 else 0#32) ∧ st.data.dmem = t.dmem

section Blocks
variable [WellFormedLayout cheapautomProg]

variable {t : MachineData} {R : Mem 64 → Prop} {ra : Int64}
  (hcall : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ R))
include hcall

/-- `L40912f: xor %eax, %eax; cmp %r9d, %r8d; setle %al; ret`. -/
theorem fin_spec (k q : Nat) (hk : k < 2^31) (hq : q < 2^31) (s : MachineData) (hf : Frame t s)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 q) :
    Eventually (step1 cheapautomProg.toExecutable) (CheapDone t R ra (decide (k ≤ q)))
      ⟨s, cheapautomProg.toExecutable.addrOf 35⟩ := by
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  have hm : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ R) := by rw [hdmem, hrsp]; exact hcall
  sym => kstep 3; tactic =>
  rename_i v2 _ v _
  have hv2 : v2 = 0#32 := by simp (config := { zetaDelta := true })
  have hv : v = BitVec.ofNat 32 k - BitVec.ofNat 32 q := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr8, hr9]
  clear_value v v2
  subst hv hv2
  simp only [ofNat32_toNat, hr8, hr9]
  simp only [cond_le32]
  simp only [toInt_ofNat32 hk, toInt_ofNat32 hq, Int.ofNat_le]
  sym => kstep 1; tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, hsaved, ?_⟩, ?_, hdmem⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) [hrsp]
  · exact hdmem ▸ Owned.intro hcall (Int.toBytes_length _ _)
  · by_cases h : k ≤ q <;> simp [h] <;> decide

/-- `L40911f: add $1, %r9d; mov $4, %eax; cmp %eax, %r9d; cmovl %eax, %r9d`, then `fin_spec`. -/
theorem exit_spec (k nnt : Nat) (hk : k < 2^31) (hn : nnt + 1 < 2^31) (s : MachineData)
    (hf : Frame t s)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 nnt) :
    Eventually (step1 cheapautomProg.toExecutable)
      (CheapDone t R ra (decide (k ≤ max (nnt + 1) 4)))
      ⟨s, cheapautomProg.toExecutable.addrOf 30⟩ := by
  sym => kstep 4; tactic =>
  rename_i v
  have hv : v = BitVec.ofNat 32 (max (nnt + 1) 4) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr9]
    rw [setWidth_setWidth32, one_add_ofNat32]
    have hc := cond_l32 (BitVec.ofNat 32 (nnt + 1)) 4#32
    simp only [show (4#32).toInt = 4 from rfl] at hc
    rw [hc, toInt_ofNat32 hn]
    simp only [decide_eq_true_eq]
    split <;> (congr 1; omega)
  clear_value v; subst hv
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  refine fin_spec hcall k (max (nnt + 1) 4) hk (by omega) _ ?_ ?_ ?_
  · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · simpa using hr8
  · simp

omit hcall in
/-- The skip loop `L409108` (`while (ptn[++i] > level) {}`), at position `c` of a cell that
started at `i + 1`: it leaves `edx` at the cell's end. -/
theorem skip_spec {ptn : Array Nat} {level n : Nat} {p : BitVec 64} {R0 : Mem 64 → Prop}
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (CellsAt 4 p (arrInt ptn) n ⋆ R0)))
    (hsz : ptn.size = n) (hsm : ∀ x < n, ptn[x]! < 2^31) (hlast : ptn[n - 1]! ≤ level)
    (hn : n < 2^30) (hlev : level < 2^31) (i : Nat) (hi : i + 1 < n)
    {P : MachineState → Prop} (r : UInt64 × UInt64 × UInt64 × UInt64)
    (hk : ∀ s', Frame t s' → s'.regs.rdi.toBitVec = p →
      s'.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
      (s'.regs.rcx, s'.regs.r8, s'.regs.r9, s'.regs.rbx) = r →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (Hex.GraphIso.Nauty.cellEnd ptn level (i + 1)) →
      Eventually (step1 cheapautomProg.toExecutable) P ⟨s', cheapautomProg.toExecutable.addrOf 26⟩) :
    ∀ (d c : Nat) (s : MachineData), Hex.GraphIso.Nauty.cellEnd ptn level (i + 1) - c = d →
      i + 1 ≤ c → c ≤ Hex.GraphIso.Nauty.cellEnd ptn level (i + 1) → Frame t s →
      s.regs.rdi.toBitVec = p → s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
      s.regs.rax.toBitVec = BitVec.ofNat 64 c → (s.regs.rcx, s.regs.r8, s.regs.r9, s.regs.rbx) = r →
      (∀ x, i + 1 ≤ x → x < c → level < ptn[x]!) →
      Eventually (step1 cheapautomProg.toExecutable) P ⟨s, cheapautomProg.toExecutable.addrOf 21⟩ := by
  have hsp := NautyVerified.Spec.cellEnd_spec hsz hi hlast
  generalize Hex.GraphIso.Nauty.cellEnd ptn level (i + 1) = e at hsp hk ⊢
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro c s hd hc1 hce hf hrdi hrsi hrax hr hgt
  have hcn : c < n := by omega
  obtain ⟨F, hF⟩ := CellsAt.load₃ hmem hcn
  sym => kstep 2; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 (c + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax,
      one_add_ofNat64]
    rw [Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  clear_value v; subst hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size]
    rw [addr_succ_m4 _ c (by omega), hrdi, hf.2.2.2]
    exact hF
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hpc := hsm c hcn
  have hc : (st.sf != st.of) = decide (level < ptn[c]!) := by
    rw [← hst]
    simp only
    rw [cond_l32]
    simp only [ofNat32_toNat, hrsi, ofInt_ofBytes_toBytes 32 4 rfl, arrInt, toInt_ofInt32_nat hpc,
      toInt_ofNat32 hlev, Int.ofNat_lt]
  sym => kstep 1; tactic =>
  simp only [hc]
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  by_cases hlt : level < ptn[c]!
  · have hce' : c < e := by
      rcases Nat.lt_or_ge c e with h | h
      · exact h
      · have : c = e := by omega
        subst this; omega
    simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ih (e - (c + 1)) (by omega) (c + 1) _ rfl (by omega) (by omega) ?_ hrdi hrsi rfl ?_ ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simpa using hr
    · intro x h1 h2
      by_cases hx : x = c
      · subst hx; exact hlt
      · exact hgt x h1 (by omega)
  · have hce' : c = e := by
      rcases Nat.lt_or_ge c e with h | h
      · exact absurd (hsp.2.2.2 c hc1 h) hlt
      · omega
    subst hce'
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hk _ ?_ hrdi hrsi (by simpa using hr) ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simp only [ofNat32_toNat, hrax, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega)]
      rw [BitVec.setWidth_eq, setWidth32_ofNat]

section
variable {ptn : Array Nat} {level n : Nat} {p : BitVec 64} {R0 : Mem 64 → Prop}
  (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (CellsAt 4 p (arrInt ptn) n ⋆ R0)))
  (hsz : ptn.size = n) (hsm : ∀ x < n, ptn[x]! < 2^31) (hlast : ptn[n - 1]! ≤ level)
  (hn : n < 2^30) (hlev : level < 2^31)
include hmem hsz hsm hlast hn hlev

omit hcall in
/-- The loop over positions, at `L4090ef` with `edx = i`, `r8d = k`, `r9d = nnt`: it ends with
`cheapautom.go`'s result (for any fuel `f ≥ n - i`). -/
theorem loop_spec : ∀ (d i k nnt : Nat) (s : MachineData), n - i = d → i < n → n - i ≤ k →
    k ≤ n → nnt ≤ i → Frame t s → s.regs.rdi.toBitVec = p →
    s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
    s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 i →
    s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 k →
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 nnt →
    ∀ f, n - i ≤ f →
    Eventually (step1 cheapautomProg.toExecutable)
      (CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R0) ra
        (cheapRes (Hex.GraphIso.Nauty.cheapautom.go ptn level f i k nnt)))
      ⟨s, cheapautomProg.toExecutable.addrOf 13⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro i k nnt s hd hi hk1 hk2 hnnt hf hrdi hrsi hrcx hrdx hr8 hr9 f hfu
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨F, hF⟩ := CellsAt.load₃ hmem hi
  have hpi := hsm i hi
  sym => kstep 2; tactic =>
  rename_i vk _
  have hvk : vk = BitVec.ofNat 32 (k - 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr8]
    exact ofNat32_sub_one k (by omega)
  clear_value vk
  subst hvk
  simp only [ofNat32_toNat, hrdx, signExtend_ofNat32' (show i < 2^31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size]
    rw [hrdi, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), addr_4 _ i (by omega),
      hf.2.2.2]
    exact hF
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hc : (st.sf == st.of) = decide (ptn[i]! ≤ level) := by
    rw [← hst]
    simp only
    rw [cond_ge32]
    simp only [ofNat32_toNat, hrsi, ofInt_ofBytes_toBytes 32 4 rfl, arrInt, toInt_ofInt32_nat hpi,
      toInt_ofNat32 hlev, Int.ofNat_le]
  sym => kstep 1; tactic =>
  simp only [hc]
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  by_cases hle : ptn[i]! ≤ level
  · simp only [hle, decide_true, ↓reduceIte]
    rw [go_le (hsz ▸ hi) hle]
    sym => kstep 3; tactic =>
    rename_i vi _ vc _
    have hvi : vi = BitVec.ofNat 32 (i + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]
      exact one_add_ofNat32 i
    clear_value vi; subst hvi
    have hvc : vc = BitVec.ofNat 32 n - BitVec.ofNat 32 (i + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrcx,
        setWidth_setWidth32]
    clear_value vc; subst hvc
    simp only [ofNat32_toNat, hrcx, BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32]
    simp only [cond_le32]
    simp only [toInt_ofNat32 (show n < 2^31 by omega), toInt_ofNat32 (show i + 1 < 2^31 by omega),
      Int.ofNat_le]
    by_cases hend : n ≤ i + 1
    · simp only [hend, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [go_ge (by omega)]
      refine exit_spec hmem (k - 1) nnt (by omega) (by omega) _ ?_ ?_ ?_
      · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
      · simp
      · simpa using hr9
    · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine ih (n - (i + 1)) (by omega) (i + 1) (k - 1) nnt _ rfl (by omega) (by omega)
        (by omega) (by omega) ?_ (by simpa using hrdi) (by simpa using hrsi) (by simpa using hrcx)
        ?_ ?_ ?_ f (by omega)
      · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
      · simp
      · simp
      · simpa using hr9
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hgt : level < ptn[i]! := by omega
    rw [go_gt (hsz ▸ hi) hgt]
    have hi1 : i + 1 < n := by
      rcases Nat.lt_or_ge (i + 1) n with h | h
      · exact h
      · have : i = n - 1 := by omega
        subst this; omega
    sym => kstep 2; tactic =>
    rename_i vi _
    have hvi : vi = BitVec.ofNat 32 (i + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]
      exact one_add_ofNat32 i
    clear_value vi; subst hvi
    have hsp := NautyVerified.Spec.cellEnd_spec hsz hi1 hlast
    sym => kstep 1; tactic =>
    refine skip_spec hmem hsz hsm hlast hn hlev i hi1 _ ?_ _ (i + 1) _ rfl (Nat.le_refl _) hsp.1 ?_
      (by simpa using hrdi) (by simpa using hrsi) ?_ rfl (fun x h1 h2 => by omega)
    · intro s' hf' hrdi' hrsi' hr' hrdx'
      simp only [Prod.mk.injEq] at hr'
      obtain ⟨hrcx', hr8', hr9', -⟩ := hr'
      generalize cellEnd ptn level (i + 1) = e at hsp hrdx' ⊢
      sym => kstep 4; tactic =>
      rename_i ve _ vn _ vc _
      have hve : ve = BitVec.ofNat 32 (e + 1) := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx']
        exact one_add_ofNat32 e
      clear_value ve; subst hve
      have hvn : vn = BitVec.ofNat 32 (nnt + 1) := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr9', hr9]
        exact one_add_ofNat32 nnt
      clear_value vn; subst hvn
      have hvc : vc = BitVec.ofNat 32 n - BitVec.ofNat 32 (e + 1) := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrcx',
          hrcx, setWidth_setWidth32]
      clear_value vc; subst hvc
      simp only [ofNat32_toNat, hrcx', hrcx, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        setWidth_setWidth32]
      simp only [cond_g32]
      simp only [toInt_ofNat32 (show n < 2^31 by omega), toInt_ofNat32 (show e + 1 < 2^31 by omega),
        Int.ofNat_lt]
      obtain ⟨hrsp', hdf', hsaved', hdmem'⟩ := hf'
      by_cases hmore : e + 1 < n
      · simp only [hmore, decide_true, ↓reduceIte]
        sym => kstep 0; tactic =>
        refine ih (n - (e + 1)) (by omega) (e + 1) (k - 1) (nnt + 1) _ rfl hmore (by omega)
          (by omega) (by omega) ?_ (by simpa using hrdi') (by simpa using hrsi')
          (by simpa [hrcx'] using hrcx) ?_ ?_ ?_ f (by omega)
        · simp [Frame, SavedRegs, hrsp', hdf', hdmem', hsaved']
        · simp
        · simp [hr8']
        · simp
      · simp only [hmore, decide_false, Bool.false_eq_true, ↓reduceIte]
        sym => kstep 0; tactic =>
        rw [go_ge (by omega)]
        refine exit_spec hmem (k - 1) (nnt + 1) (by omega) (by omega) _ ?_ ?_ ?_
        · simp [Frame, SavedRegs, hrsp', hdf', hdmem', hsaved']
        · simp [hr8']
        · simp
    · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32]
      exact signExtend_ofNat32' (by omega)

end

end Blocks
end Cheap

open Cheap in
/-- **Functional correctness of gcc's `cheapautom`**, for any placement of the code. Called
under the SysV convention with `rdi` pointing at the `int` array `ptn` (`n` entries), `esi = level`,
`edx = digraph = 0` and `ecx = n`, it returns to `ra` with the callee-saved registers, stack and
memory intact, and `eax` is HexGraphIso's `cheapautom ptn level n` (1 or 0). -/
theorem cheapautom_spec [WellFormedLayout cheapautomProg] (ptn : Array Nat) (level n : Nat)
    (p : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = p)
    (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hsz : ptn.size = n) (hsm : ∀ x < n, ptn[x]! < 2^31) (hlast : ptn[n - 1]! ≤ level)
    (hn : n < 2^30) (hlev : level < 2^31) :
    Eventually (step1 cheapautomProg.toExecutable)
      (CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R) ra (Hex.GraphIso.Nauty.cheapautom ptn level n))
      ⟨t, cheapautomProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  rw [← cheapRes_eq]
  have hf : Frame t t := ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  sym => kstep 3; tactic =>
  rename_i v3 _ v1 _
  have hv1 : v1 = 0#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx,
      BitVec.and_self]
  clear_value v1; subst hv1
  simp only [show (!(0#32 == BitVec.zero 32)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 1; tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrcx,
      BitVec.and_self]
  clear_value vc; subst hvc
  have hmsb : (BitVec.ofNat 32 n).msb = false := msb_ofNat32 (by omega)
  simp only [hmsb]
  sym => kstep 1; tactic =>
  by_cases hn0 : n = 0
  · subst hn0
    simp only [show (false || BitVec.ofNat 32 0 == BitVec.zero 32) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 3; tactic =>
    have hres : cheapRes (Hex.GraphIso.Nauty.cheapautom.go ptn level 0 0 0 0) = decide (0 ≤ 4) := by
      rw [go_ge (by omega)]; rfl
    rw [hres]
    refine fin_spec hmem 0 4 (by omega) (by omega) _ ?_ ?_ ?_
    · simp [Frame, SavedRegs, hdf]
    · simp only [setWidth_setWidth32]
      show BitVec.ofNat 32 t.regs.rcx.toBitVec.toNat = _
      rw [BitVec.ofNat_toNat]; exact hrcx
    · simp
  · have hz : (false || BitVec.ofNat 32 n == BitVec.zero 32) = false := by
      simp only [Bool.false_or, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro h
      have := congrArg BitVec.toNat h
      simp at this; omega
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 3; tactic =>
    rename_i v9 _
    have hv9 : v9 = 0#32 := by simp (config := { zetaDelta := true })
    clear_value v9; subst hv9
    refine Cheap.loop_spec hmem hsz hsm hlast hn hlev n 0 n 0 _ (by omega) (by omega) (by omega)
      (Nat.le_refl _) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ n (by omega)
    · simp [Frame, SavedRegs, hdf]
    · exact hrdi
    · exact hrsi
    · exact hrcx
    · simpa using hrdx
    · simp only [setWidth_setWidth32]
      show BitVec.ofNat 32 t.regs.rcx.toBitVec.toNat = _
      rw [BitVec.ofNat_toNat]; exact hrcx
    · simp

/-- The decoded `cheapautom` is the sparse ELF's chunk 50. -/
theorem chunk050_eq : chunk050 = cheapautomProg := by decide

/-- `cheapautom_spec` for the sparse image's own `cheapautom` chunk, under any layout. -/
theorem chunk050_spec [WellFormedLayout chunk050] (ptn : Array Nat) (level n : Nat)
    (p : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = p)
    (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hsz : ptn.size = n) (hsm : ∀ x < n, ptn[x]! < 2^31) (hlast : ptn[n - 1]! ≤ level)
    (hn : n < 2^30) (hlev : level < 2^31) :
    Eventually (step1 chunk050.toExecutable)
      (Cheap.CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R) ra
        (Hex.GraphIso.Nauty.cheapautom ptn level n))
      ⟨t, chunk050.toExecutable.addrOf 0⟩ := by
  have key : ∀ (q : Program), q = cheapautomProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (Cheap.CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R) ra
          (Hex.GraphIso.Nauty.cheapautom ptn level n))
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact cheapautom_spec ptn level n p R ra t hcall hrdi hrsi hrdx hrcx hsz hsm hlast hn hlev
  exact key chunk050 chunk050_eq

/-- `cheapautom`'s entry in the sparse image. -/
noncomputable def sparseCheapautom : Int64 := sparseProg.toExecutable.addrOf 9394

/-- `cheapautom` in the sparse image (`ptn` an `int` array of `n` entries, `digraph = 0`). It
makes no system call and leaves the operating system alone; `eax` is `cheapautom ptn level n`. -/
theorem sparse_cheapautom_spec (ptn : Array Nat) (level n : Nat) (p : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseCheapautom ra
      (fun _ t => SysV.Call 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t ∧ t.regs.rdi.toBitVec = p ∧
        t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
        t.regs.rdx.toBitVec.setWidth 32 = 0#32 ∧
        t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
        ptn.size = n ∧ (∀ x < n, ptn[x]! < 2^31) ∧ ptn[n - 1]! ≤ level ∧
        n < 2^30 ∧ level < 2^31)
      (fun os t os' s => os' = os ∧ SysV.Ret 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t s ∧
        s.regs.rax.toBitVec.setWidth 32 =
          (if Hex.GraphIso.Nauty.cheapautom ptn level n then 1#32 else 0#32) ∧
        s.dmem = t.dmem) := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ => ?_
  rw [sparseImage_exe, sparseCheapautom, ← show (letI := chunk050_WF;
    chunk050.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 9394 from chunk050_addrOf 0
    (by omega)]
  exact chunk050_eventually (@chunk050_spec chunk050_WF ptn level n p R ra t h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10)

end Track4.Sp.Fn
