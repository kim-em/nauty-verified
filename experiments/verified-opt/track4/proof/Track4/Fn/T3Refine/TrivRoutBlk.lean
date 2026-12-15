import Track4.Fn.T3Refine.RoutProg
import Track4.Fn.T3Refine.TrivRoutPure
import Track4.Lib.Unroll

/-!
# `t3_rout`: the out-step block, once for its three copies

`t3_rout` (chunk074, `t3routProg`) has three copies of the out-step's body (6 directives):
`movslq d(%r12,%rdx,4), %rax; movl %ecx, d(%r12,%rdx,4); movq %rax, %rcx; shrq $6, %rax;
movq (%rdi,%rax,8), %rbx; shlq %cl, %rbx` at directive `rI c` with displacement `rD c`:
copy 0 at 6 (`.Lro_2`, d = 0), copy 1 at 14 (d = -4), copy 2 at 27 (`.Lro_1`, d = 0).
`rout_blk_all` (one `decide +kernel`) says the program holds `rBlk c` at `rI c` for each copy;
`rout_blk` is the block's effect, proved once for every copy `c < 3` (`Lib/Unroll.lean`).

The block reads and writes `lab[j]`, `j = c2 - rQ c` (`rdx = c2`), stores the register `rcx`
(the held `lab[c1]`) there, and leaves the old `lab[j]` in `rcx`, its row bit in `rbx`'s sign.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)

set_option maxRecDepth 100000

/-- Copy `c`'s first directive. -/
def rI : Nat → Nat
  | 0 => 6 | 1 => 14 | _ => 27

/-- Copy `c`'s displacement (bytes). -/
def rD (c : Nat) : Int64 := if c = 1 then -4 else 0

/-- Copy `c`'s cell offset below `rdx` (`rD c = -4 rQ c`). -/
def rQ (c : Nat) : Nat := if c = 1 then 1 else 0

/-- The out-step body of copy `c`. -/
def rBlk (c : Nat) : List Directive := [
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 (rD c) })))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 (rD c) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (ShiftCountExpr.cl))))]

theorem rBlk_len (c : Nat) : (rBlk c).length = 6 := rfl

/-- **The fetch, once for all three copies.** -/
theorem rout_blk_all : ∀ c : Fin 3, ∀ i : Fin 6, t3routProg[rI c + i]? = (rBlk c)[i]? := by
  decide +kernel

theorem rout_blk (c i : Nat) (hc : c < 3) (hi : i < 6) :
    t3routProg[rI c + i]? = some ((rBlk c)[i]'(by rw [rBlk_len]; exact hi)) :=
  Track4.Unroll.fetch rout_blk_all rBlk_len c i hc hi

/-- The address of copy `c`'s cell: `r12 + 4 rdx + rD c` is `lab[c2 - rQ c]`. -/
theorem rout_addr (pl : BitVec 64) (c c2 j : Nat) (hc : c < 3) (hj : j + rQ c = c2)
    (h2 : c2 < 2 ^ 31) :
    cellAddr 4 pl j =
      pl + BitVec.ofInt 64 ((BitVec.ofNat 64 c2).toInt * ((4 : Nat) : Int)) +
        BitVec.ofInt 64 (rD c).toInt := by
  rw [idx_addrK 4 c2 (by omega), cellAddr]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · obtain rfl : c2 = j := by simp [rQ] at hj; omega
    rw [show BitVec.ofInt 64 (rD 0).toInt = 0#64 by decide, BitVec.add_zero]
  · obtain rfl : c2 = j + 1 := by simp [rQ] at hj; omega
    have h1 : BitVec.ofInt 64 (rD 1).toInt = -(4#64) := by decide
    have h2 : BitVec.ofNat 64 (4 * (j + 1)) = BitVec.ofNat 64 (4 * j) + 4#64 := by
      rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    rw [h1, h2, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]
  · obtain rfl : c2 = j := by simp [rQ] at hj; omega
    rw [show BitVec.ofInt 64 (rD 2).toInt = 0#64 by decide, BitVec.add_zero]

/-- `shlq %cl` then the sign (`tv_shl_msb` without the layout). -/
theorem rv_shl_msb (w : BitVec 64) (c : Nat) :
    (w <<< (c % 64)).msb = (w &&& ((1#64 <<< 63) >>> (c % 64)) != 0#64) := by
  have hk : c % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize c % 64 = k at hk ⊢
  have hm : (1#64 <<< 63) >>> k = BitVec.twoPow 64 (63 - k) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_twoPow,
      BitVec.getLsbD_one]
    rw [Bool.eq_iff_iff]; simp; omega
  rw [hm, BitVec.and_twoPow, BitVec.msb_shiftLeft, BitVec.getMsbD_eq_getLsbD]
  have hne : BitVec.twoPow 64 (63 - k) ≠ 0#64 := by
    intro h; have := congrArg (fun x => x.getLsbD (63 - k)) h
    simp [BitVec.getLsbD_twoPow] at this; omega
  by_cases hb : w.getLsbD (63 - k)
  · simp only [hb, decide_eq_true hk, Bool.true_and, ↓reduceIte]
    exact (bne_iff_ne.mpr hne).symm
  · simp [hb]

section
variable [WellFormedLayout t3routProg]

/-- Directive `k`'s address in `t3_rout`. -/
noncomputable abbrev oA (k : Nat) : Int64 := t3routProg.toExecutable.addrOf k

set_option maxHeartbeats 4000000 in
/-- **One out-step body, for every copy `c < 3`** (`j = c2 - rQ c`): `lab[j] := rcx`,
`rcx := old lab[j]`, `rbx`'s sign = the row bit of the old `lab[j]`. -/
theorem rout_blk_step (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) (hF : Fx P) (hv : v < P.n)
    (c : Nat) (hc : c < 3) (m : Nat → Int) (c2 j : Nat) (hj : j + rQ c = c2) (hc2 : c2 < P.n)
    (hmj : 0 ≤ m j ∧ m j < P.n) (X : Int) (hX : I32 X)
    (hb : TvC t P v { s0 with lab := m } fr cell1 cell2 next d)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofInt 64 X) :
    Eventually (step1 t3routProg.toExecutable)
      (fun q => q.pc = oA (rI c + 6) ∧
        TvC t P v { s0 with lab := upd m j X } fr cell1 cell2 next q.data ∧
        q.data.regs.rsi = d.regs.rsi ∧ q.data.regs.rdx = d.regs.rdx ∧
        q.data.regs.r11 = d.regs.r11 ∧
        q.data.regs.rcx.toBitVec = BitVec.ofNat 64 (m j).toNat ∧
        q.data.regs.rbx.toBitVec.msb = adj P.par v (m j).toNat)
      ⟨d, oA (rI c)⟩ := by
  have hn := hF.nlt
  have hjn : j < P.n := by simp only [rQ] at hj; split at hj <;> omega
  have ea := rout_addr P.pl c c2 j hc hj (by omega)
  obtain ⟨Fl, hl⟩ := lab_load hb.b.at_.mem hjn
  have hs := lab_store hb.b.at_.mem hjn X
  have hL : (m j).toNat < P.n := by omega
  have hLe : m j = ((m j).toNat : Int) := by omega
  have e5 := tv_sx_nat hLe (Nat.lt_trans hL (Nat.lt_trans hn (by decide)))
  -- `movslq d(%r12,%rdx,4), %rax`
  refine step_at (k := rI c) (by simpa using rout_blk c 0 hc (by omega)) ?_
  simp only [rBlk, List.getElem_cons_zero]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hl ?_
    tsimp
    rw [hb.b.mapT.r12, hrdx, ← ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  -- `movl %ecx, d(%r12,%rdx,4)`
  refine step_at (k := rI c + 1) (rout_blk c 1 hc (by omega)) ?_
  simp only [rBlk, List.getElem_cons_zero, List.getElem_cons_succ]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hl ?_
    tsimp
    rw [hb.b.mapT.r12, hrdx, ← ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hb.b.mapT.r12, hrdx, ← ea, hrcx, tv_lo32_val' hX]
  -- `movq %rax, %rcx`
  refine step_at (k := rI c + 1 + 1) (rout_blk c 2 hc (by omega)) ?_
  simp only [rBlk, List.getElem_cons_zero, List.getElem_cons_succ]
  sym =>
  kstep 0
  tactic =>
  -- `shrq $6, %rax`
  refine step_at (k := rI c + 1 + 1 + 1) (rout_blk c 3 hc (by omega)) ?_
  simp only [rBlk, List.getElem_cons_zero, List.getElem_cons_succ]
  sym =>
  kstep 0
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  have eax : (BitVec.ofNat 64 (m j).toNat).ushiftRight 6 = BitVec.ofNat 64 ((m j).toNat / 64) :=
    tv_shr6 (Nat.lt_trans hL (Nat.lt_trans hn (by decide)))
  sym => kstep 0; tactic =>
  -- `movq (%rdi,%rax,8), %rbx`
  have hwi : P.M * v + (m j).toNat / 64 < P.M * P.n := by
    have h1 := hF.nM
    have h2 : P.M * (v + 1) ≤ P.M * P.n := Nat.mul_le_mul_left _ hv
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have hMn : P.M * P.n ≤ 2 ^ 25 * 2 ^ 30 := Nat.mul_le_mul (by have := hF.Mlt; omega) (by omega)
  have hMv : 8 * (P.M * v) < 2 ^ 63 := by
    have : P.M * v ≤ P.M * P.n := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨Fg, hg⟩ := g_load hs hwi
  have eg := tv_gRow_addr P v ((m j).toNat / 64) (by omega) hMv
  refine step_at (k := rI c + 1 + 1 + 1 + 1) (rout_blk c 4 hc (by omega)) ?_
  simp only [rBlk, List.getElem_cons_zero, List.getElem_cons_succ]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp
    rw [hb.b.rdi, e5, eax, eg]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hWa : ((BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (wd P.gw (P.M * v + (m j).toNat / 64))))) <<<
      ((m j).toNat % 64)).msb = adj P.par v (m j).toNat := by
    rw [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, rv_shl_msb]
    simp only [adj, TP.par_g, TP.par_m, bit]
    rfl
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (wd P.gw (P.M * v + (m j).toNat / 64)))) = W at hWa ⊢
  clear hg eg
  -- `shlq %cl, %rbx`
  refine step_at (k := rI c + 1 + 1 + 1 + 1 + 1) (rout_blk c 5 hc (by omega)) ?_
  simp only [rBlk, List.getElem_cons_zero, List.getElem_cons_succ]
  sym =>
  kstep 0
  tactic =>
  rename_i cnt
  have hcnt : cnt = (m j).toNat % 64 := by
    simp only [cnt]
    rw [tv_cnt_eq, e5]; simp only [BitVec.toNat_ofNat]; omega
  clear_value cnt; subst hcnt
  have hTv : TvC t P v { s0 with lab := upd m j X } fr cell1 cell2 next
      { d with dmem := Mem.storeInt d.dmem (cellAddr 4 P.pl j) 4 X } :=
    ⟨hb.b.mem hs hb.b.at_.fix ⟨hb.b.loc.lc, hb.b.loc.hint, hb.b.loc.maxpos⟩ rfl rfl rfl rfl rfl
      rfl rfl rfl rfl, hb.r8, hb.r9, hb.r10⟩
  by_cases h0 : (m j).toNat % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    rw [h0, BitVec.shiftLeft_zero] at hWa
    refine .done _ ⟨rfl, hTv.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl,
      by tsimp; exact e5, by tsimp; exact hWa⟩
  · have hc0 : ((m j).toNat % 64 == 0) = false := by simpa using h0
    simp only [hc0, Bool.false_eq_true, ↓reduceIte, Nat.mod_lt _ (show 64 > 0 by omega)]
    sym => kstep 0; tactic =>
    split <;> (sym => kstep 0; tactic =>
      refine .done _ ⟨rfl, hTv.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        rfl, rfl, rfl, by tsimp; exact e5, by tsimp; exact hWa⟩)

end

end Track3.Refine
