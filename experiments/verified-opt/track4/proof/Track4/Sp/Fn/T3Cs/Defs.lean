import Track4.Sp.Fn.RefineSg.StartB
import Track4.Sp.Fn.T3Cs.Prog
import Track4.Fn.KStep

/-!
# `t3s_cs`, part 2: the CELLSTART init's states

The CELLSTART init of `t3s_cs` (indices 19-114 of `csProg`) makes gcc's stores (`StartB`) in
gcc's order, with the singleton scan unrolled x4 when `i + 4 ≤ n` and the nontrivial-cell scan
x4 when `p + 4 < n`. The model is gcc's: `W1` (`work1` holds `starts` at every vertex written so
far) and `StartPure.IxInv`. The registers are gcc's `CsC` and, in full, `rdi = n` (the asm
compares indices with `rdi` in 64 bits).

* `CB starts i d` (the singleton scan: 25 `.Lcs_top`, 29 `.Lcs_s4` lane `d`, 52 `.Lcs_s1`):
  `rdx = i`, the cells before `i + d` done.
* `NT starts j` (69 `.Lcs_nt`): `ptn[j] > level`, `rdx = j`, `rax = lab[j]`, the cells before
  `j` done.
* `PH starts i p` (72 `.Lcs_p`): in the cell starting at `i`, the stores of `[i, p]` done,
  `rcx = p`, `ptn[x] > level` on `[i, p)`.
* `PG starts i p d` (78 + 4d, the cell lanes): as `PH` with the stores of `[i, p + d]` done and
  `ptn[x] > level` on `[i, p + d]`, `p + 4 < n`.
* `PE starts j` (105 `.Lcs_pe`): the cells before `j` done, `rcx = j - 1`.
-/

namespace Track4.Sp.Fn.T3Cs

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Fn.RefineSg

/-- Normalise the values `kstep` leaves (with extra rewrites). -/
macro "cnorm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp (config := { zetaDelta := true }) only
  [Nat.shiftRight_zero, Nat.zero_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Fn.ofInt_zero64,
    Track4.Fn.ofInt_disp_zero, BitVec.add_zero, Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_add_ofNat,
    show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 12) = 12#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, $ts,*])

/-- gcc's `CsC` with `rdi = n` in 64 bits. -/
structure CK (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData) : Prop where
  c : CsC t P lab ptn active numcells V q s
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 P.n

/-- The singleton scan: `rdx = i`, the cells before `i + d` done. -/
structure CB (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i d : Nat) (s : MachineData) : Prop where
  k : CK t P lab ptn active numcells V q s
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 i
  le : i + d ≤ P.n
  w1 : W1 P V lab starts (i + d)
  ix : IxInv (n := P.n) P.level lab ptn starts (i + d)
  ssz : starts.size = P.n

/-- `.Lcs_nt` (69): a nontrivial cell at `j`, `rax = lab[j]`. -/
structure NT (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (j : Nat) (s : MachineData) : Prop where
  b : CB t P lab ptn active numcells V q starts j 0 s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 lab[j]!
  lt : j < P.n
  pj : P.level < ptn[j]!

/-- The stores of a cell from `i`: `CELLSTART[lab[x]] = i` for `x ∈ [i, i + c)`. -/
abbrev cellFold (lab starts : Array Nat) (i c : Nat) : Array Nat :=
  (List.range' i c).foldl (fun s x => s.set! lab[x]! i) starts

/-- `.Lcs_p` (72): in the cell from `i`, `[i, p]` stored, `rcx = p`. -/
structure PH (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i p : Nat) (s : MachineData) : Prop where
  k : CK t P lab ptn active numcells V q s
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 i
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p
  ip : i ≤ p
  pn : p < P.n
  pi : P.level < ptn[i]!
  hlt : ∀ x, i ≤ x → x < p → P.level < ptn[x]!
  w1 : W1 P V lab (cellFold lab starts i (p + 1 - i)) (p + 1)
  ix : IxInv (n := P.n) P.level lab ptn starts i
  ssz : starts.size = P.n

/-- The cell lanes (78 + 4d): `[i, p + d]` stored, `ptn > level` on `[i, p + d]`. -/
structure PG (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i p d : Nat) (s : MachineData) : Prop where
  k : CK t P lab ptn active numcells V q s
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 i
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p
  ip : i ≤ p
  p4 : p + 4 < P.n
  hlt : ∀ x, i ≤ x → x ≤ p + d → P.level < ptn[x]!
  w1 : W1 P V lab (cellFold lab starts i (p + d + 1 - i)) (p + d + 1)
  ix : IxInv (n := P.n) P.level lab ptn starts i
  ssz : starts.size = P.n

/-- `.Lcs_pe` (105): the cells before `j` done, `rcx = j - 1`. -/
structure PE (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (j : Nat) (s : MachineData) : Prop where
  k : CK t P lab ptn active numcells V q s
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (j - 1)
  j0 : 0 < j
  jn : j ≤ P.n
  w1 : W1 P V lab starts j
  ix : IxInv (n := P.n) P.level lab ptn starts j
  ssz : starts.size = P.n

/-- The CELLSTART init's target: `jmp 0x40ad0b` at 62 or 110, with `S175`. -/
def CsT (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q : Array Nat) (A : Nat → Int64) (m : MachineState) : Prop :=
  (m.pc = A 63 + -17802 ∨ m.pc = A 111 + -17939) ∧
    ∃ V', S175 t P lab ptn active numcells V' q m.data

/-- `CsC` moves to a state with the same memory and the same registers it constrains. -/
theorem _root_.Track4.Sp.Fn.RefineSg.CsC.of_eq {t : MachineData} {P : RP} {lab ptn : Array Nat} {active : VSet P.n}
    {numcells : Nat} {V : BV} {q : Array Nat} {s s' : MachineData}
    (h : CsC t P lab ptn active numcells V q s) (e1 : s'.regs.rsp = s.regs.rsp)
    (e2 : s'.df = s.df) (e3 : s'.rom = s.rom) (e4 : s'.dmem = s.dmem)
    (e5 : s'.regs.r11 = s.regs.r11) (e6 : s'.regs.r14 = s.regs.r14) (e7 : s'.regs.r15 = s.regs.r15)
    (e8 : s'.regs.rsi = s.regs.rsi) (e9 : s'.regs.rdi = s.regs.rdi) (e10 : s'.regs.r12 = s.regs.r12) :
    CsC t P lab ptn active numcells V q s' :=
  ⟨⟨⟨by rw [e1]; exact h.at_.mach.rsp, by rw [e2]; exact h.at_.mach.df,
    ⟨by rw [e3]; exact h.at_.mach.rom.1, by rw [e4]; exact h.at_.mach.rom.2⟩⟩, h.at_.fr,
    by rw [e4]; exact h.at_.mem⟩, h.sv, by rw [e5]; exact h.r11, by rw [e6]; exact h.r14,
    by rw [e7]; exact h.r15, by rw [e8]; exact h.rsi, by rw [e9]; exact h.rdi, h.s08, h.s24, h.q,
    by rw [e10]; exact h.r12⟩

theorem cellFold_size (lab starts : Array Nat) (i c : Nat) :
    (cellFold lab starts i c).size = starts.size := foldl_size lab starts _ i

/-- The `S175` of a finished scan (`IxInv` at `n`). -/
theorem s175_of {t : MachineData} {P : RP} {lab ptn : Array Nat} {active : VSet P.n}
    {numcells : Nat} {V : BV} {q starts : Array Nat} {s : MachineData}
    (hc : CsC t P lab ptn active numcells V q s) (hw : W1 P V lab starts P.n)
    (hix : IxInv (n := P.n) P.level lab ptn starts P.n) :
    S175 t P lab ptn active numcells V q s :=
  ⟨hc, by rw [ix_done hix (Nat.le_refl _)]; exact hw⟩

end Track4.Sp.Fn.T3Cs
