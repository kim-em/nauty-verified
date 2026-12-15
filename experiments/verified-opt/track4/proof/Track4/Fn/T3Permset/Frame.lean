import Track4.Fn.T3Permset.Prog
import Track4.Fn.T3Permset.Bits
import Track4.Fn.KStep
import Kraken.Tactics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `t3_permset`: what the body keeps, and the memory (Tier A, any layout)

`pmProg` is `chunk068` (`t3_permset`, 40 directives). Indices: 0..4 the entry (`test %edx, %edx;
jle .Lpm_old`; `r9 = m`, `r8 = set2 + m`, `rdx = set2`), 5 `.Lpm_zero` (6..9), 10..12 the word
loop's set-up (`rdi = set1 + m`, `r9 = -m`, `r11 = perm`), 13 `.Lpm_word` (14..16), 17 `.Lpm_bits`
(18..32), 33 `.Lpm_next` (34..36), 37 `ret`, 38 `.Lpm_old` (39 `jmp` to gcc's `permset`, not taken
since `m > 0`).

`t3_permset` uses no stack: the memory is the caller's view `RetCell ra r ⋆ (Reserve 48 r ⋆ ·)`
throughout, and only `set2`'s `m` cells change. The only stores are `movq $0, (%rdx)` to cell `j`
of `set2` (`j < m`) and `orq %r8, (%rdx)` to cell `v / 64` of `set2` (`v = perm[u] < n ≤ 64 m`).
-/

namespace Track3.Permset

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr words arrInt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- The caller's memory, `set2`'s cells `vs2` (the words `words w2` once cleared). -/
abbrev RestV (R : Mem 64 → Prop) (p1 p2 pp : BitVec 64) (w1 : Nat → BitVec 64)
    (vs2 : Nat → Int) (perm : Array Nat) (M n : Nat) : Mem 64 → Prop :=
  CellsAt 8 p1 (words w1) M ⋆ (CellsAt 8 p2 vs2 M ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))

/-- What every block keeps: stack pointer, direction flag, callee-saved registers, rom, `rsi`
(`set2`), and the memory. -/
structure Fx (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 : Nat → BitVec 64) (vs2 : Nat → Int) (perm : Array Nat) (M n : Nat) (s : MachineData) :
    Prop where
  rsp : s.regs.rsp = t.regs.rsp
  df : s.df = false
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  rom : s.rom = t.rom
  rsi : s.regs.rsi.toBitVec = p2
  mem : s.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 48 t.regs.rsp.toBitVec ⋆
    RestV R p1 p2 pp w1 vs2 perm M n)

theorem Fx.of_eq {t : MachineData} {R : Mem 64 → Prop} {ra : Int64} {p1 p2 pp : BitVec 64}
    {w1 : Nat → BitVec 64} {vs2 : Nat → Int} {perm : Array Nat} {M n : Nat} {s : MachineData}
    (h : Fx t R ra p1 p2 pp w1 vs2 perm M n s) (s' : MachineData)
    (e1 : s'.regs.rsp = s.regs.rsp) (e2 : s'.df = s.df) (e3 : s'.regs.rbx = s.regs.rbx)
    (e4 : s'.regs.rbp = s.regs.rbp) (e5 : s'.regs.r12 = s.regs.r12)
    (e6 : s'.regs.r13 = s.regs.r13) (e7 : s'.regs.r14 = s.regs.r14)
    (e8 : s'.regs.r15 = s.regs.r15) (e9 : s'.rom = s.rom) (e10 : s'.regs.rsi = s.regs.rsi)
    (e11 : s'.dmem = s.dmem) : Fx t R ra p1 p2 pp w1 vs2 perm M n s' :=
  ⟨e1.trans h.rsp, e2.trans h.df, e3.trans h.rbx, e4.trans h.rbp, e5.trans h.r12,
    e6.trans h.r13, e7.trans h.r14, e8.trans h.r15, e9.trans h.rom, e10 ▸ h.rsi, e11 ▸ h.mem⟩

/-! ## Loads and stores -/

theorem ld_p1 {m : Mem 64} {r : BitVec 64} {ra : Int64} {R : Mem 64 → Prop}
    {p1 p2 pp : BitVec 64} {w1 : Nat → BitVec 64} {vs2 : Nat → Int} {perm : Array Nat}
    {M n : Nat} (h : m =⋆ RetCell ra r ⋆ (Reserve 48 r ⋆ RestV R p1 p2 pp w1 vs2 perm M n))
    {i : Nat} (hi : i < M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words w1 i)).At (cellAddr 8 p1 i)) ⋆ F :=
  CellsAt.load₃ h hi

theorem ld_pp {m : Mem 64} {r : BitVec 64} {ra : Int64} {R : Mem 64 → Prop}
    {p1 p2 pp : BitVec 64} {w1 : Nat → BitVec 64} {vs2 : Nat → Int} {perm : Array Nat}
    {M n : Nat} (h : m =⋆ RetCell ra r ⋆ (Reserve 48 r ⋆ RestV R p1 p2 pp w1 vs2 perm M n))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt perm i)).At (cellAddr 4 pp i)) ⋆ F := by
  have e : (RetCell ra r ⋆ (Reserve 48 r ⋆ RestV R p1 p2 pp w1 vs2 perm M n)) =
      (CellsAt 4 pp (arrInt perm) n ⋆ (RetCell ra r ⋆ (Reserve 48 r ⋆
        (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 8 p2 vs2 M ⋆ R))))) := by unfold RestV; ac_rfl
  rw [e] at h
  exact CellsAt.load h hi

/-- `set2`'s cells in front. -/
theorem p2_split {m : Mem 64} {r : BitVec 64} {ra : Int64} {R : Mem 64 → Prop}
    {p1 p2 pp : BitVec 64} {w1 : Nat → BitVec 64} {vs2 : Nat → Int} {perm : Array Nat}
    {M n : Nat} (h : m =⋆ RetCell ra r ⋆ (Reserve 48 r ⋆ RestV R p1 p2 pp w1 vs2 perm M n)) :
    m =⋆ CellsAt 8 p2 vs2 M ⋆ (RetCell ra r ⋆ (Reserve 48 r ⋆
      (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R)))) := by
  have e : (RetCell ra r ⋆ (Reserve 48 r ⋆ RestV R p1 p2 pp w1 vs2 perm M n)) =
      (CellsAt 8 p2 vs2 M ⋆ (RetCell ra r ⋆ (Reserve 48 r ⋆
        (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))))) := by unfold RestV; ac_rfl
  rw [e] at h; exact h

theorem p2_join {m : Mem 64} {r : BitVec 64} {ra : Int64} {R : Mem 64 → Prop}
    {p1 p2 pp : BitVec 64} {w1 : Nat → BitVec 64} {vs2 : Nat → Int} {perm : Array Nat}
    {M n : Nat} (h : m =⋆ CellsAt 8 p2 vs2 M ⋆ (RetCell ra r ⋆ (Reserve 48 r ⋆
      (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))))) :
    m =⋆ RetCell ra r ⋆ (Reserve 48 r ⋆ RestV R p1 p2 pp w1 vs2 perm M n) := by
  have e : (RetCell ra r ⋆ (Reserve 48 r ⋆ RestV R p1 p2 pp w1 vs2 perm M n)) =
      (CellsAt 8 p2 vs2 M ⋆ (RetCell ra r ⋆ (Reserve 48 r ⋆
        (CellsAt 8 p1 (words w1) M ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))))) := by unfold RestV; ac_rfl
  rw [e]; exact h

/-- The return address. -/
theorem ld_ret {m : Mem 64} {r : BitVec 64} {ra : Int64} {Q : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 48 r ⋆ Q)) : ∃ F, m =⋆ RetCell ra r ⋆ F := ⟨_, h⟩

/-- Back to the caller's view after `ret`. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {Q : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 48 r ⋆ Q)) : m =⋆ Owned 8 r ⋆ (Reserve 48 r ⋆ Q) :=
  sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h

end Track3.Permset
