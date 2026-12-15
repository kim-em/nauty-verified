import Track4.Fn.Harness.MainG

/-!
# `main` (chunk 0): the edge loop's body (`0x401168`..`0x4011b7`)

Between the second `nv_read` (`y`, in `rax`; `x` in `r14`) and the loop test, as `step1`
segments on chunk 0. With `M` in `r12` and the graph `g` in `r13`, words `W`:

* `b95_seg` (idx 95..100): `rcx = x M`, `rdx = x % 64`, `r8 = y / 64`.
* `b101_seg` (101): `rdx = bit[x % 64]` (`.rodata` at `0x40d080`, `use_load_rom`; needs
  `RomCells 8 mainBitA bitU 64 s.rom` and `Absent mainBitA 512 s.dmem`).
* `b102_seg` (102..107): `rcx = M x + y / 64`, `rax = y M`, `r8 = y % 64`.
* `b108_seg` (108): `r8 = bit[y % 64]`.
* `b109_seg` (109): word `M x + y / 64` or-ed with `r8` (`setEdge M W x y`).
* `b110_seg` (110..113): `rax = M y + x / 64`.
* `b114_seg` (114): word `M y + x / 64` or-ed with `rdx` (`setEdge M _ y x`).
* `b115_seg` (115..116): `cmp %ebp,%ebx; jne`: to `addrOf 117` when `k = ne`, else `addrOf 90`.

* `c90_seg` (90..91): `L401158: call nv_read` (x), return address `addrOf 92`.
* `c92_seg` (92..94): `ebp = k + 1`, `r14 = rax` (x), `call nv_read` (y), return `addrOf 95`.

`Keep s s'`: memory, flags `df`, `rom`, `rsp`, and the callee-saved registers unchanged.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit
open NautyVerified.Spec (bitAt)

/-- The edge loop's registers that a body segment keeps. -/
def Keep (s s' : MachineData) : Prop :=
  s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.rom = s.rom ∧ s'.regs.rsp = s.regs.rsp ∧
    s'.regs.rbx = s.regs.rbx ∧ s'.regs.rbp = s.regs.rbp ∧ s'.regs.r12 = s.regs.r12 ∧
    s'.regs.r13 = s.regs.r13 ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15

section SegH
attribute [local instance] chunk000_layout

theorem n_toNat {r : UInt64} {x : Nat} (h : r.toBitVec = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    r.toNat = x := by
  rw [← UInt64.toNat_toBitVec, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 95..100: `movslq %r14d,%rcx; mov %r14,%rdx; mov %eax,%r8d; imul %r12,%rcx;
and $0x3f,%edx; sar $6,%r8d`. -/
theorem b95_seg (s : MachineData) (x y M : Nat) (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) (hM : M < 2 ^ 16)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 x) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 y)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 M) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 101 ∧ Keep s st.data ∧
        st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (x * M) ∧
        st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (x % 64) ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 (y / 64))
      ⟨s, chunk000.toExecutable.addrOf 95⟩ := by
  have e14 := n_toNat hr14 (by omega)
  have eax := n_toNat hrax (by omega)
  have mx : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have my : y % 2 ^ 64 = y := Nat.mod_eq_of_lt (by omega)
  sym =>
  kstep 3
  tactic =>
  simp only [e14, eax, DN.sext_small (by omega : x < 2 ^ 31), zx_ofNat (by omega : y < 2 ^ 32)]
  sym =>
  kstep 1
  tactic =>
  rename_i vm _ _ _ _ _
  have hvm : vm = BitVec.ofNat 64 (x * M) := by
    simp (config := { zetaDelta := true }) only [hr12]
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]
  clear_value vm; subst hvm
  sym =>
  kstep 1
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (x % 64) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat, hr14]
    rw [mx, mx]; exact and63_ofNat32 x
  clear_value va; subst hva
  simp only [zx_ofNat (by omega : x % 64 < 2 ^ 32)]
  sym =>
  kstep 1
  tactic =>
  rename_i vs _ cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, show ((6 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, my, sar6_ofNat32 (by omega : y < 2 ^ 31),
    zx_ofNat (by omega : y / 64 < 2 ^ 32)]
  sym =>
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

section Rom
use_load_rom

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 101: `mov 0x40d080(,%rdx,8),%rdx`. -/
theorem b101_seg (s : MachineData) (c : Nat) (hc : c < 64)
    (hbit : RomCells 8 mainBitA bitU 64 s.rom) (habs : Absent mainBitA 512 s.dmem)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 102 ∧ Keep s st.data ∧
        st.data.regs.rax = s.regs.rax ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdx.toBitVec = bitAt c ∧ st.data.regs.r8 = s.regs.r8)
      ⟨s, chunk000.toExecutable.addrOf 101⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrdx]
    rw [mainBit_addr hc]
    exact loadInt_none (by decide) (habs (8 * c) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrdx]
    rw [mainBit_addr hc]
    exact hbit c hc
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 108: `mov 0x40d080(,%r8,8),%r8`. -/
theorem b108_seg (s : MachineData) (c : Nat) (hc : c < 64)
    (hbit : RomCells 8 mainBitA bitU 64 s.rom) (habs : Absent mainBitA 512 s.dmem)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 109 ∧ Keep s st.data ∧
        st.data.regs.rax = s.regs.rax ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r8.toBitVec = bitAt c)
      ⟨s, chunk000.toExecutable.addrOf 108⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hr8]
    rw [mainBit_addr hc]
    exact loadInt_none (by decide) (habs (8 * c) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hr8]
    rw [mainBit_addr hc]
    exact hbit c hc
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

end Rom

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 102..107: `movslq %r8d,%r8; add %r8,%rcx; mov %rax,%r8; cltq; and $0x3f,%r8d;
imul %r12,%rax`. -/
theorem b102_seg (s : MachineData) (x y M : Nat) (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) (hM : M < 2 ^ 16)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (x * M)) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 y)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (y / 64))
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 M) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 108 ∧ Keep s st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (y * M) ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (M * x + y / 64) ∧
        st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 (y % 64))
      ⟨s, chunk000.toExecutable.addrOf 102⟩ := by
  have e8 := n_toNat hr8 (by omega)
  have eax := n_toNat hrax (by omega)
  have my : y % 2 ^ 64 = y := Nat.mod_eq_of_lt (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [e8, DN.sext_small (by omega : y / 64 < 2 ^ 31)]
  sym =>
  kstep 1
  tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 64 (M * x + y / 64) := by
    simp (config := { zetaDelta := true }) only [hrcx, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; rw [Nat.mul_comm]; omega
  clear_value vc; subst hvc
  sym =>
  kstep 2
  tactic =>
  rename_i va
  have hva : va = BitVec.ofNat 64 y := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax]
  clear_value va; subst hva
  simp only [hrax, sw_ofNat, DN.sext_small (by omega : y < 2 ^ 31)]
  sym =>
  kstep 1
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (y % 64) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [my, my]; exact and63_ofNat32 y
  clear_value va; subst hva
  simp only [zx_ofNat (by omega : y % 64 < 2 ^ 32)]
  sym =>
  kstep 1
  tactic =>
  rename_i vm _ _ _ _ _
  have hvm : vm = BitVec.ofNat 64 (y * M) := by
    simp (config := { zetaDelta := true }) only [hr12]
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]
  clear_value vm; subst hvm
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem c8_addr (p : BitVec 64) (q : Nat) :
    cellAddr 8 p q = p + BitVec.ofNat 64 q * BitVec.ofInt 64 ((8 : Nat) : Int) := by
  rw [cellAddr, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega

theorem or_v (ws : Nat → BitVec 64) (i : Nat) (x : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (words ws i))) ||| x = ws i ||| x := by
  rw [words, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem or_words (W : Nat → BitVec 64) (i : Nat) (b : BitVec 64) :
    upd (words W) i (W i ||| b).toInt = words (fun w => if w = i then W i ||| b else W w) :=
  upd_words W i _

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 109: `or %r8,0x0(%r13,%rcx,8)`. -/
theorem b109_seg (s : MachineData) (g b : BitVec 64) (W : Nat → BitVec 64) (N i : Nat)
    (R : Mem 64 → Prop) (hi : i < N)
    (hm : s.dmem =⋆ CellsAt 8 g (words W) N ⋆ R) (hr13 : s.regs.r13.toBitVec = g)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i) (hr8 : s.regs.r8.toBitVec = b) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 110 ∧ st.data.regs = s.regs ∧
        st.data.df = s.df ∧ st.data.rom = s.rom ∧
        (st.data.dmem =⋆ CellsAt 8 g (words (fun w => if w = i then W i ||| b else W w)) N ⋆ R) ∧
        (∀ (a : BitVec 64) (nb : Nat), Absent a nb s.dmem → Absent a nb st.data.dmem))
      ⟨s, chunk000.toExecutable.addrOf 109⟩ := by
  obtain ⟨F, hF⟩ := CellsAt.load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [hr13, hrcx]
    exact c8_addr g (q := i)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [hr13, hrcx]
    exact c8_addr g (q := i)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  simp only [hr13, hrcx, ← c8_addr g (q := i), or_v, hr8]
  have hm1 := CellsAt.store hm hi (W i ||| b).toInt
  rw [or_words] at hm1
  refine .done _ ⟨rfl, rfl, rfl, rfl, hm1, fun a nb hab => hab.store hF (Int.toBytes_length _ _) _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 110..113: `mov %r14d,%ecx; sar $6,%ecx; movslq %ecx,%rcx; add %rcx,%rax`. -/
theorem b110_seg (s : MachineData) (x y M : Nat) (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) (hM : M < 2 ^ 16)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 x)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (y * M)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 114 ∧ Keep s st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (M * y + x / 64) ∧
        st.data.regs.rdx = s.regs.rdx)
      ⟨s, chunk000.toExecutable.addrOf 110⟩ := by
  have e14 := n_toNat hr14 (by omega)
  have mx : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [e14, zx_ofNat (by omega : x < 2 ^ 32)]
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, show ((6 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, mx, sar6_ofNat32 (by omega : x < 2 ^ 31),
    zx_ofNat (by omega : x / 64 < 2 ^ 32)]
  sym =>
  kstep 1
  tactic =>
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x / 64 < 2 ^ 64),
    DN.sext_small (by omega : x / 64 < 2 ^ 31)]
  sym =>
  kstep 1
  tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 64 (M * y + x / 64) := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; rw [Nat.mul_comm]; omega
  clear_value vc; subst hvc
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 114: `or %rdx,0x0(%r13,%rax,8)`. -/
theorem b114_seg (s : MachineData) (g b : BitVec 64) (W : Nat → BitVec 64) (N i : Nat)
    (R : Mem 64 → Prop) (hi : i < N)
    (hm : s.dmem =⋆ CellsAt 8 g (words W) N ⋆ R) (hr13 : s.regs.r13.toBitVec = g)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hrdx : s.regs.rdx.toBitVec = b) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 115 ∧ st.data.regs = s.regs ∧
        st.data.df = s.df ∧ st.data.rom = s.rom ∧
        (st.data.dmem =⋆ CellsAt 8 g (words (fun w => if w = i then W i ||| b else W w)) N ⋆ R) ∧
        (∀ (a : BitVec 64) (nb : Nat), Absent a nb s.dmem → Absent a nb st.data.dmem))
      ⟨s, chunk000.toExecutable.addrOf 114⟩ := by
  obtain ⟨F, hF⟩ := CellsAt.load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [hr13, hrax]
    exact c8_addr g (q := i)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [hr13, hrax]
    exact c8_addr g (q := i)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  simp only [hr13, hrax, ← c8_addr g (q := i), or_v, hrdx]
  have hm1 := CellsAt.store hm hi (W i ||| b).toInt
  rw [or_words] at hm1
  refine .done _ ⟨rfl, rfl, rfl, rfl, hm1, fun a nb hab => hab.store hF (Int.toBytes_length _ _) _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 115..116: `cmp %ebp,%ebx; jne L401158`. -/
theorem b115_seg (s : MachineData) (ne k : Nat) (hne : ne < 2 ^ 31) (hk : k ≤ ne)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 ne) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 k) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if k = ne then chunk000.toExecutable.addrOf 117 else
          chunk000.toExecutable.addrOf 90) ∧ st.data.regs = s.regs ∧ st.data.df = s.df ∧
        st.data.dmem = s.dmem ∧ st.data.rom = s.rom)
      ⟨s, chunk000.toExecutable.addrOf 115⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (k = ne) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat, hrbx, hrbp,
      Nat.mod_eq_of_lt (by omega : ne < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    rw [cond_z32]
    apply decide_eq_decide.mpr
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hkn : k = ne
  · simp only [hzf, hkn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hzf, hkn, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 90..91: `L401158: call nv_read`. -/
theorem c90_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 92 + 38179 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 92) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 90⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 92..94: `add $1,%ebp; mov %rax,%r14; call nv_read`. -/
theorem c92_seg (s : MachineData) (k : Nat) (hk : k + 1 < 2 ^ 31) (X : Mem 64 → Prop)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 k)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 95 + 38168 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (k + 1) ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.rax ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 95) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 92⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 1
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (k + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat, hrbp]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value va; subst hva
  simp only [zx_ofNat (by omega : k + 1 < 2 ^ 32)]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

end SegH

end Track4.Fn.Harness.Main
