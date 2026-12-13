import Track4.Sparse.Program
import Track4.Sparse.All
import Track4.Contract
import Track4.Lib.Heap
import Track4.Fn.KStep
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `memset`

`memset(d, c, n)` (`freestanding.c`) stores the byte `c` into the `n` bytes at `d` and returns
`d`. gcc stores single bytes up to an 8-byte boundary, then 16-byte `movups` stores, one 8-byte
store, and up to seven single bytes.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

set_option linter.unusedSimpArgs false

namespace Track4.Sp.Fn
open Track4.Fn

open Track4.Sparse Track4.Dense

namespace Memset

/-- The byte `mov %cl`/`mov %sil` stores. -/
theorem byte_val (x : UInt64) (c : UInt8) (h : x.toBitVec.setWidth 8 = c.toBitVec) :
    Int.toBytes 1 (BitVec.ofNat 8 x.toNat).toInt = [c] := by
  have := toBytes_replicate (n := 1) (BitVec.ofNat 8 x.toNat) c (by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, h]; simp [byteOnes])
  simpa using this

/-- The bytes of the word `c * 0x0101010101010101`. -/
theorem word_bytes (w : BitVec 64) (c : UInt8) (h : w.toNat = c.toNat * byteOnes 8) :
    Int.toBytes 8 w.toInt = List.replicate 8 c :=
  toBytes_replicate (n := 8) w c h

theorem byteOnes16 : byteOnes 16 = byteOnes 8 * 2 ^ 64 + byteOnes 8 := by decide

/-- What every block preserves. -/
abbrev Frame (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.df = false ∧ SavedRegs t s

/-- Returned, with the `n` bytes at `d` all `c`, and `d` in `rax`. -/
def Done (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (d : BitVec 64) (c : UInt8)
    (n : Nat) (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 0 (Eq ((List.replicate n c).At d) ⋆ R) ra t st.data ∧
    st.data.regs.rax.toBitVec = d

section
variable [WellFormedLayout chunk004] {t : MachineData} {R : Mem 64 → Prop} {ra : Int64}
  {d : BitVec 64} {c : UInt8} {n : Nat}

/-- `L401929: mov %r8, %rax; ret` (and its copy at the end of the tail), with every byte
stored. -/
theorem ret_spec (k : Nat) (hk : k = 17 ∨ k = 77) (s : MachineData) (hf : Frame t s)
    (hr8 : s.regs.r8.toBitVec = d)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d n ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf k⟩ := by
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  have hdone := Prefix.done (List.replicate n c) d
  rw [List.length_replicate] at hdone
  rw [hdone] at hm
  have hm' : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Eq ((List.replicate n c).At d) ⋆ R) := by rw [hrsp]; ecancel
  rcases hk with rfl | rfl <;>
  · sym =>
    kstep
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, hsaved, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · simp only [Owned.zero, emp_sep]
      exact Owned.intro (by rw [← hrsp]; exact hm') (Int.toBytes_length _ _)
    · simpa using hr8

/-- The last tail byte: `mov %sil, 6(%rax); mov %r8, %rax; ret`. -/
theorem tail6_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i : Nat) (hi : i + 7 = n)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d (i + 6) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 76⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 6 _ (by decide)]
  case h_len => exact hol
  kstep 0
  tactic =>
  refine ret_spec 77 (by simp) _ hf hr8 ?_
  have e : Prefix (List.replicate n c) d n = Prefix (List.replicate n c) d (i + 6 + 1) := by
    rw [show i + 6 + 1 = n by omega]
  rw [e]
  refine Prefix.step hm (by simp; omega) (by simp; omega) ?_ ?_
  · kaddr; rw [hrax, addr_disp _ _ 6 _ (by decide)]
  · rw [byte_val _ _ hsil, drop_take_replicate _ (by omega)]; rfl

/-- `mov %sil, 5(%rax); cmp $1, %rdx; je L401929`, with `rdx = r - 5`. -/
theorem tail5_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = n) (hr : 6 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r - 5)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d (i + 5) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 73⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 5 _ (by decide)]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 1#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  have hm' : ∀ k, i + 5 + 1 = k → Mem.storeInt s.dmem (s.regs.rax.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 5)) 1 (BitVec.ofNat 8 s.regs.rsi.toNat).toInt =⋆
      Prefix (List.replicate n c) d k ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R) := by
    rintro k rfl
    refine Prefix.step hm (by simp; omega) (by simp; omega) ?_ ?_
    · rw [hrax, show BitVec.ofInt 64 (Int64.toInt 5) = BitVec.ofNat 64 5 from rfl, ofNat_add_add]
    · rw [byte_val _ _ hsil, drop_take_replicate _ (by omega)]; rfl
  by_cases h6 : r = 6
  · have hc : (s.regs.rdx.toBitVec - 1#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 17 (by simp) _ hf hr8 (hm' n (by omega))
  · have hc : (s.regs.rdx.toBitVec - 1#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail6_spec hn _ hf i (by omega) hr8 hrax hsil (hm' _ rfl)

/-- `mov %sil, 4(%rax); sub $5, %rdx; je L401929`. -/
theorem tail4_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = n) (hr : 5 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d (i + 4) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 70⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 4 _ (by decide)]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 5#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  have hm' : ∀ k, i + 4 + 1 = k → Mem.storeInt s.dmem (s.regs.rax.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 4)) 1 (BitVec.ofNat 8 s.regs.rsi.toNat).toInt =⋆
      Prefix (List.replicate n c) d k ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R) := by
    rintro k rfl
    refine Prefix.step hm (by simp; omega) (by simp; omega) ?_ ?_
    · rw [hrax, show BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 4 from rfl, ofNat_add_add]
    · rw [byte_val _ _ hsil, drop_take_replicate _ (by omega)]; rfl
  by_cases h5 : r = 5
  · have hc : (s.regs.rdx.toBitVec - 5#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 17 (by simp) _ hf hr8 (hm' n (by omega))
  · have hc : (s.regs.rdx.toBitVec - 5#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tail5_spec hn _ hf i r hi (by omega) hr8 hrax ?_ hsil (hm' _ rfl)
    show (s.regs.rdx.toBitVec - 5#64).toNat = r - 5
    bv_omega

/-- `mov %sil, 3(%rax); cmp $4, %rdx; je L401929`. -/
theorem tail3_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = n) (hr : 4 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d (i + 3) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 67⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 3 _ (by decide)]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 4#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  have hm' : ∀ k, i + 3 + 1 = k → Mem.storeInt s.dmem (s.regs.rax.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 3)) 1 (BitVec.ofNat 8 s.regs.rsi.toNat).toInt =⋆
      Prefix (List.replicate n c) d k ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R) := by
    rintro k rfl
    refine Prefix.step hm (by simp; omega) (by simp; omega) ?_ ?_
    · rw [hrax, show BitVec.ofInt 64 (Int64.toInt 3) = BitVec.ofNat 64 3 from rfl, ofNat_add_add]
    · rw [byte_val _ _ hsil, drop_take_replicate _ (by omega)]; rfl
  by_cases h4 : r = 4
  · have hc : (s.regs.rdx.toBitVec - 4#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 17 (by simp) _ hf hr8 (hm' n (by omega))
  · have hc : (s.regs.rdx.toBitVec - 4#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail4_spec hn _ hf i r hi (by omega) hr8 hrax hrdx hsil (hm' _ rfl)

/-- `mov %sil, 2(%rax); cmp $3, %rdx; je L401929`. -/
theorem tail2_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = n) (hr : 3 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d (i + 2) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 64⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 2 _ (by decide)]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 3#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  have hm' : ∀ k, i + 2 + 1 = k → Mem.storeInt s.dmem (s.regs.rax.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 2)) 1 (BitVec.ofNat 8 s.regs.rsi.toNat).toInt =⋆
      Prefix (List.replicate n c) d k ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R) := by
    rintro k rfl
    refine Prefix.step hm (by simp; omega) (by simp; omega) ?_ ?_
    · rw [hrax, show BitVec.ofInt 64 (Int64.toInt 2) = BitVec.ofNat 64 2 from rfl, ofNat_add_add]
    · rw [byte_val _ _ hsil, drop_take_replicate _ (by omega)]; rfl
  by_cases h3 : r = 3
  · have hc : (s.regs.rdx.toBitVec - 3#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 17 (by simp) _ hf hr8 (hm' n (by omega))
  · have hc : (s.regs.rdx.toBitVec - 3#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail3_spec hn _ hf i r hi (by omega) hr8 hrax hrdx hsil (hm' _ rfl)

/-- `mov %sil, 1(%rax); cmp $2, %rdx; je L401929`. -/
theorem tail1_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = n) (hr : 2 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d (i + 1) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 61⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax, addr_disp _ _ 1 _ (by decide)]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 2#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  have hm' : ∀ k, i + 1 + 1 = k → Mem.storeInt s.dmem (s.regs.rax.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 1)) 1 (BitVec.ofNat 8 s.regs.rsi.toNat).toInt =⋆
      Prefix (List.replicate n c) d k ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R) := by
    rintro k rfl
    refine Prefix.step hm (by simp; omega) (by simp; omega) ?_ ?_
    · rw [hrax, show BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 1 from rfl, ofNat_add_add]
    · rw [byte_val _ _ hsil, drop_take_replicate _ (by omega)]; rfl
  by_cases h2 : r = 2
  · have hc : (s.regs.rdx.toBitVec - 2#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 17 (by simp) _ hf hr8 (hm' n (by omega))
  · have hc : (s.regs.rdx.toBitVec - 2#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail2_spec hn _ hf i r hi (by omega) hr8 hrax hrdx hsil (hm' _ rfl)

/-- `L4019a8`, the tail of `r ≤ 7` bytes: `mov %sil, (%rax); cmp $1, %rdx; je L401929`. -/
theorem tail0_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i r : Nat)
    (hi : i + r = n) (hr : 1 ≤ r ∧ r ≤ 7)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = r)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d (i) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 57⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax]
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 1#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  have hm' : ∀ k, i + 1 = k → Mem.storeInt s.dmem (s.regs.rax.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 0)) 1 (BitVec.ofNat 8 s.regs.rsi.toNat).toInt =⋆
      Prefix (List.replicate n c) d k ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R) := by
    rintro k rfl
    refine Prefix.step hm (by simp; omega) (by simp; omega) ?_ ?_
    · rw [hrax, show BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 0 from rfl, ofNat_add_add, Nat.add_zero]
    · rw [byte_val _ _ hsil, drop_take_replicate _ (by omega)]; rfl
  by_cases h1 : r = 1
  · have hc : (s.regs.rdx.toBitVec - 1#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 17 (by simp) _ hf hr8 (hm' n (by omega))
  · have hc : (s.regs.rdx.toBitVec - 1#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail1_spec hn _ hf i r hi (by omega) hr8 hrax hrdx hsil (hm' _ rfl)

/-- `L40199f: lea (%rax,%r10,8), %rax; and $7, %edx; je L401929`: after the `q` words. -/
theorem after_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i m q : Nat)
    (hi : i + m = n) (hq : q = m / 8) (hm8 : 8 ≤ m)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = m) (hr10 : s.regs.r10.toBitVec.toNat = q)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d (i + 8 * q) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 53⟩ := by
  sym =>
  kstep 4
  tactic =>
  rename_i v _
  have hv : v.toNat = m % 8 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, BitVec.setWidth_eq]
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show (7 : Nat) % 2 ^ 32 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value v
  have hrax' : ∀ x : BitVec 64, x = s.regs.rax.toBitVec + s.regs.r10.toBitVec * BitVec.ofInt 64 (↑(8 : Nat)) + BitVec.ofInt 64 (Int64.toInt 0) → x = d + BitVec.ofNat 64 (i + 8 * q) := by
    intro x hx
    rw [hx, hrax, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero, ← ofNat_add_add]
    bv_omega
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases h0 : m % 8 = 0
  · have hc : (v == BitVec.zero 32) = true := by
      simp only [beq_iff_eq, BitVec.zero]; apply BitVec.eq_of_toNat_eq; simp [hv, h0]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec 17 (by simp) _ ?_ (by simpa using hr8) ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
    · rwa [show i + 8 * q = n by omega] at hm
  · have hc : (v == BitVec.zero 32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]; intro h; rw [h] at hv; simp at hv; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tail0_spec hn _ ?_ (i + 8 * q) (m % 8) (by omega) (by omega) (by simpa using hr8) ?_ ?_
      (by simpa using hsil) hm
    · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
    · refine hrax' _ ?_
      kaddr
    · simp [hv]; omega

/-- `L40199c: mov %rdi, (%rcx)`, the last odd word. -/
theorem store8_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i m q : Nat)
    (hi : i + m = n) (hq : q = m / 8) (hm8 : 8 ≤ m)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = d + BitVec.ofNat 64 (i + 8 * (q - 1)))
    (hrdi : s.regs.rdi.toBitVec.toNat = c.toNat * byteOnes 8)
    (hrdx : s.regs.rdx.toBitVec.toNat = m) (hr10 : s.regs.r10.toBitVec.toNat = q)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d (i + 8 * (q - 1)) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 51⟩ := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 8) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrcx]
  case h_len => exact hol
  kstep 0
  tactic =>
  refine after_spec hn _ hf i m q hi hq hm8 hr8 hrax hrdx hr10 hsil ?_
  rw [show i + 8 * q = i + 8 * (q - 1) + 8 by omega]
  refine Prefix.step hm (by simp; omega) (by simp; omega) ?_ ?_
  · kaddr; rw [hrcx]
  · rw [word_bytes _ _ hrdi, drop_take_replicate _ (by omega)]

theorem and_neg2 (x : BitVec 64) :
    (x &&& 18446744073709551614#64).toNat = 2 * (x.toNat / 2) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hx := x.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero => simp only [Nat.testBit_zero]; simp
  | succ j =>
    rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
      show 18446744073709551614 % 2 ^ 64 / 2 = 2 ^ 63 - 1 from rfl, Nat.testBit_two_pow_sub_one,
      show 2 * (x.toNat / 2) / 2 = x.toNat / 2 by omega]
    by_cases hj : j < 63
    · simp [hj]
    · rw [← Nat.testBit_add_one, Nat.testBit_lt_two_pow (by
        calc x.toNat < 2 ^ 64 := hx
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega))]
      simp

/-- After the 16-byte loop: `mov %r10, %r9; and $-2, %r9; lea (%rax,%r9,8), %rcx;
cmp %r9, %r10; je L40199f`, storing one more word when `q` is odd. -/
theorem wexit_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i m q : Nat)
    (hi : i + m = n) (hq : q = m / 8) (hq2 : 2 ≤ q)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdi : s.regs.rdi.toBitVec.toNat = c.toNat * byteOnes 8)
    (hrdx : s.regs.rdx.toBitVec.toNat = m) (hr10 : s.regs.r10.toBitVec.toNat = q)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d (i + 16 * (q / 2)) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 46⟩ := by
  sym =>
  kstep 5
  tactic =>
  rename_i y _ v _
  have hy : y.toNat = 2 * (q / 2) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
    rw [and_neg2, hr10]
  have hv : v = s.regs.r10.toBitVec - y := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v y
  subst hv
  have hrcx : ∀ x : BitVec 64, x = s.regs.rax.toBitVec + y * BitVec.ofInt 64 (↑(8 : Nat)) +
      BitVec.ofInt 64 (Int64.toInt 0) → x = d + BitVec.ofNat 64 (i + 16 * (q / 2)) := by
    intro x hx
    rw [hx, hrax, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl, ofInt_disp_zero,
      BitVec.add_zero, ← ofNat_add_add]
    bv_omega
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases hev : q % 2 = 0
  · have hc : (s.regs.r10.toBitVec - y == BitVec.zero 64) = true := by
      have : s.regs.r10.toBitVec = y := BitVec.eq_of_toNat_eq (by omega)
      rw [this, BitVec.sub_self]; rfl
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine after_spec hn _ ?_ i m q hi hq (by omega) (by simpa using hr8) (by simpa using hrax)
      (by simpa using hrdx) (by simpa using hr10) (by simpa using hsil) ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
    · rwa [show i + 8 * q = i + 16 * (q / 2) by omega]
  · have hc : (s.regs.r10.toBitVec - y == BitVec.zero 64) = false := by
      simp only [BitVec.zero, beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub, hr10, hy] at this
      simp at this
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine store8_spec hn _ ?_ i m q hi hq (by omega) (by simpa using hr8) (by simpa using hrax)
      ?_ (by simpa using hrdi) (by simpa using hrdx) (by simpa using hr10) (by simpa using hsil) ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
    · rw [show i + 8 * (q - 1) = i + 16 * (q / 2) by omega]
      exact hrcx _ (by kaddr)
    · rwa [show i + 8 * (q - 1) = i + 16 * (q / 2) by omega]

/-- `L401980`, the loop of 16-byte stores: `movups %xmm0, (%rcx); add $16, %rcx;
cmp %rcx, %r9; jne L401980`, with `j` of the `q / 2` double words stored. -/
theorem vloop_spec (hn : n < 2 ^ 64) (i m q : Nat) (hi : i + m = n) (hq : q = m / 8) (hq2 : 2 ≤ q) :
    ∀ k j (s : MachineData), q / 2 - j = k → j < q / 2 → Frame t s →
    s.regs.r8.toBitVec = d → s.regs.rax.toBitVec = d + BitVec.ofNat 64 i →
    s.regs.rcx.toBitVec = d + BitVec.ofNat 64 (i + 16 * j) →
    s.regs.r9.toBitVec = d + BitVec.ofNat 64 (i + 16 * (q / 2)) →
    s.regs.rdi.toBitVec.toNat = c.toNat * byteOnes 8 →
    (BitVec.ofNat 128 s.zmms.zmm0.toNat).toNat = c.toNat * byteOnes 16 →
    s.regs.rdx.toBitVec.toNat = m → s.regs.r10.toBitVec.toNat = q →
    s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec →
    (s.dmem =⋆ Prefix (List.replicate n c) d (i + 16 * j) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) →
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 41⟩ := by
  intro k
  induction k with
  | zero => intro j s hk hj; omega
  | succ k ih =>
  intro j s hk hj hf hr8 hrax hrcx hr9 hrdi hx0 hrdx hr10 hsil hm
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 16) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrcx]
  case h_len => exact hol
  kstep 3
  tactic =>
  rename_i x _ v _
  have hx : x = d + BitVec.ofNat 64 (i + 16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq, hrcx]
    rw [BitVec.add_comm, BitVec.add_assoc, ofNat_add16]
  have hv : v = s.regs.r9.toBitVec - x := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v
  subst hv
  clear_value x
  subst hx
  have hm' : ∀ k, i + 16 * j + 16 = k → Mem.storeInt s.dmem
      (s.regs.rcx.toBitVec + BitVec.ofInt 64 (Int64.toInt 0)) 16
      (BitVec.ofNat 128 s.zmms.zmm0.toNat).toInt =⋆
      Prefix (List.replicate n c) d k ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R) := by
    rintro k rfl
    refine Prefix.step hm (by simp; omega) (by simp; omega)
      (by rw [ofInt_disp_zero, BitVec.add_zero, hrcx]) ?_
    rw [toBytes_replicate (n := 16) _ c hx0, drop_take_replicate _ (by omega)]
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases hlast : j + 1 = q / 2
  · have hc : (!(s.regs.r9.toBitVec - (d + BitVec.ofNat 64 (i + 16 * (j + 1))) ==
        BitVec.zero 64)) = false := by
      simp only [hr9, hlast, BitVec.sub_self, BitVec.zero]; rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine wexit_spec hn _ ?_ i m q hi hq hq2 (by simpa using hr8) (by simpa using hrax)
      (by simpa using hrdi) (by simpa using hrdx) (by simpa using hr10) (by simpa using hsil)
      (hm' _ (by omega))
    simp [Frame, SavedRegs, hrsp, hdf, hsaved]
  · have hc : (!(s.regs.r9.toBitVec - (d + BitVec.ofNat 64 (i + 16 * (j + 1))) ==
        BitVec.zero 64)) = true := by
      simp only [hr9, BitVec.zero]
      simp
      bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ih (j + 1) _ (by omega) (by omega) ?_ (by simpa using hr8) (by simpa using hrax)
      (by simp) (by simpa using hr9) (by simpa using hrdi) (by simpa using hx0)
      (by simpa using hrdx) (by simpa using hr10) (by simpa using hsil) ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
    · exact hm' _ (by omega)

/-- `mov %r10, %r9; movq %rdi, %xmm1; mov %rax, %rcx; shr %r9; movddup %xmm1, %xmm0;
shl $4, %r9; add %rax, %r9`: set up the 16-byte loop. -/
theorem vsetup_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i m q : Nat)
    (hi : i + m = n) (hq : q = m / 8) (hq2 : 2 ≤ q)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdi : s.regs.rdi.toBitVec.toNat = c.toNat * byteOnes 8)
    (hrdx : s.regs.rdx.toBitVec.toNat = m) (hr10 : s.regs.r10.toBitVec.toNat = q)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d i ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 33⟩ := by
  sym =>
  kstep 4
  tactic =>
  rename_i cnt
  have hcnt : cnt = 1 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 2
  tactic =>
  rename_i _ cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = d + BitVec.ofNat 64 (i + 16 * (q / 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_bv,
      BitVec.setWidth_eq, hrax]
    rw [← ofNat_add_add]
    congr 1
    have h1 : (s.regs.r10.toBitVec.ushiftRight 1).toNat = q / 2 := by
      rw [show s.regs.r10.toBitVec.ushiftRight 1 = s.regs.r10.toBitVec >>> 1 from rfl,
        BitVec.toNat_ushiftRight, hr10, Nat.shiftRight_eq_div_pow]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  clear_value v; subst hv
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  refine vloop_spec hn i m q hi hq hq2 _ 0 _ rfl (by omega) ?_ (by simpa using hr8)
    (by simpa using hrax) (by simpa using hrax) (by simp) (by simpa using hrdi) ?_
    (by simpa using hrdx) (by simpa using hr10) (by simpa using hsil)
    (by rw [Nat.mul_zero, Nat.add_zero]; exact hm)
  · simp [Frame, SavedRegs, hrsp, hdf, hsaved]
  · rw [dup_val, hrdi, byteOnes16, Nat.mul_add, Nat.mul_assoc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `lea -8(%rdx), %rcx; mov %rcx, %r10; shr $3, %r10; add $1, %r10; cmp $7, %rcx; jbe L401a03`:
with `m ≥ 8` bytes left, `q = ⌊m/8⌋` words to store. -/
theorem mid8_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i m : Nat)
    (hi : i + m = n) (hm8 : 8 ≤ m)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = m)
    (hrdi : s.regs.rdi.toBitVec.toNat = c.toNat * byteOnes 8)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d i ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 27⟩ := by
  sym => kstep 1; tactic =>
  kaddr
  generalize hv : s.regs.rdx.toBitVec + BitVec.ofInt 64 (Int64.toInt (-8)) = v
  have hv' : v.toNat = m - 8 := by
    rw [← hv, show BitVec.ofInt 64 (Int64.toInt (-8)) = 18446744073709551608#64 from rfl]
    bv_omega
  clear hv
  sym => kstep 2; tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym => kstep 3; tactic =>
  rename_i r10v _ cv _
  have hr10 : r10v.toNat = m / 8 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat]
    rw [BitVec.toNat_add, show v.ushiftRight 3 = v >>> 3 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hv']
    simp only [BitVec.toNat_ofNat]
    omega
  have hcv : cv = v - 7#64 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat]
  clear_value r10v cv; subst hcv
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [jbe_cond _ 7 (by decide), hv']
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases h15 : m - 8 ≤ 7
  · simp only [h15, decide_true, ↓reduceIte]
    sym => kstep 3; tactic =>
    refine store8_spec hn _ ?_ i m 1 hi (by omega) hm8 (by simpa using hr8) (by simpa using hrax)
      (by simpa using hrax) (by simpa using hrdi) (by simpa using hrdx)
      (by simpa [hr10] using (show m / 8 = 1 by omega)) (by simpa using hsil)
      (by simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hm)
    simp [Frame, SavedRegs, hrsp, hdf, hsaved]
  · simp only [h15, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine vsetup_spec hn _ ?_ i m (m / 8) hi rfl (by omega) (by simpa using hr8)
      (by simpa using hrax) (by simpa using hrdi) (by simpa using hrdx) (by simpa using hr10)
      (by simpa using hsil) hm
    simp [Frame, SavedRegs, hrsp, hdf, hsaved]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401930: cmp $7, %rdx; jbe L4019a8; mov $0x0101010101010101, %rcx; movzbl %sil, %edi;
imul %rcx, %rdi`: with `m` bytes left, at most seven go to the tail, more to the word stores. -/
theorem mid_spec (hn : n < 2 ^ 64) (s : MachineData) (hf : Frame t s) (i m : Nat)
    (hi : i + m = n) (hm1 : 1 ≤ m)
    (hr8 : s.regs.r8.toBitVec = d) (hrax : s.regs.rax.toBitVec = d + BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec.toNat = m)
    (hsil : s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hm : s.dmem =⋆ Prefix (List.replicate n c) d i ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) :
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 21⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = s.regs.rdx.toBitVec - 7#64 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v; subst hv
  rw [jbe_cond _ 7 (by decide), hrdx]
  obtain ⟨hrsp, hdf, hsaved⟩ := hf
  by_cases h7 : m ≤ 7
  · simp only [h7, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail0_spec hn _ ⟨hrsp, hdf, hsaved⟩ i m hi ⟨hm1, h7⟩ hr8 hrax hrdx hsil hm
  · simp only [h7, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 3; tactic =>
    rename_i w _ _ _ _ _
    have hc8 : BitVec.ofNat 8 s.regs.rsi.toNat = c.toBitVec := by
      rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hsil]
    have hw : w.toNat = c.toNat * byteOnes 8 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_bv, hc8]
      have hc := c.toNat_lt
      rw [BitVec.toNat_mul, show byteOnes 8 = 72340172838076673 by decide]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
      rw [Nat.mod_eq_of_lt (show c.toNat < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show c.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show (72340172838076673 : Nat) < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (show c.toNat * 72340172838076673 < 2 ^ 64 by omega)]
    clear_value w
    refine mid8_spec hn _ ?_ i m hi (by omega) (by simpa using hr8) (by simpa using hrax)
      (by simpa using hrdx) (by simpa using hw) (by simpa using hsil) hm
    simp [Frame, SavedRegs, hrsp, hdf, hsaved]

/-- The facts `head_body` hands on. -/
def HeadNext (s s' : MachineData) (F : Mem 64 → Prop) : Prop :=
  s'.regs.rax.toBitVec = s.regs.rax.toBitVec + 1#64 ∧
  s'.regs.rdx.toBitVec = s.regs.rdx.toBitVec - 1#64 ∧
  s'.regs.r8 = s.regs.r8 ∧ s'.regs.rcx = s.regs.rcx ∧ s'.regs.rsi = s.regs.rsi ∧
  s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ SavedRegs s s' ∧
  (s'.dmem =⋆ Eq ((Int.toBytes 1 (BitVec.ofNat 8 s.regs.rcx.toNat).toInt).At s.regs.rax.toBitVec) ⋆ F)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40191c: add $1, %rax; mov %cl, -1(%rax); sub $1, %rdx; jnz L401918`, proved with nothing
else in context (the store's address makes `kstep`'s side-goal search slow otherwise). -/
theorem head_body (s : MachineData) (Q : MachineState → Prop) (old : List UInt8)
    (F : Mem 64 → Prop) (hol : old.length = 1)
    (hF : ∀ A, A = s.regs.rax.toBitVec → s.dmem =⋆ Eq (old.At A) ⋆ F)
    (hk : ∀ s' : MachineData, HeadNext s s' F →
      (s.regs.rdx.toBitVec - 1#64 = 0#64 →
        Eventually (step1 chunk004.toExecutable) Q ⟨s', chunk004.toExecutable.addrOf 17⟩) ∧
      (s.regs.rdx.toBitVec - 1#64 ≠ 0#64 →
        Eventually (step1 chunk004.toExecutable) Q ⟨s', chunk004.toExecutable.addrOf 9⟩)) :
    Eventually (step1 chunk004.toExecutable) Q ⟨s, chunk004.toExecutable.addrOf 12⟩ := by
  sym => kstep 2; tactic =>
  rename_i v _
  have hv : v = s.regs.rax.toBitVec + 1#64 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat]; exact BitVec.add_comm _ _
  clear_value v; subst hv
  have hA : ∀ x, x = (s.regs.rax.toBitVec + 1#64) + BitVec.ofInt 64 (Int64.toInt (-1)) →
      x = s.regs.rax.toBitVec := by
    rintro x rfl
    rw [show BitVec.ofInt 64 (Int64.toInt (-1)) = 18446744073709551615#64 from rfl]
    bv_omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine hF _ (hA _ ?_)
    kaddr
  case h_len => exact hol
  kstep 0
  tactic =>
  sym => kstep 2; tactic =>
  rename_i w _
  have hw : w = s.regs.rdx.toBitVec - 1#64 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat]
  clear_value w; subst hw
  have hnext : ∀ s' : MachineData, s'.regs.rax.toBitVec = s.regs.rax.toBitVec + 1#64 →
      s'.regs.rdx.toBitVec = s.regs.rdx.toBitVec - 1#64 → s'.regs.r8 = s.regs.r8 →
      s'.regs.rcx = s.regs.rcx → s'.regs.rsi = s.regs.rsi → s'.regs.rsp = s.regs.rsp →
      s'.df = s.df → SavedRegs s s' → s'.dmem = Mem.storeInt s.dmem
        ((s.regs.rax.toBitVec + 1#64) + BitVec.ofInt 64 (Int64.toInt (-1))) 1
        (BitVec.ofNat 8 s.regs.rcx.toNat).toInt → HeadNext s s' F := by
    intro s' h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    rw [h9]
    exact sep_at_eq (Mem.storeInt_sep _ 1 old F s.dmem ⟨hF _ (hA _ rfl), hol⟩ _) (hA _ rfl)
  by_cases hz : s.regs.rdx.toBitVec - 1#64 = 0#64
  · have hc : (s.regs.rdx.toBitVec - 1#64 == BitVec.zero 64) = true := by
      simp [hz, BitVec.zero]
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine (hk _ ?_).1 hz
    refine hnext _ rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    kaddr
  · have hc : (s.regs.rdx.toBitVec - 1#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; exact hz
    simp only [hc, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine (hk _ ?_).2 hz
    refine hnext _ rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    kaddr

theorem frame_next {t s s' : MachineData} (hf : Frame t s) (h6 : s'.regs.rsp = s.regs.rsp)
    (h7 : s'.df = s.df) (h8 : SavedRegs s s') : Frame t s' := by
  obtain ⟨hrsp, hdf, h1, h2, h3, h4, h5, h6'⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h8
  exact ⟨h6.trans hrsp, h7.trans hdf, g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4,
    g5.trans h5, g6.trans h6'⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The byte loop to an 8-byte boundary (`L40191c`, `L401918`), with `n - i` bytes left. -/
theorem head_spec (hn : n < 2 ^ 64) : ∀ k i (s : MachineData), n - i = k → i < n →
    Frame t s → s.regs.r8.toBitVec = d → s.regs.rax.toBitVec = d + BitVec.ofNat 64 i →
    s.regs.rdx.toBitVec.toNat = n - i → s.regs.rcx.toBitVec.setWidth 8 = c.toBitVec →
    s.regs.rsi.toBitVec.setWidth 8 = c.toBitVec →
    (s.dmem =⋆ Prefix (List.replicate n c) d i ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) →
    Eventually (step1 chunk004.toExecutable) (Done t R ra d c n)
      ⟨s, chunk004.toExecutable.addrOf 12⟩ := by
  intro k
  induction k with
  | zero => intro i s hk hi; omega
  | succ k ih =>
  intro i s hk hi hf hr8 hrax hrdx hcl hsil hm
  obtain ⟨old, hol, F, hF, hfin⟩ := Prefix.store (k := 1) hm (by simp; omega) (by simp; omega)
  refine head_body s _ old F hol (fun A hA => by rw [hA, hrax]; exact hF) fun s' hN => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hN
  have hbytes : ((List.replicate n c).drop i).take 1 = [c] := by
    rw [drop_take_replicate _ (by omega)]; rfl
  have hm' := hfin _ (by
    rw [hbytes, ← hrax, ← byte_val _ _ hcl]; exact h9)
  have hf' := frame_next hf h6 h7 h8
  have hr8' : s'.regs.r8.toBitVec = d := by rw [h3]; exact hr8
  have hrax' : s'.regs.rax.toBitVec = d + BitVec.ofNat 64 (i + 1) := by
    rw [h1, hrax, ← ofNat_add_add]
  have hcl' : s'.regs.rcx.toBitVec.setWidth 8 = c.toBitVec := by rw [h4]; exact hcl
  have hsil' : s'.regs.rsi.toBitVec.setWidth 8 = c.toBitVec := by rw [h5]; exact hsil
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · have hin : i + 1 = n := by
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_sub, hrdx] at this; simp at this; omega
    rw [hin] at hm'
    exact ret_spec 17 (Or.inl rfl) _ hf' hr8' hm'
  · have hne : i + 1 ≠ n := fun he => hz (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_sub, hrdx]; simp; omega))
    have hin : i + 1 < n := by omega
    have hrdx' : s'.regs.rdx.toBitVec.toNat = n - (i + 1) := by
      rw [h2, BitVec.toNat_sub, hrdx]; simp; omega
    obtain ⟨hrsp, hdf, hsaved⟩ := hf'
    sym => kstep 3; tactic =>
    rename_i fv _
    cases hb : (fv == BitVec.zero 8)
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine ih (i + 1) _ (by omega) hin ?_ (by simpa using hr8') (by simpa using hrax')
        (by simpa using hrdx') (by simpa using hcl') (by simpa using hsil') hm'
      simp [Frame, SavedRegs, hrsp, hdf, hsaved]
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine mid_spec hn _ ?_ (i + 1) (n - (i + 1)) (by omega) (by omega) (by simpa using hr8')
        (by simpa using hrax') (by simpa using hrdx') (by simpa using hsil') hm'
      simp [Frame, SavedRegs, hrsp, hdf, hsaved]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`memset(d, c, n)`** for any layout of its chunk: from `n` owned bytes at `d`, it returns
`d` with all of them `c`. -/
theorem memset_spec (d : BitVec 64) (c : UInt8) (n : Nat) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (hcall : SysV.Call 0 (Owned n d ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = d) (hrsi : t.regs.rsi.toBitVec.setWidth 8 = c.toBitVec)
    (hrdx : t.regs.rdx.toBitVec.toNat = n) :
    Eventually (step1 chunk004.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 (Eq ((List.replicate n c).At d) ⋆ R) ra t st.data ∧
        st.data.regs.rax.toBitVec = d)
      ⟨t, chunk004.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  have hn : n < 2 ^ 64 := by rw [← hrdx]; exact BitVec.isLt _
  simp only [Reserve, Owned.zero, emp_sep] at hm
  rw [Prefix.start' (bs := List.replicate n c) d (by simp)] at hm
  have hm' : t.dmem =⋆ Prefix (List.replicate n c) d 0 ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R) := by
    rw [sep_comm_l]; exact hm
  clear hm
  have hf : Frame t t := ⟨rfl, hdf, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change Eventually _ (Done t R ra d c n) _
  have hcl : ∀ x : UInt64, BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 x.toNat)) =
      x.toBitVec.setWidth 8 := by
    intro x; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]; try omega
  sym => kstep 4; tactic =>
  rename_i tv _
  have htv : tv = t.regs.rdx.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat, BitVec.and_self]
  clear_value tv; subst htv
  by_cases h0 : n = 0
  · subst h0
    have hc : (t.regs.rdx.toBitVec == BitVec.zero 64) = true := by
      simp only [beq_iff_eq, BitVec.zero]; apply BitVec.eq_of_toNat_eq; simp [hrdx]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec 17 (Or.inl rfl) _ ?_ (by simpa using hrdi) hm'
    simp [Frame, SavedRegs, hdf]
  · have hc : (t.regs.rdx.toBitVec == BitVec.zero 64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro h; apply h0; rw [← hrdx, h]; rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 3; tactic =>
    rename_i fv _
    cases hb : (fv == BitVec.zero 8)
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine head_spec hn n 0 _ (by omega) (by omega) ?_ (by simpa using hrdi)
        (by simpa using hrdi) (by simpa using hrdx) ?_ (by simpa using hrsi) hm'
      · simp [Frame, SavedRegs, hdf]
      · simp only [hcl]; exact hrsi
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; tactic =>
      refine mid_spec hn _ ?_ 0 n (by omega) (by omega) (by simpa using hrdi)
        (by simpa using hrdi) (by simpa using hrdx) (by simpa using hrsi) hm'
      simp [Frame, SavedRegs, hdf]

/-- `memset(d, 0, k * m)` over an array of `m` cells of `k` bytes zeroes them. -/
theorem memset_zero_cells (k m : Nat) (d : BitVec 64) (vs : Nat → Int) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData) (hcall : SysV.Call 0 (CellsAt k d vs m ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = d) (hrsi : t.regs.rsi.toBitVec.setWidth 8 = 0#8)
    (hrdx : t.regs.rdx.toBitVec.toNat = k * m) (hkm : k * m ≤ 2 ^ 64) :
    Eventually (step1 chunk004.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 (CellsAt k d (fun _ => 0) m ⋆ R) ra t st.data ∧
        st.data.regs.rax.toBitVec = d)
      ⟨t, chunk004.toExecutable.addrOf 0⟩ := by
  obtain ⟨h1, h2, h3⟩ := hcall
  have h4 : t.dmem =⋆ CellsAt k d vs m ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ R)) := by ecancel
  have h5 := CellsAt.owned_sep hkm h4
  rw [← CellsAt.zeros k m d hkm]
  exact memset_spec d 0 (k * m) R ra t ⟨h1, h2, by ecancel⟩ hrdi hrsi hrdx

end
end Memset

/-- `memset`'s entry in the sparse image. -/
noncomputable def sparseMemset : Int64 := sparseProg.toExecutable.addrOf 614

/-- `memset` in the sparse image. It makes no system call and leaves the operating system
alone. -/
theorem sparse_memset_spec (d : BitVec 64) (c : UInt8) (n : Nat) (R : Mem 64 → Prop)
    (ra : Int64) :
    ProcSpec sparseImage sparseMemset ra
      (fun _ t => SysV.Call 0 (Owned n d ⋆ R) ra t ∧ t.regs.rdi.toBitVec = d ∧
        t.regs.rsi.toBitVec.setWidth 8 = c.toBitVec ∧ t.regs.rdx.toBitVec.toNat = n)
      (fun os t os' s => os' = os ∧ SysV.Ret 0 (Eq ((List.replicate n c).At d) ⋆ R) ra t s ∧
        s.regs.rax.toBitVec = d) := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3, h4⟩ => ?_
  rw [sparseImage_exe, sparseMemset, ← show (letI := chunk004_WF;
    chunk004.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 614 from chunk004_addrOf 0
    (by omega)]
  exact chunk004_eventually (@Memset.memset_spec chunk004_WF d c n R ra t h1 h2 h3 h4)

end Track4.Sp.Fn
