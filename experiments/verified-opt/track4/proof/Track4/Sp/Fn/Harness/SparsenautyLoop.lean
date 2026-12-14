import Track4.Sp.Fn.Harness.SparsenautyFrame

/-!
# `sparsenauty`'s self-loop scan (chunk 69, directives 30..53)

For `i < n` (`rdx`), the scan reads `v[i]` and `d[i]` and compares `e[j]` with `i` for
`v[i] ≤ j < v[i] + d[i]`. No entry equals `i` (`noloop`), so the `digraph = TRUE` store at
`L40d6f4` is not reached, and the scan leaves at `L40d61f` (directive 53) with the registers
`Kept` lists unchanged.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.SN
open Track4.Sparse Track4.Sp.NautyState Track4.Sp.Fn Track4.Sp.NautyTop

/-- What the scan keeps of the start state. -/
def Kept (s d : MachineData) : Prop :=
  d.dmem = s.dmem ∧ d.rom = s.rom ∧ d.df = s.df ∧ d.regs.rsp = s.regs.rsp ∧
  d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
  d.regs.r13 = s.regs.r13 ∧ d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15 ∧
  d.regs.r8 = s.regs.r8 ∧ d.regs.r10 = s.regs.r10 ∧ d.regs.rdi = s.regs.rdi ∧
  d.regs.r9 = s.regs.r9 ∧ d.regs.rsi = s.regs.rsi ∧ d.regs.r11 = s.regs.r11

theorem Kept.trans {a b c : MachineData} (h1 : Kept a b) (h2 : Kept b c) : Kept a c := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := h1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := h2
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, f7.trans e7,
    f8.trans e8, f9.trans e9, f10.trans e10, f11.trans e11, f12.trans e12, f13.trans e13,
    f14.trans e14, f15.trans e15, f16.trans e16⟩

theorem Kept.refl (a : MachineData) : Kept a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The graph as the scan reads it from memory `m`: `v` at `V` (`off`), `d` at `D`, `e` at `E`
(`ev`, `nde` entries); rows within the edge array, no entry of row `i` equal to `i`. -/
structure ScanG (m : Mem 64) (V D E : BitVec 64) (n nde : Nat) (off ev : Nat → Nat) : Prop where
  hv : ∀ i < n, ∃ F, m =⋆ Eq ((Int.toBytes 8 (off i : Int)).At (cellAddr 8 V i)) ⋆ F
  hd : ∀ i < n, ∃ F, m =⋆ Eq ((Int.toBytes 4 ((off (i + 1) - off i : Nat) : Int)).At
    (cellAddr 4 D i)) ⋆ F
  he : ∀ j < nde, ∃ F, m =⋆ Eq ((Int.toBytes 4 (ev j : Int)).At (cellAddr 4 E j)) ⋆ F
  mono : ∀ i < n, off i ≤ off (i + 1)
  top : ∀ i < n, off (i + 1) ≤ nde
  deg : ∀ i < n, off (i + 1) - off i < 2 ^ 31
  small : ∀ j < nde, ev j < 2 ^ 31
  noloop : ∀ i < n, ∀ j, off i ≤ j → j < off (i + 1) → ev j ≠ i
  eb : E.toNat + 4 * nde < 2 ^ 63
  nlt : n < 2 ^ 31

theorem sx4 {v : Nat} (h : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int)))) =
      BitVec.ofNat 64 v := by
  rw [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast,
    Track4.Sp.signExtend_ofNat32' h]

theorem idx8' (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k * BitVec.ofInt 64 ((8 : Nat) : Int) = cellAddr 8 b k := by
  rw [cellAddr, BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem idx4' (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k * BitVec.ofInt 64 ((4 : Nat) : Int) = cellAddr 4 b k := by
  rw [cellAddr, BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The unsigned `a`/`be` conditions of `cmp %rax, %rcx` on two cells of `E`. -/
theorem cmp_cells (E : BitVec 64) (a b : Nat) (h : E.toNat + 4 * a < 2 ^ 63)
    (h' : E.toNat + 4 * b < 2 ^ 63) :
    let x := cellAddr 4 E b
    let y := cellAddr 4 E a
    ((x - y).unsigned != x.unsigned - y.unsigned || x - y == BitVec.zero 64) = decide (b ≤ a) := by
  intro x y
  have hx : x.toNat = E.toNat + 4 * b := by
    simp only [x, cellAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hy : y.toNat = E.toNat + 4 * a := by
    simp only [y, cellAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases hab : b ≤ a
  · simp only [hab, decide_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases he : b = a
    · right; subst he; show cellAddr 4 E b - cellAddr 4 E b = _; exact BitVec.sub_self _
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub, hx, hy]; omega
  · simp only [hab, decide_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
      ne_eq]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.unsigned, BitVec.toNat_sub, hx, hy]; omega
    · intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub, hx, hy] at this; omega

section
attribute [local instance] chunk069_layout

set_option maxHeartbeats 4000000 in
/-- One inner step (`L40d609`): `e[j] ≠ i`, `j + 1`; leave at `L40d616` at the row's end. -/
theorem inner1 (s : MachineData) {V D E : BitVec 64} {n nde : Nat} {off ev : Nat → Nat}
    (hg : ScanG s.dmem V D E n nde off ev) (i j : Nat) (hi : i < n) (hj1 : off i ≤ j)
    (hj2 : j < off (i + 1))
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 i)
    (hrax : s.regs.rax.toBitVec = cellAddr 4 E j)
    (hrcx : s.regs.rcx.toBitVec = cellAddr 4 E (off (i + 1))) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => (st.pc = chunk069.toExecutable.addrOf 49 ∧ j + 1 = off (i + 1) ∧ Kept s st.data ∧
          st.data.regs.rdx = s.regs.rdx) ∨
        (st.pc = chunk069.toExecutable.addrOf 44 ∧ j + 1 < off (i + 1) ∧ Kept s st.data ∧
          st.data.regs.rdx = s.regs.rdx ∧
          st.data.regs.rax.toBitVec = cellAddr 4 E (j + 1) ∧ st.data.regs.rcx = s.regs.rcx))
      ⟨s, chunk069.toExecutable.addrOf 44⟩ := by
  have htop := hg.top i hi
  have hjn : j < nde := by omega
  obtain ⟨F, hF⟩ := hg.he j hjn
  have hevi := hg.noloop i hi j hj1 hj2
  have hsm := hg.small j hjn
  have heb := hg.eb
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i stc
  have hrdxn : s.regs.rdx.toNat = i := by
    rw [← UInt64.toNat_toBitVec, hrdx, BitVec.toNat_ofNat]; have := hg.nlt; omega
  have hz : stc.zf = false := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl,
      BitVec.ofInt_natCast, hrdxn]
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_sub] at this; have := hg.nlt; omega
  clear_value stc
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.not_false, ↓reduceIte]
  sym =>
  kstep 3
  tactic =>
  rename_i va _ _ stc2
  have hva : va = cellAddr 4 E (j + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrax, Nat.shiftRight_zero,
      ofNat_toNat_bv]
    rw [cellAddr, cellAddr]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hc : (stc2.cf || stc2.zf) = decide (off (i + 1) ≤ j + 1) := by
    simp (config := { zetaDelta := true }) only [hva, ofNat_toNat_u64, hrcx, Nat.shiftRight_zero,
      ofNat_toNat_bv]
    exact cmp_cells E (j + 1) (off (i + 1)) (by omega) (by omega)
  clear_value va stc2; subst hva
  sym =>
  kstep 1
  tactic =>
  simp only [hc]
  by_cases h : off (i + 1) ≤ j + 1
  · simp only [h, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (Or.inr ⟨rfl, by omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)

set_option maxHeartbeats 4000000 in
/-- The row head (`L40d5e0`): `v[i]`, `d[i]`, the row's bounds in `e`; an empty row goes to
`L40d616`. -/
theorem outer1 (s : MachineData) {V D E : BitVec 64} {n nde : Nat} {off ev : Nat → Nat}
    (hg : ScanG s.dmem V D E n nde off ev) (i : Nat) (hi : i < n)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 i) (hrdi : s.regs.rdi.toBitVec = V)
    (hr9 : s.regs.r9.toBitVec = D) (hrsi : s.regs.rsi.toBitVec = E) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => (st.pc = chunk069.toExecutable.addrOf 49 ∧ Kept s st.data ∧
          st.data.regs.rdx = s.regs.rdx) ∨
        (st.pc = chunk069.toExecutable.addrOf 44 ∧ off i < off (i + 1) ∧ Kept s st.data ∧
          st.data.regs.rdx = s.regs.rdx ∧
          st.data.regs.rax.toBitVec = cellAddr 4 E (off i) ∧
          st.data.regs.rcx.toBitVec = cellAddr 4 E (off (i + 1))))
      ⟨s, chunk069.toExecutable.addrOf 30⟩ := by
  have htop := hg.top i hi
  have hmono := hg.mono i hi
  have hdeg := hg.deg i hi
  have heb := hg.eb
  have hrdxn : s.regs.rdx.toNat = i := by
    rw [← UInt64.toNat_toBitVec, hrdx, BitVec.toNat_ofNat]; have := hg.nlt; omega
  obtain ⟨F, hF⟩ := hg.hv i hi
  obtain ⟨F2, hF2⟩ := hg.hd i hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrdi, hrdx, idx8']
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    kaddr
    rw [hr9, hrdx, idx4']
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4 hdeg, Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  sym =>
  kstep 3
  tactic =>
  rename_i vadd _
  have hvadd : vadd = BitVec.ofNat 64 (off (i + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, Nat.shiftRight_zero,
      ofNat_toNat_bv]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  clear_value vadd; subst hvadd
  sym =>
  kstep 1
  tactic =>
  rename_i _ stc
  have hc : (stc.cf || stc.zf) = decide (off (i + 1) ≤ off i) := by
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, hrsi, idx4']
    exact cmp_cells E (off i) (off (i + 1)) (by omega) (by omega)
  clear_value stc
  sym =>
  kstep 1
  tactic =>
  simp only [← Bool.not_or, hc]
  by_cases h : off (i + 1) ≤ off i
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine .done _ (Or.inr ⟨rfl, by omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩) <;>
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, hrsi, idx4']

set_option maxHeartbeats 4000000 in
/-- The row's end (`L40d616`): `i + 1`; leave at `L40d61f` after the last row. -/
theorem next1 (s : MachineData) (n i : Nat) (hn : n < 2 ^ 31) (hi : i < n)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 i) (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 n) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => (st.pc = chunk069.toExecutable.addrOf 53 ∧ i + 1 = n ∧ Kept s st.data) ∨
        (st.pc = chunk069.toExecutable.addrOf 30 ∧ i + 1 < n ∧ Kept s st.data ∧
          st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 1)))
      ⟨s, chunk069.toExecutable.addrOf 49⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i vr _ _ stc
  have hvr : vr = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrdx, Nat.shiftRight_zero,
      ofNat_toNat_bv]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hz : stc.zf = decide (n = i + 1) := by
    simp (config := { zetaDelta := true }) only [hvr, ofNat_toNat_u64, hr11, Nat.shiftRight_zero,
      ofNat_toNat_bv]
    by_cases h : n = i + 1
    · simp [h]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega
  clear_value vr stc; subst hvr
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases h : n = i + 1
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (Or.inl ⟨rfl, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩⟩)
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (Or.inr ⟨rfl, by omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)

/-- The inner loop of row `i`: no entry is `i`; it leaves at `L40d616`. -/
theorem inner_loop (s0 : MachineData) {V D E : BitVec 64} {n nde : Nat} {off ev : Nat → Nat}
    (hg : ScanG s0.dmem V D E n nde off ev) (i : Nat) (hi : i < n) :
    ∀ k j (s : MachineData), off (i + 1) - j = k → off i ≤ j → j < off (i + 1) → Kept s0 s →
      s.regs.rdx.toBitVec = BitVec.ofNat 64 i → s.regs.rax.toBitVec = cellAddr 4 E j →
      s.regs.rcx.toBitVec = cellAddr 4 E (off (i + 1)) →
      Eventually (step1 chunk069.toExecutable)
        (fun st => st.pc = chunk069.toExecutable.addrOf 49 ∧ Kept s0 st.data ∧
          st.data.regs.rdx.toBitVec = BitVec.ofNat 64 i)
        ⟨s, chunk069.toExecutable.addrOf 44⟩ := by
  intro k
  induction k with
  | zero => intro j s hk hj1 hj2; omega
  | succ k ih =>
    intro j s hk hj1 hj2 hks hrdx hrax hrcx
    have hA := inner1 s (hks.1 ▸ hg) i j hi hj1 hj2 hrdx hrax hrcx
    refine eventually_trans _ _ _ _ hA fun ⟨d, pc⟩ hd => ?_
    rcases hd with ⟨hpc, -, hkd, hdx⟩ | ⟨hpc, hlt, hkd, hdx, hax, hcx⟩
    · simp only at hpc hkd hdx; subst hpc
      exact .done _ ⟨rfl, hks.trans hkd, by rw [hdx]; exact hrdx⟩
    · simp only at hpc hkd hdx hax hcx; subst hpc
      exact ih (j + 1) d (by omega) (by omega) hlt (hks.trans hkd) (by rw [hdx]; exact hrdx) hax
        (by rw [hcx]; exact hrcx)

/-- The scan from row `i` on: it leaves at `L40d61f`. -/
theorem scan (s0 : MachineData) {V D E : BitVec 64} {n nde : Nat} {off ev : Nat → Nat}
    (hg : ScanG s0.dmem V D E n nde off ev) :
    ∀ k i (s : MachineData), n - i = k → i < n → Kept s0 s →
      s.regs.rdx.toBitVec = BitVec.ofNat 64 i → s.regs.r11.toBitVec = BitVec.ofNat 64 n →
      s.regs.rdi.toBitVec = V → s.regs.r9.toBitVec = D → s.regs.rsi.toBitVec = E →
      Eventually (step1 chunk069.toExecutable)
        (fun st => st.pc = chunk069.toExecutable.addrOf 53 ∧ Kept s0 st.data)
        ⟨s, chunk069.toExecutable.addrOf 30⟩ := by
  intro k
  induction k with
  | zero => intro i s hk hi; omega
  | succ k ih =>
    intro i s hk hi hks hrdx hr11 hrdi hr9 hrsi
    have hg' : ScanG s.dmem V D E n nde off ev := hks.1 ▸ hg
    have hnext : ∀ d, Kept s0 d → d.regs.rdx.toBitVec = BitVec.ofNat 64 i →
        Eventually (step1 chunk069.toExecutable)
          (fun st => st.pc = chunk069.toExecutable.addrOf 53 ∧ Kept s0 st.data)
          ⟨d, chunk069.toExecutable.addrOf 49⟩ := by
      intro d hkd hdx
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, f13, f14, f15, f16⟩ := hks
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, g13, g14, g15, g16⟩ := id hkd
      refine eventually_trans _ _ _ _ (next1 d n i hg.nlt hi hdx (by rw [g16, ← f16]; exact hr11))
        fun ⟨d', pc⟩ hd' => ?_
      rcases hd' with ⟨hpc, -, hk'⟩ | ⟨hpc, hlt, hk', hdx'⟩
      · simp only at hpc hk'; subst hpc; exact .done _ ⟨rfl, hkd.trans hk'⟩
      · simp only at hpc hk' hdx'; subst hpc
        have hk2 := hkd.trans hk'
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, e13, e14, e15, e16⟩ := hk2
        exact ih (i + 1) d' (by omega) hlt (hkd.trans hk') hdx'
          (by rw [e16, ← f16]; exact hr11) (by rw [e13, ← f13]; exact hrdi)
          (by rw [e14, ← f14]; exact hr9) (by rw [e15, ← f15]; exact hrsi)
    refine eventually_trans _ _ _ _ (outer1 s hg' i hi hrdx hrdi hr9 hrsi) fun ⟨d, pc⟩ hd => ?_
    rcases hd with ⟨hpc, hkd, hdx⟩ | ⟨hpc, hlt, hkd, hdx, hax, hcx⟩
    · simp only at hpc hkd hdx; subst hpc
      exact hnext d (hks.trans hkd) (by rw [hdx]; exact hrdx)
    · simp only at hpc hkd hdx hax hcx; subst hpc
      refine eventually_trans _ _ _ _ (inner_loop s0 hg i hi _ (off i) d rfl (Nat.le_refl _) hlt
        (hks.trans hkd) (by rw [hdx]; exact hrdx) hax hcx) fun ⟨d', pc'⟩ ⟨hpc', hk', hdx'⟩ => ?_
      simp only at hpc' hk' hdx'; subst hpc'
      exact hnext d' hk' hdx'

end

end Track4.Sp.Fn.Harness.SN
