import Track4.Sp.Fn.Doref.Slots

/-!
# `doref`: `if ((tvpos = nextelement(active, M, -1)) < 0) tvpos = 0;`

gcc inlines `nextelement` (`L407485` to `L4074e5`). `tvpos` (in `ebp`) is read only on the
`invarproc` path, which `doref` does not take (`invarproc = NULL`), so these lemmas only show that
the scan reaches `L4074e5` (index 61) reading the words of `active` and changing no memory, `df`,
`rsp`, `rbx`, `r12` to `r15`.

* `scan_tail` (`L4074d3`, the `bsr` block), `scan_zero` (`L407788`), `scan_one` (`L407770`, `m = 1`),
  `scan_loop` (`L4074c5`, words `1 … m-1`, by induction), `seg_scan` (`L407485`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Fn.Doref

open Track4.Sparse Track4.Sp.NautyState

/-- What the scan keeps. -/
def Keep (s s' : MachineData) : Prop :=
  s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbx = s.regs.rbx ∧
    s'.regs.r12 = s.regs.r12 ∧ s'.regs.r13 = s.regs.r13 ∧ s'.regs.r14 = s.regs.r14 ∧
    s'.regs.r15 = s.regs.r15

section Scan
attribute [local instance] chunk042_layout

/-- The scan is over, at `L4074e5`. -/
def ScanDone (s : MachineData) (st : MachineState) : Prop :=
  st.pc = chunk042.toExecutable.addrOf 61 ∧ Keep s st.data

set_option maxHeartbeats 4000000 in
/-- `L4074d3`: `bsr %rdx, %rdx; xor %eax, %eax; xor $63, %rdx; lea (%rsi,%rdx), %ebp;
test %ebp, %ebp; cmovs %eax, %ebp`. -/
theorem scan_tail (s0 s : MachineData) (hk : Keep s0 s) :
    Eventually (step1 chunk042.toExecutable) (ScanDone s0)
      ⟨s, chunk042.toExecutable.addrOf 54⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
  sym =>
  kstep 7
  tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [Keep]
  split <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

set_option maxHeartbeats 4000000 in
/-- `L407788: xor %ebp, %ebp; jmp L4074e5`. -/
theorem scan_zero (s0 s : MachineData) (hk : Keep s0 s) :
    Eventually (step1 chunk042.toExecutable) (ScanDone s0)
      ⟨s, chunk042.toExecutable.addrOf 234⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
  sym =>
  kstep 3
  tactic =>
  exact .done _ ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4074c5`, the scan over words `1 … m-1`: `mov (%r15,%rax,8), %rdx; mov %eax, %esi;
test %rdx, %rdx; je L4074b8` and `L4074b8: add $1, %rax; cmp %rax, %rcx; je L407788`. -/
theorem scan_loop (s0 : MachineData) (M : Nat) (pact : BitVec 64) (aw : Nat → Int)
    (hM : M < 2 ^ 31)
    (hA : ∀ i < M, ∃ F, s0.dmem =⋆ Eq ((Int.toBytes 8 (aw i)).At (cellAddr 8 pact i)) ⋆ F) :
    ∀ (k : Nat) (s : MachineData) (i : Nat), i + k + 1 = M → Keep s0 s →
      s.regs.r15.toBitVec = pact → s.regs.rax.toBitVec = BitVec.ofNat 64 i →
      s.regs.rcx.toBitVec = BitVec.ofNat 64 M →
      Eventually (step1 chunk042.toExecutable) (ScanDone s0)
        ⟨s, chunk042.toExecutable.addrOf 48⟩ := by
  intro k
  induction k with
  | zero =>
    intro s i hi hk hr15 hrax hrcx
    obtain ⟨F, hF⟩ := hA i (by omega)
    rw [← hk.1] at hF
    sym =>
    kstep 2
    case h_mem => tactic =>
      exact sep_at hF (by
        simp (config := { zetaDelta := true }) only [cellAddr, address_size, ofNat_toNat_u64,
          BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
          ofInt_disp_zero, BitVec.add_zero, ofInt_i64, Int64.toBitVec_ofNat, hr15, hrax,
          BitVec.ofInt_ofNat, BitVec.ofInt_natCast] <;> bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    sym =>
    kstep 3
    tactic =>
    rename_i tv _
    have htv : tv = BitVec.ofInt 64 (aw i) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.ofNat_toNat, BitVec.and_self, ofInt_bytes8]
    clear_value tv; subst htv
    by_cases hz : BitVec.ofInt 64 (aw i) = 0#64
    · have hc : (BitVec.ofInt 64 (aw i) == BitVec.zero 64) = true := by simp [hz, BitVec.zero]
      simp only [hc, ↓reduceIte]
      sym =>
      kstep 4
      tactic =>
      rename_i va _ vc _
      have hva : va = 1#64 + s.regs.rax.toBitVec := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0']
      clear_value va; subst hva
      have hvc : vc = s.regs.rcx.toBitVec - (1#64 + s.regs.rax.toBitVec) := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0']
      clear_value vc; subst hvc
      simp only [cond_z64, hrcx, hrax]
      have he : BitVec.ofNat 64 M = 1#64 + BitVec.ofNat 64 i := by
        bv_omega
      simp only [he, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact scan_zero s0 _ hk
    · have hc : (BitVec.ofInt 64 (aw i) == BitVec.zero 64) = false := by
        simpa [BitVec.zero] using hz
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      rename_i cnt
      have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      all_goals (try simp only [ite_False', ite_false, ↓reduceIte, Bool.false_eq_true])
      sym => kstep 0; tactic =>
      exact scan_tail s0 _ hk
  | succ k ih =>
    intro s i hi hk hr15 hrax hrcx
    obtain ⟨F, hF⟩ := hA i (by omega)
    rw [← hk.1] at hF
    sym =>
    kstep 2
    case h_mem => tactic =>
      exact sep_at hF (by
        simp (config := { zetaDelta := true }) only [cellAddr, address_size, ofNat_toNat_u64,
          BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
          ofInt_disp_zero, BitVec.add_zero, ofInt_i64, Int64.toBitVec_ofNat, hr15, hrax,
          BitVec.ofInt_ofNat, BitVec.ofInt_natCast] <;> bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    sym =>
    kstep 3
    tactic =>
    rename_i tv _
    have htv : tv = BitVec.ofInt 64 (aw i) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.ofNat_toNat, BitVec.and_self, ofInt_bytes8]
    clear_value tv; subst htv
    by_cases hz : BitVec.ofInt 64 (aw i) = 0#64
    · have hc : (BitVec.ofInt 64 (aw i) == BitVec.zero 64) = true := by simp [hz, BitVec.zero]
      simp only [hc, ↓reduceIte]
      sym =>
      kstep 4
      tactic =>
      rename_i va _ vc _
      have hva : va = 1#64 + s.regs.rax.toBitVec := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0']
      clear_value va; subst hva
      have hvc : vc = s.regs.rcx.toBitVec - (1#64 + s.regs.rax.toBitVec) := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0']
      clear_value vc; subst hvc
      simp only [cond_z64, hrcx, hrax]
      have he : ¬ (BitVec.ofNat 64 M = 1#64 + BitVec.ofNat 64 i) := by
        bv_omega
      simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact ih _ (i + 1) (by omega) hk hr15
        (by show 1#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1); bv_omega) hrcx
    · have hc : (BitVec.ofInt 64 (aw i) == BitVec.zero 64) = false := by
        simpa [BitVec.zero] using hz
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      rename_i cnt
      have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      all_goals (try simp only [ite_False', ite_false, ↓reduceIte, Bool.false_eq_true])
      sym => kstep 0; tactic =>
      exact scan_tail s0 _ hk

set_option maxHeartbeats 4000000 in
/-- `L407770` (`m = 1`): `test %rdx, %rdx; je L407788; bsr %rdx, %rbp; xor $63, %ebp;
jmp L4074e5`. -/
theorem scan_one (s0 s : MachineData) (hk : Keep s0 s) :
    Eventually (step1 chunk042.toExecutable) (ScanDone s0)
      ⟨s, chunk042.toExecutable.addrOf 227⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i tv _
  have htv : tv = s.regs.rdx.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self]
  clear_value tv; subst htv
  by_cases hz : s.regs.rdx.toBitVec = 0#64
  · have hc : (s.regs.rdx.toBitVec == BitVec.zero 64) = true := by simp [hz, BitVec.zero]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact scan_zero s0 _ hk
  · have hc : (s.regs.rdx.toBitVec == BitVec.zero 64) = false := by simpa [BitVec.zero] using hz
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 3
    tactic =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
    refine .done _ ⟨rfl, ?_⟩
    simp (config := { zetaDelta := true }) only [Keep]
    split <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`L407485`, the inlined `nextelement(active, M, -1)`**: from `doref`'s body (`rsp = r - 136`,
`m` at `r + 80`, `active` in `r15`), the scan reaches `L4074e5` changing no memory. -/
theorem seg_scan (s : MachineData) (r : BitVec 64) (M : Nat) (pact : BitVec 64) (aw : Nat → Int)
    (hM0 : 0 < M) (hM : M < 2 ^ 31) (hrsp : s.regs.rsp.toBitVec = r - 136)
    (hr15 : s.regs.r15.toBitVec = pact) {bm : List UInt8} {Fm : Mem 64 → Prop}
    (hbm : bm.length = 4) (hbmv : BitVec.ofInt 32 (Int.ofBytes bm) = BitVec.ofInt 32 M)
    (hmM : s.dmem =⋆ Eq (bm.At (r + 80)) ⋆ Fm)
    (hA : ∀ i < M, ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 (aw i)).At (cellAddr 8 pact i)) ⋆ F) :
    Eventually (step1 chunk042.toExecutable) (ScanDone s)
      ⟨s, chunk042.toExecutable.addrOf 32⟩ := by
  obtain ⟨F0, hF0⟩ := hA 0 hM0
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at hmM (by daddr)
  case h_len => exact hbm
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, address_size, ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
        ofInt_disp_zero, BitVec.add_zero, ofInt_i64, Int64.toBitVec_ofNat, hr15,
        BitVec.ofInt_ofNat, BitVec.ofInt_natCast] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i cv _
  have hcv : cv = BitVec.ofInt 32 (M : Int) - 1#32 := by
    simp (config := { zetaDelta := true }) only [hbmv]
  clear_value cv; subst hcv
  sym =>
  kstep 1
  tactic =>
  simp only [cond_z32]
  by_cases hM1 : M = 1
  · subst hM1
    simp only [show BitVec.ofInt 32 ((1 : Nat) : Int) = 1#32 from rfl, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine scan_one s _ ?_
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hne : ¬ BitVec.ofInt 32 (M : Int) = 1#32 := by
      intro h; apply hM1
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofInt] at this
      simp at this; omega
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i tv _
    have htv : tv = BitVec.ofInt 64 (aw 0) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self, ofInt_bytes8]
    clear_value tv; subst htv
    by_cases hz : BitVec.ofInt 64 (aw 0) = 0#64
    · have hc : (BitVec.ofInt 64 (aw 0) == BitVec.zero 64) = true := by simp [hz, BitVec.zero]
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      case h_mem => tactic => exact sep_at hmM (by daddr)
      case h_len => exact hbm
      kstep 0
      tactic =>
      sym =>
      kstep 4
      tactic =>
      rename_i vc _
      have hvc : vc = BitVec.ofNat 64 M := by
        have e2 : (-2 : Int64).toBitVec = 0xfffffffffffffffe#64 := by decide
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.ofInt_toInt,
          address_size, ofInt_zero64, BitVec.add_zero, ofInt_i64, hbmv, ofNat_toNat_bv,
          BitVec.ofInt_natCast, e2, ofInt_disp_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
          ofNat_toNat_u64]
        bv_omega
      clear_value vc; subst hvc
      exact scan_loop s M pact aw hM hA (M - 2) _ 1 (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        hr15 rfl rfl
    · have hc : (BitVec.ofInt 64 (aw 0) == BitVec.zero 64) = false := by
        simpa [BitVec.zero] using hz
      simp only [hc, Bool.not_false, ↓reduceIte]
      sym =>
      kstep 3
      tactic =>
      refine scan_tail s _ ?_
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Scan

end Track4.Sp.Fn.Doref
