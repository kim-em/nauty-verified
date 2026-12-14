import Track4.Sp.Fn.RefineSg.DistCIE

/-!
# `InstSeg`, part F: the two-fragment push, its tests (1332-1345)

`ia_1332`: `v3 - v2 < v2 - first`? (1355: queue `v2`). `ia_1336`: `first` active? (1355, else
1346 with the word and the bit). `ia_rom1341`, `ia_rom1363`: the `bit[]` loads.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Spec (SetRep bitAt)
open Track4.Sp.Search (sparse_sparseBit)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem ia_and63 (x : Nat) (r : BitVec 32) (hr : r = BitVec.ofNat 32 x) :
    BitVec.setWidth 64 (r &&& 63#32) = BitVec.ofNat 64 (x % 64) := by
  subst hr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **1346**: `first` not active; `rdi = bit(first % 64)`, `rsi = &active[first / 64]`, `rdx` its
word. -/
structure DiI46 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (m : MachineData) : Prop where
  tt : T1371 t P σ first v2 v3 last V m
  rdi : m.regs.rdi.toBitVec = bitAt (first % 64)
  rsi : m.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64)
  rdx : m.regs.rdx.toBitVec = V.aw (first / 64)

theorem T1371.di_mv {t : MachineData} {P : RP} {σ : RefineSt P.n} {first v2 v3 last : Nat} {V : BV}
    {m m' : MachineData} (h : T1371 t P σ first v2 v3 last V m)
    (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom) (hrsp : m'.regs.rsp = m.regs.rsp)
    (hdf : m'.df = m.df) (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx)
    (h13 : m'.regs.r13 = m.regs.r13) (hbp : m'.regs.rbp = m.regs.rbp)
    (hbx : m'.regs.rbx = m.regs.rbx) (h14 : m'.regs.r14 = m.regs.r14)
    (h11 : m'.regs.r11 = m.regs.r11) (h10 : m'.regs.r10 = m.regs.r10)
    (hax : m'.regs.rax = m.regs.rax) : T1371 t P σ first v2 v3 last V m' :=
  ⟨h.dm.mv hmem hrom hrsp hdf h12 h15 h8 hcx, by rw [h13]; exact h.r13, by rw [hbp]; exact h.rbp,
    by rw [hbx]; exact h.rbx, by rw [h14]; exact h.r14, by rw [h11]; exact h.r11,
    by rw [h10]; exact h.r10, by rw [hax]; exact h.rax, h.s10⟩

section
variable [WellFormedLayout refineSgProg]

section Rom
use_load_rom

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rdi,8), %rdi` (1341). -/
theorem ia_rom1341 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rdi.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdi := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 1342⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 1341⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rsi,8), %rsi` (1363). -/
theorem ia_rom1363 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rsi.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rsi := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 1364⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 1363⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    dt_tsimp
    rw [hr, dt_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end Rom

set_option maxHeartbeats 8000000 in
/-- **1332-1335**: `v3 - v2 < v2 - first`? -/
theorem ia_1332 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hT : T1371 t P σ first v2 v3 last V m)
    (h1 : first < v2) (h2 : v2 < v3) (h3 : v3 ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => T1371 t P σ first v2 v3 last V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 1355 1555) ∧ ¬ v2 - first ≤ v3 - v2) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 1336 1555) ∧ v2 - first ≤ v3 - v2)))
      ⟨m, refineSgProg.toExecutable.addrOf 1332⟩ := by
  have hn1 := hF.nm.nlt
  sym =>
  kstep 3
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (sf.sf != sf.of) = decide (v3 - v2 < v2 - first) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hT.rbx, hT.rbp, hT.r11]
    rw [ia_sub32 (by omega) (by omega), cond_l32, toInt_ofNat32 (by omega),
      toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_lt]
  refine pk_ckpt fun s1 hs1 => ?_
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.rbp = m.regs.rbp ∧
      s1.regs.rbx = m.regs.rbx ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.r10 = m.regs.r10 ∧ s1.regs.rax = m.regs.rax ∧ s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e1
  have hT1 := hT.di_mv e4 e3 e1 e2 e6 e5 e7 e8 e9 e10 e11 e12 e13 e14 e15
  sym =>
  kstep 1
  tactic =>
  simp only [e16, hcnd]
  by_cases hc : v3 - v2 < v2 - first
  · simp only [decide_eq_true hc, ↓reduceIte]
    exact .done _ ⟨hT1, Or.inl ⟨rfl, by omega⟩⟩
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hT1, Or.inr ⟨rfl, by omega⟩⟩

set_option maxHeartbeats 12000000 in
/-- **1336-1345**: `first` active? -/
theorem ia_1336 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hT : T1371 t P σ first v2 v3 last V m)
    (hfn : first < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' =>
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1355 1555) ∧ σ.active.mem first = true ∧
          T1371 t P σ first v2 v3 last V m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1346 1555) ∧ σ.active.mem first = false ∧
          DiI46 t P σ first v2 v3 last V m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1336⟩ := by
  have hD := hT.dm
  have hn1 := hF.nm.nlt
  sym =>
  kstep 3
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdx : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (first / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_lo32, hT.r13,
      pk_sar6 (show first < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show first / 64 < 2147483648 by omega)]
  have hrdi : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (first % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact ia_and63 first _ hT.r13
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.rbp = m.regs.rbp ∧
      s1.regs.rbx = m.regs.rbx ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.r10 = m.regs.r10 ∧ s1.regs.rax = m.regs.rax := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := e1
  have hab1 : Absent sparseBit 512 s1.dmem := by rw [e4]; exact hD.at_.mach.rom.2
  refine ia_rom1341 _ (first % 64) (Nat.mod_lt _ (by decide)) (by rw [e3]; exact hD.at_.mach.rom.1)
    hab1 hrdi ?_
  have hiM : first / 64 < P.M := by have := hF.nm.nM; omega
  have hm1 : s1.dmem =⋆ Body P V := by rw [e4]; exact hD.at_.mem
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hrsi2 : s2.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, e5, hD.act,
      hrdx]
    exact pk_idx8 (by omega)
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.dmem = s1.dmem ∧
      s2.regs.rdi.toBitVec = bitAt (first % 64) ∧ s2.df = m.df ∧ s2.rom = m.rom ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.r8 = m.regs.r8 ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.r13 = m.regs.r13 ∧ s2.regs.rbp = m.regs.rbp ∧
      s2.regs.rbx = m.regs.rbx ∧ s2.regs.r14 = m.regs.r14 ∧ s2.regs.r11 = m.regs.r11 ∧
      s2.regs.r10 = m.regs.r10 ∧ s2.regs.rax = m.regs.rax := by
    subst hs2; exact ⟨e1, rfl, rfl, e2, e3, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩
  clear hs2
  obtain ⟨f1, f2, f3, g2, g3, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ := f1
  have hm2 : s2.dmem =⋆ Body P V := by rw [f2]; exact hm1
  obtain ⟨Fa, ha⟩ := aw_load hm2 hiM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [hrsi2]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hV8 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V.aw (first / 64)))) =
      V.aw (first / 64) := by
    rw [Track4.words, pk_word]
  simp only [hV8]
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = !σ.active.mem first := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, f3]
    rw [ia_and_bitAt (Nat.mod_lt _ (by decide)), ia_mem_bit hD.rep.act hfn]
  refine pk_ckpt fun s3 hs3 => ?_
  have k1 : s3.regs.rsp = m.regs.rsp ∧ s3.dmem = m.dmem ∧ s3.df = m.df ∧ s3.rom = m.rom ∧
      s3.regs.r15 = m.regs.r15 ∧ s3.regs.r12 = m.regs.r12 ∧ s3.regs.r8 = m.regs.r8 ∧
      s3.regs.rcx = m.regs.rcx ∧ s3.regs.r13 = m.regs.r13 ∧ s3.regs.rbp = m.regs.rbp ∧
      s3.regs.rbx = m.regs.rbx ∧ s3.regs.r14 = m.regs.r14 ∧ s3.regs.r11 = m.regs.r11 ∧
      s3.regs.r10 = m.regs.r10 ∧ s3.regs.rax = m.regs.rax ∧ s3.status = sf ∧
      s3.regs.rdi.toBitVec = bitAt (first % 64) ∧
      s3.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64) ∧
      s3.regs.rdx.toBitVec = V.aw (first / 64) := by
    subst hs3
    exact ⟨f1, by rw [f2, e4], g2, g3, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, rfl, f3,
      hrsi2, rfl⟩
  clear hs3
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19⟩ := k1
  have hT3 := hT.di_mv k2 k4 k1 k3 k6 k5 k7 k8 k9 k10 k11 k12 k13 k14 k15
  sym =>
  kstep 1
  tactic =>
  simp only [k16, hcnd]
  cases hmem : σ.active.mem first
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, by trivial, ⟨hT3, k17, k18, k19⟩⟩)
  · simp only [Bool.not_true, Bool.not_false, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, by trivial, hT3⟩)

end

end Track4.Sp.Fn.RefineSg
