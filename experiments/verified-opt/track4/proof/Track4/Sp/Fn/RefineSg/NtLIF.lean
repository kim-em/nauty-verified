import Track4.Sp.Fn.RefineSg.NtLIA

/-!
# `refine_sg`'s cell loop, `NtInsSeg` part F: which of the two is queued (655-668)

`ni_655`: `v3 - v2 < v2 - first`? (to 736: queue `v2`). `ni_658`: `ISELEMENT(active, first)`?
(to 736, or 669 with the word `rdx`, its address `rcx` and the bit `rsi`). `ni_rom666`: the
`bit[]` load.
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

theorem ID.mv {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {s : RefineSt P.n}
    {first v2 : Nat} {V : BV} {m m' : MachineData} (h : ID t P T i s first v2 V m)
    (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom) (hdf : m'.df = m.df)
    (hr : m'.regs.rsp = m.regs.rsp ∧ m'.regs.r12 = m.regs.r12 ∧ m'.regs.r15 = m.regs.r15 ∧
      m'.regs.rbx = m.regs.rbx ∧ m'.regs.r11 = m.regs.r11 ∧ m'.regs.r14 = m.regs.r14 ∧
      m'.regs.r9 = m.regs.r9 ∧ m'.regs.rax = m.regs.rax ∧ m'.regs.rdi = m.regs.rdi ∧
      m'.regs.r8 = m.regs.r8) : ID t P T i s first v2 V m' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hr
  exact ⟨h.cm.mv hmem hrom e1 hdf e2 e3 e4, h.s10, by rw [e5]; exact h.r11, by rw [e6]; exact h.r14,
    by rw [e7]; exact h.r9, by rw [e8]; exact h.rax, by rw [e9]; exact h.rdi, by rw [e10]; exact h.r8⟩

section
variable [WellFormedLayout refineSgProg]

section Rom
use_load_rom

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rsi,8), %rsi` (666). -/
theorem ni_rom666 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rsi.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rsi := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 667⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 666⟩ := by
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
/-- `mov bit(,%rcx,8), %rcx` (744). -/
theorem ni_rom744 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rcx := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 745⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 744⟩ := by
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
/-- **655-657**. -/
theorem ni_655 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hD : ID t P T i s first v2 V m) (hbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v3)
    (hf2 : first < v2) (h23 : v2 < v3) (hv3 : v3 < 2 ^ 30) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ID t P T i s first v2 V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 736 1555) ∧ v3 - v2 < v2 - first) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 658 1555) ∧ ¬ v3 - v2 < v2 - first)))
      ⟨m, refineSgProg.toExecutable.addrOf 655⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hb1 : s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 - v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hbp, hD.r14,
      Track4.Fn.RefineP.pk_sw3264]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  have hD1 : ID t P T i s first v2 V s1 := by
    subst hs1; exact hD.mv rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (sf.sf != sf.of) = decide (v3 - v2 < v2 - first) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, hb1, hD1.r9,
      Track4.Fn.RefineP.pk_sw3264]
    rw [cond_l32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_lt]
  refine pk_ckpt fun s2 hs2 => ?_
  have hD2 : ID t P T i s first v2 V s2 := by
    subst hs2; exact hD1.mv rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f5 : s2.status = sf := by subst hs2; rfl
  clear hs2
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, f5, hcnd]
  by_cases hc : v3 - v2 < v2 - first
  · simp only [decide_eq_true hc, ↓reduceIte]
    exact .done _ ⟨hD2, Or.inl ⟨rfl, hc⟩⟩
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hD2, Or.inr ⟨rfl, hc⟩⟩

set_option maxHeartbeats 12000000 in
/-- **658-668**: `ISELEMENT(active, first)`? -/
theorem ni_658 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hD : ID t P T i s first v2 V m) (hfn : first < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ID t P T i s first v2 V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 736 1555) ∧ s.active.mem first = true) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 669 1555) ∧ s.active.mem first = false ∧
           m'.data.regs.rcx.toBitVec = cellAddr 8 P.pact (first / 64) ∧
           m'.data.regs.rdx.toBitVec = V.aw (first / 64) ∧
           m'.data.regs.rsi.toBitVec = bitAt (first % 64))))
      ⟨m, refineSgProg.toExecutable.addrOf 658⟩ := by
  have hC := hD.cm
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hiM : first / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fp, hFp⟩ := pk_pact_load hm
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
  sym =>
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 4
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrcx : s1.regs.rcx.toBitVec = cellAddr 8 P.pact (first / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_lo32, hD.rdi,
      pk_sar6 (show first < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show first / 64 < 2147483648 by omega), BitVec.ofInt_toInt]
    exact pk_idx8 (by omega)
  have hrsi : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (first % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact ni_and63 first _ hD.rdi
  have hD1 : ID t P T i s first v2 V s1 := by
    subst hs1; exact hD.mv rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  have hm1 := hD1.cm.at_.mem
  obtain ⟨Fa, ha⟩ := aw_load hm1 hiM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; rw [hrcx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, Track4.words, pk_word]
  refine pk_ckpt fun s2 hs2 => ?_
  have hrdx : s2.regs.rdx.toBitVec = V.aw (first / 64) := by subst hs2; rfl
  have hrsi2 : s2.regs.rsi.toBitVec = BitVec.ofNat 64 (first % 64) := by subst hs2; exact hrsi
  have hrcx2 : s2.regs.rcx.toBitVec = cellAddr 8 P.pact (first / 64) := by subst hs2; exact hrcx
  have hD2 : ID t P T i s first v2 V s2 := by
    subst hs2; exact hD1.mv rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrom2 : s2.rom = sparseImage.romMem := by
    subst hs2; exact hD1.cm.at_.mach.rom.1
  clear hs2
  refine ni_rom666 _ (first % 64) (Nat.mod_lt _ (by decide)) hrom2 hD2.cm.at_.mach.rom.2 hrsi2 ?_
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hj : first % 64 < 64 := Nat.mod_lt _ (by decide)
  have hcnd : sf.zf = !(V.aw (first / 64)).getMsbD (first % 64) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, hrdx]
    exact ni_and_bitAt hj
  have hmem : s.active.mem first = (V.aw (first / 64)).getMsbD (first % 64) :=
    ni_mem_bit hC.rep.act hfn
  refine pk_ckpt fun s3 hs3 => ?_
  have hD3 : ID t P T i s first v2 V s3 := by
    subst hs3; exact hD2.mv rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g : s3.status = sf ∧ s3.regs.rcx.toBitVec = cellAddr 8 P.pact (first / 64) ∧
      s3.regs.rdx.toBitVec = V.aw (first / 64) ∧ s3.regs.rsi.toBitVec = bitAt (first % 64) := by
    subst hs3; exact ⟨rfl, hrcx2, hrdx, rfl⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4⟩ := g
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, g1, hcnd]
  cases hb : (V.aw (first / 64)).getMsbD (first % 64)
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hD3, Or.inr ⟨rfl, by rw [hmem, hb], g2, g3, g4⟩⟩
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hD3, Or.inl ⟨rfl, by rw [hmem, hb]⟩⟩

end

end Track4.Sp.Fn.RefineSg
