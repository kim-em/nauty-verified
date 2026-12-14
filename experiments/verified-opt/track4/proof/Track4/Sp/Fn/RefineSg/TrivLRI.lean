import Track4.Sp.Fn.RefineSg.TrivLRH

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: `first` queued (939-953)

`tl_939`: `ISELEMENT(active, first)`? (to 961, or 950 with the word in `rcx`, the bit in `rdi`,
its address in `rsi`). `tl_950`: `ADDELEMENT(active, first)`, `ACTIVE[nactive] := first` -> 954.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)
open NautyVerified.Spec (SetRep bitAt)
open Track4.Sp.Search (sparse_sparseBit)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section
variable [WellFormedLayout refineSgProg]

section Rom
use_load_rom

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rdi,8), %rdi` (945). -/
theorem tl_rom945 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rdi.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdi := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 946⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 945⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    pk_tsimp
    rw [hr, pk_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    pk_tsimp
    rw [hr, pk_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rsi,8), %rsi` (968). -/
theorem tl_rom968 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rsi.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rsi := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 969⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 968⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    pk_tsimp
    rw [hr, pk_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    pk_tsimp
    rw [hr, pk_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end Rom

set_option maxHeartbeats 12000000 in
/-- **939-949**: `ISELEMENT(active, first)`? -/
theorem tl_939 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hU : TLU t P L q w first v2 V s) (hfn : first < P.n) :
    Eventually (step1 refineSgProg.toExecutable) (fun m => TLU t P L q w first v2 V m.data ∧
      ((m.pc = refineSgProg.toExecutable.addrOf (min 961 1555) ∧ w.active.mem first = true) ∨
       (m.pc = refineSgProg.toExecutable.addrOf 950 ∧ w.active.mem first = false ∧
         m.data.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64) ∧
         m.data.regs.rcx.toBitVec = V.aw (first / 64) ∧
         m.data.regs.rdi.toBitVec = bitAt (first % 64))))
      ⟨s, refineSgProg.toExecutable.addrOf 939⟩ := by
  have hm := hU.mem
  have hrsp := hU.mach.rsp
  have hn1 := hF.nm.nlt
  have hiM : first / 64 < P.M := by have := hF.nm.nM; omega
  have hbx32 : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 first := by
    rw [hU.rbx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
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
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrcx : s1.regs.rcx.toBitVec = BitVec.ofNat 64 (first / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_lo32, hbx32,
      pk_sar6 (show first < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show first / 64 < 2147483648 by omega), BitVec.ofInt_toInt]
  have hrdi : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (first % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact tl_and63 first _ hbx32
  have hrsi : s1.regs.rsi.toBitVec = P.pact := by subst hs1; rfl
  have hU1 : TLU t P L q w first v2 V s1 := by
    subst hs1; exact hU.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  clear hs1
  refine tl_rom945 _ (first % 64) (Nat.mod_lt _ (by decide)) hU1.mach.rom.1 hU1.mach.rom.2 hrdi ?_
  have hm1 := hU1.mem
  obtain ⟨Fa, ha⟩ := aw_load hm1 hiM
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; rw [hrsi, hrcx, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, Track4.words, pk_word]
  refine pk_ckpt fun s2 hs2 => ?_
  have hrcx2 : s2.regs.rcx.toBitVec = V.aw (first / 64) := by subst hs2; rfl
  have hrsi2 : s2.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hrsi, hrcx]
    exact pk_idx8 (by omega)
  have hrdi2 : s2.regs.rdi.toBitVec = bitAt (first % 64) := by subst hs2; rfl
  have hU2 : TLU t P L q w first v2 V s2 := by
    subst hs2; exact hU1.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  clear hs2
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hj : first % 64 < 64 := Nat.mod_lt _ (by decide)
  have hcnd : sf.zf = !(V.aw (first / 64)).getMsbD (first % 64) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, hrcx2, hrdi2]
    exact tl_and_bitAt hj
  have hmem : w.active.mem first = (V.aw (first / 64)).getMsbD (first % 64) :=
    tl_mem_bit hU.rep.act hfn
  refine pk_ckpt fun s3 hs3 => ?_
  have hU3 : TLU t P L q w first v2 V s3 := by
    subst hs3; exact hU2.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  have g : s3.status = sf ∧ s3.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64) ∧
      s3.regs.rcx.toBitVec = V.aw (first / 64) ∧ s3.regs.rdi.toBitVec = bitAt (first % 64) := by
    subst hs3; exact ⟨rfl, hrsi2, hrcx2, hrdi2⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4⟩ := g
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, g1, hcnd]
  cases hb : (V.aw (first / 64)).getMsbD (first % 64)
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hU3, Or.inr ⟨rfl, by rw [hmem, hb], g2, g3, g4⟩⟩
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hU3, Or.inl ⟨rfl, by rw [hmem, hb]⟩⟩

end

end Track4.Sp.Fn.RefineSg
