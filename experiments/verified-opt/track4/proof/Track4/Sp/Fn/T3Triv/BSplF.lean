import Track4.Sp.Fn.T3Triv.BSplE

/-!
# TPMC half B: the split's queue entry (364-387)

`bq_182`: `ISELEMENT(active, first)`? (member -> 377), else `ADDELEMENT(active, first)`,
`ACTIVE[nactive] := first`, `jmp .Ltp_n` (388). `bq_195`: `ADDELEMENT(active, v2)`,
`ACTIVE[nactive] := v2`, falling into 388. The bit table at `0x411aa0` is ROM (`bq_rom189`,
`bq_rom203`, as gcc's `tl_rom945`).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg
open NautyVerified.Spec (SetRep bitAt)
open Track4.Sp.Search (sparse_sparseBit)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem bq_bit_addr {j : Nat} (hj : j < 64) :
    0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4266656) = cellAddr 8 sparseBit j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4266656 = 4266656 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [BitVec.zero_add, show BitVec.ofInt 64 (4266656 : Int) = 4266656#64 from rfl]
  bv_omega

section
variable [WellFormedLayout tpProg]

section Rom
use_load_rom

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rdx,8), %rdx` (371). -/
theorem bq_rom189 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 tpProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdx := ⟨bitAt j⟩ } }, tA 372⟩) :
    Eventually (step1 tpProg.toExecutable) Q ⟨s, tA 371⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    pk_tsimp
    rw [hr, bq_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    pk_tsimp
    rw [hr, bq_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rdx,8), %rdx` (385). -/
theorem bq_rom203 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hr : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 tpProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdx := ⟨bitAt j⟩ } }, tA 386⟩) :
    Eventually (step1 tpProg.toExecutable) Q ⟨s, tA 385⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    pk_tsimp
    rw [hr, bq_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    pk_tsimp
    rw [hr, bq_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end Rom

set_option maxHeartbeats 12000000 in
/-- **364-376**: `ISELEMENT(active, first)`? If not, `ADDELEMENT` and `ACTIVE[nactive] := first`. -/
theorem bq_182 (t : MachineData) (P : RP) (st : RefineSt P.n) (L : Array Nat) (w : RefineSt P.n)
    (first v2 : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hU : TPU t P st L w first v2 V s) (hfn : first < P.n) (hq : w.queue.size < P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m => (m.pc = tA 388 ∧ w.active.mem first = false ∧ ∃ V', TPC t P st L (w.push first) V' m.data ∧
        m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r10 = s.regs.r10) ∨
      (m.pc = tA 377 ∧ w.active.mem first = true ∧ TPU t P st L w first v2 V m.data ∧
        m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r10 = s.regs.r10))
      ⟨s, tA 364⟩ := by
  have hm := hU.mem
  have hrsp := hU.mach.rsp
  have hab := hU.mach.rom.2
  have hn1 := hF.nm.nlt
  have hiM : first / 64 < P.M := by have := hF.nm.nM; omega
  have hqc : w.queue.size < P.c2 := by have := hF.c2; omega
  have hdi32 : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 first := bq_sw32 _ _ hU.rdi (by omega)
  obtain ⟨Fp, hFp⟩ := pk_pact_load hm
  sym =>
  kstep 1
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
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
  kstep 3
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = cellAddr 8 P.pact (first / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, pk_lo32, hdi32,
      pk_sar6 (show first < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show first / 64 < 2147483648 by omega), BitVec.ofInt_toInt]
    exact pk_idx8 (by omega)
  have hrdx : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (first % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact tl_and63 first _ hdi32
  have hU1 : TPU t P st L w first v2 V s1 := by
    subst hs1; exact hU.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  have g1 : s1.regs.rbx = s.regs.rbx ∧ s1.regs.r10 = s.regs.r10 := by subst hs1; exact ⟨rfl, rfl⟩
  clear hs1
  refine bq_rom189 _ (first % 64) (Nat.mod_lt _ (by decide)) hU1.mach.rom.1 hU1.mach.rom.2 hrdx ?_
  have hm1 := hU1.mem
  have hab1 := hU1.mach.rom.2
  obtain ⟨Fa, ha⟩ := aw_load hm1 hiM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; simp only [hrax]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  try intro _
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = !(V.aw (first / 64)).getMsbD (first % 64) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.words, pk_word]
    exact tl_and_bitAt (Nat.mod_lt _ (by decide))
  have hmem : w.active.mem first = (V.aw (first / 64)).getMsbD (first % 64) :=
    tl_mem_bit hU.rep.act hfn
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, hcnd]
  cases hb : (V.aw (first / 64)).getMsbD (first % 64)
  case true =>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, by rw [hmem, hb],
      hU1.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl, g1.1, g1.2⟩)
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; simp only [hrax]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  try intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; simp only [hrax]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hfirst : Mem.storeInt _ _ 8 _ = dm2
  have hfirst' : dm2 = Mem.storeInt s1.dmem (cellAddr 8 P.pact (first / 64)) 8
      (V.aw (first / 64) ||| bitAt (first % 64)).toInt := by
    rw [← hfirst]; exact tl_st_eq (by kaddr; simp only [hrax])
      (by simp only [Track4.words, pk_word])
  clear hfirst
  have hm2 := aw_store hm1 hiM (V.aw (first / 64) ||| bitAt (first % 64))
  have hab2 := hab1.store ha (Int.toBytes_length _ _) (V.aw (first / 64) ||| bitAt (first % 64)).toInt
  rw [← hfirst'] at hm2 hab2
  clear hfirst'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm2 hqc).choose_spec ?_
    kaddr
    simp only [hU1.r8]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hfirst : Mem.storeInt _ _ 4 _ = dm3
  have hfirst' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.p2 w.queue.size) 4 (first : Int) := by
    rw [← hfirst]; exact tl_st_eq (by kaddr; simp only [hU1.r8])
      (tc_st32 _ _ (bq_sw32 _ _ hU1.rdi (by omega)) (by omega))
  clear hfirst
  obtain ⟨hm3, hab3⟩ := bw2_st hm2 hab2 hqc hfirst'.symm rfl
  refine pk_ckpt fun s3 hs3 => ?_
  have e3 : BS s3 s1 := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k3 : s3.dmem = dm3 ∧ s3.regs.rbx = s1.regs.rbx ∧ s3.regs.r10 = s1.regs.r10 := by
    subst hs3; exact ⟨rfl, rfl, rfl⟩
  clear hs3
  rw [← k3.1] at hm3 hab3
  have hH := hU1.fin hfn hm3 hab3 e3
  sym =>
  kstep 1
  tactic =>
  exact .done _ (Or.inl ⟨rfl, by rw [hmem, hb], _, hH, k3.2.1.trans g1.1, k3.2.2.trans g1.2⟩)

set_option maxHeartbeats 12000000 in
/-- **377-387**: `ADDELEMENT(active, v2)`, `ACTIVE[nactive] := v2`. -/
theorem bq_195 (t : MachineData) (P : RP) (st : RefineSt P.n) (L : Array Nat) (w : RefineSt P.n)
    (first v2 : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hU : TPU t P st L w first v2 V s) (hfn : v2 < P.n) (hq : w.queue.size < P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 388 ∧ ∃ V', TPC t P st L (w.push v2) V' m.data ∧
        m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r10 = s.regs.r10)
      ⟨s, tA 377⟩ := by
  have hm := hU.mem
  have hrsp := hU.mach.rsp
  have hab := hU.mach.rom.2
  have hn1 := hF.nm.nlt
  have hiM : v2 / 64 < P.M := by have := hF.nm.nM; omega
  have hqc : w.queue.size < P.c2 := by have := hF.c2; omega
  have hdi32 : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2 := bq_sw32 _ _ hU.rcx (by omega)
  obtain ⟨Fp, hFp⟩ := pk_pact_load hm
  sym =>
  kstep 1
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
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
  kstep 3
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = cellAddr 8 P.pact (v2 / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, pk_lo32, hdi32,
      pk_sar6 (show v2 < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show v2 / 64 < 2147483648 by omega), BitVec.ofInt_toInt]
    exact pk_idx8 (by omega)
  have hrdx : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (v2 % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact tl_and63 v2 _ hdi32
  have hU1 : TPU t P st L w first v2 V s1 := by
    subst hs1; exact hU.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  have g1 : s1.regs.rbx = s.regs.rbx ∧ s1.regs.r10 = s.regs.r10 := by subst hs1; exact ⟨rfl, rfl⟩
  clear hs1
  refine bq_rom203 _ (v2 % 64) (Nat.mod_lt _ (by decide)) hU1.mach.rom.1 hU1.mach.rom.2 hrdx ?_
  have hm1 := hU1.mem
  have hab1 := hU1.mach.rom.2
  obtain ⟨Fa, ha⟩ := aw_load hm1 hiM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; simp only [hrax]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  try intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; simp only [hrax]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hv2 : Mem.storeInt _ _ 8 _ = dm2
  have hv2' : dm2 = Mem.storeInt s1.dmem (cellAddr 8 P.pact (v2 / 64)) 8
      (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt := by
    rw [← hv2]; exact tl_st_eq (by kaddr; simp only [hrax])
      (by simp only [Track4.words, pk_word])
  clear hv2
  have hm2 := aw_store hm1 hiM (V.aw (v2 / 64) ||| bitAt (v2 % 64))
  have hab2 := hab1.store ha (Int.toBytes_length _ _) (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt
  rw [← hv2'] at hm2 hab2
  clear hv2'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm2 hqc).choose_spec ?_
    kaddr
    simp only [hU1.r8]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hv2 : Mem.storeInt _ _ 4 _ = dm3
  have hv2' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.p2 w.queue.size) 4 (v2 : Int) := by
    rw [← hv2]; exact tl_st_eq (by kaddr; simp only [hU1.r8])
      (tc_st32 _ _ (bq_sw32 _ _ hU1.rcx (by omega)) (by omega))
  clear hv2
  obtain ⟨hm3, hab3⟩ := bw2_st hm2 hab2 hqc hv2'.symm rfl
  refine pk_ckpt fun s3 hs3 => ?_
  have e3 : BS s3 s1 := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k3 : s3.dmem = dm3 ∧ s3.regs.rbx = s1.regs.rbx ∧ s3.regs.r10 = s1.regs.r10 := by
    subst hs3; exact ⟨rfl, rfl, rfl⟩
  clear hs3
  rw [← k3.1] at hm3 hab3
  have hH := hU1.fin hfn hm3 hab3 e3
  exact .done _ ⟨rfl, _, hH, k3.2.1.trans g1.1, k3.2.2.trans g1.2⟩

end

end Track4.Sp.Fn.T3Triv
