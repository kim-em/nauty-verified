import Track4.Fn.T3Refine.NcCountT2

/-!
# The iteration-7 bucket blocks (K4)

* `t9_bload` (`.Ln_counted`): `rdi = S_BUCKET` (A4L: loaded here, after the count loops);
* `t7_counted` (after it, `kNCounted2`): `r8 = S_CELL1`; `bmin = bmax`: `bucket[bmin] = cell2 + 1 - cell1`,
  to `kNMash`; else to `.Ln_fill`;
* `t7_zero_step` (`.Ln_zero`): `bucket[j] = 0`, `++j`, back or `rax = r8` and on to `.Ln_tally`;
* `t7_tally_step` (`.Ln_tally`): `++bucket[count[i]]`, `++i`, back or on to `kNGroups`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- What the bucket loops keep (not `rax`, `rcx`, `rdx`, `rsi`, `r8`, flags, memory). -/
def NcKeepB (d d' : MachineData) : Prop :=
  d'.regs.rdi = d.regs.rdi ∧ d'.regs.rsp = d.regs.rsp ∧ d'.regs.r9 = d.regs.r9 ∧
    d'.regs.r10 = d.regs.r10 ∧ d'.regs.r11 = d.regs.r11 ∧ d'.regs.r12 = d.regs.r12 ∧
    d'.regs.r13 = d.regs.r13 ∧ d'.regs.r14 = d.regs.r14 ∧ d'.regs.r15 = d.regs.r15 ∧
    d'.regs.rbx = d.regs.rbx ∧ d'.regs.rbp = d.regs.rbp ∧ d'.rom = d.rom ∧ d'.df = d.df

omit [WellFormedLayout t3Prog] in
theorem t7_sub (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [WellFormedLayout t3Prog] in
theorem t7_lea1 (x : UInt64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 1)) = x.toBitVec + 1 := by
  rw [show x.toNat = x.toBitVec.toNat from rfl]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
  have h1 : BitVec.ofInt 64 0 = 0#64 := by decide
  have h2 : BitVec.ofInt 64 (Int64.toInt 1) = 1#64 := by decide
  rw [h1, h2, BitVec.add_zero]; rfl

abbrev kNCounted2 : Nat := 406  -- after `.Ln_counted`'s `movq S_BUCKET, %rdi`: `movq S_CELL1, %r8`

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- `.Ln_counted`: `rdi = bucket`. -/
theorem t9_bload (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (ha : At t P s fr d) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNCounted2 ∧
      st.data.regs.rdi.toBitVec = P.pB ∧ NcKeepW d st.data)
      ⟨d, tA kNCounted⟩ := by
  have h1 := fr_load ha.mem SF.bucket
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .bucket rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  exact .done _ ⟨rfl, by simp [nc_ofInt8, ha.fix.bucket], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t7_counted (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 bmin bmax : Nat) (ha : At t P s fr d) (hF : Fx P) (hfc : fr .cell1 = cell1)
    (h12 : cell1 ≤ cell2) (hc2 : cell2 < P.n) (hb : bmin ≤ bmax) (hb2 : bmax ≤ P.n + 1)
    (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 bmax)
    (hdi : d.regs.rdi.toBitVec = P.pB) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      st.data.regs.r8.toBitVec = BitVec.ofNat 64 cell1 ∧ NcKeepB d st.data ∧
      ((bmin = bmax ∧ st.pc = tA kNMash ∧
        At t P { s with bucket := upd s.bucket bmin ((cell2 + 1 - cell1 : Nat) : Int) } fr st.data) ∨
       (bmin ≠ bmax ∧ st.pc = tA kNFill ∧ At t P s fr st.data)))
      ⟨d, tA kNCounted2⟩ := by
  have hnl := hF.nlt
  have h1 := fr_load ha.mem SF.cell1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i w st
  have hz : st.zf = decide (bmin = bmax) := by
    rw [← nc_zf (a := bmin) (b := bmax) (by omega) (by omega)]
    simp (config := {zetaDelta := true}) only [st, w, h10, h11, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases hbe : bmin = bmax
  · simp only [hz, decide_eq_true hbe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i w2 _
    have hbn : bmin < P.n + 2 := by omega
    have hc64 : cell2 + 1 < 2 ^ 64 := by omega
    have hsz : cell2 + 1 - cell1 < 2 ^ 31 := by omega
    have hc1 : cell1 ≤ cell2 + 1 := by omega
    have hw2 : w2 = BitVec.ofNat 64 (cell2 + 1 - cell1) := by
      simp (config := {zetaDelta := true}) only [w2, Nat.shiftRight_zero, t7_lea1, h9,
        Track4.Fn.ofNat_toNat_bv, nc_ofInt8, hfc, BitVec.ofInt_natCast]
      rw [nc_succ, t7_sub _ _ hc1 hc64]
    clear_value w2; subst hw2
    obtain ⟨F, hF1⟩ := bucket_load ha.mem (i := bmin) hbn
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [hdi, h10, idx_addrK 4 bmin (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hdi, h10, idx_addrK 4 bmin (by omega), ← cellAddr, nc_low32n hsz]
    exact .done _ ⟨by simp [nc_ofInt8, hfc], ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Or.inl ⟨hbe, rfl, ⟨ha.rsp, ha.df, ha.rom, bucket_store ha.mem hbn _, ha.fix⟩⟩⟩
  · simp only [hz, decide_eq_false hbe, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨by simp [nc_ofInt8, hfc], ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Or.inr ⟨hbe, rfl, ha.ncCongr rfl rfl rfl rfl⟩⟩


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t7_zero_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (j bmax : Nat) (ha : At t P s fr d) (hF : Fx P) (hj : j ≤ bmax) (hb2 : bmax ≤ P.n + 1)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 j) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 bmax)
    (hdi : d.regs.rdi.toBitVec = P.pB) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      At t P { s with bucket := upd s.bucket j 0 } fr st.data ∧ NcKeepB d st.data ∧
      st.data.regs.r8 = d.regs.r8 ∧
      ((j + 1 ≤ bmax ∧ st.pc = tA kNZero ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 (j + 1)) ∨
       (bmax < j + 1 ∧ st.pc = tA kNTally ∧ st.data.regs.rax = d.regs.r8)))
      ⟨d, tA kNZero⟩ := by
  have hnl := hF.nlt
  have hjn : j < P.n + 2 := by omega
  obtain ⟨F, hF1⟩ := bucket_load ha.mem (i := j) hjn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [hdi, hax, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hdi, hax, idx_addrK 4 j (by omega), ← cellAddr]
  have hm1 := bucket_store ha.mem hjn 0
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (j + 1) := by
    simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hax]; exact nc_succ j
  clear_value w; subst hw
  have hj1 : j + 1 < 2 ^ 63 := by omega
  have hbx : bmax < 2 ^ 63 := by omega
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i w st
  have hle : ((st.sf != st.of) || st.zf) = decide (((j + 1 : Nat) : Int) ≤ bmax) := by
    have := cond_le64 (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 bmax)
    rw [toInt_ofNat64 hj1, toInt_ofNat64 hbx] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, w, h11, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hj1, toInt_ofNat64 hbx]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases hic : ((j + 1 : Nat) : Int) ≤ bmax
  · simp only [hle, decide_eq_true hic, ↓reduceIte]
    have hic' : j + 1 ≤ bmax := by omega
    exact .done _ ⟨⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩, rfl, Or.inl ⟨hic', rfl, rfl⟩⟩
  · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    have hic' : bmax < j + 1 := by omega
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩, rfl, Or.inr ⟨hic', rfl, rfl⟩⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem t7_tally_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (i k cell2 : Nat) (ha : At t P s fr d) (hF : Fx P) (hi : i ≤ cell2) (hc2 : cell2 < P.n)
    (hk : s.count i = (k : Int)) (hkn : k ≤ P.n + 1) (hbk : 0 ≤ s.bucket k ∧ s.bucket k ≤ P.n)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h14 : d.regs.r14.toBitVec = P.pcnt) (hdi : d.regs.rdi.toBitVec = P.pB) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      At t P { s with bucket := upd s.bucket k (s.bucket k + 1) } fr st.data ∧ NcKeepB d st.data ∧
      st.data.regs.r8 = d.regs.r8 ∧
      ((i + 1 ≤ cell2 ∧ st.pc = tA kNTally ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1)) ∨
       (cell2 < i + 1 ∧ st.pc = tA kNGroups)))
      ⟨d, tA kNTally⟩ := by
  have hnl := hF.nlt
  have hin : i < P.n := by omega
  have hkn2 : k < P.n + 2 := by omega
  have hb2 : s.bucket k < 2147483647 := by
    have h1 := hbk.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hkI : I32 (s.count i) := by
    rw [hk]
    have h2 : ((k : Nat) : Int) < ((2147483648 : Nat) : Int) := Int.ofNat_lt.mpr (by omega)
    constructor <;> omega
  obtain ⟨F, hF1⟩ := count_load ha.mem hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [h14, hax, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.count i) hkI]
  simp only [hk, BitVec.ofInt_natCast]
  obtain ⟨F2, hF2⟩ := bucket_load ha.mem (i := k) hkn2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [hdi, idx_addrK 4 k (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [hdi, idx_addrK 4 k (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hdi, idx_addrK 4 k (by omega), ← cellAddr, nc_inc32 _ hbk.1 hb2]
  have hm1 := bucket_store ha.mem (i := k) hkn2 (s.bucket k + 1)
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (i + 1) := by
    simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hax]; exact nc_succ i
  clear_value w; subst hw
  have hi1 : i + 1 < 2 ^ 63 := by omega
  have hcx : cell2 < 2 ^ 63 := by omega
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i w st
  have hle : ((st.sf != st.of) || st.zf) = decide (((i + 1 : Nat) : Int) ≤ cell2) := by
    have := cond_le64 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 cell2)
    rw [toInt_ofNat64 hi1, toInt_ofNat64 hcx] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, w, h9, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hi1, toInt_ofNat64 hcx]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases hic : ((i + 1 : Nat) : Int) ≤ cell2
  · simp only [hle, decide_eq_true hic, ↓reduceIte]
    have hic' : i + 1 ≤ cell2 := by omega
    exact .done _ ⟨⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩, rfl, Or.inl ⟨hic', rfl, rfl⟩⟩
  · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    have hic' : cell2 < i + 1 := by omega
    exact .done _ ⟨⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩, rfl, Or.inr ⟨hic', rfl⟩⟩

end Track3.Refine
