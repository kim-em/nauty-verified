import Track4.Fn.Refine.NontrivCopy
import Track4.Fn.Refine.TrivialSplit
import Track4.Fn.Refine.TrivialRom
import Track4.Fn.Refine.Step1

/-!
# The nontrivial pass: the cell's end `L4083bf`

`if (!ISELEMENT(active, cell1)) { ADDELEMENT(active, cell1); DELELEMENT(active, maxpos); }`
(HexGraphIso's `nontrivialFix`), then `cell1 = cell2` (`L40841b`).
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList ptr)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet)

section Rom
variable [WellFormedLayout refineProg]
use_load_rom

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rcx,8), %rcx` at `0x4083de`. -/
theorem nt_rom436 (t : MachineData) {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom)
    (habs : Absent bitTbl 512 s.dmem) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rcx := ⟨bitAt j⟩ } }, refineProg.toExecutable.addrOf 437⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 436⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    tsimp
    rw [hrcx, tr_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    tsimp
    rw [hrcx, tr_bit_addr hj, hrom]
    exact hbit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitsU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rdx,8), %rdx` at `0x40840a`. -/
theorem nt_rom447 (t : MachineData) {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom)
    (habs : Absent bitTbl 512 s.dmem) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdx := ⟨bitAt j⟩ } }, refineProg.toExecutable.addrOf 448⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 447⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    tsimp
    rw [hrdx, tr_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    tsimp
    rw [hrdx, tr_bit_addr hj, hrom]
    exact hbit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitsU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end Rom

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L40841b`: `cell1 = cell2`. -/
theorem nt_f452 (P : RP) (V : BV) (e : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 e)
    (hk : ∀ s1 : MachineData,
      (s1.dmem =⋆ Body P { V with fr := setF V.fr .s18 (BitVec.ofNat 32 e).toInt }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [] s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 453⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 451⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  simp only [nt_u32, hr14] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with fr := setF V.fr .s18 (BitVec.ofNat 32 e).toInt }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_fst hm habs .s18 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 0
  tactic =>
  exact hk'.out _ hm1 habs1 rfl rfl (by regk)


set_option maxHeartbeats 4000000 in
/-- `L4083bf` to `L4083eb`: `ISELEMENT(active, cell1)`; to `L40841b` when it is. -/
theorem nt_f426 (t : MachineData) (P : RP) (V : BV) (A : VSet P.n) (c1 : Nat) (s : MachineData)
    (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M)
    (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom) (hc1 : c1 < P.n)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1) (hact : SetRep V.aw P.M A)
    (hk1 : A.mem c1 = true → ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom →
      s1.df = s.df → RegK [.rax, .rcx, .rdx, .rdi] s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 451⟩)
    (hk2 : A.mem c1 = false → ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom →
      s1.df = s.df → RegK [.rax, .rcx, .rdx, .rdi] s s1 →
      s1.regs.rax.toBitVec = V.aw (c1 / 64) ||| bitAt (c1 % 64) →
      s1.regs.rdx.toBitVec = cellAddr 8 P.pact (c1 / 64) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 440⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 426⟩ := by
  have hk1' := Wrap.mk hk1
  have hk2' := Wrap.mk hk2
  clear hk1 hk2
  have hq : c1 / 64 < P.M := by omega
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  obtain ⟨F2, h2⟩ := tr_pact_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h18]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; exact (tr_rsp256 _).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 4
  tactic =>
  refine tr_ckpt fun s1 hs1 => ?_
  have hc31 : c1 < 2 ^ 31 := by omega
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (c1 / 64) := by
    subst hs1
    tsimp
    rw [sar6_ofNat32 hc31, signExtend_ofNat32 (by omega)]
  have hrdx : s1.regs.rdx.toBitVec = cellAddr 8 P.pact (c1 / 64) := by
    subst hs1
    tsimp
    rw [sar6_ofNat32 hc31, signExtend_ofNat32 (by omega), idx_addrK 8 (c1 / 64) (by omega),
      cellAddr, tr_ptr]
  have hrcx : s1.regs.rcx.toBitVec = BitVec.ofNat 64 (c1 % 64) := by
    subst hs1
    tsimp
    rw [show (63#32) = BitVec.ofNat 32 63 from rfl, and63_ofNat32, tr_sw64 (by omega)]
  obtain ⟨e2, e3, e4, hrg1⟩ : s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = s.dmem ∧
      RegK [.rax, .rcx, .rdx, .rdi] s s1 := by
    subst hs1; exact ⟨rfl, rfl, rfl, by regk⟩
  clear hs1
  have hm1 : s1.dmem =⋆ Body P V := by rw [e4]; exact hm
  obtain ⟨F3, h3⟩ := aw_load hm1 hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; rw [hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt]
  refine nt_rom436 t _ (c1 % 64) (Nat.mod_lt _ (by decide)) hbit (by rw [e3]; exact hrom)
    (by rw [e4]; exact habs) hrcx ?_
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = V.aw (c1 / 64) &&& bitAt (c1 % 64) := by
    simp (config := { zetaDelta := true }) only
    tsimp
  clear_value vt
  subst hvt
  have hmem : A.mem c1 = (V.aw (c1 / 64)).getMsbD (c1 % 64) := (hact.2 c1 (by omega)).symm
  sym => kstep 1; tactic =>
  simp only [Iso.and_bitAt (Nat.mod_lt _ (by decide))]
  cases hb : (V.aw (c1 / 64)).getMsbD (c1 % 64)
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i vo _
    have hvo : vo = V.aw (c1 / 64) ||| bitAt (c1 % 64) := by
      simp (config := { zetaDelta := true }) only
      tsimp
    clear_value vo
    subst hvo
    exact hk2'.out (by rw [hmem, hb]) _ e4 e3 e2 (RegK.trans hrg1 (by regk)) rfl hrdx
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hk1'.out (by rw [hmem, hb]) _ e4 e3 e2 (RegK.trans hrg1 (by regk))


theorem nt_aw_insert {M n : Nat} {aw : Nat → BitVec 64} {A : VSet n} (h : SetRep aw M A) {v : Nat}
    (hv : v < n) :
    SetRep (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) M (A.insert v) := by
  have e : (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) =
      (fun w => if w = v / 64 then aw w ||| bitAt (v % 64) else aw w) :=
    funext fun w => by by_cases hw : w = v / 64 <;> simp [hw]
  rw [e]; exact NautyVerified.Spec.setRep_insert h hv

set_option maxHeartbeats 4000000 in
/-- `L4083ee`: `ADDELEMENT(active, cell1)` stored, then `DELELEMENT(active, maxpos)`. -/
theorem nt_f440 (t : MachineData) (P : RP) (V : BV) (A : VSet P.n) (c1 mp : Nat) (s : MachineData)
    (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M)
    (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom) (hc1 : c1 < P.n)
    (hmp : mp < P.n) (h98 : BitVec.ofInt 32 (V.fr .s98) = BitVec.ofNat 32 mp)
    (hact : SetRep V.aw P.M A)
    (hrax : s.regs.rax.toBitVec = V.aw (c1 / 64) ||| bitAt (c1 % 64))
    (hrdx : s.regs.rdx.toBitVec = cellAddr 8 P.pact (c1 / 64))
    (hk : ∀ (s1 : MachineData) (aw : Nat → BitVec 64), (s1.dmem =⋆ Body P { V with aw := aw }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.rax, .rcx, .rdx] s s1 →
      SetRep aw P.M ((A.insert c1).erase mp) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 451⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 440⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have hq : c1 / 64 < P.M := by omega
  have hqm : mp / 64 < P.M := by omega
  obtain ⟨F98, hF98⟩ := fr_load hm .s98
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF98 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h98]
  obtain ⟨F3, h3⟩ := aw_load hm hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; rw [hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with aw := ntIns V.aw c1 }) ∧ Absent bitTbl 512 dm1 := by
    rw [← hdm]
    refine sp_aw_st hm habs hq _ ?_ _ _ ?_
    · (try tsimp); exact hrdx
    · (try tsimp); rw [hrax]
  clear hdm
  have hact1 : SetRep (ntIns V.aw c1) P.M (A.insert c1) := nt_aw_insert hact hc1
  obtain ⟨F2, h2⟩ := tr_pact_load hm1
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; exact (tr_rsp256 _).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  intro af
  intro ofl
  refine tr_ckpt fun s2 hs2 => ?_
  have hc31 : mp < 2 ^ 31 := by omega
  have hrax2 : s2.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (mp / 64) := by
    subst hs2
    tsimp
    rw [sar6_ofNat32 hc31]
  have hrdx2 : s2.regs.rdx.toBitVec = BitVec.ofNat 64 (mp % 64) := by
    subst hs2
    tsimp
    rw [show (63#32) = BitVec.ofNat 32 63 from rfl, and63_ofNat32, tr_sw64 (by omega)]
  have hrcx2 : s2.regs.rcx.toBitVec = P.pact := by
    subst hs2; tsimp; exact tr_ptr _
  obtain ⟨e2, e3, e4, hrg2⟩ : s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = dm1 ∧
      RegK [.rax, .rcx, .rdx] s s2 := by
    subst hs2; exact ⟨rfl, rfl, rfl, by regk⟩
  clear hs2
  refine nt_rom447 t s2 (mp % 64) (Nat.mod_lt _ (by decide)) hbit (by rw [e3]; exact hrom)
    (by rw [e4]; exact habs1) hrdx2 ?_
  sym =>
  kstep 2
  tactic =>
  refine tr_ckpt fun s3 hs3 => ?_
  have hrax3 : s3.regs.rax.toBitVec = BitVec.ofNat 64 (mp / 64) := by
    subst hs3
    tsimp
    rw [hrax2, signExtend_ofNat32 (by omega)]
  have hrdx3 : s3.regs.rdx.toBitVec = ~~~bitAt (mp % 64) := by
    subst hs3; tsimp
  have hrcx3 : s3.regs.rcx.toBitVec = P.pact := by subst hs3; exact hrcx2
  obtain ⟨e5, e6, e7, hrg3⟩ : s3.df = s.df ∧ s3.rom = s.rom ∧ s3.dmem = dm1 ∧
      RegK [.rax, .rcx, .rdx] s s3 := by
    subst hs3; exact ⟨e2, e3, e4, RegK.trans hrg2 (by regk)⟩
  clear hs3
  have hm3 : s3.dmem =⋆ Body P { V with aw := ntIns V.aw c1 } := by rw [e7]; exact hm1
  obtain ⟨F4, h4⟩ := aw_load hm3 hqm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4 ?_
    tsimp
    rw [hrcx3, hrax3, idx_addrK 8 (mp / 64) (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt]
  intro af
  simp only [MachineData.store, Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hrcx3, hrax3, idx_addrK 8 (mp / 64) (by omega),
    show P.pact + BitVec.ofNat 64 (8 * (mp / 64)) = cellAddr 8 P.pact (mp / 64) from rfl,
    Mem.loadInt_sep _ _ Width.W64.bytes _ _ h4 (Int.toBytes_length _ _) (by decide)]
  simp only [Kraken.Effects.All]
  rw [hrdx3, BitVec.and_comm]
  have habs3 : Absent bitTbl 512 s3.dmem := by rw [e7]; exact habs1
  obtain ⟨hm4, habs4⟩ := sp_aw_st hm3 habs3 hqm _ rfl
    (~~~bitAt (mp % 64) &&& ntIns V.aw c1 (mp / 64)) _ rfl
  exact hk'.out _ _ hm4 habs4 e6 e5 (fun r hr => hrg3 r hr) (sp_setRep_erase hact1 _ rfl)


/-- **The cell's end** `L4083bf` to `L408420`: HexGraphIso's `nontrivialFix`, then `cell1 = cell2`. -/
theorem nt_fix (t : MachineData) (P : RP) (V : BV) (A : VSet P.n) (c1 e mp : Nat) (s : MachineData)
    (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M)
    (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom) (hc1 : c1 < P.n)
    (hmp : mp < P.n) (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1)
    (h98 : BitVec.ofInt 32 (V.fr .s98) = BitVec.ofNat 32 mp)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 e) (hact : SetRep V.aw P.M A)
    (hk : ∀ (s1 : MachineData) (aw : Nat → BitVec 64),
      (s1.dmem =⋆ Body P { V with aw := aw, fr := setF V.fr .s18 (BitVec.ofNat 32 e).toInt }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.rax, .rcx, .rdx, .rdi] s s1 →
      SetRep aw P.M (if A.mem c1 then A else (A.insert c1).erase mp) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 453⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 426⟩ := by
  refine nt_f426 t P V A c1 s Q hm habs hrsp hnlt hnM hbit hrom hc1 h18 hact ?_ ?_
  · intro hin s1 hd1 hro1 hdf1 hrg1
    refine nt_f452 P V e s1 Q (by rw [hd1]; exact hm) (by rw [hd1]; exact habs)
      (rk_bv hrg1 .rsp (by simp) hrsp)
      (by rw [show s1.regs.r14.toBitVec = s.regs.r14.toBitVec from hrg1 .r14 (by simp)]; exact hr14) ?_
    intro s2 hm2 habs2 hro2 hdf2 hrg2
    exact hk s2 V.aw hm2 habs2 (by rw [hro2, hro1]) (by rw [hdf2, hdf1])
      (RegK.trans hrg1 (RegK.mono hrg2 (by cpk))) (by rw [if_pos hin]; exact hact)
  · intro hnin s1 hd1 hro1 hdf1 hrg1 hrax1 hrdx1
    refine nt_f440 t P V A c1 mp s1 Q (by rw [hd1]; exact hm) (by rw [hd1]; exact habs)
      (rk_bv hrg1 .rsp (by simp) hrsp) hnlt hnM hbit (by rw [hro1]; exact hrom) hc1 hmp h98 hact
      hrax1 hrdx1 ?_
    intro s2 aw hm2 habs2 hro2 hdf2 hrg2 hsr
    have hrg12 : RegK [.rax, .rcx, .rdx, .rdi] s s2 := RegK.trans hrg1 (RegK.mono hrg2 (by cpk))
    refine nt_f452 P { V with aw := aw } e s2 Q hm2 habs2 (rk_bv hrg12 .rsp (by simp) hrsp)
      (by rw [show s2.regs.r14.toBitVec = s.regs.r14.toBitVec from hrg12 .r14 (by simp)]; exact hr14) ?_
    intro s3 hm3 habs3 hro3 hdf3 hrg3
    exact hk s3 aw hm3 habs3 (by rw [hro3, hro2, hro1]) (by rw [hdf3, hdf2, hdf1])
      (RegK.trans hrg12 (RegK.mono hrg3 (by cpk))) (by rw [if_neg (by simp [hnin])]; exact hsr)

end

end Track4.Fn.RefineP
