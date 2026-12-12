import Track4.Fn.Refine.NontrivScan

/-!
# The nontrivial pass: the window scan, the new cell's bookkeeping

`L408252`: unless the group starts at `cell1`, `ADDELEMENT(active, a)`, `hint = a` for a
singleton group (`cmove`), `++*numcells`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)
open NautyVerified.Spec (bitAt)

/-- `active` with `a` added. -/
def ntIns (aw : Nat → BitVec 64) (a : Nat) : Nat → BitVec 64 :=
  fun w => if w = a / 64 then aw (a / 64) ||| bitAt (a % 64) else aw w

section
variable [WellFormedLayout refineProg]
use_load_rom

set_option maxHeartbeats 1000000 in
theorem nt_rom331 (t : MachineData) {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom)
    (habs : Absent bitTbl 512 s.dmem) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rbx := ⟨bitAt j⟩ } }, refineProg.toExecutable.addrOf 332⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 331⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    tsimp
    rw [hrbx, tr_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    tsimp
    rw [hrbx, tr_bit_addr hj, hrom]
    exact hbit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitsU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
theorem nt_sB (t : MachineData) (P : RP) (V : BV) (a c1 m h k : Nat) (s : MachineData)
    (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom)
    (ha : a < P.n) (haM : a / 64 < P.M) (hc1 : c1 < P.n) (hmn : m ≤ P.n) (hh : h < P.n)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1)
    (hnc : V.nc = (k : Int)) (hk2 : k + 1 < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 a)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 h)
    (hr10 : s.regs.r10.toBitVec = P.pnc) (hr11 : s.regs.r11.toBitVec = P.pact)
    (hk0 : a = c1 → ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [] s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 336⟩)
    (hk1 : a ≠ c1 → ∀ s1 : MachineData,
      (s1.dmem =⋆ Body P { V with aw := ntIns V.aw a, nc := ((k + 1 : Nat) : Int) }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.rdi, .rbx, .r13] s s1 →
      s1.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (if m = 1 then a else h) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 336⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 323⟩ := by
  have hk0' := Wrap.mk hk0
  have hk1' := Wrap.mk hk1
  clear hk0 hk1
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status (q := refineProg) _ _ fun st hst => ?_
  have hz : st.zf = decide (a = c1) := by
    rw [← hst]
    simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h18, nt_u32, hrax]
    rw [nt_sub_zero32 (by omega) (by omega)]
    simp only [decide_eq_decide]; exact eq_comm
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases hac : a = c1
  · simp only [hac, decide_true, ↓reduceIte, Kraken.Effects.All]
    exact hk0'.out hac _ rfl rfl rfl (by regk)
  simp only [hac, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  refine tr_ckpt fun s1 hs1 => ?_
  have hra : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 a := by rw [nt_u32, hrax]
  have hrdi : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (a / 64) := by
    subst hs1
    tsimp
    rw [hrax, sar6_ofNat32 (by omega), signExtend_ofNat32' (by omega)]
  have hrbx : s1.regs.rbx.toBitVec = BitVec.ofNat 64 (a % 64) := by
    subst hs1
    tsimp
    rw [hrax, show (63#32) = BitVec.ofNat 32 63 from rfl, and63_ofNat32, tr_sw64 (by omega)]
  have e1 : s1.dmem = s.dmem ∧ s1.rom = s.rom ∧ s1.df = s.df ∧ RegK [.rdi, .rbx] s s1 := by
    subst hs1; exact ⟨rfl, rfl, rfl, by regk⟩
  clear hs1
  obtain ⟨ed, er, edf, eg⟩ := e1
  refine nt_rom331 t s1 (a % 64) (Nat.mod_lt _ (by decide)) hbit (by rw [er, hrom])
    (by rw [ed]; exact habs) hrbx ?_
  have hm1 : s1.dmem =⋆ Body P V := by rw [ed]; exact hm
  obtain ⟨F3, h3⟩ := aw_load hm1 haM
  have hr111 : s1.regs.r11.toBitVec = P.pact := by
    rw [show s1.regs.r11.toBitVec = s.regs.r11.toBitVec from eg .r11 (by simp)]; exact hr11
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp
    rw [hr111, hrdi, idx_addrK 8 (a / 64) (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt]
  intro af
  simp only [MachineData.store, Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hr111, hrdi, idx_addrK 8 (a / 64) (by omega),
    show P.pact + BitVec.ofNat 64 (8 * (a / 64)) = cellAddr 8 P.pact (a / 64) from rfl,
    Mem.loadInt_sep _ _ Width.W64.bytes _ _ h3 (Int.toBytes_length _ _) (by decide)]
  simp only
  have hm2 := aw_store hm1 haM (V.aw (a / 64) ||| bitAt (a % 64))
  have hab2 := (show Absent bitTbl 512 s1.dmem by rw [ed]; exact habs).store h3
    (Int.toBytes_length _ _) (V.aw (a / 64) ||| bitAt (a % 64)).toInt
  generalize Mem.storeInt s1.dmem (cellAddr 8 P.pact (a / 64)) Width.W64.bytes
    (V.aw (a / 64) ||| bitAt (a % 64)).toInt = dm2 at hm2 hab2 ⊢
  simp only [Kraken.Effects.All]
  have hdx1 : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m := by
    rw [show s1.regs.rdx.toBitVec = s.regs.rdx.toBitVec from eg .rdx (by simp)]; exact hrdx
  have hax1 : s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 a := by
    rw [show s1.regs.rax.toBitVec = s.regs.rax.toBitVec from eg .rax (by simp)]; exact hrax
  have h131 : s1.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 h := by
    rw [show s1.regs.r13.toBitVec = s.regs.r13.toBitVec from eg .r13 (by simp)]; exact hr13
  sym =>
  kstep 2
  tactic =>
  rename_i stt vc
  have hvc : vc = if m = 1 then BitVec.ofNat 32 a else BitVec.ofNat 32 h := by
    simp (config := { zetaDelta := true }) only []
    tsimp
    rw [hdx1, hax1, h131, cond_z32]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · have h' : BitVec.ofNat 32 m ≠ 1#32 := by
        intro h'
        apply hm1
        bv_omega
      simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte, hm1]
  clear_value vc stt
  subst hvc
  have hr101 : s1.regs.r10.toBitVec = P.pnc := by
    rw [show s1.regs.r10.toBitVec = s.regs.r10.toBitVec from eg .r10 (by simp)]; exact hr10
  have hnc2 := nc_load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hnc2 ?_
    tsimp; rw [hr101]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hnc, BitVec.ofInt_natCast]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hnc2 ?_
    (try tsimp); rw [hr101]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm3
  rw [BitVec.add_comm 1#32, ← BitVec.ofNat_add, toInt_ofNat32 hk2, hr101,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero] at hdm
  have hm3 : dm3 =⋆ Body P { V with aw := ntIns V.aw a, nc := ((k + 1 : Nat) : Int) } := by
    rw [← hdm]; exact nc_store hm2 _
  have hab3 : Absent bitTbl 512 dm3 := by
    rw [← hdm]; exact hab2.store hnc2 (Int.toBytes_length _ _) _
  clear hdm
  sym =>
  kstep 0
  tactic =>
  refine hk1'.out hac _ hm3 hab3 (by rw [er]) (by rw [edf]) ?_ ?_
  · exact RegK.trans (RegK.mono eg (by intro r hr; simp at hr ⊢; rcases hr with rfl | rfl <;> simp))
      (by regk)
  · split <;> simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq]

end

end Track4.Fn.RefineP
