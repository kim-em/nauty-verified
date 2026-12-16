import Track4.Fn.T3Refine.B4Base

/-!
# DQ-B4 (`t3_rb4`): the copy of the group loop

`t3_rb4`'s `.Lb4_groups` .. `.Lb4_grouped` (directives 30 .. 77 of `t3rb4Prog`) is `t3_rb2`'s
`.Lb2_groups` .. `.Lb2_grouped` (23 .. 70; B2Grp.lean) except at the head: `cmpl %r11d, %r10d`
(the low halves; `r11 = bmax + 2^32 bmin`) instead of `cmpq %r11, %r10`. This file is B2Grp.lean
with `bA k` -> `b4A (k + 7)`, `b2_grp_*` -> `b4_grp_*`, and the head and loop lemmas over `GrpM4`
(GrpM with `r11`'s value a parameter `R` whose low half is `bmax`).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

variable [WellFormedLayout t3rb4Prog]

set_option maxHeartbeats 4000000 in
/-- **`.Ln_groups`** (385): `S_MAXCELL = -1`, on to `.Ln_grp` (387). -/
theorem b4_groups (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.regs = d.regs →
      (d'.dmem =⋆ Body P S (setF fr .maxcell (-1))) →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 31⟩) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 30⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .maxcell) ?_
    tsimp; exact slot_eq hrsp .maxcell rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P S (setF fr .maxcell (-1)) := by
    rw [← hdm]; tsimp
    exact fr_store' hm hrsp .maxcell (k := 120) rfl _
  clear hdm
  refine hk'.out _ ?_ ?_ ?_ hm2
  · rfl
  · rfl
  · rfl

/-- `GrpM` with `r11 = R` (`R`'s low half is `bmax`; its high half holds `bmin`). -/
structure GrpM4 (P : TP) (s0 : St) (cell1 cell2 bmax : Nat) (R : BitVec 64) (i : Nat) (sc : Scan)
    (fr : SF → Int) (d : MachineData) : Prop where
  mem : d.dmem =⋆ Body P (scS s0 sc) fr
  rsp : d.regs.rsp.toBitVec = P.r - 184#64
  lc : fr .lc = (sc.longcode : Int)
  hint : fr .hint = sc.hint
  maxpos : fr .maxpos = sc.maxpos
  maxcell : fr .maxcell = sc.maxcell
  cell1 : fr .cell1 = (cell1 : Int)
  pnc : fr .pnc = P.pnc.toInt
  ptn : fr .ptn = P.pp.toInt
  lev : fr .lev = (P.level : Int)
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 sc.c1.toNat
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2
  r10 : d.regs.r10.toBitVec = BitVec.ofNat 64 i
  r11 : d.regs.r11.toBitVec = R
  rdi : d.regs.rdi.toBitVec = P.pB

set_option maxHeartbeats 4000000 in
/-- `.Ln_grp` (head): `i > bmax` exits; `bucket[i] = 0` skips to the next `i`. -/
theorem b4_grp_head (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i bmax b : Nat)
    (R : BitVec 64) (Q : MachineState → Prop) (hR : R.setWidth 32 = BitVec.ofNat 32 bmax)
    (hm : d.dmem =⋆ Body P s fr) (hnlt : P.n < 1073741824) (hbmax : bmax ≤ P.n + 1)
    (hb : i ≤ bmax → s.bucket i = (b : Int)) (hbl : b < 2147483648)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 i) (hr11 : d.regs.r11.toBitVec = R)
    (hrdi : d.regs.rdi.toBitVec = P.pB) (hi : i ≤ bmax + 1)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
      RegK [.rax, .r10] d d' →
      (bmax < i → d'.regs.r10.toBitVec = BitVec.ofNat 64 i →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 77⟩) ∧
      (i ≤ bmax → b = 0 → d'.regs.r10.toBitVec = BitVec.ofNat 64 (i + 1) →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 31⟩) ∧
      (i ≤ bmax → b ≠ 0 → d'.regs.r10.toBitVec = BitVec.ofNat 64 i →
        d'.regs.rax.toBitVec = BitVec.ofNat 64 b →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 37⟩)) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 31⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  refine gen_status (q := t3rb4Prog) _ _ fun st hst => ?_
  have hc : (!st.zf && (st.sf == st.of)) = decide (bmax < i) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr10, hr11]
    have e : (BitVec.ofNat 64 i).setWidth 32 = BitVec.ofNat 32 i := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [e, hR, cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hc]
  by_cases h : bmax < i
  · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
    refine (hk'.out _ ?_ ?_ ?_ ?_).1 h hr10
    · rfl
    · rfl
    · rfl
    · regk
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    obtain ⟨Fb, hFb⟩ := bucket_load hm (show i < P.n + 2 by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFb ?_
      tsimp
      rw [hrdi, hr10, idx_addrK 4 i (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      ofInt_ofBytes_toBytes 32 4 rfl, hb (by omega)]
    sym =>
    kstep 1
    tactic =>
    refine gen_status (q := t3rb4Prog) _ _ fun st2 hst2 => ?_
    have hz : st2.zf = decide (b = 0) := by
      rw [← hst2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      exact z32_nat hbl
    clear hst2
    sym =>
    kstep 1
    tactic =>
    simp only [hz]
    by_cases hb0 : b = 0
    · simp only [hb0, decide_true, ↓reduceIte, Kraken.Effects.All]
      sym =>
      kstep 2
      tactic =>
      rename_i v10 st10
      have hv : v10 = BitVec.ofNat 64 (i + 1) := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, hr10]
        exact inc64 i (by omega)
      clear_value v10 st10
      subst hv
      refine (hk'.out _ ?_ ?_ ?_ ?_).2.1 (by omega) hb0 rfl
      · rfl
      · rfl
      · rfl
      · regk
    · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
      refine (hk'.out _ ?_ ?_ ?_ ?_).2.2 (by omega) hb0 hr10 (zx32_nat hbl)
      · rfl
      · rfl
      · rfl
      · regk

set_option maxHeartbeats 4000000 in
theorem b4_grp_mash (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i c1 b lc : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hnlt : P.n < 1073741824) (hi : i ≤ P.n + 1) (hc1 : c1 < P.n) (hbl : b ≤ P.n)
    (hlc : fr .lc = (lc : Int)) (hlc2 : lc < 2147483648)
    (hmc : -1 ≤ fr .maxcell ∧ fr .maxcell < 1073741824)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 i) (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 b) (hrdi : d.regs.rdi.toBitVec = P.pB)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rcx, .rdx] d d' →
      (d'.dmem =⋆ Body P { s with bucket := upd s.bucket i (c1 : Int) } (grpFr fr lc i c1 b)) →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 48⟩) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 37⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨Fb, hFb⟩ := bucket_load hm (show i < P.n + 2 by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp
    rw [hrdi, hr10, idx_addrK 4 i (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P { s with bucket := upd s.bucket i (c1 : Int) } fr := by
    rw [← hdm]
    tsimp
    rw [hrdi, hr10, hr8, idx_addrK 4 i (by omega), setWidth32_ofNat, toInt_ofNat32 (by omega)]
    exact bucket_store hm (show i < P.n + 2 by omega) _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .lc) ?_
    tsimp; exact slot_eq hrsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hlc]
  sym =>
  kstep 3
  tactic =>
  rename_i x1 _ x2 _ x3 _
  have hv : BitVec.setWidth 64 x3 = BitVec.ofNat 64 (mash lc (i + c1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr10, hr8]
    rw [lea1 i c1 (by omega)]
    exact mash_bv lc (i + c1) (by omega) (by omega)
  clear_value x1 x2 x3
  rw [hv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .lc) ?_
    tsimp; exact slot_eq hrsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hml : mash lc (i + c1) < 32768 := by
    simp only [mash]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P { s with bucket := upd s.bucket i (c1 : Int) }
      (setF fr .lc (mash lc (i + c1) : Nat)) := by
    rw [← hdm]; tsimp; rw [toInt_ofNat64 (x := mash lc (i + c1)) (by omega)]; exact fr_store' hm1 hrsp .lc (k := 8) rfl _
  clear hdm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm2 .maxcell) ?_
    tsimp; exact slot_eq hrsp .maxcell rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl]
  rw [Track4.NautyState.setF_ne _ _ (show SF.maxcell ≠ SF.lc by decide)]
  refine gen_status (q := t3rb4Prog) _ _ fun st hst => ?_
  have hc : ((st.sf != st.of) || st.zf) = decide ((b : Int) ≤ fr .maxcell) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [hrax]
    rw [cond_le64, toInt_ofNat64 (x := b) (by omega), toInt_ofInt64 (by omega) (by omega)]
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hc]
  by_cases hle : (b : Int) ≤ fr .maxcell
  · simp only [hle, decide_true, ↓reduceIte, Kraken.Effects.All]
    have e : grpFr fr lc i c1 b = setF fr .lc (mash lc (i + c1) : Nat) := by
      simp only [grpFr]; rw [if_neg (by omega)]
    refine hk'.out _ ?_ ?_ ?_ (e ▸ hm2)
    · rfl
    · rfl
    · regk
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm2 .maxcell) ?_
      tsimp; exact slot_eq hrsp .maxcell rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hdm : Mem.storeInt _ _ _ _ = dm3
    have hm3 : dm3 =⋆ Body P { s with bucket := upd s.bucket i (c1 : Int) }
        (setF (setF fr .lc (mash lc (i + c1) : Nat)) .maxcell b) := by
      rw [← hdm]; tsimp; rw [hrax, toInt_ofNat64 (x := b) (by omega)]
      exact fr_store' hm2 hrsp .maxcell (k := 120) rfl _
    clear hdm
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm3 .maxpos) ?_
      tsimp; exact slot_eq hrsp .maxpos rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hdm : Mem.storeInt _ _ _ _ = dm4
    have hm4 : dm4 =⋆ Body P { s with bucket := upd s.bucket i (c1 : Int) }
        (grpFr fr lc i c1 b) := by
      rw [← hdm]; tsimp; rw [hr8, toInt_ofNat64 (x := c1) (by omega)]
      simp only [grpFr]; rw [if_pos (Int.not_le.mp hle)]
      exact fr_store' hm3 hrsp .maxpos (k := 24) rfl _
    clear hdm
    refine hk'.out _ ?_ ?_ ?_ hm4
    · rfl
    · rfl
    · regk

set_option maxHeartbeats 4000000 in
/-- `orq %rdx, (%rsi)` (`ADDELEMENT(active, c1)`), the `hint`, `++*numcells`. -/
theorem b4_grp_or (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (c1 b : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M) (hc1 : c1 < P.n) (hpnc : fr .pnc = P.pnc.toInt)
    (hnc : 0 ≤ s.numcells ∧ s.numcells + 1 < 2147483648) (hbl : b ≤ P.n)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 b)
    (hrsi : d.regs.rsi.toBitVec = cellAddr 8 P.pact (c1 / 64))
    (hrdx : d.regs.rdx.toBitVec = bit c1)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rcx, .rdx, .rsi] d d' →
      (d'.dmem =⋆ Body P { s with active := addElt s.active c1, numcells := s.numcells + 1 }
          (if b = 1 then setF fr .hint c1 else fr)) →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 65⟩) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 58⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have hw : c1 / 64 < P.M := by omega
  obtain ⟨Fa, hFa⟩ := active_load hm hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFa ?_
    tsimp; rw [hrsi]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine at_eq hFa ?_
    tsimp; rw [hrsi]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  tsimp
  rw [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hrdx, hrsi]
  have hm1 := active_store hm hw (s.active (c1 / 64) ||| bit c1)
  generalize Mem.storeInt d.dmem (cellAddr 8 P.pact (c1 / 64)) 8
    (s.active (c1 / 64) ||| bit c1).toInt = dm1 at hm1 ⊢
  sym =>
  kstep 1
  tactic =>
  refine gen_status (q := t3rb4Prog) _ _ fun st hst => ?_
  have hz : st.zf = decide (b = 1) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    exact sub_beq64 (x := b) (y := 1) (by omega) (by omega)
  clear hst
  -- the tail: `++*numcells`, from frame `fr1`
  have tail : ∀ (fr1 : SF → Int) (d1 : MachineData), fr1 .pnc = P.pnc.toInt →
      (d1.dmem =⋆ Body P { s with active := addElt s.active c1 } fr1) →
      d1.regs.rsp = d.regs.rsp → d1.rom = d.rom → d1.df = d.df → RegK [.rcx, .rdx, .rsi] d d1 →
      fr1 = (if b = 1 then setF fr .hint c1 else fr) →
      Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d1, b4A 62⟩ := by
    intro fr1 d1 hp1 hm1' hsp1 hro1 hdf1 hreg1 hfr1
    have hrsp1 : d1.regs.rsp.toBitVec = P.r - 184#64 := by rw [hsp1]; exact hrsp
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm1' .pnc) ?_
      tsimp; exact slot_eq0 hrsp1
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      ofInt_ofBytes_toBytes 64 8 rfl, hp1, BitVec.ofInt_toInt]
    have hn1 := nc_load hm1'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hn1 ?_
      tsimp
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    case h_mem => tactic =>
      refine at_eq hn1 ?_
      tsimp
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hdm : Mem.storeInt _ _ _ _ = dm2
    have hm2 : dm2 =⋆ Body P { s with active := addElt s.active c1, numcells := s.numcells + 1 }
        fr1 := by
      rw [← hdm]; tsimp
      rw [ofInt_ofBytes_toBytes 32 4 rfl, inc32 (by omega) hnc.2]
      exact nc_store hm1' _
    clear hdm
    sym =>
    kstep 0
    tactic =>
    subst hfr1
    refine hk'.out _ ?_ ?_ ?_ hm2
    · exact hro1
    · exact hdf1
    · intro r hr
      have := hreg1 r hr
      cases r <;> first | exact this | (exfalso; exact hr (by simp))
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases h1 : b = 1
  · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm1 .hint) ?_
      tsimp; exact slot_eq hrsp .hint rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hdm : Mem.storeInt _ _ _ _ = dm2
    have hm2 : dm2 =⋆ Body P { s with active := addElt s.active c1 } (setF fr .hint c1) := by
      rw [← hdm]; tsimp; rw [hr8, toInt_ofNat64 (x := c1) (by omega)]
      exact fr_store' hm1 hrsp .hint (k := 16) rfl _
    clear hdm
    refine tail _ _ (by rw [Track4.NautyState.setF_ne _ _ (by decide)]; exact hpnc) hm2 rfl rfl rfl
      (by regk) (by rw [if_pos h1])
  · simp only [h1, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
    exact tail _ _ hpnc hm1 rfl rfl rfl (by regk) (by rw [if_neg h1])

set_option maxHeartbeats 4000000 in
theorem b4_grp_act (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (c1 cell1 b : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M) (hc1 : c1 < P.n) (hcell1 : cell1 < P.n)
    (hcl : fr .cell1 = (cell1 : Int)) (hpnc : fr .pnc = P.pnc.toInt)
    (hnc : 0 ≤ s.numcells ∧ (c1 ≠ cell1 → s.numcells + 1 < 2147483648)) (hbl : b ≤ P.n)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 b)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rcx, .rdx, .rsi] d d' →
      (c1 = cell1 → d'.dmem = d.dmem →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 65⟩) ∧
      (c1 ≠ cell1 →
        (d'.dmem =⋆ Body P { s with active := addElt s.active c1, numcells := s.numcells + 1 }
          (if b = 1 then setF fr .hint c1 else fr)) →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 65⟩)) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 48⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .cell1) ?_
    tsimp; exact slot_eq hrsp .cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hcl]
  refine gen_status (q := t3rb4Prog) _ _ fun st hst => ?_
  have hz : st.zf = decide (c1 = cell1) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [hr8, BitVec.ofInt_natCast]
    exact sub_beq64 (by omega) (by omega)
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases he : c1 = cell1
  · simp only [he, decide_true, ↓reduceIte, Kraken.Effects.All]
    refine (hk'.out _ ?_ ?_ ?_).1 he rfl
    · rfl
    · rfl
    · regk
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    obtain ⟨Fa, hFa⟩ := act_arg_load hm
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFa ?_
      tsimp; rw [hrsp, act_slot]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      ofInt_ofBytes_toBytes 64 8 rfl]
    sym =>
    kstep 2
    tactic =>
    try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
    try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro af
    sym =>
    kstep 4
    tactic =>
    rename_i cnt
    have hc : cnt = c1 % 64 := by
      simp only [cnt, hr8, Nat.shiftRight_zero, BitVec.toNat_ofNat]
      rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    clear_value cnt; subst hc
    have hax : (BitVec.ofNat 64 c1).ushiftRight 6 = BitVec.ofNat 64 (c1 / 64) := ushr6 _ (by omega)
    simp only [hr8, Track4.Fn.ofNat_toNat_bv, BitVec.ofInt_natCast, hax]
    have hsi : ∀ x : BitVec 64, x = cellAddr 8 P.pact (c1 / 64) → x = cellAddr 8 P.pact (c1 / 64) :=
      fun _ h => h
    have key : ∀ q : MachineData, q.dmem = d.dmem → q.rom = d.rom → q.df = d.df →
        RegK [.rcx, .rdx, .rsi] d q →
        q.regs.rsi.toBitVec = cellAddr 8 P.pact (c1 / 64) → q.regs.rdx.toBitVec = bit c1 →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨q, b4A 58⟩ := by
      intro q hqm hqr hqd hqk hqs hqx
      have h8 : q.regs.r8.toBitVec = BitVec.ofNat 64 c1 := by
        have := hqk .r8 (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr8
      have hax' : q.regs.rax.toBitVec = BitVec.ofNat 64 b := by
        have := hqk .rax (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrax
      have hsp : q.regs.rsp.toBitVec = P.r - 184#64 := by
        have := hqk .rsp (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrsp
      refine b4_grp_or P s fr q c1 b Q (hqm ▸ hm) hsp hnlt hnM hc1 hpnc ⟨hnc.1, hnc.2 he⟩ hbl h8 hax' hqs hqx ?_
      intro d' h1 h2 h3 h4
      exact (hk'.out d' (h1.trans hqr) (h2.trans hqd) (hqk.trans h3)).2 he h4
    have hrsi' : BitVec.setWidth 64 (BitVec.ofInt 64 P.pact.toInt +
        BitVec.ofInt 64 ((BitVec.ofNat 64 (c1 / 64)).toInt * ((8 : Nat) : Int)) +
        BitVec.ofInt 64 (Int64.toInt 0)) = cellAddr 8 P.pact (c1 / 64) := by
      rw [BitVec.ofInt_toInt]; tsimp
      exact addr_8 _ _ (by omega)
    split
    · rename_i hz
      simp only [beq_iff_eq] at hz
      refine key _ rfl rfl rfl (by regk) hrsi' ?_
      show _ = (1#64 <<< 63) >>> (c1 % 64)
      rw [hz]; rfl
    simp only [Kraken.Effects.All]; intro af2
    split
    · split
      · exact key _ rfl rfl rfl (by regk) hrsi' rfl
      · simp only [Kraken.Effects.All]; intro of
        exact key _ rfl rfl rfl (by regk) hrsi' rfl
    · exfalso; omega

set_option maxHeartbeats 4000000 in
/-- `.Ln_g2` to the head: `c2 = c1 + bucket[i]`; `ptn[c2 - 1] = level` if `c2 ≤ cell2`;
`c1 = c2`, `++i`. -/
theorem b4_grp_end (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i c1 b cell2 : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hnlt : P.n < 1073741824) (hc1 : c1 + b ≤ P.n) (hb1 : 1 ≤ b) (hc2 : cell2 < P.n)
    (hi : i ≤ P.n + 1) (hlv : P.level < 2147483648) (hptn : fr .ptn = P.pp.toInt) (hlev : fr .lev = (P.level : Int))
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 b)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 i)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rcx, .rdx, .rsi, .r8, .r10] d d' →
      d'.regs.r8.toBitVec = BitVec.ofNat 64 (c1 + b) →
      d'.regs.r10.toBitVec = BitVec.ofNat 64 (i + 1) →
      (d'.dmem =⋆ Body P (if c1 + b ≤ cell2 then { s with ptn := upd s.ptn (c1 + b - 1) P.level }
          else s) fr) →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 31⟩) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 65⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  tsimp
  simp only [hr8, hrax, lea1', ← BitVec.ofNat_add]
  sym =>
  kstep 1
  tactic =>
  refine gen_status (q := t3rb4Prog) _ _ fun st hst => ?_
  have hc : (!st.zf && (st.sf == st.of)) = decide (cell2 < c1 + b) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      hr9]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; omega
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hc]
  -- the end: `c1 = c2`, `++i`, back to the head
  have tail : ∀ (s1 : St) (d1 : MachineData), (d1.dmem =⋆ Body P s1 fr) →
      d1.rom = d.rom → d1.df = d.df → RegK [.rcx, .rdx, .rsi] d d1 →
      d1.regs.rdx.toBitVec = BitVec.ofNat 64 (c1 + b) →
      s1 = (if c1 + b ≤ cell2 then { s with ptn := upd s.ptn (c1 + b - 1) P.level } else s) →
      Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d1, b4A 72⟩ := by
    intro s1 d1 hm1 hro hdf hreg hdx hs1
    have h10 : d1.regs.r10.toBitVec = BitVec.ofNat 64 i := by
      have := hreg .r10 (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr10
    sym =>
    kstep 3
    tactic =>
    rename_i v10 _
    have hv : v10 = BitVec.ofNat 64 (i + 1) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, h10]
      exact inc64 i (by omega)
    clear_value v10
    subst hv hs1
    refine hk'.out _ hro hdf ?_ hdx rfl hm1
    exact RegK.trans (hreg.mono (by simp)) (by regk)
  by_cases hg : cell2 < c1 + b
  · simp only [hg, decide_true, ↓reduceIte, Kraken.Effects.All]
    exact tail s _ hm rfl rfl (by regk) rfl (by rw [ite_eq_right (by omega)])
  · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm .ptn) ?_
      tsimp; exact slot_eq hrsp .ptn rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      ofInt_ofBytes_toBytes 64 8 rfl, hptn, BitVec.ofInt_toInt]
    have hl4 := low4 (fr_load hm .lev)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hl4 ?_
      tsimp; exact slot_eq hrsp .lev rfl
    case h_len => exact low4_len _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, low4_val, hlev]
    obtain ⟨Fp, hFp⟩ := ptn_load hm (show c1 + b - 1 < P.n by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFp ?_
      tsimp; rw [addr_m4 _ _ (by omega) (by omega)]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hdm : Mem.storeInt _ _ _ _ = dm1
    have hm1 : dm1 =⋆ Body P { s with ptn := upd s.ptn (c1 + b - 1) P.level } fr := by
      rw [← hdm]; tsimp
      rw [addr_m4 _ _ (by omega) (by omega), BitVec.setWidth_setWidth_of_le _ (by omega),
        BitVec.setWidth_eq, toInt_ofInt32 (Int.le_trans (by decide) (Int.natCast_nonneg _)) (Int.ofNat_lt.mpr hlv)]
      exact ptn_store hm (show c1 + b - 1 < P.n by omega) _
    clear hdm
    exact tail _ _ hm1 rfl rfl (by regk) rfl (by rw [ite_eq_left (by omega)])

set_option maxHeartbeats 4000000 in
/-- A nonempty group: from 393 to the head 387. -/
theorem b4_grp_body (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (i c1 b lc cell1 cell2 : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M) (hlv : P.level < 2147483648)
    (hi : i ≤ P.n + 1) (hcb : c1 + b ≤ cell2 + 1) (hb1 : 1 ≤ b) (hc2 : cell2 < P.n)
    (hcell1 : cell1 < P.n)
    (hlc : fr .lc = (lc : Int)) (hlc2 : lc < 2147483648)
    (hmc : -1 ≤ fr .maxcell ∧ fr .maxcell < 1073741824)
    (hcl : fr .cell1 = (cell1 : Int)) (hpnc : fr .pnc = P.pnc.toInt)
    (hptn : fr .ptn = P.pp.toInt) (hlev : fr .lev = (P.level : Int))
    (hnc : 0 ≤ S.numcells ∧ (c1 ≠ cell1 → S.numcells + 1 < 2147483648))
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c1) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 i) (hrdi : d.regs.rdi.toBitVec = P.pB)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 b)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rcx, .rdx, .rsi, .r8, .r10] d d' →
      d'.regs.r8.toBitVec = BitVec.ofNat 64 (c1 + b) →
      d'.regs.r10.toBitVec = BitVec.ofNat 64 (i + 1) →
      (d'.dmem =⋆ Body P (grpS P S i c1 b cell1 cell2) (grpFr' fr lc i c1 b cell1)) →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 31⟩) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 37⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  refine b4_grp_mash P S fr d i c1 b lc Q hm hrsp hnlt hi (by omega) (by omega) hlc hlc2 hmc
    hr10 hr8 hrax hrdi ?_
  intro d1 hro1 hdf1 hreg1 hm1
  have g1 : ∀ {r : Reg64}, r ∉ [Reg64.rcx, .rdx] → d1.regs.get64 r = d.regs.get64 r :=
    fun h => hreg1 _ h
  have hrsp1 : d1.regs.rsp.toBitVec = P.r - 184#64 := by
    have := g1 (r := .rsp) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrsp
  have h8 : d1.regs.r8.toBitVec = BitVec.ofNat 64 c1 := by
    have := g1 (r := .r8) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr8
  have hax : d1.regs.rax.toBitVec = BitVec.ofNat 64 b := by
    have := g1 (r := .rax) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrax
  have h9 : d1.regs.r9.toBitVec = BitVec.ofNat 64 cell2 := by
    have := g1 (r := .r9) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr9
  have h10 : d1.regs.r10.toBitVec = BitVec.ofNat 64 i := by
    have := g1 (r := .r10) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr10
  have hF : ∀ f : SF, f ≠ .lc → f ≠ .maxcell → f ≠ .maxpos → grpFr fr lc i c1 b f = fr f := by
    intro f h1 h2 h3
    simp only [grpFr]
    split <;> simp [setF, h1, h2, h3]
  have hb1' := hF .cell1 (by decide) (by decide) (by decide)
  have hp1 := hF .pnc (by decide) (by decide) (by decide)
  have hq1 := hF .ptn (by decide) (by decide) (by decide)
  have hv1 := hF .lev (by decide) (by decide) (by decide)
  -- the tail from `.Ln_g2`
  have tail : ∀ (S2 : St) (fr2 : SF → Int) (d2 : MachineData), (d2.dmem =⋆ Body P S2 fr2) →
      d2.rom = d.rom → d2.df = d.df → RegK [.rcx, .rdx, .rsi] d d2 →
      fr2 .ptn = P.pp.toInt → fr2 .lev = (P.level : Int) →
      S2 = grpS0 S i c1 cell1 →
      fr2 = grpFr' fr lc i c1 b cell1 →
      Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d2, b4A 65⟩ := by
    intro S2 fr2 d2 hm2 hro2 hdf2 hreg2 hq2 hv2 hS2 hfr2
    have g2 : ∀ {r : Reg64}, r ∉ [Reg64.rcx, .rdx, .rsi] → d2.regs.get64 r = d.regs.get64 r :=
      fun h => hreg2 _ h
    have hrsp2 : d2.regs.rsp.toBitVec = P.r - 184#64 := by
      have := g2 (r := .rsp) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrsp
    have h8' : d2.regs.r8.toBitVec = BitVec.ofNat 64 c1 := by
      have := g2 (r := .r8) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr8
    have hax' : d2.regs.rax.toBitVec = BitVec.ofNat 64 b := by
      have := g2 (r := .rax) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrax
    have h9' : d2.regs.r9.toBitVec = BitVec.ofNat 64 cell2 := by
      have := g2 (r := .r9) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr9
    have h10' : d2.regs.r10.toBitVec = BitVec.ofNat 64 i := by
      have := g2 (r := .r10) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr10
    refine b4_grp_end P S2 fr2 d2 i c1 b cell2 Q hm2 hrsp2 hnlt (by omega) hb1 hc2 hi hlv hq2 hv2
      h8' hax' h9' h10' ?_
    intro d3 hro3 hdf3 hreg3 h83 h103 hm3
    refine hk'.out d3 (hro3.trans hro2) (hdf3.trans hdf2) (RegK.trans (hreg2.mono (by simp)) hreg3)
      h83 h103 ?_
    subst hS2 hfr2
    exact hm3
  refine b4_grp_act P _ _ d1 c1 cell1 b Q hm1 hrsp1 hnlt hnM (by omega) hcell1
    (by rw [hb1']; exact hcl) (by rw [hp1]; exact hpnc) hnc (by omega) h8 hax ?_
  intro d2 hro2 hdf2 hreg2
  have hreg : RegK [.rcx, .rdx, .rsi] d d2 := RegK.trans (hreg1.mono (by simp)) hreg2
  refine ⟨fun he hm2 => ?_, fun he hm2 => ?_⟩
  · refine tail _ _ d2 (hm2 ▸ hm1) (hro2.trans hro1) (hdf2.trans hdf1) hreg (hq1.trans hptn) (hv1.trans hlev) ?_ ?_
    · simp only [grpS0, he, ite_true]
    · simp only [grpFr', he, ne_eq, not_true_eq_false, false_and, ite_false]
  · refine tail _ _ d2 hm2 (hro2.trans hro1) (hdf2.trans hdf1) hreg ?_ ?_ ?_ ?_
    · split <;> simp [setF, hq1, hptn]
    · split <;> simp [setF, hv1, hlev]
    · simp only [grpS0, he, ite_false]
    · simp only [grpFr']
      by_cases h1 : b = 1
      · simp [he, h1]
      · simp [he, h1]

set_option maxHeartbeats 4000000 in
/-- **The group scan loop** from its head (387) at index `i` to `.Ln_grouped` (433). -/
theorem b4_grp_loop (P : TP) (s0 : St) (cnt : Nat → Int) (cell1 cell2 bmin bmax : Nat)
    (R : BitVec 64) (Q : MachineState → Prop) (hR : R.setWidth 32 = BitVec.ofNat 32 bmax)
    (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M) (hlv : P.level < 2147483648)
    (hc12 : cell1 ≤ cell2) (hc2 : cell2 < P.n) (hbmax : bmax ≤ P.n + 1) :
    ∀ k i (sc : Scan) (fr : SF → Int) (d : MachineData), bmax + 1 - i = k → bmin ≤ i →
      i ≤ bmax + 1 → GrpM4 P s0 cell1 cell2 bmax R i sc fr d →
      ScanInv P.n P.level cnt cell1 cell2 bmin bmax i sc → 0 ≤ sc.numcells →
      (scan P.level cell1 cell2 k i sc).numcells < 2147483648 →
      (∀ (fr' : SF → Int) (d' : MachineData),
        GrpM4 P s0 cell1 cell2 bmax R (bmax + 1) (scan P.level cell1 cell2 k i sc) fr' d' →
        FrK grpSl fr fr' → RegK grpRegs d d' → d'.rom = d.rom → d'.df = d.df →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 77⟩) →
      Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 31⟩
  | 0, i, sc, fr, d, hk0, hlo, hi, hM, hI, hn0, hnF, hk => by
    have hi' : i = bmax + 1 := by omega
    subst hi'
    refine b4_grp_head P (scS s0 sc) fr d (bmax + 1) bmax 0 R Q hR hM.mem hnlt hbmax
      (fun h => absurd h (by omega)) (by omega) hM.r10 hM.r11 hM.rdi (by omega) ?_
    intro d' hro hdf hdm hreg
    refine ⟨fun _ h10 => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    refine hk fr d' ⟨hdm ▸ hM.mem, hreg.v .rsp (by simp) hM.rsp, hM.lc, hM.hint, hM.maxpos,
      hM.maxcell, hM.cell1, hM.pnc, hM.ptn, hM.lev, hreg.v .r8 (by simp) hM.r8,
      hreg.v .r9 (by simp) hM.r9, h10, hreg.v .r11 (by simp) hM.r11, hreg.v .rdi (by simp) hM.rdi⟩
      (FrK.refl _ _) (hreg.mono (by simp)) hro hdf
  | k + 1, i, sc, fr, d, hk0, hlo, hi, hM, hI, hn0, hnF, hk => by
    have hib : i ≤ bmax := by omega
    obtain ⟨hbN, hNle, hpos⟩ := hI.visit hib
    have hc1lo := hI.c1_lo
    have hsum := hI.c1_sum
    have hG := G_step (cnt := cnt) (cell1 := cell1) (cell2 := cell2) i
    generalize hNd : N cnt cell1 cell2 i = b at hbN hNle hpos hG
    obtain ⟨c1, hc1⟩ : ∃ c1 : Nat, sc.c1 = (c1 : Int) := ⟨sc.c1.toNat, by omega⟩
    have hIs := hI.step hlo hib
    have hnF' : (scan P.level cell1 cell2 k (i + 1) (scanStep P.level cell1 cell2 i sc)).numcells
        < 2147483648 := hnF
    refine b4_grp_head P (scS s0 sc) fr d i bmax b R Q hR hM.mem hnlt hbmax (fun _ => hbN)
      (by omega) hM.r10 hM.r11 hM.rdi (by omega) ?_
    intro d1 hro1 hdf1 hdm1 hreg1
    refine ⟨fun h => absurd h (by omega), fun _ hb0 h10 => ?_, fun _ hb0 h10 hax => ?_⟩
    · -- an empty group
      have e : scanStep P.level cell1 cell2 i sc = sc := by
        simp [scanStep, hbN, hb0]
      rw [e] at hIs hnF'
      refine b4_grp_loop P s0 cnt cell1 cell2 bmin bmax R Q hR hnlt hnM hlv hc12 hc2 hbmax k (i + 1) sc fr
        d1 (by omega) (by omega) (by omega) ⟨hdm1 ▸ hM.mem, hreg1.v .rsp (by simp) hM.rsp, hM.lc,
          hM.hint, hM.maxpos, hM.maxcell, hM.cell1, hM.pnc, hM.ptn, hM.lev,
          hreg1.v .r8 (by simp) hM.r8, hreg1.v .r9 (by simp) hM.r9, h10,
          hreg1.v .r11 (by simp) hM.r11, hreg1.v .rdi (by simp) hM.rdi⟩ hIs hn0 hnF' ?_
      intro fr' d' hM' hfr hreg hro hdf
      have e2 : scan P.level cell1 cell2 (k + 1) i sc = scan P.level cell1 cell2 k (i + 1) sc := by
        show scan P.level cell1 cell2 k (i + 1) (scanStep P.level cell1 cell2 i sc) = _
        rw [e]
      rw [e2] at hk
      exact hk fr' d' hM' hfr (RegK.trans (hreg1.mono (by simp)) hreg) (hro.trans hro1)
        (hdf.trans hdf1)
    · -- a nonempty group
      obtain ⟨hp1, hp2⟩ := hpos (by omega)
      have hmc0 : -1 ≤ sc.maxcell ∧ sc.maxcell < 1073741824 := by
        rcases hI.max with ⟨-, h⟩ | ⟨h1, h2, -⟩ <;> omega
      have hstep := scanStep_nat P.level cell1 cell2 i c1 b sc hc1 hbN hb0
      have hncs := scan_nc P.level cell1 cell2 k (i + 1) (scanStep P.level cell1 cell2 i sc)
      rw [hstep] at hncs hnF'
      have hnc : 0 ≤ (scS s0 sc).numcells ∧ (c1 ≠ cell1 → (scS s0 sc).numcells + 1 < 2147483648) := by
        refine ⟨hn0, fun hne => ?_⟩
        dsimp only at hncs
        simp only [hne, ite_false] at hncs hnF'
        show sc.numcells + 1 < 2147483648
        omega
      have h8 : d1.regs.r8.toBitVec = BitVec.ofNat 64 c1 := by
        have := hreg1.v .r8 (by simp) hM.r8; rw [hc1, Int.toNat_natCast] at this; exact this
      refine b4_grp_body P (scS s0 sc) fr d1 i c1 b sc.longcode cell1 cell2 Q (hdm1 ▸ hM.mem)
        (hreg1.v .rsp (by simp) hM.rsp) hnlt hnM hlv (by omega) (by omega) (by omega) hc2 (by omega)
        hM.lc (by have := hI.code; omega) (by rw [hM.maxcell]; exact hmc0) hM.cell1 hM.pnc hM.ptn
        hM.lev hnc h8 (hreg1.v .r9 (by simp) hM.r9) h10 (hreg1.v .rdi (by simp) hM.rdi) hax ?_
      intro d2 hro2 hdf2 hreg2 h82 h102 hm2
      have hIs' := hIs
      rw [hstep] at hIs'
      have hfk := grpFr'_k fr sc.longcode i c1 b cell1
      have hmem : d2.dmem =⋆ Body P (scS s0 (scanStep P.level cell1 cell2 i sc))
          (grpFr' fr sc.longcode i c1 b cell1) := by
        rw [body_eq (s := grpS P (scS s0 sc) i c1 b cell1 cell2)] <;>
          first | exact hm2 | (rw [hstep]; by_cases h1 : c1 + b ≤ cell2 <;>
            simp only [scS, grpS, grpS0, h1, ite_true, ite_false])
      have hmcF : fr .maxcell = sc.maxcell := hM.maxcell
      refine b4_grp_loop P s0 cnt cell1 cell2 bmin bmax R Q hR hnlt hnM hlv hc12 hc2 hbmax k (i + 1)
        (scanStep P.level cell1 cell2 i sc) (grpFr' fr sc.longcode i c1 b cell1) d2 (by omega)
        (by omega) (by omega) ⟨hmem, hreg2.v .rsp (by simp) (hreg1.v .rsp (by simp) hM.rsp),
          ?_, ?_, ?_, ?_, (hfk .cell1 (by simp)).trans hM.cell1, (hfk .pnc (by simp)).trans hM.pnc,
          (hfk .ptn (by simp)).trans hM.ptn, (hfk .lev (by simp)).trans hM.lev, ?_,
          hreg2.v .r9 (by simp) (hreg1.v .r9 (by simp) hM.r9), h102,
          hreg2.v .r11 (by simp) (hreg1.v .r11 (by simp) hM.r11),
          hreg2.v .rdi (by simp) (hreg1.v .rdi (by simp) hM.rdi)⟩ hIs ?_ hnF ?_
      · rw [hstep]; simp only [grpFr', grpFr]; repeat' split
        all_goals simp [setF]
      · rw [hstep]; simp only [grpFr', grpFr]
        by_cases h1 : c1 ≠ cell1 ∧ b = 1
        · simp [h1, setF]
        · simp only [h1, ite_false]; split <;> simp [setF, hM.hint]
      · rw [hstep]; simp only [grpFr', grpFr]
        by_cases h1 : (b : Int) > fr .maxcell
        · have h1' : (b : Int) > sc.maxcell := hmcF ▸ h1
          simp only [h1, h1', ite_true]; split <;> simp [setF]
        · have h1' : ¬ (b : Int) > sc.maxcell := hmcF ▸ h1
          simp only [h1, h1', ite_false]; split <;> simp [setF, hM.maxpos]
      · rw [hstep]; simp only [grpFr', grpFr]
        by_cases h1 : (b : Int) > fr .maxcell
        · have h1' : (b : Int) > sc.maxcell := hmcF ▸ h1
          simp only [h1, h1', ite_true]; split <;> simp [setF]
        · have h1' : ¬ (b : Int) > sc.maxcell := hmcF ▸ h1
          simp only [h1, h1', ite_false]; split <;> simp [setF, hmcF]
      · rw [hstep, Int.toNat_natCast]; exact h82
      · exact Int.le_trans hn0 (scanStep_nc _ _ _ _ _)
      · intro fr' d' hM' hfr hreg hro hdf
        exact hk fr' d' hM' (hfk.trans hfr)
          (RegK.trans (hreg1.mono (by simp)) (RegK.trans (hreg2.mono (by simp)) hreg))
          (hro.trans (hro2.trans hro1)) (hdf.trans (hdf2.trans hdf1))

end Track3.Refine.Nc
