import Track4.Fn.Refine.TrivialRom

/-!
# The trivial pass: the swap loop `L408550`

The two-pointer partition of `lab[cell1..cell2]` by adjacency to the splitter `v0`: HexGraphIso's
`splitCellLoop`. `TrW`: at the loop's head with the pointers `c1 ≤ c2`; `TrX`: at its exit
`L40859f`, `c1 = c2 + 1`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt splitCellLoop)

/-- At the swap loop's head `L408550`. -/
structure TrW (t : MachineData) (P : RP) (v0 : Nat) (V0 : BV) (gRow : VSet P.n)
    (cell1 cell2 : Nat) (RS : Array Nat × Int × Int) (L : Nat → Int) (lab : Array Nat)
    (c1 c2 : Nat) (s : MachineData) : Prop where
  m : TrM t P v0 { V0 with lab := L } s
  hL : ∀ i < P.n, L i = (lab[i]! : Int)
  size : lab.size = P.n
  small : ∀ j < P.n, lab[j]! < P.n
  lo : cell1 ≤ c1
  le : c1 ≤ c2
  hi : c2 ≤ cell2
  hn : cell2 < P.n
  fuel : ∃ F, c2 + 1 - c1 < F ∧ RS = splitCellLoop gRow F lab (c1 : Int) (c2 : Int)
  r11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 cell1
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 c1
  rcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 c2
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 c1

/-- At the swap loop's exit `L40859f`. -/
structure TrX (t : MachineData) (P : RP) (v0 : Nat) (V0 : BV)
    (cell1 cell2 : Nat) (RS : Array Nat × Int × Int) (L : Nat → Int) (lab : Array Nat)
    (c1 : Nat) (c2 : Int) (s : MachineData) : Prop where
  m : TrM t P v0 { V0 with lab := L } s
  hL : ∀ i < P.n, L i = (lab[i]! : Int)
  size : lab.size = P.n
  small : ∀ j < P.n, lab[j]! < P.n
  rs : RS = (lab, (c1 : Int), c2)
  eq : (c1 : Int) = c2 + 1
  lo : cell1 ≤ c1
  hi : c2 ≤ cell2
  hn : cell2 < P.n
  r11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 cell1
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 c1
  rcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 c2

theorem TrW.congr {t : MachineData} {P : RP} {v0 : Nat} {V0 : BV} {gRow : VSet P.n}
    {cell1 cell2 : Nat} {RS : Array Nat × Int × Int} {L : Nat → Int} {lab : Array Nat}
    {c1 c2 : Nat} {s s' : MachineData} (h : TrW t P v0 V0 gRow cell1 cell2 RS L lab c1 c2 s)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.df = s.df) (h3 : s'.rom = s.rom)
    (h4 : s'.dmem = s.dmem) (h14 : s'.regs.r14 = s.regs.r14) (h13 : s'.regs.r13 = s.regs.r13)
    (h10 : s'.regs.r10 = s.regs.r10) (hbp : s'.regs.rbp = s.regs.rbp)
    (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx)
    (h11 : s'.regs.r11 = s.regs.r11) (h8 : s'.regs.r8 = s.regs.r8)
    (hsi : s'.regs.rsi = s.regs.rsi) (hcx : s'.regs.rcx = s.regs.rcx)
    (h12 : s'.regs.r12 = s.regs.r12) : TrW t P v0 V0 gRow cell1 cell2 RS L lab c1 c2 s' :=
  { h with
    m := h.m.congr h1 h2 h3 h4 h14 h13 h10 hbp h15 hbx
    r11 := by rw [h11]; exact h.r11
    r8 := by rw [h8]; exact h.r8
    rsi := by rw [hsi]; exact h.rsi
    rcx := by rw [hcx]; exact h.rcx
    r12 := by rw [h12]; exact h.r12 }

theorem TrM.store {t : MachineData} {P : RP} {v0 : Nat} {V V' : BV} {s s' : MachineData}
    (h : TrM t P v0 V s) (hfr : V'.fr = V.fr) (hmem : s'.dmem =⋆ Body P V')
    (habs : Absent bitTbl 512 s'.dmem)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.df = s.df) (h3 : s'.rom = s.rom)
    (h14 : s'.regs.r14 = s.regs.r14) (h13 : s'.regs.r13 = s.regs.r13)
    (h10 : s'.regs.r10 = s.regs.r10) (hbp : s'.regs.rbp = s.regs.rbp)
    (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx) : TrM t P v0 V' s' :=
  ⟨⟨⟨by rw [h1]; exact h.at_.mach.rsp, by rw [h2]; exact h.at_.mach.df,
      by rw [h3]; exact h.at_.mach.rom, habs⟩, hfr ▸ h.at_.fr, hmem⟩,
    hfr ▸ h.s08, by rw [h14]; exact h.r14, by rw [h13]; exact h.r13,
    by rw [h10]; exact h.r10, by rw [hbp]; exact h.rbp, by rw [h15]; exact h.r15,
    by rw [hbx]; exact h.rbx⟩

theorem tr_toInt_dec {c : Nat} (hc : c < 2 ^ 31) :
    (BitVec.ofNat 32 c - 1#32).toInt = (c : Int) - 1 := by
  rcases c with _ | c
  · decide
  · rw [ofNat32_sub_one _ (by omega), toInt_ofNat32 (by omega)]; push_cast; omega

theorem tr_ofInt_dec {c : Nat} : BitVec.ofInt 32 ((c : Int) - 1) = BitVec.ofNat 32 c - 1#32 := by
  rw [show (c : Int) - 1 = (c : Int) + (-1) by omega, BitVec.ofInt_add, BitVec.ofInt_natCast,
    BitVec.sub_eq_add_neg]
  rfl

theorem tr_row_mem {P : RP} {v0 : Nat} {gRow : VSet P.n}
    (hrow : SetRep (fun w => P.gw (P.M * v0 + w)) P.M gRow) {u : Nat} (hu : u < P.n) :
    (P.gw (P.M * v0 + u / 64)).getMsbD (u % 64) = gRow.mem u :=
  hrow.2 u (by have := hrow.1; omega)

section Swap
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 1000000 in
/-- `L408550`: one step of the swap loop. -/
theorem tr_swap_step (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (hF : Fixed t P ctx)
    (v0 : Nat) (hv0 : v0 < P.n) (V0 : BV) (gRow : VSet P.n)
    (hrow : SetRep (fun w => P.gw (P.M * v0 + w)) P.M gRow)
    (cell1 cell2 : Nat) (RS : Array Nat × Int × Int) {Q : MachineState → Prop}
    (L : Nat → Int) (lab : Array Nat) (c1 c2 : Nat) (s : MachineData)
    (hW : TrW t P v0 V0 gRow cell1 cell2 RS L lab c1 c2 s)
    (hadj : THide (∀ s' : MachineData, TrW t P v0 V0 gRow cell1 cell2 RS L lab c1 c2 s' →
      s'.regs.rdi.toBitVec = cellAddr 4 P.pl c1 →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 lab[c1]! →
      gRow.mem lab[c1]! = true →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 540⟩))
    (hnon : THide (∀ s' : MachineData, TrW t P v0 V0 gRow cell1 cell2 RS L lab c1 c2 s' →
      s'.regs.rdi.toBitVec = cellAddr 4 P.pl c1 →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 lab[c1]! →
      gRow.mem lab[c1]! = false →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 546⟩)) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 528⟩ := by
  have hm := hW.m
  have hc1 : c1 < P.n := by have := hW.le; have := hW.hi; have := hW.hn; omega
  have hn := hF.nlt
  obtain ⟨Fl, hl⟩ := lab_load hm.at_.mem hc1
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq hl ?_
    tsimp
    rw [hm.r13, hW.r12, idx_addrK 4 c1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hu : lab[c1]! < P.n := hW.small c1 hc1
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 32 4 rfl, hW.hL c1 hc1, BitVec.ofInt_natCast]
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 3
  tactic =>
  rename_i _ _ v9 _ a vr _
  have hu31 : lab[c1]! < 2 ^ 31 := by omega
  have hv9 : v9 = BitVec.ofNat 32 (lab[c1]! % 64) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32]
    exact and63_ofNat32 _
  have hvr : vr = BitVec.ofNat 64 (P.M * v0 + lab[c1]! / 64) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32, sar6_ofNat32 hu31, hm.rbx,
      ofNat_toNat_u64]
    rw [signExtend_ofNat32 (by omega), ← BitVec.ofNat_add]
  clear_value vr a v9
  subst hv9 hvr
  have hwi : P.M * v0 + lab[c1]! / 64 < P.M * P.n := by
    have := hF.nM
    have : P.M * (v0 + 1) ≤ P.M * P.n := Nat.mul_le_mul_left _ hv0
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hMn : P.M * P.n ≤ 2 ^ 25 * 2 ^ 30 := Nat.mul_le_mul (by have := hF.Mlt; omega) (by omega)
  obtain ⟨Fg, hg⟩ := g_load hm.at_.mem hwi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp
    rw [hm.r14, idx_addrK 8 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt]
  have hj : lab[c1]! % 64 < 64 := Nat.mod_lt _ (by decide)
  refine tr_rom538 t _ (lab[c1]! % 64) hj hF.bit hm.at_.mach.rom hm.at_.mach.absent ?_ ?_ ?_
  · tsimp
    exact tr_sw64 (by omega)
  · intro hb fl
    refine hnon.out _ (hW.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ ?_ ?_
    · tsimp
      rw [hm.r13, hW.r12, idx_addrK 4 c1 (by omega), cellAddr]
    · tsimp
    · rw [← tr_row_mem hrow hu]
      exact hb
  · intro hb fl
    refine hadj.out _ (hW.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ ?_ ?_
    · tsimp
      rw [hm.r13, hW.r12, idx_addrK 4 c1 (by omega), cellAddr]
    · tsimp
    · rw [← tr_row_mem hrow hu]
      exact hb

set_option maxHeartbeats 1000000 in
/-- `L408576`: `lab[c1]` adjacent: `++c1`, then the loop or its exit. -/
theorem tr_swap_adj (t : MachineData) (P : RP) (hn : P.n < 1073741824)
    (v0 : Nat) (V0 : BV) (gRow : VSet P.n)
    (cell1 cell2 : Nat) (RS : Array Nat × Int × Int) {Q : MachineState → Prop}
    (L : Nat → Int) (lab : Array Nat) (c1 c2 : Nat) (s : MachineData)
    (hW : TrW t P v0 V0 gRow cell1 cell2 RS L lab c1 c2 s)
    (hmem : gRow.mem lab[c1]! = true)
    (hnext : THide (c1 + 1 ≤ c2 → ∀ s' : MachineData,
      TrW t P v0 V0 gRow cell1 cell2 RS L lab (c1 + 1) c2 s' →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 528⟩))
    (hexit : THide (∀ s' : MachineData,
      TrX t P v0 V0 cell1 cell2 RS L lab (c1 + 1) (c2 : Int) s' →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 555⟩)) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 540⟩ := by
  have hm := hW.m
  have hle := hW.le; have hhi := hW.hi; have hcn := hW.hn; have hlo := hW.lo
  obtain ⟨F, hF, hRS⟩ := hW.fuel
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [tr_split_step _ _ _ (by omega), Int.toNat_natCast, if_pos hmem] at hRS
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (c1 + 1) - BitVec.ofNat 32 c2 := by
    tsimp
    rw [hW.rcx, hW.rsi, one_add_ofNat32]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  tsimp
  simp only [hW.rsi, hW.rcx, one_add_ofNat32]
  simp only [cond_g32]
  simp only [toInt_ofNat32 (show c2 < 2 ^ 31 by omega), toInt_ofNat32 (show c1 + 1 < 2 ^ 31 by omega),
    Int.ofNat_lt]
  by_cases hlt : c2 < c1 + 1
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hc : c1 = c2 := by omega
    refine hexit.out _ ⟨hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hW.hL, hW.size, hW.small,
      ?_, by rw [hc]; push_cast; rfl, Nat.le_succ_of_le hlo, by exact_mod_cast hhi, hcn, hW.r11,
      hW.r8, ?_, ?_⟩
    · rw [hRS, tr_split_stop _ _ _ (by rw [hc]; exact Int.lt_add_one_iff.mpr (Int.le_refl _))]
      push_cast; rfl
    · tsimp; try simp only [hW.rsi, one_add_ofNat32]
    · tsimp; try rw [hW.rcx, BitVec.ofInt_natCast]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    refine hnext.out (by omega) _ ⟨hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hW.hL, hW.size,
      hW.small, by omega, by omega, hhi, hcn, ⟨F', by omega, by rw [hRS]; push_cast; rfl⟩,
      hW.r11, hW.r8, ?_, hW.rcx, ?_⟩
    · tsimp; try simp only [hW.rsi, one_add_ofNat32]
    · tsimp; try simp only [hW.rsi, one_add_ofNat32, signExtend_ofNat32 (show c1 + 1 < 2 ^ 31 by omega)]

set_option maxHeartbeats 1000000 in
/-- `L408588`: `lab[c1]` not adjacent: swap `lab[c1]` and `lab[c2]`, `--c2`, then the loop or its
exit. -/
theorem tr_swap_non (t : MachineData) (P : RP) (hn : P.n < 1073741824)
    (v0 : Nat) (V0 : BV) (gRow : VSet P.n)
    (cell1 cell2 : Nat) (RS : Array Nat × Int × Int) {Q : MachineState → Prop}
    (L : Nat → Int) (lab : Array Nat) (c1 c2 : Nat) (s : MachineData)
    (hW : TrW t P v0 V0 gRow cell1 cell2 RS L lab c1 c2 s)
    (hrdi : s.regs.rdi.toBitVec = cellAddr 4 P.pl c1)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 lab[c1]!)
    (hmem : gRow.mem lab[c1]! = false)
    (hnext : THide (c1 + 1 ≤ c2 → ∀ s' : MachineData,
      TrW t P v0 V0 gRow cell1 cell2 RS
        (upd (upd L c1 (lab[c2]! : Int)) c2 (lab[c1]! : Int))
        ((lab.set! c1 lab[c2]!).set! c2 lab[c1]!) c1 (c2 - 1) s' →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 528⟩))
    (hexit : THide (c2 = c1 → ∀ s' : MachineData,
      TrX t P v0 V0 cell1 cell2 RS
        (upd (upd L c1 (lab[c2]! : Int)) c2 (lab[c1]! : Int))
        ((lab.set! c1 lab[c2]!).set! c2 lab[c1]!) c1 ((c2 : Int) - 1) s' →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 555⟩)) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 546⟩ := by
  have hm := hW.m
  have hle := hW.le; have hhi := hW.hi; have hcn := hW.hn; have hlo := hW.lo
  have hc1 : c1 < P.n := by omega
  have hc2 : c2 < P.n := by omega
  obtain ⟨Fl, hl⟩ := lab_load hm.at_.mem hc2
  sym =>
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 c2 - 1#32 := by
    tsimp
    rw [hW.rcx]
    try rfl
  clear_value v; subst hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl ?_
    tsimp
    rw [tr_sx32 hW.rcx (by omega), idx_addrK 4 c2 (by omega), hm.r13, cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 32 4 rfl, hW.hL c2 hc2, BitVec.ofInt_natCast]
  obtain ⟨Fl1, hl1⟩ := lab_load hm.at_.mem hc1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl1 ?_
    tsimp
    rw [hrdi]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  have hl2 : lab[c2]! < 2 ^ 31 := by have := hW.small c2 hc2; omega
  have hl1' : lab[c1]! < 2 ^ 31 := by have := hW.small c1 hc1; omega
  simp only [hrdi, toInt_ofNat32 hl2]
  have hm2 := lab_store hm.at_.mem hc1 (lab[c2]! : Int)
  have hab2 := hm.at_.mach.absent.store hl1 (Int.toBytes_length _ _) (lab[c2]! : Int)
  generalize Mem.storeInt s.dmem (cellAddr 4 P.pl c1) 4 (lab[c2]! : Int) = dm2 at hm2 hab2 ⊢
  obtain ⟨Fl2, hl2'⟩ := lab_load hm2 hc2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl2' ?_
    tsimp
    rw [tr_sx32 hW.rcx (by omega), idx_addrK 4 c2 (by omega), hm.r13, cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  simp only [tr_sx32 hW.rcx (by omega), idx_addrK 4 c2 (by omega), hm.r13, hrdx,
    toInt_ofNat32 hl1']
  have hm3 := lab_store hm2 hc2 (lab[c1]! : Int)
  have hab3 := hab2.store hl2' (Int.toBytes_length _ _) (lab[c1]! : Int)
  have hm3' : Mem.storeInt dm2 (cellAddr 4 P.pl c2) 4 (lab[c1]! : Int) =⋆
      Body P { V0 with lab := upd (upd L c1 (lab[c2]! : Int)) c2 (lab[c1]! : Int) } := hm3
  rw [show P.pl + BitVec.ofNat 64 (4 * c2) = cellAddr 4 P.pl c2 from rfl]
  generalize Mem.storeInt dm2 (cellAddr 4 P.pl c2) 4 (lab[c1]! : Int) = dm3 at hm3' hab3 ⊢
  clear hm3 hm2 hl2' hl1 hl Fl Fl1 Fl2
  obtain ⟨F, hF, hRS⟩ := hW.fuel
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [tr_split_step _ _ _ (by omega), Int.toNat_natCast, Int.toNat_natCast,
    if_neg (by rw [hmem]; decide)] at hRS
  have hL' : ∀ i < P.n, upd (upd L c1 (lab[c2]! : Int)) c2 (lab[c1]! : Int) i =
      (((lab.set! c1 lab[c2]!).set! c2 lab[c1]!)[i]! : Int) :=
    tr_upd_set (by simp [hW.size]) (tr_upd_set hW.size hW.hL hc1 _) hc2 _
  have hsz' : ((lab.set! c1 lab[c2]!).set! c2 lab[c1]!).size = P.n := by simp [hW.size]
  have hsm' : ∀ j < P.n, ((lab.set! c1 lab[c2]!).set! c2 lab[c1]!)[j]! < P.n :=
    tr_small_set (tr_small_set hW.small (hW.small c2 hc2)) (hW.small c1 hc1)
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = (BitVec.ofNat 32 c2 - 1#32) - BitVec.ofNat 32 c1 := by
    tsimp
    rw [hW.rsi]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  tsimp
  simp only [hW.rsi]
  simp only [cond_ge32]
  simp only [tr_toInt_dec (show c2 < 2 ^ 31 by omega), toInt_ofNat32 (show c1 < 2 ^ 31 by omega)]
  by_cases hge : (c1 : Int) ≤ (c2 : Int) - 1
  · have hc12 : c1 + 1 ≤ c2 := by omega
    have hA1 : c1 ≤ c2 - 1 := by omega
    have hA2 : c2 - 1 ≤ cell2 := by omega
    have hA3 : c2 - 1 + 1 - c1 < F' := by omega
    have hA4 : ((c2 - 1 : Nat) : Int) = (c2 : Int) - 1 := by omega
    simp only [hge, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hnext.out hc12 _ ⟨hm.store rfl hm3' hab3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, hL', hsz', hsm',
      hlo, hA1, hA2, hcn, ⟨F', hA3, ?_⟩, hW.r11, hW.r8, hW.rsi, ?_, hW.r12⟩
    · rw [hRS, ← hA4]
    · tsimp
      try rw [ofNat32_sub_one _ (by omega)]
  · have hc12 : c2 = c1 := by omega
    have hB1 : (c1 : Int) = (c2 : Int) - 1 + 1 := by omega
    have hB2 : (c2 : Int) - 1 ≤ (cell2 : Int) := by omega
    have hB3 : (c2 : Int) - 1 < (c1 : Int) := by omega
    simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine hexit.out hc12 _ ⟨hm.store rfl hm3' hab3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, hL', hsz',
      hsm', ?_, hB1, hlo, hB2, hcn, hW.r11, hW.r8, hW.rsi, ?_⟩
    · rw [hRS, tr_split_stop _ _ _ hB3]
    · tsimp
      try rw [tr_ofInt_dec]

/-- The swap loop from its head to its exit. -/
theorem tr_swap (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (hF : Fixed t P ctx)
    (v0 : Nat) (hv0 : v0 < P.n) (V0 : BV) (gRow : VSet P.n)
    (hrow : SetRep (fun w => P.gw (P.M * v0 + w)) P.M gRow)
    (cell1 cell2 : Nat) (RS : Array Nat × Int × Int) {Q : MachineState → Prop}
    (hK : THide (∀ (L : Nat → Int) (lab : Array Nat) (c1 : Nat) (c2 : Int) (s : MachineData),
      TrX t P v0 V0 cell1 cell2 RS L lab c1 c2 s →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 555⟩)) :
    ∀ (k : Nat) (L : Nat → Int) (lab : Array Nat) (c1 c2 : Nat) (s : MachineData),
      c2 + 1 - c1 = k → TrW t P v0 V0 gRow cell1 cell2 RS L lab c1 c2 s →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 528⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro L lab c1 c2 s hk hW
  have hle := hW.le
  refine tr_swap_step t P ctx hF v0 hv0 V0 gRow hrow cell1 cell2 RS L lab c1 c2 s hW
    (.mk fun s' hW' _ _ hmem => ?_) (.mk fun s' hW' hrdi hrdx hmem => ?_)
  · refine tr_swap_adj t P hF.nlt v0 V0 gRow cell1 cell2 RS L lab c1 c2 s' hW' hmem
      (.mk fun hc s'' hW'' => ?_) (.mk fun s'' hX => hK.out _ _ _ _ _ hX)
    exact ih (c2 + 1 - (c1 + 1)) (by omega) L lab (c1 + 1) c2 s'' rfl hW''
  · refine tr_swap_non t P hF.nlt v0 V0 gRow cell1 cell2 RS L lab c1 c2 s' hW' hrdi hrdx hmem
      (.mk fun hc s'' hW'' => ?_) (.mk fun _ s'' hX => hK.out _ _ _ _ _ hX)
    exact ih (c2 - 1 + 1 - c1) (by omega) _ _ c1 (c2 - 1) s'' rfl hW''

end Swap

end Track4.Fn.RefineP
