import Track4.Fn.Refine.TrivialSwap

/-!
# The trivial pass: the split's bookkeeping `L40859f`

After the swap loop (`c1 = c2 + 1`): when the cell splits, `ptn[c2] = level`, `MASH`,
`++*numcells`, and the smaller part (`c1..cell2` or `cell1..c2`) made active, with `hint`
(HexGraphIso's `trivialSplit`).
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open Track4.RefineC (StackArgs)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

theorem tr_toInt_ofInt32 {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; unfold Int.bmod; simp only; split <;> omega

theorem tr_frok_set {t : MachineData} {P : RP} {fr : RF → Int} (h : FrOk t P fr) {f : RF}
    (hf : f = .s50 ∨ f = .s70 ∨ f = .s08) (v : Int) : FrOk t P (setF fr f v) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, m1, m2⟩ := h
  rcases hf with rfl | rfl | rfl <;>
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
  simp only [setF, reduceCtorEq, ↓reduceIte] <;> assumption

theorem tr_toInt_subN {a b : Nat} (hb : b ≤ a) (ha : a < 2147483648) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt = (a - b : Nat) := by
  have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, toInt_ofNat32 (by omega)]

theorem tr_cmov_hint {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (x : BitVec 32) :
    (if (!decide (BitVec.ofNat 32 a = BitVec.ofNat 32 b)) = true then x else BitVec.ofNat 32 a) =
      if b = a then BitVec.ofNat 32 a else x := by
  by_cases h : b = a
  · subst h; simp
  · have h' : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := by
      intro h'
      apply h
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega
    simp [h', h]

theorem tr_mash_bv {lc k : Nat} (hlc : lc < 2147483648) :
    BitVec.setWidth 32 (BitVec.ofNat 64 k + (BitVec.ofNat 64 lc ^^^ 27421#64)) &&& 32767#32 =
      BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc k) := by
  have hx : lc ^^^ 27421 < 2 ^ 31 := Nat.xor_lt_two_pow (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_xor,
    BitVec.toNat_ofNat]
  unfold Hex.GraphIso.Nauty.mash
  rw [show (32767 : Nat) % 2 ^ 32 = 2 ^ 15 - 1 from rfl, show (32767 : Nat) = 2 ^ 15 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    show (27421 : Nat) % 2 ^ 64 = 27421 from rfl, Nat.mod_eq_of_lt (show lc < 2 ^ 64 by omega),
    show (0o65435 : Nat) = 27421 from rfl]
  omega

theorem tr_ckpt {exe : Kraken.Executable Instr ConstExpr} {Q : MachineState → Prop}
    {d : MachineData} {pc : Int64} (h : ∀ s', s' = d → Eventually (step1 exe) Q ⟨s', pc⟩) :
    Eventually (step1 exe) Q ⟨d, pc⟩ := h d rfl

/-- The pointer `active` among the stack arguments (`rsp + 0x100` in the body). -/
theorem tr_pact_load {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr P.pact)).At (P.r + 8#64)) ⋆ F := by
  have h14 := body_get h 14 (by decide)
  have e : (items P V)[14]'(by simp [items]) = StackArgs P.r P.pact P.pcode P.M P.n := rfl
  rw [e, StackArgs] at h14
  refine ⟨cell 8 (P.r + 16#64) (ptr P.pcode) ⋆ StackInt (P.r + 24#64) P.M ⋆
    StackInt (P.r + 32#64) P.n ⋆ rest P V 14, ?_⟩
  have e2 : cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 24) P.M ⋆ StackInt (P.r + 32) P.n ⋆ rest P V 14 =
      cell 8 (P.r + 8#64) (ptr P.pact) ⋆ (cell 8 (P.r + 16#64) (ptr P.pcode) ⋆
        StackInt (P.r + 24#64) P.M ⋆ StackInt (P.r + 32#64) P.n ⋆ rest P V 14) := by
    ac_rfl
  rw [e2] at h14; exact h14

theorem tr_ptr (p : BitVec 64) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr p))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem tr_rsp256 (r : BitVec 64) : r - 248#64 + BitVec.ofInt 64 (Int64.toInt 256) = r + 8#64 := by
  rw [show Int64.toInt 256 = 256 from rfl, show BitVec.ofInt 64 (256 : Int) = 256#64 from rfl]
  bv_omega

/-- A frame store keeps the body and `bit[]`'s absence. -/
theorem tr_fst {m : Mem 64} {P : RP} {V : BV} (hm : m =⋆ Body P V)
    (habs : Absent bitTbl 512 m) (f : RF) {a : BitVec 64}
    (ha : a = P.r - 248#64 + BitVec.ofNat 64 f.off) {k : Nat} (hk : k = f.width) (v : Int) :
    (m.storeInt a k v =⋆ Body P { V with fr := setF V.fr f v }) ∧
      Absent bitTbl 512 (m.storeInt a k v) := by
  subst ha hk
  obtain ⟨F, hF⟩ := fr_load hm f
  exact ⟨fr_store hm f v, habs.store hF (Int.toBytes_length _ _) v⟩

theorem TrM.fstore {t : MachineData} {P : RP} {v0 : Nat} {V V' : BV} {s s' : MachineData}
    (h : TrM t P v0 V s) (hfr : FrOk t P V'.fr) (h08 : V'.fr .s08 = V.fr .s08)
    (hmem : s'.dmem =⋆ Body P V') (habs : Absent bitTbl 512 s'.dmem)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.df = s.df) (h3 : s'.rom = s.rom)
    (h14 : s'.regs.r14 = s.regs.r14) (h13 : s'.regs.r13 = s.regs.r13)
    (h10 : s'.regs.r10 = s.regs.r10) (hbp : s'.regs.rbp = s.regs.rbp)
    (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx) : TrM t P v0 V' s' :=
  ⟨⟨⟨by rw [h1]; exact h.at_.mach.rsp, by rw [h2]; exact h.at_.mach.df,
      by rw [h3]; exact h.at_.mach.rom, habs⟩, hfr, hmem⟩,
    by rw [h08]; exact h.s08, by rw [h14]; exact h.r14, by rw [h13]; exact h.r13,
    by rw [h10]; exact h.r10, by rw [hbp]; exact h.rbp, by rw [h15]; exact h.r15,
    by rw [hbx]; exact h.rbx⟩

theorem tr_aw_insert {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) {v : Nat}
    (hv : v < P.n) :
    SetRep (fun w => if w = v / 64 then V.aw (v / 64) ||| bitAt (v % 64) else V.aw w) P.M
      (st.active.insert v) := by
  have e : (fun w => if w = v / 64 then V.aw (v / 64) ||| bitAt (v % 64) else V.aw w) =
      (fun w => if w = v / 64 then V.aw w ||| bitAt (v % 64) else V.aw w) :=
    funext fun w => by by_cases hw : w = v / 64 <;> simp [hw]
  rw [e]; exact NautyVerified.Spec.setRep_insert h.act hv

section Split
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 1000000 in
/-- `L408647`: `ADDELEMENT(active, c1)`, `hint = c1` when `c1 = cell2`. -/
theorem tr_addc1 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n)
    (hF : Fixed t P ctx) (v0 : Nat) {Q : MachineState → Prop}
    (cell2 c1 : Nat) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hm : TrM t P v0 V s) (hrep : Rep P V st) (hc1 : c1 < P.n) (hcell2 : cell2 < P.n)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 c1)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2)
    (hK : THide (∀ (V' : BV) (s' : MachineData), TrM t P v0 V' s' →
      Rep P V' { st with active := st.active.insert c1,
                         hint := if c1 = cell2 then c1 else st.hint } →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 592⟩)) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 598⟩ := by
  have hat := hm.at_
  have hrsp := hat.mach.rsp
  have hn := hF.nlt
  have hq : c1 / 64 < P.M := by have := hF.nM; omega
  obtain ⟨F2, h2⟩ := tr_pact_load hat.mem
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; exact (tr_rsp256 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 2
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
  have hc31 : c1 < 2 ^ 31 := by omega
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (c1 / 64) := by
    subst hs1
    tsimp
    rw [hrsi, sar6_ofNat32 hc31, signExtend_ofNat32 (by omega)]
  have hrcx : s1.regs.rcx.toBitVec = P.pact := by
    subst hs1; tsimp; exact tr_ptr _
  have hrdx : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (c1 % 64) := by
    subst hs1
    tsimp
    rw [hrsi, show (63#32) = BitVec.ofNat 32 63 from rfl, and63_ofNat32, tr_sw64 (by omega)]
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = s.dmem ∧
      s1.regs.r14 = s.regs.r14 ∧ s1.regs.r13 = s.regs.r13 ∧ s1.regs.r10 = s.regs.r10 ∧
      s1.regs.rbp = s.regs.rbp ∧ s1.regs.r15 = s.regs.r15 ∧ s1.regs.rbx = s.regs.rbx ∧
      s1.regs.rsi = s.regs.rsi ∧ s1.regs.r8 = s.regs.r8 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  have hm1 : TrM t P v0 V s1 := hm.congr e1.1 e1.2.1 e1.2.2.1 e1.2.2.2.1 e1.2.2.2.2.1
    e1.2.2.2.2.2.1 e1.2.2.2.2.2.2.1 e1.2.2.2.2.2.2.2.1 e1.2.2.2.2.2.2.2.2.1 e1.2.2.2.2.2.2.2.2.2.1
  have hrsi1 : s1.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 c1 := by
    rw [e1.2.2.2.2.2.2.2.2.2.2.1]; exact hrsi
  have hr81 : s1.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2 := by
    rw [e1.2.2.2.2.2.2.2.2.2.2.2]; exact hr8
  clear e1 hm hrsi hr8 h2 F2 hat hrsp
  refine tr_rom605 t s1 (c1 % 64) (Nat.mod_lt _ (by decide)) hF.bit hm1.at_.mach.rom
    hm1.at_.mach.absent hrdx ?_
  obtain ⟨F3, h3⟩ := aw_load hm1.at_.mem hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp
    rw [hrcx, hrax, idx_addrK 8 (c1 / 64) (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt]
  intro af
  simp only [MachineData.store, Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hrcx, hrax, idx_addrK 8 (c1 / 64) (by omega),
    show P.pact + BitVec.ofNat 64 (8 * (c1 / 64)) = cellAddr 8 P.pact (c1 / 64) from rfl,
    Mem.loadInt_sep _ _ Width.W64.bytes _ _ h3 (Int.toBytes_length _ _) (by decide)]
  simp only
  have hm2 := aw_store hm1.at_.mem hq (V.aw (c1 / 64) ||| bitAt (c1 % 64))
  have hab2 := hm1.at_.mach.absent.store h3 (Int.toBytes_length _ _)
    (V.aw (c1 / 64) ||| bitAt (c1 % 64)).toInt
  generalize Mem.storeInt s1.dmem (cellAddr 8 P.pact (c1 / 64)) Width.W64.bytes
    (V.aw (c1 / 64) ||| bitAt (c1 % 64)).toInt = dm2 at hm2 hab2 ⊢
  simp only [Kraken.Effects.All]
  obtain ⟨F4, h4⟩ := fr_load hm2 .s70
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4 ?_
    kaddr; rw [hm1.at_.mach.rsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i vl stt vc
  have hvc : vc = if c1 = cell2 then BitVec.ofNat 32 cell2 else BitVec.ofNat 32 st.hint := by
    simp (config := { zetaDelta := true }) only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl]
    tsimp
    rw [hr81, hrsi1, cond_z32, hrep.hint]
    by_cases h : c1 = cell2
    · subst h; simp
    · have h' : BitVec.ofNat 32 cell2 ≠ BitVec.ofNat 32 c1 := by
        intro h'
        apply h
        have := congrArg BitVec.toNat h'
        simp only [BitVec.toNat_ofNat] at this
        omega
      simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte, h]
  clear_value vc
  subst hvc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4 ?_
    kaddr; rw [hm1.at_.mach.rsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  generalize hdm : Mem.storeInt dm2 _ _ _ = dm3
  have hx := hdm
  obtain ⟨hm3, hab3⟩ := tr_fst hm2 hab2 .s70 (a := s1.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 112)) (k := 4)
    (by rw [hm1.at_.mach.rsp]; rfl) rfl
    (if c1 = cell2 then BitVec.ofNat 32 cell2 else BitVec.ofNat 32 st.hint).toInt
  rw [hx] at hm3 hab3
  clear hx hdm
  sym => kstep 1; tactic =>
  refine hK.out _ _ (TrM.fstore hm1 (tr_frok_set hm1.at_.fr (.inr (.inl rfl)) _)
    (by simp only [setF, reduceCtorEq, ↓reduceIte]) hm3 hab3 rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    ⟨hrep.lab, hrep.ptn, hrep.nc, tr_aw_insert hrep hc1,
      by simp only [setF, reduceCtorEq, ↓reduceIte]; exact hrep.code, ?_,
      by simp only [setF, reduceCtorEq, ↓reduceIte]; exact hrep.maxpos⟩ hr81
  simp only [setF, ↓reduceIte, BitVec.ofInt_toInt]
  by_cases h : c1 = cell2
  · subst h; simp
  · simp [h]

set_option maxHeartbeats 1000000 in
/-- `L408605`: `cell1` not active: the smaller part decides; `ADDELEMENT(active, cell1)` and
`hint = cell1` when `c2 = cell1`, or (to `L408647`) `ADDELEMENT(active, c1)`. -/
theorem tr_addcell1 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n)
    (hF : Fixed t P ctx) (v0 : Nat) {Q : MachineState → Prop}
    (cell1 cell2 c1 k : Nat) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hm : TrM t P v0 V s) (hrep : Rep P V st) (hk1 : cell1 ≤ k) (hc12 : c1 ≤ cell2)
    (hkc : k < c1) (hcell2 : cell2 < P.n)
    (hr11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 cell1)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 c1)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hrdx : s.regs.rdx.toBitVec = cellAddr 8 P.pact (cell1 / 64))
    (hrax : s.regs.rax.toBitVec = V.aw (cell1 / 64))
    (hrdi : s.regs.rdi.toBitVec = bitAt (cell1 % 64))
    (hK1 : THide (cell2 - c1 ≤ k - cell1 → ∀ (V' : BV) (s' : MachineData), TrM t P v0 V' s' →
      Rep P V' { st with active := st.active.insert c1,
                         hint := if c1 = cell2 then c1 else st.hint } →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 592⟩))
    (hK2 : THide (¬ cell2 - c1 ≤ k - cell1 → ∀ (V' : BV) (s' : MachineData), TrM t P v0 V' s' →
      Rep P V' { st with active := st.active.insert cell1,
                         hint := if k = cell1 then cell1 else st.hint } →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 592⟩)) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 580⟩ := by
  have hn := hF.nlt
  sym =>
  kstep 5
  tactic =>
  rename_i v12 _ v9 _ _ _
  have hv12 : v12 = BitVec.ofNat 32 k - BitVec.ofNat 32 cell1 := by
    tsimp
    rw [hrcx, hr11]
  have hv9 : v9 = BitVec.ofNat 32 cell2 - BitVec.ofNat 32 c1 := by
    tsimp
    rw [hr8, hrsi]
  clear_value v12 v9
  subst hv12 hv9
  sym => kstep 1; tactic =>
  tsimp
  simp only [cond_ge32]
  simp only [tr_toInt_subN hc12 (by omega), tr_toInt_subN hk1 (by omega), Int.ofNat_le]
  by_cases hge : cell2 - c1 ≤ k - cell1
  · simp only [hge, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tr_addc1 t P ctx hF v0 cell2 c1 st V _ (hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      hrep (by omega) hcell2 hrsi hr8 (.mk fun V' s' h1 h2 h3 => hK1.out hge V' s' h1 h2 h3)
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F4, h4⟩ := fr_load hm.at_.mem .s70
    sym =>
    kstep 3
    case h_mem => tactic =>
      refine at_eq h4 ?_
      kaddr; rw [hm.at_.mach.rsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    have hq : cell1 / 64 < P.M := by have := hF.nM; omega
    obtain ⟨F3, h3⟩ := aw_load hm.at_.mem hq
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h3 ?_
      tsimp
      rw [hrdx]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    simp only [hrax, hrdi, hrdx, hr11, hrcx, cond_z32, RF.width, ofInt_ofBytes_toBytes 32 4 rfl,
      hrep.hint]
    rw [tr_cmov_hint (by omega) (by omega)]
    have hm2 := aw_store hm.at_.mem hq (V.aw (cell1 / 64) ||| bitAt (cell1 % 64))
    have hab2 := hm.at_.mach.absent.store h3 (Int.toBytes_length _ _)
      (V.aw (cell1 / 64) ||| bitAt (cell1 % 64)).toInt
    generalize Mem.storeInt s.dmem (cellAddr 8 P.pact (cell1 / 64)) 8
      (V.aw (cell1 / 64) ||| bitAt (cell1 % 64)).toInt = dm2 at hm2 hab2 ⊢
    obtain ⟨F5, h5⟩ := fr_load hm2 .s70
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h5 ?_
      kaddr; rw [hm.at_.mach.rsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    obtain ⟨hm3, hab3⟩ := tr_fst hm2 hab2 .s70
      (a := s.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 112)) (k := 4)
      (by rw [hm.at_.mach.rsp]; rfl) rfl
      (if k = cell1 then BitVec.ofNat 32 cell1 else BitVec.ofNat 32 st.hint).toInt
    generalize Mem.storeInt dm2 (s.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 112)) 4
      (if k = cell1 then BitVec.ofNat 32 cell1 else BitVec.ofNat 32 st.hint).toInt = dm3
      at hm3 hab3 ⊢
    sym => kstep 1; tactic =>
    refine hK2.out hge _ _ (TrM.fstore hm (tr_frok_set hm.at_.fr (.inr (.inl rfl)) _)
      (by simp only [setF, reduceCtorEq, ↓reduceIte]) hm3 hab3 rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      ⟨hrep.lab, hrep.ptn, hrep.nc, tr_aw_insert hrep (by omega),
        by simp only [setF, reduceCtorEq, ↓reduceIte]; exact hrep.code, ?_,
        by simp only [setF, reduceCtorEq, ↓reduceIte]; exact hrep.maxpos⟩ hr8
    simp only [setF, ↓reduceIte, BitVec.ofInt_toInt]
    by_cases h : k = cell1
    · subst h; simp
    · simp [h]

set_option maxHeartbeats 2000000 in
/-- `L4085b1`: `ptn[c2] = level`, `MASH(longcode, c2)`, `++*numcells`, then `ISELEMENT(active,
cell1)`. -/
theorem tr_book (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n)
    (hF : Fixed t P ctx) (v0 : Nat) {Q : MachineState → Prop}
    (cell1 cell2 c1 k : Nat) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hm : TrM t P v0 V s) (hrep : Rep P V st) (hk1 : cell1 ≤ k) (hc12 : c1 ≤ cell2)
    (hkc : c1 = k + 1) (hcell2 : cell2 < P.n) (hps : st.ptn.size = P.n)
    (hcode : st.longcode < 2147483648) (hnc : st.numcells + 1 < 2147483648)
    (hr11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 cell1)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 c1)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hK : THide (∀ (V' : BV) (s' : MachineData), TrM t P v0 V' s' →
      Rep P V' (if st.active.mem cell1 = true ∨ cell2 - c1 ≤ k - cell1 then
        { tr_mid P.level k st with
          active := st.active.insert c1
          hint := if c1 = cell2 then c1 else st.hint }
      else
        { tr_mid P.level k st with
          active := st.active.insert cell1
          hint := if k = cell1 then cell1 else st.hint }) →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 592⟩)) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 560⟩ := by
  have hn := hF.nlt
  have hkn : k < P.n := by omega
  have hrsp := hm.at_.mach.rsp
  obtain ⟨F1, h1⟩ := fr_load hm.at_.mem .s50
  obtain ⟨F2, h2⟩ := tr_pact_load hm.at_.mem
  obtain ⟨F3, h3⟩ := ptn_load hm.at_.mem hkn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; exact (tr_rsp256 _).symm
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp
    rw [tr_sx32 hrcx (by omega), idx_addrK 4 k (by omega), hm.r10, cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [tr_sx32 hrcx (by omega), idx_addrK 4 k (by omega), hm.r10, hm.rbp,
    show P.pp + BitVec.ofNat 64 (4 * k) = cellAddr 4 P.pp k from rfl,
    toInt_ofNat32 hF.levlt]
  have hm2 := ptn_store hm.at_.mem hkn (P.level : Int)
  have hab2 := hm.at_.mach.absent.store h3 (Int.toBytes_length _ _) (P.level : Int)
  generalize Mem.storeInt s.dmem (cellAddr 4 P.pp k) 4 (P.level : Int) = dm2 at hm2 hab2 ⊢
  sym =>
  kstep 3
  tactic =>
  rename_i vm _
  have hvm : vm = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash st.longcode k) := by
    simp (config := { zetaDelta := true }) only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, hrep.code]
    tsimp
    exact tr_mash_bv hcode
  clear_value vm
  subst hvm
  have hmk := tr_mash_lt st.longcode k
  obtain ⟨F5, h5⟩ := fr_load hm2 .s50
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h5 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [tr_sw64 (show Hex.GraphIso.Nauty.mash st.longcode k < 2 ^ 32 by omega)]
  obtain ⟨hm3, hab3⟩ := tr_fst hm2 hab2 .s50
    (a := s.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 80)) (k := 8)
    (by rw [hrsp]; rfl) rfl (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode k)).toInt
  generalize Mem.storeInt dm2 (s.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 80)) 8
    (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode k)).toInt = dm3 at hm3 hab3 ⊢
  clear h5 F5 h1 F1 h3 F3
  obtain ⟨F6, h6⟩ := fr_load hm3 .sa0
  have hnc6 := nc_load hm3
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h6 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hnc6 ?_
    tsimp
    simp only [RF.width, setF, reduceCtorEq, ↓reduceIte, ofInt_ofBytes_toBytes 64 8 rfl]
    exact hm.at_.fr.args.nc.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hpnc : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RF.sa0.width
      (setF V.fr RF.s50 (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode k)).toInt
        RF.sa0))) = P.pnc := by
    simp only [RF.width, setF, reduceCtorEq, ↓reduceIte, ofInt_ofBytes_toBytes 64 8 rfl]
    exact hm.at_.fr.args.nc
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [MachineData.store, Kraken.Effects.All_require_write_access]
  tsimp
  simp only [hpnc, ofInt_ofBytes_toBytes 32 4 rfl, hrep.nc, BitVec.ofInt_natCast, one_add_ofNat32,
    toInt_ofNat32 hnc]
  rw [Mem.loadInt_sep _ _ Width.W32.bytes _ _ hnc6 (Int.toBytes_length _ _) (by decide)]
  simp only [Kraken.Effects.All]
  have hm4 := nc_store hm3 ((st.numcells + 1 : Nat) : Int)
  have hab4 := hab3.store hnc6 (Int.toBytes_length _ _) ((st.numcells + 1 : Nat) : Int)
  generalize Mem.storeInt dm3 P.pnc Width.W32.bytes ((st.numcells + 1 : Nat) : Int) = dm4
    at hm4 hab4 ⊢
  clear hnc6 h6 F6 hm2 hm3 hab2 hab3 h2 F2
  generalize hV4 : { { { V with ptn := upd V.ptn k (P.level : Int) } with
      fr := setF V.fr .s50 (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode k)).toInt } with
      nc := ((st.numcells + 1 : Nat) : Int) } = V4 at hm4
  have hrep4 : Rep P V4 (tr_mid P.level k st) := by
    subst hV4
    exact ⟨hrep.lab, tr_upd_set hps hrep.ptn hkn P.level, rfl, hrep.act,
      by simp only [setF, ↓reduceIte, BitVec.ofInt_toInt],
      by simp only [setF, reduceCtorEq, ↓reduceIte]; exact hrep.hint,
      by simp only [setF, reduceCtorEq, ↓reduceIte]; exact hrep.maxpos⟩
  have hfr4 : FrOk t P V4.fr := by
    subst hV4; exact tr_frok_set hm.at_.fr (.inl rfl) _
  have h084 : V4.fr .s08 = V.fr .s08 := by
    subst hV4; simp only [setF, reduceCtorEq, ↓reduceIte]
  have haw4 : V4.aw = V.aw := by subst hV4; rfl
  clear hV4
  refine tr_ckpt fun s1 hs1 => ?_
  have hm1 : TrM t P v0 V4 s1 := by
    subst hs1
    exact TrM.fstore hm hfr4 h084 hm4 hab4 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hrdi1 : s1.regs.rdi.toBitVec = P.pact := by subst hs1; exact tr_ptr _
  have e1 : s1.regs.r11 = s.regs.r11 ∧ s1.regs.r8 = s.regs.r8 ∧ s1.regs.rsi = s.regs.rsi ∧
      s1.regs.rcx = s.regs.rcx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [← e1.1] at hr11; rw [← e1.2.1] at hr8; rw [← e1.2.2.1] at hrsi; rw [← e1.2.2.2] at hrcx
  clear hs1 e1 hm4 hab4 hm hpnc
  have hq : cell1 / 64 < P.M := by have := hF.nM; omega
  have hc31 : cell1 < 2 ^ 31 := by omega
  obtain ⟨F7, h7⟩ := aw_load hm1.at_.mem hq
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 5
  case h_mem => tactic =>
    refine at_eq h7 ?_
    tsimp
    rw [hrdi1, hr11, sar6_ofNat32 hc31, signExtend_ofNat32 (by omega), idx_addrK 8 _ (by omega),
      cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, words, BitVec.ofInt_toInt]
  refine tr_ckpt fun s2 hs2 => ?_
  have hrdi2 : s2.regs.rdi.toBitVec = BitVec.ofNat 64 (cell1 % 64) := by
    subst hs2; tsimp
    rw [hr11, show (63#32) = BitVec.ofNat 32 63 from rfl, and63_ofNat32, tr_sw64 (by omega)]
  have hrdx2 : s2.regs.rdx.toBitVec = cellAddr 8 P.pact (cell1 / 64) := by
    subst hs2; tsimp
    rw [hrdi1, hr11, sar6_ofNat32 hc31, signExtend_ofNat32 (by omega), idx_addrK 8 _ (by omega),
      cellAddr]
  have hrax2 : s2.regs.rax.toBitVec = V4.aw (cell1 / 64) := by
    subst hs2; rfl
  have hm2 : TrM t P v0 V4 s2 := by
    subst hs2; exact hm1.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have e2 : s2.regs.r11 = s1.regs.r11 ∧ s2.regs.r8 = s1.regs.r8 ∧ s2.regs.rsi = s1.regs.rsi ∧
      s2.regs.rcx = s1.regs.rcx := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [← e2.1] at hr11; rw [← e2.2.1] at hr8; rw [← e2.2.2.1] at hrsi; rw [← e2.2.2.2] at hrcx
  clear hs2 e2 hm1 h7 F7
  refine tr_rom577 t s2 (cell1 % 64) (Nat.mod_lt _ (by decide)) hF.bit hm2.at_.mach.rom
    hm2.at_.mach.absent hrdi2 ?_
  sym => kstep 1; tactic =>
  rename_i vt _
  have hj : cell1 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hvt : vt = V4.aw (cell1 / 64) &&& bitAt (cell1 % 64) := by
    simp (config := { zetaDelta := true }) only
    rw [hrax2]
    tsimp
  clear_value vt
  subst hvt
  have hmem : st.active.mem cell1 = (V4.aw (cell1 / 64)).getMsbD (cell1 % 64) := by
    rw [haw4]; exact (hrep.act.2 cell1 (by have := hF.nM; omega)).symm
  sym => kstep 1; tactic =>
  simp only [Iso.and_bitAt hj]
  cases hb : (V4.aw (cell1 / 64)).getMsbD (cell1 % 64)
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hnm : ¬ (st.active.mem cell1 = true) := by rw [hmem, hb]; decide
    refine tr_addcell1 t P ctx hF v0 cell1 cell2 c1 k (tr_mid P.level k st) V4 _
      (hm2.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hrep4 hk1 hc12 (by omega) hcell2
      hr11 hr8 hrsi hrcx hrdx2 hrax2 rfl
      (.mk fun hle V' s' h1 h2 h3 => hK.out V' s' h1 ?_ h3)
      (.mk fun hle V' s' h1 h2 h3 => hK.out V' s' h1 ?_ h3)
    · rw [if_pos (Or.inr hle)]; exact h2
    · rw [if_neg (by rintro (h | h) <;> contradiction)]; exact h2
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hm' : st.active.mem cell1 = true := by rw [hmem, hb]
    refine tr_addc1 t P ctx hF v0 cell2 c1 (tr_mid P.level k st) V4 _
      (hm2.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hrep4 (by omega) hcell2 hrsi hr8
      (.mk fun V' s' h1 h2 h3 => hK.out V' s' h1 ?_ h3)
    rw [if_pos (Or.inl hm')]; exact h2

set_option maxHeartbeats 1000000 in
/-- `L40859f`: after the swap loop, the split's bookkeeping (HexGraphIso's `trivialSplit`). -/
theorem tr_split (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n)
    (hF : Fixed t P ctx) (v0 : Nat) {Q : MachineState → Prop} (V0 : BV)
    (cell1 cell2 : Nat) (RS : Array Nat × Int × Int) (L : Nat → Int) (lab : Array Nat)
    (c1 : Nat) (c2 : Int) (s : MachineData)
    (hX : TrX t P v0 V0 cell1 cell2 RS L lab c1 c2 s)
    (st : RefineSt P.n) (hrep : Rep P { V0 with lab := L } st) (hps : st.ptn.size = P.n)
    (hcode : st.longcode < 2147483648) (hnc : st.numcells + 1 < 2147483648)
    (hK : THide (∀ (V' : BV) (s' : MachineData), TrM t P v0 V' s' →
      Rep P V' (Hex.GraphIso.Nauty.trivialSplit P.level cell1 cell2 (c1 : Int) c2 st) →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 592⟩)) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 555⟩ := by
  have hn := hF.nlt
  have hm := hX.m
  have heq : (c1 : Int) = c2 + 1 := hX.eq
  have hlo : cell1 ≤ c1 := hX.lo
  have hhi : c2 ≤ (cell2 : Int) := hX.hi
  have hcn := hX.hn
  have hc2a : -2147483648 ≤ c2 := by omega
  have hc2b : c2 < 2147483648 := by omega
  have hb1 : cell1 < 2 ^ 31 := by omega
  have hb2 : cell2 < 2 ^ 31 := by omega
  have hb3 : c1 < 2 ^ 31 := by omega
  have hkk : cell1 ≤ c1 → ∀ k : Nat, c2 = (k : Int) → c1 = k + 1 := by intro _ k hk; omega
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 cell1 - BitVec.ofInt 32 c2 := by
    tsimp
    rw [hX.r11, hX.rcx]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  tsimp
  simp only [hX.r11, hX.rcx]
  simp only [cond_g32]
  simp only [tr_toInt_ofInt32 hc2a hc2b, toInt_ofNat32 hb1]
  by_cases hg : c2 < (cell1 : Int)
  · simp only [hg, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hK.out _ _ (hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ hX.r8
    rw [tr_tsplit_stop _ _ _ _ _ _ (fun h => absurd h.1 (Int.not_le.mpr hg))]; exact hrep
  · obtain ⟨k, hk, hk1⟩ : ∃ k : Nat, c2 = (k : Int) ∧ cell1 ≤ k := ⟨c2.toNat, by omega, by omega⟩
    have hkc : c1 = k + 1 := hkk hlo k hk
    simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 cell2 - BitVec.ofNat 32 c1 := by
      tsimp
      rw [hX.r8, hX.rsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    tsimp
    simp only [hX.r8, hX.rsi]
    simp only [cond_l32]
    simp only [toInt_ofNat32 hb2, toInt_ofNat32 hb3, Int.ofNat_lt]
    by_cases hl : cell2 < c1
    · simp only [hl, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hK.out _ _ (hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ hX.r8
      rw [tr_tsplit_stop _ _ _ _ _ _ (fun h => absurd h.2 (Nat.not_le.mpr hl))]; exact hrep
    · have hc12 : c1 ≤ cell2 := Nat.not_lt.mp hl
      simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      subst hk
      refine tr_book t P ctx hF v0 cell1 cell2 c1 k st _ _
        (hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hrep hk1 hc12 hkc hcn hps hcode hnc
        hX.r11 hX.r8 hX.rsi (by rw [hX.rcx, BitVec.ofInt_natCast])
        (.mk fun V' s' h1 h2 h3 => hK.out V' s' h1 ?_ h3)
      rw [tr_tsplit_eq _ _ _ _ _ _ (Int.ofNat_le.mpr hk1) hc12]
      simpa only [Int.toNat_natCast] using h2

end Split

end Track4.Fn.RefineP
