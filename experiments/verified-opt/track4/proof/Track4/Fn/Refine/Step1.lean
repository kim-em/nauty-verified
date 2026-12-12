import Track4.Fn.Refine.Loop

/-!
# `refine`'s step: `L407e81` to the trivial pass or the scan of the splitter cell

`DELELEMENT(active, split1)`, then `ptn[split1] ≤ level` (the trivial cell: `MASH(longcode,
2 split1)`, on to `L4084bd`) or the scan `L407ec0` of the cell's end.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF setF_self setF_ne NaugraphF naugraphR ptr sepList)
open Track4.RefineC (StackArgs)
open NautyVerified.Spec (SetRep bitAt SetwordsMem getMsbD_bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-! ## Pure facts -/

theorem sp_setRep_erase {n M : Nat} {ws : Nat → BitVec 64} {s : VSet n} (h : SetRep ws M s)
    {v : Nat} (x : BitVec 64) (hx : x = ~~~bitAt (v % 64) &&& ws (v / 64)) :
    SetRep (fun w => if w = v / 64 then x else ws w) M (s.erase v) := by
  subst hx
  refine ⟨h.1, fun u hu => ?_⟩
  rw [VSet.mem_erase, ← h.2 u hu]
  simp only [SetwordsMem]
  by_cases hw : u / 64 = v / 64
  · rw [if_pos hw, BitVec.getMsbD_and, BitVec.getMsbD_not,
      getMsbD_bitAt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), hw]
    by_cases huv : u = v
    · subst huv; simp
    · have : u % 64 ≠ v % 64 := fun h' => huv (by omega)
      simp [this, Ne.symm huv, Nat.mod_lt u (by decide : 64 > 0)]
  · rw [if_neg hw]
    have : u ≠ v := fun h' => hw (by rw [h'])
    simp [Ne.symm this]

theorem sp_ce_stop {ptn : Array Nat} {level j f : Nat} (h : ¬ ptn[j]! > level) :
    Hex.GraphIso.Nauty.cellEnd.go ptn level (f + 1) j = j := by
  rw [Hex.GraphIso.Nauty.cellEnd.go, if_neg h]

theorem sp_ce_next {ptn : Array Nat} {level j f : Nat} (h : ptn[j]! > level) :
    Hex.GraphIso.Nauty.cellEnd.go ptn level (f + 1) j =
      Hex.GraphIso.Nauty.cellEnd.go ptn level f (j + 1) := by
  rw [Hex.GraphIso.Nauty.cellEnd.go, if_pos h]

theorem sp_sub_flags (L P : Nat) (hL : L < 2^31) (hP : P < 2^31) :
    (BitVec.ofNat 32 L - BitVec.ofNat 32 P).msb = decide (L < P) ∧
    ((BitVec.ofNat 32 L - BitVec.ofNat 32 P).toInt !=
      (BitVec.ofNat 32 L).toInt - (BitVec.ofNat 32 P).toInt) = false ∧
    ((BitVec.ofNat 32 L - BitVec.ofNat 32 P) == BitVec.zero 32) = decide (L = P) := by
  refine ⟨(lp_sub_flags L P hL hP).1, (lp_sub_flags L P hL hP).2, ?_⟩
  by_cases h : L = P
  · subst h; simp
  · have : BitVec.ofNat 32 L - BitVec.ofNat 32 P ≠ 0#32 := by
      intro h0; apply h
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
      omega
    simp [h, BitVec.zero, this]

/-! ## The states -/

/-- `DELELEMENT(active, split1)` in the values. -/
def sp_V1 (V : BV) (s1 : Nat) : BV :=
  { V with aw := fun w => if w = s1 / 64 then ~~~bitAt (s1 % 64) &&& V.aw (s1 / 64) else V.aw w }

/-- `DELELEMENT(active, split1)` in the state. -/
def sp_st1 {n : Nat} (s1 : Nat) (st : RefineSt n) : RefineSt n :=
  { st with active := st.active.erase s1 }

theorem sp_rep1 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (s1 : Nat) :
    Rep P (sp_V1 V s1) (sp_st1 s1 st) :=
  ⟨h.lab, h.ptn, h.nc, sp_setRep_erase h.act _ rfl, h.code, h.hint, h.maxpos⟩

/-- At the scan `L407ec0` (index 91), at `ptn[j]` of the cell of `split1`. -/
structure sp_Scan (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 j : Nat)
    (s : MachineData) : Prop where
  at_ : At t P (sp_V1 V s1) s
  rep : Rep P (sp_V1 V s1) (sp_st1 s1 st)
  rax : s.regs.rax.toBitVec = cellAddr 4 P.pp j
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 j
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 st.longcode ^^^ 27421#64
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 s1
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 s1
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)
  le : s1 ≤ j
  jn : j < P.n
  gt : st.ptn[j]! > P.level
  ce : Hex.GraphIso.Nauty.cellEnd st.ptn P.level s1 =
    Hex.GraphIso.Nauty.cellEnd.go st.ptn P.level (P.n - j) j

/-- The first block's result. -/
def sp_Post76 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 : Nat)
    (A : Nat → Int64) (st' : MachineState) : Prop :=
  (st'.pc = A 493 ∧ s1 = Hex.GraphIso.Nauty.cellEnd st.ptn P.level s1 ∧
    ∃ V, TrivIn t P s1 (stepSt P.level s1 st) V st'.data) ∨
  (st'.pc = A 91 ∧ sp_Scan t P st V s1 s1 st'.data)

theorem sp_aw_st {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) (habs : Absent bitTbl 512 m)
    {i : Nat} (hi : i < P.M) (a : BitVec 64) (ha : a = cellAddr 8 P.pact i) (x : BitVec 64)
    (v : Int) (hv : v = x.toInt) :
    (m.storeInt a 8 v =⋆ Body P { V with aw := fun w => if w = i then x else V.aw w }) ∧
      Absent bitTbl 512 (m.storeInt a 8 v) := by
  subst ha hv
  obtain ⟨F, hF⟩ := aw_load h hi
  exact ⟨aw_store h hi x, habs.store hF (Int.toBytes_length _ _) _⟩

/-- Normalise `kstep`'s register and address terms. -/
macro "sp_n" : tactic => `(tactic| simp only [ofNat_toNat_shr0', ofNat_toNat_u64, ofNat_toNat_bv,
  ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.setWidth_eq,
  BitVec.ofInt_toInt])

/-- `sp_n`, unfolding `kstep`'s `let`s. -/
macro "sp_nz" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0',
  ofNat_toNat_u64, ofNat_toNat_bv, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add,
  BitVec.setWidth_eq, BitVec.ofInt_toInt])

theorem sp_lo32 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem sp_i4 {j : Nat} (hj : j < 2 ^ 62) :
    BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) = BitVec.ofNat 64 (4 * j) := by
  rw [toInt_ofNat64 (by omega)]
  have e : ((j : Int) * ((4 : Nat) : Int)) = ((4 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast]

theorem sp_ca4 (p : BitVec 64) (j : Nat) :
    cellAddr 4 p j = BitVec.ofNat 64 j * BitVec.ofInt 64 ((4 : Nat) : Int) + p := by
  rw [BitVec.ofInt_natCast, cellAddr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem sp_lo32' (x : UInt64) (a : Nat) (h : BitVec.ofNat 32 x.toNat = BitVec.ofNat 32 a) :
    x.toBitVec.setWidth 32 = BitVec.ofNat 32 a := by rw [← sp_lo32]; exact h

theorem sp_mash_tr (x y : BitVec 64) (lc a : Nat) (hx : x = BitVec.ofNat 64 lc ^^^ 27421#64)
    (hy : y.setWidth 32 = BitVec.ofNat 32 a) (hlc : lc < 2^31) (ha : a < 2^31) :
    BitVec.setWidth 64 (BitVec.ofNat 32 ((x + BitVec.ofInt 64 (y.toInt * ((2:Nat):Int))).toNat >>> 0)
      &&& 32767#32) = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc (a + a)) := by
  rw [ofInt_toInt_mul, BitVec.ofInt_natCast, Nat.shiftRight_zero]
  have hy' : y.toNat % 2^32 = a := by
    have := congrArg BitVec.toNat hy
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  have hxl : lc ^^^ 27421 < 2^31 := Nat.xor_lt_two_pow (by omega) (by omega)
  subst hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_xor, Hex.GraphIso.Nauty.mash, Nat.reduceMod, Nat.reducePow]
  simp only [show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (a := lc) (by omega)]
  generalize lc ^^^ 27421 = X at *
  omega

theorem sp_zext32 {j : Nat} (hj : j < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 j) = BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- The frame's constant slots are kept by a store to any other slot. -/
theorem sp_frok_set {t : MachineData} {P : RP} {fr : RF → Int} (h : FrOk t P fr) (f : RF)
    (v : Int) (hf : f ∉ [RF.rbx, .rbp, .r12, .r13, .r14, .r15, .s30, .s48, .s60, .s58, .sa0, .s80,
      .sb0, .s28, .sb8]) : FrOk t P (setF fr f v) := by
  have k : ∀ g, g ∈ [RF.rbx, .rbp, .r12, .r13, .r14, .r15, .s30, .s48, .s60, .s58, .sa0, .s80,
      .sb0, .s28, .sb8] → setF fr f v g = fr g := fun g hg =>
    setF_ne _ _ (fun e => hf (e ▸ hg))
  exact ⟨⟨by rw [k _ (by decide)]; exact h.saved.rbx, by rw [k _ (by decide)]; exact h.saved.rbp,
    by rw [k _ (by decide)]; exact h.saved.r12, by rw [k _ (by decide)]; exact h.saved.r13,
    by rw [k _ (by decide)]; exact h.saved.r14, by rw [k _ (by decide)]; exact h.saved.r15⟩,
    ⟨by rw [k _ (by decide)]; exact h.args.g, by rw [k _ (by decide)]; exact h.args.lab,
    by rw [k _ (by decide)]; exact h.args.ptn, by rw [k _ (by decide)]; exact h.args.level,
    by rw [k _ (by decide)]; exact h.args.nc, by rw [k _ (by decide)]; exact h.args.cnt,
    by rw [k _ (by decide)]; exact h.args.M⟩,
    by rw [k _ (by decide)]; exact h.m8, by rw [k _ (by decide)]; exact h.m8'⟩

theorem sp_fst {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) (habs : Absent bitTbl 512 m)
    (f : RF) (a : BitVec 64) (ha : a = P.r - 248#64 + BitVec.ofNat 64 f.off) (w : Nat)
    (hw : w = f.width) (v' v : Int) (hv : v' = v) :
    (m.storeInt a w v' =⋆ Body P { V with fr := setF V.fr f v }) ∧
      Absent bitTbl 512 (m.storeInt a w v') := by
  subst ha hw hv
  obtain ⟨F, hF⟩ := fr_load h f
  exact ⟨fr_store h f v', habs.store hF (Int.toBytes_length _ _) v'⟩

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L407e81` to `L4084bd` (trivial) or the scan `L407ec0`. -/
theorem sp_76 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (s1 : Nat) (V : BV) (s : MachineData) (hF : Fixed t P ctx) (hat : At t P V s)
    (hrep : Rep P V st) (hsti : StI P st) (hs1 : s1 < P.n)
    (h14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 s1)
    (hdx : s.regs.rdx.toBitVec = cellAddr 8 P.pact (s1 / 64))
    (hcx : s.regs.rcx.toBitVec = V.aw (s1 / 64))
    (hax : s.regs.rax.toBitVec = bitAt (s1 % 64))
    (h15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) :
    Eventually (step1 refineProg.toExecutable)
      (sp_Post76 t P st V s1 fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 76⟩ := by
  have hm := hat.mem
  have hrsp := hat.mach.rsp
  have hn := hF.nlt
  have hiM : s1 / 64 < P.M := by have := hF.nM; omega
  obtain ⟨F1, h1⟩ := fr_load hm .s58
  obtain ⟨F2, h2⟩ := fr_load hm .s50
  obtain ⟨F3, h3⟩ := aw_load hm hiM
  have hlo : BitVec.ofNat 32 s.regs.r14.toNat = BitVec.ofNat 32 s1 := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, h14]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    kaddr; rw [hdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All,
    Kraken.Effects.All_require_read_access]
  refine lp_ckpt fun s2 hs2 => ?_
  have hrbp : s2.regs.rbp.toBitVec = BitVec.ofNat 64 s1 := by
    subst hs2
    simp (config := { zetaDelta := true }) only [hlo]
    first | exact lp_sext (by omega)
  have hrsi : s2.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level := by
    subst hs2
    simp (config := { zetaDelta := true }) only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl,
      hat.fr.args.level]
    first | exact lp_sw32' _ | (apply BitVec.eq_of_toNat_eq; simp)
  have hrcx : s2.regs.rcx.toBitVec = BitVec.ofNat 64 st.longcode := by
    subst hs2
    simp (config := { zetaDelta := true }) only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl]
    first | exact hrep.code
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.regs.r14 = s.regs.r14 ∧
      s2.regs.r15 = s.regs.r15 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hm2 : (s2.dmem =⋆ Body P (sp_V1 V s1)) ∧ Absent bitTbl 512 s2.dmem := by
    subst hs2
    refine sp_aw_st hm hat.mach.absent hiM _ ?_ _ _ ?_
    · sp_n; exact hdx
    · simp (config := { zetaDelta := true }) only [hax, hcx]
      sp_n
  have hrsp2 : s2.regs.rsp.toBitVec = P.r - 248#64 := by rw [e2.1]; exact hrsp
  clear hs2
  obtain ⟨F4, h4⟩ := fr_load hm2.1 .s60
  obtain ⟨F5, h5⟩ := ptn_load hm2.1 hs1
  have hps := hsti.ptnSmall s1 hs1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4 ?_
    kaddr; rw [hrsp2]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq h5 ?_
    kaddr
    simp (config := { zetaDelta := true }) only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl,
      hat.fr.args.ptn, hrbp, sp_V1]
    sp_n
    exact sp_ca4 _ _
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine lp_ckpt fun s3 hs3 => ?_
  have hfl := sp_sub_flags P.level st.ptn[s1]! hF.levlt hps
  have hsi : BitVec.ofNat 32 s2.regs.rsi.toNat = BitVec.ofNat 32 P.level := by
    rw [sp_lo32, hrsi]
  have hsf : s3.status.sf = decide (P.level < st.ptn[s1]!) := by
    subst hs3
    simp (config := { zetaDelta := true }) only [hrsi, ofInt_ofBytes_toBytes 32 4 rfl,
      hrep.ptn s1 hs1, BitVec.ofInt_natCast, sp_V1, hsi]
    first | exact hfl.1
  have hof : s3.status.of = false := by
    subst hs3
    simp (config := { zetaDelta := true }) only [hrsi, ofInt_ofBytes_toBytes 32 4 rfl,
      hrep.ptn s1 hs1, BitVec.ofInt_natCast, sp_V1, hsi]
    first | exact hfl.2.1
  have hrax3 : s3.regs.rax.toBitVec = cellAddr 4 P.pp s1 := by
    subst hs3
    simp (config := { zetaDelta := true }) only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, sp_V1,
      hat.fr.args.ptn]
    sp_n
    rw [hrbp, sp_i4 (by omega), cellAddr, BitVec.add_comm]
  have hrdx3 : s3.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * s1) := by
    subst hs3
    simp (config := { zetaDelta := true }) only []
    sp_n
    rw [hrbp, sp_i4 (by omega)]
  have hrcx3 : s3.regs.rcx.toBitVec = BitVec.ofNat 64 st.longcode ^^^ 27421#64 := by
    subst hs3
    simp (config := { zetaDelta := true }) only [hrcx]
    sp_n
  have e3 : s3.regs.rsp = s2.regs.rsp ∧ s3.df = s2.df ∧ s3.rom = s2.rom ∧ s3.dmem = s2.dmem ∧
      s3.regs.r14 = s2.regs.r14 ∧ s3.regs.r15 = s2.regs.r15 ∧ s3.regs.rbp = s2.regs.rbp ∧
      s3.regs.rsi = s2.regs.rsi := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  have hrsp3 : s3.regs.rsp.toBitVec = P.r - 248#64 := by rw [e3.1]; exact hrsp2
  have hm3 : (s3.dmem =⋆ Body P (sp_V1 V s1)) ∧ Absent bitTbl 512 s3.dmem := by
    rw [e3.2.2.2.1]; exact hm2
  have hlo3 : BitVec.ofNat 32 s3.regs.r14.toNat = BitVec.ofNat 32 s1 := by
    rw [e3.2.2.2.2.1, e2.2.2.2.1]; exact hlo
  by_cases hle : st.ptn[s1]! ≤ P.level
  · have hsf' : s3.status.sf = false := by rw [hsf]; exact decide_eq_false (by omega)
    have hce : Hex.GraphIso.Nauty.cellEnd st.ptn P.level s1 = s1 := by
      show Hex.GraphIso.Nauty.cellEnd.go st.ptn P.level (st.ptn.size - s1) s1 = s1
      rw [hsti.ptnSize, show P.n - s1 = (P.n - s1 - 1) + 1 by omega]
      exact sp_ce_stop (by omega)
    sym => kstep 1; tactic =>
    simp only [hsf', hof, show (false == false) = true from rfl, ↓reduceIte]
    obtain ⟨F6, h6⟩ := fr_load hm3.1 .s50
    sym =>
    kstep 2
    kstep 1
    case h_mem => tactic =>
      refine at_eq h6 ?_
      kaddr; rw [hrsp3]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    refine lp_ckpt fun s4 hs4 => ?_
    have e4 : s4.regs.rsp = s3.regs.rsp ∧ s4.df = s3.df ∧ s4.rom = s3.rom ∧
        s4.regs.rdx = s3.regs.rdx ∧ s4.regs.r15 = s3.regs.r15 := by
      subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hmash := mash_lt15 st.longcode (s1 + s1)
    have hm4 : (s4.dmem =⋆ Body P { sp_V1 V s1 with fr := setF (sp_V1 V s1).fr .s50 (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (s1 + s1))).toInt }) ∧ Absent bitTbl 512 s4.dmem := by
      subst hs4
      refine sp_fst hm3.1 hm3.2 .s50 _ ?_ _ rfl _ _ ?_
      · kaddr; rw [hrsp3]; rfl
      · sp_nz
        rw [sp_mash_tr _ _ st.longcode s1 hrcx3 (sp_lo32' _ _ hlo3) hsti.code
          (by omega)]
    clear hs4
    refine .done _ (Or.inl ⟨rfl, hce.symm, { sp_V1 V s1 with fr := setF (sp_V1 V s1).fr .s50 (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (s1 + s1))).toInt }, ⟨⟨⟨by rw [e4.1]; exact hrsp3,
      by rw [e4.2.1, e3.2.1, e2.2.1]; exact hat.mach.df,
      by rw [e4.2.2.1, e3.2.2.1, e2.2.2.1]; exact hat.mach.rom, hm4.2⟩,
      sp_frok_set hat.fr .s50 _ (by decide), hm4.1⟩, ⟨hrep.lab, hrep.ptn, hrep.nc,
      sp_setRep_erase hrep.act _ rfl, ?_, ?_, ?_⟩, by rw [e4.2.2.2.1]; exact hrdx3,
      by rw [e4.2.2.2.2, e3.2.2.2.2.2.1, e2.2.2.2.2]; exact h15⟩⟩)
    · simp only [setF_self, BitVec.ofInt_toInt, stepSt, hce]
    · simp only [sp_V1]; rw [setF_ne _ _ (by decide)]; exact hrep.hint
    · simp only [sp_V1]; rw [setF_ne _ _ (by decide)]; exact hrep.maxpos
  · have hsf' : s3.status.sf = true := by rw [hsf]; exact decide_eq_true (by omega)
    sym => kstep 1; tactic =>
    simp only [hsf', hof, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    refine .done _ (Or.inr ⟨rfl, ⟨⟨⟨hrsp3, by rw [e3.2.1, e2.2.1]; exact hat.mach.df,
      by rw [e3.2.2.1, e2.2.2.1]; exact hat.mach.rom, hm3.2⟩, hat.fr, hm3.1⟩, sp_rep1 hrep s1,
      hrax3, ?_, by rw [e3.2.2.2.2.2.2.2]; exact hrsi, hrcx3,
      by rw [e3.2.2.2.2.1, e2.2.2.2.1]; exact h14, by rw [e3.2.2.2.2.2.2.1]; exact hrbp,
      by rw [e3.2.2.2.2.2.1, e2.2.2.2.2]; exact h15, Nat.le_refl _, hs1, by omega, ?_⟩⟩)
    · sp_n
      first | (rw [hlo3]; exact sp_zext32 (by omega))
    · show Hex.GraphIso.Nauty.cellEnd.go st.ptn P.level (st.ptn.size - s1) s1 = _
      rw [hsti.ptnSize]

end A

end Track4.Fn.RefineP
