import Track4.Fn.Refine.TrivialCell

/-!
# The trivial pass `L4084bd` to `L408436`: `segTrivial`

The entry block loads `lab`, `g`, `ptn`, `level`, `n`, the splitter `v0 = lab[split1]` and its
row offset `m * v0`, and saves `m - 1`; then the walk over the cells (`tr_loop`).
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open Track4.RefineC (StackArgs)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-- `n` (`rsp + 0x118` in the body): its low 4 bytes. -/
theorem tr_n_load {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 (P.n : Int) ∧
      (m =⋆ Eq (bs.At (P.r + 32#64)) ⋆ F) := by
  have h14 := body_get h 14 (by decide)
  have e0 : (items P V)[14]'(by simp [items]) = StackArgs P.r P.pact P.pcode P.M P.n := rfl
  rw [e0, StackArgs] at h14
  have e : cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 24) P.M ⋆ StackInt (P.r + 32) P.n ⋆ rest P V 14 =
      StackInt (P.r + 32#64) P.n ⋆ (cell 8 (P.r + 8#64) (ptr P.pact) ⋆
        cell 8 (P.r + 16) (ptr P.pcode) ⋆ StackInt (P.r + 24#64) P.M ⋆ rest P V 14) := by
    ac_rfl
  rw [e] at h14
  exact StackInt.load h14

section Entry
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 2000000 in
/-- `L4084bd`: the pass's entry block, then the cells. -/
theorem tr_entry (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n)
    (st : RefineSt P.n) (split1 : Nat) (V : BV) (s : MachineData) (hF : Fixed t P ctx)
    (hT : TrivIn t P split1 st V s) (hI : StI P st) (h0 : st.numcells < P.n)
    (hs1 : split1 < P.n) :
    Eventually (step1 refineProg.toExecutable)
      (TrPost t P (Hex.GraphIso.Nauty.refineTrivial ctx P.level split1 st)
        fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 493⟩ := by
  have hn := hF.nlt
  have hat := hT.at_
  have hrsp := hat.mach.rsp
  have hrep := hT.rep
  obtain ⟨F1, h1⟩ := fr_load hat.mem .s48
  obtain ⟨F2, h2⟩ := lab_load hat.mem hs1
  obtain ⟨bs, F3, hbl, hbv, h3⟩ := tr_n_load hat.mem
  obtain ⟨F4, h4⟩ := fr_load hat.mem .sb0
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp
    rw [show RF.s48.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hat.fr.args.lab, hT.rdx,
      idx_addrK 1 (4 * split1) (by omega), Nat.one_mul, cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 32 4 rfl, hrep.lab split1 hs1, BitVec.ofInt_natCast]
  have hv0 : st.lab[split1]! < P.n := hI.labSmall split1 hs1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    kaddr; rw [hrsp, show Int64.toInt 280 = 280 from rfl,
      show BitVec.ofInt 64 (280 : Int) = 280#64 from rfl]; bv_omega
  case h_len => exact hbl
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _ _ _ _
  refine tr_ckpt fun s1 hq1 => ?_
  have hv031 : st.lab[split1]! < 2 ^ 31 := by omega
  have hrbx : s1.regs.rbx.toBitVec = BitVec.ofNat 64 (P.M * st.lab[split1]!) := by
    subst hq1
    tsimp
    rw [show RF.sb0.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hat.fr.args.M,
      signExtend_ofNat32 (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_mul_mod, Nat.mul_mod_mod]
  have hrax : s1.regs.rax.toBitVec = P.pl := by
    subst hq1
    tsimp
    rw [show RF.s48.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hat.fr.args.lab]
  have hr11 : s1.regs.r11.toBitVec.setWidth 32 = 0#32 := by
    subst hq1
    tsimp
    exact BitVec.xor_self
  have hrdx : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n := by
    subst hq1
    tsimp
    rw [hbv, BitVec.ofInt_natCast]
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = s.dmem ∧
      s1.regs.r15 = s.regs.r15 := by
    subst hq1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hat1 : At t P V s1 := tr_at_congr hat e1.1 e1.2.1 e1.2.2.1 e1.2.2.2.1
  have hr15 : s1.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1) := by
    rw [e1.2.2.2.2]; exact hT.r15
  clear hq1 e1 h1 F1 h2 F2 h4 F4 h3 F3 hat hrsp
  have hrsp := hat1.mach.rsp
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 P.n := by
    simp (config := { zetaDelta := true }) only
    tsimp
    rw [hrdx, BitVec.and_self]
  clear_value vt
  subst hvt
  have hz : (BitVec.ofNat 32 P.n == BitVec.zero 32) = false := by
    have := hF.n0
    show (BitVec.ofNat 32 P.n == 0#32) = false
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hmsb : (BitVec.ofNat 32 P.n).msb = false := Fn.msb_ofNat32 (by omega)
  refine gen_status _ _ fun stt hst => ?_
  simp only at hst ⊢
  sym => kstep 1; tactic =>
  have hcnd : (stt.sf != stt.of || stt.zf) = false := by
    rw [← hst]; simp only [hz, hmsb]; rfl
  simp only [hcnd, Bool.false_eq_true, ↓reduceIte]
  have hw := tr_s08_win hat1.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  simp only [hr15]
  have hm2 := tr_s08_store hat1.mem (a := s1.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 8))
    (by rw [hrsp]; rfl) (BitVec.ofNat 32 (P.M - 1)).toInt
  have hab2 := hat1.mach.absent.store hw (Int.toBytes_length _ _) (BitVec.ofNat 32 (P.M - 1)).toInt
  rw [show P.r - 248#64 + BitVec.ofNat 64 RF.s08.off =
    s1.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 8) by rw [hrsp]; rfl] at hab2
  generalize Mem.storeInt s1.dmem (s1.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 8)) 4
    (BitVec.ofNat 32 (P.M - 1)).toInt = dm2 at hm2 hab2 ⊢
  generalize hV1 : { V with fr := setF V.fr .s08 (tr_v08 V (BitVec.ofNat 32 (P.M - 1)).toInt) } = V1
    at hm2
  have hf1 : ∀ f : RF, f ≠ .s08 → V1.fr f = V.fr f := by
    intro f hf; subst hV1; simp only [setF, hf, ↓reduceIte]
  have hfr1 : FrOk t P V1.fr := by subst hV1; exact tr_frok_set hat1.fr (.inr (.inr rfl)) _
  have h081 : BitVec.ofInt 32 (V1.fr .s08) = BitVec.ofNat 32 (P.M - 1) := by
    subst hV1; simp only [setF, ↓reduceIte, tr_v08_low, BitVec.ofInt_toInt]
  have hrep1 : Rep P V1 st := by
    subst hV1
    exact ⟨hrep.lab, hrep.ptn, hrep.nc, hrep.act,
      by simp only [setF, reduceCtorEq, ↓reduceIte]; exact hrep.code,
      by simp only [setF, reduceCtorEq, ↓reduceIte]; exact hrep.hint,
      by simp only [setF, reduceCtorEq, ↓reduceIte]; exact hrep.maxpos⟩
  clear hV1
  obtain ⟨G1, g1⟩ := fr_load hm2 .s30
  obtain ⟨G2, g2⟩ := fr_load hm2 .s60
  obtain ⟨G3, g3⟩ := fr_load hm2 .s58
  obtain ⟨bs', G4, hbl', hbv', g4⟩ := tr_n_load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq g1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    refine at_eq g2 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq g3 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq g4 ?_
    kaddr; rw [hrsp, show Int64.toInt 280 = 280 from rfl,
      show BitVec.ofInt 64 (280 : Int) = 280#64 from rfl]; bv_omega
  case h_len => exact hbl'
  kstep 1
  tactic =>
  refine tr_ckpt fun s2 hq2 => ?_
  have hm3 : TrM t P st.lab[split1]! V1 s2 := by
    subst hq2
    refine ⟨⟨⟨hrsp, hat1.mach.df, hat1.mach.rom, hab2⟩, hfr1, hm2⟩, h081, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · tsimp
      rw [show RF.s30.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hf1 _ (by decide)]
      exact hat1.fr.args.g
    · exact hrax
    · tsimp
      rw [show RF.s60.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hf1 _ (by decide)]
      exact hat1.fr.args.ptn
    · tsimp
      rw [show RF.s58.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, hf1 _ (by decide)]
      exact hat1.fr.args.level
    · tsimp
      rw [hbv', BitVec.ofInt_natCast]
    · exact hrbx
  have hr112 : s2.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 0 := by
    subst hq2; exact hr11
  clear hq2
  have hS : TrS P (ctx.g[st.lab[split1]!]!) st (Hex.GraphIso.Nauty.refineTrivial ctx P.level split1 st)
      0 st :=
    { cn := Nat.zero_le _
      fuel := ⟨P.n, by omega, by rw [Hex.GraphIso.Nauty.refineTrivial_eq_fast]; rfl⟩
      agree := fun _ _ _ => rfl
      ok := ⟨hI.labSize, fun i hi => hI.labSmall i (by rw [← hI.labSize]; exact hi), hI.ptnSize,
        by rw [hI.ptnSize]; exact hI.ptnLast⟩
      small := hI.ptnSmall
      nc := Nat.le_refl _
      hint := hI.hint
      maxpos := hI.maxpos
      code := hI.code }
  exact tr_loop t P ctx hF st.lab[split1]! hv0 _ (hF.rows _ hv0) st _ _ rfl hI.ptnSize hI.ptnLast
    hI.ptnSmall h0 P.n 0 st V1 s2 (Nat.sub_zero _) hF.n0 hm3 hrep1 hS hr112

end Entry

/-- **The trivial pass, `L4084bd` to `L408436`**: HexGraphIso's `refineTrivial`. -/
theorem segTrivial : SegTrivial := by
  intro t P ctx st split1 V s hF hT hI h0 hs1
  exact xfer (fun A st' => st'.pc = A 458 ∧
      ∃ V, Out t P (Hex.GraphIso.Nauty.refineTrivial ctx P.level split1 st) V st'.data)
    493 (by omega) s fun {_} => tr_entry t P ctx st split1 V s hF hT hI h0 hs1

end Track4.Fn.RefineP

