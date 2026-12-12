import Track4.Fn.Refine.Loop

/-!
# `refine`'s loop start: `L407df6`

`longcode = *numcells`; if `*numcells ≥ n`, straight to `L40871a` — before `hint`, `maxpos` and
the slots of `8 m` are written, so the end state there is `FinB` (not `Fin`, which needs them).
Otherwise `hint = maxpos = 0`, `8 m` twice, `r15d = m - 1`, `rax = bit[0]`, the loop head.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF setF_self setF_ne NaugraphF naugraphR ptr sepList)
open Track4.RefineC (StackArgs)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-- At `L40871a`: what the epilogue needs (`Fin` without the frame's loop-only slots). -/
structure FinB (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) : Prop where
  mach : Mach t P s
  saved : Saved t V.fr
  mem : s.dmem =⋆ Body P V
  lab : ∀ i < P.n, V.lab i = (st.lab[i]! : Int)
  ptn : ∀ i < P.n, V.ptn i = (st.ptn[i]! : Int)
  nc : V.nc = (st.numcells : Int)
  act : SetRep V.aw P.M st.active
  code : BitVec.ofInt 64 (V.fr .s50) = BitVec.ofNat 64 st.longcode
  sti : StI P st
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells

theorem finB_of_fin {t : MachineData} {P : RP} {st : RefineSt P.n} {V : BV} {s : MachineData}
    (h : Fin t P st V s) : FinB t P st V s :=
  ⟨h.at_.mach, h.at_.fr.saved, h.at_.mem, h.rep.lab, h.rep.ptn, h.rep.nc, h.rep.act, h.rep.code,
    h.sti, h.rax⟩

/-- **`L40871a` to `ret`** from `FinB`. -/
theorem segFinishB (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n)
    (st : RefineSt P.n) (V : BV) (s : MachineData) (hF : Fixed t P ctx) (h : FinB t P st V s) :
    Eventually (step1 denseProg.toExecutable)
      (Done t P V (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash st.longcode st.numcells)))
      ⟨s, dA 656⟩ :=
  xfer (fun _ => Done t P V (Hex.GraphIso.Nauty.cleanup
      (Hex.GraphIso.Nauty.mash st.longcode st.numcells)))
    656 (by omega) s fun {_} => finish_prog t P V s st.longcode st.numcells hF.r h.saved
      h.mach.rsp h.mach.df h.mach.rom h.mem h.code h.sti.code
      (by have := h.sti.nc; have := hF.nlt; omega) h.rax

/-! ## Frame stores -/

theorem st_sw3264 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega

theorem st_lea_m1 {M : Nat} (x : BitVec 64) (hx : x.setWidth 32 = BitVec.ofNat 32 M) (h : 0 < M) :
    BitVec.setWidth 32 (x + BitVec.ofInt 64 (Int64.toInt (-1))) = BitVec.ofNat 32 (M - 1) := by
  have e1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := rfl
  rw [e1, BitVec.setWidth_add _ _ (by omega), hx, show BitVec.setWidth 32 (-1#64) = -1#32 from rfl,
    show M = (M - 1) + 1 by omega, BitVec.ofNat_add, show M - 1 + 1 - 1 = M - 1 by omega,
    BitVec.add_assoc, show (BitVec.ofNat 32 1) + -1#32 = 0#32 from rfl, BitVec.add_zero]

theorem st_r15 {M : Nat} (x : UInt64) (hx : x.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (h : 0 < M) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 64
      (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt (-1))))) =
      BitVec.ofNat 32 (M - 1) := by
  rw [st_sw3264, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact st_lea_m1 _ hx h

theorem st_r15v {M : Nat} (x : UInt64) (hx : x.toBitVec.setWidth 32 = BitVec.ofNat 32 M) (h : 0 < M) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 64
      (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt (-1)))) =
      BitVec.setWidth 64 (BitVec.ofNat 32 (M - 1)) := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, st_lea_m1 _ hx h]

theorem st_ofNat32 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem lp_frst {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) (habs : Absent bitTbl 512 m)
    (f : RF) (a : BitVec 64) (ha : a = P.r - 248#64 + BitVec.ofNat 64 f.off) (w : Nat)
    (hw : w = f.width) (v' v : Int) (hv : v' = v) :
    (m.storeInt a w v' =⋆ Body P { V with fr := setF V.fr f v }) ∧
      Absent bitTbl 512 (m.storeInt a w v') := by
  subst ha hw hv
  obtain ⟨F, hF⟩ := fr_load h f
  exact ⟨fr_store h f v', habs.store hF (Int.toBytes_length _ _) v'⟩

theorem lp_saved_set {t : MachineData} {fr : RF → Int} (h : Saved t fr) (f : RF) (v : Int)
    (hf : f ≠ .rbx ∧ f ≠ .rbp ∧ f ≠ .r12 ∧ f ≠ .r13 ∧ f ≠ .r14 ∧ f ≠ .r15) :
    Saved t (setF fr f v) :=
  ⟨by rw [setF_ne _ _ (Ne.symm hf.1)]; exact h.rbx,
   by rw [setF_ne _ _ (Ne.symm hf.2.1)]; exact h.rbp,
   by rw [setF_ne _ _ (Ne.symm hf.2.2.1)]; exact h.r12,
   by rw [setF_ne _ _ (Ne.symm hf.2.2.2.1)]; exact h.r13,
   by rw [setF_ne _ _ (Ne.symm hf.2.2.2.2.1)]; exact h.r14,
   by rw [setF_ne _ _ (Ne.symm hf.2.2.2.2.2)]; exact h.r15⟩

theorem lp_args_set {P : RP} {fr : RF → Int} (h : Args P fr) (f : RF) (v : Int)
    (hf : f ≠ .s30 ∧ f ≠ .s48 ∧ f ≠ .s60 ∧ f ≠ .s58 ∧ f ≠ .sa0 ∧ f ≠ .s80 ∧ f ≠ .sb0) :
    Args P (setF fr f v) :=
  ⟨by rw [setF_ne _ _ (Ne.symm hf.1)]; exact h.g,
   by rw [setF_ne _ _ (Ne.symm hf.2.1)]; exact h.lab,
   by rw [setF_ne _ _ (Ne.symm hf.2.2.1)]; exact h.ptn,
   by rw [setF_ne _ _ (Ne.symm hf.2.2.2.1)]; exact h.level,
   by rw [setF_ne _ _ (Ne.symm hf.2.2.2.2.1)]; exact h.nc,
   by rw [setF_ne _ _ (Ne.symm hf.2.2.2.2.2.1)]; exact h.cnt,
   by rw [setF_ne _ _ (Ne.symm hf.2.2.2.2.2.2)]; exact h.M⟩

theorem lp_lea8 (M : Nat) (hM : M < 33554432) :
    BitVec.ofInt 64 ((BitVec.ofNat 64 M).toInt * ((8 : Nat) : Int)) = BitVec.ofNat 64 (8 * M) := by
  rw [toInt_ofNat64 (by omega)]
  have e : ((M : Int) * ((8 : Nat) : Int)) = ((8 * M : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast]

theorem st_lea_val (M : Nat) (hM : M < 33554432) :
    BitVec.setWidth 64 (BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 M).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = BitVec.ofNat 64 (8 * M) := by
  rw [BitVec.setWidth_eq, lp_lea8 M hM, show BitVec.ofInt 64 0 = 0#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]

theorem st_hm5v {M : Nat} (x : UInt64) (hx : x.toBitVec = BitVec.ofNat 64 M) (hM : M < 33554432) :
    (BitVec.setWidth 64 (BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 x.toNat).toInt *
      ((8 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0))).toInt = (BitVec.ofNat 64 (8 * M)).toInt := by
  rw [← UInt64.toNat_toBitVec, hx, ofNat_toNat_bv, st_lea_val M hM]

/-- The start's result, at the addresses `A`. -/
def StPost (t : MachineData) (P : RP) (st : RefineSt P.n) (A : Nat → Int64)
    (st' : MachineState) : Prop :=
  (st'.pc = A 66 ∧ st.numcells < P.n ∧ ∃ V, Head t P st V st'.data) ∨
  (st'.pc = A 656 ∧ P.n ≤ st.numcells ∧ ∃ V, FinB t P st V st'.data)

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L407e45` (index 63) to the loop head. -/
theorem st_tail (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s s5 : MachineData) (hF : Fixed t P ctx) (hS : Start t P st V s) (hI : StI P st)
    (hlc : st.longcode = st.numcells) (hh : st.hint = 0) (hmp : st.maxpos = 0)
    (hlt : st.numcells < P.n)
    (hrcx5 : s5.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * P.M))
    (hrax5 : s5.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 P.M)
    (hm5 : (s5.dmem =⋆ Body P { V with fr := setF (setF (setF (setF V.fr .s50 (BitVec.ofNat 64 st.numcells).toInt) .s70 0) .s98 0) .s28 (BitVec.ofNat 64 (8 * P.M)).toInt }) ∧ Absent bitTbl 512 s5.dmem)
    (hrsp5 : s5.regs.rsp.toBitVec = P.r - 248#64) (hdf5 : s5.df = false) (hrom5 : s5.rom = t.rom) :
    Eventually (step1 refineProg.toExecutable)
      (StPost t P st fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s5, refineProg.toExecutable.addrOf 63⟩ := by
  obtain ⟨F11, h11⟩ := fr_load hm5.1 .sb8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h11 ?_
    kaddr; rw [hrsp5]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  refine lp_ckpt fun s55 hs55 => ?_
  have hrax55 : s55.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 P.M := by
    subst hs55; exact hrax5
  sym =>
  kstep 1
  tactic =>
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat_toNat_bv,
    st_r15v _ hrax55 hF.M0]
  have hval : ∀ x : UInt64, x.toBitVec = BitVec.ofNat 64 (8 * P.M) →
      (BitVec.ofNat 64 x.toNat).toInt = (BitVec.ofNat 64 (8 * P.M)).toInt := by
    intro x hx; rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq, hx]
  refine lp_ckpt fun s6 hs6 => ?_
  have hr15 : s6.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1) := by
    subst hs6
    first | exact st_sw3264 _ | (simp only [st_sw3264]; done)
  have e6 : s6.regs.rsp = s5.regs.rsp ∧ s6.df = s5.df ∧ s6.rom = s5.rom := by
    subst hs6; subst hs55; exact ⟨rfl, rfl, rfl⟩
  have hm6 : (s6.dmem =⋆ Body P { V with fr := setF (setF (setF (setF (setF V.fr .s50 (BitVec.ofNat 64 st.numcells).toInt) .s70 0) .s98 0) .s28 (BitVec.ofNat 64 (8 * P.M)).toInt) .sb8 (BitVec.ofNat 64 (8 * P.M)).toInt }) ∧ Absent bitTbl 512 s6.dmem := by
    subst hs6; subst hs55
    refine lp_frst hm5.1 hm5.2 .sb8 _ ?_ _ rfl _ (BitVec.ofNat 64 (8 * P.M)).toInt ?_
    · first | (rw [hrsp5]; rfl) | (kaddr; rw [hrsp5]; rfl)
    · first | (rw [hrcx5]) | exact hval _ hrcx5 | (simp only [ofNat_toNat_bv, hrcx5]; done)
  clear hs6
  sym =>
  kstep 1
  tactic =>
  refine .done _ (Or.inl ⟨rfl, hlt, { V with fr := setF (setF (setF (setF (setF V.fr .s50 (BitVec.ofNat 64 st.numcells).toInt) .s70 0) .s98 0) .s28 (BitVec.ofNat 64 (8 * P.M)).toInt) .sb8 (BitVec.ofNat 64 (8 * P.M)).toInt }, ?_⟩)
  refine ⟨⟨⟨by rw [e6.1]; exact hrsp5, by rw [e6.2.1]; exact hdf5, by rw [e6.2.2]; exact hrom5,
      hm6.2⟩, ⟨?_, ?_, ?_, ?_⟩, hm6.1⟩, ⟨hS.lab, hS.ptn, hS.nc, hS.act, ?_, ?_, ?_⟩,
    hI, hlt, ?_, hr15⟩
  · exact lp_saved_set (lp_saved_set (lp_saved_set (lp_saved_set (lp_saved_set hS.saved _ _
      (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)
  · exact lp_args_set (lp_args_set (lp_args_set (lp_args_set (lp_args_set hS.args _ _
      (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)
  · simp [setF, BitVec.ofInt_toInt]
  · simp [setF, BitVec.ofInt_toInt]
  · simp [setF, BitVec.ofInt_toInt, hlc]
  · simp [setF, hh]
  · simp [setF, hmp]
  · rw [hh]; first | rfl | decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `L407df6` in `refineProg`: the frame's slots stored, then the loop test. -/
theorem st_prog (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s : MachineData) (hF : Fixed t P ctx) (hS : Start t P st V s) (hI : StI P st)
    (hlc : st.longcode = st.numcells) (hh : st.hint = 0) (hmp : st.maxpos = 0) :
    Eventually (step1 refineProg.toExecutable)
      (StPost t P st fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 50⟩ := by
  have hm := hS.mach.absent
  have hrsp := hS.mach.rsp
  obtain ⟨F1, h1⟩ := fr_load hS.mem .sa0
  have h2 := nc_load hS.mem
  obtain ⟨F5, h5⟩ := fr_load hS.mem .s50
  have hnc : st.numcells < 2147483648 := by have := hI.nc; have := hF.nlt; omega
  have hn : P.n < 2147483648 := by have := hF.nlt; omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; simp only [RF.width]; rw [ofInt_ofBytes_toBytes 64 8 rfl, hS.args.nc]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h5 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All,
    Kraken.Effects.All_require_read_access]
  refine lp_ckpt fun s1 hs1 => ?_
  have hrcx : s1.regs.rcx.toBitVec = BitVec.ofNat 64 st.numcells := by
    subst hs1
    simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 32 4 rfl, hS.nc,
      BitVec.ofInt_natCast]
    first | exact lp_sext hnc
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom := by
    subst hs1; exact ⟨rfl, rfl, rfl⟩
  have hm1 : (s1.dmem =⋆ Body P { V with fr := setF V.fr .s50 (BitVec.ofNat 64 st.numcells).toInt }) ∧
      Absent bitTbl 512 s1.dmem := by
    subst hs1
    refine lp_frst hS.mem hm .s50 _ ?_ _ rfl _ _ ?_
    · kaddr; rw [hrsp]; rfl
    · simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 32 4 rfl, hS.nc,
        BitVec.ofInt_natCast, lp_sext hnc]
      first | rfl | (rw [ofNat_toNat_bv, ofNat_toNat_bv])
  have hrsp1 : s1.regs.rsp.toBitVec = P.r - 248#64 := by rw [e1.1]; exact hrsp
  clear hs1
  generalize hV1 : { V with fr := setF V.fr .s50 (BitVec.ofNat 64 st.numcells).toInt } = V1 at hm1
  obtain ⟨bs, F3, hbl, hbv, h3⟩ := lp_n_load hm1.1
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    kaddr; rw [hrsp1]; laddr
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hbv, BitVec.ofInt_natCast]
  refine lp_ckpt fun s2 hs2 => ?_
  have hfl := lp_sub_flags st.numcells P.n hnc hn
  have hsf : s2.status.sf = decide (st.numcells < P.n) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [← UInt64.toNat_toBitVec, hrcx, lp_sw32]
    first | exact hfl.1
  have hof : s2.status.of = false := by
    subst hs2
    simp (config := { zetaDelta := true }) only [← UInt64.toNat_toBitVec, hrcx, lp_sw32]
    first | exact hfl.2
  have hrax : s2.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells := by
    subst hs2; exact hrcx
  have e2 : s2.regs.rsp = s1.regs.rsp ∧ s2.df = s1.df ∧ s2.rom = s1.rom ∧ s2.dmem = s1.dmem := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl⟩
  have hrsp2 : s2.regs.rsp.toBitVec = P.r - 248#64 := by rw [e2.1]; exact hrsp1
  have hdf2 : s2.df = false := by rw [e2.2.1, e1.2.1]; exact hS.mach.df
  have hrom2 : s2.rom = t.rom := by rw [e2.2.2.1, e1.2.2]; exact hS.mach.rom
  have hm2 : (s2.dmem =⋆ Body P V1) ∧ Absent bitTbl 512 s2.dmem := by rw [e2.2.2.2]; exact hm1
  clear hs2 e2
  subst hV1
  by_cases hlt : st.numcells < P.n
  · have hsf' : s2.status.sf = true := by rw [hsf]; exact decide_eq_true hlt
    sym => kstep 1; tactic =>
    simp only [hsf', hof, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F6, h6⟩ := fr_load hm2.1 .sb0
    obtain ⟨F7, h7⟩ := fr_load hm2.1 .s70
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h6 ?_
      kaddr; rw [hrsp2]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      refine at_eq h7 ?_
      kaddr; rw [hrsp2]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    refine lp_ckpt fun s3 hs3 => ?_
    have hrax3 : s3.regs.rax.toBitVec = BitVec.ofNat 64 P.M := by
      subst hs3
      simp (config := { zetaDelta := true }) only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl]
      first | exact hS.args.M | (simp only [setF, reduceCtorEq, ↓reduceIte]; exact hS.args.M)
    have e3 : s3.regs.rsp = s2.regs.rsp ∧ s3.df = s2.df ∧ s3.rom = s2.rom := by
      subst hs3; exact ⟨rfl, rfl, rfl⟩
    have hm3' : (s3.dmem =⋆ Body P { V with fr := setF (setF V.fr .s50 (BitVec.ofNat 64 st.numcells).toInt) .s70 0 }) ∧ Absent bitTbl 512 s3.dmem := by
      subst hs3
      refine lp_frst hm2.1 hm2.2 .s70 _ ?_ _ rfl _ 0 ?_
      · kaddr; rw [hrsp2]; rfl
      · first | rfl | decide | simp
    have hrsp3 : s3.regs.rsp.toBitVec = P.r - 248#64 := by rw [e3.1]; exact hrsp2
    clear hs3
    obtain ⟨F8, h8⟩ := fr_load hm3'.1 .s98
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h8 ?_
      kaddr; rw [hrsp3]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    refine lp_ckpt fun s4 hs4 => ?_
    have hrax4 : s4.regs.rax.toBitVec = BitVec.ofNat 64 P.M := by subst hs4; exact hrax3
    have e4 : s4.regs.rsp = s3.regs.rsp ∧ s4.df = s3.df ∧ s4.rom = s3.rom := by
      subst hs4; exact ⟨rfl, rfl, rfl⟩
    have hm4 : (s4.dmem =⋆ Body P { V with fr := setF (setF (setF V.fr .s50 (BitVec.ofNat 64 st.numcells).toInt) .s70 0) .s98 0 }) ∧ Absent bitTbl 512 s4.dmem := by
      subst hs4
      refine lp_frst hm3'.1 hm3'.2 .s98 _ ?_ _ rfl _ 0 ?_
      · kaddr; rw [hrsp3]; rfl
      · first | rfl | decide | simp
    have hrsp4 : s4.regs.rsp.toBitVec = P.r - 248#64 := by rw [e4.1]; exact hrsp3
    clear hs4
    obtain ⟨bs', F9, hbl', hbv', h9⟩ := lp_M_load hm4.1
    obtain ⟨F10, h10⟩ := fr_load hm4.1 .s28
    sym =>
    kstep 1
    kstep 1
    case h_mem => tactic =>
      refine at_eq h9 ?_
      kaddr; rw [hrsp4]; laddr
    case h_len => exact hbl'
    kstep 1
    case h_mem => tactic =>
      refine at_eq h10 ?_
      kaddr; rw [hrsp4]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All,
      Kraken.Effects.All_require_read_access]
    refine lp_ckpt fun s5 hs5 => ?_
    have hrcx5 : s5.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * P.M) := by
      subst hs5
      simp (config := { zetaDelta := true }) only [hrax4, ofNat_toNat_bv, BitVec.setWidth_eq,
        ofInt_disp_zero, BitVec.add_zero, ofNat_toNat_u64', lp_lea8 P.M hF.Mlt]
      first | rfl | simp [lp_lea8 P.M hF.Mlt]
    have hrax5 : s5.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 P.M := by
      subst hs5
      simp (config := { zetaDelta := true }) only [hbv', BitVec.ofInt_natCast]
      first | rfl | (apply BitVec.eq_of_toNat_eq; simp)
    have e5 : s5.regs.rsp = s4.regs.rsp ∧ s5.df = s4.df ∧ s5.rom = s4.rom := by
      subst hs5; exact ⟨rfl, rfl, rfl⟩
    have hm5 : (s5.dmem =⋆ Body P { V with fr := setF (setF (setF (setF V.fr .s50 (BitVec.ofNat 64 st.numcells).toInt) .s70 0) .s98 0) .s28 (BitVec.ofNat 64 (8 * P.M)).toInt }) ∧ Absent bitTbl 512 s5.dmem := by
      have := hrcx5
      subst hs5
      refine lp_frst hm4.1 hm4.2 .s28 _ ?_ _ rfl _ _ ?_
      · kaddr; rw [hrsp4]; rfl
      · first | (simp (config := { zetaDelta := true }) only [hrax4, ofNat_toNat_bv, BitVec.setWidth_eq,
          ofInt_disp_zero, BitVec.add_zero, ofNat_toNat_u64', lp_lea8 P.M hF.Mlt]; first | rfl | simp [lp_lea8 P.M hF.Mlt]) | exact st_hm5v _ hrax4 hF.Mlt | exact congrArg BitVec.toInt this | (rw [ofNat_toNat_bv, ofNat_toNat_bv]) | (simp (config := { zetaDelta := true }) only at this ⊢; rw [this]) | rfl
    have hrsp5 : s5.regs.rsp.toBitVec = P.r - 248#64 := by rw [e5.1]; exact hrsp4
    have hdf5 : s5.df = false := by rw [e5.2.1, e4.2.1, e3.2.1]; exact hdf2
    have hrom5 : s5.rom = t.rom := by rw [e5.2.2, e4.2.2, e3.2.2]; exact hrom2
    clear hs5
    exact st_tail t P ctx st V s s5 hF hS hI hlc hh hmp hlt hrcx5 hrax5 hm5 hrsp5 hdf5 hrom5
  · have hsf' : s2.status.sf = false := by rw [hsf]; exact decide_eq_false hlt
    sym => kstep 1; tactic =>
    simp only [hsf', hof, show (false == false) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inr ⟨rfl, by omega, _, ⟨⟨hrsp2, hdf2, hrom2, hm2.2⟩,
      lp_saved_set hS.saved _ _ (by decide), hm2.1, hS.lab, hS.ptn, hS.nc, hS.act, ?_, hI, hrax⟩⟩)
    simp only [setF_self, BitVec.ofInt_toInt, hlc]

end A

end Track4.Fn.RefineP
