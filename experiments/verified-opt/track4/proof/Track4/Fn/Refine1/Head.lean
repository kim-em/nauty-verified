import Track4.Fn.Refine1.HeadBase

/-!
# The loop test of `refine1` (`L4088bf`, index 47, to the passes or the exit)
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

namespace Track4.Fn.Refine1

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn

/-- `st` with `v` out of `active`. -/
def stA {n : Nat} (st : RefineSt n) (v : Nat) : RefineSt n :=
  { st with active := st.active.erase v }

/-- Index 65 (the `jge` after `cmp (ptn + 4 v), r15d`): `active` without `v`, `r9` the code
`^ 0x6b1d`, `r8 = 4 v`, `rdx = &ptn[v]`, the flags of `level - ptn[v]`. -/
structure D65 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int) (v : Nat)
    (t : MachineData) : Prop where
  at_ : At E (stA st v) (w &&& ~~~bitAt v) b t
  lev : LevelR15 E t
  rdi : t.regs.rdi.toBitVec = BitVec.ofNat 64 v
  rcx : t.regs.rcx.toBitVec = BitVec.ofNat 64 v
  r8 : t.regs.r8.toBitVec = BitVec.ofNat 64 (4 * v)
  r9 : t.regs.r9.toBitVec = BitVec.ofNat 64 st.longcode ^^^ 0x6b1d#64
  rdx : t.regs.rdx.toBitVec = cellAddr 4 E.pp v
  sf : t.status.sf = decide (E.level < st.ptn[v]!)
  of : t.status.of = false

section G
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
theorem blkA {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (hat : At E st w b s) (hh : st.hint < n) (hn : n ≤ 64)
    (hrax : s.regs.rax.toBitVec = bitAt st.hint) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => (t.pc = refine1Prog.toExecutable.addrOf 54 ∧ st.active.mem st.hint = true ∧
          At E st w b t.data ∧ t.data.regs.r15 = s.regs.r15 ∧ PickR w st.hint t.data) ∨
        (t.pc = refine1Prog.toExecutable.addrOf 509 ∧ st.active.mem st.hint = false ∧
          At E st w b t.data ∧ t.data.regs.r15 = s.regs.r15 ∧
          t.data.regs.rcx.toBitVec = BitVec.ofNat 64 st.hint))
      ⟨s, refine1Prog.toExecutable.addrOf 47⟩ := by
  obtain ⟨F1, h1⟩ := hat.mem.pactArg
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    simp only [Int64.reduceToInt]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨F2, h2⟩ := hat.mem.slot .hint
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨F3, h3⟩ := hat.mem.act
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    kaddr
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  rename_i va _
  have hw : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 w.toInt)) = w := by
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  have hva : va = w &&& bitAt st.hint := by
    simp (config := { zetaDelta := true }) only [hw, hrax, ofNat_toNat_shr0, BitVec.setWidth_eq]
  clear_value va; subst hva
  have hh64 : st.hint < 64 := by omega
  rw [Iso.and_bitAt hh64, act_mem hat.act hh64]
  have hrcx := ofInt32_hint hat.scal (by omega)
  cases hm : st.active.mem st.hint
  · simp only [Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inr ⟨by trivial, by trivial, hat.congr rfl rfl rfl rfl, rfl, ?_⟩)
    exact hrcx
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inl ⟨by trivial, by trivial, hat.congr rfl rfl rfl rfl, rfl, ?_, ?_, hrax, hw⟩)
    · exact hrcx
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.signExtend 64
        (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes FrameF.hint.width
          (b FrameF.hint))))).toNat).toNat)) = _
      rw [hrcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega

set_option maxHeartbeats 10000000 in
theorem blkD1 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (v : Nat) (hat : At E st w b s) (hpk : PickR w v s) (hv : v < n)
    (hn : n ≤ 64) (hlev : LevelR15 E s) (hinv : StInv n E.level st) (hlv : E.level < 2147483648) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 65 ∧ D65 E st w b v t.data)
      ⟨s, refine1Prog.toExecutable.addrOf 54⟩ := by
  obtain ⟨F1, h1⟩ := hat.mem.pactArg
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    simp only [Int64.reduceToInt]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  obtain ⟨F2, h2⟩ := hat.mem.slot .code
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  refine ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = w &&& ~~~bitAt v := by
    subst hs1
    simp (config := { zetaDelta := true }) only [hpk.rax, hpk.rdx, ofNat_toNat_shr0, BitVec.setWidth_eq]
    exact BitVec.and_comm _ _
  have hrsi : s1.regs.rsi.toBitVec = E.pact := by
    subst hs1
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 _)) = _
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hr9 : s1.regs.r9.toBitVec = BitVec.ofNat 64 st.longcode := by
    subst hs1
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes FrameF.code.width (b FrameF.code))) = _
    rw [show FrameF.code.width = 8 from rfl, Track4.ofInt_ofBytes_toBytes 64 8 rfl, hat.scal.code]
  have hr8 : s1.regs.r8.toBitVec = BitVec.ofNat 64 (4 * v) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, hpk.rcx, ofNat_toNat_u64,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero,
      BitVec.add_zero, BitVec.zero_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    norm_cast
    simp only [Int.toNat_natCast]
    omega
  have hs1r : s1.regs.rcx = s.regs.rcx ∧ s1.regs.rdi = s.regs.rdi ∧ s1.regs.r15 = s.regs.r15 ∧
      s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.dmem = s.dmem ∧ s1.rom = s.rom := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hat1 : At E st w b s1 := hat.congr hs1r.2.2.2.2.2.1 hs1r.2.2.2.1 hs1r.2.2.2.2.1
    hs1r.2.2.2.2.2.2
  clear hs1
  obtain ⟨F4, h4⟩ := hat1.mem.act
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    kaddr
    exact hrsi.symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [hrsi, hrax]
  have hm2 := hat1.mem.setAct (w &&& ~~~bitAt v)
  have hab2 := hat1.base.rom.2.store h4 (Int.toBytes_length _ _) (w &&& ~~~bitAt v).toInt
  generalize Mem.storeInt s1.dmem E.pact 8 (w &&& ~~~bitAt v).toInt = dm2 at hm2 hab2 ⊢
  obtain ⟨F5, h5⟩ := (show MemAt E b (Body E st (w &&& ~~~bitAt v)) { s1 with dmem := dm2 } from hm2).slot .ptn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h5 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hs1r.2.2.2.1, hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  have hv' : v < n := hv
  obtain ⟨F6, h6⟩ := (show MemAt E b (Body E st (w &&& ~~~bitAt v)) { s1 with dmem := dm2 } from hm2).ptn hv'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h6 ?_
    kaddr
    rw [show FrameF.ptn.width = 8 from rfl, Track4.ofInt_ofBytes_toBytes 64 8 rfl, hat.slots.ptn,
      hr8, cellAddr, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vx _ vd vst
  have hvx : vx = BitVec.ofNat 64 st.longcode ^^^ 0x6b1d#64 := by
    simp (config := { zetaDelta := true }) only [hr9, ofNat_toNat_shr0, BitVec.setWidth_eq]
  have hL : BitVec.ofNat 32 s1.regs.r15.toNat = BitVec.ofNat 32 E.level := by
    rw [← hlev, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hs1r.2.2.1]
  have hP : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt st.ptn v))) =
      BitVec.ofNat 32 st.ptn[v]! := by
    rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
  have hPs : st.ptn[v]! < 2 ^ 31 := hinv.ptnSmall v hv
  have hvd : vd = BitVec.ofNat 32 E.level - BitVec.ofNat 32 st.ptn[v]! := by
    simp (config := { zetaDelta := true }) only [hL, hP]
  obtain ⟨hf1, hf2, hf3⟩ := sub_flags E.level st.ptn[v]! hlv hPs
  have hsf : vst.sf = decide (E.level < st.ptn[v]!) := by
    simp (config := { zetaDelta := true }) only [hvd]; exact hf1
  have hof : vst.of = false := by
    simp (config := { zetaDelta := true }) only [hvd, hL, hP]; exact hf2
  clear_value vst vd vx
  refine ckpt fun s2 hs2 => ?_
  have e2 : s2.regs.rdi = s1.regs.rdi ∧ s2.regs.rcx = s1.regs.rcx ∧ s2.regs.r8 = s1.regs.r8 ∧
      s2.regs.r15 = s1.regs.r15 ∧ s2.regs.rsp = s1.regs.rsp ∧ s2.df = s1.df ∧ s2.rom = s1.rom ∧
      s2.dmem = dm2 ∧ s2.regs.r9.toBitVec = vx ∧ s2.status = vst := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrdx2 : s2.regs.rdx.toBitVec = cellAddr 4 E.pp v := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero,
      ofNat_toNat_bv]
    rw [show FrameF.ptn.width = 8 from rfl, Track4.ofInt_ofBytes_toBytes 64 8 rfl, hat.slots.ptn,
      hr8, cellAddr, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]
  clear hs2
  have hv64 : v < 64 := by omega
  refine .done _ ⟨by first | trivial | rfl, ?_, LevelR15.congr hlev (by rw [e2.2.2.2.1, hs1r.2.2.1]),
    by rw [e2.1, hs1r.2.1]; exact hpk.rdi, by rw [e2.2.1, hs1r.1]; exact hpk.rcx,
    by rw [e2.2.2.1]; exact hr8, by rw [e2.2.2.2.2.2.2.2.2.1]; exact hvx, hrdx2,
    by rw [e2.2.2.2.2.2.2.2.2.2]; exact hsf, by rw [e2.2.2.2.2.2.2.2.2.2]; exact hof⟩
  exact At.mk' (by rw [e2.2.2.2.2.1, hs1r.2.2.2.1]; exact hat.base.rsp)
    (by rw [e2.2.2.2.2.2.1, hs1r.2.2.2.2.1]; exact hat.base.df)
    (by rw [e2.2.2.2.2.2.2.1, hs1r.2.2.2.2.2.2]; exact hat.base.rom.1)
    (by rw [e2.2.2.2.2.2.2.2.1]; exact hab2) hat.slots ⟨hat.scal.code, hat.scal.hint, hat.scal.maxpos⟩ (setRep_erase hat.act hv64)
    (by unfold MemAt; rw [e2.2.2.2.2.2.2.2.1]; exact hm2)

set_option maxHeartbeats 10000000 in
/-- The trivial splitter: `jge` taken, the code `mash(code, 2 v)` stored, to `L408df7`. -/
theorem blkT {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (v : Nat) (hd : D65 E st w b v s) (hv : v < n) (hn : n ≤ 64)
    (hpv : st.ptn[v]! ≤ E.level)
    (hinv : StInv n E.level st) (hnc : st.numcells < n) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 389 ∧ TrivEntry E (stS st v v) v t.data)
      ⟨s, refine1Prog.toExecutable.addrOf 65⟩ := by
  sym => kstep 1; tactic =>
  simp only [hd.sf, hd.of, show decide (E.level < st.ptn[v]!) = false from by simp; omega,
    show (false == false) = true from rfl, ↓reduceIte]
  sym => kstep 0; tactic =>
  sym => kstep 2; tactic =>
  rename_i vc _
  have hvc : BitVec.setWidth 64 vc = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + v)) := by
    simp (config := { zetaDelta := true }) only [hd.r9, hd.rdi, address_size, ofNat_toNat_u64,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_disp_zero,
      BitVec.add_zero, ofNat_toNat_shr0]
    rw [BitVec.ofInt_toInt, show BitVec.ofNat 64 v * BitVec.ofInt 64 ((2 : Nat) : Int) =
      BitVec.ofNat 64 (v + v) by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
        norm_cast; simp only [Int.toNat_natCast]; omega]
    exact mash_bv _ _ hinv.code (by omega)
  clear_value vc
  obtain ⟨F7, h7⟩ := hd.at_.mem.slot .code
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h7 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hd.at_.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 8 _ = dm3
  have hdm' : dm3 = Mem.storeInt s.dmem (E.a + BitVec.ofNat 64 FrameF.code.off) FrameF.code.width
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + v))).toInt := by
    rw [← hdm, hvc]
    congr 1
    all_goals first
      | (simp only [ofNat_toNat_bv]; done)
      | (kaddr; simp only [Int64.reduceToInt, FrameF.off]; rw [hd.at_.base.rsp]; bv_omega)
  refine ckpt fun s3 hs3 => ?_
  have e3 : s3.regs.rsp = s.regs.rsp ∧ s3.df = s.df ∧ s3.rom = s.rom ∧ s3.dmem = dm3 ∧
      s3.regs.r8 = s.regs.r8 ∧ s3.regs.r15 = s.regs.r15 := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hdm'] at e3
  clear hs3
  have hm3 := hd.at_.mem.setSlot .code
    (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + v))).toInt
  have hab3 := hd.at_.base.rom.2.store h7 (Int.toBytes_length _ _)
    (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + v))).toInt
  have hv64 : v < 64 := by omega
  have hA : At E (stS st v v) (w &&& ~~~bitAt v)
      (setF b .code (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + v))).toInt) s3 :=
    At.mk' (by rw [e3.1]; exact hd.at_.base.rsp) (by rw [e3.2.1]; exact hd.at_.base.df)
      (by rw [e3.2.2.1]; exact hd.at_.base.rom.1)
      (by rw [e3.2.2.2.1]; exact hab3)
      (hd.at_.slots.set _ (by decide))
      (hd.at_.scal.setCode _ rfl rfl rfl) hd.at_.act
      (by unfold MemAt; rw [e3.2.2.2.1]; exact hm3)
  exact .done _ ⟨by first | trivial | rfl, _, _, hA,
    LevelR15.congr hd.lev e3.2.2.2.2.2, hinv.stS _ _, hnc, hv,
    cellEnd_eq (Nat.le_refl _) (by show v < st.ptn.size; rw [hinv.ok.ptnSize]; exact hv) hpv
      (fun k h1 h2 => by omega),
    by rw [e3.2.2.2.2.1]; exact hd.r8⟩

end G
end Track4.Fn.Refine1
