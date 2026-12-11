import RefinePicker
import NautyVerified.Spec.RefineFuel

namespace NautyVerified.Standalone.RefineController
open Hex.GraphIso.Nauty Std Kraken.X64.Parser
open NautyVerified.Standalone.Picker
local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout
set_option maxRecDepth 12000

/-- Physical layout of the persistent objects available at the loop header. -/
structure Objects where
  n : Nat
  lab : BitVec 64
  ptn : BitVec 64
  active : UInt64
  cells : BitVec 64
  frame : BitVec 64

def frameSlot (o : Objects) (off : Int) := o.frame + BitVec.ofInt 64 off

/-- The native loop keeps the current code in r14; the set and permutation live in memory.
    maxpos is local to a nontrivial split and is initialized when that split begins. -/
structure AtHeader (o : Objects) (level : Nat) (s : MachineData) (st : RefineSt o.n) : Prop where
  num : s.regs.r15 = .ofNat o.n
  code : s.regs.r14 = .ofNat st.longcode
  labReg : s.regs.rbx.toBitVec = o.lab
  ptnReg : s.regs.r12.toBitVec = o.ptn
  activeReg : s.regs.r13 = o.active
  frameReg : s.regs.rbp.toBitVec = o.frame
  lab : LabelsAt s.dmem o.lab st.lab
  ptn : LabelsAt s.dmem o.ptn st.ptn
  active : DenseRowAt s.dmem o.active ((o.n+63)/64) st.active
  cellPtr : Mem.loadInt s.dmem (frameSlot o (-56)) 8 = some (o.cells.toNat : Int)
  cellValue : Mem.loadInt s.dmem o.cells 4 = some (st.numcells : Int)
  hint : Mem.loadInt s.dmem (frameSlot o (-72)) 4 = some (st.hint : Int)
  levelSlot : Mem.loadInt s.dmem (frameSlot o (-68)) 4 = some (level : Int)

theorem stable_after_regs (h : AtHeader o level s st) (t : MachineData)
    (frame : preserved t.regs = preserved s.regs) (mem : t.dmem = s.dmem) : AtHeader o level t st := by
  have r (f : Reg64s → UInt64) := congrArg f frame
  obtain ⟨tr,zm,status,df,tm⟩ := t
  dsimp only at mem
  subst tm
  exact ⟨(r Reg64s.r15).trans h.num,(r Reg64s.r14).trans h.code,
    (congrArg UInt64.toBitVec (r Reg64s.rbx)).trans h.labReg,
    (congrArg UInt64.toBitVec (r Reg64s.r12)).trans h.ptnReg,
    (r Reg64s.r13).trans h.activeReg,(congrArg UInt64.toBitVec (r Reg64s.rbp)).trans h.frameReg,
    h.lab,h.ptn,h.active,h.cellPtr,h.cellValue,h.hint,h.levelSlot⟩

/-- The native number-of-cells and active-set guards retain the loop's representation
    and establish the reference's exact stop/step decision. -/
theorem header_guard (h : AtHeader o level s st) (hint : st.hint < o.n) (fit : o.n < 2^32)
    (cells : st.numcells < 2^32) :
    NontrivialAt 55 s fun t =>
      selected t (if st.numcells < o.n then pickSplit st.active st.hint else none) ∧
      AtHeader o level t.data st := by
  apply eventually_weaken _ _ _ _ _ (linked_outer_pick s st.active st.numcells st.hint o.cells
    (by rw [h.frameReg];exact h.cellPtr) h.cellValue (by rw [h.frameReg];exact h.hint)
    h.num hint fit cells (by rw [h.activeReg];exact h.active))
  rintro t ⟨sel,regs,mem⟩
  exact ⟨sel, stable_after_regs h _ regs mem⟩

/-- One induction over the well-founded reference fuel. The remaining machine obligation
    is exactly the splitter pass, from the selected bit to the next native loop header. -/
theorem loop_of_pass (o : Objects) (level : Nat) (ctx : Ctx o.n)
    (inv : RefineSt o.n → Prop) (layout : MachineData → RefineSt o.n → Prop)
    (unchanged : ∀ s t st, preserved t.regs = preserved s.regs → t.dmem = s.dmem → layout s st → layout t st)
    (fit : o.n < 2^32)
    (bounds : ∀ st, inv st → st.hint < o.n ∧ st.numcells < 2^32)
    (pass : ∀ st i (s : MachineData), inv st → st.numcells < o.n → pickSplit st.active st.hint = some i →
      selected ⟨s, nontrivialExe.addrOf 78⟩ (some i) → AtHeader o level s st → layout s st →
      NontrivialAt 78 s fun t => t.pc = nontrivialExe.addrOf 55 ∧
        AtHeader o level t.data (refineStep ctx level i st) ∧ inv (refineStep ctx level i st) ∧ layout t.data (refineStep ctx level i st))
    (st : RefineSt o.n) (s : MachineData) (h : AtHeader o level s st) (valid : inv st) (physical : layout s st) :
    NontrivialAt 55 s fun t => t.pc = nontrivialExe.addrOf 350 ∧
      AtHeader o level t.data (refineLoop ctx level (4*o.n+8) st) ∧ layout t.data (refineLoop ctx level (4*o.n+8) st) := by
  suffices all : ∀ F st s, NautyVerified.Spec.refineFuel st < F → AtHeader o level s st → inv st → layout s st →
      NontrivialAt 55 s fun t => t.pc = nontrivialExe.addrOf 350 ∧ AtHeader o level t.data (refineLoop ctx level F st) ∧ layout t.data (refineLoop ctx level F st) from
    all _ _ _ (NautyVerified.Spec.refineFuel_lt_init st) h valid physical
  intro F
  induction F with
  | zero => intro _ _ small; omega
  | succ F ih =>
    intro st s budget atHeader valid physical
    obtain ⟨hint,cells⟩ := bounds st valid
    apply eventually_trans _ _ _ _ (linked_outer_pick s st.active st.numcells st.hint o.cells
      (by rw [atHeader.frameReg];exact atHeader.cellPtr) atHeader.cellValue (by rw [atHeader.frameReg];exact atHeader.hint)
      atHeader.num hint fit cells (by rw [atHeader.activeReg];exact atHeader.active))
    rintro ⟨b,pc⟩ ⟨sel,br,bm⟩
    dsimp only at sel br bm
    have header := stable_after_regs atHeader b br bm
    have represented := unchanged s b st br bm physical
    by_cases more : st.numcells < o.n
    · rw [ite_eq_left more] at sel
      cases picked : pickSplit st.active st.hint with
      | none =>
        rw [picked] at sel
        apply Eventually.done
        rw [refineLoop,ite_eq_left more,picked]
        exact ⟨sel,header,represented⟩
      | some i =>
        rw [picked] at sel
        obtain ⟨loc,ix,dx,ar⟩ := sel
        dsimp only at loc
        subst pc
        apply eventually_trans _ _ _ _ (pass st i b valid more picked ⟨rfl,ix,dx,ar⟩ header represented)
        rintro ⟨c,pc⟩ ⟨loc,rep,valid',phys'⟩
        dsimp only at loc rep valid' phys'
        subst pc
        have decrease := NautyVerified.Spec.refineFuel_step ctx level more picked
        rw [refineLoop,ite_eq_left more,picked]
        exact ih _ _ (by omega) rep valid' phys'
    · rw [ite_eq_right more] at sel
      apply Eventually.done
      rw [refineLoop,ite_eq_right more]
      exact ⟨sel,header,represented⟩

/-- Values saved at function entry, indexed by their positions relative to rbp. -/
structure SavedCaller (s : MachineData) (caller : Reg64s) (ra : Int64) : Prop where
  r15 : Mem.loadInt s.dmem (s.regs.rbp - 40).toBitVec 8 = some (caller.r15.toNat : Int)
  r14 : Mem.loadInt s.dmem (s.regs.rbp - 32).toBitVec 8 = some (caller.r14.toNat : Int)
  r13 : Mem.loadInt s.dmem (s.regs.rbp - 24).toBitVec 8 = some (caller.r13.toNat : Int)
  r12 : Mem.loadInt s.dmem (s.regs.rbp - 16).toBitVec 8 = some (caller.r12.toNat : Int)
  rbx : Mem.loadInt s.dmem (s.regs.rbp - 8).toBitVec 8 = some (caller.rbx.toNat : Int)
  rbp : Mem.loadInt s.dmem s.regs.rbp.toBitVec 8 = some (caller.rbp.toNat : Int)
  ret : Mem.loadInt s.dmem (s.regs.rbp+8).toBitVec 8 = some (ra.toBitVec.toNat : Int)

private theorem restore_sp (s : MachineData) {P : MachineState → Prop}
    (go : NontrivialAt 362 {s with regs := {s.regs with rsp := s.regs.rbp - 40}} P) :
    NontrivialAt 361 s P := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits,
      BitVec.setWidth_eq,BitVec.ofInt_toInt,BitVec.ofNat_uInt64ToNat,BitVec.add_zero,
      show BitVec.ofInt 64 0 = 0#64 by rfl, show (-40 : Int64).toInt = -40 by decide,
      show BitVec.ofInt 64 (-40 : Int) = -40#64 by rfl, ← BitVec.sub_eq_add_neg]
    exact go

private theorem pop_r15 (s : MachineData) (v : UInt64) {P : MachineState → Prop}
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (v.toNat : Int))
    (go : NontrivialAt 363 {s with regs := {s.regs with r15 := v, rsp := s.regs.rsp+8}} P) :
    NontrivialAt 362 s P := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load,Kraken.Effects.All_require_read_access,
      Width.bytes,read,Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_uInt64ToNat,Width.bits]
    exact go

private theorem pop_r14 (s : MachineData) (v : UInt64) {P : MachineState → Prop}
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (v.toNat : Int))
    (go : NontrivialAt 364 {s with regs := {s.regs with r14 := v, rsp := s.regs.rsp+8}} P) :
    NontrivialAt 363 s P := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load,Kraken.Effects.All_require_read_access,
      Width.bytes,read,Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_uInt64ToNat,Width.bits]
    exact go

private theorem pop_r13 (s : MachineData) (v : UInt64) {P : MachineState → Prop}
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (v.toNat : Int))
    (go : NontrivialAt 365 {s with regs := {s.regs with r13 := v, rsp := s.regs.rsp+8}} P) :
    NontrivialAt 364 s P := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load,Kraken.Effects.All_require_read_access,
      Width.bytes,read,Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_uInt64ToNat,Width.bits]
    exact go

private theorem pop_r12 (s : MachineData) (v : UInt64) {P : MachineState → Prop}
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (v.toNat : Int))
    (go : NontrivialAt 366 {s with regs := {s.regs with r12 := v, rsp := s.regs.rsp+8}} P) :
    NontrivialAt 365 s P := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load,Kraken.Effects.All_require_read_access,
      Width.bytes,read,Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_uInt64ToNat,Width.bits]
    exact go

private theorem pop_rbx (s : MachineData) (v : UInt64) {P : MachineState → Prop}
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (v.toNat : Int))
    (go : NontrivialAt 367 {s with regs := {s.regs with rbx := v, rsp := s.regs.rsp+8}} P) :
    NontrivialAt 366 s P := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load,Kraken.Effects.All_require_read_access,
      Width.bytes,read,Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_uInt64ToNat,Width.bits]
    exact go

private theorem pop_rbp (s : MachineData) (v : UInt64) {P : MachineState → Prop}
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (v.toNat : Int))
    (go : NontrivialAt 368 {s with regs := {s.regs with rbp := v, rsp := s.regs.rsp+8}} P) :
    NontrivialAt 367 s P := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load,Kraken.Effects.All_require_read_access,
      Width.bytes,read,Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_uInt64ToNat,Width.bits]
    exact go

private theorem return_from_frame (s : MachineData) (ra : Int64)
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    NontrivialAt 368 s fun t => t.pc = ra ∧ t.data.regs = {s.regs with rsp := s.regs.rsp+8} ∧ t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load,Kraken.Effects.All_require_read_access,
      Width.bytes,read,Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat,Width.bits,BitVec.setWidth_eq]
    exact Eventually.done _ ⟨by simp,rfl,rfl⟩

theorem leave (s : MachineData) (caller : Reg64s) (ra : Int64) (saved : SavedCaller s caller ra) :
    NontrivialAt 361 s fun t => t.pc = ra ∧ t.data.regs = {s.regs with
      rbx := caller.rbx, r12 := caller.r12, r13 := caller.r13, r14 := caller.r14, r15 := caller.r15,
      rbp := caller.rbp, rsp := s.regs.rbp + 16} ∧ t.data.dmem = s.dmem := by
  have sp32 : s.regs.rbp - 40 + 8 = s.regs.rbp - 32 := by bv_decide
  have sp24 : s.regs.rbp - 32 + 8 = s.regs.rbp - 24 := by bv_decide
  have sp16 : s.regs.rbp - 24 + 8 = s.regs.rbp - 16 := by bv_decide
  have sp8 : s.regs.rbp - 16 + 8 = s.regs.rbp - 8 := by bv_decide
  have sp0 : s.regs.rbp - 8 + 8 = s.regs.rbp := by bv_decide
  apply restore_sp
  apply pop_r15 _ caller.r15
  · simpa only [] using saved.r15
  apply pop_r14 _ caller.r14
  · simpa only [sp32] using saved.r14
  apply pop_r13 _ caller.r13
  · simpa only [sp32,sp24] using saved.r13
  apply pop_r12 _ caller.r12
  · simpa only [sp32,sp24,sp16] using saved.r12
  apply pop_rbx _ caller.rbx
  · simpa only [sp32,sp24,sp16,sp8] using saved.rbx
  apply pop_rbp _ caller.rbp
  · simpa only [sp32,sp24,sp16,sp8,sp0] using saved.rbp
  apply eventually_weaken _ _ _ _ _ (return_from_frame _ ra (by simpa only [sp32,sp24,sp16,sp8,sp0] using saved.ret))
  rintro t ⟨pc,rg,mem⟩
  refine ⟨pc,?_,mem⟩
  rw [rg]
  simp only [sp32,sp24,sp16,sp8,sp0]
  have : s.regs.rbp + 8 + 8 = s.regs.rbp + 16 := by bv_decide
  simp only [this]


private theorem compute_mash (s : MachineData) (code cells : Nat) (ptr : BitVec 64)
    (cc : s.regs.r14 = .ofNat code) (cf : code < 2^32) (nf : cells < 2^32)
    (num : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-56)) 8 = some (ptr.toNat : Int))
    (read : Mem.loadInt s.dmem ptr 4 = some (cells : Int)) :
    NontrivialAt 350 s fun t => t.pc = nontrivialExe.addrOf 355 ∧
      t.data.regs = {s.regs with rax := .ofBitVec ptr,r14 := .ofNat (mash code cells)} ∧ t.data.dmem = s.dmem := by
  apply step_at (p := splitProgram ++ refineProgram) (k := 350) (d := .label "L47c") rfl
  change NontrivialAt 351 s _
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
      show BitVec.ofInt 64 0 = 0#64 by rfl, show (-56 : Int64).toInt = -56 by decide,
      MachineData.load, Kraken.Effects.All_require_read_access, num,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All, Nat.shiftRight_zero]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      intros
      sym => kstep 1; tactic =>
        simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
          BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
          show BitVec.ofInt 64 0 = 0#64 by rfl, show (0 : Int64).toInt = 0 by decide,
          MachineData.load, Kraken.Effects.All_require_read_access, read,
          BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All, Nat.shiftRight_zero]
        sym => kstep 1; tactic =>
          simp (config := {zetaDelta := true}) [Kraken.Effects.All]
          intros
          apply Eventually.done
          refine ⟨rfl,?_,rfl⟩
          simp (config := {zetaDelta := true}) [cc, mash, Nat.mod_eq_of_lt cf, Nat.mod_eq_of_lt nf,
            Nat.mod_eq_of_lt (by omega : code < 2^64),Nat.mod_eq_of_lt (by omega : cells < 2^64)]
          apply UInt64.toBitVec_inj.mp
          apply BitVec.eq_of_toNat_eq
          change ((_ &&& _ : BitVec 64).toNat) =
            (((BitVec.ofNat 64 code ^^^ 27421#64) + BitVec.ofNat 64 cells) &&& 32767#64).toNat
          simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_add,BitVec.toNat_xor,
            Nat.mod_eq_of_lt (by omega : cells<2^64),Nat.mod_eq_of_lt (by omega : code<2^64)]
          change (cells+(code ^^^ 27421))%2^32%2^64%2^32%2^64 &&& 32767 =
            (((code ^^^ 27421)+cells)%2^64 &&& 32767)
          rw [show (32767 : Nat) = 2^15-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
            Nat.and_two_pow_sub_one_eq_mod]
          omega

private theorem cleanup_mash (s : MachineData) (v : Nat) (val : s.regs.r14 = .ofNat v) (fit : v ≤ 32767) :
    NontrivialAt 355 s fun t => t.pc = nontrivialExe.addrOf 358 ∧
      t.data.regs = {s.regs with r14 := .ofNat (cleanup v)} ∧ t.data.dmem = s.dmem := by
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    apply nontrivialBranch (k := 356) (cc := .ne) (label := "L49d") _ rfl (dest := 358) rfl
    have test : (BitVec.ofNat 32 v - 32767#32 = 0#32) ↔ v=32767 := by
      rw [show (BitVec.ofNat 32 v - 32767#32 = 0#32) ↔ BitVec.ofNat 32 v = 32767#32 by bv_omega]
      constructor
      · intro e
        have e := congrArg BitVec.toNat e
        simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : v < 2^32)] at e
        exact e
      · rintro rfl;rfl
    simp (config := {zetaDelta := true}) only [CondCode.interp,val,UInt64.toNat_ofNat',Nat.shiftRight_zero,
      BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : v<2^64),
      show (UInt64.ofNat v).toBitVec = BitVec.ofNat 64 v by rfl, show BitVec.ofInt 32 (32767 : Int64).toInt = 32767#32 by rfl,
      show BitVec.zero 32 = 0#32 by rfl,Bool.not_eq_true',beq_eq_false_iff_ne, test]
    by_cases e : v = 32767
    · subst v
      change NontrivialAt 357 _ _
      unfold NontrivialAt
      sym => kstep 1; tactic =>
        simp (config := {zetaDelta := true}) [Kraken.Effects.All]
        intros
        apply Eventually.done
        exact ⟨rfl,rfl,rfl⟩
    · have clean : cleanup v = v := Nat.mod_eq_of_lt (by omega)
      simp [e,clean,test]
      apply Eventually.done
      exact ⟨rfl,by rw [← val],rfl⟩


private theorem store_code (s : MachineData) (v : Nat) (ptr : BitVec 64) (old : Int)
    (val : s.regs.r14 = .ofNat v) (fit : v < 2^31)
    (dest : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + 24#64) 8 = some (ptr.toNat : Int))
    (access : Mem.loadInt s.dmem ptr 4 = some old) :
    NontrivialAt 358 s fun t => t.pc = nontrivialExe.addrOf 361 ∧
      t.data.regs = {s.regs with rax := .ofBitVec ptr} ∧ t.data.dmem = Mem.storeInt s.dmem ptr 4 (v : Int) := by
  have signed : (BitVec.ofNat 32 v).toInt = (v : Int) := by
    rw [← BitVec.ofInt_natCast]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  apply step_at (p := splitProgram ++ refineProgram) (k := 358) (d := .label "L49d") rfl
  change NontrivialAt 359 s _
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size,Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
      show BitVec.ofInt 64 0 = 0#64 by rfl, show BitVec.ofInt 64 (24 : Int64).toInt = 24#64 by rfl,
      MachineData.load, Kraken.Effects.All_require_read_access, dest,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All,Nat.shiftRight_zero]
    sym => kstep 1; tactic =>
      simp (config := {zetaDelta := true}) only [address_size,Width.bits,Width.bytes,
        BitVec.setWidth_eq,BitVec.ofInt_toInt,BitVec.ofNat_uInt64ToNat,BitVec.add_zero,
        show BitVec.ofInt 64 0 = 0#64 by rfl, show (0 : Int64).toInt = 0 by decide,
        MachineData.store,Kraken.Effects.All_require_write_access,access,Kraken.Effects.All,val,
        UInt64.toNat_ofNat',Nat.shiftRight_zero,BitVec.ofNat_toNat,Nat.mod_eq_of_lt (by omega : v<2^64),signed]
      apply Eventually.done
      exact ⟨rfl,rfl,rfl⟩

theorem finish (s : MachineData) (caller : Reg64s) (ra : Int64) (code cells : Nat) (ptr out : BitVec 64) (old : Int)
    (codeAt : s.regs.r14 = .ofNat code) (codeFit : code < 2^32) (size : cells < 2^32)
    (num : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 (-56)) 8 = some (ptr.toNat : Int))
    (read : Mem.loadInt s.dmem ptr 4 = some (cells : Int))
    (dest : Mem.loadInt s.dmem (s.regs.rbp.toBitVec + 24#64) 8 = some (out.toNat : Int))
    (access : Mem.loadInt s.dmem out 4 = some old)
    (frame : SavedCaller s caller ra)
    (apart : ∀ off ∈ [(-40 : Int),-32,-24,-16,-8,0,8], ByteDisjoint (s.regs.rbp.toBitVec + BitVec.ofInt 64 off) 8 out 4) :
    let result := cleanup (mash code cells)
    NontrivialAt 350 s fun t => t.pc = ra ∧
      t.data.regs.rbp = caller.rbp ∧ t.data.regs.rbx = caller.rbx ∧
      t.data.regs.r12 = caller.r12 ∧ t.data.regs.r13 = caller.r13 ∧
      t.data.regs.r14 = caller.r14 ∧ t.data.regs.r15 = caller.r15 ∧
      t.data.regs.rsp = s.regs.rbp+16 ∧ t.data.dmem = Mem.storeInt s.dmem out 4 (result : Int) ∧
      Mem.loadInt t.data.dmem out 4 = some (result : Int) := by
  dsimp only
  have small : mash code cells ≤ 32767 := Nat.and_le_right ..
  have fit : cleanup (mash code cells) < 2^31 := by unfold cleanup;omega
  apply eventually_trans _ _ _ _ (compute_mash s code cells ptr codeAt codeFit size num read)
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  subst pc
  apply eventually_trans _ _ _ _ (cleanup_mash b (mash code cells) (by rw [br]) small)
  rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
  dsimp only at loc cr cm
  subst pc
  apply eventually_trans _ _ _ _ (store_code c _ out old (by rw [cr]) fit (by rw [cm,bm,cr,br];exact dest)
    (by rw [cm,bm];exact access))
  rintro ⟨d,pc⟩ ⟨loc,dr,dm⟩
  dsimp only at loc dr dm
  subst pc
  have dframe : d.regs.rbp = s.regs.rbp := by rw [dr,cr,br]
  rw [cm,bm] at dm
  have away (off : Int) (h : off ∈ [(-40 : Int),-32,-24,-16,-8,0,8]) :
      Mem.loadInt d.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 off) 8 =
      Mem.loadInt s.dmem (s.regs.rbp.toBitVec + BitVec.ofInt 64 off) 8 := by
    rw [dm,load_store_other _ _ _ _ _ _ (apart off h)]
  have saved : SavedCaller d caller ra := by
    constructor
    · rw [dframe]
      have h := away (-40) (by decide)
      have hh : s.regs.rbp.toBitVec + BitVec.ofInt 64 (-40) = (s.regs.rbp - 40).toBitVec := by bv_decide
      rw [hh] at h
      exact h.trans frame.r15
    · rw [dframe]
      have h := away (-32) (by decide)
      have hh : s.regs.rbp.toBitVec + BitVec.ofInt 64 (-32) = (s.regs.rbp - 32).toBitVec := by bv_decide
      rw [hh] at h
      exact h.trans frame.r14
    · rw [dframe]
      have h := away (-24) (by decide)
      have hh : s.regs.rbp.toBitVec + BitVec.ofInt 64 (-24) = (s.regs.rbp - 24).toBitVec := by bv_decide
      rw [hh] at h
      exact h.trans frame.r13
    · rw [dframe]
      have h := away (-16) (by decide)
      have hh : s.regs.rbp.toBitVec + BitVec.ofInt 64 (-16) = (s.regs.rbp - 16).toBitVec := by bv_decide
      rw [hh] at h
      exact h.trans frame.r12
    · rw [dframe]
      have h := away (-8) (by decide)
      have hh : s.regs.rbp.toBitVec + BitVec.ofInt 64 (-8) = (s.regs.rbp - 8).toBitVec := by bv_decide
      rw [hh] at h
      exact h.trans frame.rbx
    · rw [dframe]
      have h := away (0) (by decide)
      simpa [show BitVec.ofInt 64 0 = 0#64 by rfl] using h.trans (by simpa using frame.rbp)
    · rw [dframe]
      have h := away (8) (by decide)
      simpa [show BitVec.ofInt 64 8 = 8#64 by rfl] using h.trans (by simpa using frame.ret)
  apply eventually_weaken _ _ _ _ _ (leave d caller ra saved)
  rintro t ⟨pc,regs,mem⟩
  rw [mem,dm,regs]
  refine ⟨pc,rfl,rfl,rfl,rfl,rfl,rfl,by rw [dframe],rfl,?_⟩
  apply load_store_same _ _ _ _ (by decide) (by omega) (by omega)


end NautyVerified.Standalone.RefineController
