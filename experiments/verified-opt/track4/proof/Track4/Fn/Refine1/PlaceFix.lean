import Track4.Fn.Refine1.PlaceScalar

/-!
# The active-set fix (`L408d43`, indices 346–359)

If `cell1` was not active: `*active = (*active | bit[cell1]) & ~bit[maxpos]` (`nontrivialFix`).
Then `cell1 = cell2` in the frame (index 359), and index 360 is reached.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

section Rom
variable [WellFormedLayout refine1Prog]
use_load_rom

/-- Index 348: `rax = bit[rax]`. -/
theorem rom348 (E : Env n) (hok : E.Ok) (u : Nat) (hv : u < n) {P : MachineState → Prop}
    (s : MachineData) (hbase : Base E s) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 u)
    (hk : ∀ rax : UInt64, rax.toBitVec = bitAt u →
      Eventually (step1 refine1Prog.toExecutable) P
        ⟨{ s with regs := { s.regs with rax := rax } }, refine1Prog.toExecutable.addrOf 349⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 348⟩ := by
  have hn64 := hok.n64
  sym =>
  kstep 1
  case h_none => tactic =>
    knorm
    rw [hrax, bitA (by omega)]
    exact loadInt_none (by decide) (hbase.rom.2 (8 * u) (by omega))
  case h_rom => tactic =>
    knorm
    rw [hrax, bitA (by omega), hbase.rom.1]
    exact hok.rom u (by omega)
  kstep 0
  tactic =>
  refine hk ⟨BitVec.ofInt 64 (bitsU u)⟩ ?_
  simp only [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Index 354: `rdx = bit[rdx]`. -/
theorem rom354 (E : Env n) (hok : E.Ok) (u : Nat) (hv : u < n) {P : MachineState → Prop}
    (s : MachineData) (hbase : Base E s) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 u)
    (hk : ∀ rdx : UInt64, rdx.toBitVec = bitAt u →
      Eventually (step1 refine1Prog.toExecutable) P
        ⟨{ s with regs := { s.regs with rdx := rdx } }, refine1Prog.toExecutable.addrOf 355⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 354⟩ := by
  have hn64 := hok.n64
  sym =>
  kstep 1
  case h_none => tactic =>
    knorm
    rw [hrdx, bitA (by omega)]
    exact loadInt_none (by decide) (hbase.rom.2 (8 * u) (by omega))
  case h_rom => tactic =>
    knorm
    rw [hrdx, bitA (by omega), hbase.rom.1]
    exact hok.rom u (by omega)
  kstep 0
  tactic =>
  refine hk ⟨BitVec.ofInt 64 (bitsU u)⟩ ?_
  simp only [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Rom

theorem and_bit_zero {w : BitVec 64} {v : Nat} (hv : v < 64) :
    (bitAt v &&& w = 0#64) ↔ w.getMsbD v = false := by
  constructor
  · intro h
    have := congrArg (fun x => x.getMsbD v) h
    simpa [BitVec.getMsbD_and, NautyVerified.Spec.getMsbD_bitAt hv hv] using this
  · intro h
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    simp only [BitVec.getMsbD_and, NautyVerified.Spec.getMsbD_bitAt hv hi, BitVec.getMsbD_zero]
    by_cases e : i = v
    · subst e; simp [h]
    · simp [e]

/-- Index 358 (`L408d79`): everything of `C.st2` but the `cell1` slot. -/
structure F358 (C : PC n) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (s : MachineData) : Prop where
  base : Base C.E s
  mem : MemAt C.E b (Bd C.E (arrInt C.st2.lab) (arrInt C.st2.ptn) C.st2.numcells w C.cnt bk
    (WPc C.E wF)) s
  hb : ∀ f, f ≠ .code → f ≠ .hint → f ≠ .maxpos → b f = C.b0 f
  scal : Scal b C.st2
  act : SetRep (fun _ => w) 1 C.st2.active
  wB : 0 ≤ C.E.nb .workpermSz ∧ (C.E.wpN = 0 ∨
    (0 ≤ C.E.nb .workperm ∧ C.E.nb .workperm + 4 * C.E.wpN ≤ 2 ^ 47))
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2
  r14 : s.regs.r14.toBitVec = C.E.bkp

theorem fin_out (C : PC n) (hC : C.Ok) {b : FrameF → Int} {w : BitVec 64} {bk wF : Nat → Int}
    {s d : MachineData} (h : F358 C b w bk wF s) (v1 : Int) (addr : BitVec 64)
    (hd : d.dmem = s.dmem.storeInt addr 4 v1) (ha : addr = C.E.a + BitVec.ofNat 64 FrameF.cell1.off)
    (hrsp : d.regs.rsp = s.regs.rsp) (hdf : d.df = s.df) (hrom : d.rom = s.rom)
    (hr14 : d.regs.r14 = s.regs.r14) (hv1 : BitVec.ofInt 32 v1 = BitVec.ofNat 32 C.c2) :
    NtCellOut C.E C.ws C.st2 C.c2 d := by
  have hm := h.mem
  subst ha
  refine cellOut_intro C hC (b := setF b .cell1 v1)
    ⟨by rw [hrsp]; exact h.base.rsp, by rw [hdf]; exact h.base.df, by rw [hrom]; exact h.base.rom.1,
      ?_⟩ ?_ ⟨?_, ?_, ?_⟩ h.act (by rw [MemAt, hd]; exact frame_store hm .cell1 v1)
    (fun _ hw => dyn_close (k := 4) h.wB.1 h.wB.2 hw) (by rw [hr14]; exact h.r14) ?_
  · rw [hd]
    exact h.base.rom.2.store (frame_load hm .cell1) (Int.toBytes_length _ _) v1
  · intro f hf
    rw [setF_ne _ _ (fun e => hf (Or.inr (Or.inr (Or.inr e))))]
    exact h.hb f (fun e => hf (Or.inl e)) (fun e => hf (Or.inr (Or.inl e)))
      (fun e => hf (Or.inr (Or.inr (Or.inl e))))
  · rw [setF_ne _ _ (by decide)]; exact h.scal.code
  · rw [setF_ne _ _ (by decide)]; exact h.scal.hint
  · rw [setF_ne _ _ (by decide)]; exact h.scal.maxpos
  · rw [setF_self, hv1]

theorem fix_fields {S : RefineSt n} {c : Nat} {L : Array Nat} {T : RefineSt n}
    (hst : T = Hex.GraphIso.Nauty.nontrivialFix c { S with lab := L }) :
    T.lab = L ∧ T.ptn = S.ptn ∧ T.numcells = S.numcells ∧ T.longcode = S.longcode ∧
      T.hint = S.hint ∧ T.maxpos = S.maxpos ∧
      T.active = if S.active.mem c then S.active else (S.active.insert c).erase S.maxpos := by
  subst hst
  unfold Hex.GraphIso.Nauty.nontrivialFix
  by_cases h : S.active.mem c
  · rw [if_neg (by simp [h]), if_pos h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_pos (by simp [h]), if_neg h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section Blocks
variable [WellFormedLayout refine1Prog]

theorem fin_spec (C : PC n) (hC : C.Ok) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (s : MachineData) (h : F358 C b w bk wF s) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 358⟩ := by
  have hrsp := h.base.rsp
  have hm := h.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cell1) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, fin_out C hC h _ _ rfl ?_ rfl rfl rfl rfl ?_⟩
  · simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  · knorm; exact h.r13

theorem fix_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (L : Array Nat) (s : MachineData)
    (hst : C.st2 = Hex.GraphIso.Nauty.nontrivialFix C.c1 { C.WS with lab := L })
    (h : CB C W b w bk wF (arrInt L) s) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 346⟩ := by
  have hrsp := h.base.rsp
  have hm := h.mem
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hb1x : b .cell1x = C.b0 .cell1x := h.hb _ (by decide) (by decide) (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cell1x) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine rom348 C.E hC.eok C.c1 (by omega) _ ⟨h.base.rsp, h.base.df, h.base.rom⟩
    (by fnorm; rw [hb1x, hC.s1x]) ?_
  intro rax hrax
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = bitAt C.c1 &&& w := by knorm; rw [hrax, h.rsi]
  clear_value v; subst hv
  have hW := h.hW
  subst hW
  obtain ⟨hlab, hptn, hnc, hlc, hhi, hmx, hact⟩ := fix_fields hst
  have hc64 : C.c1 < 64 := by omega
  have hmem := setRep_mem h.act hc64
  have hF : ∀ (w' : BitVec 64) (d : MachineData), SetRep (fun _ => w') 1 C.st2.active →
      Base C.E d → MemAt C.E b (Bd C.E (arrInt L) (arrInt C.WS.ptn) C.WS.numcells w' C.cnt bk
        (WPc C.E wF)) d → d.regs.r13 = s.regs.r13 → d.regs.r14 = s.regs.r14 → F358 C b w' bk wF d := by
    intro w' d ha hbase hmd e13 e14
    exact ⟨hbase, by rw [hlab, hptn, hnc]; exact hmd, h.hb, ⟨by rw [hlc]; exact h.scal.code,
      by rw [hhi]; exact h.scal.hint, by rw [hmx]; exact h.scal.maxpos⟩, ha, h.wB,
      by rw [e13]; exact h.r13, by rw [e14]; exact h.r14⟩
  by_cases hz : bitAt C.c1 &&& w = 0#64
  · have e : (bitAt C.c1 &&& w == BitVec.zero 64) = true := beq_iff_eq.2 hz
    simp only [e, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hm0 : C.WS.active.mem C.c1 = false := by rw [hmem]; exact (and_bit_zero hc64).1 hz
    have hmxn : C.WS.maxpos < n := (sa_sb C hC _).maxpos
    have hmxn' : (C.sa (C.B + 1 - C.A)).2.2.maxpos < n := hmxn
    have hP := memAt_pact C.E hm
    have hA := (memAt_focus C.E (bd_act C.E _ _ _ _ _ _ _)).1 hm
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq (frame_load hm .maxpos) ?_
      simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 2
    case h_mem => tactic =>
      refine sep_at_eq hP ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 224) = 224#64 from rfl]; bv_omega
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    refine rom354 C.E hC.eok C.WS.maxpos hmxn _ ⟨h.base.rsp, h.base.df, h.base.rom⟩
      (by fnorm; rw [h.scal.maxpos, signExtend_ofNat32' (by omega)]) ?_
    intro rdx hrdx
    sym =>
    kstep 3
    case h_mem => tactic =>
      refine sep_at_eq hA ?_
      knorm
      simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        BitVec.add_zero]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i vd va _
    have hvd : vd = ~~~bitAt C.WS.maxpos := by knorm; rw [hrdx]
    clear_value vd; subst hvd
    have hva : va = (bitAt C.c1 ||| w) &&& ~~~bitAt C.WS.maxpos := by knorm; rw [hrax, h.rsi]
    clear_value va; subst hva
    refine ckpt' fun s' hs => ?_
    have hm2 : MemAt C.E b (Bd C.E (arrInt L) (arrInt C.WS.ptn) C.WS.numcells
        ((bitAt C.c1 ||| w) &&& ~~~bitAt C.WS.maxpos) C.cnt bk (WPc C.E wF)) s' := by
      subst hs
      refine (memAt_focus C.E (bd_act C.E _ _ _ _ _ _ _)).2 (cell_store' hA ?_ rfl ?_)
      · knorm
        simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
          show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
          BitVec.add_zero]
      · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hbase : Base C.E s' := by
      subst hs
      refine ⟨h.base.rsp, h.base.df, h.base.rom.1, cell_absent' h.base.rom.2 hA ?_ rfl _⟩
      knorm
      simp only [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
        BitVec.add_zero]
    have e13 : s'.regs.r13 = s.regs.r13 := by subst hs; rfl
    have e14 : s'.regs.r14 = s.regs.r14 := by subst hs; rfl
    refine fin_spec C hC b _ bk wF _ (hF _ _ ?_ hbase hm2 e13 e14)
    rw [hact, if_neg (by rw [hm0]; decide), BitVec.or_comm]
    exact setRep_erase (setRep_or h.act (by omega)) (Nat.lt_of_lt_of_le hmxn hn64)
  · have e : (bitAt C.c1 &&& w == BitVec.zero 64) = false := beq_eq_false_iff_ne.2 hz
    simp only [e, Bool.not_false, ↓reduceIte]
    have hm1 : C.WS.active.mem C.c1 = true := by
      rw [hmem]; cases hc : w.getMsbD C.c1
      · exact absurd ((and_bit_zero hc64).2 hc) hz
      · rfl
    sym =>
    kstep 0
    tactic =>
    exact fin_spec C hC b w bk wF _ (hF w _ (by rw [hact, if_pos hm1]; exact h.act)
      ⟨h.base.rsp, h.base.df, h.base.rom⟩ h.mem rfl rfl)

end Blocks

end Track4.Fn.Refine1.Place
