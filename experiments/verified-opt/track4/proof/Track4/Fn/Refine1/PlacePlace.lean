import Track4.Fn.Refine1.PlaceSetup

/-!
# The placement loop (`L408c60`, indices 284–294)

Member `o` (`lab[cell1 + o]`, count `cs[o]`) goes to `workperm[bucket[cs[o]]++]`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

theorem ckpt' {exe : Kraken.Executable Instr ConstExpr} {P : MachineState → Prop} {d : MachineData}
    {pc : Int64} (h : ∀ s', s' = d → Eventually (step1 exe) P ⟨s', pc⟩) :
    Eventually (step1 exe) P ⟨d, pc⟩ := h d rfl

def Hd (p : Prop) : Prop := p

theorem ofN64_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [decide_eq_decide]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact this
  · intro h; rw [h]

theorem cs_getE (C : PC n) {o : Nat} (ho : o < C.cs.length) : C.cs[o]! = C.cs[o] :=
  getElem!_pos C.cs o ho

theorem cs_AB (C : PC n) {o : Nat} (ho : o < C.cs.length) : C.A ≤ C.cs[o]! ∧ C.cs[o]! ≤ C.B := by
  rw [cs_getE C ho]
  exact ⟨cmin_le (List.getElem_mem ho), le_cmax (List.getElem_mem ho)⟩

theorem ds_range (C : PC n) {o : Nat} (ho : o < C.cs.length) : C.c1 ≤ C.ds o ∧ C.ds o < C.c2 + 1 := by
  have := dst_range (cs := C.cs) (cell1 := C.c1) o ho
  have hl := cs_len C
  unfold PC.ds PC.A; omega

theorem cu_get (C : PC n) {o : Nat} (ho : o < C.cs.length) : C.cu o C.cs[o]! = C.ds o := by
  unfold PC.cu PC.ds PC.A; exact cur_get ho

theorem cu_succ (C : PC n) {o v : Nat} (ho : o < C.cs.length) (hv : C.A ≤ v) :
    C.cu (o + 1) v = if v = C.cs[o]! then (C.ds o : Int) + 1 else C.cu o v := by
  unfold PC.cu PC.ds
  exact cur_succ (cs_AB C ho).1 hv ho

theorem wv_succ (C : PC n) (wv0 : Nat → Int) {o : Nat} (ho : o < C.cs.length) (hn : C.c2 < n) :
    C.wv wv0 (o + 1) = upd (C.wv wv0 o) (C.ds o) (C.mb[o]! : Int) := by
  funext q
  have := ds_range C ho
  unfold PC.wv upd
  rw [wpv_succ _ _ _ _ _ _ _ (by unfold PC.ds at this; omega)]
  rfl

theorem mb_get (C : PC n) {o : Nat} (ho : o < C.cs.length) : C.mb[o]! = C.st.lab[C.c1 + o]! := by
  unfold PC.mb; exact members_get _ _ _ _ ho

/-- Index 288, in the placement of member `o`: `rcx = &bucket[cs[o]]`, `rdx = bucket[cs[o]]`. -/
structure PA (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (o : Nat)
    (bk : Nat → Int) (wv0 : Nat → Int) (s : MachineData) : Prop where
  inv : PInv C W b w o bk wv0 s
  rcx : s.regs.rcx.toBitVec = cellAddr 4 C.E.bkp C.cs[o]!
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (C.ds o)

section Blocks
variable [WellFormedLayout refine1Prog]

theorem placeA_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (o : Nat) (ho : o < C.cs.length) (bk wv0 : Nat → Int) (s : MachineData)
    (h : PInv C W b w o bk wv0 s)
    (hk : ∀ s, PA C W b w o bk wv0 s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 288⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 284⟩ := by
  have hk' : Hd _ := hk
  clear hk
  have hrsp := h.base.rsp
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hl := cs_len C
  have hAB := cs_AB C ho
  have hB := B_le C hC
  have hds := ds_range C ho
  have hbkN : C.cs[o]! < C.E.bkN := by
    have := hC.eok.bcap; show C.cs[o]! < (C.E.nb .bucketSz).toNat; omega
  have hcn : C.c1 + o < n := by omega
  have hcnt : C.cnt (C.c1 + o) = (C.cs[o]! : Int) := hC.cnt o (by omega)
  have hbv : bk C.cs[o]! = (C.ds o : Int) := by rw [h.bk _ hAB.1 hAB.2, cu_get C ho]
  have hc31 : C.cs[o]! < 2 ^ 31 := by omega
  have hd31 : C.ds o < 2 ^ 31 := by omega
  have hFc := (CellsAt.load ((memAt_focus C.E (bd_cnt C.E _ _ _ _ _ _ _)).1 h.mem) hcn).choose_spec
  have hFb := (CellsAt.load ((memAt_focus C.E (bd_bk C.E _ _ _ _ _ _ _)).1 h.mem) hbkN).choose_spec
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFc ?_
    kaddr; rw [h.rbx, h.rax, sibA]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hFb ?_
    kaddr
    simp only [ofInt_ofBytes_toBytes 32 4 rfl, hcnt, BitVec.ofInt_natCast, signExtend_ofNat32' hc31,
      h.r14]
    rw [cellAddr, Nat.mul_comm, BitVec.ofNat_mul]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s' hs => hk' s' ⟨⟨h.hW, ?_, ?_, h.hb, h.scal, h.act, ?_, h.bk, h.wB, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> subst hs
  · exact ⟨h.base.rsp, h.base.df, h.base.rom⟩
  · exact h.mem
  · exact h.rsi
  · exact h.rax
  · exact h.rdi
  · exact h.r8
  · exact h.rbx
  · exact h.r10
  · exact h.r11
  · exact h.r13
  · exact h.r14
  · fnorm
    rw [hcnt, BitVec.ofInt_natCast, signExtend_ofNat32' hc31, h.r14, idx_addrK 4 _ (by omega),
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]; rfl
  · fnorm
    rw [hbv, BitVec.ofInt_natCast, signExtend_ofNat32' hd31]

theorem placeB_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (o : Nat) (ho : o < C.cs.length) (bk wv0 : Nat → Int) (s : MachineData)
    (h : PA C W b w o bk wv0 s)
    (hk : ∀ bk s, PInv C W b w (o + 1) bk wv0 s →
      Eventually (step1 refine1Prog.toExecutable) (Q C)
        ⟨s, refine1Prog.toExecutable.addrOf (if o + 1 < C.cs.length then 284 else 295)⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 288⟩ := by
  have hk' : Hd _ := hk
  clear hk
  have hrsp := h.inv.base.rsp
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hl := cs_len C
  have hAB := cs_AB C ho
  have hB := B_le C hC
  have hds := ds_range C ho
  have hbkN : C.cs[o]! < C.E.bkN := by
    have := hC.eok.bcap; show C.cs[o]! < (C.E.nb .bucketSz).toNat; omega
  have hd31 : C.ds o + 1 < 2 ^ 31 := by omega
  have hBk := (memAt_focus C.E (bd_bk C.E _ _ _ _ _ _ _)).1 h.inv.mem
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq (CellsAt.load hBk hbkN).choose_spec ?_
    kaddr; rw [h.rcx]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ (frameR C.E.a).At b ⋆ (Above C.E ⋆ Bd C.E (arrInt C.st.lab) (arrInt W.ptn)
      W.numcells w C.cnt (upd bk C.cs[o]! ((C.ds o : Nat) + 1 : Int)) (WPc C.E (C.wv wv0 o))) := by
    subst hs
    refine (memAt_focus' C.E (bd_bk C.E _ _ _ _ _ _ _)).2 (cells_store' hBk hbkN ?_ rfl ?_)
    · kaddr; exact h.rcx
    · fnorm
      rw [h.rdx, show BitVec.ofInt 64 0 = 0#64 from rfl,
        show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add,
        sw_ofNat _ (by decide), toInt_ofNat32 hd31]
      push_cast; rfl
  have hra : s'.regs.rax.toBitVec = BitVec.ofNat 64 (C.c1 + o) := by subst hs; exact h.inv.rax
  have hrdx : s'.regs.rdx.toBitVec = BitVec.ofNat 64 (C.ds o) := by subst hs; exact h.rdx
  have hr10 : s'.regs.r10.toBitVec = C.E.wpp := by subst hs; exact h.inv.r10
  have hr11 : s'.regs.r11.toBitVec = C.E.pl := by subst hs; exact h.inv.r11
  have hrdi : s'.regs.rdi.toBitVec = BitVec.ofNat 64 (C.c2 + 1) := by subst hs; exact h.inv.rdi
  have hr8 : s'.regs.r8.toBitVec = BitVec.ofNat 64 (C.c1 + 1) := by subst hs; exact h.inv.r8
  have hrbx : s'.regs.rbx.toBitVec = C.E.pcnt := by subst hs; exact h.inv.rbx
  have hr13 : s'.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2 := by subst hs; exact h.inv.r13
  have hr14 : s'.regs.r14.toBitVec = C.E.bkp := by subst hs; exact h.inv.r14
  have hrsi : s'.regs.rsi.toBitVec = w := by subst hs; exact h.inv.rsi
  have hrsp' : s'.regs.rsp.toBitVec = C.E.a := by subst hs; exact hrsp
  have hdf : s'.df = false := by subst hs; exact h.inv.base.df
  have hrom : s'.rom = denseImage.romMem := by subst hs; exact h.inv.base.rom.1
  have habs : Absent bitTbl 512 s'.dmem := by
    subst hs
    exact cells_absent' h.inv.base.rom.2 hBk hbkN (by kaddr; exact h.rcx) rfl _
  clear hs hBk
  have hcn : C.c1 + o < n := by omega
  have hwN : C.ds o < C.E.wpN := by
    have := hC.eok.wcap; show C.ds o < (C.E.nb .workpermSz).toNat; omega
  have hlab : C.st.lab[C.c1 + o]! < n :=
    hC.cok.inv.ok.labOk _ (by rw [hC.cok.inv.ok.labSize]; omega)
  have hl31 : C.st.lab[C.c1 + o]! < 2 ^ 31 := by omega
  have hFl := (CellsAt.load ((memAt_focus' C.E (bd_lab C.E _ _ _ _ _ _ _)).1 hm1) hcn).choose_spec
  have hWp := (memAt_focus' C.E (bd_wp C.E _ _ _ _ _ _ _)).1 hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFl ?_
    kaddr; rw [hr11, hra, sibA]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq (CellsAt.load hWp hwN).choose_spec ?_
    kaddr; rw [hr10, hrdx, sibA]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s2 hs => ?_
  have hm2 : s2.dmem =⋆ (frameR C.E.a).At b ⋆ (Above C.E ⋆ Bd C.E (arrInt C.st.lab) (arrInt W.ptn)
      W.numcells w C.cnt (upd bk C.cs[o]! ((C.ds o : Nat) + 1 : Int)) (WPc C.E (C.wv wv0 (o + 1)))) := by
    subst hs
    rw [wv_succ C wv0 ho hc2n]
    refine (memAt_focus' C.E (bd_wp C.E _ _ _ _ _ _ _)).2 (cells_store' hWp hwN ?_ rfl ?_)
    · kaddr; rw [hr10, hrdx, sibA]
    · fnorm; rw [mb_get C ho]; simp only [arrInt, BitVec.ofInt_natCast]
      rw [toInt_ofNat32 hl31]
  have habs2 : Absent bitTbl 512 s2.dmem := by
    subst hs
    exact cells_absent' habs hWp hwN (by kaddr; rw [hr10, hrdx, sibA]) rfl _
  have hra2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 (C.c1 + (o + 1)) := by
    subst hs; fnorm
    rw [hra, one_add_ofNat64]; rfl
  have hrdi2 : s2.regs.rdi.toBitVec = BitVec.ofNat 64 (C.c2 + 1) := by subst hs; exact hrdi
  have hr82 : s2.regs.r8.toBitVec = BitVec.ofNat 64 (C.c1 + 1) := by subst hs; exact hr8
  have hrbx2 : s2.regs.rbx.toBitVec = C.E.pcnt := by subst hs; exact hrbx
  have hr102 : s2.regs.r10.toBitVec = C.E.wpp := by subst hs; exact hr10
  have hr112 : s2.regs.r11.toBitVec = C.E.pl := by subst hs; exact hr11
  have hr132 : s2.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2 := by subst hs; exact hr13
  have hr142 : s2.regs.r14.toBitVec = C.E.bkp := by subst hs; exact hr14
  have hrsi2 : s2.regs.rsi.toBitVec = w := by subst hs; exact hrsi
  have hrsp2 : s2.regs.rsp.toBitVec = C.E.a := by subst hs; exact hrsp'
  have hdf2 : s2.df = false := by subst hs; exact hdf
  have hrom2 : s2.rom = denseImage.romMem := by subst hs; exact hrom
  clear hs hWp hFl hm1 habs
  have hP : ∀ s3 : MachineData, s3.regs = s2.regs → s3.dmem = s2.dmem → s3.df = s2.df →
      s3.rom = s2.rom → PInv C W b w (o + 1) (upd bk C.cs[o]! ((C.ds o : Nat) + 1 : Int)) wv0 s3 := by
    intro s3 e1 e2 e3 e4
    refine ⟨h.inv.hW, ⟨by rw [e1]; exact hrsp2, by rw [e3]; exact hdf2, by rw [e4]; exact hrom2,
      by rw [e2]; exact habs2⟩, by unfold MemAt; rw [e2]; exact hm2, h.inv.hb, h.inv.scal,
      h.inv.act, by rw [e1]; exact hrsi2, ?_, h.inv.wB, by rw [e1]; exact hra2,
      by rw [e1]; exact hrdi2, by rw [e1]; exact hr82, by rw [e1]; exact hrbx2,
      by rw [e1]; exact hr102, by rw [e1]; exact hr112, by rw [e1]; exact hr132,
      by rw [e1]; exact hr142⟩
    intro v h1 h2
    rw [cu_succ C ho h1]
    simp only [upd]
    by_cases hv : v = C.cs[o]!
    · rw [if_pos hv, if_pos hv]
    · rw [if_neg hv, if_neg hv, h.inv.bk v h1 h2]
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 (C.c2 + 1) - BitVec.ofNat 64 (C.c1 + (o + 1)) := by
    knorm; rw [hrdi2, hra2]
  clear_value v; subst hv
  simp only [cond_z64, ofN64_inj (show C.c2 + 1 < 2 ^ 64 by omega)
    (show C.c1 + (o + 1) < 2 ^ 64 by omega)]
  by_cases hlt : o + 1 < C.cs.length
  · simp only [decide_eq_false (show ¬C.c2 + 1 = C.c1 + (o + 1) by omega), Bool.not_false,
      ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (284 : Nat) = if o + 1 < C.cs.length then 284 else 295 from (if_pos hlt).symm]
    exact hk' _ _ (hP _ rfl rfl rfl rfl)
  · simp only [decide_eq_true (show C.c2 + 1 = C.c1 + (o + 1) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (295 : Nat) = if o + 1 < C.cs.length then 284 else 295 from (if_neg hlt).symm]
    exact hk' _ _ (hP _ rfl rfl rfl rfl)

theorem place_loop (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (wv0 : Nat → Int)
    (hK : ∀ bk s, PInv C W b w C.cs.length bk wv0 s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 295⟩) :
    ∀ k o, C.cs.length - o = k → o < C.cs.length → ∀ bk s, PInv C W b w o bk wv0 s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 284⟩ := by
  intro k
  induction k with
  | zero => intro o hk ho; omega
  | succ k ih =>
    intro o hk ho bk s h
    refine placeA_spec C hC W b w o ho bk wv0 s h fun s hA => placeB_spec C hC W b w o ho bk wv0 s hA ?_
    intro bk' s' h'
    by_cases hlt : o + 1 < C.cs.length
    · rw [if_pos hlt]; exact ih (o + 1) (by omega) hlt bk' s' h'
    · rw [if_neg hlt]
      have e : o + 1 = C.cs.length := by omega
      rw [e] at h'; exact hK bk' s' h'

end Blocks

end Track4.Fn.Refine1.Place
