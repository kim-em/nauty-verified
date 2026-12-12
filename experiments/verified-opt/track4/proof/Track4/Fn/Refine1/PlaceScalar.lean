import Track4.Fn.Refine1.PlaceCopy

/-!
# The scalar copy (`L408f77`, indices 494–508)

`for q in cell1..=cell2: lab[q] = workperm[q]`, then `jmp L408d43` (index 346).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

/-- The scalar loop at `L408f94` (index 502), `i` positions copied. -/
structure CI (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (i : Nat) (s : MachineData) : Prop where
  cb : CB C W b w bk wF (C.cp wF i) s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (C.c1 + i)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (C.c1 + i + 1)
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (C.c2 + 1)
  rcx : s.regs.rcx.toBitVec = C.E.wpp
  r9 : s.regs.r9.toBitVec = C.E.pl

/-- The copied values fit in 31 bits. -/
def WFr (C : PC n) (wF : Nat → Int) : Prop := ∀ q, C.c1 ≤ q → q ≤ C.c2 → 0 ≤ wF q ∧ wF q < 2 ^ 31

theorem wfr_val {C : PC n} {wF : Nat → Int} (h : WFr C wF) {q : Nat} (h1 : C.c1 ≤ q)
    (h2 : q ≤ C.c2) : (BitVec.ofInt 32 (wF q)).toInt = wF q := by
  obtain ⟨a, b⟩ := h q h1 h2
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le a
  rw [hk, BitVec.ofInt_natCast, toInt_ofNat32 (by omega)]

theorem cb_of_cb {C : PC n} {W : RefineSt n} {b : FrameF → Int} {w : BitVec 64}
    {bk wF lab : Nat → Int} {s d : MachineData} (h : CB C W b w bk wF lab s) (hd : d.dmem = s.dmem)
    (hrsp : d.regs.rsp = s.regs.rsp) (hdf : d.df = s.df) (hrom : d.rom = s.rom)
    (hrsi : d.regs.rsi = s.regs.rsi) (hr13 : d.regs.r13 = s.regs.r13)
    (hr14 : d.regs.r14 = s.regs.r14) : CB C W b w bk wF lab d :=
  ⟨h.hW, ⟨by rw [hrsp]; exact h.base.rsp, by rw [hdf]; exact h.base.df,
    by rw [hrom]; exact h.base.rom.1, by rw [hd]; exact h.base.rom.2⟩,
    by unfold MemAt; rw [hd]; exact h.mem, h.hb, h.scal, h.act, by rw [hrsi]; exact h.rsi, h.wB,
    by rw [hr13]; exact h.r13, by rw [hr14]; exact h.r14⟩

section Blocks
variable [WellFormedLayout refine1Prog]

theorem sstep_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (hwF : WFr C wF) (i : Nat) (hi : i < C.cs.length) (s : MachineData)
    (h : CI C W b w bk wF i s)
    (hk : ∀ s, (if i + 1 < C.cs.length then CI C W b w bk wF (i + 1) s
        else CB C W b w bk wF (C.cp wF (i + 1)) s) →
      Eventually (step1 refine1Prog.toExecutable) (Q C)
        ⟨s, refine1Prog.toExecutable.addrOf (if i + 1 < C.cs.length then 502 else 346)⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 502⟩ := by
  have hk' : Hd _ := hk
  clear hk
  have hrsp := h.cb.base.rsp
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hl := cs_len C
  have hwN : C.c1 + i < C.E.wpN := by
    have := hC.eok.wcap; show C.c1 + i < (C.E.nb .workpermSz).toNat; omega
  have hWp := (memAt_focus C.E (bd_wp C.E _ _ _ _ _ _ _)).1 h.cb.mem
  have hLab := (memAt_focus C.E (bd_lab C.E _ _ _ _ _ _ _)).1 h.cb.mem
  have hq : C.c1 + i < n := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (CellsAt.load hWp hwN).choose_spec ?_
    kaddr; rw [h.rcx, h.rax, sibA]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (CellsAt.load hLab hq).choose_spec ?_
    kaddr; rw [h.r9, h.rax, sibA]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ (frameR C.E.a).At b ⋆ (Above C.E ⋆ Bd C.E (C.cp wF (i + 1)) (arrInt W.ptn)
      W.numcells w C.cnt bk (WPc C.E wF)) := by
    subst hs
    rw [cp_succ]
    refine (memAt_focus' C.E (bd_lab C.E _ _ _ _ _ _ _)).2 (cells_store' hLab hq ?_ rfl ?_)
    · kaddr; rw [h.r9, h.rax, sibA]
    · fnorm; exact wfr_val hwF (by omega) (by omega)
  have habs : Absent bitTbl 512 s'.dmem := by
    subst hs
    exact cells_absent' h.cb.base.rom.2 hLab hq (by kaddr; rw [h.r9, h.rax, sibA]) rfl _
  have hP : ∀ s3 : MachineData, s3.dmem = s'.dmem → s3.df = s.df → s3.rom = s.rom →
      s3.regs.rsp = s.regs.rsp → s3.regs.rsi = s.regs.rsi → s3.regs.r13 = s.regs.r13 →
      s3.regs.r14 = s.regs.r14 → CB C W b w bk wF (C.cp wF (i + 1)) s3 := by
    intro s3 e1 e2 e3 e4 e5 e6 e7
    exact ⟨h.cb.hW, ⟨by rw [e4]; exact hrsp, by rw [e2]; exact h.cb.base.df,
      by rw [e3]; exact h.cb.base.rom.1, by rw [e1]; exact habs⟩, by unfold MemAt; rw [e1]; exact hm1,
      h.cb.hb, h.cb.scal, h.cb.act, by rw [e5]; exact h.cb.rsi, h.cb.wB,
      by rw [e6]; exact h.cb.r13, by rw [e7]; exact h.cb.r14⟩
  have hr8 : s'.regs.r8.toBitVec = BitVec.ofNat 64 (C.c1 + i + 1) := by subst hs; exact h.r8
  have hrdi : s'.regs.rdi.toBitVec = BitVec.ofNat 64 (C.c2 + 1) := by subst hs; exact h.rdi
  have hrcx : s'.regs.rcx.toBitVec = C.E.wpp := by subst hs; exact h.rcx
  have hr9 : s'.regs.r9.toBitVec = C.E.pl := by subst hs; exact h.r9
  have e1 : s'.df = s.df := by subst hs; rfl
  have e2 : s'.rom = s.rom := by subst hs; rfl
  have e3 : s'.regs.rsp = s.regs.rsp := by subst hs; rfl
  have e4 : s'.regs.rsi = s.regs.rsi := by subst hs; rfl
  have e5 : s'.regs.r13 = s.regs.r13 := by subst hs; rfl
  have e6 : s'.regs.r14 = s.regs.r14 := by subst hs; rfl
  clear hs hm1 habs hLab hWp
  sym =>
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 (C.c2 + 1) - BitVec.ofNat 64 (C.c1 + i + 1) := by
    knorm; rw [hrdi, hr8]
  clear_value v; subst hv
  simp only [cond_z64, ofN64_inj (show C.c2 + 1 < 2 ^ 64 by omega)
    (show C.c1 + i + 1 < 2 ^ 64 by omega)]
  by_cases hlt : i + 1 < C.cs.length
  · simp only [decide_eq_false (show ¬C.c2 + 1 = C.c1 + i + 1 by omega), Bool.not_false,
      ↓reduceIte]
    sym => kstep 1; tactic =>
    rw [show (502 : Nat) = if i + 1 < C.cs.length then 502 else 346 from (if_pos hlt).symm]
    refine hk' _ ?_
    rw [if_pos hlt]
    refine ⟨hP _ rfl e1 e2 e3 e4 e5 e6, ?_, ?_, ?_, ?_, ?_⟩
    · exact hr8
    · fnorm; rw [hr8, one_add_ofNat64]; rfl
    · exact hrdi
    · exact hrcx
    · exact hr9
  · simp only [decide_eq_true (show C.c2 + 1 = C.c1 + i + 1 by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rw [show (346 : Nat) = if i + 1 < C.cs.length then 502 else 346 from (if_neg hlt).symm]
    refine hk' _ ?_
    rw [if_neg hlt]
    exact hP _ rfl e1 e2 e3 e4 e5 e6

theorem scopy_loop (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (hwF : WFr C wF)
    (hK : ∀ s, CB C W b w bk wF (C.cp wF C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 346⟩) :
    ∀ k i, C.cs.length - i = k → i < C.cs.length → ∀ s, CI C W b w bk wF i s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 502⟩ := by
  intro k
  induction k with
  | zero => intro i hk hi; omega
  | succ k ih =>
    intro i hk hi s h
    refine sstep_spec C hC W b w bk wF hwF i hi s h fun s' h' => ?_
    by_cases hlt : i + 1 < C.cs.length
    · rw [if_pos hlt] at h' ⊢; exact ih (i + 1) (by omega) hlt s' h'
    · rw [if_neg hlt] at h' ⊢
      have e : i + 1 = C.cs.length := by omega
      rw [e] at h'; exact hK s' h'

theorem scalar_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (hwF : WFr C wF) (s : MachineData) (h : S494 C W b w bk wF s)
    (hK : ∀ s, CB C W b w bk wF (C.cp wF C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 346⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 494⟩ := by
  have hK' : Hd _ := scopy_loop C hC W b w bk wF hwF hK
  clear hK
  have hrsp := h.cb.base.rsp
  have hm := h.cb.mem
  have hl := cs_len C
  have hc12 := hC.cok.c12
  have hby : b .cell1y = C.b0 .cell1y := h.cb.hb _ (by decide) (by decide) (by decide)
  have hbl : b .lab = C.b0 .lab := h.cb.hb _ (by decide) (by decide) (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cell1y) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .lab) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  refine hK' _ 0 (by omega) (by omega) _ ⟨?_, ?_, ?_, h.rdi, ?_, ?_⟩
  · rw [cp_zero]; exact cb_of_cb h.cb rfl rfl rfl rfl rfl rfl rfl
  · fnorm; rw [hby, hC.s1y]; rfl
  · exact h.r8
  · fnorm; exact h.r11
  · fnorm; rw [hbl, hC.slots.lab]

end Blocks

end Track4.Fn.Refine1.Place
