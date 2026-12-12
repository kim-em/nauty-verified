import Track4.Fn.Refine1.PlaceQuad

/-!
# The vectorised copy (`L408ce0`, indices 307–322)

`lab[cell1 + 4j .. cell1 + 4j + 3] = workperm[…]`, 16 bytes per iteration, for `j < len / 4`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

/-- The loop head `L408ce0` (index 317) after `j` blocks of four. -/
structure QI (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (j : Nat) (s : MachineData) : Prop where
  cb : CB C W b w bk wF (C.cp wF (4 * j)) s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j)
  rcx : s.regs.rcx.toBitVec = cellAddr 4 C.E.wpp C.c1
  r8 : s.regs.r8.toBitVec = cellAddr 4 C.E.pl C.c1
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * (C.cs.length / 4))
  rdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 C.cs.length

theorem qaddr (a : BitVec 64) (c j : Nat) :
    cellAddr 4 a c + BitVec.ofNat 64 (16 * j) = cellAddr 4 a (c + 4 * j) := by
  rw [cellAddr, cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

theorem cp_quad (C : PC n) (wF : Nat → Int) (j : Nat) :
    (fun q => if C.c1 + 4 * j ≤ q ∧ q < C.c1 + 4 * j + 4 then wF q else C.cp wF (4 * j) q) =
      C.cp wF (4 * (j + 1)) := by
  funext q; simp only [PC.cp]
  by_cases h1 : C.c1 + 4 * j ≤ q ∧ q < C.c1 + 4 * j + 4
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : C.c1 ≤ q ∧ q < C.c1 + 4 * j
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem qshift (x : Nat) (hx : x + 2 < 2 ^ 32) :
    BitVec.setWidth 64 ((2#32 + BitVec.ofNat 32 x).ushiftRight 2) <<< 4 =
      BitVec.ofNat 64 (16 * ((x + 2) / 4)) := by
  show BitVec.setWidth 64 ((2#32 + BitVec.ofNat 32 x) >>> 2) <<< 4 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

section Blocks
variable [WellFormedLayout refine1Prog]

theorem qstep_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (j : Nat) (hj : j < C.cs.length / 4) (s : MachineData)
    (h : QI C W b w bk wF j s)
    (hk : ∀ s, QI C W b w bk wF (j + 1) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C)
        ⟨s, refine1Prog.toExecutable.addrOf (if j + 1 < C.cs.length / 4 then 317 else 323)⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 317⟩ := by
  have hk' : Hd _ := hk
  clear hk
  have hrsp := h.cb.base.rsp
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hl := cs_len C
  have hwN : C.c1 + 4 * j + 4 ≤ C.E.wpN := by
    have := hC.eok.wcap; show C.c1 + 4 * j + 4 ≤ (C.E.nb .workpermSz).toNat; omega
  have hq : C.c1 + 4 * j + 4 ≤ n := by omega
  have hWp := (memAt_focus C.E (bd_wp C.E _ _ _ _ _ _ _)).1 h.cb.mem
  have hLab := (memAt_focus C.E (bd_lab C.E _ _ _ _ _ _ _)).1 h.cb.mem
  have hWq := hWp
  rw [WPc, cells_quad _ _ hwN, sep_assoc] at hWq
  have hLq := hLab
  rw [cells_quad _ _ hq, sep_assoc] at hLq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hWq ?_
    kaddr
    rw [h.rcx, h.rax, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one, qaddr]
  case h_len => exact quadB_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hLq ?_
    kaddr
    rw [h.r8, h.rax, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one, qaddr]
  case h_len => exact quadB_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s' hs => ?_
  have hm1 : MemAt C.E b (Bd C.E (C.cp wF (4 * (j + 1))) (arrInt W.ptn) W.numcells w C.cnt bk
      (WPc C.E wF)) s' := by
    subst hs
    rw [← cp_quad]
    refine (memAt_focus C.E (bd_lab C.E _ _ _ _ _ _ _)).2 (store_quad' hLab hq wF ?_ rfl _ ?_)
    · kaddr
      rw [h.r8, h.rax, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one, qaddr]
    · exact qx_val _ _ (quadB_length _ _)
  have habs : Absent bitTbl 512 s'.dmem := by
    subst hs
    refine absent_quad h.cb.base.rom.2 hLab hq ?_ rfl _
    kaddr
    rw [h.r8, h.rax, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one, qaddr]
  have hP : ∀ s3 : MachineData, s3.dmem = s'.dmem → s3.df = s.df → s3.rom = s.rom →
      s3.regs.rsp = s.regs.rsp → s3.regs.rsi = s.regs.rsi → s3.regs.r13 = s.regs.r13 →
      s3.regs.r14 = s.regs.r14 → CB C W b w bk wF (C.cp wF (4 * (j + 1))) s3 := by
    intro s3 e1 e2 e3 e4 e5 e6 e7
    exact ⟨h.cb.hW, ⟨by rw [e4]; exact hrsp, by rw [e2]; exact h.cb.base.df,
      by rw [e3]; exact h.cb.base.rom.1, by rw [e1]; exact habs⟩, by unfold MemAt; rw [e1]; exact hm1,
      h.cb.hb, h.cb.scal, h.cb.act, by rw [e5]; exact h.cb.rsi, h.cb.wB,
      by rw [e6]; exact h.cb.r13, by rw [e7]; exact h.cb.r14⟩
  have hra : s'.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j) := by subst hs; exact h.rax
  have hrcx : s'.regs.rcx.toBitVec = cellAddr 4 C.E.wpp C.c1 := by subst hs; exact h.rcx
  have hr8 : s'.regs.r8.toBitVec = cellAddr 4 C.E.pl C.c1 := by subst hs; exact h.r8
  have hrdx : s'.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * (C.cs.length / 4)) := by
    subst hs; exact h.rdx
  have hrdi : s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 C.cs.length := by
    subst hs; exact h.rdi
  have e1 : s'.df = s.df := by subst hs; rfl
  have e2 : s'.rom = s.rom := by subst hs; rfl
  have e3 : s'.regs.rsp = s.regs.rsp := by subst hs; rfl
  have e4 : s'.regs.rsi = s.regs.rsi := by subst hs; rfl
  have e5 : s'.regs.r13 = s.regs.r13 := by subst hs; rfl
  have e6 : s'.regs.r14 = s.regs.r14 := by subst hs; rfl
  clear hs hm1 habs hLab hWp hLq hWq
  sym =>
  kstep 3
  tactic =>
  rename_i x _ v _
  have hx : x = BitVec.ofNat 64 (16 * (j + 1)) := by
    knorm
    rw [hra, show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add, BitVec.add_comm]
  clear_value x; subst hx
  have hv : v = BitVec.ofNat 64 (16 * (C.cs.length / 4)) - BitVec.ofNat 64 (16 * (j + 1)) := by
    knorm; rw [hrdx]
  clear_value v; subst hv
  simp only [cond_z64, ofN64_inj (show 16 * (C.cs.length / 4) < 2 ^ 64 by omega)
    (show 16 * (j + 1) < 2 ^ 64 by omega)]
  have hQ : ∀ s3 : MachineData, s3.dmem = s'.dmem → s3.df = s.df → s3.rom = s.rom →
      s3.regs.rsp = s.regs.rsp → s3.regs.rsi = s.regs.rsi → s3.regs.r13 = s.regs.r13 →
      s3.regs.r14 = s.regs.r14 → s3.regs.rax.toBitVec = BitVec.ofNat 64 (16 * (j + 1)) →
      s3.regs.rcx = s'.regs.rcx → s3.regs.r8 = s'.regs.r8 → s3.regs.rdx = s'.regs.rdx →
      s3.regs.rdi = s'.regs.rdi → QI C W b w bk wF (j + 1) s3 := by
    intro s3 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
    exact ⟨hP s3 e1 e2 e3 e4 e5 e6 e7, e8, by rw [e9]; exact hrcx, by rw [e10]; exact hr8,
      by rw [e11]; exact hrdx, by rw [e12]; exact hrdi⟩
  by_cases hlt : j + 1 < C.cs.length / 4
  · simp only [decide_eq_false (show ¬16 * (C.cs.length / 4) = 16 * (j + 1) by omega),
      Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (317 : Nat) = if j + 1 < C.cs.length / 4 then 317 else 323 from (if_pos hlt).symm]
    exact hk' _ (hQ _ rfl e1 e2 e3 e4 e5 e6 rfl rfl rfl rfl rfl)
  · simp only [decide_eq_true (show 16 * (C.cs.length / 4) = 16 * (j + 1) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [show (323 : Nat) = if j + 1 < C.cs.length / 4 then 317 else 323 from (if_neg hlt).symm]
    exact hk' _ (hQ _ rfl e1 e2 e3 e4 e5 e6 rfl rfl rfl rfl rfl)

theorem qloop (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int)
    (hK : ∀ s, QI C W b w bk wF (C.cs.length / 4) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 323⟩) :
    ∀ k j, C.cs.length / 4 - j = k → j < C.cs.length / 4 → ∀ s, QI C W b w bk wF j s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 317⟩ := by
  intro k
  induction k with
  | zero => intro j hk hj; omega
  | succ k ih =>
    intro j hk hj s h
    refine qstep_spec C hC W b w bk wF j hj s h fun s' h' => ?_
    by_cases hlt : j + 1 < C.cs.length / 4
    · rw [if_pos hlt]; exact ih (j + 1) (by omega) hlt s' h'
    · rw [if_neg hlt]
      have e : j + 1 = C.cs.length / 4 := by omega
      rw [e] at h'; exact hK s' h' 

theorem qentry_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (s : MachineData) (h : V307 C W b w bk wF s)
    (hk : ∀ s, QI C W b w bk wF 0 s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 317⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 307⟩ := by
  have hk' : Hd _ := hk
  clear hk
  have hrsp := h.cb.base.rsp
  have hm := h.cb.mem
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hl := cs_len C
  have hb4 : b .off4 = C.b0 .off4 := h.cb.hb _ (by decide) (by decide) (by decide)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .off4) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 6
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  refine hk' _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_zero, cp_zero]; exact cb_of_cb h.cb rfl rfl rfl rfl rfl rfl rfl
  · fnorm; rw [BitVec.xor_self]; rfl
  · fnorm; rw [h.r11, hb4, hC.off4, cellAddr]
  · fnorm; exact h.rbx
  · fnorm; rw [h.rcx, qshift _ (by omega), show C.c2 - 1 - C.c1 + 2 = C.cs.length by omega]
  · fnorm; rw [h.rcx, show (2#32) = BitVec.ofNat 32 2 from rfl, ← BitVec.ofNat_add]
    congr 1; omega

end Blocks

end Track4.Fn.Refine1.Place
