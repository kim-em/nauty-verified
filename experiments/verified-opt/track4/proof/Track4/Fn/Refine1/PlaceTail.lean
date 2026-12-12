import Track4.Fn.Refine1.PlaceSSE

/-!
# The tail of the vectorised copy (indices 323–345)

After `M = 4 * (len / 4)` positions, the last `len - M ≤ 3` positions one at a time, then
`L408d43` (index 346).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

theorem and_m4 (x : Nat) (hx : x < 2 ^ 32) :
    BitVec.ofNat 32 x &&& 4294967292#32 = BitVec.ofNat 32 (4 * (x / 4)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, show 4294967292 % 2 ^ 32 = 2 ^ 32 - 4 by decide]
  rw [Nat.mod_eq_of_lt (by omega)]
  have e1 : (2 : Nat) ^ 32 - 4 = (2 ^ 30 - 1) <<< 2 := by decide
  have e2 : 4 * (x / 4) = (x >>> 2) <<< 2 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases hi : 2 ≤ i
  · rw [show 2 + (i - 2) = i by omega]
    by_cases h32 : i < 32
    · simp [hi, show i - 2 < 30 by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

/-- Index 329, `M < len` positions copied, `eax = cell1 + M`. -/
structure T329 (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (s : MachineData) : Prop where
  cb : CB C W b w bk wF (C.cp wF (4 * (C.cs.length / 4))) s
  lt : 4 * (C.cs.length / 4) < C.cs.length
  rax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c1 + 4 * (C.cs.length / 4))

theorem sw_inc {x : BitVec 64} {k : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 k)
    (hk : k + 1 < 2 ^ 32) :
    BitVec.setWidth 32 (x + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (k + 1) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Index 333, `i` positions copied, `len ≤ i + 3`. -/
structure T333 (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (i : Nat) (s : MachineData) : Prop where
  cb : CB C W b w bk wF (C.cp wF i) s
  lt : i < C.cs.length
  le3 : C.cs.length ≤ i + 3
  rbx : s.regs.rbx.toBitVec = C.E.wpp
  r11 : s.regs.r11.toBitVec = C.E.pl
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (C.c1 + i)
  rax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c1 + i)
  r10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c2 - 1)

/-- Index 339, `i + 1` positions copied. -/
structure T339 (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (i : Nat) (s : MachineData) : Prop where
  cb : CB C W b w bk wF (C.cp wF (i + 1)) s
  lt2 : i + 1 < C.cs.length
  le3 : C.cs.length ≤ i + 3
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (C.c1 + i + 1)
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c1 + i + 1)
  rbx : s.regs.rbx.toBitVec = C.E.wpp
  r11 : s.regs.r11.toBitVec = C.E.pl
  r10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c2 - 1)

/-- Index 342, `i + 2` positions copied. -/
structure T342 (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (i : Nat) (s : MachineData) : Prop where
  cb : CB C W b w bk wF (C.cp wF (i + 1 + 1)) s
  lt2 : i + 1 < C.cs.length
  le3 : C.cs.length ≤ i + 3
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * (C.c1 + i + 1))
  rbx : s.regs.rbx.toBitVec = C.E.wpp
  r11 : s.regs.r11.toBitVec = C.E.pl
  r10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c2 - 1)
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c1 + i + 1)

/-- A one-cell copy `lab[cell1 + i] = workperm[cell1 + i]`. -/
theorem cb_store {C : PC n} (hC : C.Ok) {W : RefineSt n} {b : FrameF → Int} {w : BitVec 64}
    {bk wF : Nat → Int} {i : Nat} {s d : MachineData} (h : CB C W b w bk wF (C.cp wF i) s)
    (hi : i < C.cs.length) {addr : BitVec 64} {k : Nat} {v : Int}
    (hd : d.dmem = s.dmem.storeInt addr k v) (ha : addr = cellAddr 4 C.E.pl (C.c1 + i))
    (hk : k = 4) (hv : v = wF (C.c1 + i))
    (hrsp : d.regs.rsp = s.regs.rsp) (hdf : d.df = s.df) (hrom : d.rom = s.rom)
    (hrsi : d.regs.rsi = s.regs.rsi) (hr13 : d.regs.r13 = s.regs.r13)
    (hr14 : d.regs.r14 = s.regs.r14) : CB C W b w bk wF (C.cp wF (i + 1)) d := by
  have hl := cs_len C
  have hc2n := hC.cok.c2n
  have hq : C.c1 + i < n := by omega
  have hLab := (memAt_focus C.E (bd_lab C.E _ _ _ _ _ _ _)).1 h.mem
  refine ⟨h.hW, ⟨by rw [hrsp]; exact h.base.rsp, by rw [hdf]; exact h.base.df,
    by rw [hrom]; exact h.base.rom.1, ?_⟩, ?_, h.hb, h.scal, h.act, by rw [hrsi]; exact h.rsi, h.wB,
    by rw [hr13]; exact h.r13, by rw [hr14]; exact h.r14⟩
  · rw [hd]; exact cells_absent' h.base.rom.2 hLab hq ha hk v
  · unfold MemAt; rw [hd, cp_succ]
    exact (memAt_focus' C.E (bd_lab C.E _ _ _ _ _ _ _)).2 (cells_store' hLab hq ha hk hv)

section Blocks
variable [WellFormedLayout refine1Prog]

theorem tailA_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (s : MachineData) (h : QI C W b w bk wF (C.cs.length / 4) s)
    (hF : ∀ s, CB C W b w bk wF (C.cp wF C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 346⟩)
    (hT : ∀ s, T329 C W b w bk wF s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 329⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 323⟩ := by
  have hF' : Hd _ := hF
  have hT' : Hd _ := hT
  clear hF hT
  have hrsp := h.cb.base.rsp
  have hm := h.cb.mem
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hl := cs_len C
  have hb1 : b .cell1 = C.b0 .cell1 := h.cb.hb _ (by decide) (by decide) (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cell1) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 4
  tactic =>
  rename_i vd _ va _ vc st
  have hM : 4 * (C.cs.length / 4) ≤ C.cs.length := by omega
  have hl32 : C.cs.length < 2 ^ 32 := by omega
  have hvd : vd = BitVec.ofNat 32 (4 * (C.cs.length / 4)) := by
    knorm; simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq, h.rdi]
    exact and_m4 _ hl32
  have hva : va = BitVec.ofNat 32 (C.c1 + 4 * (C.cs.length / 4)) := by
    knorm
    simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq, h.rdi,
      hb1, hC.s1]
    rw [and_m4 _ hl32, BitVec.add_comm, ← BitVec.ofNat_add]
  have hzf : st.zf = decide (4 * (C.cs.length / 4) = C.cs.length) := by
    knorm
    simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq, h.rdi]
    rw [and_m4 _ hl32, cond_z32, ofN32_inj (by omega) (by omega)]
  clear_value st vc va vd
  subst hva hvd
  sym =>
  kstep 1
  tactic =>
  simp only [hzf]
  by_cases he : 4 * (C.cs.length / 4) = C.cs.length
  · simp only [decide_eq_true he, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hcb := h.cb
    rw [he] at hcb
    exact hF' _ (cb_of_cb hcb rfl rfl rfl rfl rfl rfl rfl)
  · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hT' _ ⟨cb_of_cb h.cb rfl rfl rfl rfl rfl rfl rfl, by omega,
      by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq]⟩

theorem tailE_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (hwF : WFr C wF) (i : Nat) (s3 : MachineData)
    (h : T342 C W b w bk wF i s3)
    (hF : ∀ s, CB C W b w bk wF (C.cp wF C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 346⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s3, refine1Prog.toExecutable.addrOf 342⟩ := by
  have hF' : Hd _ := hF
  clear hF
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hl := cs_len C
  have hc31 : C.c2 - 1 < 2 ^ 31 := by omega
  have hi1 : C.c1 + i + 1 < 2 ^ 31 := by have := h.lt2; omega
  have hcb3 := h.cb
  have hrcx3 := h.rcx
  have hrbx3 := h.rbx
  have hr113 := h.r11
  have hr103 := h.r10
  have hrdx3 := h.rdx
  have hle3 := h.le3
  have hlt2 := h.lt2
  sym =>
  kstep 1
  tactic =>
  rename_i v st0
  have hv : v = BitVec.ofNat 32 (C.c2 - 1) - BitVec.ofNat 32 (C.c1 + i + 1) := by
    knorm; rw [hr103, hrdx3]
  have hsf : st0.sf = (BitVec.ofNat 32 (C.c2 - 1) - BitVec.ofNat 32 (C.c1 + i + 1)).msb := by
    simp (config := { zetaDelta := true }) only [hv]
  have hof : st0.of = ((BitVec.ofNat 32 (C.c2 - 1) - BitVec.ofNat 32 (C.c1 + i + 1)).toInt !=
      (BitVec.ofNat 32 (C.c2 - 1)).toInt - (BitVec.ofNat 32 (C.c1 + i + 1)).toInt) := by
    knorm; rw [hr103, hrdx3]
  clear_value st0 v
  have hc := cond_l32 (BitVec.ofNat 32 (C.c2 - 1)) (BitVec.ofNat 32 (C.c1 + i + 1))
  have e2 : decide ((BitVec.ofNat 32 (C.c2 - 1)).toInt <
      (BitVec.ofNat 32 (C.c1 + i + 1)).toInt) = decide (C.c2 - 1 < C.c1 + i + 1) := by
    rw [toInt_ofNat32 hc31, toInt_ofNat32 hi1]; simp only [decide_eq_decide]; omega
  rw [e2] at hc
  sym =>
  kstep 1
  tactic =>
  simp only [hsf, hof, hc]
  by_cases hend2 : i + 1 + 1 = C.cs.length
  · simp only [decide_eq_true (show C.c2 - 1 < C.c1 + i + 1 by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [hend2] at hcb3
    exact hF' _ (cb_of_cb hcb3 rfl rfl rfl rfl rfl rfl rfl)
  · simp only [decide_eq_false (show ¬C.c2 - 1 < C.c1 + i + 1 by omega), Bool.false_eq_true,
      ↓reduceIte]
    have hlt3 : i + 1 + 1 < C.cs.length := by omega
    have hwN3 : C.c1 + (i + 1 + 1) < C.E.wpN := by
      have := hC.eok.wcap; show C.c1 + (i + 1 + 1) < (C.E.nb .workpermSz).toNat; omega
    have hq3 : C.c1 + (i + 1 + 1) < n := by omega
    have hWp3 := (memAt_focus C.E (bd_wp C.E _ _ _ _ _ _ _)).1 hcb3.mem
    have hLab3 := (memAt_focus C.E (bd_lab C.E _ _ _ _ _ _ _)).1 hcb3.mem
    have ea : ∀ a : BitVec 64, a + BitVec.ofNat 64 (4 * (C.c1 + i + 1)) * 1#64 +
        BitVec.ofInt 64 (Int64.toInt 4) = cellAddr 4 a (C.c1 + (i + 1 + 1)) := by
      intro a
      rw [BitVec.mul_one, show BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 4 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add, cellAddr,
        show 4 * (C.c1 + i + 1) + 4 = 4 * (C.c1 + (i + 1 + 1)) by omega]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq (CellsAt.load hWp3 hwN3).choose_spec ?_
      kaddr
      rw [hrbx3, hrcx3, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, ea]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq (CellsAt.load hLab3 hq3).choose_spec ?_
      kaddr
      rw [hr113, hrcx3, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, ea]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    refine ckpt' fun s4 hs => ?_
    have hcb4 : CB C W b w bk wF (C.cp wF (i + 1 + 1 + 1)) s4 := by
      subst hs
      refine cb_store hC hcb3 hlt3 rfl ?_ rfl ?_ rfl rfl rfl rfl rfl rfl
      · kaddr; rw [hr113, hrcx3, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, ea]
      · fnorm; exact wfr_val hwF (by omega) (by omega)
    rw [show i + 1 + 1 + 1 = C.cs.length by omega] at hcb4
    exact hF' _ hcb4

theorem tailD_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (hwF : WFr C wF) (i : Nat) (s2 : MachineData)
    (h : T339 C W b w bk wF i s2)
    (hF : ∀ s, CB C W b w bk wF (C.cp wF C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 346⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s2, refine1Prog.toExecutable.addrOf 339⟩ := by
  have hF' : Hd _ := hF
  clear hF
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hl := cs_len C
  have hc31 : C.c2 - 1 < 2 ^ 31 := by omega
  have hi1 : C.c1 + i + 1 < 2 ^ 31 := by have := h.lt2; omega
  have hle3 := h.le3
  have hcb2 := h.cb
  have hrax2 := h.rax
  have hrdx2 := h.rdx
  have hrbx2 := h.rbx
  have hr112 := h.r11
  have hr102 := h.r10
  have hlt2 := h.lt2
  have hwN2 : C.c1 + i + 1 < C.E.wpN := by
    have := hC.eok.wcap; show C.c1 + i + 1 < (C.E.nb .workpermSz).toNat; omega
  have hq2 : C.c1 + i + 1 < n := by omega
  have hWp2 := (memAt_focus C.E (bd_wp C.E _ _ _ _ _ _ _)).1 hcb2.mem
  have hLab2 := (memAt_focus C.E (bd_lab C.E _ _ _ _ _ _ _)).1 hcb2.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (CellsAt.load hWp2 hwN2).choose_spec ?_
    kaddr; rw [hrbx2, hrax2, sibA]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq (CellsAt.load hLab2 hq2).choose_spec ?_
    kaddr; rw [hr112, hrax2, sibA]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s3 hs => ?_
  have hcb3 : CB C W b w bk wF (C.cp wF (i + 1 + 1)) s3 := by
    subst hs
    refine cb_store hC hcb2 hlt2 rfl ?_ rfl ?_ rfl rfl rfl rfl rfl rfl
    · kaddr; rw [hr112, hrax2, sibA]; rfl
    · fnorm; exact wfr_val hwF (by omega) (by omega)
  have hrcx3 : s3.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * (C.c1 + i + 1)) := by
    subst hs; fnorm
    rw [hrax2, idx_addrK 4 _ (by omega), show BitVec.ofInt 64 0 = 0#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]
  have hrbx3 : s3.regs.rbx.toBitVec = C.E.wpp := by subst hs; exact hrbx2
  have hr113 : s3.regs.r11.toBitVec = C.E.pl := by subst hs; exact hr112
  have hr103 : s3.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c2 - 1) := by
    subst hs; exact hr102
  have hrdx3 : s3.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c1 + i + 1) := by
    subst hs; exact hrdx2
  exact tailE_spec C hC W b w bk wF hwF i s3 ⟨hcb3, hlt2, h.le3, hrcx3, hrbx3, hr113, hr103, hrdx3⟩ hF'

theorem tailC_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (hwF : WFr C wF) (i : Nat) (s : MachineData) (h : T333 C W b w bk wF i s)
    (hF : ∀ s, CB C W b w bk wF (C.cp wF C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 346⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 333⟩ := by
  have hF' : Hd _ := hF
  clear hF
  have hrsp := h.cb.base.rsp
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hl := cs_len C
  have hlt := h.lt
  have hwN : C.c1 + i < C.E.wpN := by
    have := hC.eok.wcap; show C.c1 + i < (C.E.nb .workpermSz).toNat; omega
  have hWp := (memAt_focus C.E (bd_wp C.E _ _ _ _ _ _ _)).1 h.cb.mem
  have hLab := (memAt_focus C.E (bd_lab C.E _ _ _ _ _ _ _)).1 h.cb.mem
  have hq : C.c1 + i < n := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (CellsAt.load hWp hwN).choose_spec ?_
    kaddr; rw [h.rbx, h.rdx, sibA]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (CellsAt.load hLab hq).choose_spec ?_
    kaddr; rw [h.r11, h.rdx, sibA]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s' hs => ?_
  have hcb : CB C W b w bk wF (C.cp wF (i + 1)) s' := by
    subst hs
    refine cb_store hC h.cb hlt rfl ?_ rfl ?_ rfl rfl rfl rfl rfl rfl
    · kaddr; rw [h.r11, h.rdx, sibA]
    · fnorm; exact wfr_val hwF (by omega) (by omega)
  have hrbx : s'.regs.rbx.toBitVec = C.E.wpp := by subst hs; exact h.rbx
  have hr11 : s'.regs.r11.toBitVec = C.E.pl := by subst hs; exact h.r11
  have hrax : s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c1 + i) := by subst hs; exact h.rax
  have hr10 : s'.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c2 - 1) := by subst hs; exact h.r10
  clear hs hWp hLab
  sym =>
  kstep 2
  tactic =>
  rename_i v st0
  have hi31 : C.c1 + i < 2 ^ 31 := by omega
  have hc31 : C.c2 - 1 < 2 ^ 31 := by omega
  have hv : v = BitVec.ofNat 32 (C.c2 - 1) - BitVec.ofNat 32 (C.c1 + i) := by
    knorm; rw [hr10, hrax]
  have hsf : st0.sf = (BitVec.ofNat 32 (C.c2 - 1) - BitVec.ofNat 32 (C.c1 + i)).msb := by
    simp (config := { zetaDelta := true }) only [hv]
  have hof : st0.of = ((BitVec.ofNat 32 (C.c2 - 1) - BitVec.ofNat 32 (C.c1 + i)).toInt !=
      (BitVec.ofNat 32 (C.c2 - 1)).toInt - (BitVec.ofNat 32 (C.c1 + i)).toInt) := by
    knorm; rw [hr10, hrax]
  clear_value st0 v
  have hc := cond_l32 (BitVec.ofNat 32 (C.c2 - 1)) (BitVec.ofNat 32 (C.c1 + i))
  have e2 : decide ((BitVec.ofNat 32 (C.c2 - 1)).toInt < (BitVec.ofNat 32 (C.c1 + i)).toInt) =
      decide (C.c2 - 1 < C.c1 + i) := by
    rw [toInt_ofNat32 hc31, toInt_ofNat32 hi31]; simp only [decide_eq_decide]; omega
  rw [e2] at hc
  sym =>
  kstep 1
  tactic =>
  simp only [hsf, hof, hc]
  by_cases hend : i + 1 = C.cs.length
  · simp only [decide_eq_true (show C.c2 - 1 < C.c1 + i by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [hend] at hcb
    exact hF' _ (cb_of_cb hcb rfl rfl rfl rfl rfl rfl rfl)
  · simp only [decide_eq_false (show ¬C.c2 - 1 < C.c1 + i by omega), Bool.false_eq_true,
      ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    refine ckpt' fun s2 hs => ?_
    have hi1 : C.c1 + i + 1 < 2 ^ 31 := by omega
    have hrax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 (C.c1 + i + 1) := by
      subst hs; fnorm
      rw [sw_inc hrax (by omega), signExtend_ofNat32' hi1]
    have hrdx2 : s2.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c1 + i + 1) := by
      subst hs; fnorm
      exact sw_inc hrax (by omega)
    have hcb2 : CB C W b w bk wF (C.cp wF (i + 1)) s2 := by
      subst hs; exact cb_of_cb hcb rfl rfl rfl rfl rfl rfl rfl
    have hrbx2 : s2.regs.rbx.toBitVec = C.E.wpp := by subst hs; exact hrbx
    have hr112 : s2.regs.r11.toBitVec = C.E.pl := by subst hs; exact hr11
    have hr102 : s2.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c2 - 1) := by
      subst hs; exact hr10
    exact tailD_spec C hC W b w bk wF hwF i s2 ⟨hcb2, by omega, h.le3, hrax2, hrdx2, hrbx2, hr112,
      hr102⟩ hF'

theorem tailB_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wF : Nat → Int) (hwF : WFr C wF) (s : MachineData) (h : T329 C W b w bk wF s)
    (hF : ∀ s, CB C W b w bk wF (C.cp wF C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 346⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 329⟩ := by
  have hF' : Hd _ := hF
  clear hF
  have hrsp := h.cb.base.rsp
  have hm := h.cb.mem
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hl := cs_len C
  have hlt := h.lt
  have hbw : b .wperm = C.b0 .wperm := h.cb.hb _ (by decide) (by decide) (by decide)
  have hbl : b .lab = C.b0 .lab := h.cb.hb _ (by decide) (by decide) (by decide)
  have hb2 : b .cell2 = C.b0 .cell2 := h.cb.hb _ (by decide) (by decide) (by decide)
  have hp31 : C.c1 + 4 * (C.cs.length / 4) < 2 ^ 31 := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .wperm) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .lab) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cell2) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s' hs => ?_
  have hrbx : s'.regs.rbx.toBitVec = C.E.wpp := by subst hs; fnorm; rw [hbw, hC.wperm]
  have hr11 : s'.regs.r11.toBitVec = C.E.pl := by subst hs; fnorm; rw [hbl, hC.slots.lab]
  have hrdx : s'.regs.rdx.toBitVec = BitVec.ofNat 64 (C.c1 + 4 * (C.cs.length / 4)) := by
    subst hs; fnorm; rw [h.rax, signExtend_ofNat32' hp31]
  have hr10 : s'.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c2 - 1) := by
    subst hs; fnorm; rw [hb2, hC.s2]
  have hrax : s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c1 + 4 * (C.cs.length / 4)) := by
    subst hs; exact h.rax
  have hcb : CB C W b w bk wF (C.cp wF (4 * (C.cs.length / 4))) s' := by
    subst hs; exact cb_of_cb h.cb rfl rfl rfl rfl rfl rfl rfl
  clear hs hm
  exact tailC_spec C hC W b w bk wF hwF _ s' ⟨hcb, hlt, by omega, hrbx, hr11, hrdx, hrax, hr10⟩ hF'

end Blocks

end Track4.Fn.Refine1.Place
