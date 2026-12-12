import Track4.Fn.Refine1.PlaceEntry

/-!
# The placement's setup (`L408c2b`, indices 271–283)

`jl` at index 273 (`cell2 < cell1`) is dead. `rax = cell1`, `rdi = cell2 + 1`, `r8 = cell1 + 1`,
`r10 = workperm`, `r11 = lab`, `rbx = count`; `workperm`'s block opened into its cells.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

namespace PC
variable (C : PC n)

/-- The cell's members, `lab[cell1 + o]`. -/
def mb : Array Nat := members C.st.lab C.c1 C.cs.length
/-- The bucket cursors after `o` placements. -/
def cu (o v : Nat) : Int := cur C.cs C.A C.c1 o v
/-- `workperm` after `o` placements. -/
def wv (wv0 : Nat → Int) (o : Nat) : Nat → Int := wpv C.cs C.A C.c1 C.mb n o wv0
/-- The destination of the `o`-th member. -/
def ds (o : Nat) : Nat := dst C.cs C.A C.c1 o

end PC

/-- `workperm`'s cells, with the bounds that close them back to its block. -/
def WPc (E : Env n) (wv : Nat → Int) : Mem 64 → Prop := CellsAt 4 E.wpp wv E.wpN

/-- The placement loop's head `L408c60` after `o` placements. -/
structure PInv (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (o : Nat)
    (bk : Nat → Int) (wv0 : Nat → Int) (s : MachineData) : Prop where
  hW : W = C.WS
  base : Base C.E s
  mem : MemAt C.E b (Bd C.E (arrInt C.st.lab) (arrInt W.ptn) W.numcells w C.cnt bk
    (WPc C.E (C.wv wv0 o))) s
  hb : ∀ f, f ≠ .code → f ≠ .hint → f ≠ .maxpos → b f = C.b0 f
  scal : Scal b W
  act : SetRep (fun _ => w) 1 W.active
  rsi : s.regs.rsi.toBitVec = w
  bk : ∀ v, C.A ≤ v → v ≤ C.B → bk v = C.cu o v
  wB : 0 ≤ C.E.nb .workpermSz ∧ (C.E.wpN = 0 ∨
    (0 ≤ C.E.nb .workperm ∧ C.E.nb .workperm + 4 * C.E.wpN ≤ 2 ^ 47))
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (C.c1 + o)
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (C.c2 + 1)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (C.c1 + 1)
  rbx : s.regs.rbx.toBitVec = C.E.pcnt
  r10 : s.regs.r10.toBitVec = C.E.wpp
  r11 : s.regs.r11.toBitVec = C.E.pl
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2
  r14 : s.regs.r14.toBitVec = C.E.bkp

theorem sep_dyn {c p : Int} {R : Mem 64 → Prop} {m : Mem 64} (h : (DynBlock 4 c p ⋆ R) m) :
    ∃ vs, (CellsAt 4 (BitVec.ofInt 64 p) vs c.toNat ⋆ R) m ∧
      0 ≤ c ∧ (c.toNat = 0 ∨ (0 ≤ p ∧ p + 4 * c.toNat ≤ 2 ^ 47)) := by
  obtain ⟨a, b, hu, hi, ha, hb⟩ := h
  obtain ⟨vs, hvs⟩ := dyn_open ha (by decide)
  exact ⟨vs, ⟨a, b, hu, hi, hvs, hb⟩, ha.1, ha.2.1⟩

theorem sub32 {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem rdi_val {c1 c2 : Nat} (h : c1 < c2) (h2 : c2 < 2 ^ 31) :
    BitVec.ofNat 64 c1 + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (c2 - 1 - c1)) +
        BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1))) = BitVec.ofNat 64 (c2 + 1) := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section Blocks
variable [WellFormedLayout refine1Prog]

theorem setup_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk : Nat → Int) (s : MachineData) (h : SDone C W b w bk s)
    (hk : ∀ b w bk wv0 s, PInv C W b w 0 bk wv0 s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 284⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 271⟩ := by
  have hrsp := h.base.rsp
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hb1 : b .cell1 = C.b0 .cell1 := h.hb _ (by decide) (by decide) (by decide)
  have hb2 : b .cell2 = C.b0 .cell2 := h.hb _ (by decide) (by decide) (by decide)
  have hbx : b .cell1x = C.b0 .cell1x := h.hb _ (by decide) (by decide) (by decide)
  have hbw : b .wperm = C.b0 .wperm := h.hb _ (by decide) (by decide) (by decide)
  have hbl : b .lab = C.b0 .lab := h.hb _ (by decide) (by decide) (by decide)
  have hbc : b .cnt = C.b0 .cnt := h.hb _ (by decide) (by decide) (by decide)
  have hm := h.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cell1) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st0
  have hv : v = BitVec.ofNat 32 C.c2 - BitVec.ofNat 32 C.c1 := by
    fnorm; rw [hb1, hC.s1, h.r13]
  have hsf : st0.sf = (BitVec.ofNat 32 C.c2 - BitVec.ofNat 32 C.c1).msb := by
    simp (config := { zetaDelta := true }) only [hv]
  have hof : st0.of = ((BitVec.ofNat 32 C.c2 - BitVec.ofNat 32 C.c1).toInt !=
      (BitVec.ofNat 32 C.c2).toInt - (BitVec.ofNat 32 C.c1).toInt) := by
    fnorm; rw [hb1, hC.s1, h.r13]
  clear_value st0 v
  sym =>
  kstep 1
  tactic =>
  have hc := cond_l32 (BitVec.ofNat 32 C.c2) (BitVec.ofNat 32 C.c1)
  have e2 : decide ((BitVec.ofNat 32 C.c2).toInt < (BitVec.ofNat 32 C.c1).toInt) = false := by
    rw [toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]; simp only [decide_eq_false_iff_not]; omega
  rw [e2] at hc
  simp only [hsf, hof, hc, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cell2) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cell1) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cell1x) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .wperm) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .lab) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .cnt) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 3
  tactic =>
  rename_i v1 _ v2 _
  have hv1 : v1 = BitVec.ofNat 32 (C.c2 - 1 - C.c1) := by
    fnorm; rw [hb2, hC.s2, hb1, hC.s1, sub32 (by omega) (by omega)]
  clear_value v1; subst hv1
  have hv2 : v2 = BitVec.ofNat 64 (C.c2 + 1) := by
    fnorm; rw [hbx, hC.s1x, rdi_val hc12 (by omega)]
  clear_value v2; subst hv2
  obtain ⟨wv0, hWm, hc0, hcb⟩ := sep_dyn ((memAt_focus C.E (bd_wp C.E _ _ _ _ _ _ _)).1 hm)
  refine hk b w bk wv0 _ ⟨h.hW, ⟨hrsp, h.base.df, h.base.rom⟩, ?_, h.hb, h.scal, h.act, h.rsi, ?_,
    ⟨hc0, hcb⟩, ?_, rfl, ?_, ?_, ?_, ?_, h.r13, h.r14⟩
  · refine (memAt_focus C.E (bd_wp C.E _ _ _ _ _ _ _)).2 ?_
    rw [WPc, PC.wv, wpv_zero]; exact hWm
  · intro v h1 h2; rw [h.bk v h1 h2, PC.cu, cur_zero (cs_mem_A C) h1]
  · fnorm; rw [hbx, hC.s1x]; rfl
  · fnorm
    rw [hbx, hC.s1x, show BitVec.ofInt 64 0 = 0#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl, BitVec.add_zero, BitVec.ofNat_add]
  · fnorm; rw [hbc, hC.slots.cnt]
  · fnorm; rw [hbw, hC.wperm]
  · fnorm; rw [hbl, hC.slots.lab]

end Blocks

end Track4.Fn.Refine1.Place
