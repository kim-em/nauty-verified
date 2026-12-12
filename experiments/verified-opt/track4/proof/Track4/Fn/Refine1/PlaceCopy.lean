import Track4.Fn.Refine1.PlacePlace

/-!
# Copying the placed cell back (`L408c92`, indices 295–306)

`lab[cell1..cell2] = workperm[cell1..cell2]`: a scalar loop (`L408f77`) if the two blocks are
within 8 bytes or the cell has at most 3 members, else 16-byte moves (`L408ce0`) and a tail.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

/-- `lab` with its first `i` cell positions copied from `wF`. -/
def PC.cp (C : PC n) (wF : Nat → Int) (i : Nat) : Nat → Int :=
  fun q => if C.c1 ≤ q ∧ q < C.c1 + i then wF q else arrInt C.st.lab q

theorem cp_zero (C : PC n) (wF : Nat → Int) : C.cp wF 0 = arrInt C.st.lab := by
  funext q; simp only [PC.cp]; rw [if_neg (by omega)]

theorem cp_succ (C : PC n) (wF : Nat → Int) (i : Nat) :
    C.cp wF (i + 1) = upd (C.cp wF i) (C.c1 + i) (wF (C.c1 + i)) := by
  funext q; simp only [PC.cp, upd]
  by_cases h : q = C.c1 + i
  · subst h; rw [if_pos (by omega), if_pos rfl]
  · rw [if_neg h]
    by_cases h2 : C.c1 ≤ q ∧ q < C.c1 + i
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

/-- What the copy keeps: everything of the state but `lab`'s values and the registers. -/
structure CB (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (lab : Nat → Int) (s : MachineData) : Prop where
  hW : W = C.WS
  base : Base C.E s
  mem : MemAt C.E b (Bd C.E lab (arrInt W.ptn) W.numcells w C.cnt bk (WPc C.E wF)) s
  hb : ∀ f, f ≠ .code → f ≠ .hint → f ≠ .maxpos → b f = C.b0 f
  scal : Scal b W
  act : SetRep (fun _ => w) 1 W.active
  rsi : s.regs.rsi.toBitVec = w
  wB : 0 ≤ C.E.nb .workpermSz ∧ (C.E.wpN = 0 ∨
    (0 ≤ C.E.nb .workperm ∧ C.E.nb .workperm + 4 * C.E.wpN ≤ 2 ^ 47))
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 C.c2
  r14 : s.regs.r14.toBitVec = C.E.bkp

/-- `L408f77` (index 494). -/
structure S494 (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (s : MachineData) : Prop where
  cb : CB C W b w bk wF (arrInt C.st.lab) s
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (C.c1 + 1)
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (C.c2 + 1)
  r11 : s.regs.r11.toBitVec = C.E.wpp

/-- Index 307, a cell of at least 4 members. -/
structure V307 (C : PC n) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64) (bk wF : Nat → Int)
    (s : MachineData) : Prop where
  cb : CB C W b w bk wF (arrInt C.st.lab) s
  len4 : 4 ≤ C.cs.length
  rcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (C.c2 - 1 - C.c1)
  rbx : s.regs.rbx.toBitVec = cellAddr 4 C.E.pl C.c1
  r11 : s.regs.r11.toBitVec = C.E.wpp

theorem cb_of_pinv {C : PC n} {W : RefineSt n} {b : FrameF → Int} {w : BitVec 64} {o : Nat}
    {bk wv0 : Nat → Int} {s d : MachineData} (h : PInv C W b w o bk wv0 s) (hd : d.dmem = s.dmem)
    (hrsp : d.regs.rsp = s.regs.rsp) (hdf : d.df = s.df) (hrom : d.rom = s.rom)
    (hrsi : d.regs.rsi = s.regs.rsi) (hr13 : d.regs.r13 = s.regs.r13)
    (hr14 : d.regs.r14 = s.regs.r14) :
    CB C W b w bk (C.wv wv0 o) (arrInt C.st.lab) d :=
  ⟨h.hW, ⟨by rw [hrsp]; exact h.base.rsp, by rw [hdf]; exact h.base.df,
    by rw [hrom]; exact h.base.rom.1, by rw [hd]; exact h.base.rom.2⟩,
    by unfold MemAt; rw [hd]; exact h.mem, h.hb, h.scal, h.act, by rw [hrsi]; exact h.rsi, h.wB,
    by rw [hr13]; exact h.r13, by rw [hr14]; exact h.r14⟩

theorem lea1 (x : Nat) (hx : x + 1 < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 x) + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (x + 1) := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl,
    BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section Blocks
variable [WellFormedLayout refine1Prog]

theorem alias_spec (C : PC n) (hC : C.Ok) (W : RefineSt n) (b : FrameF → Int) (w : BitVec 64)
    (bk wv0 : Nat → Int) (s : MachineData) (h : PInv C W b w C.cs.length bk wv0 s)
    (hS : ∀ s, S494 C W b w bk (C.wv wv0 C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 494⟩)
    (hV : ∀ s, V307 C W b w bk (C.wv wv0 C.cs.length) s →
      Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 307⟩) :
    Eventually (step1 refine1Prog.toExecutable) (Q C) ⟨s, refine1Prog.toExecutable.addrOf 295⟩ := by
  have hS' : Hd _ := hS
  have hV' : Hd _ := hV
  clear hS hV
  have hrsp := h.base.rsp
  have hn64 := hC.eok.n64
  have hc2n := hC.cok.c2n
  have hc12 := hC.cok.c12
  have hl := cs_len C
  have hm := h.mem
  have hbw : b .wperm = C.b0 .wperm := h.hb _ (by decide) (by decide) (by decide)
  have hbd : b .diff = C.b0 .diff := h.hb _ (by decide) (by decide) (by decide)
  have hbl : b .labc = C.b0 .labc := h.hb _ (by decide) (by decide) (by decide)
  have hbo : b .off4p = C.b0 .off4p := h.hb _ (by decide) (by decide) (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (frame_load hm .off4p) ?_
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
    refine sep_at_eq (frame_load hm .labc) ?_
    simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 5
  tactic =>
  rename_i v2 _ v1 _ v _
  clear_value v2 v1 v
  split
  · sym => kstep 0; tactic =>
    exact hS' _ ⟨cb_of_pinv h rfl rfl rfl rfl rfl rfl rfl, h.r8, h.rdi,
      by fnorm; rw [hbw, hC.wperm]⟩
  · sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq (frame_load hm .diff) ?_
      simp only [FrameF.off]; kaddr; rw [hrsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 2
    tactic =>
    rename_i v st0
    have hE : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (b FrameF.diff)) +
        BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (C.c2 - C.c1) := by
      rw [hbd, hC.diff, lea1 _ (by omega)]; congr 1; omega
    have hv : v = BitVec.ofNat 32 (C.c2 - C.c1) - 2#32 := by fnorm; rw [hE]
    have hcf : st0.cf = decide (C.c2 - C.c1 < 2) := by
      fnorm; rw [hE]; refine (cond_b32 _ _).trans ?_
      simp only [BitVec.toNat_ofNat, decide_eq_decide]; omega
    have hzf : st0.zf = decide (C.c2 - C.c1 = 2) := by
      fnorm; rw [hE]; exact (cond_z32 _ _).trans (ofN32_inj (by omega) (by omega))
    clear_value st0 v
    sym =>
    kstep 1
    tactic =>
    by_cases hle : C.c2 - C.c1 ≤ 2
    · have e : (st0.cf || st0.zf) = true := by
        rw [hcf, hzf]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      simp only [e, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact hS' _ ⟨cb_of_pinv h rfl rfl rfl rfl rfl rfl rfl, h.r8, h.rdi,
        by fnorm; rw [hbw, hC.wperm]⟩
    · have e : (st0.cf || st0.zf) = false := by
        rw [hcf, hzf]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [e, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact hV' _ ⟨cb_of_pinv h rfl rfl rfl rfl rfl rfl rfl, by omega,
        by fnorm; rw [hbd, hC.diff], by fnorm; rw [hbl, hC.labc], by fnorm; rw [hbw, hC.wperm]⟩

end Blocks

end Track4.Fn.Refine1.Place
