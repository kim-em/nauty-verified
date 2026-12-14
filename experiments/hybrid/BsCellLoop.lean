import BsCell

/-!
# The cell loop of `bestcell_sg_core`, one cell at a time

`Cl` is what the registers keep in the cell loop (`.Lcl`, 79): the struct pointer, the region
bases, `nnt`, `n`, `rsp`, and the loop's `i`, `maxcnt`, `j`. `cell_tail` runs the stack loop
and the best update from 159 back to the head, `cell_body` one cell from the degree test (84),
following `cellStep`, and `loop_cl` the loop from 79 to the result (183), following `cellLoop`.
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (upd i32)

set_option linter.deprecated false

/-- The cell loop's registers at cell `i` with `maxcnt = mc` and best `j`. -/
structure Cl (E : Ctx) (nnt i : Nat) (mc : Int) (j : Nat) (r : Reg64s) : Prop where
  rdi : r.rdi.toBitVec = E.A
  r8 : r.r8.toBitVec = E.w2
  r9 : r.r9.toBitVec = E.w3
  r10 : r.r10.toBitVec = E.w3 + BitVec.ofNat 64 (4 * (E.P.n / 2))
  r11 : r.r11.toBitVec = E.w1 + BitVec.ofNat 64 (4 * (E.P.n / 2))
  r12 : r.r12.toBitVec = BitVec.ofNat 64 nnt
  rcx : r.rcx.toBitVec = BitVec.ofNat 64 E.P.n
  rsp : r.rsp = E.s0.regs.rsp
  r13 : r.r13.toBitVec = BitVec.ofNat 64 i
  r14 : r.r14.toBitVec = BitVec.ofInt 64 mc
  r15 : r.r15.toBitVec = BitVec.ofNat 64 j
  mc1 : -1 ≤ mc
  mc2 : mc ≤ nnt
  jlt : j < nnt

/-- The registers the cell loop keeps across a cell. -/
def fix0 (r : Reg64s) := (r.rdi, r.r8, r.r9, r.r10, r.r11, r.r12, r.rcx, r.rsp)

def fixd (r : Reg64s) := (fix0 r, r.r13, r.r14, r.r15)

theorem Cl.next {E : Ctx} {nnt i : Nat} {mc : Int} {j : Nat} {r : Reg64s} (hC : Cl E nnt i mc j r) (r' : Reg64s)
    (he : fix0 r' = fix0 r) (i' : Nat) (mc' : Int) (j' : Nat) (h13 : r'.r13.toBitVec = BitVec.ofNat 64 i')
    (h14 : r'.r14.toBitVec = BitVec.ofInt 64 mc') (h15 : r'.r15.toBitVec = BitVec.ofNat 64 j') (b1 : -1 ≤ mc')
    (b2 : mc' ≤ nnt) (b3 : j' < nnt) : Cl E nnt i' mc' j' r' := by
  simp only [fix0, Prod.mk.injEq] at he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := he
  exact ⟨by rw [e1]; exact hC.rdi, by rw [e2]; exact hC.r8, by rw [e3]; exact hC.r9, by rw [e4]; exact hC.r10,
    by rw [e5]; exact hC.r11, by rw [e6]; exact hC.r12, by rw [e7]; exact hC.rcx, by rw [e8]; exact hC.rsp,
    h13, h14, h15, b1, b2, b3⟩

theorem Cl.keep {E : Ctx} {nnt i : Nat} {mc : Int} {j : Nat} {r : Reg64s} (hC : Cl E nnt i mc j r) (r' : Reg64s)
    (he : fixd r' = fixd r) : Cl E nnt i mc j r' := by
  simp only [fixd, Prod.mk.injEq] at he
  obtain ⟨e0, e1, e2, e3⟩ := he
  exact hC.next r' e0 i mc j (by rw [e1]; exact hC.r13) (by rw [e2]; exact hC.r14) (by rw [e3]; exact hC.r15) hC.mc1
    hC.mc2 hC.jlt

/-! ## The model's cell step changes only `HITS` -/

theorem count_fst (P : Par) (s : St) (vi di : Nat) : ∃ w3, (count P s vi di).1 = { s with w3 := w3 } := by
  unfold count
  generalize hitPass P s.w2 di vi (s.w3, 0) = x
  obtain ⟨a, b⟩ := x
  dsimp only
  generalize stackPass P s.w1 b 0 (a, 0) = y
  obtain ⟨c, e⟩ := y
  exact ⟨c, rfl⟩

theorem cellStep_snd (P : Par) (i : Nat) (jm : Nat × Int) (s : St) :
    ∃ w3, (cellStep P i jm s).2 = { s with w3 := w3 } := by
  unfold cellStep
  dsimp only
  split
  · obtain ⟨w, hw⟩ := count_fst P s (P.v (P.lab (s.w1 i).toNat).toNat) (P.d (P.lab (s.w1 i).toNat).toNat).toNat
    generalize count P s (P.v (P.lab (s.w1 i).toNat).toNat) (P.d (P.lab (s.w1 i).toNat).toNat).toNat = x at hw
    obtain ⟨s', cnt⟩ := x
    dsimp only at hw ⊢
    split <;> exact ⟨w, hw⟩
  · exact ⟨s.w3, rfl⟩

section cl
variable [Kraken.WellFormedLayout bs]
variable {E : Ctx} (h : E.Ok) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (nnt : Nat)
include h

/-- From the stack loop (159) of cell `i`, after the hit pass, back to the head (79). -/
theorem cell_tail (s : St) (hF : Facts E.P nnt s) (i : Nat) (mc : Int) (j : Nat) (hi : i < nnt) (hc q : Nat)
    (hq : q < 2 ^ 31) (M : Nat → Int) (hI : HInv E.P nnt q M hc) (res : (Nat → Int) × Nat)
    (hres : stackPass E.P s.w1 hc 0 (M, 0) = res)
    (d : MachineData) (hC : Cl E nnt i mc j d.regs) (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 hc)
    (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img { s with w3 := M } d.dmem)
    (cont : ∀ d' : MachineData,
      Cl E nnt (i + 1) (if (res.2 : Int) > mc then res.2 else mc) (if (res.2 : Int) > mc then i else j) d'.regs →
      d'.zmms = z → d'.df = df → E.Img { s with w3 := res.1 } d'.dmem → (∀ c < nnt, res.1 c = 0) → At 79 d' Q) :
    At 159 d Q := by
  have hn := h.n_lt
  have ht2 := hF.t2
  have hhc := hI.hc_le
  refine stk_entry h d.regs z df Q s nnt hc hF hhc hC.r9 hC.r10 hC.r11 hrbx res ?_ q hq M hI hres d rfl hz hdf himg
  intro d1 ax dx si hd1 hz1 hdf1 himg1 hK
  have hcnt : res.2 ≤ nnt := by have := hK.cnt_le; omega
  have hm1 := hC.mc1
  have hm2 := hC.mc2
  have hzero := hK.done
  refine At.seq (blk_cmp d1 res.2 mc (by omega) hm1 (by omega) (by rw [hd1] <;> rfl) (by rw [hd1]; exact hC.r14)) ?_
  intro d2 hr2 hz2 hm2' hdf2
  rw [← hm2'] at himg1
  by_cases hle : (res.2 : Int) ≤ mc
  · rw [if_pos hle]
    refine At.seq (blk_clnext d2 i (by omega) (by rw [hr2, hd1]; exact hC.r13)) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have hng : ¬ (res.2 : Int) > mc := by omega
    rw [if_neg hng, if_neg hng] at cont
    exact cont d3 (hC.next _ (by rw [hr3, hr2, hd1]; rfl) _ _ _ (by rw [hr3] <;> rfl) (by rw [hr3, hr2, hd1]; exact hC.r14)
        (by rw [hr3, hr2, hd1]; exact hC.r15) hm1 hm2 hC.jlt)
      (by rw [hz3, hz2, hz1]) (by rw [hdf3, hdf2, hdf1]) (by rw [hm3]; exact himg1) hzero
  · rw [if_neg hle]
    refine At.seq (blk_upd d2) ?_
    intro d3 hr3 hz3 hm3 hdf3
    refine At.seq (blk_clnext d3 i (by omega) (by rw [hr3, hr2, hd1]; exact hC.r13)) ?_
    intro d4 hr4 hz4 hm4 hdf4
    have hg : (res.2 : Int) > mc := by omega
    rw [if_pos hg, if_pos hg] at cont
    exact cont d4 (hC.next _ (by rw [hr4, hr3, hr2, hd1]; rfl) _ _ _ (by rw [hr4] <;> rfl)
        (by rw [hr4, hr3, hr2, hd1]; exact (BitVec.ofInt_natCast ..).symm)
        (by rw [hr4, hr3, hr2, hd1]; exact hC.r13) (by omega) (by omega) hi)
      (by rw [hz4, hz3, hz2, hz1]) (by rw [hdf4, hdf3, hdf2, hdf1]) (by rw [hm4, hm3]; exact himg1) hzero

end cl

end NautyVerified.Hybrid.BsAsm
