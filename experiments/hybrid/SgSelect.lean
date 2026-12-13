import SgBlocksC
import SgImgOps

/-!
# `part_select`: the splitter, `DELELEMENT`, its `MASH` and `RESETMARKS1`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `.Lclr1`: `vm1[j] = 0` for `j ∈ [i, vm1sz)`. -/
theorem loop_clr1 (S : St) (r1 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (hrsi : r1.rsi.toBitVec = E.vm1) (hrcx : r1.rcx.toBitVec = BitVec.ofNat 64 E.P.vm1sz)
    (cont : ∀ d : MachineData, d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 E.P.vm1sz) } →
      d.zmms = z → d.df = df →
      E.Img { S with vm1 := fun j => if j < E.P.vm1sz then 0 else S.vm1 j } d.dmem → At 93 d Q) :
    ∀ t i (d : MachineData), i + t = E.P.vm1sz →
      d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 i) } → d.zmms = z → d.df = df →
      E.Img { S with vm1 := fun j => if j < i then 0 else S.vm1 j } d.dmem → At 90 d Q := by
  have hsz : E.P.vm1sz < 2 ^ 64 := by have := h.vm1_lt; omega
  have hsz' : (BitVec.ofNat 64 E.P.vm1sz).toNat = E.P.vm1sz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
  intro t
  induction t with
  | zero =>
    intro i d hi hd hz hdf himg
    refine At.seq (blk_clrt1 d i (BitVec.ofNat 64 E.P.vm1sz) (by omega) (by rw [hd]) (by rw [hd]; exact hrcx)) fun d1 r1' z1 m1 df1 => ?_
    rw [hsz', if_neg (by omega)]
    have hi' : i = E.P.vm1sz := by omega
    subst hi'
    exact cont d1 (by rw [r1', hd]) (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
  | succ t ih =>
    intro i d hi hd hz hdf himg
    refine At.seq (blk_clrt1 d i (BitVec.ofNat 64 E.P.vm1sz) (by omega) (by rw [hd]) (by rw [hd]; exact hrcx)) fun d1 r1' z1 m1 df1 => ?_
    rw [hsz', if_pos (by omega)]
    have himg1 : E.Img { S with vm1 := fun j => if j < i then 0 else S.vm1 j } d1.dmem := by rw [m1]; exact himg
    have hl := h.load_vm1 himg1 i (by omega)
    refine At.seq (blk_clr1 d1 E.vm1 i (by omega) (by rw [r1', hd]) (by rw [r1', hd]; exact hrsi)
      (by rw [hl]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    have hs := h.store_vm1 himg1 i (by omega) 0
    rw [show (BitVec.ofInt 16 (0 : Int)).toInt = 0 from rfl] at hs
    have e : upd (fun j => if j < i then (0 : Int) else S.vm1 j) i 0 =
        fun j => if j < i + 1 then 0 else S.vm1 j := by
      funext j; simp only [upd]; by_cases hj : j = i
      · simp [hj]
      · simp only [hj, ↓reduceIte]; by_cases h1 : j < i <;> simp [h1] <;> omega
    rw [e] at hs
    exact ih (i + 1) d2 (by omega) (by rw [r2, r1', hd]) (by rw [z2, z1, hz]) (by rw [df2, df1, hdf])
      (by rw [m2]; exact Ctx.img_congr rfl hs)

/-- Instructions 78-93: `RESETMARKS1`. -/
theorem marks1 {s2 : St} (r0 : Reg64s) (z : RegZmms) (df : Bool) (hrdi : r0.rdi.toBitVec = E.A)
    (hmv : 1 ≤ s2.mv1 ∧ s2.mv1 ≤ 32000) (Q : MachineState → Prop)
    (cont : ∀ d' : MachineData, (∃ a b c e : UInt64, d'.regs = { r0 with rax := a, rdx := b, rsi := c, rcx := e }) →
      d'.zmms = z → d'.df = df →
      E.Img { s2 with vm1 := (resetMarks E.P.vm1sz s2.vm1 s2.mv1).1, mv1 := (resetMarks E.P.vm1sz s2.vm1 s2.mv1).2 }
        d'.dmem → At 94 d' Q)
    (d : MachineData) (hd : d.regs = r0) (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img s2 d.dmem) :
    At 78 d Q := by
  have hsz : E.P.vm1sz < 2 ^ 64 := by have := h.vm1_lt; omega
  obtain ⟨mv, hmvd⟩ : ∃ mv : Nat, s2.mv1 = mv := ⟨s2.mv1.toNat, by omega⟩
  have hl := h.load_tail himg 1 (by decide)
  rw [show tailf s2 1 = s2.mv1 by simp [tailf], hmvd] at hl
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hl
  have hv : Mem.loadInt d.dmem (E.A + 152#64) 4 = some ((BitVec.ofNat 32 mv).toNat : Int) := by
    rw [toNat_ofNat32' _ (by omega)]; exact hl
  refine At.seq (blk_mv1 d E.A (BitVec.ofNat 32 mv) (by rw [hd]; exact hrdi) hv (by rw [hv]; rfl))
    fun d1 r1 z1 m1 df1 => ?_
  have ev : BitVec.ofNat 32 mv + 1#32 = BitVec.ofInt 32 (s2.mv1 + 1) := by
    rw [hmvd, show ((mv : Int) + 1) = ((mv + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast, BitVec.ofNat_add]
  have himg1 : E.Img { s2 with mv1 := s2.mv1 + 1 } d1.dmem := by
    rw [m1, ev]; exact h.store_mv1 himg _
  rw [toInt_ofNat32 _ (by omega)]
  by_cases hlt : (mv : Int) < 32000
  · rw [if_pos hlt]
    refine cont d1 ⟨_, _, r0.rsi, r0.rcx, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) ?_
    have : resetMarks E.P.vm1sz s2.vm1 s2.mv1 = (s2.vm1, s2.mv1 + 1) := by
      simp only [resetMarks]; rw [if_neg (by omega)]
    rw [this]
    exact Ctx.img_congr rfl himg1
  · rw [if_neg hlt]
    have h80 : Mem.loadInt d1.dmem (E.A + 80#64) 8 = some (E.vm1.toNat : Int) := by
      rw [show E.A + 80#64 = E.A + BitVec.ofNat 64 80 from rfl, h.load_struct himg1 80 8 (by decide)]
      exact h.p_vm1
    have h96 : Mem.loadInt d1.dmem (E.A + 96#64) 8 = some ((BitVec.ofNat 64 E.P.vm1sz).toNat : Int) := by
      rw [show E.A + 96#64 = E.A + BitVec.ofNat 64 96 from rfl, h.load_struct himg1 96 8 (by decide),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
      exact h.f_vm1sz
    refine At.seq (blk_clrinit1 d1 E.A E.vm1 (BitVec.ofNat 64 E.P.vm1sz) (by rw [r1, hd]; exact hrdi) h80 h96)
      fun d2 r2 z2 m2 df2 => ?_
    refine loop_clr1 h { s2 with mv1 := s2.mv1 + 1 } d2.regs d2.zmms d2.df Q (by rw [r2]) (by rw [r2]) ?_
      E.P.vm1sz 0 d2 (by omega) (by rw [r2]) rfl rfl ?_
    · intro d3 hd3 hz3 hdf3 himg3
      have hm3 : (Mem.loadInt d3.dmem (E.A + 152#64) 4).isSome := by
        rw [show E.A + 152#64 = E.A + BitVec.ofNat 64 (148 + 4 * 1) from rfl, h.load_tail himg3 1 (by decide)]
        rfl
      refine At.seq (blk_mvone1 d3 E.A (by rw [hd3, r2, r1, hd]; exact hrdi) hm3) fun d4 r4 z4 m4 df4 => ?_
      refine cont d4 ⟨_, _, _, _, by rw [r4, hd3, r2, r1, hd]⟩ (by rw [z4, hz3, z2, z1, hz])
        (by rw [df4, hdf3, df2, df1, hdf]) ?_
      have : resetMarks E.P.vm1sz s2.vm1 s2.mv1 = (fun j => if j < E.P.vm1sz then 0 else s2.vm1 j, 1) := by
        simp only [resetMarks]; rw [if_pos (by omega)]
      rw [this, m4]
      have := h.store_mv1 himg3 1
      exact Ctx.img_congr rfl this
    · rw [m2]
      refine Ctx.img_congr ?_ himg1
      simp only [Ctx.regions]
      congr

end

end NautyVerified.Hybrid.SgAsm
