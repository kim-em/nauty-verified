import SgSelect

/-!
# The trivial hit pass: `RESETMARKS2` and the pass over the splitter's row
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `.Lclr2`: `vm2[j] = 0` for `j ∈ [i, vm2sz)`. -/
theorem loop_clr2 (S : St) (r1 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (hrsi : r1.rsi.toBitVec = E.vm2) (hrcx : r1.rcx.toBitVec = BitVec.ofNat 64 E.P.vm2sz)
    (cont : ∀ d : MachineData, d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 E.P.vm2sz) } →
      d.zmms = z → d.df = df →
      E.Img { S with vm2 := fun j => if j < E.P.vm2sz then 0 else S.vm2 j } d.dmem → At 114 d Q) :
    ∀ t i (d : MachineData), i + t = E.P.vm2sz →
      d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 i) } → d.zmms = z → d.df = df →
      E.Img { S with vm2 := fun j => if j < i then 0 else S.vm2 j } d.dmem → At 111 d Q := by
  have hsz : E.P.vm2sz < 2 ^ 64 := by have := h.vm2_lt; omega
  have hsz' : (BitVec.ofNat 64 E.P.vm2sz).toNat = E.P.vm2sz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
  intro t
  induction t with
  | zero =>
    intro i d hi hd hz hdf himg
    refine At.seq (blk_clrt2 d i (BitVec.ofNat 64 E.P.vm2sz) (by omega) (by rw [hd]) (by rw [hd]; exact hrcx)) fun d1 r1' z1 m1 df1 => ?_
    rw [hsz', if_neg (by omega)]
    have hi' : i = E.P.vm2sz := by omega
    subst hi'
    exact cont d1 (by rw [r1', hd]) (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
  | succ t ih =>
    intro i d hi hd hz hdf himg
    refine At.seq (blk_clrt2 d i (BitVec.ofNat 64 E.P.vm2sz) (by omega) (by rw [hd]) (by rw [hd]; exact hrcx)) fun d1 r1' z1 m1 df1 => ?_
    rw [hsz', if_pos (by omega)]
    have himg1 : E.Img { S with vm2 := fun j => if j < i then 0 else S.vm2 j } d1.dmem := by rw [m1]; exact himg
    have hl := h.load_vm2 himg1 i (by omega)
    refine At.seq (blk_clr2 d1 E.vm2 i (by omega) (by rw [r1', hd]) (by rw [r1', hd]; exact hrsi)
      (by rw [hl]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    have hs := h.store_vm2 himg1 i (by omega) 0
    rw [show (BitVec.ofInt 16 (0 : Int)).toInt = 0 from rfl] at hs
    have e : upd (fun j => if j < i then (0 : Int) else S.vm2 j) i 0 =
        fun j => if j < i + 1 then 0 else S.vm2 j := by
      funext j; simp only [upd]; by_cases hj : j = i
      · simp [hj]
      · simp only [hj, ↓reduceIte]; by_cases h1 : j < i <;> simp [h1] <;> omega
    rw [e] at hs
    exact ih (i + 1) d2 (by omega) (by rw [r2, r1', hd]) (by rw [z2, z1, hz]) (by rw [df2, df1, hdf])
      (by rw [m2]; exact Ctx.img_congr rfl hs)

/-- Instructions 99-114: `RESETMARKS2`. -/
theorem marks2 {s2 : St} (r0 : Reg64s) (z : RegZmms) (df : Bool) (hrdi : r0.rdi.toBitVec = E.A)
    (hmv : 1 ≤ s2.mv2 ∧ s2.mv2 ≤ 32000) (Q : MachineState → Prop)
    (cont : ∀ d' : MachineData, (∃ a b c e : UInt64, d'.regs = { r0 with rax := a, rdx := b, rsi := c, rcx := e }) →
      d'.zmms = z → d'.df = df →
      E.Img { s2 with vm2 := (resetMarks E.P.vm2sz s2.vm2 s2.mv2).1, mv2 := (resetMarks E.P.vm2sz s2.vm2 s2.mv2).2 }
        d'.dmem → At 115 d' Q)
    (d : MachineData) (hd : d.regs = r0) (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img s2 d.dmem) :
    At 99 d Q := by
  have hsz : E.P.vm2sz < 2 ^ 64 := by have := h.vm2_lt; omega
  obtain ⟨mv, hmvd⟩ : ∃ mv : Nat, s2.mv2 = mv := ⟨s2.mv2.toNat, by omega⟩
  have hl := h.load_tail himg 2 (by decide)
  rw [show tailf s2 2 = s2.mv2 by simp [tailf], hmvd] at hl
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hl
  have hv : Mem.loadInt d.dmem (E.A + 156#64) 4 = some ((BitVec.ofNat 32 mv).toNat : Int) := by
    rw [toNat_ofNat32' _ (by omega)]; exact hl
  refine At.seq (blk_mv2 d E.A (BitVec.ofNat 32 mv) (by rw [hd]; exact hrdi) hv (by rw [hv]; rfl))
    fun d1 r1 z1 m1 df1 => ?_
  have ev : BitVec.ofNat 32 mv + 1#32 = BitVec.ofInt 32 (s2.mv2 + 1) := by
    rw [hmvd, show ((mv : Int) + 1) = ((mv + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast, BitVec.ofNat_add]
  have himg1 : E.Img { s2 with mv2 := s2.mv2 + 1 } d1.dmem := by
    rw [m1, ev]; exact h.store_mv2 himg _
  rw [toInt_ofNat32 _ (by omega)]
  by_cases hlt : (mv : Int) < 32000
  · rw [if_pos hlt]
    refine cont d1 ⟨_, _, r0.rsi, r0.rcx, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf]) ?_
    have : resetMarks E.P.vm2sz s2.vm2 s2.mv2 = (s2.vm2, s2.mv2 + 1) := by
      simp only [resetMarks]; rw [if_neg (by omega)]
    rw [this]
    exact Ctx.img_congr rfl himg1
  · rw [if_neg hlt]
    have h88 : Mem.loadInt d1.dmem (E.A + 88#64) 8 = some (E.vm2.toNat : Int) := by
      rw [show E.A + 88#64 = E.A + BitVec.ofNat 64 88 from rfl, h.load_struct himg1 88 8 (by decide)]
      exact h.p_vm2
    have h104 : Mem.loadInt d1.dmem (E.A + 104#64) 8 = some ((BitVec.ofNat 64 E.P.vm2sz).toNat : Int) := by
      rw [show E.A + 104#64 = E.A + BitVec.ofNat 64 104 from rfl, h.load_struct himg1 104 8 (by decide),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
      exact h.f_vm2sz
    refine At.seq (blk_clrinit2 d1 E.A E.vm2 (BitVec.ofNat 64 E.P.vm2sz) (by rw [r1, hd]; exact hrdi) h88 h104)
      fun d2 r2 z2 m2 df2 => ?_
    refine loop_clr2 h { s2 with mv2 := s2.mv2 + 1 } d2.regs d2.zmms d2.df Q (by rw [r2]) (by rw [r2]) ?_
      E.P.vm2sz 0 d2 (by omega) (by rw [r2]) rfl rfl ?_
    · intro d3 hd3 hz3 hdf3 himg3
      have hm3 : (Mem.loadInt d3.dmem (E.A + 156#64) 4).isSome := by
        rw [show E.A + 156#64 = E.A + BitVec.ofNat 64 (148 + 4 * 2) from rfl, h.load_tail himg3 2 (by decide)]
        rfl
      refine At.seq (blk_mvone2 d3 E.A (by rw [hd3, r2, r1, hd]; exact hrdi) hm3) fun d4 r4 z4 m4 df4 => ?_
      refine cont d4 ⟨_, _, _, _, by rw [r4, hd3, r2, r1, hd]⟩ (by rw [z4, hz3, z2, z1, hz])
        (by rw [df4, hdf3, df2, df1, hdf]) ?_
      have : resetMarks E.P.vm2sz s2.vm2 s2.mv2 = (fun j => if j < E.P.vm2sz then 0 else s2.vm2 j, 1) := by
        simp only [resetMarks]; rw [if_pos (by omega)]
      rw [this, m4]
      have := h.store_mv2 himg3 1
      exact Ctx.img_congr rfl this
    · rw [m2]
      refine Ctx.img_congr ?_ himg1
      simp only [Ctx.regions]
      congr


end

end NautyVerified.Hybrid.SgAsm
