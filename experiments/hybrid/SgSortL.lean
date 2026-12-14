import SgSortQ

/-!
# `sortindirect`'s stack pushes (instructions 773-803) and the partition step (553-803)

The stack `stk[2t], stk[2t+1]` is at `A + 160 + 8t`, `A + 164 + 8t` (the struct's tail).
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

omit [Kraken.WellFormedLayout sg] in
theorem Ctx.Ok.ld_stk0 {s : St} {m : DataMem} (hm : E.Img s m) (t : Nat) (ht : t < 40) (v : Nat)
    (hv : s.stk (2 * t) = v) (hv' : v < 2 ^ 31) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 (160 + 8 * t)) 4 = some ((BitVec.ofNat 32 v).toNat : Int) := by
  have := h.load_tail hm (2 * t + 3) (by omega)
  rw [show 148 + 4 * (2 * t + 3) = 160 + 8 * t by omega,
    show tailf s (2 * t + 3) = s.stk (2 * t) by
      simp only [tailf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1,
    hv, nat_word v hv'] at this
  exact this

omit [Kraken.WellFormedLayout sg] in
theorem Ctx.Ok.ld_stk1 {s : St} {m : DataMem} (hm : E.Img s m) (t : Nat) (ht : t < 40) (v : Nat)
    (hv : s.stk (2 * t + 1) = v) (hv' : v < 2 ^ 31) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 (164 + 8 * t)) 4 = some ((BitVec.ofNat 32 v).toNat : Int) := by
  have := h.load_tail hm (2 * t + 4) (by omega)
  rw [show 148 + 4 * (2 * t + 4) = 164 + 8 * t by omega,
    show tailf s (2 * t + 4) = s.stk (2 * t + 1) by
      simp only [tailf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1,
    hv, nat_word v hv'] at this
  exact this

omit [Kraken.WellFormedLayout sg] in
theorem Ctx.Ok.ld_stkW0 {s : St} {m : DataMem} (hm : E.Img s m) (t : Nat) (ht : t < 40) :
    (Mem.loadInt m (E.A + BitVec.ofNat 64 (160 + 8 * t)) 4).isSome := by
  have := h.load_tail hm (2 * t + 3) (by omega)
  rw [show 148 + 4 * (2 * t + 3) = 160 + 8 * t by omega] at this
  exact some_isSome this

omit [Kraken.WellFormedLayout sg] in
theorem Ctx.Ok.ld_stkW1 {s : St} {m : DataMem} (hm : E.Img s m) (t : Nat) (ht : t < 40) :
    (Mem.loadInt m (E.A + BitVec.ofNat 64 (164 + 8 * t)) 4).isSome := by
  have := h.load_tail hm (2 * t + 4) (by omega)
  rw [show 148 + 4 * (2 * t + 4) = 164 + 8 * t by omega] at this
  exact some_isSome this

omit [Kraken.WellFormedLayout sg] in
theorem Ctx.Ok.st_stk0 {s : St} {m : DataMem} (hm : E.Img s m) (t : Nat) (ht : t < 40) (x : Nat) :
    E.Img { s with stk := upd s.stk (2 * t) (x : Int) }
      (Mem.storeInt m (E.A + BitVec.ofNat 64 (160 + 8 * t)) 4 (BitVec.ofNat 32 x).toInt) := by
  have := h.store_stk hm (2 * t) (by omega) (x : Int)
  rwa [show 148 + 4 * (2 * t + 3) = 160 + 8 * t by omega, BitVec.ofInt_natCast] at this

omit [Kraken.WellFormedLayout sg] in
theorem Ctx.Ok.st_stk1 {s : St} {m : DataMem} (hm : E.Img s m) (t : Nat) (ht : t < 40) (x : Nat) :
    E.Img { s with stk := upd s.stk (2 * t + 1) (x : Int) }
      (Mem.storeInt m (E.A + BitVec.ofNat 64 (164 + 8 * t)) 4 (BitVec.ofNat 32 x).toInt) := by
  have := h.store_stk hm (2 * t + 1) (by omega) (x : Int)
  rwa [show 148 + 4 * (2 * t + 1 + 3) = 164 + 8 * t by omega, BitVec.ofInt_natCast] at this

/-- `pushIf (x0, ba)` from instruction 773 to 778 (`ba` in `ebp`, `x0` in `r14d`). -/
theorem push_a1 (S : St) (Q : MachineState → Prop) (d : MachineData) (t x0 ba : Nat)
    (hx0 : x0 < 2 ^ 31) (hba : ba < 2 ^ 31) (hA : d.regs.rdi.toBitVec = E.A)
    (hr13 : d.regs.r13.toBitVec = BitVec.ofNat 64 t) (hr14 : d.regs.r14.toBitVec = BitVec.ofNat 64 x0)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 ba) (himg : E.Img S d.dmem) (stk' : Nat → Int) (t' : Nat)
    (he : pushIf (some (S.stk, t)) (x0 : Int) (ba : Int) = some (stk', t'))
    (cont : ∀ d' : MachineData, (∃ a b, d'.regs = { d.regs with r13 := a, rax := b }) →
      d'.regs.r13.toBitVec = BitVec.ofNat 64 t' → d'.zmms = d.zmms → d'.df = d.df →
      E.Img { S with stk := stk' } d'.dmem → At 778 d' Q) :
    At 773 d Q := by
  refine At.seq (blk_c1a d ba hba hrbp) fun d1 r1 z1 m1 df1 => ?_
  by_cases hb1 : ba ≤ 1
  · rw [if_pos hb1]
    simp only [pushIf, show ¬ ((ba : Int) > 1) by omega, if_false, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact cont d1 ⟨d.regs.r13, d.regs.rax, by rw [r1]⟩ (by rw [r1]; exact hr13) (by rw [z1]) (by rw [df1])
      (by rw [m1]; exact himg)
  · rw [if_neg hb1]
    simp only [pushIf, push, show ((ba : Int) > 1) by omega, if_true] at he
    by_cases ht' : 40 ≤ t
    · simp [if_neg (show ¬ t < 40 by omega)] at he
    have ht : t < 40 := by omega
    simp only [if_pos ht, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have himg1 := h.st_stk0 himg t ht x0
    have himg2 := h.st_stk1 himg1 t ht ba
    refine At.seq (blk_pa1 d1 E.A t x0 ba (by omega) hx0 hba (by rw [r1]; exact hA) (by rw [r1]; exact hr13)
      (by rw [r1]; exact hr14) (by rw [r1]; exact hrbp) (by rw [m1]; exact h.ld_stkW0 himg t ht)
      (by rw [m1]; exact h.ld_stkW1 himg1 t ht)) fun d2 r2 z2 m2 df2 => ?_
    exact cont d2 ⟨_, d.regs.rax, by rw [r2, r1]⟩ (by rw [r2]) (by rw [z2, z1]) (by rw [df2, df1])
      (by rw [m2, m1]; exact himg2)

/-- `pushIf (x0, ba)` from instruction 797 to 526 (`ba` in `ebp`, `x0` in `r14d`). -/
theorem push_a2 (S : St) (Q : MachineState → Prop) (d : MachineData) (t x0 ba : Nat)
    (hx0 : x0 < 2 ^ 31) (hba : ba < 2 ^ 31) (hA : d.regs.rdi.toBitVec = E.A)
    (hr13 : d.regs.r13.toBitVec = BitVec.ofNat 64 t) (hr14 : d.regs.r14.toBitVec = BitVec.ofNat 64 x0)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 ba) (himg : E.Img S d.dmem) (stk' : Nat → Int) (t' : Nat)
    (he : pushIf (some (S.stk, t)) (x0 : Int) (ba : Int) = some (stk', t'))
    (cont : ∀ d' : MachineData, (∃ a b, d'.regs = { d.regs with r13 := a, rax := b }) →
      d'.regs.r13.toBitVec = BitVec.ofNat 64 t' → d'.zmms = d.zmms → d'.df = d.df →
      E.Img { S with stk := stk' } d'.dmem → At 526 d' Q) :
    At 797 d Q := by
  refine At.seq (blk_c1d d ba hba hrbp) fun d1 r1 z1 m1 df1 => ?_
  by_cases hb1 : ba ≤ 1
  · rw [if_pos hb1]
    simp only [pushIf, show ¬ ((ba : Int) > 1) by omega, if_false, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact cont d1 ⟨d.regs.r13, d.regs.rax, by rw [r1]⟩ (by rw [r1]; exact hr13) (by rw [z1]) (by rw [df1])
      (by rw [m1]; exact himg)
  · rw [if_neg hb1]
    simp only [pushIf, push, show ((ba : Int) > 1) by omega, if_true] at he
    by_cases ht' : 40 ≤ t
    · simp [if_neg (show ¬ t < 40 by omega)] at he
    have ht : t < 40 := by omega
    simp only [if_pos ht, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have himg1 := h.st_stk0 himg t ht x0
    have himg2 := h.st_stk1 himg1 t ht ba
    refine At.seq (blk_pa2 d1 E.A t x0 ba (by omega) hx0 hba (by rw [r1]; exact hA) (by rw [r1]; exact hr13)
      (by rw [r1]; exact hr14) (by rw [r1]; exact hrbp) (by rw [m1]; exact h.ld_stkW0 himg t ht)
      (by rw [m1]; exact h.ld_stkW1 himg1 t ht)) fun d2 r2 z2 m2 df2 => ?_
    exact cont d2 ⟨_, d.regs.rax, by rw [r2, r1]⟩ (by rw [r2]) (by rw [z2, z1]) (by rw [df2, df1])
      (by rw [m2, m1]; exact himg2)

/-- `pushIf (x0 + (nn - dc), dc)` from instruction 778 to 526 (`dc` in `ecx`, `nn` in `r12d`). -/
theorem push_b1 (S : St) (Q : MachineState → Prop) (d : MachineData) (t x0 nn dc : Nat)
    (hdc : dc ≤ nn) (hs : x0 + nn < 2 ^ 31) (hA : d.regs.rdi.toBitVec = E.A)
    (hr13 : d.regs.r13.toBitVec = BitVec.ofNat 64 t) (hr14 : d.regs.r14.toBitVec = BitVec.ofNat 64 x0)
    (hr12 : d.regs.r12.toBitVec = BitVec.ofNat 64 nn)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 dc) (himg : E.Img S d.dmem) (stk' : Nat → Int) (t' : Nat)
    (he : pushIf (some (S.stk, t)) ((x0 + (nn - dc) : Nat) : Int) (dc : Int) = some (stk', t'))
    (cont : ∀ d' : MachineData, (∃ a b, d'.regs = { d.regs with r13 := a, rax := b }) →
      d'.regs.r13.toBitVec = BitVec.ofNat 64 t' → d'.zmms = d.zmms → d'.df = d.df →
      E.Img { S with stk := stk' } d'.dmem → At 526 d' Q) :
    At 778 d Q := by
  refine At.seq (blk_c1b d dc (by omega) hrcx) fun d1 r1 z1 m1 df1 => ?_
  by_cases hb1 : dc ≤ 1
  · rw [if_pos hb1]
    simp only [pushIf, show ¬ ((dc : Int) > 1) by omega, if_false, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact cont d1 ⟨d.regs.r13, d.regs.rax, by rw [r1]⟩ (by rw [r1]; exact hr13) (by rw [z1]) (by rw [df1])
      (by rw [m1]; exact himg)
  · rw [if_neg hb1]
    simp only [pushIf, push, show ((dc : Int) > 1) by omega, if_true] at he
    by_cases ht' : 40 ≤ t
    · simp [if_neg (show ¬ t < 40 by omega)] at he
    have ht : t < 40 := by omega
    simp only [if_pos ht, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have himg1 := h.st_stk0 himg t ht (x0 + (nn - dc))
    have himg2 := h.st_stk1 himg1 t ht dc
    refine At.seq (blk_pb1 d1 E.A t x0 nn dc (by omega) hdc hs (by rw [r1]; exact hA) (by rw [r1]; exact hr13)
      (by rw [r1]; exact hr14) (by rw [r1]; exact hr12) (by rw [r1]; exact hrcx)
      (by rw [m1]; exact h.ld_stkW0 himg t ht)
      (by rw [m1]; exact h.ld_stkW1 himg1 t ht)) fun d2 r2 z2 m2 df2 => ?_
    exact cont d2 ⟨_, _, by rw [r2, r1]⟩ (by rw [r2]) (by rw [z2, z1]) (by rw [df2, df1])
      (by rw [m2, m1]; exact himg2)

/-- `pushIf (x0 + (nn - dc), dc)` from instruction 788 to 797 (`dc` in `ecx`, `nn` in `r12d`). -/
theorem push_b2 (S : St) (Q : MachineState → Prop) (d : MachineData) (t x0 nn dc : Nat)
    (hdc : dc ≤ nn) (hs : x0 + nn < 2 ^ 31) (hA : d.regs.rdi.toBitVec = E.A)
    (hr13 : d.regs.r13.toBitVec = BitVec.ofNat 64 t) (hr14 : d.regs.r14.toBitVec = BitVec.ofNat 64 x0)
    (hr12 : d.regs.r12.toBitVec = BitVec.ofNat 64 nn)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 dc) (himg : E.Img S d.dmem) (stk' : Nat → Int) (t' : Nat)
    (he : pushIf (some (S.stk, t)) ((x0 + (nn - dc) : Nat) : Int) (dc : Int) = some (stk', t'))
    (cont : ∀ d' : MachineData, (∃ a b, d'.regs = { d.regs with r13 := a, rax := b }) →
      d'.regs.r13.toBitVec = BitVec.ofNat 64 t' → d'.zmms = d.zmms → d'.df = d.df →
      E.Img { S with stk := stk' } d'.dmem → At 797 d' Q) :
    At 788 d Q := by
  refine At.seq (blk_c1c d dc (by omega) hrcx) fun d1 r1 z1 m1 df1 => ?_
  by_cases hb1 : dc ≤ 1
  · rw [if_pos hb1]
    simp only [pushIf, show ¬ ((dc : Int) > 1) by omega, if_false, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact cont d1 ⟨d.regs.r13, d.regs.rax, by rw [r1]⟩ (by rw [r1]; exact hr13) (by rw [z1]) (by rw [df1])
      (by rw [m1]; exact himg)
  · rw [if_neg hb1]
    simp only [pushIf, push, show ((dc : Int) > 1) by omega, if_true] at he
    by_cases ht' : 40 ≤ t
    · simp [if_neg (show ¬ t < 40 by omega)] at he
    have ht : t < 40 := by omega
    simp only [if_pos ht, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have himg1 := h.st_stk0 himg t ht (x0 + (nn - dc))
    have himg2 := h.st_stk1 himg1 t ht dc
    refine At.seq (blk_pb2 d1 E.A t x0 nn dc (by omega) hdc hs (by rw [r1]; exact hA) (by rw [r1]; exact hr13)
      (by rw [r1]; exact hr14) (by rw [r1]; exact hr12) (by rw [r1]; exact hrcx)
      (by rw [m1]; exact h.ld_stkW0 himg t ht)
      (by rw [m1]; exact h.ld_stkW1 himg1 t ht)) fun d2 r2 z2 m2 df2 => ?_
    exact cont d2 ⟨_, _, by rw [r2, r1]⟩ (by rw [r2]) (by rw [z2, z1]) (by rw [df2, df1])
      (by rw [m2, m1]; exact himg2)

end

end NautyVerified.Hybrid.SgAsm
