import SgTDiv

/-!
# The trivial division: one hit cell (`trivCell`), the loop over `hcl` (`divide`), `part_tdiv`

`Fx` is what the division never changes, `TD` the state at `.Ltd`, the loop head.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

/-- The registers the trivial division never changes, with `mv2` in `r14` and the end of
    `hcl` in `xmm10`. -/
def Fx (E : Ctx) (m2 : Int) (hc : Nat) (r : Reg64s) (z : RegZmms) (df : Bool) : Prop :=
  r.rdi.toBitVec = E.A ∧ r.rsp = E.s0.regs.rsp ∧
  ((z.zmm0, z.zmm1, z.zmm2, z.zmm3, z.zmm4, z.zmm5) =
    (vx E.s0.regs.rbx.toBitVec, vx E.s0.regs.rbp.toBitVec, vx E.s0.regs.r12.toBitVec,
      vx E.s0.regs.r13.toBitVec, vx E.s0.regs.r14.toBitVec, vx E.s0.regs.r15.toBitVec)) ∧
  df = E.s0.df ∧ r.r8.toBitVec = E.lab ∧ r.r9.toBitVec = E.ptn ∧ r.r10.toBitVec = E.cst ∧
  r.r11.toBitVec = E.hits ∧ r.r13.toBitVec = E.vm2 ∧
  r.r14.toBitVec = (BitVec.ofInt 32 m2).setWidth 64 ∧
  r.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64 ∧
  z.zmm10 = vx (E.hcl + BitVec.ofNat 64 (4 * hc))

section fx
variable {E : Ctx} {m2 : Int} {hc : Nat} {r : Reg64s} {zz : RegZmms} {ff : Bool} (hF : Fx E m2 hc r zz ff)
include hF
theorem Fx.rdi : r.rdi.toBitVec = E.A := hF.1
theorem Fx.rsp : r.rsp = E.s0.regs.rsp := hF.2.1
theorem Fx.z : (zz.zmm0, zz.zmm1, zz.zmm2, zz.zmm3, zz.zmm4, zz.zmm5) =
    (vx E.s0.regs.rbx.toBitVec, vx E.s0.regs.rbp.toBitVec, vx E.s0.regs.r12.toBitVec,
      vx E.s0.regs.r13.toBitVec, vx E.s0.regs.r14.toBitVec, vx E.s0.regs.r15.toBitVec) := hF.2.2.1
theorem Fx.df : ff = E.s0.df := hF.2.2.2.1
theorem Fx.r8 : r.r8.toBitVec = E.lab := hF.2.2.2.2.1
theorem Fx.r9 : r.r9.toBitVec = E.ptn := hF.2.2.2.2.2.1
theorem Fx.r10 : r.r10.toBitVec = E.cst := hF.2.2.2.2.2.2.1
theorem Fx.r11 : r.r11.toBitVec = E.hits := hF.2.2.2.2.2.2.2.1
theorem Fx.r13 : r.r13.toBitVec = E.vm2 := hF.2.2.2.2.2.2.2.2.1
theorem Fx.r14 : r.r14.toBitVec = (BitVec.ofInt 32 m2).setWidth 64 := hF.2.2.2.2.2.2.2.2.2.1
theorem Fx.r15 : r.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64 := hF.2.2.2.2.2.2.2.2.2.2.1
theorem Fx.z10 : zz.zmm10 = vx (E.hcl + BitVec.ofNat 64 (4 * hc)) := hF.2.2.2.2.2.2.2.2.2.2.2
end fx

/-- At `.Ltd` before the `i`th hit cell of `hc`. -/
structure TD (E : Ctx) (s : St) (i hc : Nat) (d : MachineData) : Prop where
  fx : Fx E s.mv2 hc d.regs d.zmms d.df
  r12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * i)
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s.longcode
  z9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s.nactive)
  img : E.Img s d.dmem

theorem ptr4 (X : BitVec 64) (i : Nat) : X + BitVec.ofNat 64 (4 * i) + 4#64 = X + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc, show 4 * (i + 1) = 4 * i + 4 by omega, BitVec.ofNat_add]

theorem i32_of {x : Int} (hx : NautyVerified.Word.InInt x) : I32 x := by
  obtain ⟨a, b⟩ := hx; exact ⟨by omega, by omega⟩

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

theorem Ctx.Ok.l132 {s : St} {m : DataMem} (hm : E.Img s m) :
    Mem.loadInt m (E.A + 132#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
  have := h.load_struct hm 132 4 (by decide)
  have hf := h.f_n
  have hn := h.n_lt
  rw [show (E.A + 132 : BitVec 64) = E.A + 132#64 from rfl] at hf
  rw [show E.A + 132#64 = E.A + BitVec.ofNat 64 132 from rfl, this, hf, toNat_ofNat32' _ (by omega)]

theorem Ctx.Ok.l148 {s : St} {m : DataMem} (hm : E.Img s m) :
    Mem.loadInt m (E.A + 148#64) 4 = some ((BitVec.ofInt 32 s.numcells).toNat : Int) := by
  have := h.load_tail hm 0 (by decide)
  rw [show tailf s 0 = s.numcells by simp [tailf]] at this
  rw [toNat_ofInt32]; exact this

theorem Ctx.Ok.l156 {s : St} {m : DataMem} (hm : E.Img s m) :
    Mem.loadInt m (E.A + 156#64) 4 = some ((BitVec.ofInt 32 s.mv2).toNat : Int) := by
  have := h.load_tail hm 2 (by decide)
  rw [show tailf s 2 = s.mv2 by simp [tailf]] at this
  rw [toNat_ofInt32]; exact this

theorem Ctx.Ok.l16 {s : St} {m : DataMem} (hm : E.Img s m) :
    Mem.loadInt m (E.A + 16#64) 8 = some (E.active.toNat : Int) := by
  rw [show E.A + 16#64 = E.A + BitVec.ofNat 64 16 from rfl, h.load_struct hm 16 8 (by decide)]
  exact h.p_active

theorem Ctx.Ok.l56 {s : St} {m : DataMem} (hm : E.Img s m) :
    Mem.loadInt m (E.A + 56#64) 8 = some (E.act.toNat : Int) := by
  rw [show E.A + 56#64 = E.A + BitVec.ofNat 64 56 from rfl, h.load_struct hm 56 8 (by decide)]
  exact h.p_act

theorem Ctx.Ok.l72 {s : St} {m : DataMem} (hm : E.Img s m) :
    Mem.loadInt m (E.A + 72#64) 8 = some (E.hcl.toNat : Int) := by
  rw [show E.A + 72#64 = E.A + BitVec.ofNat 64 72 from rfl, h.load_struct hm 72 8 (by decide)]
  exact h.p_hcl

theorem Ctx.Ok.l88 {s : St} {m : DataMem} (hm : E.Img s m) :
    Mem.loadInt m (E.A + 88#64) 8 = some (E.vm2.toNat : Int) := by
  rw [show E.A + 88#64 = E.A + BitVec.ofNat 64 88 from rfl, h.load_struct hm 88 8 (by decide)]
  exact h.p_vm2

/-- `.Lsplit` from the `ptn` store (instruction 316): `pushSmaller`, back to `.Ltd`. -/
theorem split_tail {s3 t : St} {v1 v2 v3 i hc : Nat} {d : MachineData}
    (hF : Fx E s3.mv2 hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s3.longcode) (hlc : s3.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 v3) (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s3.nactive))
    (himg : E.Img s3 d.dmem) (hv12 : v1 < v2) (hv23 : v2 < v3) (hv3 : v3 ≤ E.P.n)
    (ht : pushSmaller E.P v1 v2 v3 { s3 with
      ptn := upd s3.ptn (v2 - 1) E.P.level, longcode := mash s3.longcode v2 } = some t)
    (Q : MachineState → Prop) (cont : ∀ d', TD E t (i + 1) hc d' → At 256 d' Q) : At 316 d Q := by
  have hn := h.n_lt
  unfold pushSmaller enqueue at ht
  split at ht
  case isFalse => cases ht
  rename_i hna
  dsimp only at hna
  simp only [Option.some.injEq] at ht
  subst ht
  have hlv := h.level
  generalize hX : (if v2 - v1 ≤ v3 - v2 ∧ !isElt s3.active v1 then v1 else v2) = X at cont
  have himg1 := h.store_ptn himg (v2 - 1) (by omega) E.P.level
  refine At.seq (blk_tdptn d E.ptn (BitVec.ofInt 32 E.P.level) s3.longcode v1 v2 v3 (by omega) (by omega)
    (by omega) (by omega) (by omega) hF.r15 hF.r9 hrdx hrbx hrbp hrcx
    (by rw [h.load_ptn himg (v2 - 1) (by omega)]; rfl)) fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fx E s3.mv2 hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact hF
  rw [← m1] at himg1
  -- the push of `x`, `rax = x`, the word of `active` already stored
  have push : ∀ (x : Nat) (d2 : MachineData), x < E.P.n → X = x →
      Fx E s3.mv2 hc d2.regs d2.zmms d2.df → d2.regs.r12 = d1.regs.r12 → d2.regs.rbx = d1.regs.rbx →
      d2.regs.rax.toBitVec = BitVec.ofNat 64 x → d2.zmms.zmm9 = d1.zmms.zmm9 →
      E.Img { s3 with
        ptn := upd s3.ptn (v2 - 1) E.P.level, longcode := mash s3.longcode v2,
        active := addElt s3.active x } d2.dmem → At 345 d2 Q := by
    intro x d2 hx eX F2 e12 ebx hrax ez9 himg2
    rw [eX] at cont
    have himg3 := h.store_act himg2 s3.nactive hna (x : Int)
    rw [BitVec.ofInt_natCast] at himg3
    refine At.seq (blk_tdpush d2 E.A E.act s3.nactive x (by omega) (by omega)
      (by rw [ez9, z1, hz9]) F2.rdi hrax (h.l56 himg2)
      (by rw [h.load_act himg2 s3.nactive hna]; rfl)) fun d3 r3 z3 m3 df3 => ?_
    refine cont d3 ⟨by rw [r3, z3, df3]; exact F2, ?_, ?_, by rw [z3], ?_⟩
    · rw [r3]; simp only; rw [e12, r1]; exact h12
    · rw [r3]; simp only; rw [ebx, r1]
    · rw [m3]; exact Ctx.img_congr rfl himg3
  have hm64 : ∀ c, c < E.P.n → c / 64 < E.P.m := by intro c hc; have := h.n_le; omega
  by_cases hlt : v3 - v2 < v2 - v1
  · rw [if_pos hlt]
    have eX : X = v2 := by rw [← hX, if_neg (by omega)]
    refine At.seq (blk_tdbit2 d1 E.A E.active v2 (by omega) F1.rdi (by rw [r1]; exact hrdx) (h.l16 himg1))
      fun d2 r2 z2 m2 df2 => ?_
    have lw := h.load_word himg1 (v2 / 64) (hm64 v2 (by omega))
    rw [← m2] at lw
    refine At.seq (blk_tdor2 d2 E.active (s3.active (v2 / 64)) v2 (by omega) (by rw [r2]) (by rw [r2])
      (by rw [r2]) (by rw [r2, r1]; exact hrdx) lw) fun d3 r3 z3 m3 df3 => ?_
    refine push v2 d3 (by omega) eX (by rw [r3, z3, df3, r2, z2, df2]; exact F1) (by rw [r3, r2])
      (by rw [r3, r2]) (by rw [r3]) (by rw [z3, z2]) ?_
    rw [m3, m2]
    exact h.store_word himg1 (v2 / 64) (hm64 v2 (by omega)) _ _ rfl
  · rw [if_neg hlt]
    refine At.seq (blk_tdbit1 d1 E.A E.active v1 (by omega) F1.rdi (by rw [r1]; exact hrbp) (h.l16 himg1))
      fun d2 r2 z2 m2 df2 => ?_
    have lw := h.load_word himg1 (v1 / 64) (hm64 v1 (by omega))
    rw [← m2] at lw
    refine At.seq (blk_tdtest d2 E.active (s3.active (v1 / 64)) v1 (by omega) (by rw [r2]) (by rw [r2])
      (by rw [r2]) lw) fun d3 r3 z3 m3 df3 => ?_
    by_cases hw : (s3.active (v1 / 64) &&& bit v1) = 0#64
    · rw [if_pos hw]
      have eX : X = v1 := by
        rw [← hX, if_pos]
        refine ⟨by omega, ?_⟩
        simp [isElt, hw]
      rw [← m3] at lw
      refine At.seq (blk_tdor1 d3 E.active (s3.active (v1 / 64)) v1 (by omega) (by rw [r3, r2]) (by rw [r3])
        (by rw [r3, r2]) (by rw [r3, r2, r1]; exact hrbp) lw) fun d4 r4 z4 m4 df4 => ?_
      refine push v1 d4 (by omega) eX (by rw [r4, z4, df4, r3, z3, df3, r2, z2, df2]; exact F1)
        (by rw [r4, r3, r2]) (by rw [r4, r3, r2]) (by rw [r4]) (by rw [z4, z3, z2]) ?_
      rw [m4, m3, m2]
      exact h.store_word himg1 (v1 / 64) (hm64 v1 (by omega)) _ _ rfl
    · rw [if_neg hw]
      have eX : X = v2 := by
        rw [← hX, if_neg]
        simp [isElt, hw]
      refine At.seq (blk_tdbit2 d3 E.A E.active v2 (by omega) (by rw [r3, r2]; exact F1.rdi)
        (by rw [r3, r2, r1]; exact hrdx) (by rw [m3, m2]; exact h.l16 himg1)) fun d4 r4 z4 m4 df4 => ?_
      have lw2 := h.load_word himg1 (v2 / 64) (hm64 v2 (by omega))
      rw [← m2, ← m3, ← m4] at lw2
      refine At.seq (blk_tdor2 d4 E.active (s3.active (v2 / 64)) v2 (by omega) (by rw [r4]) (by rw [r4])
        (by rw [r4]) (by rw [r4, r3, r2, r1]; exact hrdx) lw2) fun d5 r5 z5 m5 df5 => ?_
      refine push v2 d5 (by omega) eX (by rw [r5, z5, df5, r4, z4, df4, r3, z3, df3, r2, z2, df2]; exact F1)
        (by rw [r5, r4, r3, r2]) (by rw [r5, r4, r3, r2]) (by rw [r5]) (by rw [z5, z4, z3, z2]) ?_
      rw [m5, m4, m3, m2]
      exact h.store_word himg1 (v2 / 64) (hm64 v2 (by omega)) _ _ rfl


/-- Instructions 309-315: the second fragment's `CELLSTART` if it is a singleton. -/
theorem split_306 {s2 t : St} {v1 v2 v3 i hc : Nat} {d : MachineData}
    (hF : Fx E s2.mv2 hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s2.longcode) (hlc : s2.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 v3) (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s2.nactive))
    (himg : E.Img s2 d.dmem) (hv12 : v1 < v2) (hv23 : v2 < v3) (hv3 : v3 ≤ E.P.n)
    (hlab : ∀ i < E.P.n, 0 ≤ s2.lab i ∧ s2.lab i < E.P.n)
    (ht : pushSmaller E.P v1 v2 v3
      (let s := if v3 = v2 + 1 then { s2 with cst := upd s2.cst (s2.lab v2).toNat E.P.n } else s2
       { s with ptn := upd s.ptn (v2 - 1) E.P.level, longcode := mash s.longcode v2 }) = some t)
    (Q : MachineState → Prop) (cont : ∀ d', TD E t (i + 1) hc d' → At 256 d' Q) : At 309 d Q := by
  have hn := h.n_lt
  dsimp only at ht
  refine At.seq (blk_tdsplit2 d v2 v3 (by omega) (by omega) hrdx hrcx) fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fx E s2.mv2 hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact hF
  by_cases e2 : v3 = v2 + 1
  · rw [if_pos e2]
    rw [if_pos e2] at ht
    obtain ⟨l0, l1⟩ := hlab v2 (by omega)
    generalize hx : (s2.lab v2).toNat = x at ht
    have hxn : x < E.P.n := by omega
    have hl := h.load_lab himg v2 (by omega)
    rw [show s2.lab v2 = (x : Int) by omega, nat_word x (by omega)] at hl
    have himg1 := h.store_cst himg x hxn (E.P.n : Int)
    rw [BitVec.ofInt_natCast] at himg1
    refine At.seq (blk_tdcs2 d1 E.A E.lab E.cst v2 x E.P.n (by omega) (by omega) (by omega) F1.rdi F1.r8
      (by rw [r1]; exact hrdx) F1.r10 (by rw [m1]; exact hl) (by rw [m1]; exact h.l132 himg)
      (by rw [m1, h.load_cst himg x hxn]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    exact split_tail h (s3 := { s2 with cst := upd s2.cst x E.P.n })
      (by rw [r2, z2, df2]; exact F1) (by rw [r2, r1]; exact h12) (by rw [r2, r1]; exact hrbx) hlc
      (by rw [r2, r1]; exact hrbp) (by rw [r2, r1]; exact hrdx) (by rw [r2, r1]; exact hrcx)
      (by rw [z2, z1]; exact hz9) (by rw [m2, m1]; exact himg1) hv12 hv23 hv3 ht Q cont
  · rw [if_neg e2]
    rw [if_neg e2] at ht
    exact split_tail h F1 (by rw [r1]; exact h12) (by rw [r1]; exact hrbx) hlc (by rw [r1]; exact hrbp)
      (by rw [r1]; exact hrdx) (by rw [r1]; exact hrcx) (by rw [z1]; exact hz9) (by rw [m1]; exact himg)
      hv12 hv23 hv3 ht Q cont

/-- Instructions 302-308: `++numcells` and the first fragment's `CELLSTART` if it is a singleton. -/
theorem split_299 {sc t : St} {v1 v2 v3 i hc : Nat} {d : MachineData}
    (hF : Fx E sc.mv2 hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 sc.longcode) (hlc : sc.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 v3) (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 sc.nactive))
    (himg : E.Img sc d.dmem) (hv12 : v1 < v2) (hv23 : v2 < v3) (hv3 : v3 ≤ E.P.n)
    (hlab : ∀ i < E.P.n, 0 ≤ sc.lab i ∧ sc.lab i < E.P.n)
    (ht : pushSmaller E.P v1 v2 v3
      (let s := { sc with numcells := i32 (sc.numcells + 1) }
       let s := if v2 = v1 + 1 then { s with cst := upd s.cst (s.lab v1).toNat E.P.n } else s
       let s := if v3 = v2 + 1 then { s with cst := upd s.cst (s.lab v2).toNat E.P.n } else s
       { s with ptn := upd s.ptn (v2 - 1) E.P.level, longcode := mash s.longcode v2 }) = some t)
    (Q : MachineState → Prop) (cont : ∀ d', TD E t (i + 1) hc d' → At 256 d' Q) : At 302 d Q := by
  have hn := h.n_lt
  dsimp only at ht
  refine At.seq (blk_tdsplit1 d E.A (BitVec.ofInt 32 sc.numcells) v1 v2 (by omega) (by omega) hF.rdi hrdx hrbp
    (h.l148 himg)) fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fx E sc.mv2 hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact hF
  have himg1 : E.Img { sc with numcells := i32 (sc.numcells + 1) } d1.dmem := by
    rw [m1]
    have := h.store_numcells himg (i32 (sc.numcells + 1))
    rw [ofInt_i32_succ] at this
    exact this
  by_cases e1 : v2 = v1 + 1
  · rw [if_pos e1]
    rw [if_pos e1] at ht
    obtain ⟨l0, l1⟩ := hlab v1 (by omega)
    generalize hx : (sc.lab v1).toNat = x at ht
    have hxn : x < E.P.n := by omega
    have hl := h.load_lab himg1 v1 (by omega)
    rw [show sc.lab v1 = (x : Int) by omega, nat_word x (by omega)] at hl
    have himg2 := h.store_cst himg1 x hxn (E.P.n : Int)
    rw [BitVec.ofInt_natCast] at himg2
    refine At.seq (blk_tdcs1 d1 E.A E.lab E.cst v1 x E.P.n (by omega) (by omega) (by omega) F1.rdi F1.r8
      (by rw [r1]; exact hrbp) F1.r10 hl (h.l132 himg1)
      (by rw [h.load_cst himg1 x hxn]; rfl)) fun d2 r2 z2 m2 df2 => ?_
    exact split_306 h (s2 := { { sc with numcells := i32 (sc.numcells + 1) } with
        cst := upd sc.cst x E.P.n })
      (by rw [r2, z2, df2]; exact F1) (by rw [r2, r1]; exact h12) (by rw [r2, r1]; exact hrbx) hlc
      (by rw [r2, r1]; exact hrbp) (by rw [r2, r1]; exact hrdx) (by rw [r2, r1]; exact hrcx)
      (by rw [z2, z1]; exact hz9) (by rw [m2]; exact himg2) hv12 hv23 hv3 hlab ht Q cont
  · rw [if_neg e1]
    rw [if_neg e1] at ht
    exact split_306 h (s2 := { sc with numcells := i32 (sc.numcells + 1) }) F1 (by rw [r1]; exact h12)
      (by rw [r1]; exact hrbx) hlc (by rw [r1]; exact hrbp) (by rw [r1]; exact hrdx) (by rw [r1]; exact hrcx)
      (by rw [z1]; exact hz9) himg1 hv12 hv23 hv3 hlab ht Q cont


/-- One trivial hit cell, `.Ltd` past the end test (instruction 260) back to `.Ltd`. -/
theorem cell_td (hD : Proofs.RefineSg.Dims E.P) {s t : St} {i hc : Nat} {d : MachineData}
    (hI : Proofs.RefineSg.Inv E.P s) (hi : i < E.P.n) (hv : 0 ≤ s.hcl i ∧ s.hcl i < E.P.n) (hlc : s.longcode < 32768)
    (ht : trivCell E.P (s.hcl i).toNat s = some t) (hT : TD E s i hc d)
    (Q : MachineState → Prop) (cont : ∀ d', TD E t (i + 1) hc d' → At 256 d' Q) : At 260 d Q := by
  have hn := h.n_lt
  have hn' : E.P.n < 2147483648 := by omega
  obtain ⟨F, h12, hrbx, hz9, himg⟩ := hT
  generalize hv1 : (s.hcl i).toNat = v1 at ht
  have hv1n : v1 < E.P.n := by omega
  have hl := h.load_hcl himg i (by omega)
  rw [show s.hcl i = (v1 : Int) by omega, nat_word v1 (by omega)] at hl
  refine At.seq (blk_tdcell d (E.hcl + BitVec.ofNat 64 (4 * i)) v1 s.longcode (by omega) (by omega) h12 hrbx hl)
    fun d1 r1 z1 m1 df1 => ?_
  have F1 : Fx E s.mv2 hc d1.regs d1.zmms d1.df := by rw [r1, z1, df1]; exact F
  simp only [trivCell] at ht
  generalize hsc : trivScan E.P s.ptn s.vm2 s.mv2 (E.P.n - v1) v1 (s.lab, s.hits, v1, 0) = sc at ht
  obtain ⟨⟨lab, hits, v2, k⟩, j⟩ := sc
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := Proofs.RefineSg.trivScan_facts hD hI.last _ v1 s.lab s.hits v1 0 hv1n
    (by omega) rfl hI.lab (fun i h => absurd h (by omega)) hI.labI hI.hits hsc
  obtain ⟨b1, b2, b3, b4⟩ := Proofs.RefineSg.trivBack_facts (hits := hits) (v2 := v2) (by omega) k v2 lab s.cst
    g5 g4 g6 hI.cst hI.cstI hn'
  generalize hbk : trivBack hits (v2 : Int) k v2 (lab, s.cst) = bk at ht b1 b2 b3 b4
  obtain ⟨L2, C2⟩ := bk
  simp only at ht b1 b2 b3 b4
  have hmL := Proofs.RefineSg.mash_lt s.longcode v1
  refine loop_tdl h s d1.regs d1.zmms d1.df Q F1.r8 F1.r9 F1.r11 F1.r13 F1.r14 F1.r15 hI.mv2
    (fun x => ⟨by have := hI.vm2 x; omega, by have := hI.vm2 x; omega⟩) (fun x _ => i32_of (hI.ptn x)) hI.last
    ((lab, hits, v2, k), j) ?_ (E.P.n - v1) v1 s.lab s.hits v1 0 d1 hv1n (by omega) rfl hI.lab hsc
    ⟨d1.regs.rax, by rw [r1]⟩ rfl rfl (by rw [m1]; exact himg)
  intro d2 ⟨a2, hd2⟩ hz2 hdf2 himg2
  dsimp only at hd2 himg2
  have F2 : Fx E s.mv2 hc d2.regs d2.zmms d2.df := by rw [hd2, hz2, hdf2]; exact F1
  refine At.seq (blk_tdend d2 (mash s.longcode v1) k v2 (by omega) (by omega) (by omega)
    (by rw [hd2, r1]) (by rw [hd2]) (by rw [hd2])) fun d3 r3 z3 m3 df3 => ?_
  have F3 : Fx E s.mv2 hc d3.regs d3.zmms d3.df := by rw [r3, z3, df3]; exact F2
  refine loop_tdr h { s with lab, hits } d3.regs d3.zmms d3.df Q v2 F3.r8 F3.r10 F3.r11 (by simp only [r3, hd2]) (by omega)
    (L2, C2) (v2 + k) (by omega) ?_ k v2 lab s.cst d3 rfl g5 hbk ⟨d3.regs.rax, by rw [r3, hd2]⟩ rfl rfl
    (by rw [m3]; exact himg2)
  intro d4 ⟨a4, b4', hd4⟩ hz4 hdf4 himg4
  dsimp only at himg4
  have F4 : Fx E s.mv2 hc d4.regs d4.zmms d4.df := by rw [hd4, hz4, hdf4]; exact F3
  have e12 : d4.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)) := by
    simp only [hd4, r3, hd2, r1]; exact ptr4 _ _
  have ebx : d4.regs.rbx.toBitVec = BitVec.ofNat 64 (mash (mash s.longcode v1) k) := by
    simp only [hd4, r3]
  have ez9 : d4.zmms.zmm9 = vx (BitVec.ofNat 64 s.nactive) := by rw [hz4, z3, hz2, z1]; exact hz9
  have done : (v2 = v2 + k ∨ v2 = v1) → ∀ d5 : MachineData, d5.regs = d4.regs → d5.zmms = d4.zmms →
      d5.df = d4.df → d5.dmem = d4.dmem → At 256 d5 Q := by
    intro hor d5 r5 z5 df5 m5
    rw [if_neg (by omega)] at ht
    simp only [Option.some.injEq] at ht
    subst ht
    exact cont d5 ⟨by rw [r5, z5, df5]; exact F4, by rw [r5]; exact e12, by rw [r5]; exact ebx,
      by rw [z5]; exact ez9, by rw [m5]; exact Ctx.img_congr rfl himg4⟩
  refine At.seq (blk_tdchk1 d4 v2 (v2 + k) (by omega) (by omega) (by simp only [hd4, r3, hd2])
    (by simp only [hd4])) fun d5 r5 z5 m5 df5 => ?_
  by_cases hk0 : v2 + k = v2
  · rw [if_pos hk0]
    exact done (.inl hk0.symm) d5 (by rw [r5]) z5 df5 m5
  rw [if_neg hk0]
  refine At.seq (blk_tdchk2 d5 v1 v2 (by omega) (by omega) (by simp only [r5, hd4, r3, hd2])
    (by simp only [r5, hd4, r3, hd2, r1])) fun d6 r6 z6 m6 df6 => ?_
  by_cases h12' : v1 = v2
  · rw [if_pos h12']
    exact done (.inr h12'.symm) d6 (by rw [r6, r5]) (by rw [z6, z5]) (by rw [df6, df5]) (by rw [m6, m5])
  rw [if_neg h12']
  rw [if_pos (by omega)] at ht
  exact split_299 h (sc := { { { s with longcode := mash s.longcode v1 } with
      lab, hits, longcode := mash (mash s.longcode v1) k } with lab := L2, cst := C2 })
    (by rw [r6, z6, df6, r5, z5, df5]; exact F4) (by rw [r6, r5]; exact e12) (by rw [r6, r5]; exact ebx)
    (by dsimp only; exact Proofs.RefineSg.mash_lt _ _) (by simp only [r6, r5, hd4, r3, hd2, r1]) (by simp only [r6, r5, hd4, r3, hd2])
    (by simp only [r6, r5, hd4]) (by rw [z6, z5]; exact ez9) (by rw [m6, m5]; exact Ctx.img_congr rfl himg4)
    (by omega) (by omega) (by omega) b1 ht Q cont

end


theorem ptr_ne (X : BitVec 64) {i hc : Nat} (hi : i < hc) (hc' : hc < 2 ^ 31) :
    X + BitVec.ofNat 64 (4 * i) ≠ X + BitVec.ofNat 64 (4 * hc) := by
  intro e
  have e2 : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * hc) := by
    have := congrArg (· - X) e
    simpa using this
  have := congrArg BitVec.toNat e2
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem trivHits_lc (P : Par) : ∀ k p (st r : St × Nat), trivHits P k p st = some r → r.1.longcode = st.1.longcode := by
  intro k
  induction k with
  | zero => intro p st r h; simp only [trivHits, Option.some.injEq] at h; subst h; rfl
  | succ k ih =>
    intro p st r h
    obtain ⟨s, hc⟩ := st
    simp only [trivHits] at h
    repeat' (split at h)
    all_goals first | (rw [ih _ _ _ h]) | simp at h

theorem pre_lc (P : Par) (s : St) : (pre P s).2.2.longcode < 32768 := by
  unfold pre
  generalize pick P s = p
  obtain ⟨a, b, c⟩ := p
  dsimp only
  generalize resetMarks P.vm1sz c.vm1 c.mv1 = q
  obtain ⟨q1, q2⟩ := q
  exact Proofs.RefineSg.mash_lt _ _

theorem hits_lc (P : Par) (s s2 : St) (hc : Nat) (hh : hitsOf P (pre P s).1 true (pre P s).2.2 = some (s2, hc)) :
    s2.longcode < 32768 := by
  unfold hitsOf at hh
  rw [if_pos rfl] at hh
  generalize resetMarks P.vm2sz (pre P s).2.2.vm2 (pre P s).2.2.mv2 = q at hh
  obtain ⟨q1, q2⟩ := q
  dsimp only at hh
  have := trivHits_lc P _ _ _ _ hh
  rw [show s2.longcode = (pre P s).2.2.longcode from this]
  exact pre_lc P s

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `.Ltd`, the loop over `hcl[i..hc-1]` (`divide`), to `.Lmain`. -/
theorem loop_td (hD : Proofs.RefineSg.Dims E.P) {hc : Nat} {s' : St} (hcn : hc ≤ E.P.n)
    (Q : MachineState → Prop) (cont : ∀ d', Main E s' d' → At 37 d' Q) :
    ∀ f i (s : St) (d : MachineData), i + f = hc → Proofs.RefineSg.Inv E.P s →
      (∀ j < hc, 0 ≤ s.hcl j ∧ s.hcl j < E.P.n) → s.longcode < 32768 →
      divide E.P true f i hc s = some s' → TD E s i hc d → At 256 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero =>
    intro i s d hif hI hcl hlc hd hT
    simp only [divide, Option.some.injEq] at hd
    subst hd
    obtain ⟨F, h12, hrbx, hz9, himg⟩ := hT
    refine At.seq (blk_td d (E.hcl + BitVec.ofNat 64 (4 * i)) (E.hcl + BitVec.ofNat 64 (4 * hc)) F.z10 h12)
      fun d1 r1 z1 m1 df1 => ?_
    rw [if_pos (by rw [show i = hc by omega])]
    refine At.seq (blk_tddone d1 E.A E.hcl (BitVec.ofNat 64 s.nactive) (by rw [z1]; exact hz9)
      (by rw [r1]; exact F.rdi) (by rw [m1]; exact h.l72 himg)) fun d2 r2 z2 m2 df2 => ?_
    exact cont d2 {
      rdi := by rw [r2, r1]; exact F.rdi
      rsp := by rw [r2, r1]; exact F.rsp
      z := by rw [z2, z1]; exact F.z
      df := by rw [df2, df1]; exact F.df
      r8 := by rw [r2, r1]; exact F.r8
      r9 := by rw [r2, r1]; exact F.r9
      r10 := by rw [r2, r1]; exact F.r10
      r11 := by rw [r2, r1]; exact F.r11
      r12 := by rw [r2]
      r15 := by rw [r2, r1, ← sw_ofInt32]; exact F.r15
      rbx := by rw [r2, r1, Nat.mod_eq_of_lt (by omega)]; exact hrbx
      rbp := by rw [r2]
      img := by rw [m2, m1]; exact himg }
  | succ f ih =>
    intro i s d hif hI hcl hlc hd hT
    have hi : i < hc := by omega
    simp only [divide, if_pos hi] at hd
    split at hd
    · cases hd
    rename_i t ht
    rw [if_pos trivial] at ht
    have hv := hcl i hi
    obtain ⟨hI', hcl'⟩ := Proofs.RefineSg.trivCell_facts hD hI (by omega) ht
    obtain ⟨F, h12, hrbx, hz9, himg⟩ := hT
    refine At.seq (blk_td d (E.hcl + BitVec.ofNat 64 (4 * i)) (E.hcl + BitVec.ofNat 64 (4 * hc)) F.z10 h12)
      fun d1 r1 z1 m1 df1 => ?_
    rw [if_neg (ptr_ne _ hi (by omega))]
    refine cell_td h hD hI (by omega) hv hlc ht ⟨by rw [r1, z1, df1]; exact F, by rw [r1]; exact h12,
      by rw [r1]; exact hrbx, by rw [z1]; exact hz9, by rw [m1]; exact himg⟩ Q fun d2 hT2 => ?_
    exact ih (i + 1) t d2 (by omega) hI' (by rw [hcl']; exact hcl) (trivCell_lc ht) hd hT2

/-- `.Lsorted` for a trivial splitter: the `MASH` of `hitcells` and the trivial division,
    back to `.Lmain`. -/
theorem part_tdiv {s s2 s' : St} {hc : Nat} {d : MachineData} (hW : Wf E.P s) (hC : Cond E.P s)
    (ht : (pre E.P s).2.1 = true) (hh : hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2 = some (s2, hc))
    (hS : Srt E true { s2 with hcl := shellsort s2.hcl hc } hc d)
    (hd : divide E.P true hc 0 hc (sorted s2 hc) = some s')
    (Q : MachineState → Prop) (cont : ∀ d', Main E s' d' → At 37 d' Q) : At 245 d Q := by
  have hn := h.n_lt
  have hD := hW.dims
  obtain ⟨hInv, hcn, hhcl⟩ := div_pre E.P s s2 hc hW hC (by rw [ht]; exact hh)
  have hL := hits_lc E.P s s2 hc hh
  refine At.seq (blk_sorted d s2.longcode hc true (by omega) (by omega) hS.z8 hS.rbp hS.r14)
    fun d1 r1 z1 m1 df1 => ?_
  rw [if_pos rfl]
  refine At.seq (blk_tdinit d1 E.A E.hcl E.vm2 hc (BitVec.ofInt 32 s2.mv2) (by rw [r1]; exact hS.rdi)
    (by rw [r1]; exact hS.r12) (by rw [r1]; exact hS.rbp) (by rw [m1]; exact h.l88 hS.img)
    (by rw [m1]; exact h.l156 (s := { s2 with hcl := shellsort s2.hcl hc }) hS.img)) fun d2 r2 z2 m2 df2 => ?_
  refine loop_td h hD hcn Q cont hc 0 (sorted s2 hc) d2 (by omega) hInv hhcl
    (by unfold sorted; dsimp only; exact Proofs.RefineSg.mash_lt _ _) hd ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [r2, r1]; exact hS.rdi, by rw [r2, r1]; exact hS.rsp, by rw [z2, z1]; exact hS.z,
      by rw [df2, df1]; exact hS.df, by rw [r2, r1]; exact hS.r8, by rw [r2, r1]; exact hS.r9,
      by rw [r2, r1]; exact hS.r10, by rw [r2, r1]; exact hS.r11, by rw [r2], ?_,
      by rw [r2, r1, sw_ofInt32 E.P.level]; exact hS.r15, by rw [z2]⟩
    rw [r2]; try rfl
  · rw [r2, r1, show E.hcl + BitVec.ofNat 64 (4 * 0) = E.hcl by simp]; exact hS.r12
  · rw [r2, r1]; try rfl
  · rw [z2, z1]; exact hS.z9
  · rw [m2, m1]; exact Ctx.img_congr rfl hS.img

end

end NautyVerified.Hybrid.SgAsm
