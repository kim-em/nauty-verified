import SgBlocksC
import SgImgOps

/-!
# `part_select`: the splitter, `DELELEMENT`, its `MASH` and `RESETMARKS1`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

/-- What `pick` keeps and the range of the splitter. -/
theorem pick_facts (P : Par) (s : St) (hW : Wf P s) (hna : 0 < s.nactive) {c : Nat} {triv : Bool} {s1 : St}
    (hp : pick P s = (c, triv, s1)) :
    c < P.n ∧ s1.longcode = s.longcode ∧ s1.nactive = s.nactive - 1 ∧ s1.mv1 = s.mv1 ∧ s1.active = s.active ∧
      s1.vm1 = s.vm1 := by
  unfold pick at hp
  split at hp
  · rename_i i hi
    unfold firstTrivial at hi
    rw [List.find?_range_eq_some] at hi
    have := List.mem_range.mp hi.2.1
    obtain ⟨a0, a1⟩ := hW.act i (by omega)
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, -, rfl⟩ := hp
    refine ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨a0, a1⟩ := hW.act (s.nactive - 1) (by omega)
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, -, rfl⟩ := hp
    refine ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩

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

/-- The loads of the selection. -/
theorem sel_loads (s : St) (hW : Wf E.P s) (m0 : DataMem) (hm0 : E.Img s m0) (i : Nat) (hi : i < s.nactive) :
    Mem.loadInt m0 (E.act + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 (s.act i).toNat).toNat : Int) ∧
      Mem.loadInt m0 (E.ptn + BitVec.ofNat 64 (4 * (s.act i).toNat)) 4 =
        some ((BitVec.ofInt 32 (s.ptn (s.act i).toNat)).toNat : Int) := by
  have hn := h.n_lt
  have hnn := hW.nactive
  obtain ⟨a0, a1⟩ := hW.act i hi
  have e0 : Mem.loadInt m0 (E.act + BitVec.ofNat 64 (4 * i)) 4 = some (s.act i % 2 ^ 32) :=
    h.load_int hm0 4 (by simp [Ctx.regions]) s.act rfl i (by simp [Ctx.regions]; omega)
  have e1 : Mem.loadInt m0 (E.ptn + BitVec.ofNat 64 (4 * (s.act i).toNat)) 4 =
      some (s.ptn (s.act i).toNat % 2 ^ 32) :=
    h.load_int hm0 1 (by simp [Ctx.regions]) s.ptn rfl _ (by simp [Ctx.regions]; omega)
  refine ⟨?_, ?_⟩
  · rw [e0, toNat_ofNat32' _ (by omega), Int.toNat_of_nonneg a0, Int.emod_eq_of_lt a0 (by omega)]
  · rw [e1, toNat_ofInt32]

section sel
variable (s : St) (hW : Wf E.P s) (hna : 0 < s.nactive) (r0 : Reg64s) (z : RegZmms) (df : Bool) (m0 : DataMem)
  (hm0 : E.Img s m0) (hrbp : r0.rbp.toBitVec = BitVec.ofNat 64 s.nactive) (hr9 : r0.r9.toBitVec = E.ptn)
  (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64) (Q : MachineState → Prop)
  (cont : ∀ c triv s1, pick E.P s = (c, triv, s1) → ∀ (d' : MachineData) (x1 x2 x3 : UInt64),
    d'.regs = { r0 with
      rsi := x1, rcx := x2, rax := x3, r13 := .ofBitVec (BitVec.ofNat 64 c), r14 := .ofBitVec (flag triv),
      rbp := .ofBitVec (BitVec.ofNat 64 (s.nactive - 1)) } →
    d'.zmms = z → d'.df = df → E.Img s1 d'.dmem → At 67 d' Q)
include hW hna hm0 hrbp hr9 hr15 cont

/-- `.Lnosel`: no trivial cell among the first `min nactive 10`. -/
theorem sel_none (hnone : firstTrivial E.P s = none) (d : MachineData) (x2 a : UInt64)
    (hd : d.regs = { r0 with rsi := .ofBitVec E.act, rcx := x2, r13 := a }) (hz : d.zmms = z) (hdf : d.df = df)
    (hm : d.dmem = m0) : At 61 d Q := by
  have hn := h.n_lt
  have hnn := hW.nactive
  have hlv := h.level
  obtain ⟨a0, a1⟩ := hW.act (s.nactive - 1) (by omega)
  obtain ⟨hl, hp⟩ := sel_loads h s hW m0 hm0 (s.nactive - 1) (by omega)
  refine At.seq (blk_nosel d E.act E.ptn s.nactive (s.act (s.nactive - 1)).toNat (BitVec.ofInt 32 E.P.level)
    (BitVec.ofInt 32 (s.ptn (s.act (s.nactive - 1)).toNat)) (by omega) (by omega) (by omega)
    (by rw [hd]; exact hrbp) (by rw [hd]) (by rw [hd]; exact hr9) (by rw [hd]; exact hr15)
    (by rw [hm]; exact hl) (by rw [hm]; exact hp)) fun d1 r1 z1 m1 df1 => ?_
  have hR := (hW.rng.ptn _ (show (s.act (s.nactive - 1)).toNat < E.P.n by omega))
  rw [toInt_ofInt32 _ hR.1 hR.2, toInt_ofInt32 _ hlv.1 hlv.2] at r1
  have hpick : pick E.P s = ((s.act (s.nactive - 1)).toNat,
      decide (s.ptn (s.act (s.nactive - 1)).toNat ≤ E.P.level), { s with nactive := s.nactive - 1 }) := by
    simp only [pick, hnone]
  refine cont _ _ _ hpick d1 (.ofBitVec E.act) x2 r0.rax ?_ (by rw [z1, hz]) (by rw [df1, hdf])
    (by rw [m1, hm]; exact Ctx.img_congr rfl hm0)
  rw [r1, hd]
  by_cases hc : s.ptn (s.act (s.nactive - 1)).toNat ≤ E.P.level <;> simp [hc, flag]

/-- `.Ltrivsel`: `act[i]` is the first trivial cell. -/
theorem sel_some (i : Nat) (hi : i < min s.nactive 10) (hall : ∀ j < i, ¬ s.ptn (s.act j).toNat ≤ E.P.level)
    (hp : s.ptn (s.act i).toNat ≤ E.P.level) (d : MachineData)
    (hd : d.regs = { r0 with
      rsi := .ofBitVec E.act, rcx := .ofBitVec (BitVec.ofNat 64 i), r13 := .ofBitVec (BitVec.ofNat 64 (s.act i).toNat) })
    (hz : d.zmms = z) (hdf : d.df = df) (hm : d.dmem = m0) : At 55 d Q := by
  have hn := h.n_lt
  have hnn := hW.nactive
  have hft : firstTrivial E.P s = some i := by
    unfold firstTrivial
    rw [List.find?_range_eq_some]
    refine ⟨by simpa using hp, List.mem_range.mpr hi, fun j hj => ?_⟩
    simpa using hall j hj
  have hq : Mem.loadInt d.dmem (E.act + BitVec.ofNat 64 (4 * (s.nactive - 1))) 4 =
      some ((BitVec.ofInt 32 (s.act (s.nactive - 1))).toNat : Int) := by
    rw [toNat_ofInt32, hm]
    exact h.load_int hm0 4 (by simp [Ctx.regions]) s.act rfl _ (by simp [Ctx.regions]; omega)
  have hmi : (Mem.loadInt d.dmem (E.act + BitVec.ofNat 64 (4 * i)) 4).isSome := by
    have e : Mem.loadInt m0 (E.act + BitVec.ofNat 64 (4 * i)) 4 = some (s.act i % 2 ^ 32) :=
      h.load_int hm0 4 (by simp [Ctx.regions]) s.act rfl i (by simp [Ctx.regions]; omega)
    rw [hm, e]; rfl
  refine At.seq (blk_trivsel d E.act i s.nactive (BitVec.ofInt 32 (s.act (s.nactive - 1))) (by omega) (by omega)
    (by rw [hd]) (by rw [hd]; exact hrbp) (by rw [hd]) hq hmi) fun d1 r1 z1 m1 df1 => ?_
  have hpick : pick E.P s = ((s.act i).toNat, true,
      { s with act := upd s.act i (s.act (s.nactive - 1)), nactive := s.nactive - 1 }) := by
    simp only [pick, hft]
  have hs := h.store_int hm0 4 (by simp [Ctx.regions]) s.act rfl i (by simp [Ctx.regions]; omega)
    (s.act (s.nactive - 1)) { s with act := upd s.act i (s.act (s.nactive - 1)) } rfl
  refine cont _ _ _ hpick d1 (.ofBitVec E.act) (.ofBitVec (BitVec.ofNat 64 i))
    (.ofBitVec ((BitVec.ofInt 32 (s.act (s.nactive - 1))).setWidth 64)) ?_ (by rw [z1, hz])
    (by rw [df1, hdf]) (by rw [m1, hm]; exact Ctx.img_congr rfl hs)
  rw [r1, hd]; rfl

/-- `.Lsel`: the search for a trivial cell among `act[i..min(nactive, 10))`. -/
theorem loop_sel : ∀ t i (d : MachineData) (a : UInt64), i + t = min s.nactive 10 →
    (∀ j < i, ¬ s.ptn (s.act j).toNat ≤ E.P.level) →
    d.regs = { r0 with rsi := .ofBitVec E.act, rcx := .ofBitVec (BitVec.ofNat 64 i), r13 := a } →
    d.zmms = z → d.df = df → d.dmem = m0 → At 45 d Q := by
  have hn := h.n_lt
  have hnn := hW.nactive
  have hlv := h.level
  have none_of : ∀ i, i = min s.nactive 10 → (∀ j < i, ¬ s.ptn (s.act j).toNat ≤ E.P.level) →
      firstTrivial E.P s = none := by
    intro i hi hall
    unfold firstTrivial
    rw [List.find?_range_eq_none]
    intro j hj
    have := hall j (by omega)
    simpa using this
  intro t
  induction t with
  | zero =>
    intro i d a hi hall hd hz hdf hm
    refine At.seq (blk_sel1 d i s.nactive (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hrbp))
      fun d1 r1 z1 m1 df1 => ?_
    by_cases h1 : s.nactive ≤ i
    · rw [if_pos h1]
      exact sel_none h s hW hna r0 z df m0 hm0 hrbp hr9 hr15 Q cont (none_of i (by omega) hall) d1 _ _
        (by rw [r1, hd]) (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1, hm])
    rw [if_neg h1]
    refine At.seq (blk_sel2 d1 i (by omega) (by rw [r1, hd])) fun d2 r2 z2 m2 df2 => ?_
    rw [if_pos (by omega)]
    exact sel_none h s hW hna r0 z df m0 hm0 hrbp hr9 hr15 Q cont (none_of i (by omega) hall) d2 _ _
      (by rw [r2, r1, hd]) (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) (by rw [m2, m1, hm])
  | succ t ih =>
    intro i d a hi hall hd hz hdf hm
    refine At.seq (blk_sel1 d i s.nactive (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hrbp))
      fun d1 r1 z1 m1 df1 => ?_
    rw [if_neg (by omega)]
    refine At.seq (blk_sel2 d1 i (by omega) (by rw [r1, hd])) fun d2 r2 z2 m2 df2 => ?_
    rw [if_neg (by omega)]
    obtain ⟨a0, a1⟩ := hW.act i (by omega)
    obtain ⟨hl, hp⟩ := sel_loads h s hW m0 hm0 i (by omega)
    refine At.seq (blk_sel3 d2 E.act E.ptn i (s.act i).toNat (BitVec.ofInt 32 E.P.level)
      (BitVec.ofInt 32 (s.ptn (s.act i).toNat)) (by omega) (by rw [r2, r1, hd]) (by rw [r2, r1, hd])
      (by rw [r2, r1, hd]; exact hr9) (by rw [r2, r1, hd]; exact hr15) (by rw [m2, m1, hm]; exact hl)
      (by rw [m2, m1, hm]; exact hp)) fun d3 r3 z3 m3 df3 => ?_
    have hR := hW.rng.ptn _ (show (s.act i).toNat < E.P.n by omega)
    rw [toInt_ofInt32 _ hR.1 hR.2, toInt_ofInt32 _ hlv.1 hlv.2]
    by_cases hp' : s.ptn (s.act i).toNat ≤ E.P.level
    · rw [if_pos hp']
      exact sel_some h s hW hna r0 z df m0 hm0 hrbp hr9 hr15 Q cont i (by omega) hall hp' d3
        (by rw [r3, r2, r1, hd]) (by rw [z3, z2, z1, hz]) (by rw [df3, df2, df1, hdf]) (by rw [m3, m2, m1, hm])
    · rw [if_neg hp']
      refine At.seq (blk_sel4 d3 i (by omega) (by rw [r3, r2, r1, hd])) fun d4 r4 z4 m4 df4 => ?_
      refine ih (i + 1) d4 _ (by omega) (fun j hj => ?_) (by rw [r4, r3, r2, r1, hd]) (by rw [z4, z3, z2, z1, hz])
        (by rw [df4, df3, df2, df1, hdf]) (by rw [m4, m3, m2, m1, hm])
      by_cases hji : j = i
      · subst hji; exact hp'
      · exact hall j (by omega)

end sel

/-- `.Lmain` with the loop condition true, to `.Lm1ok`: the choice of the splitter,
    `DELELEMENT`, its `MASH`, `RESETMARKS1`. -/
theorem part_select {s : St} {d : MachineData} (hM : Main E s d) (hW : Wf E.P s) (hc : Cond E.P s)
    (Q : MachineState → Prop)
    (cont : ∀ d', Sel E (pre E.P s).1 (pre E.P s).2.1 (pre E.P s).2.2 d' → At 94 d' Q) : At 37 d Q := by
  have hn := h.n_lt
  have hnn := hW.nactive
  have hna : s.nactive < 2 ^ 31 := by omega
  have hL := hW.longcode
  have hnc := hW.rng.numcells
  obtain ⟨hc1, hc2⟩ := hc
  have l148 : Mem.loadInt d.dmem (E.A + 148#64) 4 = some ((BitVec.ofInt 32 s.numcells).toNat : Int) := by
    have := h.load_tail hM.img 0 (by decide)
    rw [show tailf s 0 = s.numcells by simp [tailf]] at this
    rw [toNat_ofInt32]; exact this
  have l132 : Mem.loadInt d.dmem (E.A + 132#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    have := h.load_struct hM.img 132 4 (by decide)
    have hf := h.f_n
    rw [show (E.A + 132 : BitVec 64) = E.A + 132#64 from rfl] at hf
    rw [show E.A + 132#64 = E.A + BitVec.ofNat 64 132 from rfl, this, hf, toNat_ofNat32' _ (by omega)]
  have l56 : Mem.loadInt d.dmem (E.A + 56#64) 8 = some (E.act.toNat : Int) := by
    rw [show E.A + 56#64 = E.A + BitVec.ofNat 64 56 from rfl, h.load_struct hM.img 56 8 (by decide)]
    exact h.p_act
  refine At.seq (blk_test0 d s.nactive hna hM.rbp) fun d1 r1 z1 m1 df1 => ?_
  rw [if_neg (by omega)]
  refine At.seq (blk_cmp d1 E.A s.numcells E.P.n hn hnc (by rw [r1]; exact hM.rdi) (by rw [m1]; exact l148)
    (by rw [m1]; exact l132)) fun d2 r2 z2 m2 df2 => ?_
  rw [if_neg (by omega)]
  refine At.seq (blk_selinit d2 E.A E.act (by rw [r2, r1]; exact hM.rdi) (by rw [m2, m1]; exact l56))
    fun d3 r3 z3 m3 df3 => ?_
  have hr15 : d2.regs.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64 := by
    rw [r2, r1, sw_ofInt32 E.P.level]; exact hM.r15
  refine loop_sel h s hW hc1 d2.regs d.zmms d.df d.dmem hM.img (by rw [r2, r1]; exact hM.rbp)
    (by rw [r2, r1]; exact hM.r9) hr15 Q ?_ (min s.nactive 10) 0 d3 d2.regs.r13 (by omega) (by intro j hj; omega)
    (by rw [r3]) (by rw [z3, z2, z1]) (by rw [df3, df2, df1]) (by rw [m3, m2, m1])
  intro c triv s1 hpick d4 x1 x2 x3 hd4 hz4 hdf4 himg4
  obtain ⟨hcn, hlc, hna1, hmv, hact, hvm⟩ := pick_facts E.P s hW hc1 hpick
  have l16 : Mem.loadInt d4.dmem (E.A + 16#64) 8 = some (E.active.toNat : Int) := by
    rw [show E.A + 16#64 = E.A + BitVec.ofNat 64 16 from rfl, h.load_struct himg4 16 8 (by decide)]
    exact h.p_active
  have hm64 : c / 64 < E.P.m := by have := h.n_le; omega
  have lw := h.load_word himg4 (c / 64) hm64
  refine At.seq (blk_del1 d4 E.A E.active c (by omega) (by rw [hd4, r2, r1]; exact hM.rdi) (by rw [hd4]) l16)
    fun d5 r5 z5 m5 df5 => ?_
  have hrbx : d5.regs.rbx.toBitVec = BitVec.ofNat 64 s.longcode := by
    rw [r5, hd4, r2, r1, ← Nat.mod_eq_of_lt (show s.longcode < 2 ^ 32 by omega)]; exact hM.rbx
  refine At.seq (blk_del2 d5 E.active (s1.active (c / 64)) c s.longcode (by omega) hL (by rw [r5])
    (by rw [r5]) (by rw [r5, hd4]) (by rw [r5]) hrbx (by rw [m5]; exact lw)) fun d6 r6 z6 m6 df6 => ?_
  have himg6 : E.Img { s1 with active := delElt s1.active c, longcode := mash s1.longcode c } d6.dmem := by
    rw [m6, m5]
    have := h.store_word himg4 (c / 64) hm64 (s1.active (c / 64) &&& ~~~bit c)
      { s1 with active := RefineCells.upd s1.active (c / 64) (s1.active (c / 64) &&& ~~~bit c) } rfl
    exact Ctx.img_congr rfl this
  have hmv1 := hW.mv1
  refine marks1 h d6.regs d6.zmms d6.df (by rw [r6, r5, hd4, r2, r1]; exact hM.rdi) (by simp only; omega) Q ?_
    d6 rfl rfl rfl himg6
  rintro d7 ⟨a, b, c', e, hd7⟩ hz7 hdf7 himg7
  have hpre : pre E.P s = (c, triv, { { s1 with active := delElt s1.active c, longcode := mash s1.longcode c } with
      vm1 := (resetMarks E.P.vm1sz s1.vm1 s1.mv1).1, mv1 := (resetMarks E.P.vm1sz s1.vm1 s1.mv1).2 }) := by
    unfold pre; rw [hpick]
  refine cont d7 ?_
  rw [hpre]
  exact {
    rdi := by rw [hd7, r6, r5, hd4, r2, r1]; exact hM.rdi
    rsp := by rw [hd7, r6, r5, hd4, r2, r1]; exact hM.rsp
    z := by rw [hz7, z6, z5, hz4]; exact hM.z
    df := by rw [hdf7, df6, df5, hdf4]; exact hM.df
    r8 := by rw [hd7, r6, r5, hd4, r2, r1]; exact hM.r8
    r9 := by rw [hd7, r6, r5, hd4, r2, r1]; exact hM.r9
    r10 := by rw [hd7, r6, r5, hd4, r2, r1]; exact hM.r10
    r11 := by rw [hd7, r6, r5, hd4, r2, r1]; exact hM.r11
    r12 := by rw [hd7, r6, r5, hd4, r2, r1]; exact hM.r12
    r15 := by rw [hd7, r6, r5, hd4, r2, r1]; exact hM.r15
    rbx := by rw [hd7, r6, hlc]
    rbp := by rw [hd7, r6, r5, hd4, hna1]
    r13 := by rw [hd7, r6, r5, hd4]
    r14 := by rw [hd7, r6, r5, hd4]
    img := himg7 }

end

end NautyVerified.Hybrid.SgAsm
