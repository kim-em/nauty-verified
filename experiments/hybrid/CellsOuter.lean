import CellsLoopB
import CellsSplit
import CellsSpec

/-!
# The loop over the cells

`Outer E st c d` is the native state at the head of the cell loop: the loop
registers, the parked callee-saved registers and struct pointer, `longcode` in
`xmm12`, `cell1 = c` in `r8`, and memory holding the model state `st`.
`Loaded` adds the reloaded `n`, `ptn` and `level`.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

/-- The registers that stay fixed between cells. -/
def fixRegs (r : Reg64s) := (r.r10, r.rbx, r.r15, r.r12, r.r13, r.r11, r.r14, r.rsp)

/-- The vector registers that stay fixed between cells. -/
def fixZ (z : RegZmms) := (z.zmm0, z.zmm1, z.zmm2, z.zmm3, z.zmm4, z.zmm5, z.zmm6)

structure Outer (E : Ctx) (st : St) (c : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.A
  r10 : d.regs.r10.toBitVec = E.lab
  rbx : d.regs.rbx.toBitVec = E.count
  r15 : d.regs.r15.toBitVec = E.bucket
  r12 : d.regs.r12.toBitVec = BitVec.ofNat 64 E.P.m
  r13 : d.regs.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))
  r11 : d.regs.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))
  r14 : d.regs.r14.toBitVec = -BitVec.ofNat 64 E.P.wn
  rsp : d.regs.rsp = E.s0.regs.rsp
  z : fixZ d.zmms = (vx E.s0.regs.rbx.toBitVec, vx E.s0.regs.rbp.toBitVec, vx E.s0.regs.r12.toBitVec,
    vx E.s0.regs.r13.toBitVec, vx E.s0.regs.r14.toBitVec, vx E.s0.regs.r15.toBitVec, vx E.A)
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c
  z12 : d.zmms.zmm12 = vx (BitVec.ofNat 64 st.longcode)
  df : d.df = E.s0.df
  img : E.Img st d.dmem

structure Loaded (E : Ctx) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 E.P.n
  rsi : d.regs.rsi.toBitVec = E.ptn
  rdx : d.regs.rdx.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64

/-- The routine's postcondition, as in `CtxSpec`. -/
def Final (E : Ctx) (ra : _root_.Int64) (st' : St) (u : MachineState) : Prop :=
  u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofNat 64 st'.longcode ∧
    u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
    (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
      u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
      u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
    u.data.df = E.s0.df ∧ E.Img st' u.data.dmem

theorem Outer.next {E : Ctx} {st : St} {c : Nat} {d : MachineData} (O : Outer E st c d) (st2 : St) (c2 : Nat)
    (d2 : MachineData) (hr : fixRegs d2.regs = fixRegs d.regs) (hrdi : d2.regs.rdi.toBitVec = E.A)
    (hz : fixZ d2.zmms = fixZ d.zmms)
    (h8 : d2.regs.r8.toBitVec = BitVec.ofNat 64 c2)
    (h12 : d2.zmms.zmm12 = vx (BitVec.ofNat 64 st2.longcode)) (hdf : d2.df = d.df)
    (himg : E.Img st2 d2.dmem) : Outer E st2 c2 d2 := by
  simp only [fixRegs, Prod.mk.injEq] at hr
  obtain ⟨e2, e3, e4, e5, e6, e7, e8, e9⟩ := hr
  exact ⟨hrdi, by rw [e2]; exact O.r10, by rw [e3]; exact O.rbx, by rw [e4]; exact O.r15,
    by rw [e5]; exact O.r12, by rw [e6]; exact O.r13, by rw [e7]; exact O.r11, by rw [e8]; exact O.r14,
    by rw [e9]; exact O.rsp, by rw [hz]; exact O.z, h8, h12, by rw [hdf]; exact O.df, himg⟩

/-! ## Model facts -/

theorem cellEnd_bounds (ptn : Nat → Int) (lv : Int) (n : Nat) (hlast : ptn (n - 1) ≤ lv) :
    ∀ (k j : Nat), j < n → n ≤ j + k + 1 → j ≤ cellEnd ptn lv k j ∧ cellEnd ptn lv k j < n := by
  intro k
  induction k with
  | zero => intro j hj _; simp [cellEnd]; exact hj
  | succ k ih =>
    intro j hj hk
    simp only [cellEnd]
    split
    · rename_i hp
      have : j ≠ n - 1 := fun e => by rw [← e] at hlast; omega
      have := ih (j + 1) (by omega) (by omega)
      omega
    · exact ⟨Nat.le_refl _, hj⟩

theorem members_le (P : Par) (lab : Nat → Int) :
    ∀ (k i : Nat) (count : Nat → Int) (mn mx : Nat), mx ≤ 64 * P.wn →
      (members P lab k i count mn mx).2.2 ≤ 64 * P.wn ∧ (members P lab k i count mn mx).2.1 ≤ mn := by
  intro k
  induction k with
  | zero => intro i count mn mx h; exact ⟨h, Nat.le_refl _⟩
  | succ k ih =>
    intro i count mn mx h
    simp only [members]
    have := rowCount_le P (lab i).toNat
    have := ih (i + 1) (upd count i (rowCount P (lab i).toNat)) (min mn (rowCount P (lab i).toNat))
      (max mx (rowCount P (lab i).toNat)) (by omega)
    omega

private theorem sx_add' (X Y : BitVec 64) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 32 X) + Y) = BitVec.setWidth 32 (X + Y) := by
  rw [BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.getLsbD_signExtend, hk]
  intro _; omega

private theorem mash_sx32 (L x : Nat) (hL : L < 2 ^ 63) (hx : x < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.ofNat 32 x) +
      (BitVec.ofNat 64 L ^^^ 27421#64)) &&& 32767#32) = BitVec.ofNat 64 (mash L x) := by
  rw [← setWidth_ofNat x hx, sx_add']
  apply BitVec.eq_of_toNat_eq
  have hxor : L ^^^ 27421 < 2 ^ 64 := Nat.xor_lt_two_pow (by omega) (by omega)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat,
    mash, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 27421 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 32767 < 2 ^ 32 by omega)]
  rw [show 32767 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 32), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 64),
    Nat.add_comm x]

private theorem ofNat_toNat_add (X Y : BitVec 64) : BitVec.ofNat 64 (X.toNat + Y.toNat) = X + Y := by
  apply BitVec.eq_of_toNat_eq; simp

variable [Kraken.WellFormedLayout cells]

/-! ## Entry and exit -/

/-- Instructions 24-26 from the cell-loop head. -/
theorem reload {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {c : Nat} {d : MachineData} (O : Outer E st c d)
    (Q : MachineState → Prop) (cont : ∀ d', Outer E st c d' → Loaded E d' → At 27 d' Q) : At 23 d Q := by
  have hn := h.n_lt
  have h80 : Mem.loadInt d.dmem (E.A + 80#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    rw [toNat_ofNat32 _ (by omega)]; exact (h.load_struct O.img 80 4 (by omega)).trans h.f_n
  have h16 : Mem.loadInt d.dmem (E.A + 16#64) 8 = some (E.ptn.toNat : Int) :=
    (h.load_struct O.img 16 8 (by omega)).trans h.p_ptn
  have h72 : Mem.loadInt d.dmem (E.A + 72#64) 4 = some ((BitVec.ofInt 32 E.P.level).toNat : Int) := by
    rw [toNat_ofInt32]; exact (h.load_struct O.img 72 4 (by omega)).trans h.f_level
  refine At.seq (blk_load d E.A E.ptn E.P.n (BitVec.ofInt 32 E.P.level) hn O.rdi h80 h16 h72) ?_
  intro d' hr hz hm hdf
  refine cont d' (O.next st c d' (by rw [hr]; rfl) (by rw [hr]; exact O.rdi) (by rw [hz]) (by rw [hr]; exact O.r8)
    (by rw [hz]; exact O.z12) (by rw [hdf]) (by rw [hm]; exact O.img)) ⟨by rw [hr], by rw [hr], by rw [hr]⟩

/-- Leaving when `cell1 ≥ n`: instructions 28-29 and 192-199. -/
theorem finish {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {c : Nat} {d : MachineData} (O : Outer E st c d)
    (L : Loaded E d) (hc : E.P.n ≤ c) (hc' : c < 2 ^ 31) (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 27 d (Final E ra st) := by
  have hn := h.n_lt
  refine At.seq (blk_test d E.P.n c hn hc' L.rcx O.r8) ?_
  intro d1 hr1 hz1 hm1 hdf1
  rw [if_pos hc]
  have z0 : d.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec := congrArg (fun p => p.1) O.z
  have z1 : d.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec := congrArg (fun p => p.2.1) O.z
  have z2 : d.zmms.zmm2 = vx E.s0.regs.r12.toBitVec := congrArg (fun p => p.2.2.1) O.z
  have z3 : d.zmms.zmm3 = vx E.s0.regs.r13.toBitVec := congrArg (fun p => p.2.2.2.1) O.z
  have z4 : d.zmms.zmm4 = vx E.s0.regs.r14.toBitVec := congrArg (fun p => p.2.2.2.2.1) O.z
  have z5 : d.zmms.zmm5 = vx E.s0.regs.r15.toBitVec := congrArg (fun p => p.2.2.2.2.2.1) O.z
  unfold At
  refine eventually_weaken _ _ _ _ ?_ (blk_done d1 (BitVec.ofNat 64 st.longcode) _ _ _ _ _ _ ra
    (by rw [hz1]; exact O.z12) (by rw [hz1]; exact z0) (by rw [hz1]; exact z1) (by rw [hz1]; exact z2)
    (by rw [hz1]; exact z3) (by rw [hz1]; exact z4) (by rw [hz1]; exact z5)
    (by rw [hm1, hr1, O.rsp, h.load_ret O.img]; exact hret))
  rintro u ⟨hpc, hr, hm, hdf⟩
  refine ⟨hpc, by rw [hr], by rw [hr, hr1, O.rsp], ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr],
    by rw [hr], by rw [hr]⟩, by rw [hdf, hdf1, O.df], by rw [hm, hm1]; exact O.img⟩

theorem Outer.same {E : Ctx} {st : St} {c : Nat} {d d2 : MachineData} (O : Outer E st c d)
    (hr : d2.regs = d.regs) (hz : d2.zmms = d.zmms) (hm : d2.dmem = d.dmem) (hdf : d2.df = d.df) :
    Outer E st c d2 :=
  O.next st c d2 (by rw [hr]) (by rw [hr]; exact O.rdi) (by rw [hz]) (by rw [hr]; exact O.r8)
    (by rw [hz]; exact O.z12) hdf (by rw [hm]; exact O.img)

theorem Loaded.same {E : Ctx} {d d2 : MachineData} (L : Loaded E d) (hr : d2.regs = d.regs) : Loaded E d2 :=
  ⟨by rw [hr]; exact L.rcx, by rw [hr]; exact L.rsi, by rw [hr]; exact L.rdx⟩

theorem load_ptn {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m) (q : Nat)
    (hq : q < E.P.n) :
    Mem.loadInt m (E.ptn + BitVec.ofNat 64 (4 * q)) 4 = some ((BitVec.ofInt 32 (st.ptn q)).toNat : Int) := by
  rw [toNat_ofInt32]
  exact h.load_int hm 1 (by simp [Ctx.regions]) st.ptn rfl q (by show 4 * q + 4 ≤ 4 * E.P.n; omega)

/-- Instruction 35, from the label before it. -/
theorem blk_cell34 (s : MachineData) :
    At 34 s (Post 36 { s.regs with r9 := s.regs.r8 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 69-75 (`blk_mash` with `bmin + cell1` up to `2 ^ 32`). -/
theorem blk_mash2 (s : MachineData) (c lo L : Nat) (hc : lo + c < 2 ^ 32) (hL : L < 2 ^ 63)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hz12 : s.zmms.zmm12 = vx (BitVec.ofNat 64 L)) :
    At 68 s (Post 23
      { s.regs with
          rcx := .ofBitVec (BitVec.signExtend 64 (BitVec.ofNat 32 (lo + c))),
          rax := .ofBitVec (BitVec.ofNat 64 (mash L (lo + c))) }
      { s.zmms with zmm12 := vx (BitVec.ofNat 64 (mash L (lo + c))) } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 8
    tactic =>
      knorm [hrcx, hrbp, hz12, vx_low, setWidth_ofNat lo (by omega), setWidth_ofNat c (by omega),
        sw32_64, ← BitVec.ofNat_add, mash_sx32 L (lo + c) hL hc]
      kfin
      all_goals simp only [ofNat_toNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show lo < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
        ← BitVec.ofNat_add, mash_sx32 L (lo + c) hL hc]
/-- A nontrivial cell `[c, cell2]`: instructions 35-75 or 35-67 and the split. -/
theorem step_cell {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {c : Nat} {d : MachineData}
    (O : Outer E st c d) (L : Loaded E d) (hwf : Wf E.P st) (hc : c < E.P.n)
    (hp : E.P.level < st.ptn c) (cell2 : Nat)
    (hce : cellEnd st.ptn E.P.level (E.P.n - c - 1) (c + 1) = cell2) (st2 : St)
    (hcell : cell E.P c cell2 st = some st2) (Q : MachineState → Prop)
    (cont : ∀ d', Outer E st2 (cell2 + 1) d' → At 23 d' Q) : At 34 d Q := by
  have hn := h.n_lt
  have := h.n_le
  have := h.m_lt
  have hc1 : c + 1 < E.P.n := by
    have : c ≠ E.P.n - 1 := fun e => by have := hwf.last; rw [← e] at this; omega
    omega
  have hb := cellEnd_bounds st.ptn E.P.level E.P.n hwf.last (E.P.n - c - 1) (c + 1) hc1 (by omega)
  rw [hce] at hb
  have hlv := toInt_ofInt32 E.P.level h.level.1 h.level.2
  have e8 : d.regs.r8 = .ofBitVec (BitVec.ofNat 64 c) := uint64_ext (by rw [UInt64.toBitVec_ofBitVec]; exact O.r8)
  have hz6 : d.zmms.zmm6 = vx E.A := congrArg (fun p => p.2.2.2.2.2.2) O.z
  obtain ⟨⟨cnt, bmin, bmax⟩, hmem⟩ :
    ∃ r, members E.P st.lab (cell2 + 1 - c) c st.count (E.P.n + 1) 0 = r := ⟨_, rfl⟩
  have hml := members_le E.P st.lab (cell2 + 1 - c) c st.count (E.P.n + 1) 0 (Nat.zero_le _)
  rw [hmem] at hml
  simp only at hml
  have hwn : 64 * E.P.wn < 2 ^ 31 := by have := h.window; have := h.m_lt; omega
  refine At.seq (blk_cell34 d) ?_
  intro d3 hr3 hz3 hm3 hdf3
  refine loop_end E.ptn (BitVec.ofInt 32 E.P.level) st.ptn E.P.n d.regs d.zmms d.dmem d.df Q cell2 hn L.rsi L.rdx
    (fun q hq => load_ptn h O.img q hq) hwf.ptn (by rw [hlv]; exact hwf.last) ?_ (E.P.n - c - 1) c d3
    (by omega) hc1 (by rw [hlv]; exact hce) (by rw [hr3]; simp only [e8]) hz3 hm3 hdf3
  intro d4 hr4 hz4 hm4 hdf4
  refine At.seq (blk_mset d4 E.P.n (by omega) (by rw [hr4]; exact L.rcx)) ?_
  intro d5 hr5 hz5 hm5 hdf5
  refine loop_member h st cell2 { d.regs with r9 := .ofBitVec (BitVec.ofNat 64 cell2) }
    { d.zmms with zmm7 := vx (BitVec.ofNat 64 c) } d.df Q O.r10 O.r12 O.r11 O.r13 O.r14 O.rbx rfl hb.2
    hwf.lab (cnt, bmin, bmax) ?_ (cell2 + 1 - c) c st.count (E.P.n + 1) 0 d5 _ _ _ _ (by omega) (by omega)
    (by omega) (by omega) hmem (by rw [hr5, hr4, ← e8] <;> rfl) (by rw [hz5, hz4, hr4, e8] <;> rfl)
    (by rw [hdf5, hdf4]) (by rw [hm5, hm4]; exact O.img)
  intro d6 b1 b2 b3 b4 hr6 hz6' hdf6 himg6
  simp only at hr6
  refine At.seq (blk_mdone d6 E.A c bmin bmax (by omega) (by omega) (by rw [hz6']; exact hz6) (by rw [hz6'])
    (by rw [hr6]) (by rw [hr6])) ?_
  intro d7 hr7 hz7 hm7 hdf7
  by_cases heq : bmin = bmax
  · rw [if_pos heq]
    have hcode := hwf.code
    refine At.seq (blk_mash2 d7 c bmin st.longcode (by omega) (by omega) (by rw [hr7]) (by rw [hr7, hr6])
      (by rw [hz7, hz6']; exact O.z12)) ?_
    intro d8 hr8 hz8 hm8 hdf8
    have hcell' : cell E.P c cell2 st = some { st with count := cnt, longcode := mash st.longcode (bmin + c) } := by
      simp only [cell, hmem]; rw [if_pos heq]
    rw [hcell'] at hcell
    cases hcell
    exact cont d8 (O.next _ _ d8 (by simp only [hr8, hr7, hr6, fixRegs]) (by rw [hr8, hr7] <;> rfl)
      (by simp only [hz8, hz7, hz6', fixZ]) (by rw [hr8, hr7, hr6] <;> rfl) (by rw [hz8] <;> rfl)
      (by rw [hdf8, hdf7, hdf6]) (by rw [hm8, hm7]; exact himg6))
  · rw [if_neg heq]
    refine cell_split h st st2 c cell2 bmin bmax cnt (by omega) hb.2 hwf hmem heq hcell d7 Q
      (by rw [hr7]) (by rw [hr7]) (by rw [hr7, hr6]) (by rw [hr7, hr6]) (by rw [hr7, hr6] <;> rfl)
      (by rw [hr7, hr6]; exact O.r10) (by rw [hr7, hr6]; exact O.rbx) (by rw [hr7, hr6]; exact O.r15)
      (by rw [hz7, hz6']; exact O.z12) (by rw [hm7]; exact himg6) ?_
    intro d' a b c' e f hr' hz' hdf' himg'
    exact cont d' (O.next _ _ d' (by simp only [hr', hr7, hr6, fixRegs]) (by rw [hr', hr7] <;> rfl)
      (by simp only [hz', hz7, hz6', fixZ]) (by rw [hr'] <;> rfl) (by rw [hz']) (by rw [hdf', hdf7, hdf6]) himg')

/-- The cell loop, from its head at instruction 27, with at most `k` cells left. -/
theorem outer {E : Ctx} {lc : Nat} (h : E.Ok lc) (st' : St) (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    ∀ (k c : Nat) (st : St) (d : MachineData), Outer E st c d → Loaded E d → Wf E.P st → c ≤ E.P.n →
      E.P.n ≤ c + k → RefineCells.cells E.P k c st = some st' → At 27 d (Final E ra st') := by
  have hn := h.n_lt
  have hlv := toInt_ofInt32 E.P.level h.level.1 h.level.2
  intro k
  induction k with
  | zero =>
    intro c st d O L _ hc hk hcells
    simp only [RefineCells.cells, Option.some.injEq] at hcells
    subst hcells
    exact finish h O L (by omega) (by omega) ra hret
  | succ k ih =>
    intro c st d O L hwf hc hk hcells
    by_cases hcn : c < E.P.n
    · rw [RefineCells.cells, if_pos hcn] at hcells
      refine At.seq (blk_test d E.P.n c hn (by omega) L.rcx O.r8) ?_
      intro d1 hr1 hz1 hm1 hdf1
      rw [if_neg (by omega)]
      have hpr := hwf.ptn c hcn
      refine At.seq (blk_ptn d1 E.ptn c (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (st.ptn c))
        (by rw [hr1]; exact L.rsi) (by rw [hr1]; exact O.r8) (by rw [hr1]; exact L.rdx)
        (by rw [hm1]; exact load_ptn h O.img c hcn)) ?_
      intro d2 hr2 hz2 hm2 hdf2
      rw [hlv, toInt_ofInt32 _ hpr.1 hpr.2]
      have O2 := (O.same (d2 := d1) hr1 hz1 hm1 hdf1).same (d2 := d2) hr2 hz2 hm2 hdf2
      have L2 := (L.same (d2 := d1) hr1).same (d2 := d2) hr2
      by_cases hp : E.P.level < st.ptn c
      · rw [if_pos hp]
        have hce : cellEnd st.ptn E.P.level (E.P.n - c) c =
            cellEnd st.ptn E.P.level (E.P.n - c - 1) (c + 1) := by
          rw [show E.P.n - c = (E.P.n - c - 1) + 1 by omega]
          simp only [cellEnd, gt_iff_lt, if_pos hp]
          rfl
        rw [hce] at hcells
        have hc1 : c + 1 < E.P.n := by
          have : c ≠ E.P.n - 1 := fun e => by have := hwf.last; rw [← e] at this; omega
          omega
        have hb := cellEnd_bounds st.ptn E.P.level E.P.n hwf.last (E.P.n - c - 1) (c + 1) hc1 (by omega)
        generalize hc2 : cellEnd st.ptn E.P.level (E.P.n - c - 1) (c + 1) = cell2 at hcells hb
        rw [if_neg (by omega)] at hcells
        cases hcl : cell E.P c cell2 st with
        | none => rw [hcl] at hcells; simp at hcells
        | some st2 =>
          rw [hcl] at hcells
          simp only at hcells
          have hwf2 := cell_wf E.P st st2 c cell2 (by omega) hb.2 h.level hwf hcl
          refine step_cell h O2 L2 hwf hcn hp cell2 hc2 st2 hcl _ ?_
          intro d3 O3
          exact reload h O3 _ fun d4 O4 L4 => ih (cell2 + 1) st2 d4 O4 L4 hwf2 (by omega) (by omega) hcells
      · rw [if_neg hp]
        have hce : cellEnd st.ptn E.P.level (E.P.n - c) c = c := by
          rw [show E.P.n - c = (E.P.n - c - 1) + 1 by omega]
          simp only [cellEnd, gt_iff_lt, if_neg hp]
        rw [hce, if_pos rfl] at hcells
        refine At.seq (blk_single d2 c (by omega) (by rw [hr2, hr1]; exact O.r8)) ?_
        intro d3 hr3 hz3 hm3 hdf3
        exact ih (c + 1) st d3 (O2.next st (c + 1) d3 (by rw [hr3]; rfl) (by rw [hr3]; exact O2.rdi)
            (by rw [hz3]) (by rw [hr3]) (by rw [hz3]; exact O2.z12) hdf3 (by rw [hm3]; exact O2.img))
          ⟨by rw [hr3]; exact L2.rcx, by rw [hr3]; exact L2.rsi, by rw [hr3]; exact L2.rdx⟩
          hwf (by omega) (by omega) hcells
    · rw [RefineCells.cells, if_neg hcn, Option.some.injEq] at hcells
      subst hcells
      exact finish h O L (by omega) (by omega) ra hret

end NautyVerified.Hybrid.CellsAsm
