import CellsLoopB
import CellsPair
import CellsSplit
import CellsRelink
import CellsSpec

/-!
# The walk over the cell list

`Outer E st c pv d` is the native state at the head of the cell loop: the loop
registers (with `r11` and `r13` set by the mode), the parked callee-saved registers and
struct pointer, `longcode` in `r15`, `cell1 = c` in `r8`, `prev = pv` in `xmm13`, and memory holding the
model state `st`. `Loaded` adds the reloaded `n` and `posp`. `outer`
follows the model's list walk `RefineCells.cells`.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

/-- The registers that stay fixed between cells. -/
def fixRegs (r : Reg64s) := (r.r10, r.rbx, r.r12, r.r13, r.r11, r.r14, r.rsp)

/-- The vector registers that stay fixed between cells: the parked callee-saved registers
    and struct pointer, and the mode. -/
def fixZ (z : RegZmms) := (z.zmm0, z.zmm1, z.zmm2, z.zmm3, z.zmm4, z.zmm5, z.zmm6, z.zmm15)

structure Outer (E : Ctx) (st : St) (c pv : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.A
  r10 : d.regs.r10.toBitVec = E.lab
  rbx : d.regs.rbx.toBitVec = E.count
  r15 : d.regs.r15.toBitVec = BitVec.ofNat 64 st.longcode
  r12 : d.regs.r12.toBitVec = BitVec.ofNat 64 E.P.m
  r13 : d.regs.r13.toBitVec = E.r13v
  r11 : d.regs.r11.toBitVec = E.r11v
  r14 : d.regs.r14.toBitVec = -BitVec.ofNat 64 E.P.wn
  rsp : d.regs.rsp = E.s0.regs.rsp
  z : fixZ d.zmms = (vx E.s0.regs.rbx.toBitVec, vx E.s0.regs.rbp.toBitVec, vx E.s0.regs.r12.toBitVec,
    vx E.s0.regs.r13.toBitVec, vx E.s0.regs.r14.toBitVec, vx E.s0.regs.r15.toBitVec, vx E.A,
    vx (BitVec.ofNat 64 (modeOf E.P)))
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c
  z13 : d.zmms.zmm13 = vx (BitVec.ofNat 64 pv)
  df : d.df = E.s0.df
  img : E.Img st d.dmem

structure Loaded (E : Ctx) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 E.P.n
  rsi : d.regs.rsi.toBitVec = E.posp

/-- The routine's postcondition, as in `CtxSpec`. -/
def Final (E : Ctx) (ra : _root_.Int64) (st' : St) (u : MachineState) : Prop :=
  u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofNat 64 st'.longcode ∧
    u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
    (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
      u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
      u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
    u.data.df = E.s0.df ∧ E.Img st' u.data.dmem

theorem Outer.next {E : Ctx} {st : St} {c pv : Nat} {d : MachineData} (O : Outer E st c pv d) (st2 : St)
    (c2 pv2 : Nat) (d2 : MachineData) (hr : fixRegs d2.regs = fixRegs d.regs)
    (hrdi : d2.regs.rdi.toBitVec = E.A) (hz : fixZ d2.zmms = fixZ d.zmms)
    (h8 : d2.regs.r8.toBitVec = BitVec.ofNat 64 c2)
    (h15 : d2.regs.r15.toBitVec = BitVec.ofNat 64 st2.longcode)
    (h13 : d2.zmms.zmm13 = vx (BitVec.ofNat 64 pv2)) (hdf : d2.df = d.df)
    (himg : E.Img st2 d2.dmem) : Outer E st2 c2 pv2 d2 := by
  simp only [fixRegs, Prod.mk.injEq] at hr
  obtain ⟨e2, e3, e5, e6, e7, e8, e9⟩ := hr
  exact ⟨hrdi, by rw [e2]; exact O.r10, by rw [e3]; exact O.rbx, h15,
    by rw [e5]; exact O.r12, by rw [e6]; exact O.r13, by rw [e7]; exact O.r11, by rw [e8]; exact O.r14,
    by rw [e9]; exact O.rsp, by rw [hz]; exact O.z, h8, h13, by rw [hdf]; exact O.df, himg⟩

theorem Outer.same {E : Ctx} {st : St} {c pv : Nat} {d d2 : MachineData} (O : Outer E st c pv d)
    (hr : d2.regs = d.regs) (hz : d2.zmms = d.zmms) (hm : d2.dmem = d.dmem) (hdf : d2.df = d.df) :
    Outer E st c pv d2 :=
  O.next st c pv d2 (by rw [hr]) (by rw [hr]; exact O.rdi) (by rw [hz]) (by rw [hr]; exact O.r8)
    (by rw [hr]; exact O.r15) (by rw [hz]; exact O.z13) hdf (by rw [hm]; exact O.img)

/-! ## Model facts -/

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


/-- `count` holds `int` values. -/
def CntOk (P : Par) (s : St) : Prop := ∀ j < P.n, -2 ^ 31 ≤ s.count j ∧ s.count j < 2 ^ 31

theorem cntOk_upd {P : Par} {s : St} (h : CntOk P s) (i : Nat) (v : Int) (hv1 : -2 ^ 31 ≤ v)
    (hv2 : v < 2 ^ 31) (s' : St) (hs' : s'.count = upd s.count i v) : CntOk P s' := by
  intro j hj
  rw [hs']
  simp only [upd]
  split
  · exact ⟨hv1, hv2⟩
  · exact h j hj

/-- The counts `cell` leaves are those of the member loop. -/
theorem cell_count (P : Par) (c1 c2 : Nat) (s s' : St) (h : cell P c1 c2 s = some s') :
    s'.count = (members P s.lab (c2 + 1 - c1) c1 s.count (P.n + 1) 0).1 := by
  obtain ⟨⟨cnt, bmin, bmax⟩, hmem⟩ :
    ∃ r, members P s.lab (c2 + 1 - c1) c1 s.count (P.n + 1) 0 = r := ⟨_, rfl⟩
  simp only [cell, hmem] at h
  rw [hmem]
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl

theorem cell_cntOk (P : Par) (c1 c2 : Nat) (s s' : St) (hwn : 64 * P.wn < 2 ^ 31)
    (h : cell P c1 c2 s = some s') (hc : CntOk P s) : CntOk P s' := by
  intro j hj
  rw [cell_count P c1 c2 s s' h]
  obtain ⟨h1, h2, -, -, -⟩ := members_spec P s.lab (c2 + 1 - c1) c1 s.count (P.n + 1) 0
  by_cases hj' : j < c1 ∨ c1 + (c2 + 1 - c1) ≤ j
  · rw [h1 j hj']; exact hc j hj
  · rw [h2 j (by omega) (by omega)]
    have := rowCount_le P (s.lab j).toNat
    omega

theorem relink_cntOk (P : Par) (posp : Nat → Int) (cell1 cell2 : Nat) (next : Int) (hc2 : cell2 < P.n)
    (hn1 : 0 ≤ next) (hn2 : next < 2 ^ 31) (hn : P.n < 2 ^ 31) :
    ∀ (k c1 pv : Nat) (cnt : Nat → Int) (r : (Nat → Int) × Nat),
      (∀ j < P.n, -2 ^ 31 ≤ cnt j ∧ cnt j < 2 ^ 31) → pv < P.n →
      relink P posp cell1 cell2 next k c1 pv cnt = some r →
      (∀ j < P.n, -2 ^ 31 ≤ r.1 j ∧ r.1 j < 2 ^ 31) ∧ r.2 < P.n := by
  intro k
  induction k with
  | zero => intro c1 pv cnt r h hp hr; cases hr; exact ⟨h, hp⟩
  | succ k ih =>
    intro c1 pv cnt r h hp hr
    simp only [relink] at hr
    split at hr
    · split at hr
      · cases hr
      split at hr
      · refine ih _ _ _ _ ?_ (by omega) hr
        intro j hj
        simp only [upd]
        split
        · omega
        · split
          · omega
          · exact h j hj
      · exact ih _ _ _ _ h hp hr
    · cases hr; exact ⟨h, hp⟩

/-- The state and `prev` after a nonsingleton cell `[c, cell2]` with link `next`, from the
    result `s2` of `cell`: as the model's `cells` (`none` if a fragment's end is out of range). -/
def after (P : Par) (c cell2 : Nat) (next : Int) (s s2 : St) : Option (St × Nat) :=
  if splits P c cell2 s then
    match relink P s2.posp c cell2 next (cell2 + 1 - c) c c (upd s2.count c next) with
    | none => none
    | some r => some ({ s2 with count := r.1 }, r.2)
  else some ({ s2 with count := upd s2.count c next }, c)

theorem after_ok (P : Par) (c cell2 : Nat) (next : Int) (s s2 : St) (hc2 : cell2 < P.n) (hc : c ≤ cell2)
    (hn1 : 0 ≤ next) (hn2 : next < 2 ^ 31) (hn : P.n < 2 ^ 31) (hcnt : CntOk P s2) (st3 : St) (pv3 : Nat)
    (ha : after P c cell2 next s s2 = some (st3, pv3)) : CntOk P st3 ∧ pv3 < P.n := by
  have hu : ∀ j < P.n, -2 ^ 31 ≤ upd s2.count c next j ∧ upd s2.count c next j < 2 ^ 31 :=
    cntOk_upd hcnt c next (by omega) hn2 { s2 with count := upd s2.count c next } rfl
  unfold after at ha
  split at ha
  · split at ha
    · cases ha
    · rename_i r hr
      cases ha
      exact relink_cntOk P s2.posp c cell2 next hc2 hn1 hn2 hn _ _ _ _ _ hu (by omega) hr
  · cases ha; exact ⟨hu, by omega⟩

theorem wf_count {P : Par} {s : St} (h : Wf P s) (cnt : Nat → Int) : Wf P { s with count := cnt } :=
  ⟨h.lab, h.ptn, h.last, h.code⟩

theorem after_wf (P : Par) (c cell2 : Nat) (next : Int) (s s2 : St) (h : Wf P s2) (st3 : St) (pv3 : Nat)
    (ha : after P c cell2 next s s2 = some (st3, pv3)) : Wf P st3 := by
  unfold after at ha
  split at ha
  · split at ha
    · cases ha
    · cases ha; exact wf_count h _
  · cases ha; exact wf_count h _

variable [Kraken.WellFormedLayout cells]

/-! ## Entry and exit -/

/-- Instructions 23-26 (`.Lreload`), to the cell-loop head `.Louter`. -/
theorem reload {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {c pv : Nat} {d : MachineData}
    (O : Outer E st c pv d)
    (Q : MachineState → Prop) (cont : ∀ d', Outer E st c pv d' → Loaded E d' → At 39 d' Q) : At 22 d Q := by
  have hn := h.n_lt
  have h80 : Mem.loadInt d.dmem (E.A + 80#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    rw [toNat_ofNat32 _ (by omega)]; exact (h.load_struct O.img 80 4 (by omega)).trans h.f_n
  refine At.seq (blk_load d E.A E.bucket E.P.n hn O.rdi h80
    ((h.load_struct O.img 56 8 (by omega)).trans h.p_bucket)) ?_
  intro d' hr hz hm hdf
  refine cont d' (O.next st c pv d' (by rw [hr]; rfl) (by rw [hr]; exact O.rdi) (by rw [hz])
    (by rw [hr]; exact O.r8) (by rw [hr]; exact O.r15) (by rw [hz]; exact O.z13) (by rw [hdf])
    (by rw [hm]; exact O.img)) ⟨by rw [hr], by rw [hr]; rfl⟩

/-- Leaving when `cell1 ≥ n`: instructions 40-41 and 474-481. -/
theorem finish {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {c pv : Nat} {d : MachineData}
    (O : Outer E st c pv d)
    (L : Loaded E d) (hc : E.P.n ≤ c) (hc' : c < 2 ^ 31) (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 39 d (Final E ra st) := by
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
    (by rw [hr1]; exact O.r15) (by rw [hz1]; exact z0) (by rw [hz1]; exact z1) (by rw [hz1]; exact z2)
    (by rw [hz1]; exact z3) (by rw [hz1]; exact z4) (by rw [hz1]; exact z5)
    (by rw [hm1, hr1, O.rsp, h.load_ret O.img]; exact hret))
  rintro u ⟨hpc, hr, hm, hdf⟩
  refine ⟨hpc, by rw [hr], by rw [hr, hr1, O.rsp], ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr],
    by rw [hr], by rw [hr]⟩, by rw [hdf, hdf1, O.df], by rw [hm, hm1]; exact O.img⟩

theorem Loaded.same {E : Ctx} {d d2 : MachineData} (L : Loaded E d) (hr : d2.regs = d.regs) : Loaded E d2 :=
  ⟨by rw [hr]; exact L.rcx, by rw [hr]; exact L.rsi⟩

private theorem mash_sx32' (L x : Nat) (hL : L < 2 ^ 63) (hx : x < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((BitVec.ofNat 64 L ^^^ 27421#64) +
      BitVec.signExtend 64 (BitVec.ofNat 32 x)) &&& 32767#32) = BitVec.ofNat 64 (mash L x) := by
  rw [BitVec.add_comm]; exact mash_sx32 L x hL hx

/-- Instructions 34-38 (`.Lsame0`): `longcode = MASH(longcode, bmin + cell1)`, with `bmin + cell1` up
    to `2 ^ 32`; to the cell-loop head. -/
theorem blk_mash2 (s : MachineData) (c lo L : Nat) (hc : lo + c < 2 ^ 32) (hL : L < 2 ^ 63)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 c) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 L) :
    At 34 s (Post 39
      { s.regs with
          rdx := .ofBitVec (BitVec.signExtend 64 (BitVec.ofNat 32 (lo + c))),
          r15 := .ofBitVec (BitVec.ofNat 64 (mash L (lo + c))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 5
    tactic =>
      knorm [hrdx, hrbp, hr15, mash_sx32' L (lo + c) hL hc, setWidth_ofNat lo (by omega), setWidth_ofNat c (by omega),
        sw32_64, ← BitVec.ofNat_add, mash_sx32 L (lo + c) hL hc]
      kfin
      all_goals simp only [ofNat_toNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show lo < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
        ← BitVec.ofNat_add, mash_sx32 L (lo + c) hL hc, mash_sx32' L (lo + c) hL hc]

omit [Kraken.WellFormedLayout cells] in
theorem pair_of_mode {P : Par} (h : modeOf P = 2) : Pair P := by
  unfold modeOf at h
  repeat' split at h
  all_goals first | assumption | omega

omit [Kraken.WellFormedLayout cells] in
theorem ends_of_mode {P : Par} (h : modeOf P = 1) : Ends P := by
  unfold modeOf at h
  repeat' split at h
  all_goals first | assumption | omega

omit [Kraken.WellFormedLayout cells] in
theorem wn_of_mode {P : Par} (h : modeOf P ≠ 3) : 2 ≤ P.wn := by
  unfold modeOf at h
  repeat' split at h
  all_goals omega

omit [Kraken.WellFormedLayout cells] in
theorem wn1_of_mode {P : Par} (h : modeOf P = 3) (h0 : 0 < P.wn) : P.wn = 1 := by
  unfold modeOf at h
  repeat' split at h
  all_goals omega

omit [Kraken.WellFormedLayout cells] in
theorem ends_of_mode0 {P : Par} (h : modeOf P = 0) : ¬ Ends P := by
  unfold modeOf at h
  repeat' split at h
  all_goals first | assumption | omega

omit [Kraken.WellFormedLayout cells] in
theorem r11v_ne {E : Ctx} (h : modeOf E.P ≠ 2) :
    E.r11v = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) := by
  unfold Ctx.r11v; rw [if_neg h]

omit [Kraken.WellFormedLayout cells] in
theorem r13v_ne {E : Ctx} (h2 : modeOf E.P ≠ 2) (h3 : modeOf E.P ≠ 3) :
    E.r13v = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) := by
  unfold Ctx.r13v; rw [if_neg h3, if_neg h2]

omit [Kraken.WellFormedLayout cells] in
/-- A cell that `cell` processes has `bmax ≤ n + 1`. -/
theorem cell_bmax (P : Par) (c1 c2 : Nat) (s s' : St) (h : cell P c1 c2 s = some s') :
    (members P s.lab (c2 + 1 - c1) c1 s.count (P.n + 1) 0).2.2 ≤ P.n + 1 := by
  obtain ⟨⟨cnt, bmin, bmax⟩, hmem⟩ :
    ∃ r, members P s.lab (c2 + 1 - c1) c1 s.count (P.n + 1) 0 = r := ⟨_, rfl⟩
  have h2 := members_two P s.lab (c2 + 1 - c1) c1 s.count (P.n + 1) 0
  rw [hmem] at h2 ⊢
  simp only at h2 ⊢
  simp only [cell, hmem] at h
  split at h
  · omega
  · split at h
    · cases h
    · omega

/-- The no-split path from `.Lsame0` (instruction 29): `count[cell1] = next`, `prev = cell1`,
    `longcode = MASH(longcode, bmin + cell1)`, to the cell-loop head with `n` and `posp` loaded. -/
theorem same_path {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {c pv : Nat} {d : MachineData}
    (O : Outer E st c pv d) (hwf : Wf E.P st) (cell2 : Nat) (hc2 : cell2 < E.P.n) (hcc : c < cell2)
    (next : Int) (hn1 : (c : Int) < next) (hn2 : next < 2 ^ 31) (X : BitVec 64)
    (hX : BitVec.ofNat 64 next.toNat = X) (hXs : X.setWidth 32 = BitVec.ofInt 32 next)
    (cnt : Nat → Int) (bmin : Nat) (hbmin : bmin ≤ E.P.n + 1)
    (st3 : St) (pv3 : Nat)
    (ha : st3 = { st with count := upd cnt c next, longcode := mash st.longcode (bmin + c) } ∧ pv3 = c)
    (Q : MachineState → Prop) (cont : ∀ d', Outer E st3 next.toNat pv3 d' → Loaded E d' → At 39 d' Q)
    (d6 : MachineData) (hfix : fixRegs d6.regs = fixRegs d.regs) (hrdi : d6.regs.rdi.toBitVec = E.A)
    (hrcx : d6.regs.rcx.toBitVec = BitVec.ofNat 64 E.P.n) (hrsi : d6.regs.rsi.toBitVec = E.posp)
    (hrbp : d6.regs.rbp.toBitVec = BitVec.ofNat 64 bmin) (hr15 : d6.regs.r15 = d.regs.r15)
    (hz : d6.zmms = { d.zmms with zmm14 := vx X, zmm7 := vx (BitVec.ofNat 64 c) }) (hdf : d6.df = d.df)
    (himg : E.Img { st with count := cnt } d6.dmem) : At 29 d6 Q := by
  have hn := h.n_lt
  obtain ⟨h1, h2⟩ := ha
  subst h1
  subst pv3
  have hc : c < E.P.n := by omega
  have hcode := hwf.code
  simp only [fixRegs, Prod.mk.injEq] at hfix
  obtain ⟨e10, ebx, e12, e13, e11, e14, esp⟩ := hfix
  have hl : Mem.loadInt d6.dmem (E.count + BitVec.ofNat 64 (4 * c)) 4 = some (cnt c % 2 ^ 32) :=
    h.load_int himg 3 (by simp [Ctx.regions]) cnt rfl c (by simp [Ctx.regions]; omega)
  refine At.seq (blk_same0a d6 E.count X c (by rw [ebx]; exact O.rbx) (by rw [hz]) (by rw [hz])
    (by rw [hl]; rfl)) ?_
  intro d8 hr8 hz8 hm8 hdf8
  have himg8 : E.Img { st with count := upd cnt c next, longcode := mash st.longcode (bmin + c) } d8.dmem := by
    rw [hm8, hXs]
    exact h.store_int himg 3 (by simp [Ctx.regions]) cnt rfl c (by simp [Ctx.regions]; omega) next _ rfl
  refine At.seq (blk_mash2 d8 c bmin st.longcode (by omega) (by omega) (by rw [hr8])
    (by rw [hr8]; exact hrbp) (by rw [hr8, hr15]; exact O.r15)) ?_
  intro d9 hr9 hz9 hm9 hdf9
  refine cont d9 (O.next _ _ _ d9 ?_ (by rw [hr9, hr8]; exact hrdi)
    (by simp only [hz9, hz8, hz, fixZ]) (by rw [hr9, hr8, ← hX]) (by rw [hr9])
    (by rw [hz9, hz8]) (by rw [hdf9, hdf8, hdf]) (by rw [hm9]; exact himg8))
    ⟨by rw [hr9, hr8]; exact hrcx, by rw [hr9, hr8]; exact hrsi⟩
  simp only [hr9, hr8, fixRegs, e10, ebx, e12, e13, e11, e14, esp]

/-- Instructions 53-472: a nontrivial cell `[c, cell2]`, `next` in `rax` and `cell2` in `r9`; to the
    cell-loop head (directly from `.Lsame0`, or through `.Lreload` after the split path). -/
theorem step_cell {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {c pv : Nat} {d : MachineData}
    (O : Outer E st c pv d) (hsym : Sym E.P) (L : Loaded E d) (hwf : Wf E.P st) (cell2 : Nat) (hcc : c < cell2)
    (hc2 : cell2 < E.P.n) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2) (st2 : St)
    (hcell : cell E.P c cell2 st = some st2) (next : Int) (hn1 : (c : Int) < next) (hn2 : next < 2 ^ 31)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 next.toNat) (st3 : St) (pv3 : Nat)
    (ha : after E.P c cell2 next st st2 = some (st3, pv3)) (Q : MachineState → Prop)
    (cont : ∀ d', Outer E st3 next.toNat pv3 d' → Loaded E d' → At 39 d' Q) : At 53 d Q := by
  have hn := h.n_lt
  have := h.n_le
  have := h.m_lt
  have hc : c < E.P.n := by omega
  have hb : c + 1 ≤ cell2 ∧ cell2 < E.P.n := ⟨hcc, hc2⟩
  have e8 : d.regs.r8 = .ofBitVec (BitVec.ofNat 64 c) := uint64_ext (by rw [UInt64.toBitVec_ofBitVec]; exact O.r8)
  have e9 : d.regs.r9 = .ofBitVec (BitVec.ofNat 64 cell2) := uint64_ext (by rw [UInt64.toBitVec_ofBitVec]; exact hr9)
  have hz6 : d.zmms.zmm6 = vx E.A := congrArg (fun p => p.2.2.2.2.2.2.1) O.z
  have hz15 : d.zmms.zmm15 = vx (BitVec.ofNat 64 (modeOf E.P)) := congrArg (fun p => p.2.2.2.2.2.2.2) O.z
  generalize hX : BitVec.ofNat 64 next.toNat = X at hrax
  have hXs : X.setWidth 32 = BitVec.ofInt 32 next := by
    rw [← hX, setWidth_ofNat _ (by omega), ← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)]
  obtain ⟨⟨cnt, bmin, bmax⟩, hmem⟩ :
    ∃ r, members E.P st.lab (cell2 + 1 - c) c st.count (E.P.n + 1) 0 = r := ⟨_, rfl⟩
  have hml := members_le E.P st.lab (cell2 + 1 - c) c st.count (E.P.n + 1) 0 (Nat.zero_le _)
  have hmax := cell_bmax E.P c cell2 st st2 hcell
  have hm2 := members_two E.P st.lab (cell2 + 1 - c) c st.count (E.P.n + 1) 0
  rw [hmem] at hml hmax hm2
  simp only at hml hmax hm2
  have hwn : 64 * E.P.wn < 2 ^ 31 := by have := h.window; have := h.m_lt; omega
  have hsplits : splits E.P c cell2 st = (bmin != bmax) := by simp only [splits, hmem]
  have hcc' := cell_count E.P c cell2 st st2 hcell
  rw [hmem] at hcc'
  simp only at hcc'
  refine At.seq (blk_cell d) ?_
  intro d4 hr4 hz4 hm4 hdf4
  refine At.seq (blk_pick d4 (modeOf E.P) (modeOf_lt _) (by rw [hz4]; exact hz15)) ?_
  intro d5 hr5 hz5 hm5 hdf5
  -- the base record of the count loops
  have hr1 : d5.regs = { { d.regs with r9 := .ofBitVec (BitVec.ofNat 64 cell2) } with
      rdx := d.regs.rdx, rcx := d.regs.rcx, rax := .ofBitVec (BitVec.ofNat 64 (modeOf E.P)), rdi := d.regs.rdi,
      rbp := d.regs.rbp, rsi := d.regs.rsi, r8 := .ofBitVec (BitVec.ofNat 64 c) } := by
    rw [hr5, hr4, ← e8, ← e9]
  have hzw : d5.zmms = { d.zmms with zmm14 := vx d.regs.rax.toBitVec, zmm7 := vx (BitVec.ofNat 64 c) } := by
    rw [hz5, hz4, hr4, e8]
  have hdfw : d5.df = d.df := by rw [hdf5, hdf4]
  have himgw : E.Img { st with count := st.count } d5.dmem := by rw [hm5, hm4]; exact O.img
  have hr11 := O.r11
  have hr13 := O.r13
  -- the no-split path, from `.Lsame0`
  have same : ∀ (d6 : MachineData), fixRegs d6.regs = fixRegs d.regs → d6.regs.rdi.toBitVec = E.A →
      d6.regs.rcx.toBitVec = BitVec.ofNat 64 E.P.n → d6.regs.rsi.toBitVec = E.posp →
      d6.regs.rbp.toBitVec = BitVec.ofNat 64 bmin → d6.regs.r15 = d.regs.r15 →
      d6.zmms = { d.zmms with zmm14 := vx d.regs.rax.toBitVec, zmm7 := vx (BitVec.ofNat 64 c) } →
      d6.df = d.df → E.Img { st with count := cnt } d6.dmem → bmin = bmax → At 29 d6 Q := by
    intro d6 hfix hrdi hrcx hrsi hrbp hr15 hz hdf himg heq
    have hcell' : cell E.P c cell2 st = some { st with count := cnt, longcode := mash st.longcode (bmin + c) } := by
      simp only [cell, hmem]; rw [if_pos heq]
    rw [hcell'] at hcell
    cases hcell
    have hafter : after E.P c cell2 next st { st with count := cnt, longcode := mash st.longcode (bmin + c) } =
        some ({ st with count := upd cnt c next, longcode := mash st.longcode (bmin + c) }, c) := by
      unfold after; rw [hsplits, heq]; simp
    rw [hafter, Option.some.injEq, Prod.mk.injEq] at ha
    exact same_path h O hwf cell2 hc2 hcc next hn1 hn2 X hX hXs cnt bmin (by omega) st3 pv3
      ⟨ha.1.symm, ha.2.symm⟩ Q cont d6 hfix hrdi hrcx hrsi hrbp hr15 (by rw [hz, hrax]) hdf himg
  -- the split path, from `.Lsplit0`
  have split : ∀ (d6 : MachineData) (b1 b2 b3 b4 : UInt64),
      d6.regs = { { d.regs with r9 := .ofBitVec (BitVec.ofNat 64 cell2) } with
        rdx := b1, rcx := b2, rax := b3, rdi := b4, rbp := .ofBitVec (BitVec.ofNat 64 bmin),
        rsi := .ofBitVec (BitVec.ofNat 64 bmax), r8 := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      d6.zmms = { d.zmms with zmm14 := vx d.regs.rax.toBitVec, zmm7 := vx (BitVec.ofNat 64 c) } →
      d6.df = d.df → E.Img { st with count := cnt } d6.dmem → bmin ≠ bmax → At 321 d6 Q := by
    intro d6 b1 b2 b3 b4 hr6 hz6' hdf6 himg6 heq
    refine At.seq (blk_lsplit0 d6 E.A c (by rw [hz6']; exact hz6) (by rw [hz6'])) ?_
    intro d7 hr7 hz7 hm7 hdf7
    refine cell_split h st st2 c cell2 bmin bmax cnt (by omega) hb.2 hwf hmem heq hcell d7 Q
      (by rw [hr7]) (by rw [hr7]) (by rw [hr7, hr6]) (by rw [hr7, hr6]) (by rw [hr7, hr6] <;> rfl)
      (by rw [hr7, hr6]; exact O.r10) (by rw [hr7, hr6]; exact O.rbx) (by rw [hr7, hr6]; exact O.r15)
      (by rw [hm7]; exact himg6) ?_
    intro d' a b c' e f g i j hr' hz' hdf' himg'
    have hwf2 := cell_wf E.P st st2 c cell2 (by omega) hb.2 h.level hwf hcell
    have h80 : Mem.loadInt d'.dmem (E.A + 80#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
      rw [toNat_ofNat32 _ (by omega)]; exact (h.load_struct himg' 80 4 (by omega)).trans h.f_n
    have hl' : Mem.loadInt d'.dmem (E.count + BitVec.ofNat 64 (4 * c)) 4 = some (st2.count c % 2 ^ 32) :=
      h.load_int himg' 3 (by simp [Ctx.regions]) st2.count rfl c (by simp [Ctx.regions]; omega)
    refine At.seq (blk_fixed d' E.A E.bucket E.count X E.P.n c hn
      (by rw [hr', hr7]) (by rw [hr']) (by rw [hr', hr7, hr6]; exact O.rbx) (by rw [hr', hr7])
      (by rw [hz', hz7, hz6', ← hrax]) h80 (by rw [hl']; rfl)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have himg1 : E.Img { st2 with count := upd st2.count c next } d1.dmem := by
      rw [hm1, hXs]
      exact h.store_int himg' 3 (by simp [Ctx.regions]) st2.count rfl c (by simp [Ctx.regions]; omega) next _ rfl
    have hsp : splits E.P c cell2 st = true := by rw [hsplits]; simpa using heq
    unfold after at ha
    rw [if_pos hsp] at ha
    split at ha
    · cases ha
    rename_i res hres
    rw [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    refine loop_relink h { st2 with count := upd st2.count c next }
      { d'.regs with rsi := .ofBitVec E.posp, rax := .ofBitVec X }
      d1.zmms d1.df Q c cell2 X next hb.2 hc hXs rfl rfl
      (by rw [hr', hr7, hr6]) (by rw [hr', hr7]) (by rw [hr', hr7, hr6]; exact O.rbx) res ?_
      (cell2 + 1 - c) c c (upd st2.count c next) d1 d'.regs.rcx (by omega) (by omega) hc hres
      (by rw [hr1]; rfl) rfl rfl himg1
    intro d2 y w hr2 hz2 hdf2 himg2
    refine At.seq (blk_cdone d2 d.regs.r11.toBitVec d.regs.r12.toBitVec d.regs.r13.toBitVec d.regs.r14.toBitVec
      (by rw [hz2, hz1, hz', hr7, hr6]) (by rw [hz2, hz1, hz', hr7, hr6]) (by rw [hz2, hz1, hz', hr7, hr6])
      (by rw [hz2, hz1, hz', hr7, hr6])) ?_
    intro d3 hr3' hz3' hm3' hdf3'
    refine reload h (O.next { st2 with count := res.1 } next.toNat res.2 d3 (by simp only [hr3', hr2, hr', hr7, hr6, fixRegs])
      (by rw [hr3', hr2, hr', hr7] <;> rfl)
      (by simp only [hz3', hz2, hz1, hz', hz7, hz6', fixZ]) (by rw [hr3', hr2, hX] <;> rfl)
      (by rw [hr3', hr2, hr'] <;> rfl) (by rw [hz3', hr2] <;> rfl)
      (by rw [hdf3', hdf2, hdf1, hdf', hdf7, hdf6]) (by rw [hm3']; exact Ctx.img_congr rfl himg2)) Q ?_
    intro d4 O4 L4
    exact cont d4 O4 L4
  by_cases h0 : modeOf E.P = 3
  · rw [if_pos h0]
    rw [r11v_ne (by omega)] at hr11
    unfold Ctx.r13v at hr13
    rw [if_pos h0] at hr13
    have hw1 : E.P.wn = 1 := wn1_of_mode h0 h.wn_pos
    refine loop_one h st cell2 { d.regs with r9 := .ofBitVec (BitVec.ofNat 64 cell2) }
      { d.zmms with zmm14 := vx d.regs.rax.toBitVec, zmm7 := vx (BitVec.ofNat 64 c) } d.df Q O.r10 O.r12
      O.rbx rfl hb.2 hwf.lab hw1 hr11 hr13 c (cnt, bmin, bmax) d.regs.rsi ?_ ?_ st.count d5 _ _ _ hcc hmem hmax
      hr1 hzw hdfw himgw
    · intro d6 b1 b2 b3 b4 hK heq hr6 hz6' hdf6 himg6
      obtain ⟨e2, e4⟩ := hK
      exact same d6 (by rw [hr6]; try rfl) (by rw [hr6, e4]; exact O.rdi) (by rw [hr6, e2]; exact L.rcx)
        (by rw [hr6]; exact L.rsi) (by rw [hr6]) (by rw [hr6]) hz6' hdf6 himg6 heq
    · intro hne d6 b1 b2 b3 b4 _ hr6 hz6' hdf6 himg6
      exact split d6 b1 b2 b3 b4 hr6 hz6' hdf6 himg6 hne
  rw [if_neg h0]
  by_cases h2 : modeOf E.P = 2
  · rw [if_pos h2]
    unfold Ctx.r11v at hr11
    rw [if_pos h2] at hr11
    unfold Ctx.r13v at hr13
    rw [if_neg h0, if_pos h2] at hr13
    refine loop_pair h st cell2 { d.regs with r9 := .ofBitVec (BitVec.ofNat 64 cell2) }
      { d.zmms with zmm14 := vx d.regs.rax.toBitVec, zmm7 := vx (BitVec.ofNat 64 c) } d.df Q O.r10
      O.rbx rfl hb.2 hwf.lab (pair_of_mode h2) hsym hr11 hr13 c (cnt, bmin, bmax) d.regs.rsi ?_ ?_ st.count d5
      _ _ _ _ hcc hmem hmax hr1 hzw hdfw himgw
    · intro d6 b1 b2 b3 b4 hK heq hr6 hz6' hdf6 himg6
      have hrdi : d6.regs.rdi.toBitVec = E.A := by rw [hr6, hK]; exact O.rdi
      refine At.seq (blk_same d6 E.A E.P.n hn hrdi
        (by rw [toNat_ofNat32 _ (by omega)]; exact (h.load_struct himg6 80 4 (by omega)).trans h.f_n)) ?_
      intro d7 hr7 hz7 hm7 hdf7
      exact same d7 (by rw [hr7, hr6]; try rfl) (by rw [hr7]; exact hrdi) (by rw [hr7])
        (by rw [hr7, hr6]; exact L.rsi) (by rw [hr7, hr6]) (by rw [hr7, hr6]) (by rw [hz7, hz6'])
        (by rw [hdf7, hdf6]) (by rw [hm7]; exact himg6) heq
    · intro hne d6 b1 b2 b3 b4 _ hr6 hz6' hdf6 himg6
      exact split d6 b1 b2 b3 b4 hr6 hz6' hdf6 himg6 hne
  rw [if_neg h2]
  by_cases h1 : modeOf E.P = 1
  · rw [if_pos h1]
    rw [r11v_ne (by omega)] at hr11
    rw [r13v_ne (by omega) (by omega)] at hr13
    refine loop_fast h st cell2 { d.regs with r9 := .ofBitVec (BitVec.ofNat 64 cell2) }
      { d.zmms with zmm14 := vx d.regs.rax.toBitVec, zmm7 := vx (BitVec.ofNat 64 c) } d.df Q O.r10 O.r12 hr11
      hr13 O.r14 O.rbx rfl hb.2 hwf.lab (ends_of_mode h1) c (cnt, bmin, bmax) d.regs.rsi ?_ ?_ st.count d5
      _ _ _ _ hcc hmem hmax hr1 hzw hdfw himgw
    · intro d6 b1 b2 b3 b4 hK heq hr6 hz6' hdf6 himg6
      have hrdi : d6.regs.rdi.toBitVec = E.A := by rw [hr6, hK]; exact O.rdi
      refine At.seq (blk_same d6 E.A E.P.n hn hrdi
        (by rw [toNat_ofNat32 _ (by omega)]; exact (h.load_struct himg6 80 4 (by omega)).trans h.f_n)) ?_
      intro d7 hr7 hz7 hm7 hdf7
      exact same d7 (by rw [hr7, hr6]; try rfl) (by rw [hr7]; exact hrdi) (by rw [hr7])
        (by rw [hr7, hr6]; exact L.rsi) (by rw [hr7, hr6]) (by rw [hr7, hr6]) (by rw [hz7, hz6'])
        (by rw [hdf7, hdf6]) (by rw [hm7]; exact himg6) heq
    · intro hne d6 b1 b2 b3 b4 _ hr6 hz6' hdf6 himg6
      exact split d6 b1 b2 b3 b4 hr6 hz6' hdf6 himg6 hne
  rw [if_neg h1]
  have h0' : modeOf E.P = 0 := by have := modeOf_lt E.P; omega
  rw [r11v_ne (by omega)] at hr11
  rw [r13v_ne (by omega) (by omega)] at hr13
  refine loop_member h st cell2 { d.regs with r9 := .ofBitVec (BitVec.ofNat 64 cell2) }
    { d.zmms with zmm14 := vx d.regs.rax.toBitVec, zmm7 := vx (BitVec.ofNat 64 c) } d.df Q O.r10 O.r12 hr11
    hr13 O.r14 O.rbx rfl hb.2 hwf.lab c (cnt, bmin, bmax) d.regs.rsi ?_ ?_ st.count d5 _ _ _ _ _ hcc hmem hmax
    hr1 hzw hdfw himgw
  · intro d6 b1 b2 b3 b4 _ heq hr6 hz6' hdf6 himg6
    have hsix : d6.zmms.zmm6 = vx E.A := by rw [hz6']; exact hz6
    refine At.seq (blk_sameR d6 E.A E.bucket E.P.n hn hsix
      (by rw [toNat_ofNat32 _ (by omega)]; exact (h.load_struct himg6 80 4 (by omega)).trans h.f_n)
      ((h.load_struct himg6 56 8 (by omega)).trans h.p_bucket)) ?_
    intro d7 hr7 hz7 hm7 hdf7
    exact same d7 (by rw [hr7, hr6]; try rfl) (by rw [hr7]) (by rw [hr7]) (by rw [hr7]; try rfl)
      (by rw [hr7, hr6]) (by rw [hr7, hr6]) (by rw [hz7, hz6']) (by rw [hdf7, hdf6]) (by rw [hm7]; exact himg6) heq
  · intro hne d6 b1 b2 b3 b4 _ hr6 hz6' hdf6 himg6
    exact split d6 b1 b2 b3 b4 hr6 hz6' hdf6 himg6 hne

/-- The cell loop, from its head `.Louter` at instruction 39, with at most `k` listed cells left. -/
theorem outer {E : Ctx} {lc : Nat} (h : E.Ok lc) (hsym : Sym E.P) (st' : St) (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    ∀ (k c pv : Nat) (st : St) (d : MachineData), Outer E st c pv d → Loaded E d → Wf E.P st →
      CntOk E.P st → pv < E.P.n → c < 2 ^ 31 →
      RefineCells.cells E.P k c pv st = some st' → At 39 d (Final E ra st') := by
  have hn := h.n_lt
  have hlv := toInt_ofInt32 E.P.level h.level.1 h.level.2
  intro k
  induction k with
  | zero =>
    intro c pv st d O L _ _ _ hc hcells
    simp only [RefineCells.cells] at hcells
    split at hcells
    · cases hcells
    · cases hcells
      exact finish h O L (by omega) hc ra hret
  | succ k ih =>
    intro c pv st d O L hwf hcnt hpv hc31 hcells
    by_cases hcn : c < E.P.n
    · rw [RefineCells.cells, if_pos hcn] at hcells
      simp only at hcells
      split at hcells
      · cases hcells
      rename_i hnext
      split at hcells
      · cases hcells
      rename_i hpb
      simp only [Decidable.not_not] at hpb
      obtain ⟨cell2, hc2e⟩ : ∃ cell2 : Nat, st.posp c = cell2 := ⟨(st.posp c).toNat, by omega⟩
      have hcb : c ≤ cell2 ∧ cell2 < E.P.n := by omega
      rw [hc2e, Int.toNat_natCast] at hcells
      have hnb := hcnt c hcn
      have hn1 : (c : Int) < st.count c := by omega
      have hX : BitVec.signExtend 64 (BitVec.ofInt 32 (st.count c)) = BitVec.ofNat 64 (st.count c).toNat := by
        rw [← sext_ofInt _ (by omega), Int.toNat_of_nonneg (by omega)]
      refine At.seq (blk_test d E.P.n c hn hc31 L.rcx O.r8) ?_
      intro d1 hr1 hz1 hm1 hdf1
      rw [if_neg (by omega)]
      refine At.seq (blk_posp d1 E.count E.posp c (BitVec.ofInt 32 (st.posp c)) (BitVec.ofInt 32 (st.count c))
        (by rw [hr1]; exact O.rbx) (by rw [hr1]; exact L.rsi) (by rw [hr1]; exact O.r8)
        (by rw [hm1, toNat_ofInt32]
            exact h.load_int O.img 3 (by simp [Ctx.regions]) st.count rfl c (by simp [Ctx.regions]; omega))
        (by rw [hm1]; exact load_posp h O.img c hcn)) ?_
      intro d2 hr2 hz2 hm2 hdf2
      rw [sext_posp _ cell2 hc2e (by omega)] at hr2 ⊢
      have O2 : Outer E st c pv d2 := O.next st c pv d2 (by rw [hr2, hr1]; rfl) (by rw [hr2, hr1]; exact O.rdi)
        (by rw [hz2, hz1]) (by rw [hr2, hr1]; exact O.r8) (by rw [hr2, hr1]; exact O.r15)
        (by rw [hz2, hz1]; exact O.z13) (by rw [hdf2, hdf1]) (by rw [hm2, hm1]; exact O.img)
      have L2 : Loaded E d2 := ⟨by rw [hr2, hr1]; exact L.rcx, by rw [hr2, hr1]; exact L.rsi⟩
      have h2ax : d2.regs.rax.toBitVec = BitVec.ofNat 64 (st.count c).toNat := by rw [hr2]; exact hX
      by_cases hce : c = cell2
      · rw [if_pos (by rw [hce])]
        rw [if_pos hce] at hcells
        refine At.seq (blk_stest d2 c (by omega) O2.r8) ?_
        intro d3 hr3 hz3 hm3 hdf3
        have O3 := O2.same (d2 := d3) hr3 hz3 hm3 hdf3
        have L3 := L2.same (d2 := d3) hr3
        -- `cell1 = next`, back to the loop head
        have head : ∀ (st3 : St) (d4 : MachineData), Outer E st3 c pv d4 → Loaded E d4 → CntOk E.P st3 →
            Wf E.P st3 → d4.regs.rax.toBitVec = BitVec.ofNat 64 (st.count c).toNat →
            RefineCells.cells E.P k (st.count c).toNat pv st3 = some st' → At 50 d4 (Final E ra st') := by
          intro st3 d4 O4 L4 hc4 hw4 hax hcl
          refine At.seq (blk_head d4) ?_
          intro d5 hr5 hz5 hm5 hdf5
          exact ih _ _ _ d5 (O4.next st3 _ pv d5 (by rw [hr5]; rfl) (by rw [hr5]; exact O4.rdi) (by rw [hz5])
              (by rw [hr5]; exact hax) (by rw [hr5]; exact O4.r15) (by rw [hz5]; exact O4.z13) hdf5
              (by rw [hm5]; exact O4.img))
            ⟨by rw [hr5]; exact L4.rcx, by rw [hr5]; exact L4.rsi⟩ hw4 hc4 hpv
            (by omega) hcl
        by_cases h0 : c = 0
        · rw [if_pos h0]
          rw [if_pos h0] at hcells
          exact head st d3 O3 L3 hcnt hwf (by rw [hr3]; exact h2ax) hcells
        · rw [if_neg h0]
          rw [if_neg h0] at hcells
          have hl3 : Mem.loadInt d3.dmem (E.count + BitVec.ofNat 64 (4 * pv)) 4 = some (st.count pv % 2 ^ 32) :=
            h.load_int O3.img 3 (by simp [Ctx.regions]) st.count rfl pv (by simp [Ctx.regions]; omega)
          refine At.seq (blk_unlink d3 E.count pv (BitVec.ofInt 32 (st.count c)) O3.rbx O3.z13
            (by rw [hr3, hr2]) (by rw [hl3]; rfl)) ?_
          intro d4 hr4 hz4 hm4 hdf4
          have himg4 : E.Img { st with count := upd st.count pv (st.count c) } d4.dmem := by
            rw [hm4]
            exact h.store_int O3.img 3 (by simp [Ctx.regions]) st.count rfl pv (by simp [Ctx.regions]; omega)
              (st.count c) _ rfl
          exact head _ d4 (O3.next _ c pv d4 (by rw [hr4]; rfl) (by rw [hr4]; exact O3.rdi) (by rw [hz4])
              (by rw [hr4]; exact O3.r8) (by rw [hr4]; exact O3.r15) (by rw [hz4]; exact O3.z13) hdf4 himg4)
            ⟨by rw [hr4]; exact L3.rcx, by rw [hr4]; exact L3.rsi⟩
            (cntOk_upd hcnt pv (st.count c) hnb.1 hnb.2 _ rfl) (wf_count hwf _) (by rw [hr4, hr3]; exact h2ax)
            hcells
      · rw [if_neg (fun e => hce ((ofNat_inj64 _ _ (by omega) (by omega)).mp e).symm)]
        rw [if_neg hce] at hcells
        cases hcl : cell E.P c cell2 st with
        | none => rw [hcl] at hcells; simp at hcells
        | some st2 =>
          rw [hcl] at hcells
          simp only at hcells
          have hwf2 := cell_wf E.P st st2 c cell2 (by omega) hcb.2 h.level hwf hcl
          have hwn : 64 * E.P.wn < 2 ^ 31 := by have := h.window; have := h.m_lt; omega
          have hcnt2 := cell_cntOk E.P c cell2 st st2 hwn hcl hcnt
          obtain ⟨st3, pv3, ha, hcells'⟩ : ∃ st3 pv3, after E.P c cell2 (st.count c) st st2 = some (st3, pv3) ∧
              RefineCells.cells E.P k (st.count c).toNat pv3 st3 = some st' := by
            unfold after
            split
            · rename_i hs
              rw [if_pos hs] at hcells
              split at hcells
              · cases hcells
              · rename_i r hr
                rw [show relink E.P st2.posp c cell2 (st.count c) (cell2 + 1 - c) c c (upd st2.count c (st.count c)) =
                  some r from hr]
                exact ⟨_, _, rfl, hcells⟩
            · rename_i hs
              rw [if_neg hs] at hcells
              exact ⟨_, _, rfl, hcells⟩
          obtain ⟨hcA, hpA⟩ := after_ok E.P c cell2 (st.count c) st st2 hcb.2 (by omega) (by omega) hnb.2 hn
            hcnt2 st3 pv3 ha
          refine step_cell h O2 hsym L2 hwf cell2 (by omega) hcb.2 (by rw [hr2]) st2 hcl (st.count c) hn1 hnb.2 h2ax
            st3 pv3 ha _ ?_
          intro d4 O4 L4
          exact ih _ _ _ d4 O4 L4 (after_wf E.P c cell2 _ st st2 hwf2 st3 pv3 ha) hcA hpA (by omega) hcells'
    · rw [RefineCells.cells, if_neg hcn] at hcells
      cases hcells
      exact finish h O L (by omega) hc31 ra hret

end NautyVerified.Hybrid.CellsAsm
