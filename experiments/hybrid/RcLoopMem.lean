import RcState

/-!
# `refine_core`'s memory in the main loop and at the end

After the save area is written, the routine writes only the model regions (areas 3-11), the
return slot (12) and the inner structs `[A + 216, A + 416)` (`Lay.Inner`): `Lay.Loop`. So in
every memory `m` with `Frame L.Loop (saveMem m0 A ra r) m` the struct's fields, the graph and
the save area read as at entry or as saved (`Lay.Ok.loop_struct`, `Lay.Ok.loop_save`).
`rc_exit` is `rc_end` with its memory hypotheses discharged from such a frame.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (mash)
set_option linter.deprecated false

/-- The inner structs `[A + 216, A + 416)`. -/
def Lay.Inner (L : Lay) (a : BitVec 64) : Prop := Inside (L.A + 216#64) 200 a

/-- What the main loop may write. -/
def Lay.Loop (L : Lay) (a : BitVec 64) : Prop := L.In [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] a ∨ L.Inner a

theorem Lay.inner_at (L : Lay) (o j : Nat) (h1 : 216 ≤ o) (h2 : o + j < 416) :
    L.Inner (L.A + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold Lay.Inner Inside
  rw [show L.A + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (L.A + 216#64) = BitVec.ofNat 64 (o + j - 216) by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega, BitVec.toNat_ofNat]
  omega

theorem Lay.not_inner (L : Lay) (o j : Nat) (h2 : o + j < 216) :
    ¬ L.Inner (L.A + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold Lay.Inner Inside
  rw [show L.A + BitVec.ofNat 64 o + BitVec.ofNat 64 j - (L.A + 216#64) = BitVec.ofNat 64 (o + j + (2 ^ 64 - 216)) by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega, BitVec.toNat_ofNat]
  omega

/-! ## The inner structs' writes -/

theorem frame_in1_inner (L : Lay) (m : DataMem) (G LAB PT NC : BitVec 64) :
    Frame L.Inner m (in1Mem m L.A G LAB PT NC) := by
  unfold in1Mem
  kframe
  all_goals exact fun j hj => L.inner_at _ j (by omega) (by omega)

theorem frame_in2_inner (L : Lay) (m : DataMem) (CNT ACT WS BK WP : BitVec 64) :
    Frame L.Inner m (in2Mem m L.A CNT ACT WS BK WP) := by
  unfold in2Mem
  kframe
  all_goals exact fun j hj => L.inner_at _ j (by omega) (by omega)

theorem frame_in3_inner (L : Lay) (m : DataMem) (lv mm : BitVec 32) (n : Nat) :
    Frame L.Inner m (in3Mem m L.A lv mm n) := by
  unfold in3Mem
  kframe
  all_goals exact fun j hj => L.inner_at _ j (by omega) (by omega)

theorem frame_inner_inner (L : Lay) (m : DataMem) (G LAB PT NC CNT ACT WS BK WP : BitVec 64) (lv mm : BitVec 32)
    (n : Nat) : Frame L.Inner m (innerMem m L.A G LAB PT NC CNT ACT WS BK WP lv mm n) :=
  ((frame_in1_inner L _ _ _ _ _).trans (frame_in2_inner L _ _ _ _ _ _)).trans (frame_in3_inner L _ _ _ _)

theorem frame_triv_inner (L : Lay) (m : DataMem) (x y z : Int) :
    Frame L.Inner m (Mem.storeInt (Mem.storeInt (Mem.storeInt m (L.A + 396#64) 4 x) (L.A + 400#64) 4 y)
      (L.A + 408#64) 8 z) := by
  kframe
  all_goals exact fun j hj => L.inner_at _ j (by omega) (by omega)

theorem frame_cells_inner (L : Lay) (m : DataMem) (a b c d e : Int) :
    Frame L.Inner m (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt m
      (L.A + 300#64) 4 a) (L.A + 304#64) 4 b) (L.A + 308#64) 4 c) (L.A + 312#64) 4 d) (L.A + 320#64) 8 e) := by
  kframe
  all_goals exact fun j hj => L.inner_at _ j (by omega) (by omega)

theorem Frame.inner {L : Lay} {m m' : DataMem} (h : Frame L.Inner m m') : Frame L.Loop m m' :=
  h.mono fun _ ha => .inr ha

theorem Frame.loopIn {L : Lay} {S : List Nat} {m m' : DataMem} (h : Frame (L.In S) m m')
    (hS : ∀ i ∈ S, i ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) : Frame L.Loop m m' :=
  h.mono fun _ ⟨i, hi, hin⟩ => .inl ⟨i, hS i hi, hin⟩

/-! ## The save area -/

theorem save_loads (m : DataMem) (A ra : BitVec 64) (r : Reg64s) :
    Mem.loadInt (saveMem m A ra r) (A + 88#64) 8 = some (ra.toNat : Int) ∧
    Mem.loadInt (saveMem m A ra r) (A + 96#64) 8 = some (r.rbx.toBitVec.toNat : Int) ∧
    Mem.loadInt (saveMem m A ra r) (A + 104#64) 8 = some (r.rbp.toBitVec.toNat : Int) ∧
    Mem.loadInt (saveMem m A ra r) (A + 112#64) 8 = some (r.r12.toBitVec.toNat : Int) ∧
    Mem.loadInt (saveMem m A ra r) (A + 120#64) 8 = some (r.r13.toBitVec.toNat : Int) ∧
    Mem.loadInt (saveMem m A ra r) (A + 128#64) 8 = some (r.r14.toBitVec.toNat : Int) ∧
    Mem.loadInt (saveMem m A ra r) (A + 136#64) 8 = some (r.r15.toBitVec.toNat : Int) := by
  unfold saveMem
  simp (disch := decide) only [load_store_off, load_store_self, and_self]

section
variable {L : Lay} (h : L.Ok)
include h

/-- A load of the struct's fields after a loop frame. -/
theorem Lay.Ok.loop_struct {m m' : DataMem} (hf : Frame L.Loop m m') (o w : Nat) (hw : o + w ≤ 84) :
    Mem.loadInt m' (L.A + BitVec.ofNat 64 o) w = Mem.loadInt m (L.A + BitVec.ofNat 64 o) w :=
  hf.load fun j hj => by
    rintro (hin | hin)
    · exact h.notIn (j := 0) (by decide) (by
        rw [add_ofNat_ofNat]; exact inside_ofNat _ _ _ (by simp; omega) (by simp)) hin
    · exact L.not_inner o j (by omega) hin

/-- A load of the save area after a loop frame. -/
theorem Lay.Ok.loop_save {m m' : DataMem} (hf : Frame L.Loop m m') (o w : Nat) (h1 : 88 ≤ o) (hw : o + w ≤ 216) :
    Mem.loadInt m' (L.A + BitVec.ofNat 64 o) w = Mem.loadInt m (L.A + BitVec.ofNat 64 o) w :=
  hf.load fun j hj => by
    rintro (hin | hin)
    · exact h.notIn (j := 1) (by decide) (by
        have := h.inScr (S := [1]) (by decide) o j h1 (by omega)
        obtain ⟨i, hi, hin⟩ := this
        simp only [List.mem_singleton] at hi; subst hi; exact hin) hin
    · exact L.not_inner o j (by omega) hin

/-- The return slot is not in the scratch. -/
theorem Lay.Ok.slot_out : ∀ j < 8, ¬ Inside (L.A + 88#64) 328 (L.RSP + BitVec.ofNat 64 j) := by
  intro j hj hin
  exact h.sep' (i := 12) (j := 1) (by decide) _ (inside_ofNat _ _ _ (by simpa using hj) (by simp)) hin

end

variable [Kraken.WellFormedLayout rc]

/-- `rc_end` (270 to `ret`) in a memory that is a loop frame of the saved memory. -/
theorem rc_exit (L : Lay) (h : L.Ok) (s : MachineData) (m0 : DataMem) (ra : _root_.Int64) (r : Reg64s)
    (L' c : Nat) (hL : L' < 2 ^ 63) (hc : c < 2 ^ 31)
    (msc : Mapped m0 (L.A + 88#64) 328) (mslot : (Mem.loadInt m0 L.RSP 8).isSome)
    (hf : Frame L.Loop (saveMem m0 L.A ra.toBitVec r) s.dmem)
    (hrsp : s.regs.rsp.toBitVec = L.RSP)
    (hrbx : s.regs.rbx.toBitVec = L.A) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 L')
    (h24 : Mem.loadInt m0 (L.A + 24#64) 8 = some (L.NC.toNat : Int))
    (hnc : Mem.loadInt s.dmem L.NC 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 294 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rax := .ofBitVec (BitVec.ofNat 64 (mash L' c % 32767)),
            rdi := .ofBitVec L.A, rcx := .ofBitVec 0, rbx := r.rbx, rbp := r.rbp,
            r12 := r.r12, r13 := r.r13, r14 := r.r14, r15 := r.r15,
            rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = scratchZero (Mem.storeInt s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec.toInt) L.A ∧
      u.data.df = s.df) := by
  have fS := h.frame_save (S := [1]) (by decide) m0 ra.toBitVec r
  obtain ⟨s88, s96, s104, s112, s120, s128, s136⟩ := save_loads m0 L.A ra.toBitVec r
  have sv := fun o (h1 : 88 ≤ o) (hw : o + 8 ≤ 216) => h.loop_save hf o 8 h1 hw
  have e := rc_end s L.A L.NC r.rbx.toBitVec r.rbp.toBitVec r.r12.toBitVec r.r13.toBitVec r.r14.toBitVec
    r.r15.toBitVec ra L' c hL hc hrbx hrbp
    (by rw [h.loop_struct hf 24 8 (by decide), h.load (j := 0) (by decide) fS (b := L.A) (o := 24) rfl (by simp)]; exact h24) hnc
    (h.scr_load ((msc.frame fS).frame hf) 88 328 (by decide) (by decide))
    (by rw [hrsp]; exact hf.mapped (fS.mapped mslot))
    (by rw [hrsp]; exact h.slot_out)
    (by rw [sv 88 (by decide) (by decide)]; exact s88) (by rw [sv 96 (by decide) (by decide)]; exact s96)
    (by rw [sv 104 (by decide) (by decide)]; exact s104) (by rw [sv 112 (by decide) (by decide)]; exact s112)
    (by rw [sv 120 (by decide) (by decide)]; exact s120) (by rw [sv 128 (by decide) (by decide)]; exact s128)
    (by rw [sv 136 (by decide) (by decide)]; exact s136)
  simpa only [UInt64.ofBitVec_toBitVec] using e

end NautyVerified.Hybrid.RcAsm
