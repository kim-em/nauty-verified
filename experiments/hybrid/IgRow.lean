import IgLoops

/-!
# One row of `isautom_sg_core`

`marks_run` (43/49 to 59: all marks of the row), `tests_run` (59 to 78 or 97: all tests),
`reset_run` (30 to 33: `RESETMARKS1`), `row_run` (20 to 78 or 99: the model's `row`).
-/

namespace NautyVerified.Hybrid.IgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.IsautomSgCore
open NautyVerified.Sparse.RefineSg (upd)

set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

variable [Kraken.WellFormedLayout ig]

theorem SameFix.trans {r r' r'' : Reg64s} (h : SameFix r' r) (h' : SameFix r'' r') : SameFix r'' r := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h'
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9⟩

theorem marks_run {E : Ctx} (h : E.Ok) (v0 : Int) (val : Int) (Q : MachineState → Prop)
    (c q : Nat) (mk : Nat → Nat) (d : MachineData) (hE : EdgesOk E q c) (hc1 : 1 ≤ c) (hc : c < 2 ^ 31)
    (hdx : d.regs.rdx.toBitVec = E.e + BitVec.ofNat 64 (4 * q)) (h11 : d.regs.r11.toBitVec = E.p)
    (hbx : d.regs.rbx.toBitVec = E.M) (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (h13 : d.regs.r13.toBitVec = (BitVec.ofInt 32 val).setWidth 64)
    (hI : E.Img ⟨mk, v0⟩ d.dmem) (hM : MarksOk E mk)
    (hK : ∀ d', SameFix d'.regs d.regs → d'.regs.r13 = d.regs.r13 → d'.regs.rsi = d.regs.rsi →
        d'.regs.r14 = d.regs.r14 → d'.zmms = d.zmms → d'.df = d.df →
        E.Img ⟨markLoop E.P (lo val) c q mk, v0⟩ d'.dmem →
        MarksOk E (markLoop E.P (lo val) c q mk) → At 59 d' Q) :
    At (if c % 2 = 0 then 49 else 43) d Q := by
  have hn := h.n_lt
  have hnm := h.dom.n_le
  by_cases hp : c % 2 = 0
  · rw [if_pos hp]
    obtain ⟨k, rfl⟩ : ∃ k, c = 2 * (k + 1) := ⟨c / 2 - 1, by omega⟩
    exact mark_pairs h v0 val Q k q mk d hE hc hdx h11 hbx hcx h13 hI hM hK
  rw [if_neg hp]
  obtain ⟨hq0, he0, he0'⟩ := hE 0 (by omega)
  simp only [Nat.add_zero] at hq0 he0 he0'
  have hp0 := h.dom.p _ (show (E.P.e q).toNat < E.P.n by omega)
  refine At.seq (blk_m1 d (E.e + BitVec.ofNat 64 (4 * q)) E.p E.M (BitVec.ofInt 16 val) (E.P.e q).toNat
    (E.P.p (E.P.e q).toNat).toNat c (by omega) (by omega) hc1 hc hdx h11 hbx hcx (by rw [h13, lo16])
    (h.load_en hI q ⟨hq0, he0, he0'⟩) (h.load_pn hI _ (by omega)) (h.mapped_mark hI _ (by omega))) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hI1 := h.store_mark hI (E.P.p (E.P.e q).toNat).toNat (by omega) val
  rw [← hm1] at hI1
  have hs1 : SameFix d1.regs d.regs := by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e1 : markLoop E.P (lo val) c q mk =
      markLoop E.P (lo val) (c - 1) (q + 1) (upd mk (E.P.p (E.P.e q).toNat).toNat (lo val)) := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rfl
  rw [e1] at hK
  by_cases h0 : c - 1 = 0
  · rw [if_pos h0]
    refine hK d1 hs1 (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) hz1 hdf1 ?_ ?_
    · rw [h0]; exact hI1
    · rw [h0]; exact hM.set _ _
  rw [if_neg h0]
  obtain ⟨k, hk⟩ : ∃ k, c - 1 = 2 * (k + 1) := ⟨(c - 1) / 2 - 1, by omega⟩
  rw [hk] at hK
  refine mark_pairs h v0 val Q k (q + 1) _ d1 ?_ (by omega) (by rw [hr1]; exact addr4 _ _)
    (by rw [hs1.2.2.2.1]; exact h11) (by rw [hs1.2.2.2.2.1]; exact hbx) (by rw [hr1, hk]) (by rw [hr1]; exact h13)
    hI1 (hM.set _ _) ?_
  · have hE1 : EdgesOk E q (2 * (k + 1) + 1) := by rw [← hk, Nat.sub_add_cancel hc1]; exact hE
    exact hE1.tail
  intro d2 hs2 h132 hsi2 h142 hz2 hdf2 hI2 hM2
  exact hK d2 (hs1.trans hs2) (by rw [h132, hr1]) (by rw [hsi2, hr1]) (by rw [h142, hr1]) (by rw [hz2, hz1])
    (by rw [hdf2, hdf1]) hI2 hM2

theorem tests_run {E : Ctx} (h : E.Ok) (v0 : Int) (val : Int) (Q : MachineState → Prop) (mk : Nat → Nat)
    (c q : Nat) (d : MachineData) (hE : EdgesOk E q c) (hc1 : 1 ≤ c) (hc : c < 2 ^ 31)
    (hsi : d.regs.rsi.toBitVec = E.e + BitVec.ofNat 64 (4 * q)) (hbx : d.regs.rbx.toBitVec = E.M)
    (h14 : d.regs.r14.toBitVec = BitVec.ofNat 64 c)
    (h13 : d.regs.r13.toBitVec = (BitVec.ofInt 32 val).setWidth 64)
    (hI : E.Img ⟨mk, v0⟩ d.dmem) (hM : MarksOk E mk)
    (hK : ∀ d', Keep d d' → At (if check E.P (lo val) mk c q then 78 else 97) d' Q) :
    At 59 d Q := by
  have hn := h.n_lt
  have hnm := h.dom.n_le
  refine At.seq (blk_tpar d c hc h14) ?_
  intro d0 hr0 hz0 hm0 hdf0
  have k0 : Keep d d0 := ⟨by rw [hr0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [hr0], hz0, hdf0, hm0⟩
  have hsi0 : d0.regs.rsi.toBitVec = E.e + BitVec.ofNat 64 (4 * q) := by rw [hr0]; exact hsi
  have h140 : d0.regs.r14.toBitVec = BitVec.ofNat 64 c := by rw [hr0]; exact h14
  have hbx0 : d0.regs.rbx.toBitVec = E.M := by rw [hr0]; exact hbx
  have h130 : d0.regs.r13.toBitVec = (BitVec.ofInt 32 val).setWidth 64 := by rw [hr0]; exact h13
  have hI0 : E.Img ⟨mk, v0⟩ d0.dmem := by rw [hm0]; exact hI
  by_cases hp : c % 2 = 0
  · rw [if_pos hp]
    obtain ⟨k, rfl⟩ : ∃ k, c = 2 * (k + 1) := ⟨c / 2 - 1, by omega⟩
    exact test_pairs h v0 val Q mk k q d0 hE hc hsi0 hbx0 h140 h130 hI0 hM fun d' k' => hK d' (k0.trans k')
  rw [if_neg hp]
  obtain ⟨hq0, he0, he0'⟩ := hE 0 (by omega)
  simp only [Nat.add_zero] at hq0 he0 he0'
  have hm0' := hM (E.P.e q).toNat (by omega)
  refine At.seq (blk_t1 d0 (E.e + BitVec.ofNat 64 (4 * q)) E.M (BitVec.ofInt 16 val)
    (BitVec.ofNat 16 (mk (E.P.e q).toNat)) (E.P.e q).toNat (by omega) hsi0 hbx0 (by rw [h130, lo16])
    (h.load_en hI0 q ⟨hq0, he0, he0'⟩) (h.load_mk hI0 hM _ (by omega))) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have k1 : Keep d d1 := k0.trans ⟨by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [hr1],
    hz1, hdf1, hm1⟩
  have ec : check E.P (lo val) mk c q =
      (mk (E.P.e q).toNat == lo val && check E.P (lo val) mk (c - 1) (q + 1)) := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rfl
  rw [ec] at hK
  by_cases e0 : mk (E.P.e q).toNat = lo val
  rotate_left
  · rw [if_neg (fun e => e0 ((eq16 _ _ hm0').mp e))]
    have := hK d1 k1
    rwa [if_neg (by simp [e0])] at this
  rw [if_pos ((eq16 _ _ hm0').mpr e0)]
  simp only [e0, beq_self_eq_true, Bool.true_and] at hK
  refine At.seq (blk_t1b d1 (E.e + BitVec.ofNat 64 (4 * q)) c hc1 hc (by rw [hr1]; exact hsi0)
    (by rw [hr1]; exact h140)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have k2 : Keep d d2 := k1.trans ⟨by rw [hr2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [hr2],
    hz2, hdf2, hm2⟩
  by_cases h0 : c - 1 = 0
  · rw [if_pos h0]
    have := hK d2 k2
    rwa [h0, show check E.P (lo val) mk 0 (q + 1) = true from rfl, if_pos rfl] at this
  rw [if_neg h0]
  obtain ⟨k, hk⟩ : ∃ k, c - 1 = 2 * (k + 1) := ⟨(c - 1) / 2 - 1, by omega⟩
  rw [hk] at hK
  refine test_pairs h v0 val Q mk k (q + 1) d2 ?_ (by omega) (by rw [hr2]; exact addr4 _ _)
    (by rw [k2.fix.2.2.2.2.1]; exact hbx) (by rw [hr2, hk]) (by rw [k2.r13]; exact h13)
    (by rw [k2.mem]; exact hI) hM fun d' k' => hK d' (k2.trans k')
  have hE1 : EdgesOk E q (2 * (k + 1) + 1) := by rw [← hk, Nat.sub_add_cancel hc1]; exact hE
  exact hE1.tail


theorem Inv.set {E : Ctx} {v0 : Int} {i : Nat} {st st' : St} {d d' : MachineData} (h : Inv E v0 i st d)
    (hs : SameFix d'.regs d.regs) (h13 : d'.regs.r13.toBitVec = (BitVec.ofInt 32 st'.val).setWidth 64)
    (hz : d'.zmms = d.zmms) (hdf : d'.df = d.df) (hm : E.Img ⟨st'.mark, v0⟩ d'.dmem) (hM : MarksOk E st'.mark)
    (hv : -2 ^ 31 ≤ st'.val ∧ st'.val < 2 ^ 31) : Inv E v0 i st' d' := by
  obtain ⟨e8, e9, e10, e11, ebx, e12, ebp, e15, esp⟩ := hs
  exact ⟨by rw [e8]; exact h.r8, by rw [e9]; exact h.r9, by rw [e10]; exact h.r10, by rw [e11]; exact h.r11,
    by rw [ebx]; exact h.rbx, by rw [e12]; exact h.r12, by rw [ebp]; exact h.rbp, by rw [e15]; exact h.r15,
    h13, by rw [esp]; exact h.rsp, by rw [hz]; exact h.zmm, by rw [hdf]; exact h.df, hm, hM, hv⟩

theorem ge32k (y : Int) (hy : -2 ^ 31 ≤ y ∧ y < 2 ^ 31) : 32000 ≤ (BitVec.ofInt 32 y).toInt ↔ 32000 ≤ y := by
  rw [toInt_ofInt32 y hy.1 hy.2]

/-- `RESETMARKS1` (30 to 33). -/
theorem reset_run {E : Ctx} (h : E.Ok) (v0 : Int) (i : Nat) (st : St) (d : MachineData) (Q : MachineState → Prop)
    (hI : Inv E v0 i st d)
    (hK : ∀ d', Inv E v0 i (reset st) d' → d'.regs.rax = d.regs.rax → d'.regs.rcx = d.regs.rcx → At 33 d' Q) :
    At 30 d Q := by
  have hms := h.marksz_lt
  have hnm := h.dom.n_le
  have hn0 := h.n_pos
  refine At.seq (blk_cmp d (BitVec.ofInt 32 st.val) hI.r13) ?_
  intro d0 hr0 hz0 hm0 hdf0
  have hI0 : Inv E v0 i st d0 := hI.fix (by rw [hr0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [hr0]) hz0 hdf0 hm0
  by_cases hc : 32000 ≤ st.val
  · rw [if_pos ((ge32k _ hI.vr).mpr hc)]
    have hz6 : d0.zmms.zmm6 = vx E.A := by rw [hI0.zmm]; rfl
    have hld : Mem.loadInt d0.dmem (E.A + 40#64) 8 = some ((BitVec.ofNat 64 E.P.marksz).toNat : Int) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact (h.load_struct hI0.mem 40 8 (by omega)).trans h.f_marksz
    refine At.seq (blk_rst d0 E.A E.P.marksz (by omega) hz6 hld) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    have hI1 : E.Img ⟨clr st.mark E.P.marksz, v0⟩ d1.dmem :=
      Ctx.img_mark (by rw [hm1]; exact hI0.mem) fun x hx => by simp [clr]; omega
    refine clr_loop h v0 st.mark Q E.P.marksz d1 (by omega) (Nat.le_refl _) (by rw [hr1]; exact hI0.rbx) (by rw [hr1])
      (by rw [hr1]) hI1 ?_
    intro d2 hr2 hz2 hdf2 hI2
    refine At.seq (blk_one d2) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have er : reset st = ⟨fun _ => 0, 1⟩ := by simp [reset, hc]
    refine hK d3 ?_ (by rw [hr3, hr2, hr1, hr0]) (by rw [hr3, hr2, hr1, hr0])
    rw [er]
    refine hI0.set (by rw [hr3, hr2, hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [hr3]; show (1 : BitVec 64) = (BitVec.ofInt 32 1).setWidth 64; decide) (by rw [hz3, hz2, hz1])
      (by rw [hdf3, hdf2, hdf1]) ?_ (fun _ _ => by show 0 < 65536; omega) (by show -2 ^ 31 ≤ (1 : Int) ∧ (1 : Int) < 2 ^ 31; omega)
    rw [hm3]
    exact Ctx.img_mark hI2 fun x _ => by simp [clr]
  · rw [if_neg (fun e => hc ((ge32k _ hI.vr).mp e))]
    refine At.seq (blk_inc d0 (BitVec.ofInt 32 st.val) hI0.r13) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have er : reset st = ⟨st.mark, st.val + 1⟩ := by simp [reset, hc]
    refine hK d1 ?_ (by rw [hr1, hr0]) (by rw [hr1, hr0])
    rw [er]
    exact hI0.set (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [hr1]; simp only [inc32]) hz1 hdf1 (by rw [hm1]; exact hI0.mem) hI0.mok
      (by have := hI.vr; show -2 ^ 31 ≤ st.val + 1 ∧ st.val + 1 < 2 ^ 31; omega)

end NautyVerified.Hybrid.IgAsm
