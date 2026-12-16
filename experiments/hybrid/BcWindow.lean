import BcWindowC
import BcVertex

/-!
# The window path of `bestcell_core`

`win_path : WinPath E`: from `blk_round`'s window exit (234) when `ptn[i + 1] > level`, the
model's window round (`EMPTYSET`, `addCell`, `firstNz`, `lastNz`, `pairsW` as `rowB` of the
test `winT`, by `pairsW_eq`) is run by `.Lwin`, `.Lclr` (`loop_clr`), `.Lfill` (`loop_fill`),
`.Llo`/`.Lhi` (`loop_lo`, `loop_hi`), `.Lwindow`, then the one-word row loop (`loop_w1v1`) or
the size count and the row loop (`loop_size`, `loop_wv1`), and `.Lwdone` with `.Lnext`
(`wdone`) to the next head.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd bit addElt)

set_option linter.deprecated false

theorem winR_self (T : Nat → Bool) (r : Reg64s) (v2 : Nat) (hc : r.rcx.toBitVec = -BitVec.ofNat 64 v2)
    (h15 : r.r15.toBitVec = 0) : r = winR r 0 v2 (cntT T 0 0) r.rax r.rdx r.r9 r.rdi := by
  cases r
  simp only [winR, cntT, Reg64s.mk.injEq, true_and]
  constructor
  · apply uint64_ext; rw [hc]; simp
  · apply uint64_ext; rw [h15]; simp

theorem vR_self (T : Nat → Bool) (r : Reg64s) (v2 : Nat) (hc : r.r11.toBitVec = -BitVec.ofNat 64 v2)
    (h15 : r.r15.toBitVec = 0) : r = vR r 0 v2 (cntT T 0 0) r.rax r.rdx r.rcx r.r9 := by
  cases r
  simp only [vR, cntT, Reg64s.mk.injEq, true_and]
  constructor
  · apply uint64_ext; rw [hc]; simp
  · apply uint64_ext; rw [h15]; simp

variable [Kraken.WellFormedLayout bc]

/-- `.Lwdone` (439): `bucket[v2] += c2`, the restores of `rdi`, `r9`, `r13`, then `.Lnext` to the
    next head. -/
theorem wdone {E : Ctx} (h : E.Ok) (nnt v2 : Nat) (st : St) (T : Nat → Bool) (d : MachineData)
    (Q : MachineState → Prop) (hv2 : v2 < nnt) (hnnt : 2 * nnt ≤ E.P.n)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 v2)
    (hr10 : d.regs.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)))
    (hr12 : d.regs.r12.toBitVec = BitVec.ofNat 64 E.P.m)
    (hr14 : d.regs.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2)) (hrsp : d.regs.rsp = E.s0.regs.rsp)
    (hr15 : d.regs.r15.toBitVec = (BitVec.ofNat 32 (cntT T 0 v2)).setWidth 64)
    (z0 : d.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec) (z1 : d.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec)
    (z2 : d.zmms.zmm2 = vx E.s0.regs.r12.toBitVec) (z3 : d.zmms.zmm3 = vx E.s0.regs.r13.toBitVec)
    (z4 : d.zmms.zmm4 = vx E.s0.regs.r14.toBitVec) (z5 : d.zmms.zmm5 = vx E.s0.regs.r15.toBitVec)
    (z6 : d.zmms.zmm6 = vx E.A) (z7 : d.zmms.zmm7 = vx (BitVec.ofNat 64 nnt)) (hdf : d.df = E.s0.df)
    (himg : E.Img { st with bucket := addT T st.bucket 0 v2 } d.dmem)
    (cont : ∀ d' : MachineData, Row E nnt (v2 + 1) d' →
      E.Img { st with bucket := rowB T st.bucket 0 v2 v2 } d'.dmem → At 89 d' Q) : At 439 d Q := by
  have hn := h.n_lt
  have hy := h.load_bk himg v2 (by omega)
  dsimp only at hy
  rw [addT_out T st.bucket 0 v2 v2 (by omega)] at hy
  have hst := h.store_bk himg v2 (by omega) (st.bucket v2 + cntT T 0 v2)
  have e15 : d.regs.r15.toBitVec.setWidth 32 + BitVec.ofInt 32 (st.bucket v2) =
      BitVec.ofInt 32 (st.bucket v2 + cntT T 0 v2) := by
    rw [hr15]; exact ofInt_addNat _ _
  have hg : Mem.loadInt (Mem.storeInt d.dmem (E.bk + BitVec.ofNat 64 (4 * v2)) 4
      (d.regs.r15.toBitVec.setWidth 32 + BitVec.ofInt 32 (st.bucket v2)).toInt) E.A 8 = some (E.g.toNat : Int) := by
    rw [e15, h.load_struct0 hst]; exact h.p_g
  refine At.seq (blk_wdone d _ E.A (BitVec.ofNat 64 nnt) E.g _ hr14 z6 z7 hy hg) ?_
  intro d1 hr1 hz1 hm1 hdf1
  refine At.seq (blk_next d1) ?_
  intro d' hr' hz' hm' hdf'
  rw [e15] at hm1
  refine cont d' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rw [hm', hm1]; exact hst) <;>
    simp only [hr', hz', hdf', hr1, hz1, hdf1, UInt64.toBitVec_ofBitVec, hr8, hr10, hr12, hr14, hrsp,
      z0, z1, z2, z3, z4, z5, z6, hdf] <;> (try rfl)
  · rw [BitVec.ofNat_add]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2

/-- `.Lw1end` (429): `xmm9 = 8 c2 - v2`, then `.Lwdone`. -/
theorem w1done {E : Ctx} (h : E.Ok) (nnt v2 : Nat) (st : St) (T : Nat → Bool) (d : MachineData)
    (Q : MachineState → Prop) (hv2 : v2 < nnt) (hnnt : 2 * nnt ≤ E.P.n)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 v2)
    (hr10 : d.regs.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)))
    (hr12 : d.regs.r12.toBitVec = BitVec.ofNat 64 E.P.m)
    (hr14 : d.regs.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2)) (hrsp : d.regs.rsp = E.s0.regs.rsp)
    (hr15 : d.regs.r15.toBitVec = (BitVec.ofNat 32 (cntT T 0 v2)).setWidth 64)
    (z0 : d.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec) (z1 : d.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec)
    (z2 : d.zmms.zmm2 = vx E.s0.regs.r12.toBitVec) (z3 : d.zmms.zmm3 = vx E.s0.regs.r13.toBitVec)
    (z4 : d.zmms.zmm4 = vx E.s0.regs.r14.toBitVec) (z5 : d.zmms.zmm5 = vx E.s0.regs.r15.toBitVec)
    (z6 : d.zmms.zmm6 = vx E.A) (z7 : d.zmms.zmm7 = vx (BitVec.ofNat 64 nnt)) (hdf : d.df = E.s0.df)
    (himg : E.Img { st with bucket := addT T st.bucket 0 v2 } d.dmem)
    (cont : ∀ d' : MachineData, Row E nnt (v2 + 1) d' →
      E.Img { st with bucket := rowB T st.bucket 0 v2 v2 } d'.dmem → At 89 d' Q) : At 429 d Q := by
  refine At.seq (blk_w1end d) ?_
  intro d1 hr1 hz1 hm1 hdf1
  exact wdone h nnt v2 st T d1 Q hv2 hnnt (by rw [hr1]; exact hr8) (by rw [hr1]; exact hr10)
    (by rw [hr1]; exact hr12) (by rw [hr1]; exact hr14) (by rw [hr1]; exact hrsp) (by rw [hr1]; exact hr15)
    (by rw [hz1]; exact z0) (by rw [hz1]; exact z1) (by rw [hz1]; exact z2) (by rw [hz1]; exact z3)
    (by rw [hz1]; exact z4) (by rw [hz1]; exact z5) (by rw [hz1]; exact z6) (by rw [hz1]; exact z7)
    (by rw [hdf1]; exact hdf) (by rw [hm1]; exact himg) cont

set_option maxHeartbeats 4000000 in
/-- The window path, from `blk_round`'s window exit (234) when `ptn[i + 1] > level`. -/
theorem win_path (E : Ctx) : WinPath E := by
  intro nnt v2 st st' d Q h hD hM hround hside hR hrax hrdx hrcx himg cont
  have hn := h.n_lt
  have hm := h.m_lt'
  have hm0 := h.m_pos
  have hv2 := hM.v2_lt
  have hnnt := hM.nnt_le
  obtain ⟨s0, s1, s2⟩ := hM.starts v2 hv2
  -- the model's round
  unfold round at hround
  dsimp only at hround
  rw [if_neg (by omega)] at hround
  split at hround
  · cases hround
  rename_i c1 hc1
  split at hround
  case h_2 => cases hround
  rename_i wlo wn hlo hhi
  have hlo0' := hlo
  have hhi0' := hhi
  have hst' := Option.some.inj hround
  rw [pairsW_eq _ _ _ _ _ c1.workperm c1.workset v2 0 c1 rfl rfl (by omega)] at hst'
  subst hst'
  obtain ⟨cw, cb⟩ := clear_wp_bk E.P.m 0 st
  obtain ⟨aw, ab⟩ := addCell_wp_bk E.P E.P.n _ _ c1 hc1
  have hcw : c1.workperm = st.workperm := by rw [aw, cw]
  have hcc : Cached E.P nnt c1.workperm := by rw [hcw]; exact hM.cached
  obtain ⟨lo1, lo2, lo3, lo4⟩ := firstNz_spec c1.workset _ _ _ hlo
  obtain ⟨hi1, hi2, hi3⟩ := lastNz_spec c1.workset _ _ _ hhi
  have hlw : wlo < wn := by
    by_cases e : wn - 1 < wlo
    · exact absurd (lo4 (wn - 1) (by omega) e) hi3
    · omega
  generalize hi : (st.workperm v2).toNat = i at *
  -- `.Lwin`
  have h32 : Mem.loadInt d.dmem (E.A + 32#64) 8 = some (E.ws.toNat : Int) := by
    rw [h.load_struct himg 32 8 (by omega)]; exact h.p_ws
  refine At.seq (blk_win d E.A E.ws hR.rdi h32) ?_
  intro d1 hr1 hz1 hm1 hdf1
  rw [← hm1] at himg
  -- `.Lclr`
  refine loop_clr h d1.regs d1.zmms d1.df Q (clear E.P.m 0 st) (by rw [hr1]) (by rw [hr1]; exact hR.r12) ?_
    (E.P.m - 1) 0 st d1 (by omega) (by rw [Nat.sub_add_cancel hm0]) (by rw [hr1]; rfl) rfl rfl himg
  intro d2 hd2 hz2 hdf2 himg2
  -- `.Lfill`
  have h8 : Mem.loadInt d2.dmem (E.A + 8#64) 8 = some (E.lab.toNat : Int) := by
    rw [h.load_struct himg2 8 8 (by omega)]; exact h.p_lab
  refine At.seq (blk_fill0 d2 E.A E.lab (by rw [hd2, hr1]; exact hR.rdi) h8) ?_
  intro d3 hr3 hz3 hm3 hdf3
  rw [← hm3] at himg2
  have e3 : d3.regs =
      { d3.regs with
          rax := .ofBitVec (BitVec.ofNat 64 i), rbx := d3.regs.rbx, rcx := d3.regs.rcx, rbp := d3.regs.rbp } := by
    have : d3.regs.rax = .ofBitVec (BitVec.ofNat 64 i) := uint64_ext (by rw [hr3, hd2, hr1]; exact hrax)
    rw [← this]
  refine loop_fill h hD d3.regs d3.zmms d3.df Q c1 (by rw [hr3, hd2, hr1]) (by rw [hr3, hd2, hr1]; exact hrdx)
    (by rw [hr3, hd2, hr1]; simp only [UInt64.toBitVec_ofBitVec]; rw [hrcx, sw32_64']) (by rw [hr3])
    (by rw [hr3]) i ?_ E.P.n i (clear E.P.m 0 st) d3 _ _ _ (by omega) hc1 (Nat.le_refl _)
    (fun t t1 t2 => absurd t2 (by omega)) e3 rfl rfl himg2
  intro d4 e y4 c4 v4 hie hen hpt hpe hd4 hz4 hdf4 himg4
  -- the cell `lab[i .. e]` and its set in `workset`
  obtain ⟨e', he1, he2, he3, he4⟩ := addCell_spec E.P E.P.n i _ c1 hc1
  have hee := cell_end_unique E.P i e e' hie hpt hpe he1 he2 he3
  subst hee
  have hse : i < e := by
    rcases Nat.lt_or_ge i e with h' | h'
    · exact h'
    · have : e = i := by omega
      subst this; omega
  have hwsc : ∀ w x, w < E.P.m → x < 64 → ((c1.workset w).getLsbD x = true ↔
      ∃ t, i ≤ t ∧ t ≤ e ∧ (E.P.lab t).toNat / 64 = w ∧ x = 63 - (E.P.lab t).toNat % 64) := by
    intro w x hw hx
    rw [he4 w x hx, clear_ws, if_pos (by omega)]
    simp only [BitVec.getLsbD_zero, Bool.false_eq_true, false_or]
  have hlab : ∀ t, i ≤ t → t ≤ e → (E.P.lab t).toNat / 64 < E.P.m := by
    intro t t1 t2
    obtain ⟨l0, l1⟩ := hD.lab t (by omega)
    have := h.n_le
    omega
  have hlo0 : ∀ t, t < wlo → c1.workset t = 0#64 := fun t ht => lo4 t (Nat.zero_le _) ht
  have hhi0 := lastNz_zero c1.workset E.P.m E.P.m wn hhi0'
  -- `.Llo`
  refine At.seq (blk_lo0 d4) ?_
  intro d5 hr5 hz5 hm5 hdf5
  rw [← hm5] at himg4
  refine loop_lo h c1 d5.regs d5.zmms d5.df Q (by rw [hr5, hd4, hr3, hd2, hr1]) wlo ?_ E.P.m 0 d5 d5.regs.rax
    (by omega) hlo (by rw [hr5]; rfl) rfl rfl himg4
  intro d6 x6 hd6 hz6 hdf6 himg6
  -- `.Lhi`
  refine At.seq (blk_hi0 d6) ?_
  intro d7 hr7 hz7 hm7 hdf7
  rw [← hm7] at himg6
  have e7 : d7.regs = { d7.regs with rax := d7.regs.rax, rbp := .ofBitVec (BitVec.ofNat 64 E.P.m) } := by
    have : d7.regs.rbp = .ofBitVec (BitVec.ofNat 64 E.P.m) :=
      uint64_ext (by rw [hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.r12)
    rw [← this]
  refine loop_hi h c1 d7.regs d7.zmms d7.df Q (by rw [hr7, hd6, hr5, hd4, hr3, hd2, hr1]) wn ?_ E.P.m E.P.m d7
    d7.regs.rax (Nat.le_refl _) hhi e7 rfl rfl himg6
  intro d8 x8 hd8 hz8 hdf8 himg8
  -- `.Lwindow`
  refine At.seq (blk_window d8 E.ws E.g wlo wn v2 (by omega) (by omega)
    (by rw [hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1])
    (by rw [hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.r13)
    (by rw [hd8, hr7, hd6]) (by rw [hd8]) (by rw [hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.r8)) ?_
  intro d9 hr9 hz9 hm9 hdf9
  rw [← hm9] at himg8
  have q8 : d9.regs.r8.toBitVec = BitVec.ofNat 64 v2 := by
    rw [hr9, hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.r8
  have q9 : d9.regs.r9.toBitVec = BitVec.ofNat 64 (e + 1) := by
    simp only [hr9, hd8, hr7, hd6, hr5, hd4, UInt64.toBitVec_ofBitVec]
  have q10 : d9.regs.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2)) := by
    rw [hr9, hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.r10
  have q12 : d9.regs.r12.toBitVec = BitVec.ofNat 64 E.P.m := by
    rw [hr9, hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.r12
  have q14 : d9.regs.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2) := by
    rw [hr9, hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.r14
  have qsp : d9.regs.rsp = E.s0.regs.rsp := by
    rw [hr9, hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.rsp
  have hzz : d9.zmms = { d.zmms with zmm7 := vx d.regs.r9.toBitVec } := by
    rw [hz9, hz8, hz7, hz6, hz5, hz4, hz3, hz2, hz1]
  have hdd : d9.df = d.df := by rw [hdf9, hdf8, hdf7, hdf6, hdf5, hdf4, hdf3, hdf2, hdf1]
  by_cases hw1 : wlo + 1 = wn
  · -- the one-word window
    rw [if_pos hw1]
    subst hw1
    refine At.seq (blk_w1 d9 E.ws E.g (c1.workset wlo) wlo (by rw [hr9]) (by rw [hr9])
      (h.load_ws himg8 wlo (by omega))) ?_
    intro d10 hr10 hz10 hm10 hdf10
    rw [← hm10] at himg8
    -- `.Lw1end` and `.Lwdone`
    have fin : ∀ (dd : MachineData), dd.regs.r8 = d9.regs.r8 → dd.regs.r10 = d9.regs.r10 →
        dd.regs.r12 = d9.regs.r12 → dd.regs.r14 = d9.regs.r14 → dd.regs.rsp = d9.regs.rsp →
        dd.regs.r15.toBitVec =
          (BitVec.ofNat 32 (cntT (winT E.P nnt wlo (wlo + 1) c1.workset c1.workperm) 0 v2)).setWidth 64 →
        dd.zmms = d9.zmms → dd.df = d9.df →
        E.Img { c1 with bucket := addT (winT E.P nnt wlo (wlo + 1) c1.workset c1.workperm) c1.bucket 0 v2 }
          dd.dmem → At 429 dd Q := by
      intro dd e8 e10 e12 e14 esp e15 ez edf himg'
      exact w1done h nnt v2 c1 _ dd Q hv2 hnnt (by rw [e8]; exact q8) (by rw [e10]; exact q10)
        (by rw [e12]; exact q12) (by rw [e14]; exact q14) (by rw [esp]; exact qsp) e15
        (by rw [ez, hzz]; exact hR.z0) (by rw [ez, hzz]; exact hR.z1) (by rw [ez, hzz]; exact hR.z2)
        (by rw [ez, hzz]; exact hR.z3) (by rw [ez, hzz]; exact hR.z4) (by rw [ez, hzz]; exact hR.z5)
        (by rw [ez, hzz]; exact hR.z6) (by rw [ez, hzz]; show vx d.regs.r9.toBitVec = _; rw [hR.r9])
        (by rw [edf, hdd]; exact hR.df) himg' cont
    by_cases hx9 : (BitVec.setWidth 64 (BitVec.ofNat 128 d9.zmms.zmm9.toNat)).msb = true
    · -- `.Lx1`
      rw [if_pos hx9]
      refine At.seq (blk_x1 d10) ?_
      intro d11 hr11 hz11 hm11 hdf11
      rw [← hm11] at himg8
      refine loop_x1 h nnt v2 wlo c1 d11.regs d11.zmms d11.df Q (by omega) hnnt hv2 hcc (by omega) lo3
        (by rw [hr11, hr10]; exact q10) (by rw [hr11, hr10]; exact q14) (by rw [hr11, hr10]; exact q12)
        (by simp only [hr11, hr10, UInt64.toBitVec_ofBitVec])
        (by simp only [hr11, hr10, UInt64.toBitVec_ofBitVec])
        (by simp only [hr11, hr10, UInt64.toBitVec_ofBitVec]) ?_
        (v2 - 1) 0 d11 d11.regs.rax d11.regs.rdx (by have := hM.v2_pos; omega)
        (loopR_self _ _ _ (by simp only [hr11, hr10, hr9, UInt64.toBitVec_ofBitVec])
        (by simp only [hr11, hr10, hr9, UInt64.toBitVec_ofBitVec])) rfl rfl
        (by rw [addT_zero]; exact himg8)
      intro d12 x y hd12 hz12 hdf12 himg12
      exact fin d12 (by simp only [hd12, hr11, hr10, loopR, UInt64.toBitVec_ofBitVec])
        (by simp only [hd12, hr11, hr10, loopR, UInt64.toBitVec_ofBitVec])
        (by simp only [hd12, hr11, hr10, loopR, UInt64.toBitVec_ofBitVec])
        (by simp only [hd12, hr11, hr10, loopR, UInt64.toBitVec_ofBitVec])
        (by simp only [hd12, hr11, hr10, loopR, UInt64.toBitVec_ofBitVec])
        (by simp only [hd12, loopR, UInt64.toBitVec_ofBitVec]) (by rw [hz12, hz11, hz10])
        (by rw [hdf12, hdf11, hdf10]) himg12
    · -- `.Lw1v1`
      rw [if_neg hx9]
      refine loop_w1v1 h nnt v2 wlo c1 d10.regs d10.zmms d10.df Q (by omega) hnnt hv2 hcc (by omega)
        (by rw [hr10]; exact q10) (by rw [hr10]; exact q14) (by rw [hr10]; exact q12) (by rw [hr10])
        (by rw [hr10])
        (by rw [hr10, hr9]) ?_ (v2 - 1) 0 d10 d10.regs.rax d10.regs.rdx (by have := hM.v2_pos; omega)
        (loopR_self _ _ _ (by rw [hr10, hr9]) (by rw [hr10, hr9])) rfl rfl (by rw [addT_zero]; exact himg8)
      intro d11 x y hd11 hz11 hdf11 himg11
      refine At.seq (blk_j389 d11) ?_
      intro d12 hr12 hz12 hm12 hdf12
      exact fin d12 (by simp only [hr12, hd11, hr10, loopR, UInt64.toBitVec_ofBitVec])
        (by simp only [hr12, hd11, hr10, loopR, UInt64.toBitVec_ofBitVec])
        (by simp only [hr12, hd11, hr10, loopR, UInt64.toBitVec_ofBitVec])
        (by simp only [hr12, hd11, hr10, loopR, UInt64.toBitVec_ofBitVec])
        (by simp only [hr12, hd11, hr10, loopR, UInt64.toBitVec_ofBitVec])
        (by simp only [hr12, hd11, loopR, UInt64.toBitVec_ofBitVec]) (by rw [hz12, hz11, hz10])
        (by rw [hdf12, hdf11, hdf10])
        (by rw [hm12]; exact himg11)
  · -- the window of `wn - wlo ≥ 2` words: the word loops or the vertex scan
    rw [if_neg hw1]
    have h24 : Mem.loadInt d9.dmem (E.A + 24#64) 8 = some (E.wp.toNat : Int) := by
      rw [h.load_struct himg8 24 8 (by omega)]; exact h.p_wp
    have hwi := h.load_wp himg8 v2 (by omega)
    rw [hcw, ofInt_eq_ofNat32 _ s0, hi] at hwi
    refine At.seq_or (r := fun D => { d9.regs with rdi := .ofBitVec E.A, rax := .ofBitVec (BitVec.ofNat 64 i), rdx := D })
      (blk_wsel d9 E.A E.wp v2 i (by omega) (by rw [hzz]; exact hR.z6) q8 h24 hwi) ?_ ?_
    · -- `.Lwords`
      intro D dW hrW hzW hmW hdfW
      rw [← hmW] at himg8
      refine At.seq (blk_w2 dW) ?_
      intro d10 hr10 hz10 hm10 hdf10
      rw [← hm10] at himg8
      refine loop_size h c1 d10.regs d10.zmms d10.df Q wlo wn hi2 (by rw [hr10, hrW, hr9]) ?_ (wn - wlo - 1) wlo d10
        d10.regs.rax (Nat.le_refl _) (by omega)
          (by rw [hr10, hrW, hr9]; simp only [Nat.sub_self, csum]; rfl) rfl rfl himg8
      intro d11 x11 y11 hd11 hz11 hdf11 himg11
      refine loop_wv1 h nnt v2 wlo wn c1 d11.regs d11.zmms d11.df Q (by omega) hnnt hv2 hcc hlw hi2
        (by rw [hd11, hr10, hrW]; exact q10) (by rw [hd11, hr10, hrW]; exact q14)
        (by rw [hd11, hr10, hrW]; exact q12)
        (by rw [hd11, hr10, hrW, hr9]) (by rw [hd11, hr10, hrW, hr9]) (by rw [hd11, hr10, hrW, hr9])
        (by rw [hd11])
        (by rw [hd11, hr10, hrW, hr9]) ?_ (v2 - 1) 0 d11 d11.regs.rax d11.regs.rdx d11.regs.r9 d11.regs.rdi
        (by have := hM.v2_pos; omega) (winR_self _ _ _ (by rw [hd11, hr10, hrW, hr9])
        (by rw [hd11, hr10, hrW, hr9])) rfl rfl
        (by rw [addT_zero]; exact himg11)
      intro d12 x y u w hd12 hz12 hdf12 himg12
      refine At.seq (blk_j368 d12) ?_
      intro d13 hr13 hz13 hm13 hdf13
      rw [← hm13] at himg12
      exact wdone h nnt v2 c1 _ d13 Q hv2 hnnt (by rw [hr13, hd12, hd11, hr10, hrW]; exact q8)
        (by rw [hr13, hd12, hd11, hr10, hrW]; exact q10) (by rw [hr13, hd12, hd11, hr10, hrW]; exact q12)
        (by rw [hr13, hd12, hd11, hr10, hrW]; exact q14) (by rw [hr13, hd12, hd11, hr10, hrW]; exact qsp)
        (by rw [hr13, hd12]; rfl) (by rw [hz13, hz12, hz11, hz10, hzW, hzz]; exact hR.z0)
        (by rw [hz13, hz12, hz11, hz10, hzW, hzz]; exact hR.z1)
        (by rw [hz13, hz12, hz11, hz10, hzW, hzz]; exact hR.z2)
        (by rw [hz13, hz12, hz11, hz10, hzW, hzz]; exact hR.z3)
        (by rw [hz13, hz12, hz11, hz10, hzW, hzz]; exact hR.z4)
        (by rw [hz13, hz12, hz11, hz10, hzW, hzz]; exact hR.z5)
        (by rw [hz13, hz12, hz11, hz10, hzW, hzz]; exact hR.z6)
        (by rw [hz13, hz12, hz11, hz10, hzW, hzz]; show vx d.regs.r9.toBitVec = _; rw [hR.r9])
        (by rw [hdf13, hdf12, hdf11, hdf10, hdfW, hdd]; exact hR.df)
        himg12 cont
    · -- the vertex scan
      intro D dW hrW hzW hmW hdfW
      rw [← hmW] at himg8
      have h0 : Mem.loadInt dW.dmem E.A 8 = some (E.g.toNat : Int) := by
        rw [h.load_struct0 himg8]; exact h.p_g
      have h8' : Mem.loadInt dW.dmem (E.A + 8#64) 8 = some (E.lab.toNat : Int) := by
        rw [h.load_struct himg8 8 8 (by omega)]; exact h.p_lab
      obtain ⟨la0, la1⟩ := hD.lab i (by omega)
      have hl := h.load_lab himg8 i (by omega)
      rw [ofInt_eq_ofNat32 _ la0] at hl
      refine At.seq (blk_vsetA dW E.A E.g E.lab i (e + 1) (E.P.lab i).toNat (by omega) (by omega)
        (by rw [hrW]) (by rw [hrW]) (by rw [hrW]; exact q9) h0 h8' hl) ?_
      intro dA hrA hzA hmA hdfA
      refine At.seq (blk_vshr dA (E.P.lab i).toNat (by omega) (by rw [hrA])) ?_
      intro dB hrB hzB hmB hdfB
      rw [← hmA] at himg8
      rw [← hmB] at himg8
      have hT := fun j => winT_vertex E.P E.P.m i e c1.workset wlo wn hlab hwsc hlo0 hhi0 hi2 nnt c1.workperm j
      refine loop_vv1 h hD nnt v2 c1 (winT E.P nnt wlo wn c1.workset c1.workperm) i e dB.regs dB.zmms dB.df Q
        (by omega) hnnt hv2 hcc hse hen hT (by rw [hrB, hrA, hrW]; exact q10)
        (by rw [hrB, hrA, hrW]; exact q14)
        (by rw [hrB, hrA, hrW]; exact q12) (by simp only [hrB, hrA, UInt64.toBitVec_ofBitVec])
        (by simp only [hrB, hrA, UInt64.toBitVec_ofBitVec])
        (by simp only [hrB, hrA, UInt64.toBitVec_ofBitVec]) (by simp only [hrB, hrA, UInt64.toBitVec_ofBitVec])
        (by simp only [hrB, UInt64.toBitVec_ofBitVec]) ?_ (v2 - 1) 0 dB
        dB.regs.rax dB.regs.rdx dB.regs.rcx dB.regs.r9 (by have := hM.v2_pos; omega)
        (vR_self _ _ _ (by simp only [hrB, hrA, hrW, hr9, UInt64.toBitVec_ofBitVec])
        (by simp only [hrB, hrA, hrW, hr9, UInt64.toBitVec_ofBitVec])) rfl rfl
        (by rw [addT_zero]; exact himg8)
      intro d13 x y u w hd13 hz13 hdf13 himg13
      refine At.seq (blk_j336 d13) ?_
      intro d14 hr14 hz14 hm14 hdf14
      rw [← hm14] at himg13
      exact wdone h nnt v2 c1 _ d14 Q hv2 hnnt (by rw [hr14, hd13, hrB, hrA, hrW]; exact q8)
        (by rw [hr14, hd13, hrB, hrA, hrW]; exact q10) (by rw [hr14, hd13, hrB, hrA, hrW]; exact q12)
        (by rw [hr14, hd13, hrB, hrA, hrW]; exact q14) (by rw [hr14, hd13, hrB, hrA, hrW]; exact qsp)
        (by simp only [hr14, hd13, vR, UInt64.toBitVec_ofBitVec])
        (by rw [hz14, hz13, hzB, hzA, hzW, hzz]; exact hR.z0)
        (by rw [hz14, hz13, hzB, hzA, hzW, hzz]; exact hR.z1)
        (by rw [hz14, hz13, hzB, hzA, hzW, hzz]; exact hR.z2)
        (by rw [hz14, hz13, hzB, hzA, hzW, hzz]; exact hR.z3)
        (by rw [hz14, hz13, hzB, hzA, hzW, hzz]; exact hR.z4)
        (by rw [hz14, hz13, hzB, hzA, hzW, hzz]; exact hR.z5)
        (by rw [hz14, hz13, hzB, hzA, hzW, hzz]; exact hR.z6)
        (by rw [hz14, hz13, hzB, hzA, hzW, hzz]; show vx d.regs.r9.toBitVec = _; rw [hR.r9])
        (by rw [hdf14, hdf13, hdfB, hdfA, hdfW, hdd]; exact hR.df) himg13 cont

end NautyVerified.Hybrid.BcAsm
