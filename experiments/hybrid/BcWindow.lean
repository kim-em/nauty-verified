import BcWindowC

/-!
# The window path of `bestcell_core`

`win_path : WinPath E`: from `blk_round`'s window exit (124) when `ptn[i + 1] > level`, the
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

variable [Kraken.WellFormedLayout bc]

/-- `.Lwdone` (219): `bucket[v2] += c2`, the restores of `rdi`, `r9`, `r13`, then `.Lnext` to the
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
      E.Img { st with bucket := rowB T st.bucket 0 v2 v2 } d'.dmem → At 60 d' Q) : At 219 d Q := by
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

/-- The window path, from `blk_round`'s window exit (124) when `ptn[i + 1] > level`. -/
theorem win_path (E : Ctx) : WinPath E := by
  intro nnt v2 st st' d Q h hD hM hround hside hR hrax hrdx hrcx himg cont
  have hn := h.n_lt
  have hm := h.m_lt'
  have hm0 := h.m_pos
  have hv2 := hM.v2_lt
  have hnnt := hM.nnt_le
  obtain ⟨s0, s1, -⟩ := hM.starts v2 hv2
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
    (by rw [hr3]) ?_ E.P.n i (clear E.P.m 0 st) d3 _ _ _ (by omega) hc1 e3 rfl rfl himg2
  intro d4 x4 y4 c4 v4 hd4 hz4 hdf4 himg4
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
    (by rw [hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]) (by rw [hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.r13)
    (by rw [hd8, hr7, hd6]) (by rw [hd8]) (by rw [hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.r8)) ?_
  intro d9 hr9 hz9 hm9 hdf9
  rw [← hm9] at himg8
  have q8 : d9.regs.r8.toBitVec = BitVec.ofNat 64 v2 := by
    rw [hr9, hd8, hr7, hd6, hr5, hd4, hr3, hd2, hr1]; exact hR.r8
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
    refine loop_w1v1 h nnt v2 wlo c1 d10.regs d10.zmms d10.df Q (by omega) hnnt hv2 hcc (by omega)
      (by rw [hr10]; exact q10) (by rw [hr10]; exact q14) (by rw [hr10]; exact q12) (by rw [hr10]) (by rw [hr10])
      (by rw [hr10, hr9]) ?_ (v2 - 1) 0 d10 d10.regs.rax d10.regs.rdx (by have := hM.v2_pos; omega)
      (loopR_self _ _ _ (by rw [hr10, hr9]) (by rw [hr10, hr9])) rfl rfl (by rw [addT_zero]; exact himg8)
    intro d11 x y hd11 hz11 hdf11 himg11
    exact wdone h nnt v2 c1 _ d11 Q hv2 hnnt (by rw [hd11, hr10]; exact q8) (by rw [hd11, hr10]; exact q10)
      (by rw [hd11, hr10]; exact q12) (by rw [hd11, hr10]; exact q14) (by rw [hd11, hr10]; exact qsp)
      (by rw [hd11]; rfl) (by rw [hz11, hz10, hzz]; exact hR.z0) (by rw [hz11, hz10, hzz]; exact hR.z1)
      (by rw [hz11, hz10, hzz]; exact hR.z2) (by rw [hz11, hz10, hzz]; exact hR.z3)
      (by rw [hz11, hz10, hzz]; exact hR.z4) (by rw [hz11, hz10, hzz]; exact hR.z5)
      (by rw [hz11, hz10, hzz]; exact hR.z6) (by rw [hz11, hz10, hzz]; show vx d.regs.r9.toBitVec = _; rw [hR.r9])
      (by rw [hdf11, hdf10, hdd]; exact hR.df) himg11 cont
  · -- the window of `wn - wlo ≥ 2` words
    rw [if_neg hw1]
    refine At.seq (blk_w2 d9) ?_
    intro d10 hr10 hz10 hm10 hdf10
    rw [← hm10] at himg8
    refine loop_size h c1 d10.regs d10.zmms d10.df Q wlo wn hi2 (by rw [hr10, hr9]) ?_ (wn - wlo - 1) wlo d10
      d10.regs.rax (Nat.le_refl _) (by omega) (by rw [hr10, hr9]; simp only [Nat.sub_self, csum]; rfl) rfl rfl himg8
    intro d11 x11 y11 hd11 hz11 hdf11 himg11
    refine loop_wv1 h nnt v2 wlo wn c1 d11.regs d11.zmms d11.df Q (by omega) hnnt hv2 hcc hlw hi2
      (by rw [hd11, hr10]; exact q10) (by rw [hd11, hr10]; exact q14) (by rw [hd11, hr10]; exact q12)
      (by rw [hd11, hr10, hr9]) (by rw [hd11, hr10, hr9]) (by rw [hd11, hr10, hr9]) (by rw [hd11])
      (by rw [hd11, hr10, hr9]) ?_ (v2 - 1) 0 d11 d11.regs.rax d11.regs.rdx d11.regs.r9 d11.regs.rdi
      (by have := hM.v2_pos; omega) (winR_self _ _ _ (by rw [hd11, hr10, hr9]) (by rw [hd11, hr10, hr9])) rfl rfl
      (by rw [addT_zero]; exact himg11)
    intro d12 x y u w hd12 hz12 hdf12 himg12
    refine At.seq (blk_j201 d12) ?_
    intro d13 hr13 hz13 hm13 hdf13
    rw [← hm13] at himg12
    exact wdone h nnt v2 c1 _ d13 Q hv2 hnnt (by rw [hr13, hd12, hd11, hr10]; exact q8)
      (by rw [hr13, hd12, hd11, hr10]; exact q10) (by rw [hr13, hd12, hd11, hr10]; exact q12)
      (by rw [hr13, hd12, hd11, hr10]; exact q14) (by rw [hr13, hd12, hd11, hr10]; exact qsp)
      (by rw [hr13, hd12]; rfl) (by rw [hz13, hz12, hz11, hz10, hzz]; exact hR.z0)
      (by rw [hz13, hz12, hz11, hz10, hzz]; exact hR.z1) (by rw [hz13, hz12, hz11, hz10, hzz]; exact hR.z2)
      (by rw [hz13, hz12, hz11, hz10, hzz]; exact hR.z3) (by rw [hz13, hz12, hz11, hz10, hzz]; exact hR.z4)
      (by rw [hz13, hz12, hz11, hz10, hzz]; exact hR.z5) (by rw [hz13, hz12, hz11, hz10, hzz]; exact hR.z6)
      (by rw [hz13, hz12, hz11, hz10, hzz]; show vx d.regs.r9.toBitVec = _; rw [hR.r9]) (by rw [hdf13, hdf12, hdf11, hdf10, hdd]; exact hR.df)
      himg12 cont

end NautyVerified.Hybrid.BcAsm
