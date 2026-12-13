import BcOuter
import BcSpecProof

/-!
# `bestcell_core.S` implements `BestcellCore.onBytes`, given the window path

`ctx_spec` runs the routine from its entry: the register parking and the starts scan
(`blk_entry`, `loop_scan`), the return of `n` when no cell is nonsingleton (`blk_retn`), else
the clear (`loop_zero`), the label cache (`loop_cache`), the `v2` loop (`loop_v2`), the argmax
(`loop_max`) and the result (`blk_found`), then the restores and the return (`blk_ret`). The
window path is the hypothesis `WinPath`; `bc_native_of_ctx` turns `CtxSpec` into the
byte-level contract `BcNative` of the linked routine.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore

set_option linter.deprecated false

theorem toNat_ofNat32_lt (v : Nat) (h : v < 2 ^ 32) : ((BitVec.ofNat 32 v).toNat : Int) = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem signExtend_ofInt32 (w : Int) (h1 : -2 ^ 31 ≤ w) (h2 : w < 2 ^ 31) :
    (BitVec.ofInt 32 w).signExtend 64 = BitVec.ofInt 64 w := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), toInt_ofInt32' _ h1 h2, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le] <;> omega

variable [Kraken.WellFormedLayout bc]

/-- Instructions 243-249 from any state with the parked registers, the entry `rsp` and DF,
    the result in `rax` and the final contents. -/
theorem finish {E : Ctx} (h : E.Ok) (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (r : Int) (st' : St) (d : MachineData)
    (z0 : d.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec) (z1 : d.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec)
    (z2 : d.zmms.zmm2 = vx E.s0.regs.r12.toBitVec) (z3 : d.zmms.zmm3 = vx E.s0.regs.r13.toBitVec)
    (z4 : d.zmms.zmm4 = vx E.s0.regs.r14.toBitVec) (z5 : d.zmms.zmm5 = vx E.s0.regs.r15.toBitVec)
    (hsp : d.regs.rsp = E.s0.regs.rsp) (hdf : d.df = E.s0.df)
    (hrax : d.regs.rax.toBitVec = BitVec.ofInt 64 r) (himg : E.Img st' d.dmem) :
    At 242 d (Final E ra r st') := by
  unfold At
  refine eventually_weaken _ _ _ _ ?_ (blk_ret d _ _ _ _ _ _ ra z0 z1 z2 z3 z4 z5
    (by rw [hsp, h.load_ret himg]; exact hret))
  rintro u ⟨hpc, hr, hm, hdf'⟩
  refine ⟨hpc, by rw [hr]; exact hrax, by rw [hr, hsp], ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr],
    by rw [hr], by rw [hr]⟩, by rw [hdf', hdf], by rw [hm]; exact himg⟩

/-- The routine's model-level contract, given the window path. -/
theorem ctx_spec (hW : ∀ E : Ctx, WinPath E) : CtxSpec := by
  intro E st st' r ra h hA hret himg hrun
  unfold run at hrun
  split at hrun
  case isFalse => simp at hrun
  rename_i hD
  have hn := h.n_lt
  have hm := h.m_lt'
  split at hrun
  · cases hrun
  rename_i nnt s1 hs
  obtain ⟨hnnt, hst1, -, hbk1⟩ := starts_spec hD _ _ _ _ _ _ hs (by omega) (by omega) (fun t ht => by omega)
  have h16 : Mem.loadInt E.s0.dmem (E.A + 16#64) 8 = some (E.ptn.toNat : Int) := h.p_ptn
  have h24 : Mem.loadInt E.s0.dmem (E.A + 24#64) 8 = some (E.wp.toNat : Int) := h.p_wp
  have h48 : Mem.loadInt E.s0.dmem (E.A + 48#64) 4 = some ((BitVec.ofInt 32 E.P.level).toNat : Int) := by
    rw [toNat_ofInt32']; exact h.f_level
  have h56 : Mem.loadInt E.s0.dmem (E.A + 56#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    rw [toNat_ofNat32_lt _ (by omega)]; exact h.f_n
  refine At.seq (blk_entry E.s0 E.A E.ptn E.wp (BitVec.ofInt 32 E.P.level) E.P.n hn h.n_pos hA h16 h24 h48 h56) ?_
  intro d0 hr0 hz0 hm0 hdf0
  rw [← hm0] at himg
  -- the zmms from here on
  have z0 : d0.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec := by rw [hz0]; try rfl
  have z1 : d0.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec := by rw [hz0]; try rfl
  have z2 : d0.zmms.zmm2 = vx E.s0.regs.r12.toBitVec := by rw [hz0]; try rfl
  have z3 : d0.zmms.zmm3 = vx E.s0.regs.r13.toBitVec := by rw [hz0]; try rfl
  have z4 : d0.zmms.zmm4 = vx E.s0.regs.r14.toBitVec := by rw [hz0]; try rfl
  have z5 : d0.zmms.zmm5 = vx E.s0.regs.r15.toBitVec := by rw [hz0]; try rfl
  have z6 : d0.zmms.zmm6 = vx E.A := by rw [hz0]; try rfl
  refine loop_scan h hD d0.regs d0.zmms d0.df _ (by rw [hr0]; try rfl) (by rw [hr0]; try rfl) (by rw [hr0]; try rfl) (by rw [hr0]; try rfl)
    (nnt, s1) ?_ st d0 hs (by rw [hr0]; try rfl) rfl rfl himg
  intro d1 a hd1 hz1 hdf1 himg1
  dsimp only at hd1 himg1
  refine At.seq (blk_scanned d1 nnt (by omega) (by rw [hd1]; try rfl)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  rw [← hm2] at himg1
  have hsp2 : d2.regs.rsp = E.s0.regs.rsp := by rw [hr2, hd1, hr0]; try rfl
  have hdi2 : d2.regs.rdi.toBitVec = E.A := by rw [hr2, hd1, hr0]; exact hA
  have hdf2' : d2.df = E.s0.df := by rw [hdf2, hdf1, hdf0]; try rfl
  have hz2' : d2.zmms = d0.zmms := by rw [hz2, hz1]; try rfl
  by_cases h0 : nnt = 0
  · -- no nonsingleton cell: return `n`
    rw [if_pos h0]
    rw [if_pos h0] at hrun
    cases hrun
    refine At.seq (blk_retn d2) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [← hz2'] at z0 z1 z2 z3 z4 z5
    rw [← hz3] at z0 z1 z2 z3 z4 z5
    exact finish h ra hret _ _ d3 z0 z1 z2 z3 z4 z5 (by rw [hr3]; exact hsp2) (by rw [hdf3]; exact hdf2')
      (by rw [hr3, hr2, hd1, hr0]; exact (BitVec.ofInt_natCast ..).symm) (by rw [hm3]; exact himg1)
  rw [if_neg h0]
  rw [if_neg h0] at hrun
  generalize hrows : rows E.P nnt (nnt - 1) 1 (cache E.P nnt nnt 0 (zeroDown nnt s1)) = o at hrun
  rcases o with _ | s2
  · cases hrun
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hr_, hs_⟩ := hrun
  subst hr_; subst hs_
  -- the clear
  have h40 : Mem.loadInt d2.dmem (E.A + 40#64) 8 = some (E.bk.toNat : Int) := by
    rw [h.load_struct himg1 40 8 (by omega)]; exact h.p_bk
  refine At.seq (blk_cells d2 E.A E.bk hdi2 h40) ?_
  intro d3 hr3 hz3 hm3 hdf3
  rw [← hm3] at himg1
  have e0 : { s1 with bucket := fun j => if j < 0 then (0 : Int) else s1.bucket j } = s1 := by
    cases s1; simp
  refine loop_zero h d3.regs d3.zmms d3.df _ s1 nnt (by omega) (by rw [hr3]; try rfl) (by rw [hr3, hr2, hd1]; try rfl) ?_
    (nnt - 1) 0 d3 (by omega) (by rw [hr3]; try rfl) rfl rfl (by rw [e0]; exact himg1)
  intro d4 hd4 hz4 hdf4 himg4
  rw [← zeroDown_eq] at himg4
  -- the label cache
  have h8 : Mem.loadInt d4.dmem (E.A + 8#64) 8 = some (E.lab.toNat : Int) := by
    rw [h.load_struct himg4 8 8 (by omega)]; exact h.p_lab
  refine At.seq (blk_lab d4 E.A E.lab E.wp nnt (by rw [hd4, hr3, hr2, hd1, hr0]; exact hA) h8
    (by rw [hd4, hr3, hr2, hd1, hr0]; try rfl) (by rw [hd4, hr3, hr2, hd1]; try rfl)) ?_
  intro d5 hr5 hz5 hm5 hdf5
  rw [← hm5] at himg4
  have hz0s : (zeroDown nnt s1).workperm = s1.workperm := by rw [zeroDown_eq]; try rfl
  obtain ⟨cs1, cs2, -, cs4⟩ := cache_spec hD nnt nnt 0 (zeroDown nnt s1) (by omega) (by rw [hz0s]; exact hst1)
    (fun t ht => by omega)
  refine loop_cache h hD d5.regs d5.zmms d5.df _ nnt hnnt (by rw [hr5, hd4, hr3, hr2, hd1, hr0]; try rfl)
    (by rw [hr5]; try rfl) (by rw [hr5]; try rfl) (by rw [hr5, hd4, hr3, hr2, hd1]; try rfl) (cache E.P nnt nnt 0 (zeroDown nnt s1)) ?_
    (nnt - 1) 0 (zeroDown nnt s1) d5 d5.regs.rcx (by omega) (by rw [hz0s]; exact hst1)
    (by rw [show nnt - 1 + 1 = nnt by omega]; try rfl) (by rw [hr5]; try rfl) rfl rfl himg4
  intro d6 c hd6 hz6 hdf6 himg6
  -- the `v2` loop
  have h52 : Mem.loadInt d6.dmem (E.A + 52#64) 4 = some ((BitVec.ofNat 32 E.P.m).toNat : Int) := by
    rw [h.load_struct himg6 52 4 (by omega), toNat_ofNat32_lt _ (by omega)]; exact h.f_m
  have hg0 : Mem.loadInt d6.dmem E.A 8 = some (E.g.toNat : Int) := by
    rw [h.load_struct0 himg6]; have := h.p_g; exact this
  have hdi6 : d6.regs.rdi.toBitVec = E.A := by rw [hd6, hr5, hd4, hr3, hr2, hd1, hr0]; exact hA
  refine At.seq (blk_v2init d6 E.A E.g E.P.m (by omega) hdi6 h52 hg0) ?_
  intro d7 hr7 hz7 hm7 hdf7
  rw [← hm7] at himg6
  have hzz : d7.zmms = d0.zmms := by rw [hz7, hz6, hz5, hz4, hz3, hz2']; try rfl
  have hR : Row E nnt 1 d7 := by
    constructor
    · rw [hr7]; exact hdi6
    · rw [hr7]; try rfl
    · rw [hr7, hd6, hr5, hd4, hr3, hr2, hd1]; try rfl
    · rw [hr7]
      rw [hd6, hr5]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    · rw [hr7]; try rfl
    · rw [hr7]; try rfl
    · rw [hr7]
      rw [hd6, hr5, hd4, hr3]
    · rw [hr7, hd6, hr5, hd4, hr3, hr2, hd1, hr0]; try rfl
    · rw [hzz]; exact z0
    · rw [hzz]; exact z1
    · rw [hzz]; exact z2
    · rw [hzz]; exact z3
    · rw [hzz]; exact z4
    · rw [hzz]; exact z5
    · rw [hzz]; exact z6
    · rw [hdf7, hdf6, hdf5, hdf4, hdf3]; exact hdf2'
  have hbnd : Bnd nnt 1 (cache E.P nnt nnt 0 (zeroDown nnt s1)).bucket := by
    rw [cs4, zeroDown_eq]; exact bnd_init _ _
  obtain ⟨rw2, rb2⟩ := rows_spec _ _ _ _ _ _ hrows (by omega) hbnd
  refine loop_v2 h hD (hW E) nnt hnnt s2 _ ?_ (nnt - 1) 1 _ d7 (by omega) (Nat.le_refl _) cs1 cs2 hbnd hrows hR
    himg6
  intro d8 hR8 himg8
  -- the argmax
  have hb0 := h.load_bk himg8 0 (by omega)
  rw [Nat.mul_zero, BitVec.add_zero] at hb0
  refine At.seq (blk_best d8 E.A E.bk _ hR8.rdi (by rw [h.load_struct himg8 40 8 (by omega)]; exact h.p_bk) hb0) ?_
  intro d9 hr9 hz9 hm9 hdf9
  rw [← hm9] at himg8
  have hb2 : ∀ i < nnt, 0 ≤ s2.bucket i ∧ s2.bucket i < 2 ^ 31 := fun i hi => by
    have := rb2 i hi; omega
  obtain ⟨b0, b1⟩ := hb2 0 (by omega)
  refine loop_max h d9.regs d9.zmms d9.df _ s2 nnt (by omega) (by rw [hr9]; try rfl) (by rw [hr9]; exact hR8.r9) hb2 ?_
    (nnt - 1) 1 0 (s2.bucket 0) d9.regs.rsi d9 (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega) rfl
    (by rw [hr9]; try rfl) rfl rfl himg8
  intro d10 r10 hd10 hc10 hdi10 hsp10 hz10 hdf10 himg10
  -- the result
  have hv := argmax_lt s2.bucket (nnt - 1) 1 0 (s2.bucket 0) (by omega)
  generalize argmax s2.bucket (nnt - 1) 1 0 (s2.bucket 0) = v at hv hc10 ⊢
  have hw := h.load_wp himg10 v (by omega)
  refine At.seq (blk_found d10 E.A E.wp _ v (by rw [hd10, hdi10, hr9]; exact hR8.rdi) (by rw [hd10]; exact hc10)
    (by rw [h.load_struct himg10 24 8 (by omega)]; exact h.p_wp) hw) ?_
  intro d11 hr11 hz11 hm11 hdf11
  obtain ⟨w0, w1, -⟩ := cs1 v (by omega)
  rw [← rw2] at w0 w1
  exact finish h ra hret _ _ d11 (by rw [hz11, hz10, hz9]; exact hR8.z0) (by rw [hz11, hz10, hz9]; exact hR8.z1)
    (by rw [hz11, hz10, hz9]; exact hR8.z2) (by rw [hz11, hz10, hz9]; exact hR8.z3)
    (by rw [hz11, hz10, hz9]; exact hR8.z4) (by rw [hz11, hz10, hz9]; exact hR8.z5)
    (by rw [hr11, hd10, hsp10, hr9]; exact hR8.rsp) (by rw [hdf11, hdf10, hdf9]; exact hR8.df)
    (by rw [hr11]; exact signExtend_ofInt32 _ (by omega) (by omega)) (by rw [hm11]; exact himg10)

/-- `bestcell_core.S`, linked anywhere, implements `BestcellCore.onBytes`, given the window path. -/
theorem bc_native (hW : ∀ E : Ctx, WinPath E) : BcNative bc.toExecutable :=
  bc_native_of_ctx (ctx_spec hW)

end NautyVerified.Hybrid.BcAsm
