import BsCellLoop
import BsSpec
import BsSpecProof

/-!
# `bestcell_sg_core.S` implements the model

`ctx_spec` runs the routine from its entry: the register parking and the scan (`blk_entry`,
`loop_scan`), the return of `n` when no cell is nonsingleton (`blk_retn`), else the clear
(`loop_zero`), the cell loop (`blk_clinit`, `loop_cl`) and the result `START[j]` (`blk_res`),
then the restores and the return (`blk_ret`). `bs_native` turns it into the byte-level
contract `BsNative` of the linked routine (`bs_native_of_ctx`).
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.BestcellSgCore

set_option linter.deprecated false

theorem toNat_ofNat32_lt (v : Nat) (h : v < 2 ^ 32) : ((BitVec.ofNat 32 v).toNat : Int) = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem signExtend_ofInt32 (w : Int) (h1 : -2 ^ 31 ≤ w) (h2 : w < 2 ^ 31) :
    (BitVec.ofInt 32 w).signExtend 64 = BitVec.ofInt 64 w := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), toInt_ofInt32 _ h1 h2, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le] <;> omega

/-- The cell loop changes only `HITS`. -/
theorem cellLoop_snd (P : Par) (nnt : Nat) :
    ∀ r i (jm : Nat × Int) (s : St), ∃ w3, (cellLoop P nnt r i jm s).2 = { s with w3 := w3 }
  | 0, _, _, s => ⟨s.w3, rfl⟩
  | r + 1, i, jm, s => by
    simp only [cellLoop]
    split
    · exact ⟨s.w3, rfl⟩
    · obtain ⟨w, hw⟩ := cellStep_snd P i jm s
      generalize cellStep P i jm s = x at hw
      obtain ⟨jm', s'⟩ := x
      dsimp only at hw ⊢
      obtain ⟨w', hw'⟩ := cellLoop_snd P nnt r (i + 1) jm' s'
      rw [hw', hw]
      exact ⟨w', rfl⟩

variable [Kraken.WellFormedLayout bs]

/-- Instructions 186-193 from any state with the parked registers, the entry `rsp` and DF,
    the result in `rax` and the final contents. -/
theorem finish {E : Ctx} (h : E.Ok) (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (r : Int) (st' : St) (d : MachineData)
    (z0 : d.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec) (z1 : d.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec)
    (z2 : d.zmms.zmm2 = vx E.s0.regs.r12.toBitVec) (z3 : d.zmms.zmm3 = vx E.s0.regs.r13.toBitVec)
    (z4 : d.zmms.zmm4 = vx E.s0.regs.r14.toBitVec) (z5 : d.zmms.zmm5 = vx E.s0.regs.r15.toBitVec)
    (hsp : d.regs.rsp = E.s0.regs.rsp) (hdf : d.df = E.s0.df)
    (hrax : d.regs.rax.toBitVec = BitVec.ofInt 64 r) (himg : E.Img st' d.dmem) :
    At 186 d (Final E ra r st') := by
  unfold At
  refine eventually_weaken _ _ _ _ ?_ (blk_ret d _ _ _ _ _ _ ra z0 z1 z2 z3 z4 z5
    (by rw [hsp, h.load_ret himg]; exact hret))
  rintro u ⟨hpc, hr, hm, hdf'⟩
  refine ⟨hpc, by rw [hr]; exact hrax, by rw [hr, hsp], ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr],
    by rw [hr], by rw [hr]⟩, by rw [hdf', hdf], by rw [hm]; exact himg⟩

/-- The routine's model-level contract. -/
theorem ctx_spec : CtxSpec := by
  intro E st st' r ra h hA hret himg hrun
  unfold run at hrun
  split at hrun
  case isFalse => simp at hrun
  rename_i hD
  have hn := h.n_lt
  split at hrun
  · cases hrun
  rename_i nnt s1 hs
  obtain ⟨hF, -, -⟩ := facts_of_scan hD hs
  have ht2 := hF.t2
  have h80 : Mem.loadInt E.s0.dmem (E.A + 80#64) 4 = some ((BitVec.ofInt 32 E.P.level).toNat : Int) := by
    rw [toNat_ofInt32']; exact h.f_level
  have h84 : Mem.loadInt E.s0.dmem (E.A + 84#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    rw [toNat_ofNat32_lt _ (by omega)]; exact h.f_n
  refine At.seq (blk_entry E.s0 E.A E.ptn E.lab E.w1 E.w2 (BitVec.ofInt 32 E.P.level) E.P.n hn hD.n_pos hA h.p_ptn
    h.p_lab h.p_w1 h.p_w2 h80 h84) ?_
  intro d0 hr0 hz0 hm0 hdf0
  rw [← hm0] at himg
  have z0 : d0.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec := by rw [hz0]
  have z1 : d0.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec := by rw [hz0]
  have z2 : d0.zmms.zmm2 = vx E.s0.regs.r12.toBitVec := by rw [hz0]
  have z3 : d0.zmms.zmm3 = vx E.s0.regs.r13.toBitVec := by rw [hz0]
  have z4 : d0.zmms.zmm4 = vx E.s0.regs.r14.toBitVec := by rw [hz0]
  have z5 : d0.zmms.zmm5 = vx E.s0.regs.r15.toBitVec := by rw [hz0]
  have z6 : d0.zmms.zmm6 = vx E.A := by rw [hz0]
  refine loop_scan h hD d0.regs d0.zmms d0.df _ (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (by rw [hr0])
    (by rw [hr0]) (by rw [hr0]) (by rw [hr0]) (nnt, s1) ?_ st d0 _ _ hs (by rw [hr0] <;> rfl) rfl rfl himg
  intro d1 a dx bx hd1 hz1 hdf1 himg1
  dsimp only at hd1 himg1
  refine At.seq (blk_scanned d1 nnt (by omega) (by rw [hd1] <;> rfl)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  rw [← hm2] at himg1
  have hsp2 : d2.regs.rsp = E.s0.regs.rsp := by rw [hr2, hd1, hr0] <;> rfl
  have hdi2 : d2.regs.rdi.toBitVec = E.A := by rw [hr2, hd1, hr0]; exact hA
  have hdf2' : d2.df = E.s0.df := by rw [hdf2, hdf1, hdf0]
  have hz2' : d2.zmms = d0.zmms := by rw [hz2, hz1]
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
  have hnnt : 0 < nnt := by omega
  obtain ⟨⟨⟨j, mc⟩, s3⟩, hcl⟩ : ∃ x, cellLoop E.P nnt nnt 0 (0, -1) (zero nnt 0 s1) = x := ⟨_, rfl⟩
  rw [hcl] at hrun
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hr_, hs_⟩ := hrun
  subst hr_; subst hs_
  -- the clear
  refine At.seq (blk_cells d2 E.A E.w3 E.w4 hdi2 (by rw [h.load_struct himg1 56 8 (by omega)]; exact h.p_w3)
    (by rw [h.load_struct himg1 64 8 (by omega)]; exact h.p_w4)) ?_
  intro d3 hr3 hz3 hm3 hdf3
  rw [← hm3] at himg1
  refine loop_zero h d3.regs d3.zmms d3.df _ (zero nnt 0 s1) nnt (by omega) (by rw [hr3] <;> rfl)
    (by rw [hr3] <;> rfl) (by rw [hr3, hr2, hd1] <;> rfl) ?_ (nnt - 1) 0 s1 d3 (by omega)
    (by rw [show nnt - 1 + 1 = nnt by omega]) (by rw [hr3] <;> rfl) rfl rfl himg1
  intro d4 hd4 hz4 hdf4 himg4
  -- the cell loop
  refine At.seq (blk_clinit d4 E.w3 E.P.n hn (by rw [hd4, hr3] <;> rfl) (by rw [hd4, hr3, hr2, hd1, hr0] <;> rfl)) ?_
  intro d5 hr5 hz5 hm5 hdf5
  rw [← hm5] at himg4
  obtain ⟨zs1, zs2, zs3, -⟩ := zero_spec nnt 0 s1
  have hF2 : Facts E.P nnt (zero nnt 0 s1) := by
    rw [show zero nnt 0 s1 = { zero nnt 0 s1 with w1 := s1.w1, w2 := s1.w2 } by rw [← zs1, ← zs2]]
    exact ⟨hF.t2, hF.st, hF.sz, hF.gd⟩
  have hw0 : ∀ c < nnt, (zero nnt 0 s1).w3 c = 0 := fun c hc => by rw [zs3]; rw [if_pos (by omega)]
  have hzz : d5.zmms = d0.zmms := by rw [hz5, hz4, hz3, hz2']
  have hC : Cl E nnt 0 (-1) 0 d5.regs := by
    constructor
    · rw [hr5, hd4, hr3]; exact hdi2
    · rw [hr5, hd4, hr3, hr2, hd1, hr0] <;> rfl
    · rw [hr5, hd4, hr3] <;> rfl
    · rw [hr5] <;> rfl
    · rw [hr5, hd4, hr3, hr2, hd1, hr0] <;> rfl
    · rw [hr5, hd4, hr3, hr2, hd1] <;> rfl
    · rw [hr5, hd4, hr3, hr2, hd1, hr0] <;> rfl
    · rw [hr5, hd4, hr3]; exact hsp2
    · rw [hr5] <;> rfl
    · rw [hr5] <;> rfl
    · rw [hr5] <;> rfl
    · omega
    · omega
    · exact hnnt
  refine loop_cl h d0.zmms d0.df _ nnt hD z6 hnnt ((j, mc), s3) ?_ nnt 0 (-1) 0 (zero nnt 0 s1) d5 (by omega) hF2 hw0
    hcl hC hzz (by rw [hdf5, hdf4, hdf3]; exact hdf2'.trans hdf0.symm) himg4
  intro d6 i' hC6 hz6 hdf6 himg6
  dsimp only at hC6 himg6
  -- the result
  obtain ⟨w, hw⟩ := cellLoop_snd E.P nnt nnt 0 (0, -1) (zero nnt 0 s1)
  rw [hcl] at hw
  dsimp only at hw
  have hjl := hC6.jlt
  obtain ⟨w0, w1⟩ := hF2.st j hjl
  have hx := h.load_w1 himg6 j (by omega)
  refine At.seq (blk_res d6 E.A E.w1 _ j hC6.rdi hC6.r15 (by rw [h.load_struct himg6 40 8 (by omega)]; exact h.p_w1)
    hx) ?_
  intro d7 hr7 hz7 hm7 hdf7
  have e1 : s3.w1 = (zero nnt 0 s1).w1 := by rw [hw]
  rw [← e1] at w0 w1
  rw [← hz6] at z0 z1 z2 z3 z4 z5
  rw [← hz7] at z0 z1 z2 z3 z4 z5
  exact finish h ra hret _ _ d7 z0 z1 z2 z3 z4 z5 (by rw [hr7]; exact hC6.rsp)
    (by rw [hdf7, hdf6]; exact hdf0)
    (by rw [hr7]; exact signExtend_ofInt32 _ (by omega) (by omega)) (by rw [hm7]; exact himg6)

/-- `bestcell_sg_core.S`, linked anywhere, implements `BestcellSgCore.onBytes`. -/
theorem bs_native : BsNative bs.toExecutable :=
  bs_native_of_ctx ctx_spec

end NautyVerified.Hybrid.BsAsm
