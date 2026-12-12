import Track4.Fn.Refine.Step8

/-!
# `refine`'s step in the dense program: `SegStep`

The blocks of `Step1.lean` to `Step8.lean` and `memset`'s contract (`memset_cells_dense`, in the
dense program) between index 111 and index 112.

The dead branches: the `je` at index 102 (`0x407ee2`, `sp_97`: the scan ended past `split1`), the
`jae` at index 107 (`0x407efc`, `sp_103`: `workset < workset + 8 m`) and the `jle` at index 135
(`0x407f6e`, `sp_126`: `n > 0`).
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF setF_self setF_ne NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-! ## `chunk048`'s layout: the `rip` operands and the call's target -/

/-- Directive `k` of `refine` in `chunk048`'s layout. -/
noncomputable abbrev sp_A (k : Nat) : Int64 :=
  (letI := chunk048_WF; chunk048.toExecutable.addrOf k)

theorem sp_A_dA (k : Nat) (hk : k ≤ 709) : sp_A k = dA k := chunk048_addrOf k hk

set_option maxHeartbeats 0 in
theorem sp_rip : sp_Rip sp_A := by
  unfold sp_A
  rw [chunk048_exe]
  constructor <;> decide +kernel

theorem sp_memset_entry :
    (letI := chunk004_layout; chunk004.toExecutable.addrOf 0) = 0x401900 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem sp_call111 : sp_A 112 + -26132 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [chunk004_addrOf 0 (by decide), ← chunk004_addrOf' 0 (by decide), sp_memset_entry, sp_A,
    chunk048_exe]
  decide +kernel

/-- A block proof on `refineProg`, for any layout with the step's `rip` operands, holds in the
dense program with `chunk048`'s addresses. -/
theorem sp_lift {F : (Nat → Int64) → MachineState → Prop} {s : MachineData} {k : Nat}
    (h : ∀ [WellFormedLayout refineProg], sp_Rip (fun j => refineProg.toExecutable.addrOf j) →
      Eventually (step1 refineProg.toExecutable) (F fun j => refineProg.toExecutable.addrOf j)
        ⟨s, refineProg.toExecutable.addrOf k⟩) :
    Eventually (step1 denseProg.toExecutable) (F sp_A) ⟨s, sp_A k⟩ := by
  have key : ∀ (q : Program), q = refineProg → ∀ [WellFormedLayout q],
      sp_Rip (fun j => q.toExecutable.addrOf j) →
      Eventually (step1 q.toExecutable) (F fun j => q.toExecutable.addrOf j)
        ⟨s, q.toExecutable.addrOf k⟩ := by
    intro q hq; subst hq; intro _; exact h
  exact chunk048_eventually (@key chunk048 chunk048_eq chunk048_WF sp_rip)

/-! ## The nontrivial pass's entry -/

theorem sp_nt_in (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 e : Nat)
    (w : Nat → BitVec 64) (d : MachineData) (hrep : Rep P V st)
    (hfr : FrOk t P (sp_V2 V s1 st.longcode e).fr) (hce : e = Hex.GraphIso.Nauty.cellEnd st.ptn P.level s1)
    (hws : SetRep w P.M (Hex.GraphIso.Nauty.worksetOf P.n st.lab s1 e))
    (hm : d.dmem =⋆ Body P (sp_V3 P V s1 st.longcode e w)) (hmach : Mach t P d)
    (h13 : d.regs.r13.toBitVec = P.pS) (h12 : d.regs.r12.toBitVec = P.pB)
    (h15 : d.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) :
    NontrivIn t P (Hex.GraphIso.Nauty.worksetOf P.n st.lab s1
        (Hex.GraphIso.Nauty.cellEnd st.ptn P.level s1))
      (ntSt P.level s1 st) (sp_V3 P V s1 st.longcode e w) d := by
  refine ⟨⟨hmach, ?_, hm⟩, ⟨hrep.lab, hrep.ptn, hrep.nc, sp_setRep_erase hrep.act _ rfl, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, h13, h12, h15⟩
  · exact sp_frok_set (sp_frok_set (sp_frok_set (sp_frok_set hfr .s50 _ (by decide)) .s18 _
      (by decide)) .s78 _ (by decide)) .sa8 _ (by decide)
  · simp only [sp_V3, sp_W, ntSt, stepSt, ← hce, setF_self, BitVec.ofInt_toInt,
      setF_ne _ _ (show RF.s50 ≠ RF.sa8 by decide), setF_ne _ _ (show RF.s50 ≠ RF.s78 by decide),
      setF_ne _ _ (show RF.s50 ≠ RF.s18 by decide)]
  · simp only [sp_V3, sp_W, sp_V2, sp_V1, ntSt, stepSt,
      setF_ne _ _ (show RF.s70 ≠ RF.sa8 by decide), setF_ne _ _ (show RF.s70 ≠ RF.s78 by decide),
      setF_ne _ _ (show RF.s70 ≠ RF.s18 by decide), setF_ne _ _ (show RF.s70 ≠ RF.s50 by decide)]
    exact hrep.hint
  · simp only [sp_V3, sp_W, sp_V2, sp_V1, ntSt, stepSt,
      setF_ne _ _ (show RF.s98 ≠ RF.sa8 by decide), setF_ne _ _ (show RF.s98 ≠ RF.s78 by decide),
      setF_ne _ _ (show RF.s98 ≠ RF.s18 by decide), setF_ne _ _ (show RF.s98 ≠ RF.s50 by decide)]
    exact hrep.maxpos
  · rw [← hce]; exact hws
  · simp only [sp_V3, setF_self, setF_ne _ _ (show RF.s18 ≠ RF.sa8 by decide),
      setF_ne _ _ (show RF.s18 ≠ RF.s78 by decide)]
    rfl
  · simp only [sp_V3, setF_self, setF_ne _ _ (show RF.s78 ≠ RF.sa8 by decide),
      BitVec.ofInt_toInt]
  · simp only [sp_V3, setF_self, BitVec.ofInt_toInt]

/-! ## `SegStep` -/

set_option maxHeartbeats 4000000 in
/-- **`L407e81` to the passes**: `SegStep`. -/
theorem segStep : SegStep := by
  intro t P ctx st s1 V s hF hat hrep hsti hnc hs1 h14 hdx hcx hax h15
  have hn := hF.nlt
  refine eventually_trans _ _ _ _ (xfer (sp_Post76 t P st V s1) 76 (by omega) s
    fun {_} => sp_76 t P ctx st s1 V s hF hat hrep hsti hs1 h14 hdx hcx hax h15) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hce, V1, hin⟩ | ⟨hpc, hsc⟩)
  · obtain rfl : pc = dA 493 := hpc
    exact .done _ (Or.inl ⟨rfl, hce, V1, hin⟩)
  obtain rfl : pc = dA 91 := hpc
  refine eventually_trans _ _ _ _ (xfer (fun A st' => st'.pc = A 97 ∧
      ∃ e, sp_Exit t P st V s1 e st'.data) 91 (by omega) d
    fun {_} => sp_scan t P ctx st V s1 hF hsti _ s1 d rfl hsc) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, e, hex⟩
  obtain rfl : pc2 = dA 97 := hpc2
  refine eventually_trans _ _ _ _ (xfer (fun A st' => st'.pc = A 103 ∧
      sp_N103 t P st V s1 e st'.data) 97 (by omega) d2
    fun {_} => sp_97 t P ctx st V s1 e d2 hF hrep hsti hex) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc3, hN⟩
  obtain rfl : pc3 = dA 103 := hpc3
  -- `EMPTYSET(workset)`: to `memset`'s entry
  have h103 := sp_lift (F := fun A st' => st'.pc = A 112 + -26132 ∧
      sp_Call t P (sp_V2 V s1 st.longcode e) (A 112) st'.data ∧ sp_Keep P s1 e st'.data)
    (s := d3) (k := 103) fun {_} hrip => sp_103 t P ctx st V s1 e d3 hF hrip hN
  rw [sp_A_dA 103 (by omega)] at h103
  refine eventually_trans _ _ _ _ h103 ?_
  rintro ⟨d4, pc4⟩ ⟨hpc4, hC, hK⟩
  obtain rfl : pc4 = _ := hpc4.trans sp_call111
  have hcall : SysV.Call 0 (CellsAt 8 P.pS (words (sp_V2 V s1 st.longcode e).ws) P.M ⋆
      (Owned 24 (P.r - 280#64) ⋆ sp_R9 P (sp_V2 V s1 st.longcode e))) (sp_A 112) d4 := by
    refine ⟨?_, hC.df, hC.mem⟩
    show d4.regs.rsp.toBitVec.toNat % 16 = 8
    have hal : t.regs.rsp.toBitVec.toNat % 16 = 8 := hF.al
    rw [hC.rsp, BitVec.toNat_sub, hF.r]
    simp only [BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt
    omega
  refine eventually_trans _ _ _ _ (memset_cells_dense 8 P.M P.pS _ _ (sp_A 112) d4 hcall hC.rdi
    hC.rsi hC.rdx (by have := hF.Mlt; omega) bitTbl 512 hC.absent) ?_
  rintro ⟨d5, pc5⟩ ⟨hpc5, ⟨hrsp5, hdf5, hsv, hm5⟩, -, hrom5, habs5⟩
  obtain rfl : pc5 = sp_A 112 := hpc5
  rw [sp_A_dA 112 (by omega)]
  -- back from `memset`
  have hm5' : d5.dmem =⋆ Body P (sp_W V s1 st.longcode e (fun _ => 0#64)) :=
    sp_ret_body _ hC.rsp hm5
  have hmach5 : Mach t P d5 :=
    ⟨by rw [hrsp5, hC.rsp]; bv_omega, hdf5, by rw [hrom5, hC.rom], habs5⟩
  have hK5 : sp_Keep P s1 e d5 := ⟨by rw [hsv.1]; exact hK.rbx, by rw [hsv.2.2.1]; exact hK.r12,
    by rw [hsv.2.2.2.1]; exact hK.r13, by rw [hsv.2.2.2.2.1]; exact hK.r14,
    by rw [hsv.2.1]; exact hK.rbp, by rw [hsv.2.2.2.2.2]; exact hK.r15⟩
  refine eventually_trans _ _ _ _ (xfer (fun A st' => st'.pc = A 114 ∧
      sp_Or t P st V s1 e s1 (fun _ => 0#64) st'.data) 112 (by omega) d5
    fun {_} => sp_112 t P ctx st V s1 e d5 hF hN.at_.fr hmach5 hm5' hK5 hN.lt) ?_
  rintro ⟨d6, pc6⟩ ⟨hpc6, hO⟩
  obtain rfl : pc6 = dA 114 := hpc6
  -- the splitter cell into `workset`
  refine eventually_trans _ _ _ _ (xfer (fun A st' => st'.pc = A 126 ∧
      ∃ w', sp_O126 t P st V s1 e w' st'.data) 114 (by omega) d6
    fun {_} => sp_or t P ctx st V s1 e hF hrep hsti hN.en hN.lt _ s1 _ d6 rfl hO) ?_
  rintro ⟨d7, pc7⟩ ⟨hpc7, w', hO7⟩
  obtain rfl : pc7 = dA 126 := hpc7
  -- `MASH(longcode, split2 - split1 + 1)` and the nontrivial pass's set-up
  have h126 := sp_lift (F := fun A st' => st'.pc = A 143 ∧
      (st'.data.dmem =⋆ Body P (sp_V3 P V s1 st.longcode e w')) ∧ Mach t P st'.data ∧
      st'.data.regs.r13.toBitVec = P.pS ∧ st'.data.regs.r12.toBitVec = P.pB ∧
      st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (s := d7) (k := 126) fun {_} hrip => sp_126 t P ctx st V s1 e w' d7 hF hrip hsti hN.en hN.lt
      hN.at_.fr hO7
  rw [sp_A_dA 126 (by omega)] at h126
  refine eventually_weaken _ _ _ _ ?_ h126
  rintro ⟨d8, pc8⟩ ⟨hpc8, hm8, hmach8, h138, h128, h158⟩
  refine Or.inr ⟨hpc8.trans (sp_A_dA 143 (by omega)), ?_, _,
    sp_nt_in t P st V s1 e w' d8 hrep hN.at_.fr hN.ce hO7.ws hm8 hmach8 h138 h128 h158⟩
  have := hN.lt; have := hN.ce; omega

end Track4.Fn.RefineP
