import Track4.Fn.Refine.NontrivB2

/-!
# The nontrivial pass, `L407fa0` to `L408436`

One cell (`nz_cell_dense`): its head (`nz_partA`, in `refineProg`), the member loop (`nt_mloop`,
in the dense program) and its tail (`nz_partB`: `nz_eqc` or `nz_nec`). The pass is the induction
over the cells (`nz_loop`), with `NzS` tracking HexGraphIso's `refineNontrivial.go`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt nontrivialCell cells cellEnd countsOf)
open Track4.Fn.Refine1.Place (cmin cmax)

section
variable [WellFormedLayout refineProg]

/-- **Part B**: from `L4081cb` (after the member loop) to the next cell or the pass's end. -/
theorem nz_partB (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n)
    (st0 R stc : RefineSt P.n) (c e : Nat) (V0 V : BV) (s0 s : MachineData)
    (hF : Fixed t P ctx) (hM : NzM t P ctx W st0 R stc c e V0 s0) (h0n : st0.numcells < P.n)
    (hL : MLI t P V0 (countsOf ctx stc.lab W c e) c (e - c) V s) :
    Eventually (step1 refineProg.toExecutable)
      (NzPost t P ctx W st0 stc c fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 295⟩ := by
  have hce := hM.ce
  have hen := hM.en
  have hlen := nt_countsOf_length ctx stc.lab W c e
  have hlast : e - c + 1 = (countsOf ctx stc.lab W c e).length := by rw [hlen]; omega
  have hne : countsOf ctx stc.lab W c e ≠ [] := by rw [← List.length_pos_iff, hlen]; omega
  have hB : cmax (countsOf ctx stc.lab W c e) ≤ P.n :=
    Track4.Fn.Refine1.Place.cmax_le hne (fun o => nt_cs_le hM.C o)
  refine nt_e295 P V (cmin (countsOf ctx stc.lab W c e)) (cmax (countsOf ctx stc.lab W c e)) e c s _
    hL.mem hL.mach.rsp hF.nlt (Track4.Fn.Refine1.Place.cmin_le_cmax hne) hB hen (by omega)
    (by rw [hL.fr .s08 (by decide) (by decide) (by decide) (by decide)]; exact hM.C.f08)
    (by rw [hL.fr .s74 (by decide) (by decide) (by decide) (by decide)]; exact hM.f74)
    (by rw [hL.fr .s18 (by decide) (by decide) (by decide) (by decide)]; exact hM.f18)
    (by have := hL.r12; rwa [NautyVerified.Spec.pmin_last hlast] at this)
    (by have := hL.rcx; rwa [NautyVerified.Spec.pmax_last hlast] at this)
    (fun heq s1 hE => nz_eqc t P ctx W st0 R stc c e V0 V s0 s s1 hF hM hL hE heq)
    (fun hlt s1 hE hrax hr8 => nz_nec t P ctx W st0 R stc c e V0 V s0 s s1 hF hM h0n hL hE hlt hrax hr8)

end

/-- **One cell** of the nontrivial pass, in the dense program. -/
theorem nz_cell_dense (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n)
    (st0 R stc : RefineSt P.n) (c : Nat) (V : BV) (s : MachineData) (hF : Fixed t P ctx)
    (hS : NzS P ctx W st0 R c stc) (hc : c < P.n) (h0 : StI P st0) (h0n : st0.numcells < P.n)
    (hN : NzC t P W stc c V s) :
    Eventually (step1 denseProg.toExecutable)
      (NzPost t P ctx W st0 stc c fun j => dA (min j 709)) ⟨s, dA 143⟩ := by
  refine eventually_trans _ _ _ _ (xfer (NzPA t P ctx W st0 R stc c) 143 (by omega) s
    fun {_} => nz_partA t P ctx W st0 R stc c V s hF hS hc h0 h0n hN) ?_
  rintro ⟨d1, pc1⟩ (⟨hpc, V0, hM⟩ | hpost)
  · obtain rfl : pc1 = dA 217 := hpc
    have hce := hM.ce
    refine eventually_trans _ _ _ _ (nt_mloop t P ctx W stc.lab V0 _ c _ hM.C _ 0 V0 d1 rfl
      (by omega) hM.I) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, V', hL⟩
    obtain rfl : pc2 = dA 295 := hpc2
    exact xfer (NzPost t P ctx W st0 stc c) 295 (by omega) d2
      fun {_} => nz_partB t P ctx W st0 R stc c _ V0 V' d1 d2 hF hM h0n hL
  · exact .done _ hpost

/-- **The cell walk**: from the cell starting at `c` to the pass's end. -/
theorem nz_loop (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n)
    (st0 R : RefineSt P.n) (hF : Fixed t P ctx) (h0 : StI P st0) (h0n : st0.numcells < P.n) :
    ∀ d c (stc : RefineSt P.n) (V : BV) (s : MachineData), P.n - c = d → c < P.n →
      NzS P ctx W st0 R c stc → NzC t P W stc c V s →
      Eventually (step1 denseProg.toExecutable)
        (fun st' => st'.pc = dA 458 ∧ ∃ V, Out t P R V st'.data) ⟨s, dA 143⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro c stc V s hd hc hS hN
  have hce := (nz_cell hS hc h0).1
  have hS' := nz_next hS hc h0 hF.levlt
  refine eventually_trans _ _ _ _ (nz_cell_dense t P ctx W st0 R stc c V s hF hS hc h0 h0n hN) ?_
  rintro ⟨d1, pc1⟩ ⟨V', hN', (⟨hpc, hlt⟩ | ⟨hpc, hge⟩)⟩
  · obtain rfl : pc1 = dA 143 := hpc
    exact ih _ (by omega) _ _ _ _ rfl hlt hS' hN'
  · obtain rfl : pc1 = dA 458 := hpc
    obtain ⟨hR, hI⟩ := nz_end hS' hge h0n
    subst hR
    exact .done _ ⟨rfl, V', ⟨hN'.at_, hN'.rep, hI, hN'.r15⟩⟩

/-- **The nontrivial pass, `L407fa0` to `L408436`**: HexGraphIso's `refineNontrivial.go`. -/
theorem segNontrivial : SegNontrivial := by
  intro t P ctx st W V s hF hN hI h0
  exact nz_loop t P ctx W st _ hF hI h0 _ 0 st V s rfl hF.n0 (nz_s0 ctx W st hI) (nz_start hN)

end Track4.Fn.RefineP
