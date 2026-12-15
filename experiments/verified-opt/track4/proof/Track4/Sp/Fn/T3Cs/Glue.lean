import Track4.Sp.Fn.T3Cs.Scan
import Track4.Sp.Fn.T3Cs.Loop
import Track4.Sp.Fn.RefineSg.StartP

/-!
# `t3s_cs` in the process: `refine_sg`'s start through the filler

`chunk096` (`t3s_cs` at `0x40f1c0`) is `csProg` (`chunk096_eq`); `cxfer` moves a run of `csProg`
(any layout) to `sparseProg` at `csA k`, its addresses under `chunk096`'s own layout. The exits:
`csA 11 + -39075` is `nextelement` (`0x405940`), `csA 113 + -13876` is `refine_sg`'s 1210
(`0x40bcef`), `csA 63 + -17802` and `csA 111 + -17939` are its 175 (`0x40ad0b`); `refine_sg`'s
`call` at 136 lands at `csA 0` (`sA 137 + 17708 = 0x40f1c0`).

`cs_run`: from `refine_sg`'s 116, gcc's scan entry (`sc_entry`, 116-132) and the call (`sc_call`,
132-136) to `t3s_cs`, its entry (`cs_enter`, the dead word), then its scan (`cs_loop`, by
induction on `n - q.size` as gcc's `sc_loop`, with `nextelement`'s contract `sc_nx` at its
call), then either `refine_sg`'s empty-queue exit (1210) with `Cl`, or the CELLSTART init
(`cs_cells`) to `refine_sg`'s 175 with gcc's `S175`. gcc's own scan loop and CELLSTART loop
(`StartP.sc_step`..., `StartB.cs_run`) are no longer reached.
-/

namespace Track4.Sp.Fn.T3Cs

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Fn.RefineSg
open NautyVerified.Proofs.Sparse.Refine (queueStep)
open NautyVerified.Spec.SortC (iterF)

set_option maxRecDepth 100000

theorem chunk096_eq : chunk096 = csProg := by decide

/-- `t3s_cs`'s directive addresses (`chunk096`'s own layout at `0x40f1c0`). -/
noncomputable abbrev csA (k : Nat) : Int64 :=
  (letI := chunk096_layout; chunk096.toExecutable.addrOf k)

theorem csA_0 : csA 0 = 0x40f1c0 := by letI := chunk096_layout; decide
theorem csA_nx : csA 11 + -39075 = Fn.sparseNextelement := by
  apply Int64.toBitVec_inj.1
  rw [nextelement_bv]
  letI := chunk096_layout; decide
theorem csA_1210 : csA 113 + -13876 = sA 1210 := by
  rw [show sA 1210 = 0x40bcef by sgaval]
  letI := chunk096_layout; decide
theorem csA_175a : csA 63 + -17802 = sA 175 := by
  rw [show sA 175 = 0x40ad0b by sgaval]
  letI := chunk096_layout; decide
theorem csA_175b : csA 111 + -17939 = sA 175 := by
  rw [show sA 175 = 0x40ad0b by sgaval]
  letI := chunk096_layout; decide
theorem sA_cs : sA 137 + 17708 = csA 0 := by
  rw [csA_0]; sgaval

/-- **Transfer** a run of `csProg` (any layout) to `sparseProg`, at `csA`. -/
theorem cxfer (F : (Nat → Int64) → MachineState → Prop) (k : Nat) (s : MachineData)
    (h : ∀ [WellFormedLayout csProg],
      Eventually (step1 csProg.toExecutable) (F fun j => csProg.toExecutable.addrOf j)
        ⟨s, csProg.toExecutable.addrOf k⟩) :
    Eventually (step1 sparseProg.toExecutable) (F csA) ⟨s, csA k⟩ := by
  have key : ∀ (p : Program), p = csProg → ∀ [WellFormedLayout p],
      Eventually (step1 p.toExecutable) (F fun j => p.toExecutable.addrOf j)
        ⟨s, p.toExecutable.addrOf k⟩ := by
    intro p hp; subst hp; intro _; exact h
  exact chunk096_eventually' (@key chunk096 chunk096_eq chunk096_layout)

/-- **One turn of `t3s_cs`'s scan** in the process: from its head (6) through `nextelement` to
the head again (the result stored), or out (1210, or 19 for the CELLSTART init). -/
theorem cs_step {t : MachineData} {P : RP} {lab ptn : Array Nat} {active : VSet P.n}
    {numcells : Nat} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (k1210 : ∀ V s, Cl t P lab ptn active numcells V s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = #[] →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 1210⟩, os, none⟩)
    (k19 : ∀ V s q, S145 t P lab ptn active numcells V q s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = q → 0 < q.size → q.size ≤ P.n →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, csA 19⟩, os, none⟩)
    (q : Array Nat) (last : Option Nat) (V : BV) (s : MachineData) (hI : QInv active q last)
    (hH : ScanH t P lab ptn active numcells V q last s)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (kr : ∀ r, active.nextElem last = some r → ∀ V' s',
      ScanH t P lab ptn active numcells V' (q.push r) (some r) s' →
      RomInv sparseImage.romMem sparseBit 512 s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', csA 6⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, csA 6⟩, os, none⟩ := by
  have hle := hI.le
  have hn := hF.nm.nlt
  refine pro_lift (cxfer (fun A m => m.pc = A 11 + -39075 ∧
      NxK t P lab ptn active numcells V q last (A 11) m.data) 6 s
    fun {_} => cs_call t P lab ptn active numcells V q last s hH (by omega)) hrom ?_
  rintro ⟨s1, pc⟩ ⟨hpc, hK⟩ hrom1
  obtain rfl : pc = _ := hpc
  rw [csA_nx]
  have hpos : -1 ≤ NautyVerified.Spec.posOf last := by
    cases last <;> simp [NautyVerified.Spec.posOf]
  have hpos' : NautyVerified.Spec.posOf last < 64 * P.M := by
    have := hF.nm.nM
    cases hl : last with
    | none => simp [NautyVerified.Spec.posOf]; omega
    | some i => have := hI.lt i hl; simp [NautyVerified.Spec.posOf]; omega
  refine sc_nx hF hK hrom1 hpos hpos' fun s2 hR hrom2 => ?_
  refine pro_lift (cxfer (CsScanOut t P lab ptn active numcells q last) 11 s2
    fun {_} => cs_ret t P lab ptn active numcells V q last s2 hF hR
      (fun r hr => (q_some hI.l0 hI.l hI.fin hr).2.1) hI.le) hrom2 ?_
  rintro ⟨s3, pc3⟩ (⟨hpc, r, hr, V', hH'⟩ | ⟨hpc, hr, h0, V', hCl⟩ | ⟨hpc, hr, h0, V', hS⟩) hrom3
  · obtain rfl : pc3 = _ := hpc
    exact kr r hr V' s3 hH' hrom3
  · obtain rfl : pc3 = _ := hpc
    rw [csA_1210]
    refine k1210 V' s3 hCl hrom3 ?_
    rw [q_none hI.fin hr]
    exact Array.eq_empty_of_size_eq_zero h0
  · obtain rfl : pc3 = _ := hpc
    exact k19 V' s3 q hS hrom3 (q_none hI.fin hr) h0 hI.le

/-- **`t3s_cs`'s scan** in the process, from its head (6), by induction on `n - q.size`. -/
theorem cs_loop {t : MachineData} {P : RP} {lab ptn : Array Nat} {active : VSet P.n}
    {numcells : Nat} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (k1210 : ∀ V s, Cl t P lab ptn active numcells V s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = #[] →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 1210⟩, os, none⟩)
    (k19 : ∀ V s q, S145 t P lab ptn active numcells V q s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = q → 0 < q.size → q.size ≤ P.n →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, csA 19⟩, os, none⟩) :
    ∀ (f : Nat) (q : Array Nat) (last : Option Nat) (V : BV) (s : MachineData),
      P.n - q.size ≤ f → QInv active q last →
      ScanH t P lab ptn active numcells V q last s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, csA 6⟩, os, none⟩ := by
  intro f
  induction f with
  | zero =>
    intro q last V s hf hI hH hrom
    refine cs_step hF k1210 k19 q last V s hI hH hrom fun r hr => ?_
    have := (q_some hI.l0 hI.l hI.fin hr).2.1
    omega
  | succ f ih =>
    intro q last V s hf hI hH hrom
    refine cs_step hF k1210 k19 q last V s hI hH hrom fun r hr V' s' hH' hrom' => ?_
    have h := q_some hI.l0 hI.l hI.fin hr
    exact ih (q.push r) (some r) V' s' (by rw [Array.size_push]; omega)
      ⟨fun h => (nomatch h), fun i hi => by cases hi; rw [Array.size_push]; omega,
        fun i hi => by cases hi; exact h.1, h.2.2.2, by rw [Array.size_push]; omega⟩ hH' hrom'

/-- **`refine_sg`'s start through `t3s_cs`**: from 116 to the empty-queue exit (1210) or, the
queue `q` built and `CELLSTART` initialised, to 175 (`S175`). -/
theorem cs_run {t : MachineData} {P : RP} {lab ptn : Array Nat} {active : VSet P.n}
    {numcells : Nat} {V : BV} {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hO : ProOut t P lab ptn active numcells V s) (hnc : numcells < 2 ^ 31)
    (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (k1210 : ∀ V s, Cl t P lab ptn active numcells V s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = #[] →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 1210⟩, os, none⟩)
    (k175 : ∀ V s q, S175 t P lab ptn active numcells V q s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = q → 0 < q.size → q.size ≤ P.n →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 175⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 116⟩, os, none⟩ := by
  refine pro_lift (xfer (fun A m => m.pc = A 132 ∧
      ∃ V', ScanH t P lab ptn active numcells V' #[] none m.data) 116 (by omega) s
    fun {_} _ => sc_entry t P lab ptn active numcells V s hF hO hnc) hO.at_.mach.rom ?_
  rintro ⟨s1, pc⟩ ⟨hpc, V1, hH⟩ hrom1
  obtain rfl : pc = _ := hpc
  refine pro_lift (xfer (fun A m => m.pc = A 137 + 17708 ∧
      NxK t P lab ptn active numcells V1 #[] none (A 137) m.data) 132 (by omega) s1
    fun {_} _ => sc_call t P lab ptn active numcells V1 #[] none s1 hH (by decide)) hrom1 ?_
  rintro ⟨s2, pc⟩ ⟨hpc, hK⟩ hrom2
  obtain rfl : pc = _ := hpc
  rw [show ((fun j => sA (min j 1555)) 137 + 17708 : Int64) = csA 0 from sA_cs]
  refine pro_lift (cxfer (fun A m => m.pc = A 6 ∧
      ScanH t P lab ptn active numcells V1 #[] none m.data) 0 s2
    fun {_} => cs_enter t P lab ptn active numcells V1 #[] none _ s2 hK hrom2) hrom2 ?_
  rintro ⟨s3, pc⟩ ⟨hpc, hH3⟩ hrom3
  obtain rfl : pc = _ := hpc
  refine cs_loop hF k1210 ?_ P.n #[] none V1 s3 (Nat.sub_le _ _)
    ⟨fun _ => rfl, fun _ h => (nomatch h), fun _ h => (nomatch h), q_init active, Nat.zero_le _⟩
    hH3 hrom3
  intro V4 s4 q hS hrom4 hq hq0 hqn
  refine pro_lift (cxfer (CsT t P lab ptn active numcells q) 19 s4
    fun {_} => cs_cells t P lab ptn active numcells V4 q s4 hF hR hS) hrom4 ?_
  rintro ⟨s5, pc⟩ ⟨hpc, V5, h175⟩ hrom5
  have e : pc = sA 175 := by
    rcases hpc with h | h
    · exact h.trans csA_175a
    · exact h.trans csA_175b
  subst e
  exact k175 V5 s5 q h175 hrom5 hq hq0 hqn

end Track4.Sp.Fn.T3Cs
