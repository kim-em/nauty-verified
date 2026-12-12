import Track4.Fn.Refine.Prologue2
import Track4.Fn.Refine.PrologueCall
import Track4.Fn.Refine.PrologueMem

/-!
# `refine`'s prologue, `0x407d10` to `L407df6` (`SegPrologue`)

The block lemmas of `Prologue1.lean` and `Prologue2.lean` chained in the process through the
contracts of `free` and `nauty_zalloc` (`PrologueCall.lean`), one `DYNALLOC1` at a time, and the
memory at `L407df6` cut into the body's (`PrologueMem.lean`).

`alloc_error` (`0x4087a8`, directive 695) is not reached: the `je`s at 25 and 42 are not taken
(`pr_s23`, `pr_s40`) and the `jne` at 692 is (`pr_s690`), since `nauty_zalloc` returns a non-null
block.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList DynBlock)
open Track4.RefineC (StackArgs)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- A block proof on `refineProg`, run in the process. -/
theorem pr_run {F : (Nat → Int64) → MachineState → Prop} {s : MachineData} {k : Nat} {os : OS}
    {Q : Proc → Prop}
    (h : ∀ [WellFormedLayout refineProg], pr_Rip (fun j => refineProg.toExecutable.addrOf j) →
      Eventually (step1 refineProg.toExecutable) (F fun j => refineProg.toExecutable.addrOf j)
        ⟨s, refineProg.toExecutable.addrOf k⟩)
    (hk : ∀ m, F pr_A m → Eventually (Proc.step denseImage) Q ⟨m, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, pr_A k⟩, os, none⟩ :=
  lift (img := denseImage) (by rw [denseImage_exe]; exact pr_lift h) hk

theorem pr_PM_mono {P : RP} {fr : RF → Int} {nb : NaugraphF → Int} {G G' : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ pr_PM P fr nb G) (k : ∀ m', G m' → G' m') : m =⋆ pr_PM P fr nb G' :=
  sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) k h) h) h) h) h

section Stages
variable {t : MachineData} {P : RP} {X : Mem 64 → Prop} {os : OS} {Q : Proc → Prop}

/-- **`workperm`'s `DYNALLOC1`**, from the entry to `L407d85` (index 26). -/
theorem pr_st1 {nb : NaugraphF → Int} {b : RF → Int} (hn : P.n < 2 ^ 30) (hn0 : 0 < P.n)
    (hr : P.r = t.regs.rsp.toBitVec) (hal : P.r.toNat % 16 = 8)
    (hm : t.dmem =⋆ pr_PM P b nb (pr_WZ nb ⋆ (Junk ⋆ X))) (hF : pr_Regs t P)
    (hk : ∀ s fr nb', pr_B t P fr nb' (pr_WZ nb' ⋆ (Junk ⋆ X)) s → (P.n : Int) ≤ nb' .workpermSz →
      (∀ f, f ≠ .workpermSz → f ≠ .workperm → nb' f = nb f) →
      Eventually (Proc.step denseImage) Q ⟨⟨s, pr_A 26⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨t, pr_A 0⟩, os, none⟩ := by
  have hc : pr_Cap (nb .workpermSz) := pr_cap_of (by decide) (pr_wz_facts hm).2.1
  have hz : ∀ m, pr_Z1 t P nb (pr_WZ nb ⋆ (Junk ⋆ X)) pr_A m →
      Eventually (Proc.step denseImage) Q ⟨m, os, none⟩ := by
    rintro ⟨s, pc⟩ ⟨hpc, fr, hK, hrdi⟩
    obtain rfl : pc = _ := hpc
    rw [pr_call22]
    refine pr_zal (4 * P.n) hK hal ?_ (by omega) fun s' p hB hrax hp0 hp1 => ?_
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hrdi, BitVec.toNat_ofNat]; omega
    refine pr_run (F := fun A m => m.pc = A 26 ∧ pr_B t P fr
        (setF (setF nb .workpermSz P.n) .workperm p)
        (Zeros (4 * P.n) (BitVec.ofNat 64 p) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X))) m.data)
      (fun hrip => pr_s23 t P _ _ hrip fr s' p hB hrax hp0 (by omega)) ?_
    rintro ⟨s'', pc''⟩ ⟨hpc, hB'⟩
    obtain rfl : pc'' = _ := hpc
    refine hk s'' fr _ ⟨hB'.rsp, hB'.df, pr_PM_mono hB'.mem fun _ h => pr_gW (by omega) h,
      hB'.sv, hB'.ar⟩ (by simp [setF]) (by intro f h1 h2; simp [setF, h1, h2])
  refine pr_run (F := pr_O1 t P nb (pr_WZ nb ⋆ (Junk ⋆ X)))
    (fun hrip => pr_s0 t P nb _ hrip hn hr b hm hF hc) ?_
  rintro ⟨s, pc⟩ (⟨hpc, fr, hB, hle⟩ | ⟨hpc, fr, hK, hrbx⟩ | hZ)
  · obtain rfl : pc = _ := hpc
    exact hk s fr nb hB hle fun _ _ _ => rfl
  · obtain rfl : pc = _ := hpc
    rw [pr_call703]
    refine pr_fre hK hal fun s' hB hrbx' => ?_
    exact pr_run (F := pr_Z1 t P nb _)
      (fun hrip => pr_s704 t P nb _ hrip hn fr s' hB (by rw [hrbx']; exact hrbx)) hz
  · exact hz _ hZ

/-- **`workset`'s `DYNALLOC1`**, from `L407d85` (index 26) to `L407dd9` (index 43). -/
theorem pr_st2 {nb : NaugraphF → Int} {fr : RF → Int} {s : MachineData} (hM : P.M < 2 ^ 25)
    (hM0 : 0 < P.M) (hal : P.r.toNat % 16 = 8) (hB : pr_B t P fr nb (pr_WZ nb ⋆ (Junk ⋆ X)) s)
    (hk : ∀ s fr' nb', pr_B t P fr' nb' (pr_WZ nb' ⋆ (Junk ⋆ X)) s → pr_Mf P fr' →
      (P.M : Int) ≤ nb' .worksetSz → (∀ f, f ≠ .worksetSz → f ≠ .workset → nb' f = nb f) →
      Eventually (Proc.step denseImage) Q ⟨⟨s, pr_A 43⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, pr_A 26⟩, os, none⟩ := by
  have hc : pr_Cap (nb .worksetSz) := pr_cap_of (by decide) (pr_wz_facts hB.mem).2.2
  have hz : ∀ m, pr_Z2 t P nb (pr_WZ nb ⋆ (Junk ⋆ X)) pr_A m →
      Eventually (Proc.step denseImage) Q ⟨m, os, none⟩ := by
    rintro ⟨s, pc⟩ ⟨hpc, fr, hK, hMf, hrdi⟩
    obtain rfl : pc = _ := hpc
    rw [pr_call39]
    refine pr_zal (8 * P.M) hK hal ?_ (by omega) fun s' p hB hrax hp0 hp1 => ?_
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hrdi, BitVec.toNat_ofNat]; omega
    refine pr_run (F := fun A m => m.pc = A 43 ∧ pr_B t P fr
        (setF (setF nb .worksetSz P.M) .workset p)
        (Zeros (8 * P.M) (BitVec.ofNat 64 p) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X))) m.data)
      (fun hrip => pr_s40 t P _ _ hrip fr s' p hB hrax hp0 (by omega)) ?_
    rintro ⟨s'', pc''⟩ ⟨hpc, hB'⟩
    obtain rfl : pc'' = _ := hpc
    refine hk s'' fr _ ⟨hB'.rsp, hB'.df, pr_PM_mono hB'.mem fun _ h => pr_gS (by omega) h,
      hB'.sv, hB'.ar⟩ hMf (by simp [setF]) (by intro f h1 h2; simp [setF, h1, h2])
  refine pr_run (F := pr_O2 t P nb (pr_WZ nb ⋆ (Junk ⋆ X)))
    (fun hrip => pr_s26 t P nb _ hrip hM fr s hB hc) ?_
  rintro ⟨s, pc⟩ (⟨hpc, fr, hB, hMf, hle⟩ | ⟨hpc, fr, hK, hMf⟩ | hZ)
  · obtain rfl : pc = _ := hpc
    exact hk s fr nb hB hMf hle fun _ _ _ => rfl
  · obtain rfl : pc = _ := hpc
    rw [pr_call707]
    refine pr_fre hK hal fun s' hB _ => ?_
    exact pr_run (F := pr_Z2 t P nb _) (fun hrip => pr_s708 t P nb _ hrip hM fr s' hB hMf) hz
  · exact hz _ hZ

/-- **`bucket`'s `DYNALLOC1`**, from `L407dd9` (index 43) to `L407df6` (index 50). -/
theorem pr_st3 {nb : NaugraphF → Int} {fr : RF → Int} {s : MachineData} (hn : P.n < 2 ^ 30)
    (hal : P.r.toNat % 16 = 8) (hB : pr_B t P fr nb (pr_WZ nb ⋆ (Junk ⋆ X)) s)
    (hMf : pr_Mf P fr)
    (hk : ∀ s fr' nb', pr_B t P fr' nb' (pr_WZ nb' ⋆ (Junk ⋆ X)) s → pr_Mf P fr' →
      (P.n : Int) + 2 ≤ nb' .bucketSz → (∀ f, f ≠ .bucketSz → f ≠ .bucket → nb' f = nb f) →
      Eventually (Proc.step denseImage) Q ⟨⟨s, pr_A 50⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Q ⟨⟨s, pr_A 43⟩, os, none⟩ := by
  have hc : pr_Cap (nb .bucketSz) := pr_cap_of (by decide) (pr_wz_facts hB.mem).1
  have hz : ∀ m, pr_Z3 t P nb (pr_WZ nb ⋆ (Junk ⋆ X)) pr_A m →
      Eventually (Proc.step denseImage) Q ⟨m, os, none⟩ := by
    rintro ⟨s, pc⟩ ⟨hpc, fr, hK, hMf, hrdi⟩
    obtain rfl : pc = _ := hpc
    rw [pr_call689]
    refine pr_zal (4 * (P.n + 2)) hK hal ?_ (by omega) fun s' p hB hrax hp0 hp1 => ?_
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hrdi, BitVec.toNat_ofNat]; omega
    refine pr_run (F := fun A m => m.pc = A 50 ∧ pr_B t P fr
        (setF (setF nb .bucketSz ((P.n : Int) + 2)) .bucket p)
        (Zeros (4 * (P.n + 2)) (BitVec.ofNat 64 p) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X))) m.data)
      (fun hrip => pr_s690 t P _ _ hrip fr s' p hB hrax hp0 (by omega)) ?_
    rintro ⟨s'', pc''⟩ ⟨hpc, hB'⟩
    obtain rfl : pc'' = _ := hpc
    refine hk s'' fr _ ⟨hB'.rsp, hB'.df, pr_PM_mono hB'.mem fun _ h => pr_gB (by omega) h,
      hB'.sv, hB'.ar⟩ hMf (by simp [setF]) (by intro f h1 h2; simp [setF, h1, h2])
  refine pr_run (F := pr_O3 t P nb (pr_WZ nb ⋆ (Junk ⋆ X)))
    (fun hrip => pr_s43 t P nb _ hrip hn fr s hB hMf hc) ?_
  rintro ⟨s, pc⟩ (⟨hpc, fr, hB, hMf, hle⟩ | ⟨hpc, fr, hK, hMf, hrbx⟩ | hZ)
  · obtain rfl : pc = _ := hpc
    exact hk s fr nb hB hMf hle fun _ _ _ => rfl
  · obtain rfl : pc = _ := hpc
    rw [pr_call699]
    refine pr_fre hK hal fun s' hB hrbx' => ?_
    exact pr_run (F := pr_Z3 t P nb _)
      (fun hrip => pr_s700 t P nb _ hrip hn fr s' hB hMf (by rw [hrbx']; exact hrbx)) hz
  · exact hz _ hZ

/-- Where the prologue ends: `L407df6`, the three blocks big enough. -/
def pr_End (t : MachineData) (P : RP) (X : Mem 64 → Prop) (dnSz dn : Int) (os : OS)
    (σ : Proc) : Prop :=
  σ.os = os ∧ σ.exit = none ∧ σ.m.pc = dA 50 ∧ ∃ fr nb,
    pr_B t P fr nb (pr_WZ nb ⋆ (Junk ⋆ X)) σ.m.data ∧ pr_Mf P fr ∧
    (P.n : Int) ≤ nb .workpermSz ∧ (P.M : Int) ≤ nb .worksetSz ∧ (P.n : Int) + 2 ≤ nb .bucketSz ∧
    nb .dnworkSz = dnSz ∧ nb .dnwork = dn

/-- **The prologue in the process**, from the entry to `L407df6`. -/
theorem pr_core {nb : NaugraphF → Int} {b : RF → Int} {dnSz dn : Int} (hn : P.n < 2 ^ 30)
    (hn0 : 0 < P.n) (hM : P.M < 2 ^ 25) (hM0 : 0 < P.M) (hr : P.r = t.regs.rsp.toBitVec)
    (hal : P.r.toNat % 16 = 8) (hm : t.dmem =⋆ pr_PM P b nb (pr_WZ nb ⋆ (Junk ⋆ X)))
    (hF : pr_Regs t P) (hd1 : nb .dnworkSz = dnSz) (hd2 : nb .dnwork = dn) :
    Eventually (Proc.step denseImage) (pr_End t P X dnSz dn os) ⟨⟨t, denseRefine⟩, os, none⟩ := by
  rw [show denseRefine = pr_A 0 from (pr_A_dA 0 (by omega)).symm]
  refine pr_st1 hn hn0 hr hal hm hF fun s1 fr1 nb1 hB1 hW1 hf1 => ?_
  refine pr_st2 hM hM0 hal hB1 fun s2 fr2 nb2 hB2 hMf2 hS2 hf2 => ?_
  refine pr_st3 hn hal hB2 hMf2 fun s3 fr3 nb3 hB3 hMf3 hK3 hf3 => ?_
  refine .done _ ⟨rfl, rfl, pr_A_dA 50 (by omega), fr3, nb3, hB3, hMf3, ?_, ?_, hK3, ?_, ?_⟩
  · rw [hf3 _ (by decide) (by decide), hf2 _ (by decide) (by decide)]; exact hW1
  · rw [hf3 _ (by decide) (by decide)]; exact hS2
  · rw [hf3 _ (by decide) (by decide), hf2 _ (by decide) (by decide),
      hf1 _ (by decide) (by decide)]; exact hd1
  · rw [hf3 _ (by decide) (by decide), hf2 _ (by decide) (by decide),
      hf1 _ (by decide) (by decide)]; exact hd2

end Stages

/-- A block's address as a `ptr`. -/
theorem pr_ptr {p : Int} (h0 : 0 ≤ p) (h1 : p < 2 ^ 64) : p = ptr (BitVec.ofInt 64 p) := by
  simp only [ptr, BitVec.toNat_ofInt]; omega

/-- **The prologue, `0x407d10` to `L407df6`.** -/
theorem segPrologue : SegPrologue := by
  intro d hd n ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra os
    t Q hpre hk
  obtain ⟨⟨hal, hdf, hmem⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hrom, habs, hRP⟩ := hpre
  have hn : n < 2 ^ 30 := by have := hRP.nlt; omega
  have hM : M < 2 ^ 25 := by have := hRP.Mlt; omega
  obtain ⟨hlt, hrows, cnt, aw, b, nb, hact, hd1, hd2, hm⟩ :=
    pr_entry d hd ctx g gw M pl pp pnc pcnt pact pcode (RefineC.initSt lab ptn active numcells)
      dnSz dn R ra _ _ hn hmem
  have core := pr_core (os := os)
    (P := mkP n M level t ra g gw pl pp pnc pcnt pact pcode 0 0 0 nb emp)
    (X := pr_Y d M t.regs.rsp.toBitVec ra g gw pl pp pnc pcnt pact pcode
      (RefineC.initSt lab ptn active numcells) cnt aw R)
    hn hRP.n0 hM hRP.M0 rfl hal hm ⟨hdf, hrdi, hrsi, hrdx, hr8, hr9, hrcx⟩ hd1 hd2
  have hb : InRom denseImage.romMem bitTbl 512 := RomCells.inRom dense_bitTbl
  refine eventually_trans _ _ _ _ (eventually_romInv hb core ⟨hrom, habs⟩) ?_
  rintro ⟨⟨s, pc⟩, os', ex⟩ ⟨⟨e1, e2, e3, fr, nb', hB, hMf, hW, hS, hBk, hd1', hd2'⟩, hrom', habs'⟩
  obtain rfl : os' = os := e1
  obtain rfl : ex = none := e2
  obtain rfl : pc = dA 50 := e3
  change (n : Int) ≤ nb' .workpermSz at hW
  change (M : Int) ≤ nb' .worksetSz at hS
  change (n : Int) + 2 ≤ nb' .bucketSz at hBk
  obtain ⟨fB, fW, fS⟩ := pr_wz_facts hB.mem
  obtain ⟨vs, vw, vb, hbody⟩ := pr_body d n M level t ra g gw pl pp pnc pcnt pact pcode
    (RefineC.initSt lab ptn active numcells) cnt aw R fr nb' s.dmem hRP.n0 hRP.M0 hW hS hBk hB.mem
  have hn0 := hRP.n0
  have hM0 := hRP.M0
  have hW' := fW
  have hS' := fS
  have hB' := fB
  obtain ⟨-, hW0 | ⟨hW1, hW2⟩⟩ := hW'
  · omega
  obtain ⟨-, hS0 | ⟨hS1, hS2⟩⟩ := hS'
  · omega
  obtain ⟨-, hB0 | ⟨hB1, hB2⟩⟩ := hB'
  · omega
  have pW : nb' .workperm = ptr (BitVec.ofInt 64 (nb' .workperm)) := pr_ptr hW1 (by omega)
  have pS : nb' .workset = ptr (BitVec.ofInt 64 (nb' .workset)) := pr_ptr hS1 (by omega)
  have pB : nb' .bucket = ptr (BitVec.ofInt 64 (nb' .bucket)) := pr_ptr hB1 (by omega)
  have pS8 : (BitVec.ofInt 64 (nb' .workset)).toNat + 8 * M ≤ 2 ^ 47 := by
    rw [BitVec.toNat_ofInt]
    have : (nb' .worksetSz).toNat ≥ M := by omega
    have : 8 * M ≤ 8 * (nb' .worksetSz).toNat := by omega
    omega
  have hbit : RomCells 8 bitTbl bitsU 64 t.rom := by rw [hrom]; exact dense_bitTbl
  exact hk (BitVec.ofInt 64 (nb' .workperm)) (BitVec.ofInt 64 (nb' .workset))
    (BitVec.ofInt 64 (nb' .bucket)) nb' (pr_Other d n M t.regs.rsp.toBitVec nb' R)
    ⟨fr, arrInt (RefineC.initSt lab ptn active numcells).lab,
      arrInt (RefineC.initSt lab ptn active numcells).ptn,
      (RefineC.initSt lab ptn active numcells).numcells, cnt, aw,
      fun i => BitVec.ofInt 64 (vs i), vw, vb⟩ s
    ⟨rfl, hRP.n0, hRP.nlt, hRP.nM, hRP.M0, hRP.Mlt, hRP.levlt, hrows, pW, pS, pB, pS8, hbit, hal⟩
    ⟨⟨hB.rsp, hB.df, hrom'.trans hrom.symm, habs'⟩, hB.sv,
      ⟨hB.ar.g, hB.ar.lab, hB.ar.ptn, hB.ar.level, hB.ar.nc, hB.ar.cnt, hMf⟩, hbody,
      fun _ _ => rfl, fun _ _ => rfl, rfl, hact⟩
    (pr_close d hd hlt ctx M level t ra g gw pl pp pnc pcnt pact pcode dnSz dn R nb' hrows hd1' hd2'
      hRP.n0 hRP.M0 hW hS hBk fW fS fB)

end Track4.Fn.RefineP
