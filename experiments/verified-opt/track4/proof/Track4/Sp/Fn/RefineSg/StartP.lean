import Track4.Sp.Fn.RefineSg.StartA

/-!
# `refine_sg`'s start, part 2: the active scan in the process

`sc_nx`: `nextelement`'s contract at the call (136); `sc_loop`: the scan from its head (132)
by induction on `n - q.size`, with `q` the queue built so far and the invariant of
`StartPure.q_some`; `sc_run`: from `L40ac42` (116) to the empty-queue exit (1210) or to 145.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine (queueStep)
open NautyVerified.Spec.SortC (iterF)

set_option maxRecDepth 100000

theorem nextelement_bv : Fn.sparseNextelement.toBitVec = 0x405940#64 := by
  rw [Fn.sparseNextelement, ← chunk027_addrOf' 0 (by decide)]; decide +kernel

theorem tN136 : sA 137 + -21332 = Fn.sparseNextelement :=
  sA_tgt (by omega) (by rw [calls_sgA.c136, nextelement_bv])

/-- **`nextelement(active, m, pos)`** from the scan: back at `ret` with its result in `eax`. -/
theorem sc_nx {t : MachineData} {P : RP} {lab ptn : Array Nat} {active : VSet P.n}
    {numcells : Nat} {V : BV} {q : Array Nat} {last : Option Nat} {ret : Int64}
    {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hK : NxK t P lab ptn active numcells V q last ret s)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hpos : -1 ≤ NautyVerified.Spec.posOf last) (hpos' : NautyVerified.Spec.posOf last < 64 * P.M)
    (hk : ∀ s', ScanR t P lab ptn active numcells V q last s' →
      RomInv sparseImage.romMem sparseBit 512 s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, Fn.sparseNextelement⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := by rw [hF.r]; exact hF.al
  have hM := hF.nm
  have hcall : SysV.Call 0 (Fn.WordsAt P.pact V.aw P.M ⋆ NxR P V) ret s := by
    refine ⟨?_, hK.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hK.rsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := P.r.isLt
      omega
    · rw [hK.rsp, Reserve, Owned.zero, emp_sep, wordsAt_eq]; exact hK.mem
  refine ProcSpec.call (ProcSpec.romInv (Fn.sparse_nextelement_spec V.aw P.M
    (NautyVerified.Spec.posOf last) P.pact (NxR P V) ret)
    Track4.Sp.Search.sparse_sparseBit_inRom)
    ⟨⟨hcall, hK.rdi, hK.rsi, hK.rdx, hM.M0, by have := hM.Mlt; omega, hpos, hpos'⟩, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, ⟨hrsp', hdf', hsv, -⟩, hnx, hdm⟩, hrom'⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv
  refine hk s' ⟨⟨⟨⟨by rw [hrsp', hK.rsp]; bv_omega, hdf', hrom'⟩, hK.fr, ?_⟩, hK.sv,
    by rw [s13]; exact hK.r13, by rw [sbx]; exact hK.rbx, by rw [s14]; exact hK.r14,
    by rw [s15]; exact hK.r15, by rw [s12]; exact hK.r12, hK.s10, hK.s18, hK.s08, hK.q⟩,
    by rw [sbp]; exact hK.rbp, hnx⟩ hrom'
  rw [hdm, nx_body_eq]
  exact sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) hK.mem

/-- The scan's model invariant (`StartPure.q_some`): `q` the queue so far, `last` the previous
result. -/
structure QInv {n : Nat} (active : VSet n) (q : Array Nat) (last : Option Nat) : Prop where
  l0 : last = none → q.size = 0
  l : ∀ i, last = some i → q.size ≤ i + 1
  lt : ∀ i, last = some i → i < n
  fin : Hex.GraphIso.Nauty.Sparse.Refinement.queue active =
    (iterF (queueStep active) (n - q.size) (q, active.nextElem last)).1
  le : q.size ≤ n

/-- **One turn of the scan** in the process: from the head (132) through `nextelement` to the head
again (the result `r` stored) or out of the scan (1210 or 145). -/
theorem sc_step {t : MachineData} {P : RP} {lab ptn : Array Nat} {active : VSet P.n}
    {numcells : Nat} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (k1210 : ∀ V s, Cl t P lab ptn active numcells V s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = #[] →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 1210⟩, os, none⟩)
    (k145 : ∀ V s q, S145 t P lab ptn active numcells V q s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = q → 0 < q.size → q.size ≤ P.n →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 145⟩, os, none⟩)
    (q : Array Nat) (last : Option Nat) (V : BV) (s : MachineData) (hI : QInv active q last)
    (hH : ScanH t P lab ptn active numcells V q last s)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (kr : ∀ r, active.nextElem last = some r → ∀ V' s',
      ScanH t P lab ptn active numcells V' (q.push r) (some r) s' →
      RomInv sparseImage.romMem sparseBit 512 s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 132⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 132⟩, os, none⟩ := by
  have hle := hI.le
  have hn := hF.nm.nlt
  refine pro_lift (xfer (fun A m => m.pc = A 137 + -21332 ∧
      NxK t P lab ptn active numcells V q last (A 137) m.data) 132 (by omega) s
    fun {_} _ => sc_call t P lab ptn active numcells V q last s hH (by omega)) hrom ?_
  rintro ⟨s1, pc⟩ ⟨hpc, hK⟩ hrom1
  obtain rfl : pc = _ := hpc
  rw [show ((fun j => sA (min j 1555)) 137 + -21332 : Int64) = Fn.sparseNextelement from tN136]
  have hpos : -1 ≤ NautyVerified.Spec.posOf last := by
    cases last <;> simp [NautyVerified.Spec.posOf]
  have hpos' : NautyVerified.Spec.posOf last < 64 * P.M := by
    have := hF.nm.nM
    cases hl : last with
    | none => simp [NautyVerified.Spec.posOf]; omega
    | some i => have := hI.lt i hl; simp [NautyVerified.Spec.posOf]; omega
  refine sc_nx hF hK hrom1 hpos hpos' fun s2 hR hrom2 => ?_
  refine pro_lift (xfer (ScanOut t P lab ptn active numcells q last) 137 (by omega) s2
    fun {_} hA => sc_ret t P lab ptn active numcells V q last s2 hA hF hR
      (fun r hr => (q_some hI.l0 hI.l hI.fin hr).2.1) hI.le) hrom2 ?_
  rintro ⟨s3, pc3⟩ (⟨hpc, r, hr, V', hH'⟩ | ⟨hpc, hr, h0, V', hCl⟩ | ⟨hpc, hr, h0, V', hS⟩) hrom3
  · obtain rfl : pc3 = _ := hpc
    exact kr r hr V' s3 hH' hrom3
  · obtain rfl : pc3 = _ := hpc
    refine k1210 V' s3 hCl hrom3 ?_
    rw [q_none hI.fin hr]
    exact Array.eq_empty_of_size_eq_zero h0
  · obtain rfl : pc3 = _ := hpc
    exact k145 V' s3 q hS hrom3 (q_none hI.fin hr) h0 hI.le

/-- **The scan** in the process, from its head (132), by induction on `n - q.size`. -/
theorem sc_loop {t : MachineData} {P : RP} {lab ptn : Array Nat} {active : VSet P.n}
    {numcells : Nat} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (k1210 : ∀ V s, Cl t P lab ptn active numcells V s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = #[] →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 1210⟩, os, none⟩)
    (k145 : ∀ V s q, S145 t P lab ptn active numcells V q s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = q → 0 < q.size → q.size ≤ P.n →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 145⟩, os, none⟩) :
    ∀ (f : Nat) (q : Array Nat) (last : Option Nat) (V : BV) (s : MachineData),
      P.n - q.size ≤ f → QInv active q last →
      ScanH t P lab ptn active numcells V q last s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 132⟩, os, none⟩ := by
  intro f
  induction f with
  | zero =>
    intro q last V s hf hI hH hrom
    -- `q` is full: the next call finds nothing, the queue is `q`
    refine sc_step hF k1210 k145 q last V s hI hH hrom fun r hr => ?_
    have := (q_some hI.l0 hI.l hI.fin hr).2.1
    omega
  | succ f ih =>
    intro q last V s hf hI hH hrom
    refine sc_step hF k1210 k145 q last V s hI hH hrom fun r hr V' s' hH' hrom' => ?_
    have h := q_some hI.l0 hI.l hI.fin hr
    exact ih (q.push r) (some r) V' s' (by rw [Array.size_push]; omega)
      ⟨fun h => (nomatch h), fun i hi => by cases hi; rw [Array.size_push]; omega,
        fun i hi => by cases hi; exact h.1, h.2.2.2, by rw [Array.size_push]; omega⟩ hH' hrom'

/-- **The scan from `L40ac42` (116)** to the empty-queue exit (1210) or to 145. -/
theorem sc_run {t : MachineData} {P : RP} {lab ptn : Array Nat} {active : VSet P.n}
    {numcells : Nat} {V : BV} {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hO : ProOut t P lab ptn active numcells V s) (hnc : numcells < 2 ^ 31)
    (k1210 : ∀ V s, Cl t P lab ptn active numcells V s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = #[] →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 1210⟩, os, none⟩)
    (k145 : ∀ V s q, S145 t P lab ptn active numcells V q s →
      RomInv sparseImage.romMem sparseBit 512 s →
      Hex.GraphIso.Nauty.Sparse.Refinement.queue active = q → 0 < q.size → q.size ≤ P.n →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 145⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 116⟩, os, none⟩ := by
  refine pro_lift (xfer (fun A m => m.pc = A 132 ∧
      ∃ V', ScanH t P lab ptn active numcells V' #[] none m.data) 116 (by omega) s
    fun {_} _ => sc_entry t P lab ptn active numcells V s hF hO hnc) hO.at_.mach.rom ?_
  rintro ⟨s1, pc⟩ ⟨hpc, V1, hH⟩ hrom1
  obtain rfl : pc = _ := hpc
  exact sc_loop hF k1210 k145 P.n #[] none V1 s1 (Nat.sub_le _ _)
    ⟨fun _ => rfl, fun _ h => (nomatch h), fun _ h => (nomatch h), q_init active, Nat.zero_le _⟩
    hH hrom1

end Track4.Sp.Fn.RefineSg
