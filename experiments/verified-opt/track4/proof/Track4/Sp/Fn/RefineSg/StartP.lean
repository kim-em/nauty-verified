import Track4.Sp.Fn.RefineSg.StartA

/-!
# `refine_sg`'s start, part 2: the active scan in the process

`sc_nx`: `nextelement`'s contract at a call of the scan (returning to any `ret`); `QInv`: the
scan's model invariant (`StartPure.q_some`), `q` the queue built so far. Since sparse iteration
9's filler CS, the scan's loop runs in `t3s_cs` (`T3Cs.Glue.cs_loop`), which uses both; gcc's
loop at 132-144 is no longer reached.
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

end Track4.Sp.Fn.RefineSg
