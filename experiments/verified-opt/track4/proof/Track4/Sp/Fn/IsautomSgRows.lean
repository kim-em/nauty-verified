import Track4.Sp.Fn.IsautomSgMs
import Track4.Sp.Fn.Memset
import Track4.Lift

/-!
# `isautom_sg`: the loop over the rows, with its `memset` calls

From the loop head of row `c` (index 50) every execution returns HexGraphIso's answer
(`Fin0`). Each row either ends at `Head (c + 1)`, returns, or (stamp overflow) calls
`memset` through its contract `sparse_memset_spec` and resumes at index 133. The measure is
`n - c`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.IsautomSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

attribute [local instance] chunk053_layout

/-- A chunk-053 segment, lifted to the process. -/
theorem seg53 {Q : MachineState → Prop} {P : Proc → Prop} {st : MachineState} {os : OS}
    (h : Eventually (step1 chunk053.toExecutable) Q st)
    (hQ : ∀ m', Q m' → Eventually (Proc.step sparseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨st, os, none⟩ :=
  lift (by rw [sparseImage_exe]; exact chunk053_eventually' h) hQ

theorem ev_mono {Q Q' : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 chunk053.toExecutable) Q st) (f : ∀ s, Q s → Q' s) :
    Eventually (step1 chunk053.toExecutable) Q' st :=
  eventually_trans _ _ _ _ h fun s hs => .done _ (f s hs)

set_option maxRecDepth 100000 in
theorem ms_entry : chunk053.toExecutable.addrOf 133 + (-33517 : Int64) = sparseMemset := by
  rw [show sparseMemset = (letI := chunk004_layout; chunk004.toExecutable.addrOf 0) by
    unfold sparseMemset; rw [chunk004_addrOf' 0 (by decide)]]
  decide

section Rows
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)

/-- `memset`'s view of the call memory: the marks as its block, the rest framed. -/
theorem ms_pre {m : Mem 64} {r : BitVec 64} {x : Int64} {vs : Nat → Int} {MK ST : Mem 64 → Prop}
    (h : m =⋆ CallMem r x vs ra (IsoX G sg L pp perm b MK ST Z)) :
    m =⋆ MK ⋆ (RetCell x (r - 128) ⋆ (Reserve 0 (r - 128) ⋆
      (Owned 24 (r - 152) ⋆ Fr r vs ra (IsoX G sg L pp perm b emp ST Z)))) := by
  simp only [Reserve, Owned.zero, emp_sep]
  unfold CallMem Fr IsoX at h; unfold Fr IsoX
  simp only [emp_sep]
  exact sep_conv (by ac_rfl) h

/-- Back from `memset`: the zeroed marks in the body's memory. -/
theorem ms_post {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ST : Mem 64 → Prop}
    {p : BitVec 64} {cap : Nat} (hc : 2 * cap ≤ 2 ^ 64)
    (h : m =⋆ Owned 8 (r - 128) ⋆ (Reserve 0 (r - 128) ⋆
      (Eq ((List.replicate (2 * cap) (0 : UInt8)).At p) ⋆
      (Owned 24 (r - 152) ⋆ Fr r vs ra (IsoX G sg L pp perm b emp ST Z))))) :
    m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b (CellsAt 2 p (fun _ => 0) cap) ST Z) := by
  rw [← CellsAt.zeros 2 cap p hc]
  simp only [Reserve, Owned.zero, emp_sep] at h
  unfold Fr IsoX at h; unfold BodyMem Fr IsoX
  simp only [emp_sep] at h
  exact sep_conv (by unfold Zeros; ac_rfl) h

/-- Where a row's chunk-level run stops. -/
def RowStop (c : Nat) (st : MachineState) : Prop :=
  Fin0 t ra G sg L pp perm Z b st ∨ Head t ra G sg L pp perm Z b (c + 1) st ∨
    MsCall t ra G sg L pp perm Z b c st

/-- Where a row stops after its `memset`. -/
def RowStop2 (c : Nat) (st : MachineState) : Prop :=
  Fin0 t ra G sg L pp perm Z b st ∨ Head t ra G sg L pp perm Z b (c + 1) st

theorem kn_spec (Q : MachineState → Prop) (c : Nat)
    (hQ : ∀ st, Fin0 t ra G sg L pp perm Z b st → Q st)
    (hH : ∀ st, Head t ra G sg L pp perm Z b (c + 1) st → Q st) :
    ∀ st, Nxt t ra G sg L pp perm Z b c st → Eventually (step1 chunk053.toExecutable) Q st := by
  intro ⟨d, pc⟩ h
  have hpc := h.1
  simp only at hpc
  subst hpc
  exact next_spec t ra G sg L pp perm Z b Q c d hQ (fun st h => .done _ (hH st h)) h

/-- Row `c` at chunk level, from its head. -/
theorem row_chunk (c : Nat) (s : MachineData)
    (h : Head t ra G sg L pp perm Z b c ⟨s, chunk053.toExecutable.addrOf 50⟩) :
    Eventually (step1 chunk053.toExecutable) (RowStop t ra G sg L pp perm Z b c)
      ⟨s, chunk053.toExecutable.addrOf 50⟩ := by
  have kn := kn_spec t ra G sg L pp perm Z b (RowStop t ra G sg L pp perm Z b c) c
    (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h))
  refine head_spec t ra G sg L pp perm Z b _ c s (fun _ h => Or.inl h) kn
    (tail_spec t ra G sg L pp perm Z b _ c (fun _ h => Or.inl h) kn) ?_ h
  intro ⟨d, pc⟩ h'
  have hpc := h'.1
  simp only at hpc
  subst hpc
  exact ev_mono (ms_call_spec t ra G sg L pp perm Z b c d h') fun _ h => Or.inr (Or.inr h)

/-- Row `c` after its `memset`, at chunk level. -/
theorem row_back (c : Nat) (s : MachineData) (vs : Nat → Int) (val0 : Nat)
    (hL : LOk t G sg L perm b vs) (hC : CS G pp c s) (hS : Spill G L perm c vs) (hF : RowF G perm c)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120)
    (hrax : s.regs.rax.toBitVec = BitVec.ofInt 64 (b .vmark1)) (hv1 : 1 ≤ val0) (hv2 : val0 ≤ 32000)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) (fun _ => 0) (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)) :
    Eventually (step1 chunk053.toExecutable) (RowStop2 t ra G sg L pp perm Z b c)
      ⟨s, chunk053.toExecutable.addrOf 133⟩ := by
  have kn := kn_spec t ra G sg L pp perm Z b (RowStop2 t ra G sg L pp perm Z b c) c
    (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  exact eventually_trans _ _ _ _
    (ms_back_spec t ra G sg L pp perm Z b c s vs val0 hL hC hS hF hrsp hrax hv1 hv2 hmem)
    (tail_spec t ra G sg L pp perm Z b _ c (fun _ h => Or.inl h) kn)

set_option maxHeartbeats 4000000 in
/-- **The rows loop** at process level: from `Head c`, `Fin0`. -/
theorem rows_proc (P : Proc → Prop) (os : OS) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hfin : ∀ st, Fin0 t ra G sg L pp perm Z b st →
      Eventually (Proc.step sparseImage) P ⟨st, os, none⟩) :
    ∀ k c st, n - c = k → Head t ra G sg L pp perm Z b c st →
      Eventually (Proc.step sparseImage) P ⟨st, os, none⟩ := by
  intro k
  induction k with
  | zero =>
    intro c st hk h
    obtain ⟨-, vs, stp, val0, mk, -, -, -, -, -, hcn, -⟩ := h
    omega
  | succ k ih =>
    intro c ⟨s, pc⟩ hk h
    have hpc := h.1
    simp only at hpc
    subst hpc
    refine seg53 (row_chunk t ra G sg L pp perm Z b c s h) ?_
    rintro st (hF | hH | hM)
    · exact hfin st hF
    · exact ih (c + 1) st (by omega) hH
    · obtain ⟨d, pc⟩ := st
      obtain ⟨hpc, vs, val0, mk, hL, hC, hS, hRF, hrsp, hrdi, hrsi, hrdx, hv1, hv2, hm⟩ := hM
      simp only at hpc hrsp hrdi hrsi hrdx hm
      subst hpc
      rw [ms_entry]
      have hcb := hL.mpb
      have hm' := CellsAt.owned_sep (by omega) (ms_pre ra G sg L pp perm Z b hm)
      refine ProcSpec.call (sparse_memset_spec (BitVec.ofInt 64 (b .vmark1)) 0
        (2 * (b .vmark1Sz).toNat) (Owned 24 (t.regs.rsp.toBitVec - 152) ⋆ Fr t.regs.rsp.toBitVec vs ra
          (IsoX G sg L pp perm b emp (cell 2 vmark1ValA val0) Z)) (chunk053.toExecutable.addrOf 133))
        ⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; bv_omega, hC.df,
          by rw [hrsp]; exact sep_conv (by ac_rfl) hm'⟩, hrdi, hrsi, hrdx⟩ ?_
      rintro os' s' ⟨rfl, ⟨hrsp', hdf', hsv', hm2⟩, hrax⟩
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv'
      rw [hrsp] at hm2
      refine seg53 (row_back t ra G sg L pp perm Z b c s' vs val0 hL
        ⟨hdf', by rw [e2]; exact hC.rbp, by rw [e3]; exact hC.r12, by rw [e6]; exact hC.r15,
          by rw [e4]; exact hC.r13, by rw [e1]; exact hC.rbx, by rw [e5]; exact hC.r14⟩ hS hRF
        (by rw [hrsp', hrsp]; bv_omega) hrax hv1 hv2 (ms_post ra G sg L pp perm Z b (by omega) hm2)) ?_
      rintro st (hF | hH)
      · exact hfin st hF
      · exact ih (c + 1) st (by omega) hH
end Rows
end Track4.Sp.Fn.IsautomSg
