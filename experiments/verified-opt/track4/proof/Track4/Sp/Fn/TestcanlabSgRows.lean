import Track4.Sp.Fn.TestcanlabSgFinal
import Track4.Sp.Fn.TestcanlabSgNext
import Track4.Sp.Fn.TestcanlabSgBack
import Track4.Sp.Fn.TestcanlabSgHeadA
import Track4.Sp.Fn.Memset
import Track4.Lift

/-!
# `testcanlab_sg`: the loop over the rows, with its `memset` calls

From the row head of row `i` (`RowAt i`, index 74) every execution reaches `TFin`. Each row
ends at `TFin`, at `RowAt (i + 1)`, or (stamp overflow) calls `memset` through its contract
`sparse_memset_spec` and resumes at index 160 (`ms_back_spec`). The measure is `n - i`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv)
open NautyVerified.Proofs.Sparse (rowCode Scan)

attribute [local instance] chunk054_layout

/-- A chunk-054 segment, lifted to the process. -/
theorem seg54 {Q : MachineState → Prop} {P : Proc → Prop} {st : MachineState} {os : OS}
    (h : Eventually (step1 chunk054.toExecutable) Q st)
    (hQ : ∀ m', Q m' → Eventually (Proc.step sparseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨st, os, none⟩ :=
  lift (by rw [sparseImage_exe]; exact chunk054_eventually' h) hQ

set_option maxRecDepth 100000 in
theorem ms_entry54 : chunk054.toExecutable.addrOf 160 + (-34195 : Int64) = sparseMemset := by
  rw [show sparseMemset = (letI := chunk004_layout; chunk004.toExecutable.addrOf 0) by
    unfold sparseMemset; rw [chunk004_addrOf' 0 (by decide)]]
  decide

/-- The facts the rows need. -/
structure RowsOk (n : Nat) (G : Hex.SparseGraph n) (lab : Array Nat)
    (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (vv dv ev : Nat → Int) (cap cap1 : Nat) : Prop where
  ncap : n ≤ cap
  ncap1 : n ≤ cap1
  cb : 2 * cap < 2 ^ 64
  cr : CanonRowsI Rw n vv dv ev
  sz : Rw.neighbors.size = G.neighbors.size
  n30 : n < 2 ^ 30
  hlab : LabOk n lab
  off : ∀ i < n, Rw.offsets[i]! < 2 ^ 40
  goff : ∀ i < n, G.offsets[i]! < 2 ^ 40
  scan : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab)

section Rows
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

/-- `memset`'s view of the call memory: the marks as its block, the rest framed. -/
theorem ms_pre54 {m : Mem 64} {r : BitVec 64} {x : Int64} {vs : Nat → Int} {W MK ST PS : Mem 64 → Prop}
    (h : m =⋆ CallMem r x vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    m =⋆ MK ⋆ (RetCell x (r - 160) ⋆ (Reserve 0 (r - 160) ⋆
      (Owned 24 (r - 184) ⋆ Fr r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W emp ST PS b Z)))) := by
  simp only [Reserve, Owned.zero, emp_sep]
  unfold CallMem Fr TX at h; unfold Fr TX
  simp only [emp_sep]
  exact sep_conv (by ac_rfl) h

/-- Back from `memset`: the zeroed marks in the body's memory. -/
theorem ms_post54 {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {W ST PS : Mem 64 → Prop}
    {p : BitVec 64} {k : Nat} (hc : 2 * k ≤ 2 ^ 64)
    (h : m =⋆ Owned 8 (r - 160) ⋆ (Reserve 0 (r - 160) ⋆
      (Eq ((List.replicate (2 * k) (0 : UInt8)).At p) ⋆
      (Owned 24 (r - 184) ⋆ Fr r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W emp ST PS b Z))))) :
    m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W (CellsAt 2 p (fun _ => 0) k)
      ST PS b Z) := by
  rw [← CellsAt.zeros 2 k p hc]
  simp only [Reserve, Owned.zero, emp_sep] at h
  unfold Fr TX at h; unfold BodyMem Fr TX
  simp only [emp_sep] at h
  exact sep_conv (by unfold Zeros; ac_rfl) h

/-- Where a row's chunk-level run stops. -/
def RowStop (x0 : Int) (i : Nat) (st : MachineState) : Prop :=
  TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st ∨
    RowAt t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev (cell 4 psr x0) b cap cap1 Rw (i + 1) st ∨
    MsCall t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st

/-- From the mark pass (index 90) of row `i`: `TFin` or the next row head. -/
theorem from90 (hO : RowsOk n G lab Rw vv dv ev cap cap1) (x0 : Int) (i : Nat) (Q : MachineState → Prop)
    (hQ : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st → Q st)
    (KR : ∀ st, RowAt t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev (cell 4 psr x0) b cap cap1 Rw
      (i + 1) st → Q st) :
    ∀ st, At90 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st := by
  intro ⟨d, pc⟩ h
  have hpc := h.1
  simp only at hpc
  subst hpc
  have hi : i < n := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := h; exact hi
  have hgo := hO.goff _ (hO.hlab.small i hi)
  have K131 : ∀ st, At131 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st := by
    intro ⟨d', pc'⟩ h'
    have hpc' := h'.1
    simp only at hpc'
    subst hpc'
    exact next_spec t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i x0 Q hO.n30 hO.scan
      hQ (fun st h => .done _ (KR st h)) d' h'
  have K167 : ∀ st, At167 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st := by
    intro ⟨d', pc'⟩ h'
    have hpc' := h'.1
    simp only at hpc'
    subst hpc'
    exact eventually_trans _ _ _ _ (f167_spec t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1
      Rw i x0 hO.n30 d' h') fun st hf => fin_loop t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap
        cap1 Rw i Q hO.ncap hO.cr hO.sz hO.n30 (hO.off i hi) hO.scan hQ _ 0 st rfl hf
  have K128 : ∀ st, At128 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st := by
    intro ⟨d', pc'⟩ h'
    have hpc' := h'.1
    simp only at hpc'
    subst hpc'
    exact c128_spec t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i x0 Q hO.n30 K131
      K167 d' h'
  have K104 : ∀ st, At104 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st := by
    intro ⟨d', pc'⟩ h'
    have hpc' := h'.1
    simp only at hpc'
    subst hpc'
    exact eventually_trans _ _ _ _ (c104_spec t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1
      Rw i x0 hO.n30 hO.hlab hgo d' h') fun st hc => cand_loop t ra G sg L c cl pl psr lab Z nde nv lens vv
        dv ev b cap cap1 Rw i x0 Q hO.ncap hO.ncap1 hO.n30 hO.hlab hgo K128 _ 0 st rfl hc
  exact m90_spec t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i x0 Q hO.ncap hO.cr
    hO.n30 (hO.off i hi) K131 (fun st h' => mark_loop t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b
      cap cap1 Rw i x0 Q hO.ncap hO.cr hO.sz hO.n30 (hO.off i hi) K104 _ 0 st rfl h') d h

/-- Row `i` at chunk level, from its head. -/
theorem row_chunk (hO : RowsOk n G lab Rw vv dv ev cap cap1) (x0 : Int) (i : Nat) (s : MachineData)
    (h : RowAt t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev (cell 4 psr x0) b cap cap1 Rw i
      ⟨s, chunk054.toExecutable.addrOf 74⟩) :
    Eventually (step1 chunk054.toExecutable)
      (RowStop t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i)
      ⟨s, chunk054.toExecutable.addrOf 74⟩ := by
  refine head_spec t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i x0 _
    (fun _ h => Or.inl h) ?_ hO.cr hO.hlab hO.n30 hO.off hO.goff hO.scan s h
  intro ⟨d, pc⟩ h87
  have hpc := h87.1
  simp only at hpc
  subst hpc
  have hi : i < n := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hi, -⟩ := h87; exact hi
  refine s87_spec t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i x0 _
    (from90 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw hO x0 i _
      (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h))) ?_ d h87
  intro ⟨d', pc'⟩ h151
  have hpc' := h151.1
  simp only at hpc'
  subst hpc'
  exact eventually_trans _ _ _ _ (ms_call_spec t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap
    cap1 Rw i x0 hO.ncap hO.cb hO.n30 hO.hlab d' h151) fun st hm => .done _ (Or.inr (Or.inr hm))

set_option maxHeartbeats 4000000 in
/-- **The rows loop** at process level: from `RowAt i`, `TFin`. -/
theorem rows_proc (hO : RowsOk n G lab Rw vv dv ev cap cap1) (x0 : Int) (P : Proc → Prop) (os : OS)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hfin : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st →
      Eventually (Proc.step sparseImage) P ⟨st, os, none⟩) :
    ∀ k i st, n - i = k →
      RowAt t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev (cell 4 psr x0) b cap cap1 Rw i st →
      Eventually (Proc.step sparseImage) P ⟨st, os, none⟩ := by
  intro k
  induction k with
  | zero =>
    intro i st hk h
    obtain ⟨-, vs, sv, w, mk, v0, -, -, -, -, hi, -⟩ := h
    omega
  | succ k ih =>
    intro i ⟨s, pc⟩ hk h
    have hpc := h.1
    simp only at hpc
    subst hpc
    refine seg54 (row_chunk t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw hO x0 i s h) ?_
    rintro st (hF | hR | hM)
    · exact hfin st hF
    · exact ih (i + 1) st (by omega) hR
    · obtain ⟨d, pc⟩ := st
      obtain ⟨hpc, vs, w, mk, v0, hZ, hrbx, hrbp, hrdi, hrsi, hrdx, hsl, h4, h7, h8, h9, hi, hde, hw,
        hpre, hm⟩ := hM
      simp only at hpc hZ hrbx hrbp hrdi hrsi hrdx hm
      subst hpc
      have hrsp : d.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 160 := hZ.rsp
      rw [ms_entry54]
      have hm' := CellsAt.owned_sep (by have := hO.cb; omega)
        (ms_pre54 ra G sg L c cl pl lab Z nde nv lens vv dv ev b hm)
      refine ProcSpec.call (sparse_memset_spec (BitVec.ofInt 64 (b .vmark1)) 0 (2 * cap)
        (Owned 24 (t.regs.rsp.toBitVec - 184) ⋆ Fr t.regs.rsp.toBitVec vs ra
          (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1) emp
            (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)) (chunk054.toExecutable.addrOf 160))
        ⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; bv_omega, hZ.df,
          by rw [hrsp]; exact sep_conv (by ac_rfl) hm'⟩, hrdi, hrsi, hrdx⟩ ?_
      rintro os' s' ⟨rfl, ⟨hrsp', hdf', hsv', hm2⟩, hrax⟩
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv'
      rw [hrsp] at hm2
      refine seg54 (eventually_trans _ _ _ _ (ms_back_spec t ra G sg L c cl pl psr lab Z nde nv lens vv dv
        ev b cap cap1 Rw i x0 vs w v0 hO.n30 hO.hlab s'
        ⟨hdf', by rw [hrsp', hrsp]; bv_omega, by rw [e3]; exact hZ.r12, by rw [e4]; exact hZ.r13,
          by rw [e5]; exact hZ.r14, by rw [e6]; exact hZ.r15⟩
        (by rw [e1]; exact hrbx) (by rw [e2]; exact hrbp) hrax hsl h4 h7 h8 h9 hi hde hw hpre
        (ms_post54 ra G sg L c cl pl lab Z nde nv lens vv dv ev b (by have := hO.cb; omega) hm2))
        (from90 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw hO x0 i
          (fun st => TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st ∨
            RowAt t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev (cell 4 psr x0) b cap cap1 Rw (i + 1) st)
          (fun _ h => Or.inl h) (fun _ h => Or.inr h))) ?_
      rintro st (hF | hR)
      · exact hfin st hF
      · exact ih (i + 1) st (by omega) hR

end Rows
end Track4.Sp.Fn.TestcanlabSg
