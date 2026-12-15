import Track4.Sp.Fn.T3Distvals.Body
import Track4.Sparse.All

/-!
# `t3s_distvals` meets `DistvalsC` at 0x40f080

`chunk094` of the iteration-9 sparse image (ELF bda9d54f) is `dvProg` (`chunk094_eq`); the body
(`body_spec`, any layout) returns with `DistvalsC`'s post. The fallback `jmp` to gcc's `distvals`
(index 97) is not reached under the contract (`n ≤ work4_sz`, `0 < n`).
-/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

namespace Track4.Sp.Fn.Distvals.T3
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

set_option maxRecDepth 100000

/-- `t3s_distvals` in the sparse image. -/
abbrev t3sDistvalsA : Int := 0x40f080

theorem chunk094_eq : chunk094 = dvProg := by decide

theorem t3s_entry : (letI := chunk094_layout; chunk094.toExecutable.addrOf 0) =
    Int64.ofInt t3sDistvalsA := by
  letI := chunk094_layout; decide

/-- **`t3s_distvals` meets `DistvalsC`** at 0x40f080 (`refine_sg`'s only `distvals` call since
track 3's sparse iteration 9). -/
theorem t3s_distvals_spec {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int) (R : Mem 64 → Prop)
    (ra : Int64) :
    DistvalsC (Int64.ofInt t3sDistvalsA) G sg L v0 pd D dcap qSz q R ra := by
  refine ProcSpec.of_step1 fun t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hv0, hnd, hnq, hpd⟩ => ?_
  have key : ∀ (p : Program), p = dvProg → ∀ [WellFormedLayout p],
      Eventually (step1 p.toExecutable)
        (DvDone t (DistvalsMem G sg L pd (distvalsOut G v0 D) dcap qSz q R) ra)
        ⟨t, p.toExecutable.addrOf 0⟩ := by
    intro p hp; subst hp; intro _
    exact body_spec t ra G sg L v0 pd D dcap qSz q R hcall hrdi hrsi hrdx hrcx hv0 hnd hnq hpd
  have h := @key chunk094 chunk094_eq chunk094_layout
  rw [t3s_entry] at h
  rw [sparseImage_exe]
  exact chunk094_eventually' h

end Track4.Sp.Fn.Distvals.T3
