import Track4.Sp.Fn.T3Sortints.Top
import Track4.Sp.Fn.Sortints

/-!
# `t3s_sortints` meets `SortintsC` at 0x40d9c0

`chunk072` of the iteration-2 sparse image is `siProg` (`chunk072_eq`). The body
(`t3s_body`) either returns with `SortintsC`'s post, or tail-jumps to gcc's `sortints` at
`sortintsA = 0x408000` in the entry's state up to scratch registers and the bitmap's bytes, where
track 4's `Track4.Sp.Fn.Sortints.sortints_spec` gives the post.
-/

namespace Track3.SpSortints

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (CellsAt cell cellAddr arrInt ProcSpec)
open Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt

theorem chunk072_eq : chunk072 = siProg := by decide

theorem t3s_entry : (letI := chunk072_layout; chunk072.toExecutable.addrOf 0) =
    Int64.ofInt 0x40d9c0 := by
  letI := chunk072_layout; decide

theorem t3s_old : (letI := chunk072_layout; chunk072.toExecutable.addrOf 78 + -23213) =
    Int64.ofInt sortintsA := by
  letI := chunk072_layout; decide +kernel

theorem body_of_eq : ∀ (q : Program), q = siProg → ∀ [WellFormedLayout q] (P : Par), P.Ok →
    Eventually (step1 q.toExecutable)
      (fun st => Done P st ∨ Old P (q.toExecutable.addrOf 78 + -23213) st)
      ⟨P.t, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  intro _ P hok
  exact t3s_body P hok

/-- The body in the sparse image, from 0x40d9c0. -/
theorem t3s_image (P : Par) (hok : P.Ok) :
    Eventually (step1 sparseImage.exe)
      (fun st => Done P st ∨ Old P (Int64.ofInt sortintsA) st)
      ⟨P.t, Int64.ofInt 0x40d9c0⟩ := by
  have h := @body_of_eq chunk072 chunk072_eq chunk072_layout P hok
  rw [t3s_entry, t3s_old] at h
  rw [sparseImage_exe]
  exact chunk072_eventually' h

theorem old_pre (P : Par) (hok : P.Ok) (d : MachineData) (hfx : Fix P d)
    (hrsi : d.regs.rsi = P.t.regs.rsi) (Bv : Nat → Int) (hmem : d.dmem =⋆ Body P Bv (arrInt P.X)) :
    SysV.Call sortD (CellsAt 4 P.p (arrInt P.X) P.X.size ⋆ P.R) P.ra d ∧
      d.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start) ∧
      d.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.len := by
  have hrsp : d.regs.rsp = P.t.regs.rsp := hfx.rsp
  refine ⟨⟨?_, hfx.df, ?_⟩, ?_, ?_⟩
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; exact hok.call.1
  · rw [hrsp]; exact entry_of_body hmem
  · rw [hfx.rdi]; exact hok.rdi
  · rw [hrsi]; exact hok.rsi

theorem old_post (P : Par) (d s : MachineData) (hfx : Fix P d) (M : Mem 64 → Prop)
    (h : SysV.Ret sortD M P.ra d s) : SysV.Ret sortD M P.ra P.t s := by
  have hrsp : d.regs.rsp = P.t.regs.rsp := hfx.rsp
  obtain ⟨hs1, hs2, ⟨e1, e2, e3, e4, e5, e6⟩, hs4⟩ := h
  refine ⟨?_, hs2, ⟨e1.trans hfx.rbx, e2.trans hfx.rbp, e3.trans hfx.r12, e4.trans hfx.r13,
    e5.trans hfx.r14, e6.trans hfx.r15⟩, ?_⟩
  · rw [hs1, hrsp]
  · rw [← hrsp]; exact hs4

/-- **`t3s_sortints` meets `SortintsC`** at 0x40d9c0. -/
theorem t3s_sortints_spec (p : BitVec 64) (X : Array Nat) (start len : Nat)
    (R : Mem 64 → Prop) (ra : Int64) :
    SortintsC (Int64.ofInt 0x40d9c0) p X start len R ra := by
  intro os t ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hok : Par.Ok ⟨t, p, X, start, len, R, ra⟩ := ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine Track4.lift (t3s_image _ hok) fun m hm => ?_
  rcases hm with ⟨hpc, Z, hZ1, hZ2, hZ3, hZ4⟩ | ⟨hpc, hfx, hrsi, Bv, hmem⟩
  · exact .done _ ⟨rfl, hpc, rfl, Z, hZ1, hZ2, hZ3, hZ4⟩
  · obtain ⟨d, pc⟩ := m
    simp only at hpc hfx hrsi hmem
    subst hpc
    obtain ⟨q1, q2, q3⟩ := old_pre _ hok d hfx hrsi Bv hmem
    refine Track4.ProcSpec.call (Track4.Sp.Fn.Sortints.sortints_spec p X start len R ra)
      ⟨q1, q2, q3, h4, h5, h6, h7, h8⟩ ?_
    rintro os' s ⟨hos, Z, hZ1, hZ2, hZ3, hs⟩
    exact .done _ ⟨rfl, rfl, hos, Z, hZ1, hZ2, hZ3, old_post _ d s hfx _ hs⟩

end Track3.SpSortints
