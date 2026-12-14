import Track4.Sp.Fn.T3Cheapautom.Body
import Track4.Sp.Fn.CheapautomSg

/-!
# `t3s_cheapautom` meets `CheapautomSgC` at 0x40dd00

`chunk078` of the iteration-4 sparse image is `caProg` (`chunk078_eq`). The body (`t3s_body`)
either returns with `CheapautomSgC`'s post, or tail-jumps to gcc's `cheapautom_sg` at
`oldCheapautomSgA = 0x409530` in the entry's state up to the flags, where
`Track4.Sp.Fn.sparse_cheapautom_sg_spec` gives the post.
-/

namespace Track3.SpCheapautom

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (CellsAt ProcSpec)
open Track4.Sp (arrInt)
open Track4.Sparse Track4.SparseDispatch

set_option maxRecDepth 100000

theorem chunk078_eq : chunk078 = caProg := by decide

theorem t3s_entry : (letI := chunk078_layout; chunk078.toExecutable.addrOf 0) =
    Int64.ofInt 0x40dd00 := by
  letI := chunk078_layout; decide

theorem t3s_old : (letI := chunk078_layout; chunk078.toExecutable.addrOf 44 + -18489) =
    Int64.ofInt oldCheapautomSgA := by
  letI := chunk078_layout; decide +kernel

/-- The body in the sparse image, from 0x40dd00. -/
theorem t3s_image (ptn : Array Nat) (level n : Nat) (p : BitVec 64) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = p)
    (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hsz : ptn.size = n) (hsm : ∀ x < n, ptn[x]! < 2^31) (hlast : ptn[n - 1]! ≤ level)
    (hn : n < 2^30) (hlev : level < 2^31) :
    Eventually (step1 sparseImage.exe)
      (fun st => Track4.Sp.Fn.Cheap.CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R) ra
        (Hex.GraphIso.Nauty.cheapautom ptn level n) st ∨
        Old t (Int64.ofInt oldCheapautomSgA) st)
      ⟨t, Int64.ofInt 0x40dd00⟩ := by
  have key : ∀ (q : Program), q = caProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (fun st => Track4.Sp.Fn.Cheap.CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R) ra
          (Hex.GraphIso.Nauty.cheapautom ptn level n) st ∨
          Old t (q.toExecutable.addrOf 44 + -18489) st)
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact t3s_body ptn level n p R ra t hcall hrdi hrsi hrdx hrcx hsz hsm hlast hn hlev
  have h := @key chunk078 chunk078_eq chunk078_layout
  rw [t3s_entry, t3s_old] at h
  rw [sparseImage_exe]
  exact chunk078_eventually' h

/-- **`t3s_cheapautom` meets `CheapautomSgC`** at 0x40dd00 (`dispatch_sparse`'s `cheapautom`
slot since track 3's sparse iteration 4). -/
theorem t3s_cheapautom_spec (ptn : Array Nat) (level n : Nat) (p : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    CheapautomSgC (Int64.ofInt 0x40dd00) ptn level n p R ra := by
  intro os t ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine Track4.lift (t3s_image ptn level n p R ra t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    fun m hm => ?_
  rcases hm with ⟨hpc, hret, hrax, hdm⟩ | ⟨hpc, hd⟩
  · exact .done _ ⟨rfl, hpc, rfl, hret, hrax, hdm⟩
  · obtain ⟨d, pc⟩ := m
    simp only at hpc hd
    subst hpc
    rw [hd]
    refine Track4.ProcSpec.call (Track4.Sp.Fn.sparse_cheapautom_sg_spec ptn level n p R ra)
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ?_
    rintro os' s ⟨hos, hret, hrax, hdm⟩
    exact .done _ ⟨rfl, rfl, hos, hret, hrax, hdm⟩

end Track3.SpCheapautom
