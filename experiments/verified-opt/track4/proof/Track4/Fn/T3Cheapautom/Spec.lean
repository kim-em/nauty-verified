import Track4.Fn.T3Cheapautom.Body
import Track4.Fn.Cheapautom

/-!
# `t3_cheapautom` meets `cheapautom`'s contract at 0x40a880

`chunk066` of the iteration-10 dense image is `caProg` (`chunk066_eq`); it is the sparse
`t3s_cheapautom` (`Track3.SpCheapautom`) up to the fallback `jmp`'s displacement. The body
(`t3_body`) either returns with the post of `dense_cheapautom_spec`, or tail-jumps to gcc's
`cheapautom` at `0x4090d0` (`denseCheapautom`) in the entry's state up to the flags, where
`Track4.Fn.dense_cheapautom_spec` gives the post.

`t3_cheapautom_spec` is stated as `dense_cheapautom_spec`'s `ProcSpec` at `0x40a880`, which is
`Track4.Dispatch.CheapautomC (Int64.ofInt 0x40a880)` by definition (stated unfolded because
`Track4.Lib.Dispatch` imports this file).
-/

namespace Track3.Cheapautom

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (CellsAt ProcSpec)
open Track4 (arrInt)
open Track4.Dense

set_option maxRecDepth 100000

theorem chunk066_eq : chunk066 = caProg := by decide

theorem t3_entry : (letI := chunk066_layout; chunk066.toExecutable.addrOf 0) =
    Int64.ofInt 0x40a880 := by
  letI := chunk066_layout; decide

theorem t3_old : (letI := chunk066_layout; chunk066.toExecutable.addrOf 44 + -6169) =
    Track4.Fn.denseCheapautom := by
  have h1 : (letI := chunk066_layout; chunk066.toExecutable.addrOf 44 + -6169) =
      Int64.ofInt 0x4090d0 := by
    letI := chunk066_layout; decide +kernel
  have h2 : Track4.Fn.denseCheapautom = Int64.ofInt 0x4090d0 := by
    rw [Track4.Fn.denseCheapautom, ← chunk050_addrOf' 0 (by decide)]
    letI := chunk050_layout; decide
  rw [h1, h2]

/-- The body in the dense image, from 0x40a880. -/
theorem t3_image (ptn : Array Nat) (level n : Nat) (p : BitVec 64) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = p)
    (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hsz : ptn.size = n) (hsm : ∀ x < n, ptn[x]! < 2^31) (hlast : ptn[n - 1]! ≤ level)
    (hn : n < 2^30) (hlev : level < 2^31) :
    Eventually (step1 denseImage.exe)
      (fun st => Track4.Fn.Cheap.CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R) ra
        (Hex.GraphIso.Nauty.cheapautom ptn level n) st ∨
        Old t (Track4.Fn.denseCheapautom) st)
      ⟨t, Int64.ofInt 0x40a880⟩ := by
  have key : ∀ (q : Program), q = caProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (fun st => Track4.Fn.Cheap.CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R) ra
          (Hex.GraphIso.Nauty.cheapautom ptn level n) st ∨
          Old t (q.toExecutable.addrOf 44 + -6169) st)
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact t3_body ptn level n p R ra t hcall hrdi hrsi hrdx hrcx hsz hsm hlast hn hlev
  have h := @key chunk066 chunk066_eq chunk066_layout
  rw [t3_entry, t3_old] at h
  rw [denseImage_exe]
  exact chunk066_eventually' h

/-- **`t3_cheapautom` meets `cheapautom`'s contract** at 0x40a880 (`dispatch_graph`'s
`cheapautom` slot since track 3's dense iteration 10): `dense_cheapautom_spec`'s `ProcSpec`, that
is `Track4.Dispatch.CheapautomC (Int64.ofInt 0x40a880)`. -/
theorem t3_cheapautom_spec (ptn : Array Nat) (level n : Nat) (p : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage (Int64.ofInt 0x40a880) ra
      (fun _ t => SysV.Call 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t ∧ t.regs.rdi.toBitVec = p ∧
        t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
        t.regs.rdx.toBitVec.setWidth 32 = 0#32 ∧
        t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
        ptn.size = n ∧ (∀ x < n, ptn[x]! < 2^31) ∧ ptn[n - 1]! ≤ level ∧
        n < 2^30 ∧ level < 2^31)
      (fun os t os' s => os' = os ∧ SysV.Ret 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t s ∧
        s.regs.rax.toBitVec.setWidth 32 =
          (if Hex.GraphIso.Nauty.cheapautom ptn level n then 1#32 else 0#32) ∧
        s.dmem = t.dmem) := by
  intro os t ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine Track4.lift (t3_image ptn level n p R ra t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    fun m hm => ?_
  rcases hm with ⟨hpc, hret, hrax, hdm⟩ | ⟨hpc, hd⟩
  · exact .done _ ⟨rfl, hpc, rfl, hret, hrax, hdm⟩
  · obtain ⟨d, pc⟩ := m
    simp only at hpc hd
    subst hpc
    rw [hd]
    refine Track4.ProcSpec.call (Track4.Fn.dense_cheapautom_spec ptn level n p R ra)
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ?_
    rintro os' s ⟨hos, hret, hrax, hdm⟩
    exact .done _ ⟨rfl, rfl, hos, hret, hrax, hdm⟩

end Track3.Cheapautom
