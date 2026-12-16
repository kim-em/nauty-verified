import Track4.Sp.Fn.T3Isautom.Entry
import Track4.Sp.Fn.T3Isautom.Body
import Track4.Sp.Fn.IsautomSg

/-!
# `t3s_isautom` meets `IsautomSgC` at 0x40edc0

`chunk090` of the iteration-9 sparse image is `iaProg` (`chunk090_eq`). The guard either reaches
the x4 body (`Head val 0`, then `rows_spec` to gcc's `Fin0` and `fin_proc` to the contract's post)
or tail-jumps to gcc's `isautom_sg` at `oldIsautomSgA = 0x409a80` in the entry's state up to
`rax`, `r8`'s upper half, `r9` and the flags (`OldS`), where
`Track4.Sp.Fn.IsautomSg.sparse_isautom_sg_spec` gives the post.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 100000

namespace Track3.SpIsautom

open Track4 (CellsAt cell cellAddr arrInt ProcSpec)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg

theorem chunk090_eq : chunk090 = iaProg := by decide

theorem t3s_entry : (letI := chunk090_layout; chunk090.toExecutable.addrOf 0) =
    Int64.ofInt isautomSgA := by
  letI := chunk090_layout; decide

theorem t3s_old : (letI := chunk090_layout; chunk090.toExecutable.addrOf 128 + -21702) =
    Int64.ofInt oldIsautomSgA := by
  letI := chunk090_layout; decide +kernel

set_option maxHeartbeats 4000000 in
/-- The body in the sparse image, from 0x40edc0. -/
theorem t3s_image {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (pp : BitVec 64)
    (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int) (ra : Int64) (t : MachineData)
    (vs0 : Nat → Int) (val : Nat) (mk : Nat → Int)
    (hdf : t.df = false)
    (hm0 : t.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs0 ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val) Z))
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn0 : 0 < n) (hn : n < 2 ^ 30)
    (hv1 : 1 ≤ val) (hv2 : val ≤ 32000)
    (hmk : ∀ i < (b .vmark1Sz).toNat, 0 ≤ mk i ∧ mk i ≤ val)
    (hc0 : 0 ≤ b .vmark1Sz) (hcap' : b .vmark1Sz < 2 ^ 63)
    (hcb : (b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47))
    (hperm : ∀ x < n, perm[x]! < n) (hB : SgBounds sg L n G.neighbors.size) :
    Eventually (step1 sparseImage.exe)
      (fun st => OldS t (Int64.ofInt oldIsautomSgA) st ∨ Fin0 t ra G sg L pp perm Z b st)
      ⟨t, Int64.ofInt isautomSgA⟩ := by
  have key : ∀ (q : Kraken.Program Instr ConstExpr), q = iaProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (fun st => OldS t (q.toExecutable.addrOf 128 + -21702) st ∨
          Fin0 t ra G sg L pp perm Z b st)
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    refine ev_then (entry_spec t ra G sg L pp perm Z b vs0 val mk hdf hm0 hrdi hrsi hrdx hr8 hn0 hn
      hv1 hv2 hmk hc0 hcap' hcb hperm hB) fun s hs => ?_
    rcases hs with hs | hs
    · exact .done _ (Or.inl hs)
    · exact ev_then (rows_spec t ra G sg L pp perm Z b val n 0 s (by omega) hs)
        fun s' hs' => .done _ (Or.inr hs')
  have h := @key chunk090 chunk090_eq chunk090_layout
  rw [t3s_entry, t3s_old] at h
  rw [sparseImage_exe]
  exact chunk090_eventually' h

set_option maxHeartbeats 4000000 in
/-- **`t3s_isautom` meets `IsautomSgC`** at 0x40edc0 (`dispatch_sparse`'s `isautom` slot since
track 3's sparse iteration 9). -/
theorem t3s_isautom_spec {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (pp : BitVec 64) (perm : Array Nat) (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop)
    (ra : Int64) :
    IsautomSgC (Int64.ofInt isautomSgA) G sg L pp perm M snSz sn R ra := by
  intro os t hpre
  have hpre' := hpre
  obtain ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, hsz, hperm, hnm⟩ := hpre
  have hn0 := hnm.n0
  have hn30 : n < 2 ^ 30 := hnm.nlt
  rw [← sep_assoc] at hm
  obtain ⟨b, val, mk, hb1, hb2, hv1, hv2, hmk, hc0, hcb, hB, hm1⟩ := open_pre G sg L pp perm R hm
  rw [sep_assoc] at hm1
  obtain ⟨vs0, hm2⟩ := entry_mem hm1
  have hval : ((val.toNat : Nat) : Int) = val := Int.toNat_of_nonneg (by omega)
  have hcap' : b .vmark1Sz < 2 ^ 63 := by rcases hcb with h | ⟨h1, h2⟩ <;> omega
  refine Track4.lift (t3s_image G sg L pp perm (Oth b ⋆ (HeapS ⋆ R)) b ra t vs0 val.toNat mk hdf
    (by rw [hval]; exact hm2) hrdi hrsi hrdx hr8 hn0 hn30 (by omega) (by omega)
    (fun i hi => by rw [hval]; exact hmk i hi) hc0 hcap' hcb hperm hB) fun m hm' => ?_
  rcases hm' with hO | hF
  · obtain ⟨d, pc⟩ := m
    obtain ⟨hpc, hdm, hdf', -, hrsp, hrdi', hrsi', hrdx', hrcx', hr8', hrbx, hrbp, hr12, hr13, hr14,
      hr15⟩ := hO
    simp only at hpc hdm hdf' hrsp hrdi' hrsi' hrdx' hrcx' hr8' hrbx hrbp hr12 hr13 hr14 hr15
    subst hpc
    obtain ⟨⟨hal0, hdf0, hm0⟩, hrdi0, hrsi0, hrdx0, hrcx0, hr80, hsz0, hperm0, hnm0⟩ := hpre'
    refine Track4.ProcSpec.call (sparse_isautom_sg_spec G sg L pp perm M snSz sn R ra)
      ⟨⟨by show d.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; exact hal0, by rw [hdf']; exact hdf0,
        by rw [hdm, hrsp]; exact hm0⟩,
        by rw [hrdi']; exact hrdi0, by rw [hrsi']; exact hrsi0, by rw [hrdx']; exact hrdx0,
        by rw [hrcx']; exact hrcx0, by rw [hr8']; exact hr80, hsz0, hperm0, hnm0⟩ ?_
    rintro os' s ⟨hos, ⟨hrsp2, hdf2, ⟨e1, e2, e3, e4, e5, e6⟩, hm3⟩, hrax⟩
    refine .done _ ⟨rfl, rfl, hos, ⟨by rw [hrsp2, hrsp], hdf2,
      ⟨by rw [e1, hrbx], by rw [e2, hrbp], by rw [e3, hr12], by rw [e4, hr13], by rw [e5, hr14],
        by rw [e6, hr15]⟩, by rw [← hrsp]; exact hm3⟩, hrax⟩
  · exact fin_proc t ra G sg L pp perm R M snSz sn os b hb1 hb2 hc0 hcb hB m hF

end Track3.SpIsautom
