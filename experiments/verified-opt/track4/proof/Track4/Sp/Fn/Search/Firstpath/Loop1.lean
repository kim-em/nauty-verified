import Track4.Sp.Fn.Search.Firstpath.Loop0
import Track4.Sp.Fn.Search.Firstpath.LoopEntry
import Track4.Sp.Fn.DenseNextelement

/-!
# `firstpathnode0`: the target cell's first element (index 120 to 126)

`nx0_proc`: from `AtLoop`, `seg_l0` and `nextelement(tcell, m, -1)` through
`sparse_nextelement_spec`; at index 126 (`AtNx0`) `eax` is the cell's first element
(`NextSpec`), `ebp = 0`.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.SparseDispatch (NausparseAt)
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep)
open NautyVerified.Proofs.Nextelement (NextSpec)

section targets
set_option maxRecDepth 100000

/-- The return address of the loop's first `call nextelement` (index 125). -/
noncomputable abbrev nret0 : Int64 := (letI := chunk020_layout; chunk020.toExecutable.addrOf 126)

set_option maxHeartbeats 0 in
theorem nret0_target : nret0 + 10040 = Fn.sparseNextelement := by
  rw [Fn.sparseNextelement, ← chunk027_addrOf' 0 (by decide)]
  decide +kernel

end targets

/-- At index 126: `AtLoop` but `ebp = 0`, and `eax` the target cell's first element. -/
def AtNx0 (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    Body E b (NautyStatics S ctx (st6 ctx level nc st) pre nsp chain ⋆ (Heap ⋆ Z)) s ∧
    Saved E b ∧
    b .nc = ncvOf ctx level nc st ∧ b .tcThis = nd.1.toInt ∧ b .v08 = ((2 * level : Nat) : Int) ∧
    b .tc = (ctOf ctx level nc st).1 ∧ b .kill = 0 ∧ b .tcsz = (ctOf ctx level nc st).2.2.1 ∧
    SetRep tw S.M (ctOf ctx level nc st).2.1 ∧ nd.2.2 = words tw ∧
    -1 ≤ (ctOf ctx level nc st).1 ∧ (ctOf ctx level nc st).1 < n ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r13 = E.t.regs.rdi ∧ s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = 0#64 ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 (4 * level) ∧
    NextSpec tw S.M (-1) (s.regs.rax.toBitVec.setWidth 32).toInt

set_option maxHeartbeats 4000000 in
/-- **The target cell's first element** (index 120 to 126). -/
theorem nx0_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hA : AtLoop E S ctx st pre nsp chain0 level nc Z s) (hT : Tabs s)
    (hk : ∀ s', AtNx0 E S ctx st pre nsp chain0 level nc Z s' → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', nret0⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 120)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbtc, hbv8, hbtc', hkill, htcsz, hrep,
    hnd2, htc1, htc2, hrsp, hdf, hr15, hr13, hr14, hrbx, hrbp, hr12⟩ := hA
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run020 (seg_l0 E b s S ctx (st6 ctx level nc st) pre nsp chain (Heap ⋆ Z) hED hED'
    hrsp hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrbp1, hrbx1, h121, h131, h141, h151,
    hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrbp1 hrbx1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  show Eventually (Proc.step sparseImage) G (⟨⟨t1, nret0 + 10040⟩, os, none⟩ : Proc)
  rw [nret0_target]
  obtain ⟨-, hOk2, Q, hQ, -⟩ := statics_tcv (R := RetCell nret0 (E.a - BitVec.ofNat 64 8) ⋆
    ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z)))) (fp_conv (by ac_rfl) hm1) hnd
  have hMl := hOk2.Mlt
  have hM1 := hOk2.M1
  have hF : t1.dmem =⋆ RetCell nret0 t1.regs.rsp.toBitVec ⋆ (Reserve 0 t1.regs.rsp.toBitVec ⋆
      (Fn.WordsAt nd.2.1 tw S.M ⋆
        ((SgAt S.g S.gl ctx ⋆ (CellsAt 4 S.lab (arrInt (st6 ctx level nc st).lab) n ⋆
          (CellsAt 4 S.ptn (arrInt (st6 ctx level nc st).ptn) n ⋆ NausparseAt S.capD (ptr S.ws)))) ⋆
          (Q ⋆ ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z))))))) := by
    rw [hrsp1, Reserve, Owned.zero, emp_sep, wordsAt_eq, ← hnd2]
    exact fp_conv (by unfold TcV; ac_rfl) hQ
  refine ProcSpec.call (ProcSpec.tabs (Fn.sparse_nextelement_spec tw S.M (-1) nd.2.1 _ _))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, by rw [hrdi1]; exact hr15, hrsi1, hrdx1, hM1, by omega,
      Int.le_refl _, by omega⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  rintro os' s2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, -⟩, hnx, hdm2⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  have hB2 : Body E b (NautyStatics S ctx (st6 ctx level nc st) pre nsp chain ⋆ (Heap ⋆ Z)) s2 := by
    show s2.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _)
    rw [body_call E 0 0 (by omega) hED', show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero,
      Owned.zero, emp_sep, emp_sep, hdm2]
    exact sep_mono (fun _ h => owned_of_cell h) (fun _ h => h) hm1
  exact hk s2 ⟨b, chain, nd, tw, hnd, hok, htake, hB2, hsv, hbnc, hbtc, hbv8, hbtc', hkill, htcsz,
    hrep, hnd2, htc1, htc2, by rw [hrsp2, hrsp1]; bv_omega, hdf2,
    by rw [s15, h151]; exact hr15, by rw [s13, h131]; exact hr13, by rw [s14, h141]; exact hr14,
    by rw [sbx, hrbx1]; exact hrbx, by rw [sbp]; exact hrbp1, by rw [s12, h121]; exact hr12, hnx⟩ hT2

end Track4.Sp.Search.Firstpath
