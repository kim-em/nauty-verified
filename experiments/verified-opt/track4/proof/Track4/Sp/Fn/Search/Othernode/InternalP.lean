import Track4.Sp.Fn.Search.Othernode.InternalA
import Track4.Sp.Fn.Search.Firstpath.Loop1

/-!
# `othernode0`: the internal path in the process (index 292 to 311)

* `OAtI`: the node off the leaf path at index 307: `OChosen`'s facts with `tc ≥ 0` (the target
  cell's words `tw` in the target-cell node `nd`), `needshortprune = 0`; `r8`, `r15`, `rax` free.
* `oint_cheap`: `OChosen` at `L402690` (292) to `OAtI` at 307 with the statics at
  `cheapCheck false level` (the `needshortprune` test is not taken since `nsp = false`;
  `cheapautom` through the bundle's `cheapautom_sg`, `hD.cheapautom`).
* `OAtN`, `oint_next`: `OAtI` at 307 to index 311, after `nextelement(tcell, m, -1)` through
  `sparse_nextelement_spec` (`eax` is the cell's first element, `NextSpec`).
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv storeInt_val cheap_target statics_ref RefV RefQ rcx_level
  statics_tcv TcV)
open Track4.SparseDispatch (NausparseAt)
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep)
open NautyVerified.Proofs.Nextelement (NextSpec)

/-- The node off the leaf path at index 307 (or 292, with `st` before `cheapCheck`). -/
def OAtI (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre : Bool)
    (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (st : Search n) (s : MachineData) : Prop :=
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧
    chain.take (level - 1) = chain0.take (level - 1) ∧
    OBody E b (NautyStatics S ctx st pre false chain ⋆ (Heap ⋆ Z)) s ∧
    OSaved E b ∧ b .nc = nc ∧ b .code = code ∧
    BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1) ∧ b .tc = ct.1 ∧
    b .tcsz = ct.2.2.1 ∧ SetRep tw S.M ct.2.1 ∧ nd.2.2 = words tw ∧
    0 ≤ ct.1 ∧ ct.1 < n ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧
    s.regs.r14.toBitVec = nd.1 ∧ s.regs.r13.toBitVec = nd.2.1 ∧
    s.regs.r12 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32

/-- `OAtI` at index 311, after `nextelement(tcell, m, -1)`: `eax` is the cell's first element. -/
def OAtN (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre : Bool)
    (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (st : Search n) (s : MachineData) : Prop :=
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧
    chain.take (level - 1) = chain0.take (level - 1) ∧
    OBody E b (NautyStatics S ctx st pre false chain ⋆ (Heap ⋆ Z)) s ∧
    OSaved E b ∧ b .nc = nc ∧ b .code = code ∧
    BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1) ∧ b .tc = ct.1 ∧
    b .tcsz = ct.2.2.1 ∧ SetRep tw S.M ct.2.1 ∧ nd.2.2 = words tw ∧
    0 ≤ ct.1 ∧ ct.1 < n ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧
    s.regs.r14.toBitVec = nd.1 ∧ s.regs.r13.toBitVec = nd.2.1 ∧
    s.regs.r12 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    NextSpec tw S.M (-1) (s.regs.rax.toBitVec.setWidth 32).toInt

section targets
set_option maxRecDepth 100000

/-- The return address of the internal path's first `call nextelement` (index 310). -/
noncomputable abbrev onret0 : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 311)

set_option maxHeartbeats 0 in
theorem onret0_target : onret0 + 12825 = Fn.sparseNextelement := by
  rw [Fn.sparseNextelement, ← chunk027_addrOf' 0 (by decide)]
  decide +kernel

end targets

set_option maxHeartbeats 4000000 in
/-- **The `cheapautom` call** (index 292 to 307), off the leaf path. -/
theorem oint_cheap {UA : Prop} {dR : Nat} (hD : Dispatch.DispatchBundle UA dR dR) (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre : Bool)
    (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrsi : E.t.regs.rsi.toBitVec = S.ptn) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (htc : ct.1 ≠ -1)
    (hA : OChosen E S ctx pre false chain0 level nc code Z ct s) (hT : Tabs s)
    (hk : ∀ s', OAtI E S ctx pre chain0 level nc code Z ct
        (Hex.GraphIso.Nauty.cheapCheck false level ct.2.2.2) s' → Tabs s' →
      Eventually (Proc.step sparseImage) G
        ⟨⟨s', (letI := chunk019_layout; chunk019.toExecutable.addrOf 307)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G
      ⟨⟨s, (letI := chunk019_layout; chunk019.toExecutable.addrOf 292)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hbc, hret, hbtc, htcsz, htc1, htc2, hrsp,
    hdf, hr14, hr13, -, hr12, hrbp, hrbx, -⟩ := hA
  obtain ⟨htcsz', tw, hrep, hnd2⟩ := htcsz htc
  have htc0 : 0 ≤ ct.1 := by omega
  have hS : S.Ok n := by
    have h : s.dmem =⋆ NautyStatics S ctx ct.2.2.2 pre false chain ⋆
        (Heap ⋆ Z ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hnl := hS.nlt
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run019 (oseg_i0 E b s S ctx ct.2.2.2 pre chain (Heap ⋆ Z) hED hED' hrsp hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrcx1, hrbx1, hrbp1, h121, h131, h141, h151,
    hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrcx1 hrbx1 hrbp1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  rw [cheap_target]
  obtain ⟨hsi, hOk2, h'⟩ := statics_ref (fp_conv (by ac_rfl) hm1 :
    t1.dmem =⋆ NautyStatics S ctx ct.2.2.2 pre false chain ⋆
      (RetCell (letI := chunk019_layout; chunk019.toExecutable.addrOf 302) (E.a - BitVec.ofNat 64 8) ⋆
        ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z)))))
  have hp := hsi.partOk hOk2.nlt hl1
  have hF : t1.dmem =⋆ RetCell (letI := chunk019_layout; chunk019.toExecutable.addrOf 302)
      t1.regs.rsp.toBitVec ⋆ (Reserve 0 t1.regs.rsp.toBitVec ⋆
        (CellsAt 4 S.ptn (arrInt ct.2.2.2.ptn) n ⋆
          ((SgAt S.g S.gl ctx ⋆ (CellsAt 4 S.lab (arrInt ct.2.2.2.lab) n ⋆
            (Owned (4 * n) S.pWP ⋆ (RefineC.SetAt S.pA S.M ct.2.2.2.active ⋆
              (NausparseAt S.capD (ptr S.ws) ⋆ NautilAt))))) ⋆
            (RefQ S ctx ct.2.2.2 pre false chain ⋆
              ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z))))))) := by
    rw [hrsp1, Reserve, Owned.zero, emp_sep]
    exact fp_conv (by unfold RefV; ac_rfl) h'
  refine ProcSpec.call (ProcSpec.tabs (hD.cheapautom ct.2.2.2.ptn
    level n S.ptn _ _)) ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, by rw [hrdi1, hrbp]; exact hrsi,
      by rw [rcx_level hrsi1, hrbx, hrdx], hrdx1, hrcx1, hp.ptnSize,
      hp.ptnSmall, hp.ptnLast, by omega, by omega⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  rintro os' s2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, -⟩, hrax2, hdm2⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  have hB2 : OBody E b (NautyStatics S ctx ct.2.2.2 pre false chain ⋆ (Heap ⋆ Z)) s2 := by
    show s2.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _)
    rw [obody_call E 0 0 (by omega) hED', show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero,
      Owned.zero, emp_sep, emp_sep, hdm2]
    exact sep_mono (fun _ h => owned_of_cell h) (fun _ h => h) hm1
  refine run019 (oseg_i1 E b s2 S ctx ct.2.2.2 pre false chain level (Heap ⋆ Z)
    (Hex.GraphIso.Nauty.cheapautom ct.2.2.2.ptn level n)
    hrax2 (by rw [sbx, hrbx1, hrbx, hrdx]) (by omega) hB2) hT2 ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hrsp3, hdf3, hrbx3, hrbp3, h123, h133, h143, h153, hB3⟩ hT3
  simp only at hpc3 hrsp3 hdf3 hrbx3 hrbp3 h123 h133 h143 h153 hB3 hT3
  subst hpc3
  have heq : Hex.GraphIso.Nauty.cheapCheck false level ct.2.2.2 = (if !Hex.GraphIso.Nauty.cheapautom
      ct.2.2.2.ptn level n then { ct.2.2.2 with noncheaplevel := level + 1 } else ct.2.2.2) := by
    simp only [Hex.GraphIso.Nauty.cheapCheck, Bool.not_false, Bool.true_or, Bool.true_and]
  refine hk s3 ⟨b, chain, nd, tw, hnd, hok, htake, by rw [heq]; exact hB3, hsv, hbnc, hbc, hret,
    hbtc, htcsz', hrep, hnd2, htc0, htc2, by rw [hrsp3, hrsp2, hrsp1]; bv_omega,
    by rw [hdf3, hdf2], by rw [h143, s14, h141]; exact hr14, by rw [h133, s13, h131]; exact hr13,
    by rw [h123, s12, h121]; exact hr12, by rw [hrbp3, sbp, hrbp1]; exact hrbp,
    by rw [hrbx3, sbx, hrbx1]; exact hrbx⟩ hT3

set_option maxHeartbeats 4000000 in
/-- **The target cell's first element** (index 307 to 311). -/
theorem oint_next (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre : Bool)
    (chain0 : List TcNode) (level nc code : Nat) (Z : Mem 64 → Prop)
    (ct : Int × VSet n × Nat × Search n) (st : Search n) (s : MachineData) (os : OS)
    (G : Proc → Prop) (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hA : OAtI E S ctx pre chain0 level nc code Z ct st s) (hT : Tabs s)
    (hk : ∀ s', OAtN E S ctx pre chain0 level nc code Z ct st s' → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', onret0⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G
      ⟨⟨s, (letI := chunk019_layout; chunk019.toExecutable.addrOf 307)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbc, hret, hbtc, htcsz, hrep, hnd2,
    htc1, htc2, hrsp, hdf, hr14, hr13, hr12, hrbp, hrbx⟩ := hA
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run019 (oseg_i2 E b s S ctx st pre false chain (Heap ⋆ Z) hED hED' hrsp hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrbx1, hrbp1, h121, h131, h141, h151,
    hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrbx1 hrbp1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  show Eventually (Proc.step sparseImage) G (⟨⟨t1, onret0 + 12825⟩, os, none⟩ : Proc)
  rw [onret0_target]
  obtain ⟨-, hOk2, Q, hQ, -⟩ := statics_tcv (R := RetCell onret0 (E.a - BitVec.ofNat 64 8) ⋆
    ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z)))) (fp_conv (by ac_rfl) hm1) hnd
  have hMl := hOk2.Mlt
  have hM1 := hOk2.M1
  have hF : t1.dmem =⋆ RetCell onret0 t1.regs.rsp.toBitVec ⋆ (Reserve 0 t1.regs.rsp.toBitVec ⋆
      (Fn.WordsAt nd.2.1 tw S.M ⋆
        ((SgAt S.g S.gl ctx ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
          (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ NausparseAt S.capD (ptr S.ws)))) ⋆
          (Q ⋆ ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z))))))) := by
    rw [hrsp1, Reserve, Owned.zero, emp_sep, wordsAt_eq, ← hnd2]
    exact fp_conv (by unfold TcV; ac_rfl) hQ
  refine ProcSpec.call (ProcSpec.tabs (Fn.sparse_nextelement_spec tw S.M (-1) nd.2.1 _ _))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, by rw [hrdi1]; exact hr13, hrsi1, hrdx1, hM1, by omega,
      Int.le_refl _, by omega⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  rintro os' s2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, -⟩, hnx, hdm2⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  have hB2 : OBody E b (NautyStatics S ctx st pre false chain ⋆ (Heap ⋆ Z)) s2 := by
    show s2.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _)
    rw [obody_call E 0 0 (by omega) hED', show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero,
      Owned.zero, emp_sep, emp_sep, hdm2]
    exact sep_mono (fun _ h => owned_of_cell h) (fun _ h => h) hm1
  exact hk s2 ⟨b, chain, nd, tw, hnd, hok, htake, hB2, hsv, hbnc, hbc, hret, hbtc, htcsz,
    hrep, hnd2, htc1, htc2, by rw [hrsp2, hrsp1]; bv_omega, hdf2,
    by rw [s14, h141]; exact hr14, by rw [s13, h131]; exact hr13, by rw [s12, h121]; exact hr12,
    by rw [sbp, hrbp1]; exact hrbp, by rw [sbx, hrbx1]; exact hrbx, hnx⟩ hT2

end Track4.Sp.Search.Othernode
