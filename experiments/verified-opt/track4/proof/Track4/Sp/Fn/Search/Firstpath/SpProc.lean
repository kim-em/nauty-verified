import Track4.Sp.Fn.Search.Firstpath.Sp
import Track4.Sp.Fn.Shortprune

/-!
# `firstpathnode0`: the `shortprune` call in the process (index 345 to 199)

* `AtRec`: `AtRet` with `needshortprune = 0` and `eax` arbitrary (the state at 199).
* `sp_proc`: `shortprune(tcell, fmptr - M, M)` intersects the target cell with the last stored
  pair's `mcr`, clears `needshortprune` and jumps to 199.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep)

section targets
set_option maxRecDepth 100000

/-- The return address of `call shortprune` (index 353). -/
noncomputable abbrev sret : Int64 := (letI := chunk020_layout; chunk020.toExecutable.addrOf 354)

set_option maxHeartbeats 0 in
theorem sret_target : sret + 11310 = Fn.sparseShortprune := by
  rw [Fn.sparseShortprune, ← chunk034_addrOf' 0 (by decide)]
  decide +kernel

end targets

section J
attribute [local instance] chunk020_layout

/-- Index 354: `jmp L4032d4` (199). -/
theorem seg_j354 (s : MachineData) :
    Eventually (step1 chunk020.toExecutable)
      (fun t => t.pc = chunk020.toExecutable.addrOf 199 ∧ t.data = s)
      ⟨s, chunk020.toExecutable.addrOf 354⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

end J

/-- At 199: `AtRet` with `needshortprune = 0`, whatever `eax` holds. -/
def AtRec (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (chain0 : List TcNode)
    (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop) (tv : Nat) (cl : VSet n)
    (st : Search n) (idx : Nat) (s : MachineData) : Prop :=
  ∃ rv, AtRet E S ctx chain0 level ncv tc tv1 tcsz Z tv cl st false idx rv s

set_option maxHeartbeats 4000000 in
/-- **The `shortprune` call** (index 345 to 199). -/
theorem sp_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (st : Search n) (idx : Nat) (rv : Int) (s : MachineData) (os : OS)
    (G : Proc → Prop)
    (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hK : 0 < st.autos.size)
    (hA : AtRet E S ctx chain0 level ncv tc tv1 tcsz Z tv cl st true idx rv s) (hT : Tabs s)
    (hk : ∀ s1, AtRec E S ctx chain0 level ncv tc tv1 tcsz Z tv
        (cl.inter st.autos[st.autos.size - 1]!.2) st idx s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) G
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf 199)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 345)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hlen, hB, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc',
    htcsz, hrep, hnd2, hrsp, hdf, hr15, hr14, hrbx, hrbp, hr12, hr13, -⟩ := hA
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run020 (seg_sp E b s S ctx st false chain (Heap ⋆ Z) hED hED' hrsp hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrbx1, hrbp1, h121, h131, h141, h151,
    hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrbx1 hrbp1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  show Eventually (Proc.step sparseImage) G (⟨⟨t1, sret + 11310⟩, os, none⟩ : Proc)
  rw [sret_target]
  have hm2 : t1.dmem =⋆ NautyStatics S ctx st false false chain ⋆
      (RetCell sret (E.a - BitVec.ofNat 64 8) ⋆ (Reserve 0 (E.a - BitVec.ofNat 64 8) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z)))))) :=
    fp_conv (by ac_rfl) hm1
  obtain ⟨hsi, hS, w2, Q, hw2, hm3, hback⟩ := statics_sp hm2 hnd hK
  have hMl := hS.Mlt
  rw [hnd2] at hm3
  have hF : t1.dmem =⋆ RetCell sret t1.regs.rsp.toBitVec ⋆ (Reserve 0 t1.regs.rsp.toBitVec ⋆
      (CellsAt 8 nd.2.1 (words tw) S.M ⋆
        CellsAt 8 (cellAddr 8 S.ws (2 * S.M * (st.autos.size - 1) + S.M)) (words w2) S.M ⋆
        (Q ⋆ (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z))))))) := by
    rw [hrsp1]; exact fp_conv (by ac_rfl) hm3
  refine ProcSpec.call (ProcSpec.tabs (Fn.sparse_shortprune_spec tw w2 S.M nd.2.1
      (cellAddr 8 S.ws (2 * S.M * (st.autos.size - 1) + S.M)) _ sret))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, ?_, ?_, hrdx1, by omega⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  · rw [hrdi1, hr15]
  · rw [hrsi1, mcr_addr _ _ _ hK]
  rintro os' s2 ⟨⟨rfl, hrsp2, hdf2, hsv2, hm4⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  rw [hrsp1] at hm4
  have hm5 := hback (words fun i => tw i &&& w2 i) (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
    (Reserve 0 (E.a - BitVec.ofNat 64 8) ⋆ (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆
    ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z)))))) s2.dmem (fp_conv (by ac_rfl) hm4)
  have hlt : level - 1 < chain.length := by omega
  have hB2 : Body E b (NautyStatics S ctx st false false
      (chain.set (level - 1) (nd.1, nd.2.1, words fun i => tw i &&& w2 i)) ⋆ (Heap ⋆ Z)) s2 := by
    show s2.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _)
    rw [body_call E 0 0 (by omega) hED']
    exact fp_conv (by ac_rfl) hm5
  refine run020 (seg_j354 s2) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, ht3⟩ hT3
  simp only at hpc3 ht3 hT3
  subst hpc3 ht3
  refine hk t3 ⟨(t3.regs.rax.toBitVec.setWidth 32).toInt, b,
    chain.set (level - 1) (nd.1, nd.2.1, words fun i => tw i &&& w2 i),
    (nd.1, nd.2.1, words fun i => tw i &&& w2 i), fun i => tw i &&& w2 i,
    List.getElem?_set_self hlt, chainOk_set' hok hnd _,
    (List.take_set_of_le (Nat.le_refl _)).trans htake, by rw [List.length_set]; exact hlen, hB2, hsv,
    hbnc, hbtc, hbv8, hblab, hblv, hbtc', htcsz, NautyVerified.Spec.setRep_inter hrep hw2, rfl,
    by rw [hrsp2, hrsp1]; bv_omega, hdf2, by rw [s15, h151]; exact hr15,
    by rw [s14, h141]; exact hr14, by rw [sbx, hrbx1]; exact hrbx, by rw [sbp, hrbp1]; exact hrbp,
    by rw [s12, h121]; exact hr12, by rw [s13, h131]; exact hr13, BitVec.ofInt_toInt.symm⟩ hT3

end Track4.Sp.Search.Firstpath
