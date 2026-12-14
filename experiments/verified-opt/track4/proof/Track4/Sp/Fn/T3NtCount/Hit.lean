import Track4.Sp.Fn.T3NtCount.State

/-!
# `t3s_ntcount`: `HITS[j]++` (26-27, 35-36)

`fj_step0`: from `FJ` at half `0` (26), `HITS[j] += 1`, on to half `1` of neighbour `r + 1`
(28, `FI q (r + 1) 1`). `fj_step1`: from `FJ` at half `1` (35), to `.Ln_s2` (37, `FS q r`).
-/

namespace Track4.Sp.Fn.T3NtCount
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.RefineSg

section
variable [WellFormedLayout ntProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem fj_step0 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r : Nat) (d : CS) (j : Nat) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level)
    (hJ : FJ t P st split V0 V q r 0 d j s) :
    Eventually (step1 ntProg.toExecutable) (fun m =>
      m.pc = ntProg.toExecutable.addrOf 28 ∧
        FI t P st split V0 { V with w3 := upd V.w3 j (V.w3 j + 1) } q (r + 1) 1 m.data)
      ⟨s, ntProg.toExecutable.addrOf 26⟩ := by
  have hC := hJ.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hj := hJ.hj
  have hc3 : P.n ≤ (P.b .work3Sz).toNat := hF.c3
  have hb3 := hF.b3
  have hn1 := hF.nm.nlt
  have hcr := hJ.crel
  have hwj : V.w3 j = (d.2.1[j]! : Int) := hcr.hits j hj
  have hsm := hJ.small
  have hsb := sg_bounds hm
  have hr : r < deg (Graph.ofGraph P.G) (withScrX st V0.w3) q := hJ.hr
  have hpar : (deg (Graph.ofGraph P.G) (withScrX st V0.w3) q - r + 0) % 2 = 0 := hJ.par
  have hrow : off P st q + r < 2 ^ 40 := by
    obtain ⟨hei, -⟩ := nbr_bounds (V0w := V0.w3) hv hJ.hq hJ.hr
    have := hsb.ndeLt; show P.G.offsets[st.lab[q]!]! + r < 2 ^ 40; omega
  obtain ⟨F3, h3⟩ := w3_load hm (show j < (P.b .work3Sz).toNat by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    kaddr; simp only [cellAddr, hC.rbx, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have ev : 1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 j))) = BitVec.ofInt 32 (V.w3 j + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_add, BitVec.add_comm]; rfl
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev]
  rw [store_sep' (hd := ?hd) (h_mem := at_eq h3 ?ea) (h_len := Int.toBytes_length _ _)]
  case hd => rfl
  case ea =>
    kaddr; simp only [cellAddr, hC.rbx, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = cellAddr 4 P.p3 j := by
    rw [← hA]; kaddr; simp only [cellAddr, hC.rbx, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  subst eA
  have hw0 : 0 ≤ V.w3 j + 1 := by
    rw [hwj]; exact (show (0 : Int) ≤ ((d.2.1[j]! : Nat) : Int) + 1 by omega)
  have hw1 : V.w3 j + 1 < 2 ^ 31 := by
    rw [hwj]; exact (show ((d.2.1[j]! : Nat) : Int) + 1 < 2 ^ 31 by omega)
  rw [toInt_ofInt32_small hw0 hw1] at hX
  have hm1 : dm1 =⋆ Body P { V with w3 := upd V.w3 j (V.w3 j + 1) } := by
    rw [← hX]; exact w3_store hm (show j < (P.b .work3Sz).toNat by omega) _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store h3 (Int.toBytes_length _ _) _
  clear hX
  exact .done _ ⟨rfl, ⟨NC.store hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm1 hab1 hC.at_.fr
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hJ.hq, hJ.hsq, (show r + 1 < deg (Graph.ofGraph P.G) (withScrX st V0.w3) q by omega),
    (show (deg (Graph.ofGraph P.G) (withScrX st V0.w3) q - (r + 1) + 1) % 2 = 0 by omega), hJ.rdi, by rw [hJ.edge]; exact hJ.r8,
    by rw [hJ.edge]; exact hcr.inc hj, by rw [hJ.rdx]; exact rdxA_next P st q r hrow, hJ.rbp⟩⟩

set_option maxHeartbeats 8000000 in
theorem fj_step1 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r : Nat) (d : CS) (j : Nat) (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level)
    (hJ : FJ t P st split V0 V q r 1 d j s) :
    Eventually (step1 ntProg.toExecutable) (fun m =>
      m.pc = ntProg.toExecutable.addrOf 37 ∧
        FS t P st split V0 { V with w3 := upd V.w3 j (V.w3 j + 1) } q r m.data)
      ⟨s, ntProg.toExecutable.addrOf 35⟩ := by
  have hC := hJ.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hj := hJ.hj
  have hc3 : P.n ≤ (P.b .work3Sz).toNat := hF.c3
  have hb3 := hF.b3
  have hn1 := hF.nm.nlt
  have hcr := hJ.crel
  have hwj : V.w3 j = (d.2.1[j]! : Int) := hcr.hits j hj
  have hsm := hJ.small
  have hsb := sg_bounds hm
  have hr := hJ.hr
  have hpar := hJ.par
  have hrow : off P st q + r < 2 ^ 40 := by
    obtain ⟨hei, -⟩ := nbr_bounds (V0w := V0.w3) hv hJ.hq hJ.hr
    have := hsb.ndeLt; show P.G.offsets[st.lab[q]!]! + r < 2 ^ 40; omega
  obtain ⟨F3, h3⟩ := w3_load hm (show j < (P.b .work3Sz).toNat by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    kaddr; simp only [cellAddr, hC.rbx, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have ev : 1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 j))) = BitVec.ofInt 32 (V.w3 j + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_add, BitVec.add_comm]; rfl
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev]
  rw [store_sep' (hd := ?hd) (h_mem := at_eq h3 ?ea) (h_len := Int.toBytes_length _ _)]
  case hd => rfl
  case ea =>
    kaddr; simp only [cellAddr, hC.rbx, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = cellAddr 4 P.p3 j := by
    rw [← hA]; kaddr; simp only [cellAddr, hC.rbx, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  subst eA
  have hw0 : 0 ≤ V.w3 j + 1 := by
    rw [hwj]; exact (show (0 : Int) ≤ ((d.2.1[j]! : Nat) : Int) + 1 by omega)
  have hw1 : V.w3 j + 1 < 2 ^ 31 := by
    rw [hwj]; exact (show ((d.2.1[j]! : Nat) : Int) + 1 < 2 ^ 31 by omega)
  rw [toInt_ofInt32_small hw0 hw1] at hX
  have hm1 : dm1 =⋆ Body P { V with w3 := upd V.w3 j (V.w3 j + 1) } := by
    rw [← hX]; exact w3_store hm (show j < (P.b .work3Sz).toNat by omega) _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store h3 (Int.toBytes_length _ _) _
  clear hX
  exact .done _ ⟨rfl, ⟨NC.store hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hm1 hab1 hC.at_.fr
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hJ.hq, hJ.hsq, hJ.hr, hJ.par, hJ.rdi, by rw [hJ.edge]; exact hJ.r8,
    by rw [hJ.edge]; exact hcr.inc hj, hJ.rdx, hJ.rbp⟩⟩

end
end Track4.Sp.Fn.T3NtCount
