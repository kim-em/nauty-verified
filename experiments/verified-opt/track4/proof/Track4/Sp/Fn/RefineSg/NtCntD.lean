import Track4.Sp.Fn.RefineSg.NtCntB

/-!
# `refine_sg`'s nontrivial pass, part 1d: `HITS[j]++` (472-473) and the first touch (488-493)

`ij_step`: from `IJ` (472), `HITS[j] += 1`, to `IK` (474). `ih_m`: from `IM` (488), `vmark1[k] := stamp`,
`HITCELL[hitcells] := k`, `edi = hitcells + 1`, `r11d` reloaded, to the clearing loop `CL` at `p = k` (494).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.IO (rip_addr)

theorem toInt_ofInt32_small {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem toInt_ofInt16_small {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 15) : (BitVec.ofInt 16 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `store_sep` for a state whose memory is `m` up to defeq. -/
theorem store_sep' {m : Mem 64} (s : MachineData) (addr : BitVec 64) (w : Width) (v : w.type)
    (ret : MachineData → Effects) (bs : List UInt8) (R : Mem 64 → Prop) (hd : s.dmem = m)
    (h_mem : m =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    MachineData.store s addr v ret =
      Kraken.require_access Kraken.Effects.require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret { s with dmem := Mem.storeInt m addr w.bytes v.toInt }) := by
  subst hd; exact store_sep s addr w v ret bs R h_mem h_len

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
theorem ij_step (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r : Nat) (d : CS) (j : Nat) (s : MachineData) (hF : Fixed t P)
    (hJ : IJ t P st split V0 V q r d j s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 474 1555) ∧
        IK t P st split V0 { V with w3 := upd V.w3 j (V.w3 j + 1) } q r m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 472⟩ := by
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
  obtain ⟨F3, h3⟩ := w3_load hm (show j < (P.b .work3Sz).toNat by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    kaddr; simp only [cellAddr, hC.rbx, hJ.rsi, Int.natCast_one,
      show BitVec.ofInt 64 (1 : Int) = 1#64 from rfl, BitVec.mul_one]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have ev : 1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 j))) = BitVec.ofInt 32 (V.w3 j + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_add, BitVec.add_comm]; rfl
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev]
  rw [store_sep' (hd := ?hd) (h_mem := at_eq h3 ?ea) (h_len := Int.toBytes_length _ _)]
  case hd => rfl
  case ea =>
    kaddr; simp only [cellAddr, hC.rbx, hJ.rsi, Int.natCast_one,
      show BitVec.ofInt 64 (1 : Int) = 1#64 from rfl, BitVec.mul_one]
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = cellAddr 4 P.p3 j := by
    rw [← hA]; kaddr; simp only [cellAddr, hC.rbx, hJ.rsi, Int.natCast_one,
      show BitVec.ofInt 64 (1 : Int) = 1#64 from rfl, BitVec.mul_one]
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
    hJ.hq, hJ.hsq, hJ.hr, hJ.s10, hJ.s08, by rw [hJ.edge]; exact hJ.r8,
    by rw [hJ.edge]; exact hcr.inc hj, hJ.rdx, hJ.rbp⟩⟩

set_option maxHeartbeats 8000000 in
theorem ih_m (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (q r j k : Nat) (s : MachineData) (hF : Fixed t P)
    (hM : IM t P st split V0 V q r j k s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 494 1555) ∧
        CL t P st split V0 { V with mk1 := upd V.mk1 k V0.st1, w4 := upd V.w4 (cE P st V0.w3 split q r).2.2.size (k : Int) }
          q r j k k m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 488⟩ := by
  have hI := hM.ih
  have hC := hI.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hfr := hM.fr
  have hk := hfr.hk
  have hn1 := hF.nm.nlt
  have hmc1 : P.n ≤ (P.b .vmark1Sz).toNat := hF.mc1
  have hc4 : P.n ≤ (P.b .work4Sz).toNat := hF.c4
  have hb4 := hF.b4
  have hcr := hI.crel
  have hst := hC.rep.marks.st1
  have hst1 : V.st1 = V0.st1 := hC.vst1
  obtain ⟨F18, h18⟩ := fr_load hm .s18
  have e18 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s18.width (V.fr .s18))) = P.p4 := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s18))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.s18]
  obtain ⟨Fm, hml⟩ := mk1_load hm (show k < (P.b .vmark1Sz).toNat by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h18 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hml ?_
    kaddr; rw [hM.rdi]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access,
    Kraken.Effects.All, e18]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = cellAddr 2 P.pm1 k := by rw [← hA]; kaddr; rw [hM.rdi]
  subst eA
  have e9 : (BitVec.ofNat 16 s.regs.r9.toNat).toInt = V0.st1 := by
    show (BitVec.ofNat 16 s.regs.r9.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hC.r9]; exact toInt_ofInt16_small (by omega) (by omega)
  rw [e9] at hX
  have hm1 : dm1 =⋆ Body P { V with mk1 := upd V.mk1 k V0.st1 } := by
    rw [← hX]; exact mk1_store hm (show k < (P.b .vmark1Sz).toNat by omega) _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store hml (Int.toBytes_length _ _) _
  clear hX
  obtain ⟨F4, h4⟩ := w4_load hm1 (i := (cE P st V0.w3 split q r).2.2.size)
    (show _ < (P.b .work4Sz).toNat by (have h1 := hfr.tsz; have h2 : (cE P st V0.w3 split q r).2.2.size = (edgesTo (Graph.ofGraph P.G) (withScrX st V0.w3)
      (countTo (Graph.ofGraph P.G) (withScrX st V0.w3) split q) q r).2.2.size := rfl; omega))
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4 ?_
    kaddr; simp only [cellAddr, hI.r8, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    have h1 := hfr.tsz
    generalize (cE P st V0.w3 split q r).2.2.size = T at h1 ⊢
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = cellAddr 4 P.p4 (cE P st V0.w3 split q r).2.2.size := by
    rw [← hA]; kaddr; simp only [cellAddr, hI.r8, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    have h1 := hfr.tsz
    generalize (cE P st V0.w3 split q r).2.2.size = T at h1 ⊢
    bv_omega
  subst eA
  have ec : (BitVec.ofNat 32 s.regs.rcx.toNat).toInt = (k : Int) := by
    show (BitVec.ofNat 32 s.regs.rcx.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hM.rcx, toInt_ofNat32 (by omega)]
  rw [ec] at hX
  have hm2 : dm2 =⋆ Body P { V with mk1 := upd V.mk1 k V0.st1, w4 := upd V.w4 (cE P st V0.w3 split q r).2.2.size (k : Int) } := by
    rw [← hX]; exact w4_store hm1 (show _ < (P.b .work4Sz).toNat by (have h1 := hfr.tsz; have h2 : (cE P st V0.w3 split q r).2.2.size = (edgesTo (Graph.ofGraph P.G) (withScrX st V0.w3)
      (countTo (Graph.ofGraph P.G) (withScrX st V0.w3) split q) q r).2.2.size := rfl; omega)) _
  have hab2 : Track4.Absent sparseBit 512 dm2 := by
    rw [← hX]; exact hab1.store h4 (Int.toBytes_length _ _) _
  clear hX
  obtain ⟨F8, h8⟩ := fr_load4 hm2 .s08 rfl
  have hs8 := hI.s08
  unfold S08L at hs8
  have e8 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s08))) = BitVec.ofNat 32 P.level := by
    rw [hs8, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h8 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e8]
  have c1 := (hcr.mark (show 0 ≤ V0.st1 by omega) hk).push k
  refine .done _ ⟨rfl, ⟨{ hC with
      at_ := ⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab2⟩, hC.at_.fr, hm2⟩
      regs := ⟨hC.regs.lab, hC.regs.ptn, ?_⟩
      r14 := hC.r14, r10 := hC.r10, rbx := hC.rbx, r13 := hC.r13, r9 := hC.r9 },
    hI.hq, hI.hsq, hI.hr, hI.s10, hI.s08, hfr, Nat.le_refl _, Nat.le_of_lt hfr.cell.2.1, ?_, ?_, hM.rsi,
    ?_, hI.rdx, hI.rbp⟩⟩
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 P.level)) = _
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · rw [clearTo_self]; exact c1
  · show s.regs.rax.toBitVec <<< 2 = _
    rw [hM.rax]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (s.regs.r8.toBitVec + BitVec.ofInt 64 (Int64.toInt 1)))) = _
    rw [hI.r8, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    have h1 := hfr.tsz
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

end
end Track4.Sp.Fn.RefineSg
