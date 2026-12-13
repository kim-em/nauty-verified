import Track4.Sp.Fn.RefineSg.TrivB
import Track4.Sp.Fn.RefineSg.TrivCP

/-!
# `refine_sg`'s trivial pass, part B2: the scan's setup (directives 792-803)

`tb_b`: `TB792` -> the scan head 804 (`TS`, no edge done).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)
open Track4.IO (rip_addr bv_ne_zero)

/-- `Rep` with a frame slot other than `0x24` changed. -/
theorem rep_fr {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (f : RSF) (hf : f ≠ .s24)
    (x : Int) : Rep P { V with fr := setF V.fr f x } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, by
    show BitVec.ofInt 32 (setF V.fr f x .s24) = _
    rw [setF_ne _ _ (Ne.symm hf)]; exact h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

/-- `lea (a, y, 4)` with `y = x`. -/
theorem tb_lea4 (a y : BitVec 64) (x : Nat) (hy : y = BitVec.ofNat 64 x) (hx : 4 * x < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 y.toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a + BitVec.ofNat 64 (4 * x) := by
  subst hy
  have ha := a.isLt
  rw [BitVec.toInt_eq_toNat_cond (BitVec.ofNat 64 (BitVec.ofNat 64 x).toNat)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt,
    BitVec.ofInt_toInt, show Int64.toInt 0 = 0 from rfl]
  split <;> omega

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem tb_b (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hv : st.Valid P.level) (hB : TB792 t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 804 1555) ∧
        ∃ x, TS t P st split { V with fr := setF V.fr .s30 x } 0 m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 792⟩ := by
  have hC := hB.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have r792 := hAd.ripC.r792
  have r795 := hAd.ripC.r795
  have r796 := hAd.ripC.r796
  have r798 := hAd.ripC.r798
  obtain ⟨F4, hF4⟩ := b_load hm .work4
  obtain ⟨Fm2, hFm2⟩ := b_load hm .vmark2
  obtain ⟨F1, hF1⟩ := b_load hm .work1
  obtain ⟨F68, h68⟩ := fr_load hm .s68
  obtain ⟨F30, h30⟩ := fr_load hm .s30
  have e68 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s68.width (V.fr .s68))) = P.L.e := by
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (V.fr .s68))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, hC.at_.fr.e]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r792]
    exact at_eq hF4 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h68 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 104) = 104#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r795]
    exact at_eq hFm2 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r796]
    exact at_eq hF1 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h30 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access,
    Kraken.Effects.All, e68, nausparse_width, ofInt_ofBytes_toBytes 64 8 rfl]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s30 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl) rfl
  clear hX
  rename_i vd fl
  have hsb := sg_bounds hm
  have hnd := hsb.ndeLt
  obtain ⟨hl, hrow⟩ := tb_row_bounds hv hC.lt
  have hvd : vd = BitVec.ofNat 64 (P.G.offsets[st.lab[split]!]! + P.g.degree st.lab[split]!) := by
    simp (config := { zetaDelta := true }) only [vd, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, hB.rcx, hB.rdx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  clear_value vd fl
  subst hvd
  simp only [ofNat_toNat_bv] at hm1
  obtain ⟨Fm1, hFm1⟩ := b_load hm1 .vmark1
  obtain ⟨vn, hvn, Fn, hFn⟩ := sa_n_load hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r798]
    exact at_eq hFm1 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nausparse_width,
    ofInt_ofBytes_toBytes 64 8 rfl]
  rename_i vx _
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true }) only [vx, BitVec.xor_self]
  clear_value vx
  subst hvx
  have hn32 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)) = BitVec.ofNat 32 P.n := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, hvn, BitVec.ofInt_natCast]
  have hn1 := hF.nm.nlt
  have hrow' : P.G.offsets[st.lab[split]!]! + P.g.degree st.lab[split]! ≤ P.G.neighbors.size := hrow
  have hregs := hC.regs
  refine .done _ ⟨rfl, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      frOk_set hC.at_.fr (by decide) (BitVec.ofInt 64 (P.b .work4)).toInt, hm1⟩, rep_fr hC.rep .s30 (by decide) (BitVec.ofInt 64 (P.b .work4)).toInt,
      ⟨hregs.lab, hregs.ptn, hregs.level⟩, hC.lc, ?_, ?_, hB.rbx, hB.r13, ?_, rfl, rfl, rfl, rfl, ?_⟩,
    scanP_zero, mkRel_init hB.fresh1, mkRel_init hB.fresh2, w4Rel_init _, rfl, ?_, hB.d0⟩⟩
  · show BitVec.ofInt 64 (setF V.fr .s30 (BitVec.ofInt 64 (P.b .work4)).toInt .s08) = _
    rw [setF_ne _ _ (by decide)]; exact hB.s08
  · show BitVec.ofInt 64 (setF V.fr .s30 (BitVec.ofInt 64 (P.b .work4)).toInt .s30) = _
    rw [setF_self, BitVec.ofInt_toInt]
  · exact tb_lea4 P.L.e _ _ rfl (by omega)
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)))) = _
    rw [hn32]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · rw [Nat.add_zero]
    exact tb_lea4 P.L.e s.regs.rcx.toBitVec _ hB.rcx (by omega)
