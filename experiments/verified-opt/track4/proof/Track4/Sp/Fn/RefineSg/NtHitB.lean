import Track4.Sp.Fn.RefineSg.NtHitA
import Track4.Sp.Fn.RefineSg.NtHitP

/-!
# `refine_sg`'s nontrivial pass, part 2b: around the `sortints` call (1147-1153)

`nh_1147`: `rdi = HITCELL` (slot `0x18`), `esi = r8d`, slot `0x10 := r11d`, `call sortints`: `SK` at
`sortints`' entry. `nh_1152`: back from it, `r11d` reloaded from slot `0x10`, to `L40b288` (519).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.IO (rip_addr)

/-- The body but the return-address slot `r - 192` (`sortints`' frame). -/
def HB (P : RP) (V : BV) : Mem 64 → Prop := Owned 720 (P.r - 912#64) ⋆ rest P V 0

theorem hb_body_eq (P : RP) (V : BV) : Body P V = Owned 8 (P.r - 192#64) ⋆ HB P V := by
  rw [body_focus P V 0 (by decide)]
  have e0 : (items P V)[0]'(by simp [items]) = Owned 728 (P.r - 912#64) := rfl
  rw [e0, show (728 : Nat) = 720 + 8 from rfl, Owned.split 720 8 _ (by omega),
    show P.r - 912#64 + BitVec.ofNat 64 720 = P.r - 192#64 by bv_omega]
  unfold HB; ac_rfl

/-- The value facts of `HX`. -/
theorem HX.hv {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V0 V : BV}
    {s : MachineData} (h : HX t P st split V0 V s) : HV P st split V0 V :=
  ⟨h.nc.vlab, h.nc.vptn, h.nc.vnc, h.nc.vaw, h.nc.vw1, h.nc.vw2, h.nc.vst1, h.nc.vmk2, h.nc.vst2,
    h.nc.rep, h.nc.fr24, h.nc.fr40, h.nc.s18, h.crel.hits, h.crel.hhi, h.crel.mkb, h.s08, h.s74⟩

/-- **At `sortints`' entry** (called from 1151, back to `ret`). -/
structure SK (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (ret : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 192#64
  df : s.df = false
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ RetCell ret (P.r - 192#64) ⋆ HB P V
  hv : HV P st split V0 V
  touched : ∀ i < (ntC P st V0.w3 split).2.2.size, V.w4 i = ((ntC P st V0.w3 split).2.2[i]! : Int)
  pos : 1 < (ntC P st V0.w3 split).2.2.size
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  r14 : s.regs.r14.toBitVec = P.p1
  rbx : s.regs.rbx.toBitVec = P.p3
  rdi : s.regs.rdi.toBitVec = P.p4
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (ntC P st V0.w3 split).2.2.size
  s10 : Int.toBytes 4 (V.fr .s10) = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt

/-- **Back from `sortints`** (1152): `HITCELL` sorted. -/
structure SR (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (s : MachineData) : Prop where
  at_ : At t P V s
  hv : HV P st split V0 V
  cells : ∀ i < (ntT P st V0.w3 split).size, V.w4 i = ((ntT P st V0.w3 split)[i]! : Int)
  pos : 1 < (ntC P st V0.w3 split).2.2.size
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  r14 : s.regs.r14.toBitVec = P.p1
  rbx : s.regs.rbx.toBitVec = P.p3
  s10 : Int.toBytes 4 (V.fr .s10) = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem nh_1147 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (s : MachineData) (hH : HX t P st split V0 V s) (h1 : 1 < (ntC P st V0.w3 split).2.2.size) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 1152 1555) + -15356 ∧
        ∃ x, SK t P st split V0 { V with fr := setF V.fr .s10 x }
          (refineSgProg.toExecutable.addrOf (min 1152 1555)) m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1147⟩ := by
  have hC := hH.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have e18 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s18.width (V.fr .s18))) = P.p4 := by
    rw [show RSF.s18.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s18
  obtain ⟨F18, h18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h18 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e18]
  obtain ⟨F10, h10⟩ := fr_load4 hm .s10 rfl
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s10 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl)
  clear hX
  rw [hb_body_eq] at hm1
  have hc := Kraken.Stack.Owned.elim hm1
  have hbs := hc.choose_spec.1
  have hmc1 := hc.choose_spec.2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hmc1 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 192#64 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, _, ⟨by simp only [hrsp] <;> bv_omega, hC.at_.mach.df,
    frOk_set hC.at_.fr (by decide) _, Mem.storeInt_sep _ 8 _ _ _ ⟨hmc1, hbs⟩ _,
    hH.hv.setfr .s10 (by decide) _, hH.crel.touched, h1, hC.regs.lab, hC.regs.ptn, hC.r14, hC.rbx,
    rfl, ?_, ?_⟩⟩
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r8.toBitVec.toNat)) = _
    rw [Track4.Fn.RefineP.pk_sw3264, hH.r8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · simp only [setF_self]
    rw [toBytes4_lo32]
    show Int.toBytes 4 (BitVec.ofNat 32 s.regs.r11.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hC.regs.level]

set_option maxHeartbeats 4000000 in
theorem nh_1152 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (s : MachineData) (hR : SR t P st split V0 V s) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 519 1555) ∧
        At t P V m.data ∧ LoopRegs P m.data ∧ m.data.regs.r14.toBitVec = P.p1 ∧
          m.data.regs.rbx.toBitVec = P.p3)
      ⟨s, refineSgProg.toExecutable.addrOf 1152⟩ := by
  have hm := hR.at_.mem
  have hrsp := hR.at_.mach.rsp
  obtain ⟨F10, h10⟩ := fr_load4 hm .s10 rfl
  have hl : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s10))) = BitVec.ofNat 32 P.level := by
    rw [hR.s10, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hl]
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨⟨hrsp, hR.at_.mach.df, hR.at_.mach.rom⟩, hR.at_.fr, hm⟩,
    ⟨hR.lab, hR.ptn, by
      show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 P.level)) = _
      exact Track4.Fn.RefineP.pk_sw3264 _⟩, hR.r14, hR.rbx⟩

end
end Track4.Sp.Fn.RefineSg
