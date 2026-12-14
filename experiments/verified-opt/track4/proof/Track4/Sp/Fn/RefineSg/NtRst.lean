import Track4.Sp.Fn.RefineSg.NtReset
import Track4.Sp.Fn.RefineSg.StartA

/-!
# `refine_sg`'s nontrivial pass, part 0b: the stamp overflow (directives 1195-1209)

`nr_b` (1195-1203): `memset(vmark1, 0, 2 vmark1_sz)` set up and called (`MsK`).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr bv_ne_zero)

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
/-- `L40bcb0` (1195-1203): `rax = vmark1_sz` (nonzero), `rdi = vmark1`, `rdx = 2 rax`,
`esi = 0`, `r11d` spilled to slot `0x08`, `call memset`. -/
theorem nr_b (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hO : NtOv t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 1204 1555) + -41859 ∧
        ∃ x, MsK t P st split V x (refineSgProg.toExecutable.addrOf (min 1204 1555)) m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1195⟩ := by
  have hm := hO.at_.mem
  have hrsp := hO.at_.mach.rsp
  have hab := hO.at_.mach.rom.2
  have r1196 := hAd.ripC.r1196
  have r1199 := hAd.ripC.r1199
  have hc0 := hF.szs .vmark1Sz (by decide) (by decide)
  have hmc := hF.mc1
  have hn0 := hF.nm.n0
  have hmc' : ((P.mc1 : Nat) : Int) = P.b .vmark1Sz := Int.toNat_of_nonneg hc0.2
  obtain ⟨Fw, hw⟩ := b_load hm .vmark1Sz
  rw [nausparse_width] at hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1196]
    exact at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hrax : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b NausparseF.vmark1Sz))) =
      BitVec.ofNat 64 P.mc1 := by
    rw [ofInt_ofBytes_toBytes 64 8 rfl, ← hmc', BitVec.ofInt_natCast]
  simp only [hrax]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 P.mc1 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self, ofNat_toNat_bv]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 P.mc1 == BitVec.zero 64) = false :=
    bv_ne_zero (by
      rw [BitVec.toNat_ofNat]
      have h1 : P.n ≤ P.mc1 := hmc
      have h4 : P.mc1 < 2 ^ 62 := by
        have := hc0.1; have e : P.mc1 = (P.b .vmark1Sz).toNat := rfl; omega
      rw [Nat.mod_eq_of_lt (by omega)]; omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Fv, hv⟩ := b_load hm .vmark1
  rw [nausparse_width] at hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1199]
    exact at_eq hv rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F8, h8⟩ := fr_load4 hm .s08 rfl
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine at_eq h8 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s08 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl)
  clear hX
  rw [ms_body_eq] at hm1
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
  have hmc2 : P.mc1 < 2 ^ 62 := by
    have := hc0.1; have e : P.mc1 = (P.b .vmark1Sz).toNat := rfl; omega
  refine .done _ ⟨rfl, _, ⟨by simp only [hrsp] <;> bv_omega, hO.at_.mach.df, by exact hO.at_.fr,
    Mem.storeInt_sep _ 8 _ _ _ ⟨sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun m hm => (owned_iff_cells 2 P.mc1 P.pm1 (by omega) m).mpr ⟨_, hm⟩) (fun _ h => h) h)
      hmc1, hbs⟩ _, hO.rep, hO.regs.lab, hO.regs.ptn, hO.lt, hO.rbp, hO.code, ?_, ?_, ?_, ?_, hO.s40⟩⟩
  · rw [toBytes4_lo32]
    show Int.toBytes 4 (BitVec.ofNat 32 s.regs.r11.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hO.regs.level]
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b NausparseF.vmark1))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl]
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
  · show (BitVec.ofNat 64 (BitVec.ofNat 64 P.mc1).toNat + BitVec.ofInt 64
      ((BitVec.ofNat 64 (BitVec.ofNat 64 P.mc1).toNat).toInt * 1) + BitVec.ofInt 64 (Int64.toInt 0)).toNat = _
    rw [ofNat_toNat_bv, Int.mul_one, BitVec.ofInt_toInt, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
      BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
end
end Track4.Sp.Fn.RefineSg
