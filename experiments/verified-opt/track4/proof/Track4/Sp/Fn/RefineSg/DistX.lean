import Track4.Sp.Fn.RefineSg.DistDefs
import Track4.Sp.Fn.RefineSg.Bottom

/-!
# `refine_sg`'s distance split: the exit `L40af23` (317-328)

`rax = longcode`, `r9d = nactive`, `r11 = lab`, `r15d = level`, `r14 = ptn`, slot `0x28` =
`longcode xor 0x6b1d`, `eax = *numcells`; `nactive = 0` → the finish (692, `FinEntry`), else
329-334 (`StartC.g_329`) → the loop head (335, `Head`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **317-328** (then 329-334 when the queue is not empty). -/
theorem dx_317 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hD : DM t P st V s) (hsti : StI P st) :
    Eventually (step1 refineSgProg.toExecutable)
      (BotOut t P st fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 317⟩ := by
  have hA := hD.at_
  have hrep := hD.rep
  have hm := hA.mem
  have hrsp := hA.mach.rsp
  have hcode := hD.code
  obtain ⟨F1, hF1⟩ := fr_load hm .s08
  obtain ⟨F2, hF2⟩ := fr_load hm .s24
  obtain ⟨F3, hF3⟩ := fr_load hm .s18
  have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 st.longcode := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hcode
  have h18 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s18.width (V.fr .s18))) = P.pp := by
    rw [show RSF.s18.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h08, h18]
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s28).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  rename_i vx _
  have hvx : vx = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d) := by
    simp (config := { zetaDelta := true }) only [vx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
    rw [← Nat.xor_mod_two_pow]
  clear_value vx
  subst hvx
  have hA' : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsp.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 40)) =
      P.r - 184#64 + BitVec.ofNat 64 RSF.s28.off := by
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  rw [hA']
  have hm' := fr_store hm .s28 (BitVec.ofNat 64 (BitVec.ofNat 64
    (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toNat).toNat).toInt
  obtain ⟨F28, hF28⟩ := fr_load hm .s28
  have hab' := hA.mach.rom.2.store hF28 (Int.toBytes_length _ _)
    (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toNat).toNat).toInt
  generalize hX : (BitVec.ofNat 64 (BitVec.ofNat 64
    (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toNat).toNat).toInt = X at hm' hab' ⊢
  rw [show RSF.s28.width = 8 from rfl] at hm' hab'
  generalize hdm : Mem.storeInt _ _ 8 X = dm1 at hm' hab' ⊢
  have hc28 : BitVec.ofInt 64 (setF V.fr .s28 X .s28) = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d) := by
    rw [setF_self, ← hX, BitVec.ofInt_toInt, ofNat_toNat_bv, ofNat_toNat_bv]
  have hc08 : BitVec.ofInt 64 (setF V.fr .s28 X .s08) = BitVec.ofNat 64 st.longcode := by
    rw [setF_ne _ _ (by decide)]; exact hcode
  have hfr' := frOk_s28 hA.fr X
  have hrep' := rep_s28 hrep X
  clear hX hF1 hF2 hF3 hF28 h08 h18
  obtain ⟨F4, hF4⟩ := fr_load hm' .s60
  have hF5 := nc_load hm'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF4 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF5 ?_
    kaddr
    rw [show RSF.s60.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hfr'.nc.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 st.queue.size := by
    simp (config := { zetaDelta := true }) only [vt, show RSF.s24.width = 4 from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, hrep.nactive, BitVec.and_self, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp
  clear_value vt
  subst hvt
  have hrax : (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc)))).setWidth 32 =
      BitVec.ofNat 32 st.numcells := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hrep.nc, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp
  have hqn : st.queue.size < 2 ^ 30 := by have := hsti.qle; have := hF.nm.nlt; omega
  by_cases hq : st.queue.size = 0
  · have hz : (BitVec.ofNat 32 st.queue.size == BitVec.zero 32) = true := by rw [hq]; rfl
    simp only [hz]
    sym =>
    kstep 1
    tactic =>
    refine .done _ (Or.inr ⟨rfl, hq, { V with fr := setF V.fr .s28 X },
      ⟨⟨hrsp, hA.mach.df, hA.mach.rom.1, hab'⟩, hfr', hm'⟩, hrep', hsti.code, ?_, hc28, hrax⟩)
    have := hsti.budget
    have := Hex.GraphIso.Nauty.bcount_le st.ptn P.level P.n
    omega
  · have hz : (BitVec.ofNat 32 st.queue.size == BitVec.zero 32) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact hq (by simpa using this)
    simp only [hz]
    sym =>
    kstep 1
    tactic =>
    refine eventually_trans _ _ _ _ (g_329 t P st { V with fr := setF V.fr .s28 X } _
      ⟨⟨⟨hrsp, hA.mach.df, hA.mach.rom.1, hab'⟩, hfr', hm'⟩, hrep', hsti, by omega,
        hD.lab, rfl, ?_, hc08, hrax⟩) fun m h => .done _ (Or.inl ⟨h.1, by omega, _, h.2⟩)
    show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r8.toBitVec.toNat)) = _
    rw [BitVec.ofNat_toNat]
    rw [Track4.Fn.RefineP.pk_sw3264]
    exact hD.level

end

end Track4.Sp.Fn.RefineSg
