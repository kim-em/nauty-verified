import Track4.Sp.Fn.RefineSg.NtRst

/-!
# `refine_sg`'s nontrivial pass, part 0c: back from `memset` (1204-1209)

`nr_c`: `r11d` reloaded from slot `0x08`, stamp `1` in `vmark1_val` and `r9w`, to `L40b161` (446).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr bv_ne_zero)

/-- **Back from `memset`** (1204): `vmark1` all zero, slot `0x08` = `x` (low 4 bytes `level`). -/
structure NtMR (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (x : Int)
    (s : MachineData) : Prop where
  at_ : At t P { V with st1 := 32001, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } s
  rep : Rep P V st
  lab : s.regs.r15.toBitVec = P.pl
  ptn : s.regs.r12.toBitVec = P.pp
  lt : split < P.n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * split)
  code : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 st.longcode
  x4 : Int.toBytes 4 x = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2

/-- `Rep` after the overflow: stamp `1`, marks zero, slot `0x08` changed. -/
theorem rep_ov {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (x : Int) :
    Rep P { V with st1 := 1, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, by
    show BitVec.ofInt 32 (setF V.fr .s08 x .s24) = _
    rw [setF_ne _ _ (by decide)]; exact h.nactive,
    ⟨⟨show (1 : Int) ≤ 1 by omega, show (1 : Int) ≤ 32000 by omega⟩, h.marks.st2,
      fun _ _ => ⟨Int.le_refl _, show (0 : Int) ≤ 1 by omega⟩,
      h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000 in
theorem nr_c (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (x : Int)
    (s : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hO : NtMR t P st split V x s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 446 1555) ∧
        NtR t P st split { V with st1 := 1, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1204⟩ := by
  have hm := hO.at_.mem
  have hrsp := hO.at_.mach.rsp
  have hab := hO.at_.mach.rom.2
  have r1208 := hAd.ripC.r1208
  obtain ⟨F8, h8⟩ := fr_load4 hm .s08 rfl
  have hl : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      (({ V with st1 := 32001, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } : BV).fr .s08))) =
      BitVec.ofNat 32 P.level := by
    show BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (setF V.fr .s08 x .s08))) = _
    rw [setF_self, hO.x4, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_toInt]
  have hs1 := st1_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h8 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hl]
  sym =>
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1208]
    exact at_eq hs1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 2 _ = dm1
  have e : BitVec.setWidth 64 (BitVec.ofInt 64 (refineSgProg.toExecutable.addrOf 1209).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 33688)) = vmark1ValA :=
    (rip_addr _ _).trans r1208
  have hm1 : dm1 =⋆ Body P { V with st1 := 1, fr := setF V.fr .s08 x, mk1 := fun _ => 0 } := by
    rw [← hX, e]; exact st1_store hm 1
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX, e]; exact hab.store hs1 (Int.toBytes_length _ _) _
  clear hX
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨⟨hrsp, hO.at_.mach.df, hO.at_.mach.rom.1, hab1⟩,
      by exact hO.at_.fr, hm1⟩,
    rep_ov hO.rep x, ⟨hO.lab, hO.ptn, by
      show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 P.level)) = _
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega⟩,
    hO.lt, hO.rbp, by show BitVec.ofInt 64 (setF V.fr .s08 x .s28) = _; rw [setF_ne _ _ (by decide)]; exact hO.code, rfl,
    fun _ _ => show (0 : Int) < 1 by omega,
    by show BitVec.ofInt 64 (setF V.fr .s08 x .s40) = _; rw [setF_ne _ _ (by decide)]; exact hO.s40⟩
end
end Track4.Sp.Fn.RefineSg
