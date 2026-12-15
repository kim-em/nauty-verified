import Track4.Sp.Fn.RefineSg.PickB

/-!
# `refine_sg`'s splitter choice: the head (directives 335-347) and `L40bd2d` (1227-1231)

`cmp %eax, n; jle L40bd2d` (`*numcells ≥ n`: slot `0x28` = longcode xor `0x6b1d`, to the
finish 692); else `rbx = work2` (`ACTIVE`), its first entry, the first probe.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr)

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 1000000 in
/-- `L40bd2d` (1227) to the finish. -/
theorem pk_fin (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hA : At t P V s) (hrep : Rep P V st) (hsti : StI P st)
    (hcode : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 st.longcode)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 st.numcells)
    (hle : P.n ≤ st.numcells) :
    Eventually (step1 refineSgProg.toExecutable)
      (PkStop t P st (fun j => refineSgProg.toExecutable.addrOf (min j 1555)) 0)
      ⟨s, refineSgProg.toExecutable.addrOf 1227⟩ := by
  have hm := hA.mem
  have hrsp := hA.mach.rsp
  obtain ⟨F1, hF1⟩ := fr_load hm .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i vx _
  have hvx : vx = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d) := by
    simp (config := { zetaDelta := true }) only [RSF.width, ofInt_ofBytes_toBytes 64 8 rfl, hcode,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat_toNat_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
    rw [← Nat.xor_mod_two_pow]
  clear_value vx
  subst hvx
  obtain ⟨F2, hF2⟩ := fr_load hm .s28
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hA' : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsp.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 40)) =
      P.r - 184#64 + BitVec.ofNat 64 RSF.s28.off := by
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  rw [hA']
  have hm' := fr_store hm .s28 (BitVec.ofNat 64 (BitVec.ofNat 64
    (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toNat).toNat).toInt
  generalize hX : (BitVec.ofNat 64 (BitVec.ofNat 64
    (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toNat).toNat).toInt = X at hm' ⊢
  sym =>
  kstep 1
  tactic =>
  refine .done _ (Or.inl ⟨rfl, hle, { V with fr := setF V.fr .s28 X },
    ⟨⟨hrsp, hA.mach.df, hA.mach.rom.1, hA.mach.rom.2.store hF2 (Int.toBytes_length _ _) _⟩,
      frOk_s28 hA.fr _, hm'⟩, rep_s28 hrep X, hsti.code, ?_, ?_, hrax⟩)
  · have := hsti.budget
    have := Hex.GraphIso.Nauty.bcount_le st.ptn P.level P.n
    omega
  · show BitVec.ofInt 64 (setF V.fr .s28 X .s28) = _
    rw [setF_self, ← hX, BitVec.ofInt_toInt, ofNat_toNat_bv, ofNat_toNat_bv]


set_option maxHeartbeats 4000000 in
/-- `338`-`347`. -/
theorem pk_338 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hH : Head t P st V s) (hlt : st.numcells < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (PkStop t P st (fun j => refineSgProg.toExecutable.addrOf (min j 1555)) 0)
      ⟨s, refineSgProg.toExecutable.addrOf 338⟩ := by
  have hm := hH.at_.mem
  have hrsp := hH.at_.mach.rsp
  have r338 := hAd.ripB.r338
  have hc2 : 0 < P.c2 := by have := hF.c2; have := hF.nm.n0; omega
  obtain ⟨Fb, hb⟩ := b_load hm .work2
  obtain ⟨Fw, hw⟩ := w2_load hm hc2
  obtain ⟨F40, h40⟩ := fr_load hm .s40
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r338]
    exact at_eq hb rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [show nausparseR.width .work2 = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw ?_
    kaddr
    simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h40 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hq0 := pk_queue_lt hH.sti hH.ne
  have hnl := hF.nm.nlt
  have hw0 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w2 0)))) =
      BitVec.ofNat 64 st.queue[0]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hH.rep.queue 0 hH.ne, pk_ofInt32_nat, pk_sext (by omega)]
  rw [hw0]
  have hA' : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsp.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 64)) =
      P.r - 184#64 + BitVec.ofNat 64 RSF.s40.off := by
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  rw [hA']
  generalize hX : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (P.b NausparseF.work2)).toNat).toNat).toInt = X
  have hm1 := fr_store hm .s40 X
  have hX' : BitVec.ofInt 64 X = P.p2 := by
    rw [← hX, BitVec.ofInt_toInt, ofNat_toNat_bv, ofNat_toNat_bv]
  obtain ⟨Fp, hp⟩ := ptn_load hm1 hq0
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq hp ?_
    kaddr
    rw [hH.regs.ptn, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hps := hH.rep.ptnSmall _ hq0
  have hlv := hF.levlt
  simp only [ofNat_toNat_bv, ofInt_ofBytes_toBytes 32 4 rfl, hH.rep.ptn _ hq0, pk_ofInt32_nat,
    pk_lo32, hH.regs.level, pk_lea4 (show st.queue[0]! < 2 ^ 62 by omega)]
  have hfl := pk_sub_flags st.ptn[st.queue[0]!]! P.level hps hlv
  rw [hfl.1, hfl.2.1, hfl.2.2]
  have hS := pk_scan40 hH hlt X hX'
  refine .done _ (Or.inr (Or.inl ⟨rfl, rfl, fun hg => ?_, fun hg => ?_⟩))
  · have h := (pk_cc_le (a := st.ptn[st.queue[0]!]!) (b := P.level) rfl rfl rfl).symm.trans hg
    exact ⟨_, hS _ rfl rfl rfl rfl rfl rfl rfl, of_decide_eq_true h, rfl, rfl, rfl, rfl⟩
  · have h := (pk_cc_le (a := st.ptn[st.queue[0]!]!) (b := P.level) rfl rfl rfl).symm.trans hg
    exact ⟨_, hS _ rfl rfl rfl rfl rfl rfl rfl, of_decide_eq_false h, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `345` (the fall-through of the `jle` 344): `edi = nactive`, on to probe 1. -/
theorem pk_345 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hS : PkScan t P st V s) (hc : ¬ st.ptn[st.queue[0]!]! ≤ P.level)
    (hrbx : s.regs.rbx.toBitVec = P.p2) :
    Eventually (step1 refineSgProg.toExecutable)
      (PkStop t P st (fun j => refineSgProg.toExecutable.addrOf (min j 1555)) 1)
      ⟨s, refineSgProg.toExecutable.addrOf 345⟩ := by
  have hm := hS.at_.mem
  have hrsp := hS.at_.mach.rsp
  obtain ⟨F24, h24⟩ := fr_load hm .s24
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h24 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine pk_probe1 t P st _ _ hAd hF (pk_scan_regs hS _ rfl rfl rfl rfl rfl rfl rfl) hS.ne
    (fun j hj => by obtain rfl : j = 0 := by omega
                    exact hc) hrbx ?_
  show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
    (V.fr RSF.s24))))) = _
  rw [ofInt_ofBytes_toBytes 32 4 rfl, hS.rep.nactive]
  apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 4000000 in
/-- **The loop head `L40af60` (335)**: `*numcells` against `n`. -/
theorem pk_head (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hH : Head t P st V s) :
    Eventually (step1 refineSgProg.toExecutable)
      (PkStop t P st (fun j => refineSgProg.toExecutable.addrOf (min j 1555)) 0)
      ⟨s, refineSgProg.toExecutable.addrOf 335⟩ := by
  have hm := hH.at_.mem
  have hrsp := hH.at_.mach.rsp
  obtain ⟨bs, F, hlen, hbs, hn⟩ := pk_n_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact hlen
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hnc := pk_nc_lt hH.sti
  have hnl := hF.nm.nlt
  rw [hbs, BitVec.ofInt_natCast, pk_lo32, hH.rax]
  have hfl := pk_sub_flags P.n st.numcells (by omega) (by omega)
  rw [hfl.1, hfl.2.1, hfl.2.2]
  rcases Nat.lt_trichotomy P.n st.numcells with h3 | h3 | h3
  · simp only [decide_eq_true h3, decide_eq_false (Nat.ne_of_lt h3)]
    sym =>
    kstep 1
    tactic =>
    exact pk_fin t P st V _ hF (pk_at_status hH.at_ _) hH.rep hH.sti hH.code hH.rax (by omega)
  · simp only [decide_eq_false (show ¬ P.n < st.numcells by omega), decide_eq_true h3]
    sym =>
    kstep 1
    tactic =>
    exact pk_fin t P st V _ hF (pk_at_status hH.at_ _) hH.rep hH.sti hH.code hH.rax (by omega)
  · simp only [decide_eq_false (Nat.not_lt_of_gt h3), decide_eq_false (Nat.ne_of_gt h3)]
    sym =>
    kstep 1
    tactic =>
    first | simp only [if_false] | skip
    exact pk_338 t P st V _ hAd hF (pk_head_status hH _) h3

end

end Track4.Sp.Fn.RefineSg
