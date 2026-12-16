import Track4.Sp.Fn.Search.Othernode.Better
import Track4.Shared.Fn.Refine1.PlacePlace

/-!
# `othernode0`: the better leaf's `statsblk` updates (124 to 132)

`L4023f2` (124 to 132): `stats->maxlevel := level` if deeper, `stats->canupdates += 1`, then
`n ≤ 0` skips the copy (to 170).

* `obcuSt level st`: the state after these stores.
* `oseg_b3t` (128), `oseg_b3` (124).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Track4.Sp.Search.Firstpath (Env Outer fp_conv ofInt_ptr)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- The state after the better leaf's two `statsblk` stores. -/
def obcuSt {n : Nat} (level : Nat) (st : Search n) : Search n :=
  let st1 := if level > st.maxlevel then { st with maxlevel := level } else st
  { st1 with canupdates := st1.canupdates + 1 }

/-- `canupdates += 1` in the statics. -/
theorem ostats_cu {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    (∃ F, m =⋆ Eq ((Int.toBytes 8 (st.canupdates : Int)).At (S.stats + 0x38#64)) ⋆ F) ∧
    ∀ v : Int, Int.toBytes 8 v = Int.toBytes 8 ((st.canupdates + 1 : Nat) : Int) →
      m.storeInt (S.stats + 0x38#64) 8 v =⋆
        NautyStatics S ctx { st with canupdates := st.canupdates + 1 } pre nsp chain ⋆ R := by
  have hi := (NautyStatics.open h).1
  refine ⟨?_, fun v hv => ?_⟩
  · obtain ⟨fr, F, hF⟩ := ostats_load h .canupdates
    exact ⟨F, hF⟩
  · exact store_bytes hv (ostats_store h .canupdates _ { hi with } rfl rfl
      (fun fr => ⟨fr, by funext g; cases g <;> rfl⟩))

/-- `test r, r; jle` on a natural below `2 ^ 31`: `n = 0`. -/
theorem otest_le32 {n : Nat} (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 32 n).msb != false || BitVec.ofNat 32 n == BitVec.zero 32) = decide (n = 0) := by
  have hm : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [hm]
  by_cases h0 : n = 0
  · subst h0; rfl
  · rw [decide_eq_false h0]
    simp only [bne_self_eq_false, Bool.false_or]
    apply beq_false_of_ne
    intro hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    simp at this
    omega

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4023fa` (128 to 132 or 170): `canupdates += 1`; `test r9d; jle`. -/
theorem oseg_b3t (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop)
    (hrdx : s.regs.rdx.toBitVec = S.stats)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆ R) (Q : MachineState → Prop)
    (hK : ∀ s' : MachineData,
      (s'.dmem =⋆ NautyStatics S ctx { st with canupdates := st.canupdates + 1 } false nsp chain ⋆ R) →
      s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r9 = s.regs.r9 → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      Eventually (step1 chunk019.toExecutable) Q
        ⟨s', chunk019.toExecutable.addrOf (if n = 0 then 170 else 132)⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 128⟩ := by
  have hK' : Track4.Fn.Refine1.Place.Hd _ := hK
  clear hK
  have hnl := (NautyStatics.open hm).2.1.nlt
  obtain ⟨F3, h3⟩ := (ostats_cu hm).1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at h3 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic => exact sep_at h3 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have hv1' : Int.toBytes 8 v1.toInt = Int.toBytes 8 ((st.canupdates + 1 : Nat) : Int) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact Track4.Sp.Search.Firstpath.add_bytes8' _ _
  clear_value v1
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm2 : dm1 =⋆ NautyStatics S ctx { st with canupdates := st.canupdates + 1 } false nsp
      chain ⋆ R := by
    rw [← hA]
    exact store_at (a' := S.stats + 0x38#64) (by daddr) ((ostats_cu hm).2 _ hv1')
  clear hA
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr9, BitVec.and_self]
  clear_value v; subst hv
  have hms : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [hms]
  by_cases h0 : n = 0
  · have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = true := by subst h0; rfl
    simp only [hz]
    sym => kstep 1; tactic =>
    rw [show (170 : Nat) = if n = 0 then 170 else 132 from (if_pos h0).symm]
    exact hK' _ hm2 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
      apply beq_false_of_ne
      intro hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      simp at this
      omega
    simp only [hz]
    sym => kstep 1; tactic =>
    rw [show (132 : Nat) = if n = 0 then 170 else 132 from (if_neg h0).symm]
    exact hK' _ hm2 rfl rfl rfl rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4023f2` (124 to 132 or 170): `maxlevel`, `canupdates`, and the `n ≤ 0` test. -/
theorem oseg_b3 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (level : Nat) (hln : level ≤ n)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdx : s.regs.rdx.toBitVec = S.stats)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆ R) (Q : MachineState → Prop)
    (hK : ∀ s' : MachineData,
      (s'.dmem =⋆ NautyStatics S ctx (obcuSt level st) false nsp chain ⋆ R) →
      s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r9 = s.regs.r9 → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      Eventually (step1 chunk019.toExecutable) Q
        ⟨s', chunk019.toExecutable.addrOf (if n = 0 then 170 else 132)⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 124⟩ := by
  have hK' : Track4.Fn.Refine1.Place.Hd _ := hK
  clear hK
  have hi := (NautyStatics.open hm).1
  have hnl := (NautyStatics.open hm).2.1.nlt
  have hml := hi.maxlevelLe
  obtain ⟨fr2, F2, h2⟩ := ostats_load hm .maxlevel
  have h2' : s.dmem =⋆ Eq ((Int.toBytes 4 (st.maxlevel : Int)).At (S.stats + 0x28#64)) ⋆ F2 := h2
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h2' (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hle : (fl.sf != fl.of || fl.zf) = decide (level ≤ st.maxlevel) := by
    simp (config := { zetaDelta := true }) only [hb32, Track4.Sp.IO.ofInt_cell4]
    exact cmp_le32n (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hle]
  by_cases hq : level ≤ st.maxlevel
  · simp only [hq, decide_true, ite_true]
    sym => kstep 0; tactic =>
    have e : obcuSt level st = { st with canupdates := st.canupdates + 1 } := by
      unfold obcuSt; rw [if_neg (by omega)]
    refine oseg_b3t _ S ctx st nsp chain R ?_ ?_ ?_ Q ?_
    · exact hrdx
    · exact hr9
    · exact hm
    intro s' h1 e1 e2 e3 e4 e5 e6 e7 e8 e9
    rw [← e] at h1
    exact hK' s' h1 e1 e2 e3 e4 e5 e6 e7 e8 e9
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    sym =>
    kstep 1
    case h_mem => tactic => exact sep_at h2' (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hv : Int.toBytes 4 (BitVec.ofNat 32 s.regs.rbx.toNat).toInt = Int.toBytes 4 ((level : Nat) : Int) := by
      rw [toBytes_toInt (n := 4) (BitVec.ofNat 32 s.regs.rbx.toNat)]
      rw [show (BitVec.ofNat (8 * 4) s.regs.rbx.toNat) = BitVec.ofNat 32 level from hb32,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hm1 : dm1 =⋆ NautyStatics S ctx { st with maxlevel := level } false nsp chain ⋆ R := by
      rw [← hA]
      exact store_at (a' := S.stats + 0x28#64) (by daddr) (store_bytes hv
        (ostats_store hm .maxlevel _ { hi with maxlevelLe := hln } rfl rfl
          (fun fr => ⟨fr, by funext g; cases g <;> rfl⟩)))
    clear hA
    have e : obcuSt level st =
        { ({ st with maxlevel := level } : Search n) with
          canupdates := ({ st with maxlevel := level } : Search n).canupdates + 1 } := by
      unfold obcuSt; rw [if_pos (by omega)]
    refine oseg_b3t _ S ctx { st with maxlevel := level } nsp chain R ?_ ?_ ?_ Q ?_
    · exact hrdx
    · exact hr9
    · exact hm1
    intro s' h1 e1 e2 e3 e4 e5 e6 e7 e8 e9
    rw [← e] at h1
    exact hK' s' h1 e1 e2 e3 e4 e5 e6 e7 e8 e9

end C

end Track4.Sp.Search.Othernode
