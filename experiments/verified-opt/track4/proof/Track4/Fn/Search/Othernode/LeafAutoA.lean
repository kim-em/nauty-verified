import Track4.Fn.Search.Othernode.Newlevel

/-!
# `othernode0`: `L40267c` (index 287)

`oseg_p287`: `needshortprune := 1`, then `cmp %eax,%ebx; jg L402580` is taken when
`eax = nl < level`: to 217 with the statics' `nsp = true`. The automorphism leaves reach it with
`eax = gca_canon` when `gca_canon ≠ gca_first`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv storeInt_val)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40267c` (287): `needshortprune := 1`; `jg L402580` (217) taken as `eax < level`. -/
theorem oseg_p287 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (level : Nat) (nl : Int) (hl : level < 2 ^ 31)
    (hnl1 : -1 ≤ nl) (hnl2 : nl < level)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 nl)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 217 ∧
      (t.data.dmem =⋆ NautyStatics S ctx st pre true chain ⋆ R) ∧
      t.data.regs = s.regs ∧ t.data.df = s.df)
      ⟨s, chunk019.toExecutable.addrOf 287⟩ := by
  have hb1 : -2 ^ 31 ≤ nl := by omega
  have hb2 : nl < 2 ^ 31 := by omega
  have hb3 : nl < (level : Int) := hnl2
  obtain ⟨fr4, F4, h4⟩ := NautyStatics.load hm .needshortprune
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a289]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA4 : Mem.storeInt s.dmem _ 4 _ = dm4
  have hm4 : dm4 =⋆ NautyStatics S ctx st pre true chain ⋆ R := by
    rw [← hA4]
    refine storeInt_val (v' := 1) (by decide) ?_
    refine store_at ?_ (NautyStatics.store hm .needshortprune _ (NautyStatics.open hm).1
      (fun fr => ⟨fr, bssOf_setF_needshortprune true⟩) rfl)
    simp only [address_size, rip_addr, c19a289]; decide
  clear hA4
  sym =>
  kstep 1
  tactic =>
  rename_i d5 fl5
  have hjg : (!fl5.zf && fl5.sf == fl5.of) = true := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, hrax]
    rw [cond_g32, toInt32_ofInt hb1 hb2, toInt32_ofNat hl]
    exact decide_eq_true hb3
  clear_value d5 fl5
  sym =>
  kstep 1
  tactic =>
  simp only [hjg, ite_true]
  exact .done _ ⟨by simp, hm4, rfl, rfl⟩

end C

end Track4.Search.Othernode
