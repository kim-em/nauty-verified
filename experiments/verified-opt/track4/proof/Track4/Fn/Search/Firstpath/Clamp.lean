import Track4.Fn.Search.Firstpath.RecLoop

/-!
# `firstpathnode0`: the level clamps of `recover` (index 218 to 135)

`recoverLevels level` in nauty's order (`NautyVerified.Spec.recoverLevels_eq`):

* `seg_cl1` (218 to 223): `if (level < noncheaplevel) noncheaplevel = level + 1` (from the slot);
* `seg_cl2` (223 to 227): `if (level < eqlev_first) eqlev_first = level`;
* `seg_cl3` (227 to 233): `eax = orbits[tv]`, `getcanon` is `1` so the `je` to 135 is not taken;
* `seg_cl4` (233 to 236): `if (level < gca_canon) gca_canon = level`;
* `seg_cl5` (236 to 135): `if (level <= eqlev_canon) { eqlev_canon = level; comp_canon = 0; }`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search VSet)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- `noncheaplevel`'s clamp. -/
abbrev clamp1 {n : Nat} (level : Nat) (st : Search n) : Search n :=
  if level < st.noncheaplevel then { st with noncheaplevel := level + 1 } else st

/-- `eqlev_first`'s clamp. -/
abbrev clamp2 {n : Nat} (level : Nat) (st : Search n) : Search n :=
  if level < st.eqlevFirst then { st with eqlevFirst := level } else st

/-- `gca_canon`'s clamp. -/
abbrev clamp3 {n : Nat} (level : Nat) (st : Search n) : Search n :=
  if level < st.gcaCanon then { st with gcaCanon := level } else st

/-- `eqlev_canon`'s clamp and the reset of `comp_canon`. -/
abbrev clamp4 {n : Nat} (level : Nat) (st : Search n) : Search n :=
  if Int.ofNat level ≤ st.eqlevCanon then { st with eqlevCanon := Int.ofNat level, compCanon := 0 }
  else st

theorem recoverLevels_clamps {n : Nat} (level : Nat) (st : Search n) :
    Hex.GraphIso.Nauty.recoverLevels level st = clamp4 level (clamp3 level (clamp2 level (clamp1 level st))) := by
  rw [NautyVerified.Spec.recoverLevels_eq]

section C
attribute [local instance] chunk020_layout

theorem c20a220 : chunk020.toExecutable.addrOf 220 = 0x40330c := by decide
theorem c20a223 : chunk020.toExecutable.addrOf 223 = 0x403318 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`noncheaplevel`'s clamp** (index 218 to 223). -/
theorem seg_cl1 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level : Nat) (hl : level + 1 < 2 ^ 31)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hb : b .lvl1 = ((level + 1 : Nat) : Int))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y))) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 223 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆
        (NautyStatics S ctx (clamp1 level st) pre nsp chain ⋆ Y)))
      ⟨s, chunk020.toExecutable.addrOf 218⟩ := by
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm
  have hsi := (NautyStatics.open hm1).1
  have hnc := hsi.scalars.2.2.1
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .noncheaplevel
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a220]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  have ev : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .noncheaplevel)
      (bssOf S n st nsp (chainHead chain) fr2 .noncheaplevel))) = BitVec.ofNat 32 st.noncheaplevel := by
    rw [show nautyR.width .noncheaplevel = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr2 .noncheaplevel = (st.noncheaplevel : Int) from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  have hd1 : d1 = BitVec.ofNat 32 level - BitVec.ofNat 32 st.noncheaplevel := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', e2, ev]
  clear_value d1
  subst hd1
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) := toInt_ofNat32 (by omega)
  have hnv : (BitVec.ofNat 32 st.noncheaplevel).toInt = (st.noncheaplevel : Int) :=
    toInt_ofNat32 hnc
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hge : (sf.sf == sf.of) = decide ((st.noncheaplevel : Int) ≤ (level : Int)) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [e2, ev, cond_ge32, hlv, hnv]
  clear_value fl1
  sym =>
  kstep 1
  tactic =>
  by_cases hc : st.noncheaplevel ≤ level
  · rw [show decide ((st.noncheaplevel : Int) ≤ (level : Int)) = true by
      simp only [decide_eq_true_eq]; omega] at hge
    simp only [hge, ↓reduceIte]
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_neg (show ¬ level < st.noncheaplevel by omega)]; exact hm
  · rw [show decide ((st.noncheaplevel : Int) ≤ (level : Int)) = false by
      simp only [decide_eq_false_iff_not]; omega] at hge
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      exact sep_at (frame_load hm .lvl1) (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c20a223]
      exact sep_at h2 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hsi1 : SInv { st with noncheaplevel := level + 1 } := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsi.scalars
      exact { hsi with scalars := ⟨a1, a2, by simp only; omega, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ }
    have hm2 : dm1 =⋆ NautyStatics S ctx { st with noncheaplevel := level + 1 } pre nsp chain ⋆
        (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
      rw [← hA]
      refine storeInt_val (v' := ((level + 1 : Nat) : Int)) ?_ ?_
      · rw [show FP.lvl1.width = 4 from rfl, hb, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
        rw [show (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 (level + 1))).toNat).toNat =
          level + 1 by simp; omega, toInt_ofNat32 (by omega)]
      · simp only [address_size, rip_addr, c20a223]
        exact store_at (by decide) (NautyStatics.store hm1 .noncheaplevel _ hsi1
          (fun fr => ⟨fr, bssOf_setF_noncheaplevel (level + 1)⟩) rfl)
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_pos (show level < st.noncheaplevel by omega)]
    exact fp_conv (by ac_rfl) hm2

theorem c20a225 : chunk020.toExecutable.addrOf 225 = 0x40331e := by decide
theorem c20a227 : chunk020.toExecutable.addrOf 227 = 0x403326 := by decide
theorem c20a234 : chunk020.toExecutable.addrOf 234 = 0x403345 := by decide
theorem c20a236 : chunk020.toExecutable.addrOf 236 = 0x40334d := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`eqlevFirst`'s clamp** (index 223 to 227). -/
theorem seg_cl2 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level : Nat) (hl : level + 1 < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 227 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ NautyStatics S ctx (clamp2 level st) pre nsp chain ⋆ Y)
      ⟨s, chunk020.toExecutable.addrOf 223⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hnc := hsi.scalars.2.2.2.2.1
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .eqlevFirst
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a225]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  have ev : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .eqlevFirst)
      (bssOf S n st nsp (chainHead chain) fr2 .eqlevFirst))) = BitVec.ofNat 32 st.eqlevFirst := by
    rw [show nautyR.width .eqlevFirst = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr2 .eqlevFirst = (st.eqlevFirst : Int) from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  have hd1 : d1 = BitVec.ofNat 32 level - BitVec.ofNat 32 st.eqlevFirst := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', e2, ev]
  clear_value d1
  subst hd1
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) := toInt_ofNat32 (by omega)
  have hnv : (BitVec.ofNat 32 st.eqlevFirst).toInt = (st.eqlevFirst : Int) := toInt_ofNat32 hnc
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hge : (sf.sf == sf.of) = decide ((st.eqlevFirst : Int) ≤ (level : Int)) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [e2, ev, cond_ge32, hlv, hnv]
  clear_value fl1
  sym =>
  kstep 1
  tactic =>
  by_cases hc : st.eqlevFirst ≤ level
  · rw [show decide ((st.eqlevFirst : Int) ≤ (level : Int)) = true by
      simp only [decide_eq_true_eq]; omega] at hge
    simp only [hge, ↓reduceIte]
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_neg (show ¬ level < st.eqlevFirst by omega)]; exact hm
  · rw [show decide ((st.eqlevFirst : Int) ≤ (level : Int)) = false by
      simp only [decide_eq_false_iff_not]; omega] at hge
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c20a227]
      exact sep_at h2 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hsi1 : SInv { st with eqlevFirst := level } := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsi.scalars
      exact { hsi with scalars := ⟨a1, a2, a3, a4, by simp only; omega, a6, a7, a8, a9, a10, a11, a12⟩ }
    have hm2 : dm1 =⋆ NautyStatics S ctx { st with eqlevFirst := level } pre nsp chain ⋆ Y := by
      rw [← hA]
      refine storeInt_val (v' := ((level : Nat) : Int)) ?_ ?_
      · rw [e2, hlv]
      · simp only [address_size, rip_addr, c20a227]
        exact store_at (by decide) (NautyStatics.store hm .eqlevFirst _ hsi1
          (fun fr => ⟨fr, bssOf_setF_eqlevFirst level⟩) rfl)
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_pos (show level < st.eqlevFirst by omega)]
    exact hm2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`gcaCanon`'s clamp** (index 233 to 236). -/
theorem seg_cl4 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level : Nat) (hl : level + 1 < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 236 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ NautyStatics S ctx (clamp3 level st) pre nsp chain ⋆ Y)
      ⟨s, chunk020.toExecutable.addrOf 233⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hnc := hsi.scalars.2.1
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .gcaCanon
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a234]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  have ev : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .gcaCanon)
      (bssOf S n st nsp (chainHead chain) fr2 .gcaCanon))) = BitVec.ofNat 32 st.gcaCanon := by
    rw [show nautyR.width .gcaCanon = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr2 .gcaCanon = (st.gcaCanon : Int) from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  have hd1 : d1 = BitVec.ofNat 32 level - BitVec.ofNat 32 st.gcaCanon := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', e2, ev]
  clear_value d1
  subst hd1
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) := toInt_ofNat32 (by omega)
  have hnv : (BitVec.ofNat 32 st.gcaCanon).toInt = (st.gcaCanon : Int) := toInt_ofNat32 hnc
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hge : (sf.sf == sf.of) = decide ((st.gcaCanon : Int) ≤ (level : Int)) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [e2, ev, cond_ge32, hlv, hnv]
  clear_value fl1
  sym =>
  kstep 1
  tactic =>
  by_cases hc : st.gcaCanon ≤ level
  · rw [show decide ((st.gcaCanon : Int) ≤ (level : Int)) = true by
      simp only [decide_eq_true_eq]; omega] at hge
    simp only [hge, ↓reduceIte]
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_neg (show ¬ level < st.gcaCanon by omega)]; exact hm
  · rw [show decide ((st.gcaCanon : Int) ≤ (level : Int)) = false by
      simp only [decide_eq_false_iff_not]; omega] at hge
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c20a236]
      exact sep_at h2 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hsi1 : SInv { st with gcaCanon := level } := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsi.scalars
      exact { hsi with scalars := ⟨a1, by simp only; omega, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ }
    have hm2 : dm1 =⋆ NautyStatics S ctx { st with gcaCanon := level } pre nsp chain ⋆ Y := by
      rw [← hA]
      refine storeInt_val (v' := ((level : Nat) : Int)) ?_ ?_
      · rw [e2, hlv]
      · simp only [address_size, rip_addr, c20a236]
        exact store_at (by decide) (NautyStatics.store hm .gcaCanon _ hsi1
          (fun fr => ⟨fr, bssOf_setF_gcaCanon level⟩) rfl)
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_pos (show level < st.gcaCanon by omega)]
    exact hm2

theorem c20a229 : chunk020.toExecutable.addrOf 229 = 0x40332d := by decide
theorem c20a230 : chunk020.toExecutable.addrOf 230 = 0x403333 := by decide
theorem c20a238 : chunk020.toExecutable.addrOf 238 = 0x403353 := by decide
theorem c20a240 : chunk020.toExecutable.addrOf 240 = 0x40335f := by decide
theorem c20a241 : chunk020.toExecutable.addrOf 241 = 0x403369 := by decide

theorem toInt_ofInt32_of {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`orbits[tv]` and the `getcanon` test** (index 227 to 233): `getcanon = 1`, so the `je` to 135
at `0x403339` is not taken. -/
theorem seg_cl3 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tv : Nat) (htv : tv < n)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 tv)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 233 ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 st.orbits[tv]! ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.dmem = s.dmem)
      ⟨s, chunk020.toExecutable.addrOf 227⟩ := by
  have hS := (NautyStatics.open hm).2.1
  have hsi := (NautyStatics.open hm).1
  have hnl := hS.nlt
  have hob := hsi.orbitsSmall tv htv
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .orbits
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .getcanon
  obtain ⟨F3, h3⟩ := statics_orb_load hm htv
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a229]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a230]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .orbits)
      (bssOf S n st nsp (chainHead chain) fr1 .orbits))) = S.orbits := by
    rw [show nautyR.width .orbits = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  have hvg : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .getcanon)
      (bssOf S n st nsp (chainHead chain) fr2 .getcanon))) = 1#32 := by
    rw [show nautyR.width .getcanon = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr2 .getcanon = 1 from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl]; rfl
  simp only [hv1, hvg, Track4.Fn.ofNat_toNat_u64, hr13]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by exact idx_addr' hr13 (by omega) (by decide))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i z af
  have hz : z = 1#32 := by
    simp (config := { zetaDelta := true }) only <;> decide
  clear_value z; subst hz
  simp only [show (1#32 == BitVec.zero 32) = false by decide, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [arrInt]
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  exact setWidth_setWidth32 _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`eqlev_canon`'s clamp** (index 236 to 135). -/
theorem seg_cl5 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level : Nat) (hl : level + 1 < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 135 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ NautyStatics S ctx (clamp4 level st) pre nsp chain ⋆ Y)
      ⟨s, chunk020.toExecutable.addrOf 236⟩ := by
  have hsi := (NautyStatics.open hm).1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsi.scalars
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .eqlevCanon
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a238]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  have ev : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .eqlevCanon)
      (bssOf S n st nsp (chainHead chain) fr2 .eqlevCanon))) = BitVec.ofInt 32 st.eqlevCanon := by
    rw [show nautyR.width .eqlevCanon = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr2 .eqlevCanon = st.eqlevCanon from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl]
  have hd1 : d1 = BitVec.ofNat 32 level - BitVec.ofInt 32 st.eqlevCanon := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', e2, ev]
  clear_value d1
  subst hd1
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) := toInt_ofNat32 (by omega)
  have hev : (BitVec.ofInt 32 st.eqlevCanon).toInt = st.eqlevCanon := toInt_ofInt32_of (by omega) a7
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hg : (!sf.zf && (sf.sf == sf.of)) = decide (st.eqlevCanon < (level : Int)) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [e2, ev, cond_g32, hlv, hev]
  clear_value fl1
  sym =>
  kstep 1
  tactic =>
  by_cases hc : st.eqlevCanon < (level : Int)
  · rw [show decide (st.eqlevCanon < (level : Int)) = true by simp only [decide_eq_true_eq]; omega] at hg
    simp only [hg, ↓reduceIte]
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_neg (show ¬ Int.ofNat level ≤ st.eqlevCanon by simp only [Int.ofNat_eq_coe]; omega)]
    exact hm
  · rw [show decide (st.eqlevCanon < (level : Int)) = false by
      simp only [decide_eq_false_iff_not]; omega] at hg
    simp only [hg, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c20a240]
      exact sep_at h2 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hsi1 : SInv { st with eqlevCanon := Int.ofNat level } := by
      exact { hsi with scalars := ⟨a1, a2, a3, a4, a5, by simp only [Int.ofNat_eq_coe]; omega,
        by simp only [Int.ofNat_eq_coe]; omega, a8, a9, a10, a11, a12⟩ }
    have hm2 : dm1 =⋆ NautyStatics S ctx { st with eqlevCanon := Int.ofNat level } pre nsp chain ⋆ Y := by
      rw [← hA]
      refine storeInt_val (v' := Int.ofNat level) ?_ ?_
      · rw [e2, hlv]; rfl
      · simp only [address_size, rip_addr, c20a240]
        exact store_at (by decide) (NautyStatics.store hm .eqlevCanon _ hsi1
          (fun fr => ⟨fr, bssOf_setF_eqlevCanon _⟩) rfl)
    obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm2 .compCanon
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c20a241]
      exact sep_at h3 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA2 : Mem.storeInt dm1 _ 4 _ = dm2
    have hsi2 : SInv { st with eqlevCanon := Int.ofNat level, compCanon := 0 } := by
      exact { hsi with scalars := ⟨a1, a2, a3, a4, a5, by simp only [Int.ofNat_eq_coe]; omega,
        by simp only [Int.ofNat_eq_coe]; omega, show (-1 : Int) ≤ 0 by decide,
        show (0 : Int) ≤ 1 by decide, a10, a11, a12⟩ }
    have hm3 : dm2 =⋆ NautyStatics S ctx { st with eqlevCanon := Int.ofNat level, compCanon := 0 }
        pre nsp chain ⋆ Y := by
      rw [← hA2]
      refine storeInt_val (v' := 0) (by decide) ?_
      simp only [address_size, rip_addr, c20a241]
      exact store_at (by decide) (NautyStatics.store hm2 .compCanon _ hsi2
        (fun fr => ⟨fr, bssOf_setF_compCanon _⟩) rfl)
    sym =>
    kstep 1
    tactic =>
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_pos (show Int.ofNat level ≤ st.eqlevCanon from Int.not_lt.mp hc)]
    exact hm3

end C

end Track4.Search.Firstpath
