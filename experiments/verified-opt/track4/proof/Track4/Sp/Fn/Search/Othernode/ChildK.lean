import Track4.Sp.Fn.Search.Othernode.ChildJ
import Track4.Sp.Fn.Search.Firstpath.RecProc

/-!
# `othernode0`: the level clamps of `recover` (index 382 to 402)

The clamps of `Firstpath/Clamp.lean` in chunk 19 (`recoverLevels level`, nauty's order):

* `ocl1` (382 to 386): `if (level < noncheaplevel) noncheaplevel = level + 1` (from `r12d`);
* `ocl2` (386 to 390): `if (level < eqlev_first) eqlev_first = level`;
* `ocl3` (390 to 394): `getcanon` is `1`, so the `je` to 402 at `0x40284b` is not taken;
* `ocl4` (394 to 397): `if (level < gca_canon) gca_canon = level`;
* `ocl5` (397 to 402): `if (level <= eqlev_canon) { eqlev_canon = level; comp_canon = 0; }`.

Then `orec_seg` (364 to 402, the rescan and the clamps: `recover nautyInf level st`) and
`orec_proc` (`OAtW` at 364 to `OAtW` at 402 with the recovered state).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer fp_conv storeInt_val clamp1 clamp2 clamp3 clamp4
  clamps_recover)
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

section C
attribute [local instance] chunk019_layout

set_option maxRecDepth 100000 in
theorem c19a384 : chunk019.toExecutable.addrOf 384 = 0x40282c := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a386 : chunk019.toExecutable.addrOf 386 = 0x402835 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a388 : chunk019.toExecutable.addrOf 388 = 0x40283b := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a390 : chunk019.toExecutable.addrOf 390 = 0x402843 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a392 : chunk019.toExecutable.addrOf 392 = 0x402849 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a395 : chunk019.toExecutable.addrOf 395 = 0x402853 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a397 : chunk019.toExecutable.addrOf 397 = 0x40285b := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a399 : chunk019.toExecutable.addrOf 399 = 0x402861 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a401 : chunk019.toExecutable.addrOf 401 = 0x402869 := by decide +kernel
set_option maxRecDepth 100000 in
theorem c19a402 : chunk019.toExecutable.addrOf 402 = 0x402873 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`noncheaplevel`'s clamp** (index 382 to 386), the new value from `r12d = level + 1`. -/
theorem ocl1 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level : Nat) (hl : level + 1 < 2 ^ 31)
    (hr12 : s.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (level + 1)))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 386 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ NautyStatics S ctx (clamp1 level st) pre nsp chain ⋆ Y)
      ⟨s, chunk019.toExecutable.addrOf 382⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hnc := hsi.scalars.2.2.1
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .noncheaplevel
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a384]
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
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', e2, ev]
  clear_value d1
  subst hd1
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) :=
    Track4.Sp.Search.Firstpath.toInt_ofNat32 (by omega)
  have hnv : (BitVec.ofNat 32 st.noncheaplevel).toInt = (st.noncheaplevel : Int) :=
    Track4.Sp.Search.Firstpath.toInt_ofNat32 hnc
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
      simp only [address_size, rip_addr, c19a386]
      exact sep_at h2 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hsi1 : SInv { st with noncheaplevel := level + 1 } := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsi.scalars
      exact { hsi with scalars := ⟨a1, a2, by simp only; omega, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ }
    have hm2 : dm1 =⋆ NautyStatics S ctx { st with noncheaplevel := level + 1 } pre nsp chain ⋆ Y := by
      rw [← hA]
      refine storeInt_val (v' := ((level + 1 : Nat) : Int)) ?_ ?_
      · have e12 : BitVec.ofNat 32 s.regs.r12.toNat = BitVec.ofNat 32 (level + 1) := by
          apply BitVec.eq_of_toNat_eq
          have h := congrArg BitVec.toNat hr12
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
          simp only [BitVec.toNat_ofNat, UInt64.toNat, h]
          omega
        rw [e12]; exact Track4.Sp.Search.Firstpath.toInt_ofNat32 (by omega)
      · simp only [address_size, rip_addr, c19a386]
        exact store_at (by decide) (NautyStatics.store hm .noncheaplevel _ hsi1
          (fun fr => ⟨fr, bssOf_setF_noncheaplevel (level + 1)⟩) rfl)
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_pos (show level < st.noncheaplevel by omega)]
    exact hm2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`eqlevFirst`'s clamp** (index 386 to 390). -/
theorem ocl2 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level : Nat) (hl : level + 1 < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 390 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ NautyStatics S ctx (clamp2 level st) pre nsp chain ⋆ Y)
      ⟨s, chunk019.toExecutable.addrOf 386⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hnc := hsi.scalars.2.2.2.2.1
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .eqlevFirst
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a388]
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
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', e2, ev]
  clear_value d1
  subst hd1
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) :=
    Track4.Sp.Search.Firstpath.toInt_ofNat32 (by omega)
  have hnv : (BitVec.ofNat 32 st.eqlevFirst).toInt = (st.eqlevFirst : Int) :=
    Track4.Sp.Search.Firstpath.toInt_ofNat32 hnc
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
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_neg (show ¬ level < st.eqlevFirst by omega)]; exact hm
  · rw [show decide ((st.eqlevFirst : Int) ≤ (level : Int)) = false by
      simp only [decide_eq_false_iff_not]; omega] at hge
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a390]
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
      · simp only [address_size, rip_addr, c19a390]
        exact store_at (by decide) (NautyStatics.store hm .eqlevFirst _ hsi1
          (fun fr => ⟨fr, bssOf_setF_eqlevFirst level⟩) rfl)
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_pos (show level < st.eqlevFirst by omega)]
    exact hm2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The `getcanon` test** (index 390 to 394): `getcanon = 1`, so the `je` to 402 at
`0x40284b` is not taken. -/
theorem ocl3 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 394 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.dmem = s.dmem)
      ⟨s, chunk019.toExecutable.addrOf 390⟩ := by
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .getcanon
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a392]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hvg : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .getcanon)
      (bssOf S n st nsp (chainHead chain) fr2 .getcanon))) = 1#32 := by
    rw [show nautyR.width .getcanon = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr2 .getcanon = 1 from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl]; rfl
  simp only [hvg]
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
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`gcaCanon`'s clamp** (index 394 to 397). -/
theorem ocl4 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level : Nat) (hl : level + 1 < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 397 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ NautyStatics S ctx (clamp3 level st) pre nsp chain ⋆ Y)
      ⟨s, chunk019.toExecutable.addrOf 394⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hnc := hsi.scalars.2.1
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .gcaCanon
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a395]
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
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', e2, ev]
  clear_value d1
  subst hd1
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) :=
    Track4.Sp.Search.Firstpath.toInt_ofNat32 (by omega)
  have hnv : (BitVec.ofNat 32 st.gcaCanon).toInt = (st.gcaCanon : Int) :=
    Track4.Sp.Search.Firstpath.toInt_ofNat32 hnc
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
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_neg (show ¬ level < st.gcaCanon by omega)]; exact hm
  · rw [show decide ((st.gcaCanon : Int) ≤ (level : Int)) = false by
      simp only [decide_eq_false_iff_not]; omega] at hge
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a397]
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
      · simp only [address_size, rip_addr, c19a397]
        exact store_at (by decide) (NautyStatics.store hm .gcaCanon _ hsi1
          (fun fr => ⟨fr, bssOf_setF_gcaCanon level⟩) rfl)
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_pos (show level < st.gcaCanon by omega)]
    exact hm2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`eqlev_canon`'s clamp** (index 397 to 402). -/
theorem ocl5 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level : Nat) (hl : level + 1 < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 402 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ NautyStatics S ctx (clamp4 level st) pre nsp chain ⋆ Y)
      ⟨s, chunk019.toExecutable.addrOf 397⟩ := by
  have hsi := (NautyStatics.open hm).1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsi.scalars
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .eqlevCanon
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a399]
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
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', e2, ev]
  clear_value d1
  subst hd1
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) :=
    Track4.Sp.Search.Firstpath.toInt_ofNat32 (by omega)
  have hev : (BitVec.ofInt 32 st.eqlevCanon).toInt = st.eqlevCanon :=
    Track4.Sp.Search.Firstpath.toInt_ofInt32_of (by omega) a7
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
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_neg (show ¬ Int.ofNat level ≤ st.eqlevCanon by simp only [Int.ofNat_eq_coe]; omega)]
    exact hm
  · rw [show decide (st.eqlevCanon < (level : Int)) = false by
      simp only [decide_eq_false_iff_not]; omega] at hg
    simp only [hg, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a401]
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
      · simp only [address_size, rip_addr, c19a401]
        exact store_at (by decide) (NautyStatics.store hm .eqlevCanon _ hsi1
          (fun fr => ⟨fr, bssOf_setF_eqlevCanon _⟩) rfl)
    obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm2 .compCanon
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a402]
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
      simp only [address_size, rip_addr, c19a402]
      exact store_at (by decide) (NautyStatics.store hm2 .compCanon _ hsi2
        (fun fr => ⟨fr, bssOf_setF_compCanon _⟩) rfl)
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_pos (show Int.ofNat level ≤ st.eqlevCanon from Int.not_lt.mp hc)]
    exact hm3

end C

end Track4.Sp.Search.Othernode
