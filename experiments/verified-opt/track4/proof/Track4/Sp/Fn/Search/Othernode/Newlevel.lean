import Track4.Sp.Fn.Search.Othernode.Prune

/-!
# `othernode0`: the prune tail's `newlevel` block (`L40264b`, index 274, to `L402580`, 217)

* `oseg_p3`: `eax := newlevel` (the two `cmov`s), `needshortprune := 1` when the prune was
  recorded (`r15d = 1`) and `newlevel ≠ gca_first`, then (as `newlevel < level`) to 217.
* `oseg_p214`: `L402578`'s `jle 402690` is not taken when `eax < level` (so the leaf code always
  returns through `L402580`).
* 32-bit helpers: `lea32m1i`/`lea32m1`/`lea32m1n` (`lea -1(%r),%e`, no `omega` on bitvectors),
  `toInt32_ofInt`, `toInt32_ofNat`, `eq32ni`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Track4.Sp.Search.Firstpath (Env Outer fp_conv ofInt_ptr storeInt_val)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- A 32-bit `lea -1(%r), %e`. -/
theorem lea32m1i (r : BitVec 64) (a : Int) (c : Int64) (hr : r.setWidth 32 = BitVec.ofInt 32 a)
    (hc : c.toInt = -1) :
    BitVec.setWidth 32 (r + BitVec.ofInt 64 c.toInt) = BitVec.ofInt 32 (a - 1) := by
  rw [hc, BitVec.setWidth_add _ _ (by decide), hr,
    show BitVec.setWidth 32 (BitVec.ofInt 64 (-1)) = BitVec.ofInt 32 (-1) by decide,
    Int.sub_eq_add_neg, BitVec.ofInt_add]

theorem lea32m1 (r : BitVec 64) (a : Nat) (c : Int64) (hr : r.setWidth 32 = BitVec.ofNat 32 a)
    (hc : c.toInt = -1) :
    BitVec.setWidth 32 (r + BitVec.ofInt 64 c.toInt) = BitVec.ofInt 32 ((a : Int) - 1) :=
  lea32m1i r a c (by rw [hr, BitVec.ofInt_natCast]) hc

theorem lea32m1n (a : Nat) (c : Int64) (hc : c.toInt = -1) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat +
      BitVec.ofInt 64 c.toInt) = BitVec.ofInt 32 ((a : Int) - 1) :=
  lea32m1 _ a c (by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]) hc

theorem sw32_64 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

theorem toInt32_ofInt {e : Int} (h1 : -2 ^ 31 ≤ e) (h2 : e < 2 ^ 31) : (BitVec.ofInt 32 e).toInt = e := by
  rw [BitVec.toInt_ofInt]; simp only [Int.bmod]; split <;> omega

theorem toInt32_ofNat {a : Nat} (h : a < 2 ^ 31) : (BitVec.ofNat 32 a).toInt = a := by
  rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega

theorem eq32ni {a : Nat} {b : Int} (ha : a < 2 ^ 31) (hb1 : -2 ^ 31 ≤ b) (hb2 : b < 2 ^ 31) :
    BitVec.ofNat 32 a = BitVec.ofInt 32 b ↔ b = a := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rw [toInt32_ofNat ha, toInt32_ofInt hb1 hb2] at this
    exact this.symm
  · intro h; subst h; rw [BitVec.ofInt_natCast]

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402578` (214): `cmp %eax,%ebx; jle 402690`, not taken as `eax = nl < level`. -/
theorem oseg_p214 (s : MachineData) (level : Nat) (nl : Int) (hl : level < 2 ^ 31)
    (hnl1 : -1 ≤ nl) (hnl2 : nl < level)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 nl) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 217 ∧ t.data.regs = s.regs ∧ t.data.dmem = s.dmem ∧
        t.data.df = s.df)
      ⟨s, chunk019.toExecutable.addrOf 214⟩ := by
  have hb1 : -2 ^ 31 ≤ nl := by omega
  have hb2 : nl < 2 ^ 31 := by omega
  have hb3 : ¬ ((level : Int) ≤ nl) := by omega
  sym =>
  kstep 2
  tactic =>
  rename_i d fl
  have hle : ((fl.sf != fl.of) || fl.zf) = false := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, hrax]
    rw [cond_le32, toInt32_ofInt hb1 hb2, toInt32_ofNat hl]
    simp only [decide_eq_false_iff_not]; exact hb3
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hle]
  exact .done _ ⟨by simp, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40264b` (274): `eax = newlevel`; `needshortprune = 1` if the prune was recorded (`r15d = 1`)
and `newlevel ≠ gca_first`; then (`newlevel < level`) to `L402580` (217). -/
theorem oseg_p3 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (level : Nat) (ok : Bool) (hl : level < 2 ^ 31)
    (hnc1 : 1 ≤ st.noncheaplevel) (hncl : st.noncheaplevel ≤ level) (hec : 0 ≤ st.eqlevCanon)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.noncheaplevel)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = if ok then 1#32 else 0#32)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre false chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 217 ∧
      (t.data.dmem =⋆ NautyStatics S ctx st pre (ok && onewlevel st != st.gcaFirst) chain ⋆ R) ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (onewlevel st) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 274⟩ := by
  have hsc := (NautyStatics.open hm).1.scalars
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .allsamelevel
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .eqlevCanon
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .allsamelevel)
      (bssOf S n st false (chainHead chain) fr1 .allsamelevel))) = BitVec.ofNat 32 st.allsamelevel := by
    rw [show nautyR.width .allsamelevel = 4 from rfl,
      show bssOf S n st false (chainHead chain) fr1 .allsamelevel = ((st.allsamelevel : Nat) : Int) from rfl,
      Track4.Sp.IO.ofInt_cell4]
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .eqlevCanon)
      (bssOf S n st false (chainHead chain) fr2 .eqlevCanon))) = BitVec.ofInt 32 st.eqlevCanon := by
    rw [show nautyR.width .eqlevCanon = 4 from rfl, Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl]; rfl
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a276]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a277]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1, hv2]
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero]
  rw [lea32m1n _ _ (by decide)]
  sym =>
  kstep 1
  tactic =>
  rename_i d fl
  have hg : (!fl.zf && fl.sf == fl.of) = decide (st.eqlevCanon < st.allsamelevel) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sw32_64]
    rw [cond_g32, toInt32_ofInt (by omega) (by omega), toInt32_ofNat (by omega)]
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64,
    BitVec.add_zero]
  rw [lea32m1 _ _ _ hrdx (by decide)]
  sym =>
  kstep 1
  tactic =>
  rename_i v0
  have hv0 : v0 = BitVec.ofInt 32 (osave st) := by
    simp only [v0, hg, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw32_64]
    unfold osave
    by_cases h : st.eqlevCanon < st.allsamelevel
    · simp [h]
    · simp [h]
  clear_value v0
  subst hv0
  sym =>
  kstep 1
  tactic =>
  rename_i d2 fl2
  have hos1 : -1 ≤ osave st := by unfold osave; simp only [Int.ofNat_eq_natCast]; split <;> omega
  have hos2 : osave st < 2 ^ 31 := by unfold osave; simp only [Int.ofNat_eq_natCast]; split <;> omega
  have hge : (fl2.sf == fl2.of) = decide ((st.noncheaplevel : Int) ≤ osave st) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sw32_64, hrdx]
    rw [cond_ge32, toInt32_ofInt (by omega) (by omega), toInt32_ofNat (by omega)]
  clear_value d2 fl2
  sym =>
  kstep 1
  tactic =>
  rename_i v1
  have hv1 : v1 = BitVec.ofInt 32 (onewlevel st) := by
    simp only [v1, hge, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw32_64]
    unfold onewlevel
    by_cases h : (st.noncheaplevel : Int) ≤ osave st
    · simp [h]
    · simp [h]
  clear_value v1
  subst hv1
  sym =>
  kstep 1
  tactic =>
  rename_i tv af
  have hz : (tv == BitVec.zero 32) = !ok := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr15]
    cases ok <;> decide
  clear_value tv
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  have hnl1 := onewlevel_nonneg st hnc1 hec
  have hnl2 := onewlevel_lt st hncl
  cases ok
  · simp only [Bool.not_false, ite_true]
    refine eventually_weaken _ _ _ _ (fun t ht => ?_) (oseg_p214 _ level (onewlevel st) hl
      (by omega) hnl2 hrbx (sw32_64 _))
    obtain ⟨hpc, hregs, hdm, hdf⟩ := ht
    refine ⟨hpc, ?_, ?_, ?_, hdf, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hregs, hdm, Bool.false_and]
    · exact hm
    · exact sw32_64 _
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm .gcaFirst
    have hv3 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .gcaFirst)
        (bssOf S n st false (chainHead chain) fr3 .gcaFirst))) = BitVec.ofNat 32 st.gcaFirst := by
      rw [show nautyR.width .gcaFirst = 4 from rfl,
        show bssOf S n st false (chainHead chain) fr3 .gcaFirst = ((st.gcaFirst : Nat) : Int) from rfl,
        Track4.Sp.IO.ofInt_cell4]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a286]
      exact sep_at h3 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i d3 fl3
    have hnl3 : onewlevel st < 2 ^ 31 := Int.lt_trans hnl2 (by exact_mod_cast hl)
    have hz3 : fl3.zf = decide (onewlevel st = st.gcaFirst) := by
      simp (config := { zetaDelta := true }) only [hv3, UInt64.toNat, BitVec.ofNat_toNat, sw32_64]
      rw [cond_z32]
      exact decide_eq_decide.2 (eq32ni (by omega) (by omega) hnl3)
    clear_value d3 fl3
    sym =>
    kstep 1
    tactic =>
    simp only [hz3]
    by_cases hq : onewlevel st = st.gcaFirst
    · simp only [show decide (onewlevel st = ↑st.gcaFirst) = true from decide_eq_true hq, ite_true]
      refine eventually_weaken _ _ _ _ (fun t ht => ?_) (oseg_p214 _ level (onewlevel st) hl
        (by omega) hnl2 hrbx (sw32_64 _))
      obtain ⟨hpc, hregs, hdm, hdf⟩ := ht
      refine ⟨hpc, ?_, ?_, ?_, hdf, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [hregs, hdm, hq, bne_self_eq_false, Bool.true_and]
      · exact hm
      · exact sw32_64 _
    · simp only [show decide (onewlevel st = ↑st.gcaFirst) = false from decide_eq_false hq,
        Bool.false_eq_true, ite_false]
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
      have hb1 : -2 ^ 31 ≤ onewlevel st := by omega
      have hb3 : (onewlevel st) < (level : Int) := hnl2
      sym =>
      kstep 1
      tactic =>
      rename_i d5 fl5
      have hjg : (!fl5.zf && fl5.sf == fl5.of) = true := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, hrbx, UInt64.toNat, sw32_64]
        rw [cond_g32, toInt32_ofInt hb1 hnl3, toInt32_ofNat hl]
        exact decide_eq_true hb3
      clear_value d5 fl5
      sym =>
      kstep 1
      tactic =>
      simp only [hjg, ite_true]
      have hne : (onewlevel st != ↑st.gcaFirst) = true := bne_iff_ne.2 hq
      exact .done _ ⟨by simp, by simpa only [hne, Bool.true_and] using hm4, sw32_64 _, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl⟩

end C

end Track4.Sp.Search.Othernode
