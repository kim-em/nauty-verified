import Track4.Fn.Search.Othernode.LeafDispatch

/-!
# `othernode0`: `testcanlab`'s result (736) and `L402c5c` with `comp_canon < 0` (656)

* `oseg_w2` (736): `comp_canon := eax`, `ecx := eax`, `jne L402c5c` (656) iff `eax ≠ 0`, else on
  to 740 (`autoCanon`).
* `oseg_s656n` (656 with `ecx = -1`): the `jg` to 124 is not taken; `maxlevel` and `numbadleaves`
  as in the bad leaf (`obadSt`), through `L4025dc`/`L4025df` (244/246) to `L4025e4` (248).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Track4.Search.Firstpath (Env Outer Low fp_conv storeInt_val rcx_n32' owned_pull ofInt_ptr)
open Hex.GraphIso.Nauty (Search)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section W
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- 736: `comp_canon := eax`, `ecx := eax`, `test; jne L402c5c`. -/
theorem oseg_w2 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (c : Int) (hc : -1 ≤ c ∧ c ≤ 1)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 c)
    (hsi : SInv { st with compCanon := c })
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if c = 0 then chunk019.toExecutable.addrOf 740
        else chunk019.toExecutable.addrOf 656) ∧
      (t.data.dmem =⋆ NautyStatics S ctx { st with compCanon := c } pre nsp chain ⋆ R) ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 c ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 736⟩ := by
  have hx32 : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofInt 32 c := by
    rw [show s.regs.rax.toNat = s.regs.rax.toBitVec.toNat from rfl, ← hrax]; bv_omega
  have hv4 : Int.toBytes 4 (BitVec.ofNat 32 s.regs.rax.toNat).toInt = Int.toBytes 4 c := by
    rw [hx32]
    rcases (show c = -1 ∨ c = 0 ∨ c = 1 by omega) with h | h | h <;> subst h <;> decide
  obtain ⟨fr7, F7, h7⟩ := NautyStatics.load hm .compCanon
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a737]
    exact sep_at h7 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA7 : Mem.storeInt s.dmem _ 4 _ = dm7
  have hm7 : dm7 =⋆ NautyStatics S ctx { st with compCanon := c } pre nsp chain ⋆ R := by
    rw [← hA7]
    refine store_bytes hv4 ?_
    refine store_at ?_ (NautyStatics.store hm .compCanon _ hsi
      (fun fr => ⟨fr, bssOf_setF_compCanon c⟩) rfl)
    simp only [address_size, rip_addr, c19a737]; decide
  clear hA7
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hx : x = BitVec.ofInt 32 c := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrax]
  clear_value x
  subst hx
  sym =>
  kstep 1
  tactic =>
  rcases (show c = -1 ∨ c = 0 ∨ c = 1 by omega) with h | h | h <;> subst h
  · simp only [show (BitVec.ofInt 32 (-1) == BitVec.zero 32) = false by decide, Bool.not_false,
      ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, hm7, by simp [hx32] <;> decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [show (BitVec.ofInt 32 0 == BitVec.zero 32) = true by decide, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, hm7, by simp [hx32] <;> decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [show (BitVec.ofInt 32 1 == BitVec.zero 32) = false by decide, Bool.not_false,
      ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, hm7, by simp [hx32] <;> decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- 656 (`L402c5c`) with `ecx = -1` (`comp_canon < 0`, from `testcanlab`): the `jg` to 124 is not
taken; then `cmp %esi,%ebx; jg L4025dc`: `maxlevel := level` if deeper, `numbadleaves += 1`, to
`L4025e4` (248). -/
theorem oseg_s656n (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (level : Nat) (hln : level ≤ n)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 (-1))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 248 ∧
      (t.data.dmem =⋆ NautyStatics S ctx (obadSt level st) false nsp chain ⋆ R) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 656⟩ := by
  have hi := (NautyStatics.open hm).1
  have hnl := (NautyStatics.open hm).2.1.nlt
  have hml := hi.maxlevelLe
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .stats
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .n
  obtain ⟨fr3, F3, h3⟩ := ostats_load hm .maxlevel
  have h3' : s.dmem =⋆ Eq ((Int.toBytes 4 (st.maxlevel : Int)).At (S.stats + 0x28#64)) ⋆ F3 := h3
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a658]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats)
      (bssOf S n st nsp (chainHead chain) fr1 .stats))) = S.stats := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a659]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width .n = 4 from rfl,
    show bssOf S n st nsp (chainHead chain) fr2 .n = ((n : Nat) : Int) from rfl,
    Track4.IO.ofInt_cell4]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3' (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [Track4.IO.ofInt_cell4]
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hx : x = BitVec.ofInt 32 (-1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrcx]
  clear_value x
  subst hx
  sym =>
  kstep 1
  tactic =>
  simp only [show (!(4294967295#32 == BitVec.zero 32) && (4294967295#32).msb == false) = false by
    decide, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i d fl
  have hle : (fl.sf != fl.of || fl.zf) = decide (level ≤ st.maxlevel) := by
    simp (config := { zetaDelta := true }) only [hb32, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le, hrbx, sw32_64]
    exact cmp_le32n (a := level) (c := st.maxlevel) (by omega) (by omega)
  have hgt : (!fl.zf && fl.sf == fl.of) = decide (st.maxlevel < level) := by
    revert hle; cases fl.sf <;> cases fl.of <;> cases fl.zf <;> simp <;> omega
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hgt]
  by_cases hq : st.maxlevel < level
  · simp only [hq, decide_true, ite_true]
    sym =>
    kstep 2
    case h_mem => tactic => exact sep_at h3' (by daddr)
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
    obtain ⟨F4, h4⟩ := (ostats_nbl hm1).1
    sym =>
    kstep 2
    case h_mem => tactic => exact sep_at h4 (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    case h_mem => tactic => exact sep_at h4 (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i v1 st1
    have hv1' : Int.toBytes 8 v1.toInt = Int.toBytes 8 ((st.numbadleaves + 1 : Nat) : Int) := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact Track4.Search.Firstpath.add_bytes8' _ _
    clear_value v1
    generalize hB : Mem.storeInt dm1 _ 8 _ = dm2
    have hm2 : dm2 =⋆ NautyStatics S ctx (obadSt level st) false nsp chain ⋆ R := by
      rw [← hB, show obadSt level st = { st with maxlevel := level, numbadleaves := st.numbadleaves + 1 } by
        unfold obadSt; rw [if_pos (by omega)]]
      exact store_at (a' := S.stats + 0x20#64) (by daddr) ((ostats_nbl hm1).2 _ hv1')
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, hm2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨F4, h4⟩ := (ostats_nbl hm).1
    sym =>
    kstep 1
    kstep 2
    case h_mem => tactic => exact sep_at h4 (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    case h_mem => tactic => exact sep_at h4 (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i v1 st1
    have hv1' : Int.toBytes 8 v1.toInt = Int.toBytes 8 ((st.numbadleaves + 1 : Nat) : Int) := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact Track4.Search.Firstpath.add_bytes8' _ _
    clear_value v1
    generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
    have hm2 : dm1 =⋆ NautyStatics S ctx (obadSt level st) false nsp chain ⋆ R := by
      rw [← hA, show obadSt level st = { st with numbadleaves := st.numbadleaves + 1 } by
        unfold obadSt; rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]]
      exact store_at (a' := S.stats + 0x20#64) (by daddr) ((ostats_nbl hm).2 _ hv1')
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, hm2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end W

end Track4.Search.Othernode
