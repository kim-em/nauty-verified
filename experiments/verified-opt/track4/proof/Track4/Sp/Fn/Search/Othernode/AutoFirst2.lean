import Track4.Sp.Fn.Search.Othernode.LeafAutoB
import Track4.Sp.Fn.Search.Othernode.LeafAutoB1
import Track4.Sp.Fn.Search.Othernode.LeafAutoB2
import Track4.Sp.Fn.Search.Othernode.Fmseg
import Track4.Sp.Fn.Search.Othernode.Half
import Track4.Sp.Fn.Search.Othernode.Classify

/-!
# `othernode0`: the `isautom` call of the `autoFirst` leaf (chunk-level)

* `oseg_af667` (`L402c85`, 667 to `isautom`'s entry): `rsi = workperm` (from `rdi`),
  `edx = digraph`, `rdi = g`, `call *dispatch` (the `dIsautom` slot), return address `addrOf 671`.
* `oseg_af671` (671 to 673 / 682): `test %eax,%eax; je L402cc7` (682) if `isautom` failed.
* `oseg_af673` (673 to `L402943`, 468): `rax = stats`, `r8d = n`, `rdi = workperm`,
  `maxlevel := level` if larger, `ecx = m`.
* `oseg_af682` (`L402cc7`, 682 to `L4023be`, 115): `getcanon = 1`: the `je` to `L4025d0` (240) is
  not taken; `ecx = comp_canon`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Track4.Sp.Search.Firstpath (Env Outer fp_conv ofInt_ptr owned_pull toBytes8_congr)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

namespace AutoFirst2

theorem sw (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

end AutoFirst2

open AutoFirst2

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402c85` (667 to `isautom`'s entry): `isautom(g, workperm, digraph, m, n)` through
`dispatch.isautom`. -/
theorem oseg_af667 (E : Env) (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop)
    (pg : BitVec 64)
    (hbd : bs .digraph = 0) (hbg : bs .g = ptr pg) (hbi : bs .dIsautom = isautomA)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ (Owned 8 (E.a - 8#64) ⋆ R)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = Int64.ofBitVec (BitVec.ofInt 64 isautomA) ∧
      t.data.regs.rsp.toBitVec = E.a - 8#64 ∧ t.data.df = s.df ∧
      t.data.regs.rdi.toBitVec = pg ∧ t.data.regs.rsi = s.regs.rdi ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = 0#32 ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.r8 = s.regs.r8 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 671) (E.a - 8#64) ⋆
        (nautyR.At bs ⋆ R)))
      ⟨s, chunk019.toExecutable.addrOf 667⟩ := by
  have h1 := nautyR.load hm .digraph
  have h2 := nautyR.load hm .g
  have h3 := nautyR.load hm .dIsautom
  have hR : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ (nautyR.At bs ⋆ R) := fp_conv (by ac_rfl) hm
  obtain ⟨b8, hl, h0⟩ := owned_pull hR
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .digraph) (bs .digraph))) =
      0#32 := by
    rw [show nautyR.width .digraph = 4 from rfl, hbd]; rfl
  have hv2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .g) (bs .g))) = pg := by
    rw [show nautyR.width .g = 8 from rfl, ofInt_bytes8, hbg, ofInt_ptr]
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .dIsautom) (bs .dIsautom))) =
      BitVec.ofInt 64 isautomA := by
    rw [show nautyR.width .dIsautom = 8 from rfl, ofInt_bytes8, hbi]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a669]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a670]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a671]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - 8#64 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - 8#64 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨by simp only [hv3]; first | rfl | decide, rfl, rfl, hv2, rfl, by simp only [hv1, sw], rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 671 to 673 / `L402cc7` (682): `test %eax,%eax; je` if `isautom` returned 0. -/
theorem oseg_af671 (s : MachineData) (a : Bool)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = (if a then 1#32 else 0#32)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if a then chunk019.toExecutable.addrOf 673 else chunk019.toExecutable.addrOf 682) ∧
      t.data.dmem = s.dmem ∧ t.data.df = s.df ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.r8 = s.regs.r8 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 671⟩ := by
  have ha : BitVec.ofNat 32 s.regs.rax.toNat = (if a then 1#32 else 0#32) := by
    rw [← hrax]; apply BitVec.eq_of_toNat_eq; simp
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hz : (x == BitVec.zero 32) = !a := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax, BitVec.and_self]
    cases a <;> rfl
  clear_value x
  simp only [hz]
  cases a
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    exact .done _ ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 673 to `L402943` (468): `rax = stats`, `r8d = n`, `rdi = workperm`,
`maxlevel := level` if `level > maxlevel`, `ecx = m`. -/
theorem oseg_af673 (s : MachineData) (bs : NautyF → Int) (sb : BitVec 64) (sf : StatsF → Int)
    (R : Mem 64 → Prop) (level ml n M : Nat) (hl : level < 2 ^ 31) (hml : ml < 2 ^ 31)
    (hn : n < 2 ^ 31) (hM : M < 2 ^ 31) (pw : BitVec 64)
    (hbs : bs .stats = ptr sb) (hbn : bs .n = n) (hbw : bs .workperm = ptr pw) (hbm : bs .m = M)
    (hsf : sf .maxlevel = ml)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 468 ∧
      (t.data.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At
        (if level > ml then setF sf .maxlevel level else sf) ⋆ R)) ∧
      t.data.regs.rax.toBitVec = sb ∧
      t.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      t.data.regs.rdi.toBitVec = pw ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 673⟩ := by
  have h1 := nautyR.load hm .stats
  have h3 := nautyR.load hm .n
  have h4 := nautyR.load hm .workperm
  have h5 := nautyR.load hm .m
  have hm' : s.dmem =⋆ (statsR sb).At sf ⋆ (nautyR.At bs ⋆ R) := fp_conv (by ac_rfl) hm
  have h2 := (statsR sb).load hm' .maxlevel
  have h2' : s.dmem =⋆ Eq ((Int.toBytes 4 (ml : Int)).At (sb + 0x28#64)) ⋆
      ((statsR sb).rest sf .maxlevel ⋆ (nautyR.At bs ⋆ R)) := by
    rw [← hsf]; exact h2
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats) (bs .stats))) = sb := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8, hbs]; exact ofInt_ptr _
  have hv3 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .n) (bs .n))) =
      BitVec.ofNat 32 n := by
    rw [show nautyR.width .n = 4 from rfl, hbn, Track4.Sp.IO.ofInt_cell4]
  have hv4 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .workperm) (bs .workperm))) =
      pw := by
    rw [show nautyR.width .workperm = 8 from rfl, ofInt_bytes8, hbw, ofInt_ptr]
  have hv5 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .m) (bs .m))) =
      BitVec.ofNat 32 M := by
    rw [show nautyR.width .m = 4 from rfl, hbm, Track4.Sp.IO.ofInt_cell4]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a674]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a675]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a676]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2' (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hle : (fl.sf != fl.of || fl.zf) = decide (level ≤ ml) := by
    simp (config := { zetaDelta := true }) only [hb32, Track4.Sp.IO.ofInt_cell4]
    exact cmp_le32n (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hle]
  by_cases hq : level ≤ ml
  · simp only [hq, decide_true, ite_true]
    rw [if_neg (by omega)]
    sym =>
    kstep 2
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a681]
      exact sep_at h5 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, hm, rfl, by simp only [hv3, sw], hv4, by simp only [hv5, sw], rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    rw [if_pos (by omega)]
    sym =>
    kstep 1
    case h_mem => tactic => exact sep_at h2' (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hv : Int.toBytes 4 (BitVec.ofNat 32 s.regs.rbx.toNat).toInt =
        Int.toBytes 4 ((level : Nat) : Int) := by
      rw [toBytes_toInt (n := 4) (BitVec.ofNat 32 s.regs.rbx.toNat)]
      rw [show (BitVec.ofNat (8 * 4) s.regs.rbx.toNat) = BitVec.ofNat 32 level from hb32,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    generalize hA2 : Mem.storeInt s.dmem _ 4 _ = dm2
    have hm2 : dm2 =⋆ nautyR.At bs ⋆ ((statsR sb).At (setF sf .maxlevel level) ⋆ R) := by
      rw [← hA2]
      exact fp_conv (by ac_rfl) (store_at (a' := (statsR sb).addr .maxlevel)
        (by rw [show (statsR sb).addr .maxlevel = sb + 0x28#64 from rfl]; daddr)
        (store_bytes hv ((statsR sb).store hm' .maxlevel _)))
    have h1' := nautyR.load hm2 .m
    clear hA2
    sym =>
    kstep 2
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a681]
      exact sep_at h1' (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, hm2, rfl, by simp only [hv3, sw], hv4, by simp only [hv5, sw], rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402cc7` (682 to `L4023be`, 115): `getcanon = 1`, so the `je` to `L4025d0` is not taken;
`ecx = comp_canon`. -/
theorem oseg_af682 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (cc : Nat)
    (hcc : cc < 2 ^ 31) (hbg : bs .getcanon = 1) (hbc : bs .compCanon = cc)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 115 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 cc ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.rdx = s.regs.rdx ∧ t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 682⟩ := by
  have h1 := nautyR.load hm .getcanon
  have h2 := nautyR.load hm .compCanon
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .getcanon) (bs .getcanon))) =
      1#32 := by
    rw [show nautyR.width .getcanon = 4 from rfl, hbg]; rfl
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .compCanon) (bs .compCanon))) =
      BitVec.ofNat 32 cc := by
    rw [show nautyR.width .compCanon = 4 from rfl, hbc, Track4.Sp.IO.ofInt_cell4]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a684]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hz : (x == BitVec.zero 32) = false := by
    first | (simp (config := { zetaDelta := true }); done) | (simp (config := { zetaDelta := true }); decide)
  clear_value x
  simp only [hz, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a687]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, by simp only [hv2, sw], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

end C

end Track4.Sp.Search.Othernode
