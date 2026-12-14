import Track4.Sp.Fn.Search.Othernode.LeafAutoB
import Track4.Sp.Fn.Search.Othernode.LeafAutoB1
import Track4.Sp.Fn.Search.Othernode.LeafAutoB2
import Track4.Sp.Fn.Search.Othernode.LeafAutoB3
import Track4.Sp.Fn.Search.Othernode.Fmseg
import Track4.Sp.Fn.Search.Othernode.Half
import Track4.Sp.Fn.Search.Othernode.Classify

/-!
# `othernode0`: `numorbits`, `numgenerators` and the `userautomproc` call of the automorphism
leaves (chunk-level)

After `orbjoin`: `stats->numorbits := eax`; on the `autoCanon` side, to `L402f7e` (840) if the
orbits did not change. Then `writeautoms = 0` (`writeperm` is not called),
`++stats->numgenerators`, `userautomproc = emitGeneratorA ≠ 0` (the call is made), and
`doschreier = 0` (`addgenerator` is not called).

* `oseg_ua781` (781 to 840 / 786): `ecx` = the saved old `numorbits` (`0x8(%rsp)`),
  `numorbits := eax`, `je 840` if they are equal.
* `oseg_ua786` (786 to 796): `writeautoms = 0`: the `jne` to `L402f2b` (824) is not taken,
  **`writeperm` (0x402f9c) is not reached**; `numgenerators += 1`; `r10 = userautomproc`, which
  is not 0: the `je` to `L402ed5` (802) is not taken.
* `oseg_ua490` (490 to 498): `r10 = userautomproc`, `numorbits := eax`, `numgenerators += 1`,
  the `je` to `L4029ea` (504) is not taken.
* `oseg_uac` (796 / 498): `ecx = numorbits`, `r9d = n`, `r8d = stabvertex`, `rdx = orbits`,
  `rsi = workperm`, `call *%r10`, return address `addrOf 802` / `addrOf 504`.
* `oseg_uad` (802 / 504): `doschreier = 0`: the `jne` to `L402f5d` (833) / `L402d0b` is not
  taken, **`addgenerator` (0x402fc4 / 0x402d72) is not reached**; to 806 / 509.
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
namespace AutoUa

theorem sw (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

theorem v32 {x : BitVec 64} {a : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.ofNat 32 x.toNat = BitVec.ofNat 32 a := by
  rw [← h]; apply BitVec.eq_of_toNat_eq; simp

theorem bytes32 {x : BitVec 32} {a : Nat} (h : x = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    Int.toBytes 4 x.toInt = Int.toBytes 4 (a : Int) := by
  rw [toBytes_toInt (n := 4) x]
  rw [show x = BitVec.ofNat (8 * 4) a from h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]


end AutoUa

open AutoUa

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 781 to 840 / 786: `ecx` = the old `numorbits` (saved at `0x8(%rsp)`),
`stats->numorbits := eax` (`orbjoin`'s result), `rax = stats`, `je L402f7e` (840) if equal. -/
theorem oseg_ua781 (s : MachineData) (bs : NautyF → Int) (sb : BitVec 64) (sf : StatsF → Int)
    (R : Mem 64 → Prop) (no no' : Nat) (hno : no < 2 ^ 31) (hno' : no' < 2 ^ 31)
    (hbs : bs .stats = ptr sb)
    (hr15 : s.regs.r15.toBitVec = sb)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 no')
    (h8 : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 (no : Int)).At (s.regs.rsp.toBitVec + 8#64)) ⋆ F)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if no = no' then chunk019.toExecutable.addrOf 840
        else chunk019.toExecutable.addrOf 786) ∧
      (t.data.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At (setF sf .numorbits no') ⋆ R)) ∧
      t.data.regs.rax.toBitVec = sb ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 781⟩ := by
  obtain ⟨F8, h8⟩ := h8
  have hm' : s.dmem =⋆ (statsR sb).At sf ⋆ (nautyR.At bs ⋆ R) := fp_conv (by ac_rfl) hm
  have h2 : s.dmem =⋆ Eq ((Int.toBytes 4 (sf .numorbits)).At (sb + 0xc#64)) ⋆
      ((statsR sb).rest sf .numorbits ⋆ (nautyR.At bs ⋆ R)) := (statsR sb).load hm' .numorbits
  have ha32 := v32 hrax
  have hr15n : s.regs.r15.toNat = sb.toNat := by rw [← hr15]; rfl
  have hsa : (statsR sb).addr .numorbits = sb + 0xc#64 := rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h8 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by simp (config := { zetaDelta := true }) only [hr15, hr15n]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt s.dmem _ 4 _ = dm2
  have hm2 : dm2 =⋆ (statsR sb).At (setF sf .numorbits no') ⋆ (nautyR.At bs ⋆ R) := by
    rw [← hA2]
    exact store_at (by rw [hsa]; simp (config := { zetaDelta := true }) only [hr15, hr15n]; daddr)
      (store_bytes (bytes32 ha32 (by omega)) ((statsR sb).store hm' .numorbits _))
  have hmB : dm2 =⋆ nautyR.At bs ⋆ ((statsR sb).At (setF sf .numorbits no') ⋆ R) :=
    fp_conv (by ac_rfl) hm2
  have h3 := nautyR.load hmB .stats
  have h4 : dm2 =⋆ Eq ((Int.toBytes 4 ((no' : Nat) : Int)).At (sb + 0xc#64)) ⋆
      ((statsR sb).rest (setF sf .numorbits no') .numorbits ⋆ (nautyR.At bs ⋆ R)) := by
    have := (statsR sb).load hm2 .numorbits
    rw [setF_self] at this; exact this
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats) (bs .stats))) = sb := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8, hbs, ofInt_ptr]
  clear hA2
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a784]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv3]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h4 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hz : fl.zf = decide (no = no') := by
    simp (config := { zetaDelta := true }) only [setF_self, Track4.Sp.IO.ofInt_cell4,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw]
    exact eq32n (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases hq : no = no'
  · simp only [hq, decide_true, ite_true]
    exact .done _ ⟨by simp, hmB, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    exact .done _ ⟨rfl, hmB, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end C

end Track4.Sp.Search.Othernode
