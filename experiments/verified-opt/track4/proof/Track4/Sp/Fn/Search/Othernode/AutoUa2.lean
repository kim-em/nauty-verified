import Track4.Sp.Fn.Search.Othernode.LeafAutoB
import Track4.Sp.Fn.Search.Othernode.LeafAutoB1
import Track4.Sp.Fn.Search.Othernode.LeafAutoB3
import Track4.Sp.Fn.Search.Othernode.Fmseg
import Track4.Sp.Fn.Search.Othernode.Half
import Track4.Sp.Fn.Search.Othernode.Classify

/-!
# `othernode0`: `numgenerators`, the `userautomproc` call and `doschreier` of the automorphism
leaves (chunk-level)

* `oseg_ua786` (786 to 796): `writeautoms = 0`: the `jne` to `L402f2b` (824) is not taken,
  **`writeperm` (0x402f9c) is not reached**; `numgenerators += 1`; `r10 = userautomproc`
  (`emitGeneratorA`, not 0): the `je` to `L402ed5` (802) is not taken.
* `oseg_ua490` (490 to 498): `r10 = userautomproc`, `numorbits := eax`, `numgenerators += 1`;
  the `je` to `L4029ea` (504) is not taken.
* `oseg_uac` (796 / 498): `ecx = numorbits`, `r9d = n`, `r8d = stabvertex`, `rdx = orbits`,
  `rsi = workperm`, `call *%r10`, return address `addrOf 802` / `addrOf 504`.
* `oseg_uad` (802 / 504 to 806 / 509): `doschreier = 0`: the `jne` to `L402f5d` (833) /
  `L402d0b` (the `addgenerator` calls at 0x402fc4 / 0x402d72) is not taken.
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

namespace AutoUa2

theorem sw (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

theorem v32 {x : BitVec 64} {a : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.ofNat 32 x.toNat = BitVec.ofNat 32 a := by
  rw [← h]; apply BitVec.eq_of_toNat_eq; simp

theorem bytes32 {x : BitVec 32} {a : Nat} (h : x = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    Int.toBytes 4 x.toInt = Int.toBytes 4 (a : Int) := by
  rw [toBytes_toInt (n := 4) x]
  rw [show x = BitVec.ofNat (8 * 4) a from h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem bytes32w {x : BitVec 32} {a : Nat} (h : x = BitVec.ofNat 32 a) :
    Int.toBytes 4 x.toInt = Int.toBytes 4 (a : Int) := by
  rw [toBytes_toInt (n := 4) x]
  apply Track4.Sp.Search.Firstpath.toBytes_congr
  rw [show x = BitVec.ofNat (8 * 4) a from h, BitVec.toNat_ofNat]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem uaA : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 emitGeneratorA)) =
    BitVec.ofInt 64 emitGeneratorA := ofInt_bytes8 _

end AutoUa2

open AutoUa2

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 786 to 796: `writeautoms = 0` (the `writeperm` branch is not taken),
`numgenerators += 1`, `r10 = userautomproc ≠ 0`. -/
theorem oseg_ua786 (s : MachineData) (bs : NautyF → Int) (sb : BitVec 64) (sf : StatsF → Int)
    (R : Mem 64 → Prop) (ng : Nat)
    (hbw : bs .writeautoms = 0) (hbu : bs .userautomproc = emitGeneratorA)
    (hsf : sf .numgenerators = ng)
    (hrax : s.regs.rax.toBitVec = sb)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 796 ∧
      (t.data.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At (setF sf .numgenerators (ng + 1)) ⋆ R)) ∧
      t.data.regs.rax = s.regs.rax ∧ t.data.regs.r10.toBitVec = BitVec.ofInt 64 emitGeneratorA ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 786⟩ := by
  have h1 := nautyR.load hm .writeautoms
  have hraxn : s.regs.rax.toNat = sb.toNat := by rw [← hrax]; rfl
  have h3 := nautyR.load hm .userautomproc
  have hm' : s.dmem =⋆ (statsR sb).At sf ⋆ (nautyR.At bs ⋆ R) := fp_conv (by ac_rfl) hm
  have h2 := (statsR sb).load hm' .numgenerators
  have h2' : s.dmem =⋆ Eq ((Int.toBytes 4 (ng : Int)).At (sb + 0x10#64)) ⋆
      ((statsR sb).rest sf .numgenerators ⋆ (nautyR.At bs ⋆ R)) := by
    rw [← hsf]; exact h2
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .writeautoms)
      (bs .writeautoms))) = 0#32 := by
    rw [show nautyR.width .writeautoms = 4 from rfl, hbw]; rfl
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .userautomproc)
      (bs .userautomproc))) = 0x402030#64 := by
    rw [show nautyR.width .userautomproc = 8 from rfl, hbu, uaA]; rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a787]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hz : (x == BitVec.zero 32) = true := by simp (config := { zetaDelta := true })
  clear_value x
  simp only [hz, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte]
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h2' (by simp (config := { zetaDelta := true }) only [hrax, hraxn]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a792]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv3, Track4.Sp.IO.ofInt_cell4]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2' (by simp (config := { zetaDelta := true }) only [hrax, hraxn]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt s.dmem _ 4 _ = dm2
  have hm2 : dm2 =⋆ nautyR.At bs ⋆ ((statsR sb).At (setF sf .numgenerators (ng + 1)) ⋆ R) := by
    rw [← hA2]
    have hsa : (statsR sb).addr .numgenerators = sb + 0x10#64 := rfl
    refine fp_conv (by ac_rfl) (store_at (by rw [hsa]; simp (config := { zetaDelta := true }) only [hrax, hraxn]; daddr)
      (store_bytes (bytes32w ?_) ((statsR sb).store hm' .numgenerators ((ng + 1 : Nat) : Int))))
    simp (config := { zetaDelta := true }) only [sw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    first | rfl | (rw [BitVec.ofNat_add]; rfl) | bv_omega
  clear hA2
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hz : (x == BitVec.zero 64) = false := by
    first | (simp (config := { zetaDelta := true }); done) | (simp (config := { zetaDelta := true }); decide)
  clear_value x
  simp only [hz, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte]
  exact .done _ ⟨rfl, hm2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end C

end Track4.Sp.Search.Othernode
