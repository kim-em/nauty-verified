import Track4.Sp.Fn.Search.Firstpath.HookProc
import Track4.Sp.Lib.Dispatch
import Track4.Sp.Fn.KStep

/-!
# `firstpathnode0`: the `cheapautom` call (index 295 to 120)

* `seg_ch1` (`L403418`, index 295): `cheapautom(ptn, level, digraph, n)` through the dispatch
  slot `dispatch+0x28` (`bssOf`: `cheapautomA`), entered 8 bytes below the frame.
* `seg_ch2` (index 300): unless `cheapautom` says yes, `noncheaplevel = level + 1`; then
  `L4031a3` (index 120).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

theorem toInt_of_eq32 {x : BitVec 32} {k : Nat} (hk : k < 2 ^ 31) (h : x = BitVec.ofNat 32 k) :
    x.toInt = (k : Int) := by
  subst h
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  split <;> omega

section CH
attribute [local instance] chunk020_layout

theorem c20a297 : chunk020.toExecutable.addrOf 297 = 0x40346e := by decide
theorem c20a300 : chunk020.toExecutable.addrOf 300 = 0x403479 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The `cheapautom` call** (index 295 to `cheapautom`'s entry). -/
theorem seg_ch1 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = Int64.ofBitVec (BitVec.ofInt 64 cheapautomA) ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.r14 ∧
      t.data.regs.rsi.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbx.toNat) ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = 0#32 ∧ t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 300) (E.a - BitVec.ofNat 64 8) ⋆
        ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))
      ⟨s, chunk020.toExecutable.addrOf 295⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  rw [body_call E 0 0 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := by
    rw [show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero, Owned.zero, emp_sep, emp_sep] at hm0
    exact fp_conv (by ac_rfl) hm0
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .digraph
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .dCheapautom
  have hR : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := fp_conv (by ac_rfl) hm1
  obtain ⟨bs, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a297]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a300]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 8 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨by
      show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 cheapautomA))) = _
      rw [ofInt_bytes8]; rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  · simp only [Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 0)))) = _
    decide

theorem c20a304 : chunk020.toExecutable.addrOf 304 = 0x40348a := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **After `cheapautom`** (index 300 to 120): `noncheaplevel = level + 1` unless it says yes. -/
theorem seg_ch2 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (level : Nat) (Y : Mem 64 → Prop) (c : Bool)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = if c then 1#32 else 0#32)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hl : level + 1 < 2 ^ 31)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 120 ∧
      t.data.regs.rsp.toBitVec = E.a ∧
      t.data.df = s.df ∧ t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      Body E b (NautyStatics S ctx (if !c then { st with noncheaplevel := level + 1 } else st)
        pre nsp chain ⋆ Y) t.data)
      ⟨s, chunk020.toExecutable.addrOf 300⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  have hsi := (NautyStatics.open hm1).1
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .noncheaplevel
  sym =>
  kstep 1
  tactic =>
  rename_i z1 af1
  have hz : z1 = if c then 1#32 else 0#32 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.and_self]
    exact hrax
  clear_value z1; subst hz
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp only [show (0#32 == BitVec.zero 32) = true by decide, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true]
    sym =>
    kstep 2
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c20a304]
      exact sep_at h1 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hsi' : SInv { st with noncheaplevel := level + 1 } :=
      { hsi with scalars := ⟨hsi.scalars.1, hsi.scalars.2.1, by simp only; omega,
          hsi.scalars.2.2.2⟩ }
    have hm2 : dm1 =⋆ NautyStatics S ctx { st with noncheaplevel := level + 1 } pre nsp chain ⋆
        (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
      rw [← hA]
      refine storeInt_val (v' := ((level + 1 : Nat) : Int)) ?_ ?_
      · apply toInt_of_eq32 (k := level + 1) (by omega)
        simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, BitVec.ofInt_toInt,
          show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from by decide,
          show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide,
          show BitVec.ofInt 64 (0 : Int) = 0#64 from by decide]
        have := hrbx
        bv_omega
      · simp only [address_size, rip_addr, c20a304]
        exact store_at (by decide) (NautyStatics.store hm1 .noncheaplevel _ hsi'
          (fun fr => ⟨fr, bssOf_setF_noncheaplevel (level + 1)⟩) rfl)
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, hrsp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fp_conv (by ac_rfl) hm2⟩
  · simp only [↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp only [show (1#32 == BitVec.zero 32) = false by decide, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true]
    exact .done _ ⟨rfl, hrsp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩

end CH

end Track4.Sp.Search.Firstpath
