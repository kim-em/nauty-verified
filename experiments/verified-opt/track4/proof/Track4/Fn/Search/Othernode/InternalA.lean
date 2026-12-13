import Track4.Fn.Search.Othernode.ChooseProc
import Track4.Fn.Search.Othernode.Rip3
import Track4.Fn.Search.Firstpath.LoopEntry

/-!
# `othernode0`: the internal path's `cheapautom` call (index 292 to 307)

* `oseg_i0` (`L402690`, index 292): `needshortprune` is `0` (the statics' `nsp = false`), so the
  `jne` at `0x40269a` to `L402a29` is not taken; then `cheapautom(ptn, level, digraph, n)`
  through `dispatch+0x28` (`bssOf`: `cheapautomA`), entered 8 bytes below the frame.
* `oseg_i1` (index 302 to 307): unless `cheapautom` says yes, `noncheaplevel = level + 1`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Track4.Search.Firstpath (Env Outer Low fp_conv storeInt_val rcx_n32' toInt_of_eq32 owned_pull)
open Hex.GraphIso.Nauty (Search)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section I
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Index 292 to `cheapautom`'s entry**: the `needshortprune` test (not taken) and the call. -/
theorem oseg_i0 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : OBody E b (NautyStatics S ctx st pre false chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = Int64.ofBitVec (BitVec.ofInt 64 cheapautomA) ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.rbp ∧
      t.data.regs.rsi.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbx.toNat) ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = 0#32 ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 302) (E.a - BitVec.ofNat 64 8) ⋆
        ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (NautyStatics S ctx st pre false chain ⋆ Y)))))
      ⟨s, chunk019.toExecutable.addrOf 292⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre false chain ⋆ Y)) :=
    hm
  rw [obody_call E 0 0 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre false chain ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := by
    rw [show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero, Owned.zero, emp_sep, emp_sep] at hm0
    exact fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hnl := hS.nlt
  obtain ⟨fr0, F0, h0'⟩ := NautyStatics.load hm1 .needshortprune
  obtain ⟨fr4, F4, h4⟩ := NautyStatics.load hm1 .n
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .digraph
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .dCheapautom
  have hR : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (NautyStatics S ctx st pre false chain ⋆
      ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := fp_conv (by ac_rfl) hm1
  obtain ⟨bs, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a294]
    exact sep_at h0' (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  rename_i z1 _
  have hz : z1 = 0#32 := by
    simp (config := { zetaDelta := true }) only [show bssOf S n st false (chainHead chain) fr0
      NautyF.needshortprune = 0 from rfl]
    decide
  clear_value z1; subst hz
  simp only [show (!(0#32 == BitVec.zero 32)) = false by decide, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a298]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a299]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a302]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 8 := by
      simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨by
      show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 cheapautomA))) = _
      rw [ofInt_bytes8]; rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  · simp only [Track4.Fn.ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 0)))) = _
    decide
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes
      (nautyR.width .n) (bssOf S n st false (chainHead chain) fr4 .n))))) = _
    rw [show bssOf S n st false (chainHead chain) fr4 .n = (n : Int) from rfl,
      show nautyR.width .n = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]
    exact rcx_n32' (by omega)

theorem c19a306 : chunk019.toExecutable.addrOf 306 = 0x4026c4 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **After `cheapautom`** (index 302 to 307): `noncheaplevel = level + 1` unless it says yes. -/
theorem oseg_i1 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (level : Nat) (Y : Mem 64 → Prop) (c : Bool)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = if c then 1#32 else 0#32)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hl : level + 1 < 2 ^ 31)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 307 ∧
      t.data.regs.rsp = s.regs.rsp ∧
      t.data.df = s.df ∧ t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      OBody E b (NautyStatics S ctx (if !c then { st with noncheaplevel := level + 1 } else st)
        pre nsp chain ⋆ Y) t.data)
      ⟨s, chunk019.toExecutable.addrOf 302⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  have hsi := (NautyStatics.open hm1).1
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .noncheaplevel
  sym =>
  kstep 1
  tactic =>
  rename_i z1 af1
  have hz : z1 = if c then 1#32 else 0#32 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', Nat.shiftRight_zero,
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
      simp only [address_size, rip_addr, c19a306]
      exact sep_at h1 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hsi' : SInv { st with noncheaplevel := level + 1 } :=
      { hsi with scalars := ⟨hsi.scalars.1, hsi.scalars.2.1, by simp only; omega,
          hsi.scalars.2.2.2⟩ }
    have hm2 : dm1 =⋆ NautyStatics S ctx { st with noncheaplevel := level + 1 } pre nsp chain ⋆
        (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
      rw [← hA]
      refine storeInt_val (v' := ((level + 1 : Nat) : Int)) ?_ ?_
      · apply toInt_of_eq32 (k := level + 1) (by omega)
        simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_u64, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, BitVec.ofInt_toInt,
          show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from by decide,
          show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide,
          show BitVec.ofInt 64 (0 : Int) = 0#64 from by decide]
        have := hrbx
        bv_omega
      · simp only [address_size, rip_addr, c19a306]
        exact store_at (by decide) (NautyStatics.store hm1 .noncheaplevel _ hsi'
          (fun fr => ⟨fr, bssOf_setF_noncheaplevel (level + 1)⟩) rfl)
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fp_conv (by ac_rfl) hm2⟩
  · simp only [↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp only [show (1#32 == BitVec.zero 32) = false by decide, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Index 307 to `nextelement`'s entry**: `esi = m`, `edx = -1`, `rdi = r13` (the target
cell), `call nextelement` (return address `addrOf 311`). -/
theorem oseg_i2 (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 311 + 12825 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.r13 ∧
      t.data.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 311) (E.a - BitVec.ofNat 64 8) ⋆
        ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))
      ⟨s, chunk019.toExecutable.addrOf 307⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  rw [obody_call E 0 0 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := by
    rw [show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero, Owned.zero, emp_sep, emp_sep] at hm0
    exact fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hMl := hS.Mlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .m
  have hR : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := fp_conv (by ac_rfl) hm1
  obtain ⟨bs, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a308]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 8 := by
      simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .m)
      (bssOf S n st nsp (chainHead chain) fr1 .m))))) = _
    rw [show bssOf S n st nsp (chainHead chain) fr1 .m = (S.M : Int) from rfl,
      show nautyR.width .m = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]
    exact rcx_n32' (by omega)
  · rfl

end I

end Track4.Search.Othernode
