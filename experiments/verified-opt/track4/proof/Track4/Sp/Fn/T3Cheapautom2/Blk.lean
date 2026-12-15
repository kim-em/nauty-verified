import Track4.Sp.Fn.T3Cheapautom2.Lanes
import Track4.Fn.KStep

/-!
# `t3s_cheapautom2`: the 8-lane block (15..26)

`blk_spec`: at 15 with `rax = i`, `i + 8 ≤ n` and `xmm0` four copies of `level + 1`, the block
either goes to `.Lc2_sing` (31) or reaches 27 knowing `ptn[i + k] ≤ level` for `k < 8`; both with
the loop's registers kept (`Keep`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track3.SpCheapautom2
open Track3.SpCheapautom (Hk)
open Track4 (CellsAt cellAddr)
open Track4.Sp Track4.Sp.Fn Track4.Sp.Fn.Cheap
open Track4.Sp.Fn.Distvals (quadB quadB_length)

/-- The registers the loop keeps across the block. -/
structure Keep (s s' : MachineData) : Prop where
  rax : s'.regs.rax = s.regs.rax
  rcx : s'.regs.rcx = s.regs.rcx
  rsi : s'.regs.rsi = s.regs.rsi
  rdi : s'.regs.rdi = s.regs.rdi
  r8 : s'.regs.r8 = s.regs.r8
  r9 : s'.regs.r9 = s.regs.r9
  r10 : s'.regs.r10 = s.regs.r10
  zmm0 : s'.zmms.zmm0 = s.zmms.zmm0

/-- Four copies of `level + 1`. -/
def splatL (level : Nat) : BitVec 128 :=
  BitVec.ofNat 32 (level + 1) ++ (BitVec.ofNat 32 (level + 1) ++
    (BitVec.ofNat 32 (level + 1) ++ BitVec.ofNat 32 (level + 1)))

theorem cellAddr_16 (p : BitVec 64) (i : Nat) : cellAddr 4 p i + 16#64 = cellAddr 4 p (i + 4) := by
  simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem mapLanes128 (f : BitVec 128 → BitVec 128) (x : BitVec 128) : BitVec.mapLanes 128 f x = f x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.mapLanes, BitVec.ofLanes, BitVec.lane, hj]

/-- The block's mask, lane by lane. -/
theorem mask_le (ptn : Array Nat) (level i : Nat) (hlev : level < 2 ^ 31)
    (h : ∀ k < 8, ptn[i + k]! < 2 ^ 31)
    (hz : BitVec.packedBinOp 32 (fun x y => if (x == y) = true then 4294967295#32 else 0)
        (BitVec.packedBinOp 32 (fun x y => if y.slt x = true then y else x)
          (BitVec.ofInt 128 (Int.ofBytes (quadB (arrInt ptn) i))) (splatL level)) (splatL level) |||
      BitVec.packedBinOp 32 (fun x y => if (x == y) = true then 4294967295#32 else 0)
        (BitVec.packedBinOp 32 (fun x y => if y.slt x = true then y else x)
          (BitVec.ofInt 128 (Int.ofBytes (quadB (arrInt ptn) (i + 4)))) (splatL level)) (splatL level) =
        0#128) :
    ∀ k < 8, ptn[i + k]! ≤ level := by
  intro k hk
  have h1 : ∀ k < 4, ptn[i + k]! < 2 ^ 31 := fun k hk => h k (by omega)
  have h2 : ∀ k < 4, ptn[i + 4 + k]! < 2 ^ 31 := fun k hk => by
    rw [Nat.add_assoc]; exact h (4 + k) (by omega)
  simp only [splatL] at hz
  by_cases hk4 : k < 4
  · have := congrArg (BitVec.lane 32 k) hz
    simp only [lane_or, lane_zero, lane_packed _ _ _ _ hk4, lane_splat _ _ hk4,
      lane_quad ptn i h1 k hk4] at this
    have e := (BitVec.or_eq_zero_iff.mp this).1
    exact lane_test _ level (h k hk) hlev (by simpa using e)
  · have hk' : k - 4 < 4 := by omega
    have := congrArg (BitVec.lane 32 (k - 4)) hz
    simp only [lane_or, lane_zero, lane_packed _ _ _ _ hk', lane_splat _ _ hk',
      lane_quad ptn (i + 4) h2 (k - 4) hk', show i + 4 + (k - 4) = i + k by omega] at this
    have e := (BitVec.or_eq_zero_iff.mp this).2
    exact lane_test _ level (h k hk) hlev (by simpa using e)

theorem rl128 (z : ZmmValue) (X : BitVec 128) : (BitVec.replaceLow (w := 512) z X).setWidth 128 = X :=
  Track4.Fn.setWidth_replaceLow _ _ (by decide)

theorem rl64 (z : ZmmValue) (X : BitVec 128) :
    (BitVec.replaceLow (w := 512) z X).setWidth 64 = X.setWidth 64 := by
  rw [← BitVec.setWidth_setWidth_of_le (BitVec.replaceLow (w := 512) z X) (show 64 ≤ 128 by omega)]
  exact congrArg (BitVec.setWidth 64) (rl128 z X)

theorem rl128' (z : BitVec 512) (X : BitVec 128) : (BitVec.replaceLow z X).setWidth 128 = X :=
  Track4.Fn.setWidth_replaceLow _ _ (by decide)

theorem rl64' (z : BitVec 512) (X : BitVec 128) :
    (BitVec.replaceLow z X).setWidth 64 = X.setWidth 64 := rl64 z X

theorem sw64_128 (x : BitVec 128) : (x.setWidth 128).setWidth 64 = x.setWidth 64 := by
  rw [BitVec.setWidth_eq]

theorem zt (z : ZmmValue) : BitVec.ofNat 128 (BitVec.toNat (w := 512) z) = z.setWidth 128 :=
  BitVec.ofNat_toNat _ _

variable [WellFormedLayout ca2Prog]
variable {t : MachineData} {ra : Int64}

set_option maxHeartbeats 2000000 in
theorem blk_spec {ptn : Array Nat} {level n : Nat} {p : BitVec 64} {R0 : Mem 64 → Prop}
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (CellsAt 4 p (arrInt ptn) n ⋆ R0)))
    (hsm : ∀ x < n, ptn[x]! < 2^31) (hn : n < 2^30) (hlev : level < 2^31)
    (i : Nat) (hi8 : i + 8 ≤ n) (s : MachineData) (hf : Frame t s)
    (hrdi : s.regs.rdi.toBitVec = p) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hx0 : s.zmms.zmm0.setWidth 128 = splatL level) (Q : MachineState → Prop)
    (k1 : Hk (∀ s', Frame t s' → Keep s s' →
      Eventually (step1 ca2Prog.toExecutable) Q ⟨s', ca2Prog.toExecutable.addrOf 31⟩))
    (k2 : Hk (∀ s', Frame t s' → Keep s s' → (∀ k < 8, ptn[i + k]! ≤ level) →
      Eventually (step1 ca2Prog.toExecutable) Q ⟨s', ca2Prog.toExecutable.addrOf 27⟩)) :
    Eventually (step1 ca2Prog.toExecutable) Q ⟨s, ca2Prog.toExecutable.addrOf 15⟩ := by
  obtain ⟨F1, hF1⟩ := quad_load₃ hmem (i := i) (by omega)
  obtain ⟨F2, hF2⟩ := quad_load₃ hmem (i := i + 4) (by omega)
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size]
    rw [hrdi, hrax, addr_4 _ i (by omega), hdmem]
    exact hF1
  case h_len => exact quadB_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size]
    rw [hrdi, hrax, addr_4 _ i (by omega), cellAddr_16, hdmem]
    exact hF2
  case h_len => exact quadB_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym => kstep 10; tactic =>
  rename_i cnt vz _
  have hz : vz = 0#64 → ∀ k < 8, ptn[i + k]! ≤ level := by
    intro h
    apply mask_le ptn level i hlev (fun k hk => hsm _ (by omega))
    apply zero_of_halves
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, zt, rl128, rl64, rl128', rl64', mapLanes128, hx0, show 8 < 16 from by decide, ↓reduceIte,
      BitVec.setWidth_setWidth_of_le, Nat.le_refl] at h
    exact h
  clear_value cnt vz
  obtain ⟨k1⟩ := k1
  obtain ⟨k2⟩ := k2
  by_cases hv : vz = 0#64
  · simp only [hv, show (!(0#64 == BitVec.zero 64)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine k2 _ ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (hz hv)
    simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · have hv' : (!(vz == BitVec.zero 64)) = true := by
      simpa [BitVec.zero] using hv
    simp only [hv', ↓reduceIte]
    sym => kstep 0; tactic =>
    refine k1 _ ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]

end Track3.SpCheapautom2
