import Track4.Sp.Fn.T3Sortints.Zs
import Track4.Sp.Fn.T3Sortints.ExtPure

/-!
# `t3s_sortints`: the word loop's head (52..58) (any layout)

* `w_load` (52..58): `movq -520(%rsp,%rdx,8), %r9; testq %r9, %r9; jz .Lsi_wn;
  leaq -1(%rdx), %rsi; shlq $6, %rsi; addq %rax, %rsi`, to `SX` at 68 (an empty word) or `SB`
  with `c = 64`, `word = B (d - 1)` at 59.
-/

namespace Track3.SpSortints

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr arrInt)
open Track4.SparseDispatch (sortD)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
open Track4.Fn (ofNat32_toNat ofNat_toNat_u64 ofInt_toInt_mul ofInt_zero64 ofNat_toNat_bv ofInt_disp_zero)

theorem m520 : BitVec.ofInt 64 (Int64.toInt (-520)) = 0#64 - 520#64 := by decide

theorem w_addr' (r : BitVec 64) (d : Nat) (hd : 1 ≤ d) (hd' : d ≤ 64) :
    r + BitVec.ofNat 64 d * BitVec.ofInt 64 ((8 : Nat) : Int) + BitVec.ofInt 64 (Int64.toInt (-520)) =
      cellAddr 8 (r - 512#64) (d - 1) := by
  rw [m520, BitVec.ofInt_natCast]
  have h8 : BitVec.ofNat 64 d * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * (d - 1)) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [h8]; simp only [cellAddr]; bv_omega

theorem dec64 {d : Nat} (hd : 1 ≤ d) :
    BitVec.ofNat 64 d + BitVec.ofInt 64 (Int64.toInt (-1)) = BitVec.ofNat 64 (d - 1) := by
  rw [show BitVec.ofInt 64 (Int64.toInt (-1)) = 0#64 - 1#64 by decide]
  bv_omega

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem w_load (P : Par) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (d i : Nat) (Bv xv : Nat → Int) (s : MachineData) (hs : SX P base W B d i Bv xv s)
    (hi : i = (offs B (64 * d)).length) (Q : MachineState → Prop)
    (K0 : Hid <| B (d - 1) = 0#64 → ∀ s', SX P base W B d i Bv xv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 68⟩)
    (K1 : Hid <| B (d - 1) ≠ 0#64 → ∀ s', SB P base W B d i 64 (B (d - 1)) Bv xv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 59⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 52⟩ := by
  obtain ⟨hfx, hm, hwords, hwr, hrax, hrdx, hr11, hd1, hdw⟩ := hs
  have hd64 : d - 1 < 64 := by have := hW.w64; omega
  obtain ⟨F0, h0⟩ := ld_w hm hd64
  have hBw : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Bv (d - 1)))) = B (d - 1) := by
    rw [hwords _ (by omega)]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hfx.rsp, hrdx, w_addr' _ _ hd1 (by have := hW.w64; omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [hBw]
  sym =>
  kstep 1
  tactic =>
  rename_i vt aft
  have hvt : vt = B (d - 1) := by simp (config := { zetaDelta := true })
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  by_cases hz : B (d - 1) = 0#64
  · have hzf : (B (d - 1) == BitVec.zero 64) = true := by rw [hz]; rfl
    simp only [hzf, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K0.out hz _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hm, hwords, hwr, hrax, hrdx, hr11, hd1, hdw⟩
  · have hzf : (B (d - 1) == BitVec.zero 64) = false := by simpa [BitVec.zero] using hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    kstep 1
    tactic =>
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
      ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, hrdx,
      dec64 hd1]
    sym =>
    kstep 1
    tactic =>
    rename_i cnt
    have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
    clear_value cnt; subst hcnt
    simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simp only [show (6 : Nat) < 64 from by decide, show ((6 : Nat) == 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hsl : BitVec.ofNat 64 (d - 1) <<< 6 = BitVec.ofNat 64 (64 * (d - 1)) := by
      apply BitVec.eq_of_toNat_eq
      have := hW.w64
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (show d - 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 64 * (d - 1) < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show (d - 1) * 2 ^ 6 < 2 ^ 64 by omega)]
      omega
    simp only [hsl]
    sym =>
    kstep 1
    tactic =>
    rename_i vs st5
    have hvs : vs = BitVec.ofNat 64 (base + 64 * (d - 1)) := by
      simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [BitVec.ofNat_add, BitVec.add_comm]
    clear_value vs st5
    subst hvs
    exact K1.out hz _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hm, hwords, hwr, hrax, hrdx, hr11, rfl, rfl, hd1, hdw, Nat.le_refl _,
      fun r hr => by simp [hr], by rw [hi]; congr 2; omega⟩

end
end Track3.SpSortints
