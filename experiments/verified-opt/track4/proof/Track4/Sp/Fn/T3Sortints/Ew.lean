import Track4.Sp.Fn.T3Sortints.Zs
import Track4.Sp.Fn.T3Sortints.ExtPure

/-!
# `t3s_sortints`: the word loop's head (56..59) (any layout)

* `w_load` (56..59): `movq -512(%rsp,%rdx,8), %r9; testq %r9, %r9; je .Lsi_wn`, to `SX` at 70
  (an empty word) or `SB` with `c = 0`, `word = B d` at 60.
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

theorem m512 : BitVec.ofInt 64 (Int64.toInt (-512)) = 0#64 - 512#64 := by decide

theorem w_addr (r : BitVec 64) (d : Nat) (hd : d < 64) :
    r + BitVec.ofNat 64 d * BitVec.ofInt 64 ((8 : Nat) : Int) + BitVec.ofInt 64 (Int64.toInt (-512)) =
      cellAddr 8 (r - 512#64) d := by
  rw [m512, BitVec.ofInt_natCast]
  have h8 : BitVec.ofNat 64 d * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * d) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [h8]; simp only [cellAddr]; bv_omega

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem w_load (P : Par) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (d i : Nat) (Bv xv : Nat → Int) (s : MachineData) (hs : SX P base W B d i Bv xv s)
    (hi : i = (offs B (64 * d)).length) (Q : MachineState → Prop)
    (K0 : Hid <| B d = 0#64 → ∀ s', SX P base W B d i Bv xv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 70⟩)
    (K1 : Hid <| B d ≠ 0#64 → ∀ s', SB P base W B d i 0 (B d) Bv xv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 60⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 56⟩ := by
  obtain ⟨hfx, hm, hwords, hwr, hrax, hrdx, hr11, hr8, hrsi, hdw⟩ := hs
  have hd64 : d < 64 := by have := hW.w64; omega
  obtain ⟨F0, h0⟩ := ld_w hm hd64
  have hBw : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Bv d))) = B d := by
    rw [hwords _ hdw]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hfx.rsp, hrdx, w_addr _ _ hd64]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [hBw]
  sym =>
  kstep 1
  tactic =>
  rename_i vt aft
  have hvt : vt = B d := by simp (config := { zetaDelta := true })
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  by_cases hz : B d = 0#64
  · have hzf : (B d == BitVec.zero 64) = true := by rw [hz]; rfl
    simp only [hzf, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K0.out hz _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hm, hwords, hwr, hrax, hrdx, hr11, hr8, hrsi, hdw⟩
  · have hzf : (B d == BitVec.zero 64) = false := by simpa [BitVec.zero] using hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K1.out hz _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hm, hwords, hwr, hrax, hrdx, hr11, hr8, hrsi, rfl, hdw, Nat.zero_le _,
      fun r _ => by simp, by rw [hi, Nat.add_zero]⟩

end
end Track3.SpSortints
