import Track4.Sp.Fn.T3Sortints.Win

/-!
# `t3s_sortints`: the zero loop (32..37) (any layout)

* `z_step` (32..36, and 37 on exit): `movq $0, -512(%rsp,%rcx,8); addq $1, %rcx; cmpq %r10, %rcx;
  jb .Lsi_z`, then `xorl %r11d, %r11d`; to `SZ (c + 1)` at 32 or `SS base W 0 0` at 38.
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

theorem w_addr (r : BitVec 64) (c : Nat) :
    r + BitVec.ofNat 64 c * BitVec.ofInt 64 ((8 : Nat) : Int) + BitVec.ofInt 64 (Int64.toInt (-512)) =
      cellAddr 8 (r - 512#64) c := by
  rw [m512, BitVec.ofInt_natCast]
  have h8 : BitVec.ofNat 64 c * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * c) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]
    rw [Nat.mul_comm]
  rw [h8]; simp only [cellAddr]; bv_omega

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem z_step (P : Par) (hB : Base P) (base W c : Nat) (hW : Win P base W) (Bv : Nat → Int)
    (s : MachineData) (hs : SZ P base W c Bv s) (Q : MachineState → Prop)
    (K1 : Hid <| c + 1 < W → ∀ s', SZ P base W (c + 1) (Track4.upd Bv c 0) s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 32⟩)
    (K2 : Hid <| ∀ Bv' s', SS P base W (fun _ => 0#64) 0 Bv' s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 38⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 32⟩ := by
  obtain ⟨hfx, hrsi, hm, hzero, hr8, hrcx, hrax, hr10, hcw⟩ := hs
  have hc64 : c < 64 := by have := hW.w64; omega
  obtain ⟨F0, h0⟩ := ld_w hm hc64
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hfx.rsp, hrcx, w_addr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P (Track4.upd Bv c 0) (arrInt P.X) := by
    rw [← hdm, BitVec.toInt_zero]
    refine store_eq' (st_w hm hc64 _) ?_
    kaddr
    rw [hfx.rsp, hrcx, w_addr]
  clear hdm
  sym =>
  kstep 1
  tactic =>
  rename_i vc st3
  have hvc : vc = BitVec.ofNat 64 (c + 1) := by
    simp (config := { zetaDelta := true }) only [hrcx, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact inc64 c
  clear_value vc st3
  subst hvc
  sym =>
  kstep 1
  tactic =>
  rename_i v4 st4
  have hcf4 : st4.cf = decide (c + 1 < W) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr10, cf_sub64, BitVec.toNat_ofNat]
    simp only [decide_eq_decide]; have := hW.w64; omega
  clear_value st4 v4
  sym =>
  kstep 1
  tactic =>
  by_cases hlt : c + 1 < W
  · simp only [hcf4, hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K1.out hlt _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hrsi, hm1, fun j hj => by
        simp only [Track4.upd]; split
        · rfl
        · exact hzero j (by omega), hr8, rfl, hrax, hr10, hlt⟩
  · simp only [hcf4, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    kstep 1
    tactic =>
    refine K2.out _ _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hrsi, hm1, fun j hj => ?_, rep_nil base W, List.nodup_nil, hr8, ?_, hrax, hr10,
      by have := hW.l3; omega⟩
    · simp only [Track4.upd]; split
      · rfl
      · rw [hzero j (by omega)]; rfl
    · simp (config := { zetaDelta := true })

end
end Track3.SpSortints
