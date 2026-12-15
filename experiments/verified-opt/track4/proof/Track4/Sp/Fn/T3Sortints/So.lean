import Track4.Sp.Fn.T3Sortints.Ss

/-!
# `t3s_sortints`: the set loop's update (48..55) (any layout)

* `s_or` (48..55): `orq %r9, (%rcx); addq $1, %r11; cmpq %r8, %r11; jb .Lsi_s;
  movq %r10, %r8; xorl %r11d, %r11d; xorl %edx, %edx; leaq -1(%rax), %rsi`, to `SS (i + 1)` at 38,
  or the extraction's `SX 0 0` at 56.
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

/-- The set loop's new bitmap after the value `v` (word `w`, bit `r` of `v - base`). -/
abbrev setB (B : Nat → BitVec 64) (base v : Nat) : Nat → BitVec 64 :=
  updW B ((v - base) / 64) (B ((v - base) / 64) ||| (1#64 <<< ((v - base) % 64)))

/-- The bitmap words after the `or`. -/
abbrev setBv (Bv : Nat → Int) (B : Nat → BitVec 64) (base v : Nat) : Nat → Int :=
  Track4.upd Bv ((v - base) / 64) (B ((v - base) / 64) ||| (1#64 <<< ((v - base) % 64))).toInt

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem s_or (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (i : Nat) (Bv : Nat → Int) (s : MachineData) (hs : ST P base W B i Bv s)
    (hbit : (B ((x P i - base) / 64)).getLsbD ((x P i - base) % 64) = false)
    (Q : MachineState → Prop)
    (K1 : Hid <| i + 1 < P.len → ∀ s', SS P base W (setB B base (x P i)) (i + 1)
      (setBv Bv B base (x P i)) s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 38⟩)
    (K2 : Hid <| P.len ≤ i + 1 → Final P base W (setB B base (x P i)) → ∀ s',
      SX P base W (setB B base (x P i)) 0 0 (setBv Bv B base (x P i)) (arrInt P.X) s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 56⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 48⟩ := by
  obtain ⟨⟨⟨hfx, hrsi, hm, hwords, hrep, hnd, hr8, hr11, hrax, hr10, hil⟩, hrdx, hr9⟩, hrcx⟩ := hs
  have hwin := hW.inw i hil
  have hwW : (x P i - base) / 64 < W := by
    have := Nat.div_add_mod (x P i - base) 64; omega
  have hw64 : (x P i - base) / 64 < 64 := by have := hW.w64; omega
  have hr64 : (x P i - base) % 64 < 64 := Nat.mod_lt _ (by omega)
  obtain ⟨F0, h0⟩ := ld_w hm hw64
  have hBw : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Bv ((x P i - base) / 64)))) =
      B ((x P i - base) / 64) := by
    rw [hwords _ hwW]; exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hrcx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hBw, hr9]
  generalize hnv : B ((P.X[P.start + i]! - base) / 64) ||| 1#64 <<< ((P.X[P.start + i]! - base) % 64) = nv
  intro af2
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hrcx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P (Track4.upd Bv ((x P i - base) / 64) nv.toInt) (arrInt P.X) := by
    rw [← hdm]
    refine store_eq' (st_w hm hw64 _) ?_
    kaddr
    rw [hrcx]
  clear hdm
  subst hnv
  have hst := set_step hrep hwin.1 hwin.2
  have hni : x P i ∉ (xs P).take i := fun h => by
    have := hst.1.2 h; rw [hbit] at this; exact Bool.false_ne_true this
  have hrep' : Rep base W (setB B base (x P i)) ((xs P).take (i + 1)) := by
    rw [xs_take_succ P hil]; exact hst.2
  have hnd' : ((xs P).take (i + 1)).Nodup := by
    rw [xs_take_succ P hil]; exact nodup_snoc hnd hni
  have hwords' : ∀ j, j < W → setBv Bv B base (x P i) j = (setB B base (x P i) j).toInt := by
    intro j hj
    simp only [Track4.upd, setB, setBv, updW]
    by_cases h : j = (x P i - base) / 64
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; exact hwords j hj
  sym =>
  kstep 1
  tactic =>
  rename_i vc st3
  have hvc : vc = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [hr11, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact inc64 i
  clear_value vc st3
  subst hvc
  sym =>
  kstep 1
  tactic =>
  rename_i v4 st4
  have hcf4 : st4.cf = decide (i + 1 < P.len) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8, cf_sub64, BitVec.toNat_ofNat]
    simp only [decide_eq_decide]; have := hB.hl; omega
  clear_value st4 v4
  sym =>
  kstep 1
  tactic =>
  by_cases hlt : i + 1 < P.len
  · simp only [hcf4, hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K1.out hlt _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hrsi, hm1, hwords', hrep', hnd', hr8, rfl, hrax, hr10, hlt⟩
  · simp only [hcf4, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : P.len = i + 1 := by omega
    sym =>
    kstep 0
    kstep 1
    kstep 1
    kstep 1
    kstep 1
    tactic =>
    refine K2.out (by omega) ⟨?_, ?_⟩ _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12,
      hfx.r13, hfx.r14, hfx.r15⟩, hm1, hwords', ⟨fun _ _ => rfl, fun q h => absurd h (Nat.not_lt_zero _)⟩,
      hrax, ?_, ?_, hr10, ?_, hW.w1⟩
    · rw [← xs_take_len P, hle]; exact hrep'
    · rw [← xs_take_len P, hle]; exact hnd'
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_toInt_mul, Track4.Fn.ofInt_zero64,
        Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hrax]
      rw [show BitVec.ofInt 64 (Int64.toInt (-1)) = 0#64 - 1#64 by decide, Nat.mul_zero, Nat.add_zero]
      bv_omega

end
end Track3.SpSortints
