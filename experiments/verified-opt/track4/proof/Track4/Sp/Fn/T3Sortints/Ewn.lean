import Track4.Sp.Fn.T3Sortints.Eb

/-!
# `t3s_sortints`: the word loop's tail and the exit (68..71) (any layout)

* `wn_step` (68..71): `subq $1, %rdx; jnz .Lsi_w; ret`, to `SX (d - 1)` at 52, or `Done`.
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

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem wn_step (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (hF : Final P base W B) (d i : Nat) (Bv xv : Nat → Int) (s : MachineData)
    (hs : SX P base W B d i Bv xv s) (hi : i = (offs B (64 * (d - 1))).length)
    (Q : MachineState → Prop)
    (K1 : Hid <| 1 < d → ∀ s', SX P base W B (d - 1) i Bv xv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 52⟩)
    (K2 : Hid <| ∀ st, Done P st → Q st) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 68⟩ := by
  obtain ⟨hfx, hm, hwords, hwr, hrax, hrdx, hr11, hd1, hdw⟩ := hs
  have hd64 : d < 2 ^ 64 := by have := hW.w64; omega
  sym =>
  kstep 0
  kstep 1
  tactic =>
  rename_i vd st1
  have hvd : vd = BitVec.ofNat 64 (d - 1) := by
    simp (config := { zetaDelta := true }) only [hrdx, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hd64, Nat.mod_eq_of_lt (show d - 1 < 2 ^ 64 by omega),
      show 2 ^ 64 - 1 % 2 ^ 64 + d = (d - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show d - 1 < 2 ^ 64 by omega)]
  have hzf : st1.zf = decide (d = 1) := by
    simp (config := { zetaDelta := true }) only [hrdx, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, zf_sub64, decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt hd64] at this; omega
    · intro h; rw [h]
  clear_value vd st1
  subst hvd
  sym =>
  kstep 1
  tactic =>
  by_cases h1 : d = 1
  · simp only [hzf, h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    subst h1
    have hi0 : i = 0 := by rw [hi]; rfl
    subst hi0
    have hm' := hm
    rw [← final_arr P hB hF hW hwr] at hm'
    have he := entry_of_body hm'
    have hrsp : s.regs.rsp.toBitVec = P.r := by rw [hfx.rsp]
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine Track4.sep_at_eq he ?_
      kaddr
      rw [hrsp]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    have hlen : (outL base W B).length = P.len := by
      rw [List.length_map, offs_length (xs P) base W B hF.nd (fun v hv => ?_) hF.rep]
      · simp [xs]
      · simp only [xs, List.mem_map, List.mem_range] at hv
        obtain ⟨q, hq, rfl⟩ := hv; exact hW.inw q hq
    refine .done _ (K2.out _ ⟨?_, splice P.X P.start (outL base W B), splice_size _ _ _,
      final_extract P hB hF hW, fun q hq => splice_out _ _ _ q (by rw [hlen]; exact hq), ?_, hfx.df,
      ⟨hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14, hfx.r15⟩, ret_of_body hm'⟩)
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
  · simp only [hzf, h1, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K1.out (by omega) _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hm, hwords, hwr, hrax, rfl, hr11, by omega, by omega⟩

end
end Track3.SpSortints
