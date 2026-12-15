import Track4.Sp.Fn.T3Sortints.Eb

/-!
# `t3s_sortints`: the word loop's tail and the exit (70..75) (any layout)

* `wn_step` (70..75): `addq $64, %rsi; addq $1, %rdx; cmpq %r8, %rdx; jb .Lsi_w; ret`, to
  `SX (d + 1)` at 56, or `Done`.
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

theorem rsi64 {x : BitVec 64} {n : Nat} (h : x + 1#64 = BitVec.ofNat 64 n) :
    64#64 + x + 1#64 = BitVec.ofNat 64 (n + 64) := by
  rw [BitVec.ofNat_add, ← h]; ac_rfl

set_option maxHeartbeats 4000000 in
theorem wn_step (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (hF : Final P base W B) (d i : Nat) (Bv xv : Nat → Int) (s : MachineData)
    (hs : SX P base W B d i Bv xv s) (hi : i = (offs B (64 * (d + 1))).length)
    (Q : MachineState → Prop)
    (K1 : Hid <| d + 1 < W → ∀ s', SX P base W B (d + 1) i Bv xv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 56⟩)
    (K2 : Hid <| ∀ st, Done P st → Q st) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 70⟩ := by
  obtain ⟨hfx, hm, hwords, hwr, hrax, hrdx, hr11, hr8, hrsi, hdw⟩ := hs
  have hd64 : d + 1 < 2 ^ 64 := by have := hW.w64; omega
  sym =>
  kstep 0
  kstep 1
  tactic =>
  rename_i vs st0
  have hvs : vs + 1#64 = BitVec.ofNat 64 (base + 64 * (d + 1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [show base + 64 * (d + 1) = base + 64 * d + 64 by omega]
    exact rsi64 hrsi
  clear_value vs st0
  sym =>
  kstep 1
  tactic =>
  rename_i vd st1
  have hvd : vd = BitVec.ofNat 64 (d + 1) := by
    simp (config := { zetaDelta := true }) only [hrdx, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact inc64 d
  clear_value vd st1
  subst hvd
  sym =>
  kstep 1
  tactic =>
  rename_i v4 st4
  have hcf4 : st4.cf = decide (d + 1 < W) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8, cf_sub64, BitVec.toNat_ofNat]
    simp only [decide_eq_decide]; have := hW.w64; omega
  clear_value st4 v4
  sym =>
  kstep 1
  tactic =>
  by_cases hlt : d + 1 < W
  · simp only [hcf4, hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K1.out hlt _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hm, hwords, hwr, hrax, rfl, hr11, hr8, hvs, hlt⟩
  · simp only [hcf4, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hdW : d + 1 = W := by omega
    have hlen : (outL base W B).length = P.len := by
      rw [List.length_map, offs_length (xs P) base W B hF.nd (fun v hv => ?_) hF.rep]
      · simp [xs]
      · simp only [xs, List.mem_map, List.mem_range] at hv
        obtain ⟨q, hq, rfl⟩ := hv; exact hW.inw q hq
    have hiL : i = P.len := by
      rw [hi, hdW, ← hlen, List.length_map]
    subst hiL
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
    refine .done _ (K2.out _ ⟨?_, splice P.X P.start (outL base W B), splice_size _ _ _,
      final_extract P hB hF hW, fun q hq => splice_out _ _ _ q (by rw [hlen]; exact hq), ?_, hfx.df,
      ⟨hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14, hfx.r15⟩, ret_of_body hm'⟩)
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]

end
end Track3.SpSortints
