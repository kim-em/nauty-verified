import Track4.Sp.Fn.T3NvReadE.Frame

/-!
# `t3s_nv_read_e`: the two `PARSE`s as wholes (any layout)

`ne_parse1` (from 5): whitespace at `p`, `i - 1 ∈ [1, 6]` digits of value `V` and a non-digit at
`p + i`, then `rcx = p + i`, `eax = V` at `L40ec74` (73); otherwise `.Lre_old` (160).
`ne_parse2` (from 83): the same into `esi`, to `L40ed6c` (151), keeping `rax`; otherwise
`.Lre_done` (156) with `rcx` and `rax` unchanged.
-/

namespace Track3.SpNvReadE

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sp.IO Track4.Sp.Fn
open Track3.SpNvRead (Hid Acc acc_next acc_one)

theorem pow10_step {k : Nat} (hk : 2 ≤ k) : 10 ^ k = 10 * 10 ^ (k - 1) := by
  rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega

theorem pow10_le {k : Nat} (hk : k ≤ 7) : 10 ^ (k - 1) ≤ 10 ^ 6 :=
  Nat.pow_le_pow_right (by omega) (by omega)


theorem dig_ex1 {k n e : Nat} (h : DigIx k n e) (hn : n < 54) :
    ExIx k e 73 ∧ (n + 4 = 22 ∨ n + 4 = 28 ∨ n + 4 = 34 ∨ n + 4 = 40 ∨ n + 4 = 46 ∨ n + 4 = 52) ∧
      2 ≤ k ∧ k ≤ 7 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals first
    | omega
    | exact ⟨by unfold ExIx; decide, by decide, by decide, by decide⟩

theorem dig_ex2 {k n e : Nat} (h : DigIx k n e) (hn : 96 ≤ n) :
    ExIx k e 151 ∧ (n + 4 = 100 ∨ n + 4 = 106 ∨ n + 4 = 112 ∨ n + 4 = 118 ∨ n + 4 = 124 ∨
      n + 4 = 130) ∧ 2 ≤ k ∧ k ≤ 7 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals first
    | omega
    | exact ⟨by unfold ExIx; decide, by decide, by decide, by decide⟩

section
variable [WellFormedLayout neProg]
variable {G : Mem 64 → Prop} {q len eof p : Nat} {buf : List UInt8}

set_option maxHeartbeats 4000000 in
/-- Digit `k ≤ 6` of the first `PARSE`: the exit, or on to digit `k + 1` at `n + 6`. -/
theorem ne_stage1 (s0 : MachineData) (hm : s0.dmem =⋆ IMem G q len eof buf)
    (hbl : buf.length = bufCap) (hlc : len ≤ bufCap) (h8 : p + 8 ≤ len) (hsp : IsSpace buf[p]!)
    (Q : MachineState → Prop) (k n e : Nat) (hk : DigIx k n e) (hk6 : k ≤ 6) (hn : n < 54)
    (V : Nat) (hacc : Acc buf p (k - 1) V) (hV : V < 10 ^ (k - 1)) (s : MachineData)
    (hks : Keep s0 s) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 V)
    (KX : Hid <| ∀ s' i V, Keep s0 s' → 2 ≤ i → i ≤ 7 → Acc buf p (i - 1) V →
      ¬ IsDigit buf[p + i]! → V < 10 ^ 6 → s'.regs.rcx.toBitVec = BitVec.ofNat 64 (p + i) →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 V →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 73⟩)
    (K : Hid <| ∀ s' V', Keep s0 s' → s'.regs.rcx.toBitVec = BitVec.ofNat 64 p →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 V' → Acc buf p k V' → V' < 10 ^ k →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf (n + 6)⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf n⟩ := by
  obtain ⟨hx, hn4, hk7⟩ := dig_ex1 hk hn
  have hmd : s.dmem =⋆ IMem G q len eof buf := hks.dmem ▸ hm
  have hbc : bufCap = 65536 := rfl
  refine ne_dig k n e hk s hmd hbl hlc hrcx h8 _
    ⟨fun s1 hk1 hrcx1 hrax1 _ hnd => ?_⟩ ⟨fun s1 hk1 hrcx1 hrax1 _ hd hrdx => ?_⟩
  · refine ne_exit k e 73 hx s1 p (by omega) (by rw [hrcx1]; exact hrcx) _
      ⟨fun s2 hk2 hrax2 _ hrcx2 => ?_⟩
    exact KX.out s2 k V (hks.trans (hk1.trans hk2)) hk7.1 hk7.2 hacc hnd
      (by have := pow10_le hk7.2; omega) hrcx2 (by rw [hrax2, hrax1]; exact hrax)
  · have hdl : buf[p + k]!.toNat - 48 ≤ 9 := by unfold IsDigit at hd; omega
    have hV5 : V < 10 ^ 5 := by
      have := Nat.pow_le_pow_right (show 0 < 10 by omega) (show k - 1 ≤ 5 by omega); omega
    refine ne_lea1 (n + 4) hn4 s1 V _ (by omega) (by rw [hrax1]; exact hrax) hrdx _
      ⟨fun s2 hk2 hrcx2 _ hrax2 => ?_⟩
    rw [show n + 4 + 2 = n + 6 by omega]
    have e1 : k - 1 + 1 = k := by omega
    have hbl' : p + (k - 1 + 1) < buf.length := by rw [hbl]; omega
    have ha := acc_next (j := k - 1) hacc hbl' (by rw [e1]; exact hd)
    rw [e1] at ha
    refine K.out s2 _ (hks.trans (hk1.trans hk2)) (by rw [hrcx2, hrcx1]; exact hrcx) hrax2 ha ?_
    rw [pow10_step hk7.1]; omega

set_option maxHeartbeats 4000000 in
/-- Digit `k ≤ 6` of the second `PARSE` (into `esi`, `rax` kept). -/
theorem ne_stage2 (s0 : MachineData) (hm : s0.dmem =⋆ IMem G q len eof buf)
    (hbl : buf.length = bufCap) (hlc : len ≤ bufCap) (h8 : p + 8 ≤ len) (hsp : IsSpace buf[p]!)
    (Q : MachineState → Prop) (k n e : Nat) (hk : DigIx k n e) (hk6 : k ≤ 6) (hn : 96 ≤ n)
    (V : Nat) (hacc : Acc buf p (k - 1) V) (hV : V < 10 ^ (k - 1)) (s : MachineData)
    (hks : Keep s0 s) (hrax0 : s.regs.rax = s0.regs.rax)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 V)
    (KX : Hid <| ∀ s' i V, Keep s0 s' → s'.regs.rax = s0.regs.rax → 2 ≤ i → i ≤ 7 →
      Acc buf p (i - 1) V → ¬ IsDigit buf[p + i]! → V < 10 ^ 6 →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 (p + i) → s'.regs.rsi.toBitVec = BitVec.ofNat 64 V →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf 151⟩)
    (K : Hid <| ∀ s' V', Keep s0 s' → s'.regs.rax = s0.regs.rax →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 p →
      s'.regs.rsi.toBitVec = BitVec.ofNat 64 V' → Acc buf p k V' → V' < 10 ^ k →
      Eventually (step1 neProg.toExecutable) Q ⟨s', neProg.toExecutable.addrOf (n + 6)⟩) :
    Eventually (step1 neProg.toExecutable) Q ⟨s, neProg.toExecutable.addrOf n⟩ := by
  obtain ⟨hx, hn4, hk7⟩ := dig_ex2 hk hn
  have hmd : s.dmem =⋆ IMem G q len eof buf := hks.dmem ▸ hm
  have hbc : bufCap = 65536 := rfl
  refine ne_dig k n e hk s hmd hbl hlc hrcx h8 _
    ⟨fun s1 hk1 hrcx1 hrax1 hrsi1 hnd => ?_⟩ ⟨fun s1 hk1 hrcx1 hrax1 hrsi1 hd hrdx => ?_⟩
  · refine ne_exit k e 151 hx s1 p (by omega) (by rw [hrcx1]; exact hrcx) _
      ⟨fun s2 hk2 hrax2 hrsi2 hrcx2 => ?_⟩
    exact KX.out s2 k V (hks.trans (hk1.trans hk2)) (by rw [hrax2, hrax1, hrax0]) hk7.1 hk7.2
      hacc hnd (by have := pow10_le hk7.2; omega) hrcx2 (by rw [hrsi2, hrsi1]; exact hrsi)
  · have hdl : buf[p + k]!.toNat - 48 ≤ 9 := by unfold IsDigit at hd; omega
    have hV5 : V < 10 ^ 5 := by
      have := Nat.pow_le_pow_right (show 0 < 10 by omega) (show k - 1 ≤ 5 by omega); omega
    refine ne_lea2 (n + 4) hn4 s1 V _ (by omega) (by rw [hrsi1]; exact hrsi) hrdx _
      ⟨fun s2 hk2 hrcx2 hrax2 hrsi2 => ?_⟩
    rw [show n + 4 + 2 = n + 6 by omega]
    have e1 : k - 1 + 1 = k := by omega
    have hbl' : p + (k - 1 + 1) < buf.length := by rw [hbl]; omega
    have ha := acc_next (j := k - 1) hacc hbl' (by rw [e1]; exact hd)
    rw [e1] at ha
    refine K.out s2 _ (hks.trans (hk1.trans hk2)) (by rw [hrax2, hrax1, hrax0])
      (by rw [hrcx2, hrcx1]; exact hrcx) hrsi2 ha ?_
    rw [pow10_step hk7.1]; omega

end
end Track3.SpNvReadE
