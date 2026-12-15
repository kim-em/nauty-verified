import Track4.Fn.T3Refine.B2Layout
import Track4.Fn.T3Refine.B2Pure
import Track4.Fn.T3Refine.NcPlace

/-!
# DN-B2 (`t3_rb2`, chunk078 = `t3rb2Prog`): the two-position placement

Directive indices of `t3rb2Prog`: 70 `.Lb2_grouped`, 76 `.Lb2_place` (loop head, bottom-tested),
89 after the loop (`bucket[bmin] = pa; bucket[bmax] = pb; jmp .Ln_placed`).

Registers in the loop: `r10 = i`, `r8 = bmin`, `rdi = pa`, `r11 = pb`, `rsi = workperm`.
`b2_place_loop` runs `place2` (B2Pure.lean) with the memory's bucket unchanged; the bounds of
the two positions come from `PlaceInv` of the model's `place` state
`upd (upd B bmin pa) (bmin + 1) pb` (`place_two_eq_model`'s right-hand side).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false

/-- The model's bucket during `t3_rb2`'s placement: the scan's bucket `B` with the two
positions. -/
def b2B (B : Nat → Int) (bmin pa pb : Nat) : Nat → Int := upd (upd B bmin (pa : Int)) (bmin + 1) (pb : Int)

theorem b2B_lo (B : Nat → Int) (bmin pa pb : Nat) : b2B B bmin pa pb bmin = pa := by
  simp [b2B, upd]

theorem b2B_hi (B : Nat → Int) (bmin pa pb : Nat) : b2B B bmin pa pb (bmin + 1) = pb := by
  simp [b2B, upd]

theorem b2B_incA (B : Nat → Int) (bmin pa pb : Nat) :
    upd (b2B B bmin pa pb) bmin ((pa : Int) + 1) = b2B B bmin (pa + 1) pb := by
  funext j; simp only [b2B, upd]; by_cases h1 : j = bmin + 1 <;> by_cases h2 : j = bmin <;> simp_all <;> omega

theorem b2B_incB (B : Nat → Int) (bmin pa pb : Nat) :
    upd (b2B B bmin pa pb) (bmin + 1) ((pb : Int) + 1) = b2B B bmin pa (pb + 1) := by
  funext j; simp only [b2B, upd]; by_cases h1 : j = bmin + 1 <;> by_cases h2 : j = bmin <;> simp_all <;> omega

theorem b2_i32 {c : Nat} (h : c < 2147483648) : I32 (c : Int) :=
  ⟨Int.le_trans (by decide) (Int.natCast_nonneg _), Int.ofNat_lt.mpr h⟩

theorem b2_sxb {c : Nat} (h : c < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (c : Int)))) = BitVec.ofNat 64 c := by
  rw [nc_sx _ (b2_i32 h), BitVec.ofInt_natCast]

variable [WellFormedLayout t3rb2Prog]

/-- The state after one two-position placement. -/
def pl2S (s : St) (i p : Nat) : St := { s with workperm := upd s.workperm p (s.lab i) }

set_option maxHeartbeats 4000000 in
/-- **One round of `.Lb2_place`** (76): `workperm[c = bmin ? pa++ : pb++] = lab[i]`, `++i`,
back to 76 or on to 89. -/
theorem b2_place_step (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i cell2 bmin e c pa pb : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hnlt : P.n < 1073741824) (hi : i ≤ cell2) (hc2 : cell2 < P.n)
    (he : e ≤ 1) (hc : s.count i = (c : Int)) (hce : c = bmin + e) (hbm : bmin ≤ P.n)
    (hpa : pa < P.n) (hpb : pb < P.n) (hl : I32 (s.lab i))
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 i) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 bmin)
    (hrdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 pa) (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 pb)
    (hrsi : d.regs.rsi.toBitVec = P.pW) (hr12 : d.regs.r12.toBitVec = P.pl)
    (hr14 : d.regs.r14.toBitVec = P.pcnt)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rax, .rcx, .rdx, .rdi, .r10, .r11] d d' →
      (d'.dmem =⋆ Body P (pl2S s i (if e = 0 then pa else pb)) fr) →
      d'.regs.r10.toBitVec = BitVec.ofNat 64 (i + 1) →
      d'.regs.rdi.toBitVec = BitVec.ofNat 64 (pa + 1 - e) →
      d'.regs.r11.toBitVec = BitVec.ofNat 64 (pb + e) →
      (i + 1 ≤ cell2 → Eventually (step1 t3rb2Prog.toExecutable) Q ⟨d', bA 76⟩) ∧
      (cell2 < i + 1 → Eventually (step1 t3rb2Prog.toExecutable) Q ⟨d', bA 89⟩)) :
    Eventually (step1 t3rb2Prog.toExecutable) Q ⟨d, bA 76⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have hin : i < P.n := by omega
  obtain ⟨Fc, hFc⟩ := count_load hm hin
  -- `movslq (%r14,%r10,4), %rax`
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFc ?_
    tsimp
    rw [hr14, hr10, idx_addrK 4 i (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hc,
    b2_sxb (show c < 2147483648 by omega)]
  -- `subq %r8, %rax`
  sym =>
  kstep 1
  tactic =>
  rename_i v1 st1
  have hv1 : v1 = BitVec.ofNat 64 e := by
    simp (config := { zetaDelta := true }) only [v1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8]
    rw [t7_sub c bmin (by omega) (by omega)]; congr 1; omega
  have hz : st1.zf = decide (e = 0) := by
    show (v1 == BitVec.zero 64) = _
    rw [hv1]
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> decide
  clear_value v1 st1
  subst hv1
  -- `movq %rdi, %rcx; cmovne %r11, %rcx`
  sym =>
  kstep 2
  tactic =>
  rename_i v2
  have hv2 : v2 = BitVec.ofNat 64 (if e = 0 then pa else pb) := by
    simp (config := { zetaDelta := true }) only [v2, hz, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrdi, hr11]
    by_cases h0 : e = 0 <;> simp [h0]
  clear_value v2
  subst hv2
  have hp : (if e = 0 then pa else pb) < P.n := by split <;> omega
  generalize hpd : (if e = 0 then pa else pb) = p at hp
  -- `movl (%r12,%r10,4), %edx`
  obtain ⟨Fl, hFl⟩ := lab_load hm hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    tsimp
    rw [hr12, hr10, idx_addrK 4 i (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 32 4 rfl]
  -- `movl %edx, (%rsi,%rcx,4)`
  obtain ⟨Fw, hFw⟩ := wp_load hm hp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hrsi, idx_addrK 4 p (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P (pl2S s i p) fr := by
    rw [← hdm, v32_rt hl]
    tsimp
    rw [hrsi, idx_addrK 4 p (by omega)]
    exact wp_store hm hp _
  clear hdm
  -- `addq %rax, %r11; incq %rdi; subq %rax, %rdi; incq %r10`
  sym =>
  kstep 4
  tactic =>
  rename_i w1 f1 w2 f2 w3 f3 w4 f4
  have hw1 : w1 = BitVec.ofNat 64 (pb + e) := by
    simp (config := { zetaDelta := true }) only [w1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, hr11]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have hw3 : w3 = BitVec.ofNat 64 (pa + 1 - e) := by
    simp (config := { zetaDelta := true }) only [w3, w2, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, hrdi]
    rw [nc_succ, t7_sub (pa + 1) e (by omega) (by omega)]
  have hw4 : w4 = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [w4, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hr10]
    exact nc_succ i
  clear_value w1 f1 w2 f2 w3 f3 w4 f4
  subst hw1 hw3 hw4
  have hi1 : i + 1 < 2 ^ 63 := by omega
  have hcx : cell2 < 2 ^ 63 := by omega
  -- `cmpq %r9, %r10; jle .Lb2_place`
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i w st
  have hle : ((st.sf != st.of) || st.zf) = decide (((i + 1 : Nat) : Int) ≤ cell2) := by
    have := cond_le64 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 cell2)
    rw [toInt_ofNat64 hi1, toInt_ofNat64 hcx] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, w, hr9, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hi1, toInt_ofNat64 hcx]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases hic : ((i + 1 : Nat) : Int) ≤ cell2
  · simp only [hle, decide_eq_true hic, ↓reduceIte]
    refine (hk'.out _ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 (by omega)
    · rfl
    · rfl
    · regk
    · rw [hpd]; exact hm2
    · rfl
    · rfl
    · rfl
  · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    refine (hk'.out _ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 (by omega)
    · rfl
    · rfl
    · regk
    · rw [hpd]; exact hm2
    · rfl
    · rfl
    · rfl

end Track3.Refine.Nc
