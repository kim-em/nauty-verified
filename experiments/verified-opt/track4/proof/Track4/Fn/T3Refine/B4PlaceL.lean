import Track4.Fn.T3Refine.B4Place

/-!
# DQ-B4 (`t3_rb4`): the placement loop over the lanes

`b4_place_loop`: from `.Lb4_place` (92) at `i`, the loop runs the model's `place` with the
bucket entries `bucket[bmin .. bmax]` in the 16-bit lanes of `rsi`, keeping `PlaceInv`
(NcSplitPure.lean) and `LaneOK` (every lane in `[0, 2^16)`: the positions are `≤ cell2 + 1 ≤ n`).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

variable [WellFormedLayout t3rb4Prog]

set_option maxHeartbeats 4000000 in
/-- **The placement loop** `.Lb4_place` (92) at `i` to 107. -/
theorem b4_place_loop (P : TP) (s : St) (fr : SF → Int) (cell1 cell2 bmin bmax : Nat)
    (S0 : Nat → Int) (Q : MachineState → Prop)
    (hN : P.n ≤ 65535) (hc2 : cell2 < P.n) (hbb : bmin ≤ bmax) (hb3 : bmax ≤ bmin + 3)
    (hbn : bmax ≤ P.n + 1)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ s.count j ∧ bmin ≤ (s.count j).toNat ∧
      (s.count j).toNat ≤ bmax)
    (hS : ∀ v, bmin ≤ v → v ≤ bmax → 0 < N s.count cell1 cell2 v →
      (cell1 : Int) ≤ S0 v ∧ S0 v + N s.count cell1 cell2 v ≤ cell2 + 1)
    (hlab : ∀ j < P.n, 0 ≤ s.lab j ∧ s.lab j < P.n) :
    ∀ k i (B W : Nat → Int) (d : MachineData), cell2 + 1 - i = k → cell1 ≤ i → i ≤ cell2 →
      (d.dmem =⋆ Body P { s with workperm := W } fr) →
      PlaceInv P.n s.count cell1 cell2 bmin bmax S0 i B W → LaneOK B bmin (bmax + 1 - bmin) →
      d.regs.rdx.toBitVec = BitVec.ofNat 64 i → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      d.regs.r10.toBitVec = BitVec.ofNat 64 bmin →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 (lanes B bmin (bmax + 1 - bmin)) →
      d.regs.r8.toBitVec = P.pW → d.regs.r12.toBitVec = P.pl → d.regs.r14.toBitVec = P.pcnt →
      (∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
        RegK [.rax, .rcx, .rdx, .rdi, .rsi] d d' →
        (d'.dmem =⋆ Body P { s with workperm := (place s.count s.lab k i B W).2 } fr) →
        PlaceInv P.n s.count cell1 cell2 bmin bmax S0 (cell2 + 1) (place s.count s.lab k i B W).1
          (place s.count s.lab k i B W).2 →
        LaneOK (place s.count s.lab k i B W).1 bmin (bmax + 1 - bmin) →
        d'.regs.rsi.toBitVec = BitVec.ofNat 64 (lanes (place s.count s.lab k i B W).1 bmin (bmax + 1 - bmin)) →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 107⟩) →
      Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 92⟩
  | 0, i, B, W, d, hk0, hlo, hi, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | k + 1, i, B, W, d, hk0, hlo, hi, hm, hI, hOK, hdx, h9, h10, hsi, h8, h12, h14, hk => by
    have hk' := Wrap.mk hk
    clear hk
    have hcn : ∀ j, cell1 ≤ j → j ≤ cell2 → bmin ≤ (s.count j).toNat ∧ (s.count j).toNat ≤ bmax :=
      fun j h1 h2 => (hcnt j h1 h2).2
    obtain ⟨hp1, hp2, hI'⟩ := hI.step s.lab hlo hi hcn hS (hlab i (by omega))
    obtain ⟨hc0, hcb1, hcb2⟩ := hcnt i hlo hi
    obtain ⟨c, hcv⟩ : ∃ c, (s.count i).toNat = bmin + c := ⟨(s.count i).toNat - bmin, by omega⟩
    have hc3 : c ≤ 3 := by omega
    have hce : s.count i = ((bmin + c : Nat) : Int) := by omega
    rw [hcv] at hp1 hp2 hI'
    obtain ⟨p, hpv⟩ : ∃ p : Nat, B (bmin + c) = (p : Int) := ⟨(B (bmin + c)).toNat, by omega⟩
    rw [hpv] at hp1 hp2 hI'
    rw [Int.toNat_natCast] at hI'
    have hlI : I32 (s.lab i) := ⟨by have := (hlab i (by omega)).1; omega,
      by have := (hlab i (by omega)).2; omega⟩
    have hmm : c < bmax + 1 - bmin := by omega
    have hlt := lanes_lt64 hOK (by omega)
    have hget := lanes_get B _ bmin c hmm hOK
    rw [hpv, Int.toNat_natCast] at hget
    have hinc := lanes_inc B (bmax + 1 - bmin) bmin c hmm (by rw [hpv]; omega)
    rw [hpv] at hinc
    have hOK' : LaneOK (upd B (bmin + c) ((p : Int) + 1)) bmin (bmax + 1 - bmin) := by
      intro j hj
      simp only [upd]
      split
      · omega
      · exact hOK j hj
    have hlt' := lanes_lt64 hOK' (by omega)
    rw [hinc] at hlt'
    refine b4_place_step P { s with workperm := W } fr d i cell2 bmin c p _ Q hm hN hi hc2 hce hc3
      (by omega) hlt hget (by omega) hlt' hlI hdx h9 h10 hsi h8 h12 h14 ?_
    intro d1 hro1 hdf1 hreg1 hm1 hdx1 hsi1
    have hnext : place s.count s.lab (k + 1) i B W =
        place s.count s.lab k (i + 1) (upd B (bmin + c) ((p : Int) + 1)) (upd W p (s.lab i)) := by
      rw [place]; simp only [hcv, hpv, Int.toNat_natCast]
    have hsi1' : d1.regs.rsi.toBitVec =
        BitVec.ofNat 64 (lanes (upd B (bmin + c) ((p : Int) + 1)) bmin (bmax + 1 - bmin)) := by
      rw [hsi1, hinc]
    rw [hnext] at hk'
    constructor
    · intro hlt2
      exact b4_place_loop P s fr cell1 cell2 bmin bmax S0 Q hN hc2 hbb hb3 hbn hcnt hS hlab k (i + 1) _ _ d1
        (by omega) (by omega) hlt2 hm1 hI' hOK' hdx1 (hreg1.v .r9 (by simp) h9) (hreg1.v .r10 (by simp) h10)
        hsi1' (hreg1.v .r8 (by simp) h8) (hreg1.v .r12 (by simp) h12) (hreg1.v .r14 (by simp) h14)
        (fun d' hro hdf hreg hm' hI2 hOK2 hsi2 => hk'.out d' (hro.trans hro1) (hdf.trans hdf1)
          (RegK.trans hreg1 hreg) hm' hI2 hOK2 hsi2)
    · intro hgt
      have hk0' : k = 0 := by omega
      subst hk0'
      have hie : i + 1 = cell2 + 1 := by omega
      rw [hie] at hI'
      exact hk'.out d1 hro1 hdf1 hreg1 hm1 hI' hOK' hsi1'

end Track3.Refine.Nc
