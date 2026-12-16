import Track4.Fn.T3Refine.WeEq

/-!
# `t3_we` (D16-WE2): one cell's count loop, 31 to `.Lwe_eq`'s exits

`we_count` (a copy of `pw_count`): the first member (`we_blk` at 31, `b = count[cell1]`), `i = cell1 + 1` (`we_i1`), then
`we_eq` from the invariant `NcCI` at `cell1 + 1` with `bmin = bmax = b` (`NcCI.step` from the
initial invariant at `cell1`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine.Nc (RegK)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable [WellFormedLayout weProg]

set_option maxRecDepth 100000 in
/-- **One cell's count loop** (31 to 62 or 84): `WeEqPost` with `b` the first member's count. -/
theorem we_count (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = false) (hw : 2 ≤ sp.wn) (hz : WeZero s.ws sp.wlo sp.wn) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d)
    (hlab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n) (hcI : ∀ i < P.n, I32 (s.count i))
    (h12 : cell1 < cell2) (hc2 : cell2 < P.n)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hr : members P.par s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 = some r) :
    Eventually (step1 weProg.toExecutable)
      (fun st => ∃ b : Nat, b ≤ P.n + 1 ∧ WeEqPost t P sp s fr cell1 cell2 r b d st) ⟨d, wA 31⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  have hc1 : cell1 < P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab cell1 hc1
  have hlv : s.lab cell1 = ((s.lab cell1).toNat : Int) := (Int.toNat_of_nonneg hl0).symm
  have hCI0 : NcCI P s.ws sp s.lab s.bucket cell1 cell2 r cell1 s.count 2147483647 (-1) :=
    ⟨hcI, Or.inl ⟨rfl, rfl, rfl, hr⟩⟩
  obtain ⟨hcle, hCI1⟩ := hCI0.step (by omega) hnl
  refine eventually_trans _ _ _ _ (we_blk 31 t P sp s fr d cell1 (s.lab cell1).toNat hF hS hp hw hz ha hN
    hc1 (by omega) hlv (Or.inl ⟨rfl, h8⟩)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hax1, ha1, hk1, hro1, hdf1⟩
  simp only at hpc1 hax1 ha1 hk1 hro1 hdf1
  subst hpc1
  generalize hc : vcount P.par s.ws sp (s.lab cell1).toNat = c at hax1 ha1 hcle hCI1
  have hmn : min (2147483647 : Int) (c : Int) = c := by omega
  have hmx : max (-1 : Int) (c : Int) = c := by omega
  rw [hmn, hmx] at hCI1
  have h81 := hk1.v .r8 (by simp) h8
  have h91 := hk1.v .r9 (by simp) h9
  refine eventually_trans _ _ _ _ (we_i1 t P _ fr d1 cell1 cell2 ha1 h12 (by omega) h81 h91) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, ha2, hsi2, hk2, hro2, hdf2⟩
  simp only at hpc2 ha2 hsi2 hk2 hro2 hdf2
  subst hpc2
  have hk12 : RegK [.rax, .rcx, .rdx, .rsi] d d2 :=
    (hk1.mono (by simp)).trans (hk2.mono (by simp))
  have hN2 : MapN P sp s.ws fr d2 := Nc.RegK.mapN hk12 (by simp) hN
  have hcb : (upd s.count cell1 (c : Int)) cell1 = c := by simp [upd]
  refine eventually_weaken _ _ _ _ ?_ (we_eq t P sp s fr cell1 cell2 r c hF hS hp hw hz hc2 hlab hcle
    (cell2 + 1 - (cell1 + 1)) (cell1 + 1) _ d2 rfl (by omega) (by omega) hCI1 hcb ha2 hN2
    (hk12.v .r8 (by simp) h8) hsi2 (hk12.v .r9 (by simp) h9))
  rintro st ⟨hk3, hro3, hdf3, rest⟩
  exact ⟨c, hcle, hk12.trans hk3, hro3.trans (hro2.trans hro1), hdf3.trans (hdf2.trans hdf1), rest⟩

end Track3.Refine
