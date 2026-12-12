import Track4.Fn.Refine.NontrivTail
import Track4.Fn.Refine.TrivialInv
import Track4.Fn.Refine1.NtPure

/-!
# The nontrivial pass: the cell walk's invariants

`NzS`: HexGraphIso's state `stc` when the next cell starts at `c` (finishing the walk over the
pass's snapshot `st0.ptn` from `c` gives `R`; the live `ptn` agrees with the snapshot from `c`
on). `NzC`: the machine at `L407fa0` for the cell starting at `c` (`NontrivIn` with `cell1 = c`).
-/

namespace Track4.Fn.RefineP

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt nontrivialCell cells cellEnd)

/-- HexGraphIso's state `stc` when the next cell starts at `c`. -/
structure NzS (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n) (st0 R : RefineSt P.n)
    (c : Nat) (stc : RefineSt P.n) : Prop where
  cn : c ≤ P.n
  fuel : ∃ F, P.n - c ≤ F ∧
    R = Hex.GraphIso.Nauty.refineNontrivial.go ctx P.level W (cells.go st0.ptn P.level P.n F c) stc
  agree : ∀ j, c ≤ j → j < P.n → stc.ptn[j]! = st0.ptn[j]!
  ok : Hex.GraphIso.Nauty.StOk P.n P.level stc
  small : ∀ i < P.n, stc.ptn[i]! < 2147483648
  nc : stc.numcells ≤ st0.numcells + c
  hint : stc.hint < P.n
  maxpos : stc.maxpos < P.n
  code : stc.longcode < 2147483648

/-- The machine at `L407fa0` for the cell starting at `c`. -/
structure NzC (t : MachineData) (P : RP) (W : VSet P.n) (st : RefineSt P.n) (c : Nat)
    (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  ws : SetRep V.ws P.M W
  cell1 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c
  wp : BitVec.ofInt 64 (V.fr .s78) = P.pW
  lab8 : BitVec.ofInt 64 (V.fr .sa8) = P.pl + 8#64
  r13 : s.regs.r13.toBitVec = P.pS
  r12 : s.regs.r12.toBitVec = P.pB
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

theorem nz_start {t : MachineData} {P : RP} {W : VSet P.n} {st : RefineSt P.n} {V : BV}
    {s : MachineData} (h : NontrivIn t P W st V s) : NzC t P W st 0 V s :=
  ⟨h.at_, h.rep, h.ws, h.cell1, h.wp, h.lab8, h.r13, h.r12, h.r15⟩

theorem nz_s0 {P : RP} (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n) (st : RefineSt P.n)
    (hI : StI P st) :
    NzS P ctx W st (Hex.GraphIso.Nauty.refineNontrivial.go ctx P.level W (cells st.ptn P.level P.n) st)
      0 st :=
  ⟨Nat.zero_le _, ⟨P.n, by omega, rfl⟩, fun _ _ _ => rfl,
    ⟨hI.labSize, fun i hi => hI.labSmall i (by rw [hI.labSize] at hi; exact hi), hI.ptnSize,
      by rw [hI.ptnSize]; exact hI.ptnLast⟩,
    hI.ptnSmall, by simp, hI.hint, hI.maxpos, hI.code⟩

/-- The facts of the cell `[c, cellEnd c]` (of the snapshot) for the live `ptn`. -/
theorem nz_cell {P : RP} {ctx : Hex.GraphIso.Nauty.Ctx P.n} {W : VSet P.n} {st0 R stc : RefineSt P.n}
    {c : Nat} (h : NzS P ctx W st0 R c stc) (hc : c < P.n) (h0 : StI P st0) :
    c ≤ cellEnd st0.ptn P.level c ∧ cellEnd st0.ptn P.level c < P.n ∧
      stc.ptn[cellEnd st0.ptn P.level c]! ≤ P.level ∧
      ∀ i, c ≤ i → i < cellEnd st0.ptn P.level c → P.level < stc.ptn[i]! := by
  obtain ⟨h1, h2, h3, h4⟩ := NautyVerified.Spec.cellEnd_spec h0.ptnSize hc h0.ptnLast
  refine ⟨h1, h2, by rw [h.agree _ h1 h2]; exact h3, fun i hi1 hi2 => ?_⟩
  rw [h.agree i hi1 (by omega)]; exact h4 i hi1 hi2

/-- `cellEnd` of the snapshot from the live scan's facts. -/
theorem nz_cellEnd {P : RP} {ctx : Hex.GraphIso.Nauty.Ctx P.n} {W : VSet P.n} {st0 R stc : RefineSt P.n}
    {c : Nat} (h : NzS P ctx W st0 R c stc) (h0 : StI P st0) {e : Nat} (hce : c ≤ e) (hen : e < P.n)
    (hgt : ∀ k, c ≤ k → k < e → P.level < stc.ptn[k]!) (hle : stc.ptn[e]! ≤ P.level) :
    cellEnd st0.ptn P.level c = e :=
  Track4.Fn.Refine1.cellEnd_eq hce (by rw [h0.ptnSize]; exact hen)
    (by rw [← h.agree e hce hen]; exact hle)
    (fun k h1 h2 => by rw [← h.agree k h1 (by omega)]; exact hgt k h1 h2)

/-- One cell keeps `NzS`. -/
theorem nz_next {P : RP} {ctx : Hex.GraphIso.Nauty.Ctx P.n} {W : VSet P.n} {st0 R stc : RefineSt P.n}
    {c : Nat} (h : NzS P ctx W st0 R c stc) (hc : c < P.n) (h0 : StI P st0)
    (hlev : P.level < 2147483648) :
    NzS P ctx W st0 R (cellEnd st0.ptn P.level c + 1)
      (nontrivialCell ctx P.level W c (cellEnd st0.ptn P.level c) stc) := by
  obtain ⟨hce, hen, -, -⟩ := nz_cell h hc h0
  generalize hE : cellEnd st0.ptn P.level c = en at hce hen
  obtain ⟨F, hF, hR⟩ := h.fuel
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [nt_go_succ _ _ _ _ _ _ _ hc, hE] at hR
  have hW := Track4.Fn.Refine1.Inv.nontrivialCell_W hlev (ctx := ctx) (ws := W) (st := stc) hce hen
    ⟨h.small, h.hint, h.maxpos, h.code⟩
  have hagr : ∀ j, en < j → (nontrivialCell ctx P.level W c en stc).ptn[j]! = stc.ptn[j]! := by
    intro j hj
    rcases Nat.lt_or_ge c en with hlt | hge
    · exact Track4.Fn.Refine1.Nt.nontrivialCell_ptn_out ctx P.level W stc hlt hj
    · have : c = en := by omega
      subst this; rw [nt_cell_self]
  exact ⟨hen, ⟨F, by omega, hR⟩, fun j h1 h2 => by rw [hagr j (by omega)]; exact h.agree j (by omega) h2,
    Hex.GraphIso.Nauty.nontrivialCell_stOk h.ok hen, hW.1.ptn,
    by have := hW.2; have := h.nc; omega, hW.1.hint, hW.1.maxpos, hW.1.code⟩

/-- `StI` at a cell start. -/
theorem nz_sti {P : RP} {ctx : Hex.GraphIso.Nauty.Ctx P.n} {W : VSet P.n} {st0 R stc : RefineSt P.n}
    {c : Nat} (h : NzS P ctx W st0 R c stc) (hc : c < P.n) (h0 : st0.numcells < P.n) : StI P stc :=
  ⟨h.ok.labSize, fun i hi => h.ok.labOk i (by rw [h.ok.labSize]; exact hi), h.ok.ptnSize, h.small,
    by have := h.ok.ptnEnd; rwa [h.ok.ptnSize] at this, h.hint, h.maxpos, h.code,
    by have := h.nc; omega⟩

/-- At the walk's end: the result, with its `StI`. -/
theorem nz_end {P : RP} {ctx : Hex.GraphIso.Nauty.Ctx P.n} {W : VSet P.n} {st0 R stc : RefineSt P.n}
    {c : Nat} (h : NzS P ctx W st0 R c stc) (hc : P.n ≤ c) (h0 : st0.numcells < P.n) :
    R = stc ∧ StI P stc := by
  obtain ⟨F, -, hR⟩ := h.fuel
  rw [nt_go_ge _ _ _ _ _ _ _ hc] at hR
  subst hR
  refine ⟨rfl, h.ok.labSize, fun i hi => h.ok.labOk i (by rw [h.ok.labSize]; exact hi),
    h.ok.ptnSize, h.small, by have := h.ok.ptnEnd; rwa [h.ok.ptnSize] at this, h.hint, h.maxpos,
    h.code, ?_⟩
  have := h.nc; have := h.cn; omega

end Track4.Fn.RefineP
