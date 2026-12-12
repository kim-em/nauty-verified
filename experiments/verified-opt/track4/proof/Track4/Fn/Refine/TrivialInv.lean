import Track4.Fn.Refine.TrivialMem

/-!
# The trivial pass: invariants

`TrM`: the registers the pass keeps from its entry block on (`g`, `lab`, `ptn`, `level`, `n`, the
splitter's row offset `m * v0`) and the saved `m - 1` in slot `0x08`. `TrS`: HexGraphIso's state
`stc` when the next cell starts at `c` (Clight `PassInv`): finishing `refineTrivialFast.go` from
`c` gives the pass's result `R`, `ptn` agrees with the snapshot `ptn0` from `c` on.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-- The registers and the slot `0x08` from the pass's entry block on. -/
structure TrM (t : MachineData) (P : RP) (v0 : Nat) (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  s08 : BitVec.ofInt 32 (V.fr .s08) = BitVec.ofNat 32 (P.M - 1)
  r14 : s.regs.r14.toBitVec = P.g
  r13 : s.regs.r13.toBitVec = P.pl
  r10 : s.regs.r10.toBitVec = P.pp
  rbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (P.M * v0)

/-- HexGraphIso's state `stc` when the next cell starts at `c`. -/
structure TrS (P : RP) (gRow : VSet P.n) (st0 R : RefineSt P.n) (c : Nat) (stc : RefineSt P.n) :
    Prop where
  cn : c ≤ P.n
  fuel : ∃ F, P.n - c ≤ F ∧
    R = Hex.GraphIso.Nauty.refineTrivialFast.go P.level gRow st0.ptn F c stc
  agree : ∀ j, c ≤ j → j < P.n → stc.ptn[j]! = st0.ptn[j]!
  ok : Hex.GraphIso.Nauty.StOk P.n P.level stc
  small : ∀ i < P.n, stc.ptn[i]! < 2147483648
  nc : stc.numcells ≤ st0.numcells + c
  hint : stc.hint < P.n
  maxpos : stc.maxpos < P.n
  code : stc.longcode < 2147483648

/-- A hypothesis kept out of `sym`'s sight. -/
def THide (p : Prop) : Prop := p

theorem THide.mk {p : Prop} (h : p) : THide p := h
theorem THide.out {p : Prop} (h : THide p) : p := h

/-- The pass's postcondition in `refineProg`. -/
def TrPost (t : MachineData) (P : RP) (R : RefineSt P.n) (A : Nat → Int64) (st' : MachineState) :
    Prop :=
  st'.pc = A 458 ∧ ∃ V, Out t P R V st'.data

theorem tr_goT_succ {n : Nat} (level : Nat) (gRow : VSet n) (ptn0 : Array Nat) (F c : Nat)
    (st : RefineSt n) (hc : c < n) :
    Hex.GraphIso.Nauty.refineTrivialFast.go level gRow ptn0 (F + 1) c st =
      Hex.GraphIso.Nauty.refineTrivialFast.go level gRow ptn0 F
        (Hex.GraphIso.Nauty.cellEnd ptn0 level c + 1)
        (Hex.GraphIso.Nauty.trivialCell level gRow c (Hex.GraphIso.Nauty.cellEnd ptn0 level c) st) := by
  rw [Hex.GraphIso.Nauty.refineTrivialFast.go, ite_eq_left hc]

theorem tr_goT_ge {n : Nat} (level : Nat) (gRow : VSet n) (ptn0 : Array Nat) (F c : Nat)
    (st : RefineSt n) (hc : ¬ c < n) :
    Hex.GraphIso.Nauty.refineTrivialFast.go level gRow ptn0 F c st = st := by
  cases F <;> simp [Hex.GraphIso.Nauty.refineTrivialFast.go, hc]

/-- At the pass's end (`c = n`): the result, with its `StI`. -/
theorem tr_end {P : RP} {gRow : VSet P.n} {st0 R stc : RefineSt P.n}
    {c : Nat} (h : TrS P gRow st0 R c stc) (hc : ¬ c < P.n) (h0 : st0.numcells < P.n) :
    R = stc ∧ StI P stc := by
  obtain ⟨F, -, hR⟩ := h.fuel
  rw [tr_goT_ge _ _ _ _ _ _ hc] at hR
  subst hR
  have hok := h.ok
  refine ⟨rfl, hok.labSize, fun i hi => hok.labOk i (by rw [hok.labSize]; exact hi), hok.ptnSize,
    h.small, by have := hok.ptnEnd; rwa [hok.ptnSize] at this, h.hint, h.maxpos, h.code, ?_⟩
  have := h.nc; have := h.cn; omega

theorem tr_at_congr {t : MachineData} {P : RP} {V : BV} {s s' : MachineData} (h : At t P V s)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.df = s.df) (h3 : s'.rom = s.rom)
    (h4 : s'.dmem = s.dmem) : At t P V s' :=
  ⟨⟨by rw [h1]; exact h.mach.rsp, by rw [h2]; exact h.mach.df, by rw [h3]; exact h.mach.rom,
    by rw [h4]; exact h.mach.absent⟩, h.fr, by rw [h4]; exact h.mem⟩

theorem TrM.congr {t : MachineData} {P : RP} {v0 : Nat} {V : BV} {s s' : MachineData}
    (h : TrM t P v0 V s)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.df = s.df) (h3 : s'.rom = s.rom)
    (h4 : s'.dmem = s.dmem) (h14 : s'.regs.r14 = s.regs.r14) (h13 : s'.regs.r13 = s.regs.r13)
    (h10 : s'.regs.r10 = s.regs.r10) (hbp : s'.regs.rbp = s.regs.rbp)
    (h15 : s'.regs.r15 = s.regs.r15) (hbx : s'.regs.rbx = s.regs.rbx) : TrM t P v0 V s' :=
  ⟨tr_at_congr h.at_ h1 h2 h3 h4, h.s08, by rw [h14]; exact h.r14, by rw [h13]; exact h.r13,
    by rw [h10]; exact h.r10, by rw [hbp]; exact h.rbp, by rw [h15]; exact h.r15,
    by rw [hbx]; exact h.rbx⟩

/-- Normalise the values `kstep` leaves. -/
macro "tsimp" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, ofNat32_toNat, BitVec.ofInt_toInt, ofInt_zero64, ofInt_disp_zero,
  BitVec.add_zero, ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32,
  Nat.shiftRight_zero])

theorem tr_lea1 {x : BitVec 64} {e : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 e) :
    (x + BitVec.ofInt 64 (Int64.toInt 1)).setWidth 32 = BitVec.ofNat 32 (e + 1) := by
  have h' := congrArg BitVec.toNat h
  rw [show Int64.toInt 1 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt] at h' ⊢
  omega

theorem tr_sw64 {x : Nat} (h : x < 2 ^ 32) : (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

section Tail
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 1000000 in
/-- `L408630`: `cell1 = cell2 + 1`; the next cell, or the pass's end (`r15d = m - 1` reloaded). -/
theorem tr_tail (t : MachineData) (P : RP) (v0 : Nat) (gRow : VSet P.n) (st0 R : RefineSt P.n)
    (A : Nat → Int64) (hA : A 458 = refineProg.toExecutable.addrOf 458)
    (hn : P.n < 1073741824) (h0 : st0.numcells < P.n)
    (e : Nat) (stc : RefineSt P.n) (V : BV) (s : MachineData)
    (hm : TrM t P v0 V s) (hS : TrS P gRow st0 R (e + 1) stc) (hrep : Rep P V stc) (he : e < P.n)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 e)
    (hK : THide (∀ s' : MachineData, TrM t P v0 V s' → e + 1 < P.n →
      s'.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (e + 1) →
      Eventually (step1 refineProg.toExecutable) (TrPost t P R A)
        ⟨s', refineProg.toExecutable.addrOf 508⟩)) :
    Eventually (step1 refineProg.toExecutable) (TrPost t P R A)
      ⟨s, refineProg.toExecutable.addrOf 592⟩ := by
  have hw := tr_s08_win hm.at_.mem
  sym =>
  kstep 2
  tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 32 P.n - BitVec.ofNat 32 (e + 1) := by
    tsimp
    rw [tr_lea1 hr8, hm.r15]
  clear_value vc; subst hvc
  sym => kstep 1; tactic =>
  simp only [ofNat32_toNat, hm.r15]
  tsimp
  simp only [tr_lea1 hr8]
  simp only [cond_g32]
  simp only [toInt_ofNat32 (show P.n < 2 ^ 31 by omega),
    toInt_ofNat32 (show e + 1 < 2 ^ 31 by omega), Int.ofNat_lt]
  by_cases hlt : e + 1 < P.n
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hK.out _ (hm.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hlt ?_
    all_goals (tsimp; try exact tr_lea1 hr8)
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hw ?_
      kaddr; rw [hm.at_.mach.rsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    tactic =>
    obtain ⟨hR, hsti⟩ := tr_end hS hlt h0
    subst hR
    refine .done _ ⟨hA.symm, V, tr_at_congr hm.at_ rfl rfl rfl rfl, hrep, hsti, ?_⟩
    show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes
      (Int.toBytes 4 (V.fr RF.s08))))) = _
    rw [setWidth_setWidth32, ofInt_ofBytes_toBytes 32 4 rfl, hm.s08]

end Tail

end Track4.Fn.RefineP
