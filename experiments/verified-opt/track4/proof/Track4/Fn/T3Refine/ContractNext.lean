import Track4.Fn.T3Refine.MainRet
import Track4.Fn.T3Refine.PureInv
import Track4.Fn.T3Refine.ContractGuard
import Track4.Fn.DenseNextelement
import NautyVerified.Spec.VSet

/-!
# `t3_refine` in the dense program: the transfer of the segments and `nextelement` (Tier C)

* `xfer3`: a layout-generic `Eventually` on `t3Prog` (whose post may mention the directive
  addresses `A j`) holds in the dense program at `dA3 k` (`chunk054` at directive `9480`).
* `t3_callret`: a call of `nextelement(active, m, pos)` from the body (`CallSt`), through its
  contract (`chunk027_spec`), back at the return address with `At`, Map T and `NextSpec`.
* `pk3_*`: `nextelement`'s results determine the model's `pick` (through HexGraphIso's
  `VSet.nextElem`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Dense
open Track4.NautyState (Region setF sepList)
open Std.ExtHashMap
open NautyVerified.Spec (SetRep SetwordsMem)
open NautyVerified.Proofs.Nextelement (InSet NextSpec)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

/-- Directive `k` of `t3_refine` in the dense program. -/
noncomputable abbrev dA3 (k : Nat) : Int64 := denseProg.toExecutable.addrOf (9480 + k)

/-- A layout-generic run of `t3Prog` in the dense program. -/
theorem xfer3 (F : (Nat → Int64) → MachineState → Prop) (k : Nat) (hk : k ≤ 533)
    (s : MachineData)
    (h : ∀ [WellFormedLayout t3Prog], Eventually (step1 t3Prog.toExecutable)
      (F fun j => t3Prog.toExecutable.addrOf (min j 533))
      ⟨s, t3Prog.toExecutable.addrOf k⟩) :
    Eventually (step1 denseProg.toExecutable) (F fun j => dA3 (min j 533)) ⟨s, dA3 k⟩ := by
  have key : ∀ q : Program, q = t3Prog → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (F fun j => q.toExecutable.addrOf (min j 533))
        ⟨s, q.toExecutable.addrOf k⟩ := by
    intro q hq; subst hq; intro _; exact h
  have h1 := chunk054_eventually (@key chunk054 chunk054_eq chunk054_WF)
  have e : (fun j => (letI := chunk054_WF; chunk054.toExecutable.addrOf (min j 533))) =
      fun j => dA3 (min j 533) := funext fun j => chunk054_addrOf _ (Nat.min_le_right _ _)
  rw [e, chunk054_addrOf k hk] at h1
  exact h1

/-! ## The calls -/

theorem t3_next_entry : (letI := chunk027_layout; chunk027.toExecutable.addrOf 0) = 0x4058f0 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem t3_call1 : dA3 79 + -16657 = Track4.Fn.denseNextelement := by
  rw [Track4.Fn.denseNextelement, ← chunk027_addrOf' 0 (by decide), t3_next_entry, dA3,
    ← chunk054_addrOf' 79 (by decide)]
  decide +kernel

set_option maxHeartbeats 0 in
theorem t3_call2 : dA3 85 + -16683 = Track4.Fn.denseNextelement := by
  rw [Track4.Fn.denseNextelement, ← chunk027_addrOf' 0 (by decide), t3_next_entry, dA3,
    ← chunk054_addrOf' 85 (by decide)]
  decide +kernel

theorem t3_next (ws : Nat → BitVec 64) (m : Nat) (pos : Int) (p : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h1 : SysV.Call 0 (Fn.WordsAt p ws m ⋆ R) ra t) (h2 : t.regs.rdi.toBitVec = p)
    (h3 : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (h4 : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos)
    (h5 : 1 ≤ m) (h6 : 64 * m < 2 ^ 31) (h7 : -1 ≤ pos) (h8 : pos < 64 * m) :
    Eventually (step1 denseProg.toExecutable)
      (fun st => (st.pc = ra ∧ SysV.Ret 0 (Fn.WordsAt p ws m ⋆ R) ra t st.data ∧
        NextSpec ws m pos (st.data.regs.rax.toBitVec.setWidth 32).toInt ∧
        st.data.dmem = t.dmem) ∧ st.data.rom = t.rom)
      ⟨t, Track4.Fn.denseNextelement⟩ := by
  rw [Track4.Fn.denseNextelement, ← show (letI := chunk027_WF;
    chunk027.toExecutable.addrOf 0) = denseProg.toExecutable.addrOf 4832 from chunk027_addrOf 0
    (by omega)]
  exact eventually_rom (chunk027_eventually
    (@Track4.Fn.chunk027_spec chunk027_WF ws m pos p R ra t h1 h2 h3 h4 h5 h6 h7 h8))

/-- The body less nextelement's slot, with `active` split out. -/
def RC (P : TP) (s : St) (fr : SF → Int) : Mem 64 → Prop :=
  sepList (((items P s fr).drop 1).eraseIdx 8)

theorem bodyC_split (P : TP) (s : St) (fr : SF → Int) :
    BodyC P s fr = Fn.WordsAt P.pact s.active P.M ⋆ RC P s fr := by
  unfold BodyC RC
  rw [sepList_focus _ 8 (by simp [itemsC]), wordsAt_eq]
  rfl

/-- **A call of `nextelement`** from the body, back at the return address. -/
theorem t3_callret {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {ret : Int64} {pos : Int}
    {d : MachineData} (hx : Fx P) (hK : CallSt t P s fr ret pos d) (hp1 : -1 ≤ pos)
    (hp2 : pos < 64 * P.M) :
    Eventually (step1 denseProg.toExecutable)
      (fun st => st.pc = ret ∧ ∃ v, NextSpec s.active P.M pos v ∧
        (st.data.regs.rax.toBitVec.setWidth 32).toInt = v ∧ At t P s fr st.data ∧
        MapT P st.data)
      ⟨d, Track4.Fn.denseNextelement⟩ := by
  have hcall : SysV.Call 0 (Fn.WordsAt P.pact s.active P.M ⋆ RC P s fr) ret d := by
    refine ⟨?_, hK.df, ?_⟩
    · show d.regs.rsp.toBitVec.toNat % 16 = 8
      have hal := hx.al
      rw [hK.rsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := P.r.isLt
      omega
    · rw [hK.rsp, Reserve, Owned.zero, emp_sep, ← bodyC_split]; exact hK.mem
  refine eventually_weaken _ _ _ _ ?_ (t3_next s.active P.M pos P.pact (RC P s fr) ret d hcall
    hK.rdi hK.rsi hK.rdx hx.M0 (by have := hx.Mlt; omega) hp1 hp2)
  rintro st' ⟨⟨hpc, ⟨hrsp', hdf', hsv, hm'⟩, hns, hdm⟩, hrom⟩
  refine ⟨hpc, _, hns, rfl, ⟨?_, hdf', by rw [hrom, hK.rom], ?_, hK.fix⟩, ?_⟩
  · rw [hrsp', hK.rsp]; bv_omega
  · rw [Reserve, Owned.zero, emp_sep, ← bodyC_split, hK.rsp] at hm'
    exact hm'
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv
    exact hK.mapT.congr e3 e4 e5 e6 e2

/-! ## `nextelement`'s results and the model's `pick` -/

theorem pk3_hrep {n M : Nat} {aw : Nat → BitVec 64} {s : VSet n} (h : SetRep aw M s) :
    ∀ v, s.mem v = decide (InSet aw M v) := by
  intro v
  by_cases hv : v < 64 * M
  · rw [← h.2 v hv]; simp [SetwordsMem, InSet, hv]
  · rw [Hex.GraphIso.Nauty.VSet.mem_of_ge (by have := h.1; omega)]; simp [InSet, hv]

theorem pk3_nextElem {nv : Nat} {s : VSet nv} {ws : Nat → BitVec 64}
    {n : Nat} (hrep : ∀ v, s.mem v = decide (InSet ws n v)) (hnv : nv ≤ 64 * n)
    {pos : Option Nat} {r : Int} (h : NextSpec ws n (NautyVerified.Spec.posOf pos) r) :
    s.nextElem pos = if r = -1 then none else some r.toNat := by
  rcases h with ⟨rfl, hnone⟩ | ⟨v, rfl, hv, hin, hmin⟩
  · rw [ite_eq_left rfl]
    exact NautyVerified.Spec.nextElem_eq_none hrep hnv
      (fun u hu1 _ => by simpa using hnone u hu1)
  · rw [ite_eq_right (by omega)]
    rw [NautyVerified.Spec.nextElem_eq_some hrep ⟨hv, by simpa using hin,
      fun u hu1 hu2 => by simpa using hmin u hu1 hu2⟩]
    simp

/-- `pick` when `hint` is active. -/
theorem pk3_hint {M : Nat} {a : Nat → BitVec 64} {hint : Nat} (h : isElt a hint = true) :
    pick M a hint = some hint := by
  simp [pick, h]

/-- `pick` from the first call's result, when it found an element. -/
theorem pk3_first {n M : Nat} {a : Nat → BitVec 64} {W : VSet n} (h : SetRep a M W)
    {hint : Nat} (hm : isElt a hint = false) {r : Int}
    (h1 : NextSpec a M hint r) (hr : r ≠ -1) : pick M a hint = some r.toNat := by
  have hn := h.1
  rw [pick, if_neg (by simp [hm]),
    Pure.nextFrom_eq h (64 * M) (hint + 1) (some hint) rfl (by omega),
    pk3_nextElem (pk3_hrep h) h.1 (pos := some hint) h1]
  simp [hr]

/-- `pick` from the second call's result (the first found nothing). -/
theorem pk3_second {n M : Nat} {a : Nat → BitVec 64} {W : VSet n} (h : SetRep a M W)
    {hint : Nat} (hm : isElt a hint = false)
    (h1 : NextSpec a M hint (-1)) {r : Int} (h2 : NextSpec a M (-1) r) :
    pick M a hint = if r = -1 then none else some r.toNat := by
  have hn := h.1
  rw [pick, if_neg (by simp [hm]),
    Pure.nextFrom_eq h (64 * M) (hint + 1) (some hint) rfl (by omega),
    pk3_nextElem (pk3_hrep h) h.1 (pos := some hint) h1, if_pos rfl,
    Pure.nextFrom_eq h (64 * M) 0 none rfl (by omega),
    pk3_nextElem (pk3_hrep h) h.1 (pos := none) h2]

end Track3.Refine
