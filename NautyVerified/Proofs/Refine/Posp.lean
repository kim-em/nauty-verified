import NautyVerified.Proofs.Refine.Arr
import NautyVerified.Proofs.Refine.CellList
import NautyVerified.Proofs.Alloc.Global
import NautyVerified.Logic.PtrArith

/-!
# Each cell's end, kept in `bucket`'s upper half

`refine` allocates `bucket` with `2n + 2` ints and keeps, at `posp = bucket + (n + 2)`,
the last position `posp[c]` of the cell starting at `c` (`PospOk`). The count part of
`bucket` is `[0, n + 2)`, so the two halves are disjoint.
-/

namespace NautyVerified.Proofs.Refine

variable {ge : CompCert4Lean.Cfrontend.Clight.genv} [E : NautyVerified.Program.NautyEnv ge]
set_option linter.unusedSectionVars false

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc

/-- `posp`'s offset in `bucket`'s block: element `n + 2`. -/
abbrev pospOfs (n : Nat) : ptrofs := ptrTo 0 4 (n + 2)

theorem pospOfs_base {n : Nat} (hn : n < 1073741824) :
    intOfZ (Ptrofs.unsigned (pospOfs n)) = 4 * ((n + 2 : Nat) : Int) := by
  rw [unsigned_ptrTo (by omega) (by omega)]; omega

/-- Every cell start `c < n` of `ptn` has its end, as an `int`, at `pv c`. -/
def PospOk (pv : Nat → val) (ptn : Array Nat) (level n : Nat) : Prop :=
  ∀ c < n, CellList.Start ptn level c → ∃ e : Nat, pv c = .Vint (ir (e : Int)) ∧
    CellList.IsEnd ptn level c e

open CellList in
theorem CellList.IsEnd.unique {ptn : Array Nat} {level c e e' : Nat} (h : IsEnd ptn level c e)
    (h' : IsEnd ptn level c e') : e = e' := by
  rcases Nat.lt_trichotomy e e' with hl | hl | hl
  · have := h'.run e h.le hl; have := h.stop; omega
  · exact hl
  · have := h.run e' h'.le hl; have := h'.stop; omega

open CellList in
/-- The cell starting at `j` lies on one side of a start `c` other than `j`. -/
theorem CellList.IsEnd.apart {ptn : Array Nat} {level j e c : Nat} (h : IsEnd ptn level j e)
    (hc : Start ptn level c) (hjc : j < c) : e < c := by
  refine Nat.lt_of_not_le fun hce => ?_
  rcases hc with hc | hc
  · omega
  · have := h.run (c - 1) (by omega) (by omega); omega

open CellList in
/-- A trivial split of the cell `[c, en]` at `k` (`ptn[k] := level`, `c ≤ k < en`): `c` now
ends at `k` and `k + 1` at `en`. -/
theorem PospOk.split {pv : Nat → val} {ptn : Array Nat} {level n c k en : Nat}
    (h : PospOk pv ptn level n) (hs : Start ptn level c) (he : IsEnd ptn level c en)
    (hck : c ≤ k) (hke : k < en) :
    PospOk (upd (upd pv c (.Vint (ir (k : Int)))) (k + 1) (.Vint (ir (en : Int))))
      (ptn.set! k level) level n := by
  have hsz := he.size
  have hset : ∀ j, j ≠ k → (ptn.set! k level)[j]! = ptn[j]! := fun j hj => by
    rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hj)]
  have hk : (ptn.set! k level)[k]! = level := Array.getElem!_set!_self _ _ _ (by omega)
  intro j hj hsj
  by_cases hjk : j = k + 1
  · subst hjk
    refine ⟨en, by rw [Logic.upd_same], ⟨by omega, ?_, fun i h1 h2 => ?_, by rw [Array.size_set!]; omega⟩⟩
    · rw [hset _ (by omega)]; exact he.stop
    · rw [hset _ (by omega)]; exact he.run i (by omega) h2
  · by_cases hjc : j = c
    · subst hjc
      refine ⟨k, by rw [Logic.upd_ne _ _ (by omega), Logic.upd_same], ⟨hck, by rw [hk]; exact Nat.le_refl _,
        fun i h1 h2 => ?_, by rw [Array.size_set!]; omega⟩⟩
      rw [hset _ (by omega)]; exact he.run i h1 (by omega)
    · have hso : Start ptn level j := by
        rcases hsj with h0 | h0
        · exact .inl h0
        · right; rw [hset _ (by omega)] at h0; exact h0
      obtain ⟨e, hpe, hje⟩ := h j hj hso
      have hout : k < j ∨ e < k := by
        rcases Nat.lt_or_gt_of_ne hjc with hlt | hgt
        · have := hje.apart hs hlt; omega
        · have := he.apart hso hgt; omega
      refine ⟨e, by rw [Logic.upd_ne _ _ hjk, Logic.upd_ne _ _ hjc]; exact hpe,
        ⟨hje.le, ?_, fun i h1 h2 => ?_, by rw [Array.size_set!]; exact hje.size⟩⟩
      · rw [hset _ (by have := hje.le; omega)]; exact hje.stop
      · rw [hset _ (by omega)]; exact hje.run i h1 h2

/-- The upper part of an `int` array from element `k`, as an array of its own. -/
theorem _root_.NautyVerified.Logic.ArrayAt.upper {m : mem} {b : block} {bv : Nat → val} {cap k n : Nat}
    (h : ArrayAt m .Mint32 b 0 bv cap) (hk : k + n ≤ cap) :
    ArrayAt m .Mint32 b (4 * (k : Int)) (fun j => bv (k + j)) n := by
  have hel : ∀ j : Nat, elemOfs .Mint32 (4 * (k : Int)) j = elemOfs .Mint32 0 (k + j) := fun j => by
    have h4 : csize .Mint32 = 4 := rfl
    simp only [elemOfs, h4]; congr 1; push_cast; omega
  have h4 : csize .Mint32 = 4 := rfl
  refine ⟨by omega, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := h.fits; rw [h4] at this ⊢; omega
  · rw [hel]; exact h.load _ (by omega)
  · rw [hel]; exact h.writable _ (by omega)

/-- Two descriptions of the same upper part agree. -/
theorem _root_.NautyVerified.Logic.ArrayAt.upper_eq {m : mem} {b : block} {bv pv : Nat → val} {cap k n j : Nat}
    (h : ArrayAt m .Mint32 b 0 bv cap) (hp : ArrayAt m .Mint32 b (4 * (k : Int)) pv n)
    (hj : j < n) (hk : k + n ≤ cap) : bv (k + j) = pv j := by
  have h1 := (h.upper hk).load j hj
  have h2 := hp.load j hj
  rw [h1] at h2
  exact Option.some.inj h2

/-- `bucket + (n + 2)`. -/
theorem eval_pospE {e : env} {le : temp_env} {m : mem} {b : block} {n : Nat}
    (hge : PTree.get dense.id.«naugraph:bucket» e = none) {bg : block}
    (hg : Genv.find_symbol ge.genv_genv dense.id.«naugraph:bucket» = some bg)
    (hp : Mem.load .Mint64 m bg (zOfInt 0) = some (.Vptr b Ptrofs.zero))
    (hn : PTree.get dense.id.n le = some (.Vint (ir n))) (hnl : n < 1073741824) :
    Exec.evalExpr ge e le m pospE = some (.Vptr b (pospOfs n)) := by
  simp only [pospE, tv, Exec.evalExpr, Exec.lvalOfVar, hge, hg, hn]
  simp only [typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode, Mem.loadv, Mptr_eq,
    show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp, ir_add]
  have := add_ptrTo Ptrofs.zero (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) (n + 2) (by omega)
  rw [show ((n : Int) + 2) = ((n + 2 : Nat) : Int) by push_cast; rfl, this]
  rfl

/-- Store through a pointer `p` to element `k` of an `int` array at base `0`: element
`k + c` of the whole array. -/
theorem wp_storeW {xi : ExternalCalls} {f : function} {Q : Post} {e : env} {le : temp_env}
    {m : mem} {bo : block} {ofs : ptrofs} {vals : Nat → val} {N k : Nat}
    (harr : ArrayAt m .Mint32 bo 0 vals N) (hN : N < 2147483648)
    (hofs : intOfZ (Ptrofs.unsigned ofs) = 4 * (k : Int))
    (p : Common.AST.ident) (hp : PTree.get p le = some (.Vptr bo ofs))
    (a : expr) (c : Nat) (hc : k + c < N)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (x : Int) (hrhs : Exec.evalExpr ge e le m rhs = some (.Vint (ir x)))
    (hrty : typeof rhs = tint)
    (hQ : ∀ m', ArrayAt m' .Mint32 bo 0 (upd vals (k + c) (.Vint (ir x))) N →
      Unch m m' (· = bo) → Alloc.KeepA m m' → Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (.Ederef (.Ebinop .Oadd (.Etempvar p (tptr tint)) a (tptr tint)) tint) rhs)
      Q e le m := by
  have hup := harr.upper (k := k) (n := N - k) (by omega)
  rw [← hofs] at hup
  have h4 : csize .Mint32 = 4 := rfl
  have hel : elemOfs .Mint32 (intOfZ (Ptrofs.unsigned ofs)) c = elemOfs .Mint32 0 (k + c) := by
    simp only [elemOfs, h4, hofs]; congr 1; push_cast; omega
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint (ir x)) rfl
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hrhs, hrty]
  simp only [typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode]
  show match Mem.store .Mint32 m bo (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 e le m' | none => False
  rw [addr_int_at ofs hup (c := c) (by omega) (by omega), hel, hst]
  exact hQ m' harr' (Unch.store hst rfl) (Alloc.KeepA.storeArr harr hst)

open CellList in
/-- The window scan's record of the cell `[cell1, cell2]` so far: below `c1` every start has
its end at `pu`, from `c1` to `cell2` the old cell's run is intact. -/
structure ScanPos (ptn : Array Nat) (level cell1 cell2 c1 : Nat) (pu : Nat → val) : Prop where
  run : ∀ i, c1 ≤ i → i < cell2 → level < ptn[i]!
  stop : ptn[cell2]! ≤ level
  size : cell2 < ptn.size
  done : ∀ c, cell1 ≤ c → c < c1 → Start ptn level c → ∃ e : Nat, pu c = .Vint (ir (e : Int)) ∧
    IsEnd ptn level c e ∧ e < c1

open CellList in
theorem ScanPos.init {ptn : Array Nat} {level cell1 cell2 : Nat} {pu : Nat → val}
    (h : IsEnd ptn level cell1 cell2) : ScanPos ptn level cell1 cell2 cell1 pu :=
  ⟨h.run, h.stop, h.size, fun _ h1 h2 => absurd h2 (by omega)⟩

open CellList in
/-- One group `[c1, c2)`: `ptn[c2 - 1] := level` if `c2 ≤ cell2`, and `pu[c1] := c2 - 1`. -/
theorem ScanPos.step {ptn : Array Nat} {level cell1 cell2 c1 c2 : Nat} {pu : Nat → val}
    (h : ScanPos ptn level cell1 cell2 c1 pu) (h1 : cell1 ≤ c1) (h12 : c1 < c2)
    (h2 : c2 ≤ cell2 + 1) :
    ScanPos (if c2 ≤ cell2 then ptn.set! (c2 - 1) level else ptn) level cell1 cell2 c2
      (upd pu c1 (.Vint (ir ((c2 - 1 : Nat) : Int)))) := by
  have hsz := h.size
  -- the new partition agrees with the old one off `c2 - 1`, and is `≤ level` at `c2 - 1`
  have hoff : ∀ i, i ≠ c2 - 1 → (if c2 ≤ cell2 then ptn.set! (c2 - 1) level else ptn)[i]! = ptn[i]! :=
    fun i hi => by
      split
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi)]
      · rfl
  have hat : (if c2 ≤ cell2 then ptn.set! (c2 - 1) level else ptn)[c2 - 1]! ≤ level := by
    split
    · rw [Array.getElem!_set!_self _ _ _ (by omega)]; exact Nat.le_refl _
    · rw [show c2 - 1 = cell2 by omega]; exact h.stop
  have hsz' : (if c2 ≤ cell2 then ptn.set! (c2 - 1) level else ptn).size = ptn.size := by
    split
    · exact Array.size_set! ..
    · rfl
  refine ⟨fun i hi1 hi2 => by rw [hoff i (by omega)]; exact h.run i (by omega) hi2,
    by
      by_cases hc : c2 ≤ cell2
      · rw [hoff cell2 (by omega)]; exact h.stop
      · rw [if_neg hc]; exact h.stop, by rw [hsz']; exact hsz, fun c hc1 hc2 hst => ?_⟩
  by_cases hcc : c < c1
  · have hst0 : Start ptn level c := by
      rcases hst with h0 | h0
      · exact .inl h0
      · right; rw [hoff _ (by omega)] at h0; exact h0
    obtain ⟨e, hpe, hie, hec⟩ := h.done c hc1 hcc hst0
    refine ⟨e, by rw [Logic.upd_ne _ _ (by omega)]; exact hpe, ⟨hie.le, ?_, fun i i1 i2 => ?_, ?_⟩,
      by omega⟩
    · rw [hoff _ (by omega)]; exact hie.stop
    · rw [hoff _ (by omega)]; exact hie.run i i1 i2
    · rw [hsz']; exact hie.size
  · by_cases hce : c = c1
    · subst hce
      refine ⟨c2 - 1, by rw [Logic.upd_same], ⟨by omega, hat, fun i i1 i2 => ?_, by rw [hsz']; omega⟩,
        by omega⟩
      rw [hoff _ (by omega)]; exact h.run i i1 (by omega)
    · exfalso
      rcases hst with h0 | h0
      · omega
      · rw [hoff _ (by omega)] at h0
        have := h.run (c - 1) (by omega) (by omega)
        omega

open CellList in
/-- A cell `[cell1, cell2]` redone: `ptn` and the ends `pv'` may change on the cell only, and
on the cell every start has its end at `pv'`. -/
theorem PospOk.cell {pv pv' : Nat → val} {ptn ptn' : Array Nat} {level n cell1 cell2 : Nat}
    (h : PospOk pv ptn level n) (hs : Start ptn level cell1)
    (hsz : ptn'.size = ptn.size)
    (hpt : ∀ i, (i < cell1 ∨ cell2 ≤ i) → ptn'[i]! = ptn[i]!)
    (hpv : ∀ c, c < n → (c < cell1 ∨ cell2 < c) → pv' c = pv c)
    (hin : ∀ c, cell1 ≤ c → c ≤ cell2 → Start ptn' level c →
      ∃ e : Nat, pv' c = .Vint (ir (e : Int)) ∧ IsEnd ptn' level c e) :
    PospOk pv' ptn' level n := by
  intro c hcn hst
  by_cases hc1 : c < cell1
  · have hst0 : Start ptn level c := by
      rcases hst with h0 | h0
      · exact .inl h0
      · right; rw [hpt _ (.inl (by omega))] at h0; exact h0
    obtain ⟨e, hpe, hie⟩ := h c hcn hst0
    have hec := hie.apart hs hc1
    refine ⟨e, by rw [hpv c hcn (.inl hc1)]; exact hpe, ⟨hie.le, ?_, fun i i1 i2 => ?_, ?_⟩⟩
    · rw [hpt _ (.inl hec)]; exact hie.stop
    · rw [hpt _ (.inl (by omega))]; exact hie.run i i1 i2
    · rw [hsz]; exact hie.size
  · by_cases hc2 : c ≤ cell2
    · exact hin c (by omega) hc2 hst
    · have hst0 : Start ptn level c := by
        rcases hst with h0 | h0
        · exact .inl h0
        · right; rw [hpt _ (.inr (by omega))] at h0; exact h0
      obtain ⟨e, hpe, hie⟩ := h c hcn hst0
      refine ⟨e, by rw [hpv c hcn (.inr (by omega))]; exact hpe, ⟨hie.le, ?_, fun i i1 i2 => ?_, ?_⟩⟩
      · rw [hpt _ (.inr (by have := hie.le; omega))]; exact hie.stop
      · rw [hpt _ (.inr (by omega))]; exact hie.run i i1 i2
      · rw [hsz]; exact hie.size

end NautyVerified.Proofs.Refine
