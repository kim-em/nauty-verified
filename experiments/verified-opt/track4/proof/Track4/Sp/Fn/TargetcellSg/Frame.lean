import Track4.Lib.SparseDispatch
import Track4.Sp.Fn.Calloc
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `targetcell_sg`: the frame, the prologue, the model's three cases

`targetcell_sg(g, lab, ptn, level, tc_level, digraph, hint, m, n)` (nausparse.c, chunk 52,
`0x409610`, `bestcell_sg` inlined). Frame (entry `rsp` `r`): six pushes (`Saved r vs`, `rbx` at
`r - 48` … `r15` at `r - 8`), `sub $0x48` (72 bytes of locals from `r - 120`, a byte list), and
below 32 bytes for a callee's return address and `nauty_zalloc`'s 24 (`targetcellSgD = 152`).

After the prologue (index 10): `rdi = g`, `r13 = lab`, `r12 = ptn`, `edx = level`,
`r8d = tc_level`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (TArgsS SgAt SgLoc NausparseAt HeapS targetcellSgD)

/-! ## The frame -/

/-- The 72 bytes of locals from `r - 120`. -/
def Loc (r : BitVec 64) (bs : List UInt8) : Mem 64 → Prop := Eq (bs.At (r - 120))

/-- The stack below the return address in the body: 32 bytes for a callee, the locals, the saved
registers, the return address; then `A`. -/
def TFr (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64) (A : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Owned 32 (r - 152) ⋆ (Loc r bs ⋆ (Saved r vs ⋆ (RetCell ra r ⋆ A)))

theorem reserve152 (r : BitVec 64) :
    Reserve 152 r = Owned 32 (r - 152) ⋆ (Owned 72 (r - 120) ⋆ Owned 48 (r - 48)) := by
  rw [Reserve, show (152 : Nat) = 32 + (72 + 48) from rfl, Owned.split 32 (72 + 48) _ (by omega),
    Owned.split 72 48 _ (by omega)]
  congr 2
  · congr 1; bv_omega
  · congr 2 <;> bv_omega

theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {A : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 152 r ⋆ A)) :
    ∃ bs vs, bs.length = 72 ∧ m =⋆ TFr r bs vs ra A := by
  rw [reserve152] at h
  have h' : m =⋆ Owned 48 (r - 48) ⋆ (Owned 72 (r - 120) ⋆ (Owned 32 (r - 152) ⋆
      (RetCell ra r ⋆ A))) := by ecancel
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h'
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 48) 6 m1 (by omega) h1
  obtain ⟨bs, hbl, hbs⟩ := Owned.elim h2
  refine ⟨bs, vs, hbl, ?_⟩
  have h3 : m =⋆ CellsAt 8 (r - 48) vs 6 ⋆ (Eq (bs.At (r - 120)) ⋆ (Owned 32 (r - 152) ⋆
      (RetCell ra r ⋆ A))) := ⟨m1, m2, hu, hd, hvs, hbs⟩
  simp only [TFr, Loc, Saved]
  rw [show (Owned 32 (r - 152) ⋆ (Eq (bs.At (r - 120)) ⋆ (CellsAt 8 (r - 48) vs 6 ⋆
    (RetCell ra r ⋆ A)))) = (CellsAt 8 (r - 48) vs 6 ⋆ (Eq (bs.At (r - 120)) ⋆ (Owned 32 (r - 152) ⋆
      (RetCell ra r ⋆ A)))) by ac_rfl]
  exact h3

/-- Back to the caller's view after the `ret`. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (hbl : bs.length = 72) (h : m =⋆ TFr r bs vs ra A) :
    m =⋆ Owned 8 r ⋆ (Reserve 152 r ⋆ A) := by
  rw [reserve152]
  unfold TFr Loc Saved at h
  have h' := sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => (⟨bs, hbl, h⟩ : Owned 72 _ _))
    (fun _ h => sep_mono (fun m' h => CellsAt.owned 8 _ vs 6 m' (by omega) h)
      (fun _ h => sep_mono (fun _ h => (⟨_, Int.toBytes_length _ _, h⟩ : Owned 8 r _))
        (fun _ h => h) h) h) h) h
  have h'' : m =⋆ Owned 32 (r - 152) ⋆ (Owned 72 (r - 120) ⋆ (Owned 48 (r - 48) ⋆
      (Owned 8 r ⋆ A))) := h'
  rw [show (Owned 8 r ⋆ ((Owned 32 (r - 152) ⋆ (Owned 72 (r - 120) ⋆ Owned 48 (r - 48))) ⋆ A)) =
    (Owned 32 (r - 152) ⋆ (Owned 72 (r - 120) ⋆ (Owned 48 (r - 48) ⋆ (Owned 8 r ⋆ A)))) by
    ac_rfl]
  exact h''

theorem saved_load {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFr r bs vs ra A) {i : Nat} (hi : i < 6) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 48) i)) ⋆ F := by
  unfold TFr Saved at h
  rw [show (Owned 32 (r - 152) ⋆ (Loc r bs ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (RetCell ra r ⋆ A)))) =
    (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 32 (r - 152) ⋆ (Loc r bs ⋆ (RetCell ra r ⋆ A)))) by
    ac_rfl] at h
  exact CellsAt.load h hi

theorem saved_store {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFr r bs vs ra A) {i : Nat} (hi : i < 6) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 48) i) (v : Int) :
    m.storeInt a 8 v =⋆ TFr r bs (upd vs i v) ra A := by
  subst ha
  unfold TFr Saved at h ⊢
  have e : ∀ ws : Nat → Int, (Owned 32 (r - 152) ⋆ (Loc r bs ⋆ (CellsAt 8 (r - 48) ws 6 ⋆
      (RetCell ra r ⋆ A)))) =
      (CellsAt 8 (r - 48) ws 6 ⋆ (Owned 32 (r - 152) ⋆ (Loc r bs ⋆ (RetCell ra r ⋆ A)))) :=
    fun _ => by ac_rfl
  rw [e] at h ⊢
  exact CellsAt.store h hi v

theorem ret_load {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFr r bs vs ra A) : ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold TFr at h
  rw [show (Owned 32 (r - 152) ⋆ (Loc r bs ⋆ (Saved r vs ⋆ (RetCell ra r ⋆ A)))) =
    (RetCell ra r ⋆ (Owned 32 (r - 152) ⋆ (Loc r bs ⋆ (Saved r vs ⋆ A)))) by ac_rfl] at h
  exact ⟨_, h⟩

/-- A part of the arguments to the front, the frame behind. -/
theorem TFr.pull {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A X B : Mem 64 → Prop} (h : A = X ⋆ B) :
    TFr r bs vs ra A = X ⋆ TFr r bs vs ra B := by
  rw [h]; unfold TFr; ac_rfl

/-! ## The model's three cases -/

/-- The hint starts a nontrivial cell (the first test of HexGraphIso's `targetcell`). -/
def HintOK (ptnv : Array Nat) (level : Nat) (hint : Int) : Prop :=
  hint ≥ 0 ∧ ptnv[hint.toNat]! > level ∧ (hint == 0 ∨ ptnv[hint.toNat - 1]! ≤ level)

theorem targetcell_hint {n : Nat} (g : Hex.GraphIso.Nauty.Sparse.Graph n) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (hint : Int) (h : HintOK ptnv level hint) :
    Hex.GraphIso.Nauty.Sparse.targetcell g labv ptnv level tcLevel hint = hint.toNat := by
  unfold HintOK at h; unfold Hex.GraphIso.Nauty.Sparse.targetcell
  rw [if_pos (by simpa [and_assoc] using h)]

theorem targetcell_best {n : Nat} (g : Hex.GraphIso.Nauty.Sparse.Graph n) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (hint : Int) (h : ¬ HintOK ptnv level hint) (hl : level ≤ tcLevel) :
    Hex.GraphIso.Nauty.Sparse.targetcell g labv ptnv level tcLevel hint =
      Hex.GraphIso.Nauty.Sparse.bestcell g labv ptnv level := by
  unfold HintOK at h; unfold Hex.GraphIso.Nauty.Sparse.targetcell
  rw [if_neg (by simpa [and_assoc] using h), if_pos hl]

theorem find_range (p : Nat → Bool) : ∀ (n k : Nat), k < n → (∀ y < k, p y = false) →
    p k = true → (List.range n).find? p = some k
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, k, hk, hy, hp => by
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge k n with h | h
    · rw [find_range p n k h hy hp]; rfl
    · obtain rfl : k = n := by omega
      rw [List.find?_eq_none.mpr (fun x hx => by
        rw [List.mem_range] at hx; simp [hy x hx])]
      simp [hp]

theorem targetcell_scan {n : Nat} (g : Hex.GraphIso.Nauty.Sparse.Graph n) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (hint : Int) (h : ¬ HintOK ptnv level hint) (hl : tcLevel < level)
    (k : Nat) (hk : k ≤ n) (hy : ∀ y, y < k → ptnv[y]! ≤ level) (hkk : k < n → level < ptnv[k]!) :
    Hex.GraphIso.Nauty.Sparse.targetcell g labv ptnv level tcLevel hint =
      if k < n then k else 0 := by
  unfold HintOK at h; unfold Hex.GraphIso.Nauty.Sparse.targetcell
  rw [if_neg (by simpa [and_assoc] using h), if_neg (by omega)]
  by_cases hkn : k < n
  · rw [if_pos hkn, find_range _ n k hkn (fun y hy' => by simp; exact hy y hy')
      (by simp; exact hkk hkn)]
    rfl
  · rw [if_neg hkn, List.find?_eq_none.mpr (fun x hx => by
      rw [List.mem_range] at hx; simp; exact hy x (by omega))]
    rfl

end Track4.Sp.Fn.TargetcellSg
