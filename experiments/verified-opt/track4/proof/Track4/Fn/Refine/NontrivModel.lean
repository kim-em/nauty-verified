import Track4.Fn.Refine.NontrivCount
import NautyVerified.Spec.CountWin
import NautyVerified.Spec.NtcPlace

/-!
# The nontrivial pass: the model side

Pure facts about HexGraphIso's `nontrivialCell` and `refineNontrivial.go` the machine proof uses:
the neighbour counts (`countsOf`) as the popcount loops compute them, the count window's
extrema and multiplicities (`NautyVerified.Spec.pmin`/`pmax`/`pmult`), and the cell walk.
-/

namespace Track4.Fn.RefineP

open Hex.GraphIso.Nauty (VSet RefineSt popCount countsOf nontrivialCell cells cellEnd)
open NautyVerified.Spec (SetRep pmin pmax pmult)

theorem nt_countsOf_length {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (lab : Array Nat) (ws : VSet n) (c1 c2 : Nat) :
    (countsOf ctx lab ws c1 c2).length = c2 + 1 - c1 := by
  simp [countsOf]

theorem nt_countsOf_get {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (lab : Array Nat) (ws : VSet n) {c1 c2 o : Nat}
    (ho : o < c2 + 1 - c1) :
    (countsOf ctx lab ws c1 c2)[o]! = ws.cardInter ctx.g[lab[c1 + o]!]! := by
  rw [getElem!_pos _ o (by rw [nt_countsOf_length]; exact ho)]
  simp [countsOf]

theorem nt_cardInter_le {n : Nat} (s t : VSet n) : s.cardInter t ≤ n := by
  rw [Hex.GraphIso.Nauty.VSet.cardInter_eq]; exact Hex.GraphIso.Nauty.VSet.card_le _

/-- The popcount loop's sum over member `v`'s row and the splitter words is `v`'s count. -/
theorem nt_ntSum_count {n M : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (gw : Nat → BitVec 64) (ws : Nat → BitVec 64)
    (W : VSet n) (v : Nat) (hrow : SetRep (fun w => gw (M * v + w)) M ctx.g[v]!)
    (hws : SetRep ws M W) :
    ntSum (fun u => gw (M * v + u)) ws M = W.cardInter ctx.g[v]! := by
  rw [ntSum, nt_cardInter_words hrow hws, Hex.GraphIso.Nauty.VSet.cardInter_comm]

/-! ## The count window -/

/-- One member-loop step on the bucket array: the window grows to the new extrema (the
cells it gains are zeroed by the memsets) and the new count's bucket is bumped. -/
theorem nt_bucket_step {cs : List Nat} {k : Nat} (hk : k + 1 < cs.length) (bk : Nat → Int)
    (hin : ∀ v, pmin cs k ≤ v → v ≤ pmax cs k → bk v = (pmult cs k v : Int))
    (bk' : Nat → Int)
    (hz : ∀ v, pmin cs (k + 1) ≤ v → v ≤ pmax cs (k + 1) → (v < pmin cs k ∨ pmax cs k < v) →
      bk' v = 0)
    (hkeep : ∀ v, pmin cs k ≤ v → v ≤ pmax cs k → bk' v = bk v) :
    ∀ v, pmin cs (k + 1) ≤ v → v ≤ pmax cs (k + 1) →
      upd bk' cs[k + 1]! (bk' cs[k + 1]! + 1) v = (pmult cs (k + 1) v : Int) := by
  intro v h1 h2
  rw [NautyVerified.Spec.pmult_succ hk]
  have hval : bk' v = (pmult cs k v : Int) := by
    by_cases hio : pmin cs k ≤ v ∧ v ≤ pmax cs k
    · rw [hkeep v hio.1 hio.2, hin v hio.1 hio.2]
    · have hout : v < pmin cs k ∨ pmax cs k < v := by omega
      rw [hz v h1 h2 hout, NautyVerified.Spec.pmult_out (cs := cs) (k := k) (by omega) v hout]
      rfl
  generalize cs[k + 1]! = c
  unfold upd
  by_cases hv : v = c
  · subst hv; rw [if_pos rfl, if_pos rfl, hval]; push_cast; rfl
  · rw [if_neg hv, if_neg (Ne.symm hv), hval]; simp

/-! ## The cell walk -/

theorem nt_go_succ {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (ws : VSet n) (ptn0 : Array Nat)
    (F c : Nat) (st : RefineSt n) (hc : c < n) :
    Hex.GraphIso.Nauty.refineNontrivial.go ctx level ws (cells.go ptn0 level n (F + 1) c) st =
      Hex.GraphIso.Nauty.refineNontrivial.go ctx level ws
        (cells.go ptn0 level n F (cellEnd ptn0 level c + 1))
        (nontrivialCell ctx level ws c (cellEnd ptn0 level c) st) := by
  rw [cells.go, if_pos hc, Hex.GraphIso.Nauty.refineNontrivial.go]

theorem nt_go_ge {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (ws : VSet n) (ptn0 : Array Nat)
    (F c : Nat) (st : RefineSt n) (hc : n ≤ c) :
    Hex.GraphIso.Nauty.refineNontrivial.go ctx level ws (cells.go ptn0 level n F c) st = st := by
  cases F with
  | zero => rw [cells.go, Hex.GraphIso.Nauty.refineNontrivial.go]
  | succ F => rw [cells.go, if_neg (by omega), Hex.GraphIso.Nauty.refineNontrivial.go]

theorem nt_cell_self {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (ws : VSet n) (c : Nat)
    (st : RefineSt n) : nontrivialCell ctx level ws c c st = st := by
  simp [nontrivialCell]

/-- `cellEnd` only reads `ptn` from its start on. -/
theorem nt_cellEnd_go_congr (p q : Array Nat) (level : Nat) (hs : p.size = q.size) :
    ∀ f j, (∀ k, j ≤ k → p[k]! = q[k]!) →
      Hex.GraphIso.Nauty.cellEnd.go p level f j = Hex.GraphIso.Nauty.cellEnd.go q level f j
  | 0, j, _ => rfl
  | f + 1, j, h => by
    rw [Hex.GraphIso.Nauty.cellEnd.go, Hex.GraphIso.Nauty.cellEnd.go, h j (Nat.le_refl _)]
    split
    · exact nt_cellEnd_go_congr p q level hs f (j + 1) fun k hk => h k (by omega)
    · rfl

theorem nt_cellEnd_congr (p q : Array Nat) (level c : Nat) (hs : p.size = q.size)
    (h : ∀ k, c ≤ k → p[k]! = q[k]!) : cellEnd p level c = cellEnd q level c := by
  unfold cellEnd
  rw [hs]
  exact nt_cellEnd_go_congr p q level hs _ c h

end Track4.Fn.RefineP
