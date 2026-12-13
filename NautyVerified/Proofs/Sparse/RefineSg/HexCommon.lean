import NautyVerified.Proofs.Sparse.RefineSg.HexStack
import NautyVerified.Proofs.Sparse.RefineSg.HexStarts
import NautyVerified.Proofs.Sparse.RefineSg.HexSet

/-!
# Shared facts for the splitter passes

Array updates, `LR` (the model's `lab` holding an array on `[0, n)`), the queue push
(`enqueue_rep`, with the queue's room `queue_room`) and the cell-start and `ptn` writes.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty.Sparse (RefineSt Graph CellQueue)
open NautyVerified.Spec (SetRep)

variable {n : Nat}

theorem length_le_of_nodup {l : List Nat} (hd : l.Nodup) (hb : ∀ x ∈ l, x < n) : l.length ≤ n := by
  have hp : l.Perm ((List.range n).filter (fun x => decide (x ∈ l))) := by
    apply (List.perm_ext_iff_of_nodup hd (List.nodup_range.filter _)).mpr
    intro x
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => ⟨hb x h, h⟩, fun h => h.2⟩
  rw [hp.length_eq]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- A nodup list of naturals below `n` missing some `k < n` is shorter than `n`. -/
theorem length_lt_of_nodup {l : List Nat} (hd : l.Nodup) (hb : ∀ x ∈ l, x < n) {k : Nat} (hk : k < n)
    (hn : k ∉ l) : l.length < n := by
  have := length_le_of_nodup (n := n) (l := k :: l) (List.nodup_cons.mpr ⟨hn, hd⟩) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hk
    · exact hb x hx)
  simp at this
  omega

theorem getElem!_push_lt (a : Array Nat) (x : Nat) {i : Nat} (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega), getElem!_pos a i hi, Array.getElem_push_lt]

theorem getElem!_push_eq (a : Array Nat) (x : Nat) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp)]; simp

theorem getElem!_set!_eq (a : Array Nat) {i : Nat} (x : Nat) (hi : i < a.size) : (a.set! i x)[i]! = x :=
  Array.getElem!_set!_self a i x hi

theorem getElem!_set!_ne (a : Array Nat) {i j : Nat} (x : Nat) (h : j ≠ i) : (a.set! i x)[j]! = a[j]! :=
  Array.getElem!_set!_ne a i j x (Ne.symm h)

/-- `lab` holds `x` on `[0, n)`. -/
def LR (n : Nat) (lab : Nat → Int) (x : Array Nat) : Prop := ∀ i < n, lab i = (x[i]! : Int)

theorem LR.set {lab : Nat → Int} {x : Array Nat} (h : LR n lab x) {i : Nat} (hi : i < x.size) (v : Nat) :
    LR n (upd lab i (v : Int)) (x.set! i v) := by
  intro j hj
  rw [upd_apply]
  by_cases e : j = i
  · subst e; rw [if_pos rfl, getElem!_set!_eq _ _ hi]
  · rw [if_neg e, getElem!_set!_ne _ _ e, h j hj]

/-- A queue holding cell starts has room for a vertex not active. -/
theorem queue_room {ptn : Array Nat} {level : Nat} {active : Hex.GraphIso.Nauty.VSet n} {queue : Array Nat}
    (h : CellQueue ptn level active queue) {x : Nat} (hx : x < n) (hf : active.mem x = false) :
    queue.size < n := by
  have := length_lt_of_nodup h.set.nodup (fun v hv => h.set.bound hv) hx
    (fun hm => by rw [(h.set.mem x).mp hm] at hf; exact Bool.noConfusion hf)
  simpa using this

/-- The state after a successful `enqueue`. -/
def enqSt (s : St) (x : Nat) : St :=
  { s with active := addElt s.active x, act := upd s.act s.nactive (x : Int), nactive := s.nactive + 1 }

/-- `NV_SGADD(x); act[nactive++] = x;` is HexGraphIso's queue push. -/
theorem enqueue_rep {P : Par} {s : St} {t : RefineSt n} (hc : Corr P s t) (hn : P.n = n) {x : Nat}
    (hx : x < n) (hq : t.queue.size < n) :
    enqueue P s x = some (enqSt s x) ∧ Corr P (enqSt s x) (t.push x) := by
  refine ⟨by unfold enqueue; rw [if_pos (by rw [hc.nactive, hn]; exact hq)]; rfl, ⟨hc.lab, hc.ptn,
    setRep_addElt hc.active hx, by simp [enqSt, RefineSt.push, hc.nactive], fun i hi => ?_, hc.numcells,
    hc.longcode⟩⟩
  simp only [enqSt, RefineSt.push, Array.size_push] at hi ⊢
  rw [upd_apply, hc.nactive]
  by_cases e : i = t.queue.size
  · subst e; rw [if_pos rfl, getElem!_push_eq]
  · rw [if_neg e, getElem!_push_lt _ _ (by omega), hc.queue i (by omega)]

/-- A cell-start write. -/
theorem cst_set {cst : Nat → Int} {st : Array Nat} (h : ∀ v < n, cst v = (st[v]! : Int))
    (hs : st.size = n) {x : Nat} (hx : x < n) (y : Nat) :
    ∀ v < n, upd cst x (y : Int) v = ((st.set! x y)[v]! : Int) := by
  intro v hv
  rw [upd_apply]
  by_cases e : v = x
  · subst e; rw [if_pos rfl, getElem!_set!_eq _ _ (by omega)]
  · rw [if_neg e, getElem!_set!_ne _ _ e, h v hv]

end NautyVerified.Sparse.RefineSg
