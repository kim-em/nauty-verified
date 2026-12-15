import Track4.Sp.Fn.Distvals.Loop

/-!
# `t3s_distvals`: pure facts

The model is gcc's (`NautyVerified.Proofs.Sparse.Distvals`: `edge`, `scan`, `outer`, `run`).
`t3s_distvals` differs from gcc's `distvals` in three ways, each covered here:

* the branchless edge step stores `QUEUE[tail] = k` and `dist[k] = (dist[k] = n ? next : dist[k])`
  unconditionally and adds `dist[k] = n` to the tail. `edge_dist`, `edge_tail`, `edge_q`: the
  result is `edge`'s, with the queue agreeing below the new tail (`QOk` only constrains the cells
  below the tail, so `QUEUE[tail]` is free);
* both edge steps stop at `tail = n`. `edge_full`, `scan_full`: once the tail is `n`, every vertex
  is seen and the rest of the scan is a no-op; the next `outer` state then stops (`stop_full`);
* `t3s_distvals` checks `Stop` at the loop head also on the first iteration (gcc tests `n = 1`
  apart); `run_stop` covers that.
-/

namespace Track4.Sp.Fn.Distvals.T3

open Track4 (upd)
open Track4.Sp.Fn.Distvals (distF QOk distF_get distF_set edge_t edge_f)
open NautyVerified.Proofs.Sparse.Distvals (St start edge scan row outer Stop run Good get_set
  run_stop run_succ)

section
variable {n : Nat} {g : Hex.GraphIso.Nauty.Sparse.Graph n} {next : Nat} {d qa : Array Nat}
  {t : Nat}

/-- With the tail at `n`, every vertex is seen: an edge changes nothing. -/
theorem edge_full (hG : Good n d qa n) {j : Nat} (hj : g.neighbor j < n) :
    edge g next (d, qa, n) j = (d, qa, n) := by
  have hd : ¬ d[g.neighbor j]! = n := fun hd => by have := hG.tlt hj hd; omega
  exact edge_f hd

/-- With the tail at `n`, a scan changes nothing. -/
theorem scan_full (hG : Good n d qa n) :
    ∀ (l : List Nat), (∀ j ∈ l, g.neighbor j < n) → scan g next (d, qa, n) l = (d, qa, n)
  | [], _ => rfl
  | j :: l, hl => by
    have e : scan g next (d, qa, n) (j :: l) = scan g next (edge g next (d, qa, n) j) l := rfl
    rw [e, edge_full hG (hl j (List.mem_cons_self ..))]
    exact scan_full hG l fun j hj => hl j (List.mem_cons_of_mem _ hj)

/-- The tail after an edge. -/
theorem edge_tail {j dw : Nat} (hdw : d[g.neighbor j]! = dw) :
    (edge g next (d, qa, t) j).2.2 = if dw = n then t + 1 else t := by
  by_cases h : dw = n
  · subst h; rw [edge_t hdw, if_pos rfl]
  · rw [edge_f (by rw [hdw]; exact h), if_neg h]

/-- `dist` after an edge: the branchless store `dist[k] = (dist[k] = n ? next : dist[k])`. -/
theorem edge_dist (hds : d.size = n) {j dw : Nat} (hj : g.neighbor j < n)
    (hdw : d[g.neighbor j]! = dw) (D : Nat → Int) :
    upd (distF n d D) (g.neighbor j) ((if dw = n then next else dw : Nat) : Int) =
      distF n (edge g next (d, qa, t) j).1 D := by
  by_cases h : dw = n
  · subst h; rw [edge_t hdw, if_pos rfl, distF_set hds hj]
  · rw [edge_f (by rw [hdw]; exact h), if_neg h]
    have e : ((dw : Nat) : Int) = distF n d D (g.neighbor j) := by rw [distF_get hj, hdw]
    rw [e, Track4.upd_self]

/-- The queue after an edge: the cells below the old tail are kept, and for a new vertex the
cell at the old tail holds it. Covers both the branchless (`QUEUE[tail] = k` always) and the
branchy step. -/
theorem edge_q (hqs : qa.size = n) (ht : t < n) {Qm Qm' : Nat → Int} (hQ : QOk Qm qa t)
    {j dw : Nat} (hdw : d[g.neighbor j]! = dw) (hkeep : ∀ p < t, Qm' p = Qm p)
    (hnew : dw = n → Qm' t = (g.neighbor j : Int)) :
    QOk Qm' (edge g next (d, qa, t) j).2.1 (edge g next (d, qa, t) j).2.2 := by
  by_cases h : dw = n
  · subst h
    rw [edge_t hdw]
    intro p hp
    simp only at hp ⊢
    rw [get_set (by omega)]
    by_cases hpt : p = t
    · subst hpt; rw [if_pos rfl]; exact hnew rfl
    · rw [if_neg (Ne.symm hpt), hkeep p (by omega)]; exact hQ p (by omega)
  · rw [edge_f (by rw [hdw]; exact h)]
    intro p hp; rw [hkeep p hp]; exact hQ p hp

end

/-- The state after a scan that reached `tail = n` stops. -/
theorem stop_full {n : Nat} (st : St) (fin : Array Nat × Array Nat × Nat) (hf : fin.2.2 = n) :
    Stop n ⟨fin.1, fin.2.1, st.head + 1, fin.2.2⟩ := Or.inl (by simp [hf])

/-- An unchanged `dist` value. -/
theorem upd_same {f : Nat → Int} {w : Nat} {v : Int} (h : f w = v) : upd f w v = f := by
  rw [← h, Track4.upd_self]

end Track4.Sp.Fn.Distvals.T3
