import Track4.Sp.Fn.T3Targetcell.PureScan

/-!
# `t3s_targetcell`'s model: one cell's count

* `n0_sim`: N0 (`n0Loop`) skips singleton neighbours; at the first nonsingleton one, `hitL`
  from all-zero hits has hit it once and listed it.
* `nLoop_sim`: the run count. At the head of N, with `H`/`L` the hits and the list `hitL` has
  after the neighbours seen, `HITS[x] = H[x]` for the cells `x ≠ cur`, `HITS[cur] + run = H[cur]`
  (`1 ≤ run ≤ H[cur]`), and `STACK[0 .. hc) = L` (design §4.3, §6.11).
* `hitPhase_sim`: after the flush, `HITS = H` on the cells and `STACK = L`.
* `kLoop_sim`: the stack pass is `listStep` over the list.
* `count_sim`: from `HITS = 0` on the cells, the count is `joins`'s (`list_joins`), and `HITS` is
  `0` on the cells again; every other `work3` entry is unchanged or a cell index (below `n`).
-/

namespace Track3.SpTargetcell

open Hex.GraphIso.Nauty (cellEnd)
open Hex.GraphIso.Nauty.Sparse (Graph)
open NautyVerified.Proofs.Sparse.Bestcell
open Track4.Sp.Fn.TargetcellSg.JP (offLe offLast nbLt degLe)

theorem i32_id {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : i32 x = x := by
  unfold i32
  rw [BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

section
variable {n : Nat} {G : Hex.SparseGraph n} {lab ptn : Array Nat} {level : Nat} {P : Par}

/-- The cell index a neighbour entry reads, as the model reads it. -/
theorem nb_cell (h : Inputs G lab ptn level P) {c : Cells} {w2 : Nat → Int}
    (W2 : ∀ v < n, w2 v = (c.nntcell[v]! : Int)) {p : Nat} (hp : p < G.neighbors.size) :
    w2 (P.e p).toNat = (c.nntcell[(Graph.ofGraph G).neighbor p]! : Int) := by
  rw [h.eEq p hp, Int.toNat_natCast, W2 _ (nbLt G hp)]

/-- N0 against `hitL` from all-zero hits. -/
theorem n0_sim (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c) {w2 : Nat → Int}
    (W2 : ∀ v < n, w2 v = (c.nntcell[v]! : Int)) {H : Array Nat} (hz : ∀ k : Nat, H[k]! = 0)
    (hs : H.size = c.starts.size) :
    ∀ t p, p + t ≤ G.neighbors.size →
      match n0Loop P w2 t p with
      | none => (List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, []) = (H, [])
      | some (x, t', p') => ∃ y : Nat, x = (y : Int) ∧ y < c.starts.size ∧ p' + t' = p + t ∧ p < p' ∧
          (List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, []) =
            (List.range' p' t').foldl (hitL (Graph.ofGraph G) c.nntcell) (H.set! y 1, [y]) := by
  intro t
  induction t with
  | zero => intro p _; rfl
  | succ t ih =>
    intro p hp
    have hpn : p < G.neighbors.size := by omega
    have hnb := nbLt G hpn
    rw [n0Loop]
    try dsimp only
    rw [nb_cell h W2 hpn, h.n_eq, List.range'_succ, List.foldl_cons]
    generalize hx : c.nntcell[(Graph.ofGraph G).neighbor p]! = x
    by_cases hxn : x = n
    · rw [if_neg (by rw [hxn]; exact fun e => e rfl)]
      have e : hitL (Graph.ofGraph G) c.nntcell (H, []) p = (H, []) := by
        unfold hitL; dsimp only; rw [hx, ite_eq_right (by simp [hxn])]
      rw [e]
      have := ih (p + 1) (by omega)
      generalize n0Loop P w2 t (p + 1) = r at this ⊢
      rcases r with _ | ⟨x, t', p'⟩
      · exact this
      · obtain ⟨y, a, b, c, d, e⟩ := this
        exact ⟨y, a, b, by omega, by omega, e⟩
    · rw [if_pos (by exact_mod_cast hxn)]
      have hxK : x < c.starts.size := by
        rcases hg.idx _ hnb with e | e
        · rw [hx] at e; exact absurd e hxn
        · rw [← hx]; exact e
      have e : hitL (Graph.ofGraph G) c.nntcell (H, []) p = (H.set! x 1, [x]) := by
        unfold hitL; dsimp only; rw [hx, ite_eq_left (by simp [hxn]), hz x]; simp
      refine ⟨x, rfl, hxK, by omega, by omega, ?_⟩
      rw [e]

/-- The run count (N) against `hitL`. -/
theorem nLoop_sim (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c)
    (hK : 2 * c.starts.size ≤ n) {w2 : Nat → Int} (W2 : ∀ v < n, w2 v = (c.nntcell[v]! : Int)) :
    ∀ (t p : Nat) (w3 : Nat → Int) (cur run : Nat) (H : Array Nat) (L : List Nat),
      p + t ≤ G.neighbors.size → H.size = c.starts.size → cur < c.starts.size →
      (∀ x < c.starts.size, x ≠ cur → w3 x = (H[x]! : Int)) →
      w3 cur + (run : Int) = (H[cur]! : Int) → 1 ≤ run → run ≤ H[cur]! →
      (∀ i < L.length, w3 (n / 2 + i) = (L[i]! : Int)) → (∀ x : Nat, H[x]! + t < 2 ^ 31) →
      (∀ x ∈ L, x < c.starts.size) →
      ∃ (w3' : Nat → Int) (cur' run' : Nat),
        nLoop P w2 t p w3 L.length (cur : Int) run =
          (w3', ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).2.length,
            (cur' : Int), run') ∧
        cur' < c.starts.size ∧
        (∀ x < c.starts.size, x ≠ cur' → w3' x =
          (((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).1[x]! : Int)) ∧
        w3' cur' + (run' : Int) =
          (((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).1[cur']! : Int) ∧
        (∀ i < ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).2.length,
          w3' (n / 2 + i) =
            (((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).2[i]! : Int)) ∧
        (∀ x ∈ ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).2,
          x < c.starts.size) ∧
        ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).1.size =
          c.starts.size ∧
        (∀ x : Nat, ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).1[x]! <
          2 ^ 31) ∧
        L.length ≤ ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).2.length ∧
        (∀ y, c.starts.size ≤ y → ¬ (n / 2 + L.length ≤ y ∧
          y < n / 2 + ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, L)).2.length) →
          w3' y = w3 y) := by
  intro t
  induction t with
  | zero =>
    intro p w3 cur run H L _ hs hc h3 hcur _ _ hl hb hm
    refine ⟨w3, cur, run, rfl, hc, h3, hcur, hl, hm, hs,
      fun x => by simp only [List.range'_zero, List.foldl_nil]; have := hb x; omega,
      Nat.le_refl _, fun _ _ _ => rfl⟩
  | succ t ih =>
    intro p w3 cur run H L hp hs hc h3 hcur hr1 hr2 hl hb hm
    have hpn : p < G.neighbors.size := by omega
    have hnb := nbLt G hpn
    rw [List.range'_succ, List.foldl_cons, nLoop]
    simp only
    rw [nb_cell h W2 hpn, h.n_eq]
    generalize hx : c.nntcell[(Graph.ofGraph G).neighbor p]! = x
    by_cases hxn : x = n
    · rw [if_pos (by rw [hxn])]
      have e : hitL (Graph.ofGraph G) c.nntcell (H, L) p = (H, L) := by
        unfold hitL; dsimp only; rw [hx, ite_eq_right (by simp [hxn])]
      rw [e]
      exact ih (p + 1) w3 cur run H L (by omega) hs hc h3 hcur hr1 hr2 hl
        (fun y => by have := hb y; omega) hm
    rw [if_neg (by exact_mod_cast hxn)]
    have hxK : x < c.starts.size := by
      rcases hg.idx _ hnb with e | e
      · rw [hx] at e; exact absurd e hxn
      · rw [← hx]; exact e
    have hxs : x < H.size := by omega
    have hH' : ∀ y, (H.set! x (H[x]! + 1))[y]! + t < 2 ^ 31 := fun y => by
      rw [get_set]; split
      · have := hb x; omega
      · have := hb y; omega
    have hs' : (H.set! x (H[x]! + 1)).size = c.starts.size := by rw [size_set, hs]
    by_cases hxc : x = cur
    · -- a repeated hit of `cur`: `++run`
      subst hxc
      rw [if_pos rfl]
      have e : hitL (Graph.ofGraph G) c.nntcell (H, L) p = (H.set! x (H[x]! + 1), L) := by
        unfold hitL; dsimp only; rw [hx, ite_eq_left (by simp [hxn]), ite_eq_right (by omega)]
      rw [e]
      have := ih (p + 1) w3 x (run + 1) (H.set! x (H[x]! + 1)) L (by omega) hs' hc
        (fun y hy hyx => by rw [get_set, ite_eq_right (fun e => hyx e.1.symm)]; exact h3 y hy hyx)
        (by rw [get_set, ite_eq_left ⟨rfl, hxs⟩]; push_cast; omega) (by omega)
        (by rw [get_set, ite_eq_left ⟨rfl, hxs⟩]; omega) hl hH' hm
      exact this
    · -- a hit of a new cell `x`: flush `run` into `HITS[cur]`, then `cur = x`, `run = 1`
      rw [if_neg (by exact_mod_cast hxc)]
      simp only [Int.toNat_natCast]
      have hbc := hb cur
      have hflush : i32 (w3 cur + (run : Int)) = (H[cur]! : Int) := by
        rw [hcur, i32_id (by omega) (by omega)]
      rw [hflush]
      have hw3x : upd w3 cur (H[cur]! : Int) x = (H[x]! : Int) := by
        simp only [upd]; rw [if_neg hxc]; exact h3 x hxK hxc
      rw [hw3x]
      have hne : ∀ i, n / 2 + i ≠ x := fun i => by omega
      have hnec : ∀ i, n / 2 + i ≠ cur := fun i => by omega
      by_cases hz : H[x]! = 0
      · rw [if_pos (by rw [hz]; rfl)]
        have e : hitL (Graph.ofGraph G) c.nntcell (H, L) p =
            (H.set! x (H[x]! + 1), L ++ [x]) := by
          unfold hitL; dsimp only; rw [hx, ite_eq_left (by simp [hxn]), ite_eq_left hz]
        rw [e]
        have := ih (p + 1) (upd (upd w3 cur (H[cur]! : Int)) (n / 2 + L.length) (x : Int)) x 1
          (H.set! x (H[x]! + 1)) (L ++ [x]) (by omega) hs' hxK
          (fun y hy hyx => by
            have hny : y ≠ n / 2 + L.length := by omega
            by_cases hyc : y = cur
            · subst hyc
              simp only [upd, get_set, hny, Ne.symm hyx, false_and, ↓reduceIte]
            · have := h3 y hy hyc
              simp only [upd, get_set, hny, hyc, Ne.symm hyx, false_and, ↓reduceIte]
              exact this)
          (by
            simp only [upd]
            rw [if_neg (hne _).symm, if_neg hxc, h3 x hxK hxc, get_set,
              ite_eq_left ⟨rfl, hxs⟩, hz]; rfl)
          (Nat.le_refl _) (by rw [get_set, ite_eq_left ⟨rfl, hxs⟩]; omega)
          (fun i hi => by
            simp only [upd, List.length_append, List.length_singleton] at hi ⊢
            rw [get_concat]
            by_cases hi' : i < L.length
            · rw [if_neg (by omega), ite_eq_left hi', if_neg (hnec i)]; exact hl i hi'
            · rw [if_pos (by omega), ite_eq_right hi', ite_eq_left (by omega)])
          hH' (fun y hy => by
            rcases List.mem_append.1 hy with hy | hy
            · exact hm y hy
            · rw [List.mem_singleton.1 hy]; exact hxK)
        obtain ⟨w3', cur', run', e1, e2, e3, e4, e5, e6, e7, e8, e10, e9⟩ := this
        simp only [List.length_append, List.length_singleton] at e1 e3 e4 e5 e9 e10
        refine ⟨w3', cur', run', e1, e2, e3, e4, e5, e6, e7, e8, by omega, fun y hy1 hy2 => ?_⟩
        rw [e9 y hy1 (by omega)]
        simp only [upd]
        rw [if_neg (by omega), if_neg (by omega)]
      · rw [if_neg (by exact_mod_cast hz)]
        have e : hitL (Graph.ofGraph G) c.nntcell (H, L) p = (H.set! x (H[x]! + 1), L) := by
          unfold hitL; dsimp only; rw [hx, ite_eq_left (by simp [hxn]), ite_eq_right hz]
        rw [e]
        have := ih (p + 1) (upd w3 cur (H[cur]! : Int)) x 1 (H.set! x (H[x]! + 1)) L
          (by omega) hs' hxK
          (fun y hy hyx => by
            by_cases hyc : y = cur
            · subst hyc
              simp only [upd, get_set, Ne.symm hyx, false_and, ↓reduceIte]
            · have := h3 y hy hyc
              simp only [upd, get_set, hyc, Ne.symm hyx, false_and, ↓reduceIte]
              exact this)
          (by
            simp only [upd]
            rw [if_neg hxc, h3 x hxK hxc, get_set, ite_eq_left ⟨rfl, hxs⟩]; push_cast; rfl)
          (Nat.le_refl _) (by rw [get_set, ite_eq_left ⟨rfl, hxs⟩]; omega)
          (fun i hi => by simp only [upd]; rw [if_neg (hnec i)]; exact hl i hi) hH' hm
        obtain ⟨w3', cur', run', e1, e2, e3, e4, e5, e6, e7, e8, e10, e9⟩ := this
        refine ⟨w3', cur', run', e1, e2, e3, e4, e5, e6, e7, e8, e10, fun y hy1 hy2 => ?_⟩
        rw [e9 y hy1 hy2]
        simp only [upd]
        rw [if_neg (by omega)]


/-- The hit pass (N0, first, N, flush) from all-zero hits: `hitL`'s hits on the cells, its list on
the stack, and nothing else of `work3` changed. -/
theorem hitPhase_sim (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c)
    (hK : 2 * c.starts.size ≤ n) {w2 : Nat → Int} (W2 : ∀ v < n, w2 v = (c.nntcell[v]! : Int))
    {w3 : Nat → Int} (W3 : ∀ x < c.starts.size, w3 x = 0) {H : Array Nat}
    (hH : Zero c.starts.size H) {t p : Nat} (hp : p + t ≤ G.neighbors.size)
    (ht : t < 2 ^ 30) :
    (hitPhase P w2 w3 t p).2 =
        ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2.length ∧
      (∀ x < c.starts.size, (hitPhase P w2 w3 t p).1 x =
        (((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).1[x]! : Int)) ∧
      (∀ i < ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2.length,
        (hitPhase P w2 w3 t p).1 (n / 2 + i) =
          (((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2[i]! : Int)) ∧
      (∀ x ∈ ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2,
        x < c.starts.size) ∧
      (∀ y, c.starts.size ≤ y → ¬ (n / 2 ≤ y ∧ y < n / 2 +
          ((List.range' p t).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2.length) →
        (hitPhase P w2 w3 t p).1 y = w3 y) := by
  have h0 := n0_sim h hg W2 hH.2 hH.1 t p hp
  unfold hitPhase
  rw [h.n_eq]
  generalize n0Loop P w2 t p = r at h0 ⊢
  rcases r with _ | ⟨x, t', p'⟩
  · simp only
    rw [h0]
    refine ⟨rfl, fun x hx => by simp [W3 x hx, hH.2 x], fun i hi => absurd hi (by simp),
      fun x hx => absurd hx (by simp), fun _ _ _ => by simp⟩
  obtain ⟨y, rfl, hyK, hpt, hpp, hF⟩ := h0
  simp only
  rw [hF]
  have hys : y < H.size := by rw [hH.1]; exact hyK
  have hne : ∀ i, n / 2 + i ≠ y := fun i => by omega
  have := nLoop_sim h hg hK W2 t' p' (upd w3 (n / 2) (y : Int)) y 1 (H.set! y 1) [y]
    (by omega) (by rw [size_set, hH.1]) hyK
    (fun x hx hxy => by
      simp only [upd]
      rw [if_neg (by omega), W3 x hx, get_set, ite_eq_right (fun e => hxy e.1.symm), hH.2 x]; rfl)
    (by
      have hny : y ≠ n / 2 := by omega
      simp only [upd, hny, ↓reduceIte, W3 y hyK, get_set, hys, and_self]; rfl)
    (Nat.le_refl _) (by rw [get_set, ite_eq_left ⟨rfl, hys⟩]; exact Nat.le_refl _)
    (fun i hi => by
      simp only [List.length_singleton] at hi
      have : i = 0 := by omega
      subst this
      simp [upd])
    (fun x => by rw [get_set]; split <;> (try rw [hH.2 x]) <;> omega)
    (fun x hx => by rw [List.mem_singleton.1 hx]; exact hyK)
  obtain ⟨w3', cur', run', e1, e2, e3, e4, e5, e6, e7, e8, e10, e9⟩ := this
  simp only [List.length_singleton] at e1 e9 e10
  rw [e1]
  simp only [Int.toNat_natCast]
  have hflush : i32 (w3' cur' + (run' : Int)) =
      (((List.range' p' t').foldl (hitL (Graph.ofGraph G) c.nntcell) (H.set! y 1, [y])).1[cur']! :
        Int) := by
    rw [e4, i32_id (by omega) (by have := e8 cur'; omega)]
  rw [hflush]
  refine ⟨by simp, fun x hx => ?_, fun i hi => ?_, e6, fun z hz1 hz2 => ?_⟩
  · simp only [upd]
    by_cases hxc : x = cur'
    · rw [if_pos hxc, hxc]
    · rw [if_neg hxc]; exact e3 x hx hxc
  · simp only [upd]; rw [if_neg (by omega)]; exact e5 i hi
  · simp only [upd]
    rw [if_neg (by omega), e9 z hz1 (by omega)]
    simp only [upd]
    rw [if_neg (by omega)]

/-- The stack pass is `listStep` over the listed cells. -/
theorem kLoop_sim (h : Inputs G lab ptn level P) {c : Cells} (hK : 2 * c.starts.size ≤ n)
    {w1 : Nat → Int} (W1 : ∀ k < c.starts.size, w1 (n / 2 + k) = (c.sizes[k]! : Int)) :
    ∀ (L : List Nat) (hh : Nat) (w3 : Nat → Int) (A : Array Nat) (cnt : Nat),
      A.size = c.starts.size → (∀ x < c.starts.size, w3 x = (A[x]! : Int)) →
      (∀ i < L.length, w3 (n / 2 + hh + i) = (L[i]! : Int)) → (∀ x ∈ L, x < c.starts.size) →
      (kLoop P w1 L.length hh (w3, cnt)).2 = (L.foldl (listStep c.sizes) (A, cnt)).2 ∧
        (∀ x < c.starts.size, (kLoop P w1 L.length hh (w3, cnt)).1 x =
          ((L.foldl (listStep c.sizes) (A, cnt)).1[x]! : Int)) ∧
        (∀ y, c.starts.size ≤ y → (kLoop P w1 L.length hh (w3, cnt)).1 y = w3 y)
  | [], _, _, _, _, _, h3, _, _ => ⟨rfl, h3, fun _ _ => rfl⟩
  | y :: L, hh, w3, A, cnt, hs, h3, hl, hm => by
    have hyK := hm y (.head _)
    have hy : w3 (n / 2 + hh) = (y : Int) := by simpa using hl 0 (by simp)
    rw [List.length_cons, kLoop, List.foldl_cons, h.n_eq, hy, Int.toNat_natCast, h3 y hyK,
      W1 y hyK]
    have e : listStep c.sizes (A, cnt) y =
        (A.set! y 0, if A[y]! < c.sizes[y]! then cnt + 1 else cnt) := rfl
    rw [e]
    have ec : ((if (A[y]! : Int) < (c.sizes[y]! : Int) then cnt + 1 else cnt) =
        if A[y]! < c.sizes[y]! then cnt + 1 else cnt) := by
      by_cases hc : A[y]! < c.sizes[y]!
      · rw [ite_eq_left (by exact_mod_cast hc), ite_eq_left hc]
      · rw [ite_eq_right (by exact_mod_cast hc), ite_eq_right hc]
    rw [ec]
    obtain ⟨a, b, d⟩ := kLoop_sim h hK W1 L (hh + 1) (upd w3 y 0) (A.set! y 0) _
      (by rw [size_set, hs])
      (fun x hx => by
        simp only [upd]
        rw [get_set]
        by_cases hxy : x = y
        · rw [ite_eq_left hxy, ite_eq_left ⟨hxy.symm, by omega⟩]; rfl
        · rw [ite_eq_right hxy, ite_eq_right (fun e => hxy e.1.symm)]; exact h3 x hx)
      (fun i hi => by
        simp only [upd]
        rw [ite_eq_right (by omega), show n / 2 + (hh + 1) + i = n / 2 + hh + (i + 1) by omega]
        simpa using hl (i + 1) (by simp; omega))
      (fun x hx => hm x (.tail _ hx))
    refine ⟨a, b, fun z hz => ?_⟩
    rw [d z hz]
    simp only [upd]
    rw [if_neg (by omega)]

/-- One count from `HITS = 0` on the cells is `joins`'s, and leaves `HITS = 0` on the cells;
`work3` outside the cells changes only in `STACK[0 .. nnt)`, to cell indices. -/
theorem count_sim (h : Inputs G lab ptn level P) {c : Cells} (hg : Good n lab c)
    (hK : 2 * c.starts.size ≤ n) {s : St}
    (W1 : ∀ k < c.starts.size, s.w1 (n / 2 + k) = (c.sizes[k]! : Int))
    (W2 : ∀ v < n, s.w2 v = (c.nntcell[v]! : Int)) (W3 : ∀ x < c.starts.size, s.w3 x = 0)
    {H : Array Nat} (hH : Zero c.starts.size H) {u : Nat} (hu : u < n) :
    (kLoop P s.w1 (hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).2 0
        ((hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).1, 0)).2 =
        (joins (Graph.ofGraph G) c.nntcell c.sizes H u).2 ∧
      (∀ x < c.starts.size, (kLoop P s.w1 (hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).2 0
        ((hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).1, 0)).1 x = 0) ∧
      (∀ y, c.starts.size ≤ y → ¬ (n / 2 ≤ y ∧ y < n / 2 + c.starts.size) →
        (kLoop P s.w1 (hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).2 0
          ((hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).1, 0)).1 y = s.w3 y) ∧
      (∀ y, n / 2 ≤ y → y < n / 2 + c.starts.size →
        (kLoop P s.w1 (hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).2 0
          ((hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).1, 0)).1 y = s.w3 y ∨
        (0 ≤ (kLoop P s.w1 (hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).2 0
          ((hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).1, 0)).1 y ∧
         (kLoop P s.w1 (hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).2 0
          ((hitPhase P s.w2 s.w3 (P.d u).toNat (P.v u)).1, 0)).1 y < c.starts.size)) := by
  have hrow := h.row_le hu
  rw [h.vEq u hu, h.dEq u hu, Int.toNat_natCast]
  have hdeg : (Graph.ofGraph G).degree u < 2 ^ 30 := by have := degLe G hu; have := h.n_lt; omega
  obtain ⟨a1, a2, a3, a4, a5⟩ := hitPhase_sim h hg hK W2 W3 hH hrow hdeg
  generalize hF : (List.range' ((Graph.ofGraph G).offsets[u]!) ((Graph.ofGraph G).degree u)).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, []) = F
    at a1 a2 a3 a4 a5
  have hR : row (Graph.ofGraph G) u = List.range' ((Graph.ofGraph G).offsets[u]!) ((Graph.ofGraph G).degree u) := rfl
  have hb : ∀ k ∈ rowCells (Graph.ofGraph G) c.nntcell (row (Graph.ofGraph G) u), k < H.size := by
    rw [hH.1, hR]; exact rowCells_lt hg hrow
  obtain ⟨-, j2, j3⟩ := list_joins (Graph.ofGraph G) c.nntcell c.sizes hH.2 (row (Graph.ofGraph G) u) hb
  obtain ⟨lb1, -, lb3⟩ := list_bound (Graph.ofGraph G) c.nntcell hH.2 (row (Graph.ofGraph G) u) hb
  rw [hR, hF] at j2 j3 lb1 lb3
  rw [hH.1] at lb3
  have hF1 : F.1.size = c.starts.size := by
    rw [← hF, hitL_fst, (hit_fold (Graph.ofGraph G) c.nntcell _ H).1, hH.1]
  generalize hr : hitPhase P s.w2 s.w3 ((Graph.ofGraph G).degree u) ((Graph.ofGraph G).offsets[u]!) = r at a1 a2 a3 a5
  obtain ⟨w3a, hc⟩ := r
  simp only at a1 a2 a3 a5 ⊢
  subst a1
  obtain ⟨b1, b2, b3⟩ := kLoop_sim h hK W1 F.2 0 w3a F.1 0 hF1 a2
    (fun i hi => by rw [Nat.add_zero]; exact a3 i hi) a4
  have hj : joins (Graph.ofGraph G) c.nntcell c.sizes H u = (row (Graph.ofGraph G) u).foldl (countStep (Graph.ofGraph G) c.nntcell c.sizes)
      ((row (Graph.ofGraph G) u).foldl (hitStep (Graph.ofGraph G) c.nntcell) H, 0) := rfl
  have hz := (joins_zero (Graph.ofGraph G) c.nntcell c.sizes hH.2 u).2.1
  rw [hj, hR] at hz ⊢
  rw [← j3] at hz ⊢
  refine ⟨b1, fun x hx => by rw [b2 x hx, hz x]; rfl, fun y hy1 hy2 => ?_, fun y hy1 hy2 => ?_⟩
  · rw [b3 y (by omega), a5 y (by omega) (by omega)]
  · rw [b3 y (by omega)]
    by_cases hy3 : y < n / 2 + F.2.length
    · right
      rw [show y = n / 2 + (y - n / 2) by omega, a3 _ (by omega)]
      have hm : F.2[y - n / 2]! ∈ F.2 := by
        rw [getElem!_pos F.2 _ (by omega)]; exact List.getElem_mem _
      have := lb1 _ hm
      have := hH.1
      omega
    · left; exact a5 y (by omega) (by omega)

end

end Track3.SpTargetcell
