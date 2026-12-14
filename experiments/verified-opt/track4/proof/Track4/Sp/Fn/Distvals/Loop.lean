import Track4.Sp.Fn.Distvals.Bfs

/-!
# `distvals`: the search loop

The memory holds the model's state (`NautyVerified.Proofs.Sparse.Distvals`): `dist` is
`distF n st.dist D`, the queue cells below the tail are `st.queue` (`QOk`). `istep`/`iloop`: one
edge / the scan of a row (`edge`, `scan`); `oloop`: the outer loop runs `run g (n - head) st` to its
end (index 106). `bfs71`/`bfs106` discharge `fill_spec`'s continuations from the exit's (`KF`,
`dist = distvalsOut`, by `distvals_eq`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open NautyVerified.Proofs.Sparse.Distvals (St start edge scan row outer Stop run Good get_set
  run_stop run_succ edge_keep good_start)

attribute [local instance] chunk059_layout

/-- `dist` holding the array `a` in its first `n` cells. -/
def distF (n : Nat) (a : Array Nat) (D : Nat → Int) : Nat → Int :=
  fun i => if i < n then (a[i]! : Int) else D i

/-- The queue cells below `t` hold `qa`. -/
def QOk (Qm : Nat → Int) (qa : Array Nat) (t : Nat) : Prop := ∀ p < t, Qm p = (qa[p]! : Int)

theorem distF_get {n : Nat} {a : Array Nat} {D : Nat → Int} {i : Nat} (hi : i < n) :
    distF n a D i = (a[i]! : Int) := by simp [distF, hi]

theorem distF_set {n : Nat} {a : Array Nat} (ha : a.size = n) {w : Nat} (hw : w < n) (x : Nat)
    (D : Nat → Int) : upd (distF n a D) w (x : Int) = distF n (a.set! w x) D := by
  funext k; simp only [upd, distF]
  by_cases hk : k = w
  · subst hk; rw [if_pos rfl, if_pos hw, get_set (by omega), if_pos rfl]
  · by_cases hkn : k < n
    · rw [if_neg hk, if_pos hkn, if_pos hkn, get_set (by omega), if_neg (Ne.symm hk)]
    · rw [if_neg hk, if_neg hkn, if_neg hkn]

theorem QOk.set {Qm : Nat → Int} {qa : Array Nat} {t : Nat} (h : QOk Qm qa t) (ht : t < qa.size)
    (w : Nat) : QOk (upd Qm t (w : Int)) (qa.set! t w) (t + 1) := by
  intro p hp
  simp only [upd]
  rw [get_set (by omega)]
  by_cases hpt : p = t
  · subst hpt; simp
  · rw [if_neg hpt, if_neg (Ne.symm hpt)]; exact h p (by omega)

theorem nb_lt {n : Nat} (G : Hex.SparseGraph n) {j : Nat} (hj : j < G.neighbors.size) :
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j < n := by
  rw [Hex.GraphIso.Nauty.Sparse.Graph.neighbor_ofGraph G j hj]
  exact (G.neighbors[j]).isLt

theorem edge_t {n : Nat} {g : Hex.GraphIso.Nauty.Sparse.Graph n} {next : Nat} {d qa : Array Nat}
    {t j : Nat} (hd : d[g.neighbor j]! = n) :
    edge g next (d, qa, t) j = (d.set! (g.neighbor j) next, qa.set! t (g.neighbor j), t + 1) := by
  unfold edge; simp [hd]

theorem edge_f {n : Nat} {g : Hex.GraphIso.Nauty.Sparse.Graph n} {next : Nat} {d qa : Array Nat}
    {t j : Nat} (hd : ¬ d[g.neighbor j]! = n) : edge g next (d, qa, t) j = (d, qa, t) := by
  unfold edge; simp [hd]

section Inner
variable {r : BitVec 64} {ra : Int64} {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64}
  {L : SgLoc} {v0 : Nat} {pd : BitVec 64} {D : Nat → Int} {dcap : Nat} {qSz q : Int}
  {R : Mem 64 → Prop} {Q : MachineState → Prop} {vs : Nat → Int}

set_option maxHeartbeats 1000000 in
/-- One edge of the scanned row. -/
theorem istep (h i c next E : Nat) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat)
    (hi : i < n) (hnext : next = c + 1) (hnn : next < n) (hE : E ≤ G.neighbors.size)
    (hE4 : 4 * E < 2 ^ 60) (j : Nat) (hj : j < E) (d qa : Array Nat) (t : Nat) (Qm : Nat → Int)
    (s : MachineData) (hI : IL r sg pd L n v0 q h i j E t s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n d D) dcap qSz q Qm R))
    (hQ : QOk Qm qa t) (hG : Good n d qa t) (hc : d[i]! = c) (hnt : next ≤ t)
    (K : ∀ s' Qm', IL r sg pd L n v0 q h i (j + 1) E
        (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j).2.2 s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd
        (distF n (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j).1 D)
        dcap qSz q Qm' R)) →
      QOk Qm' (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j).2.1
        (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j).2.2 →
      Good n (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j).1
        (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j).2.1
        (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j).2.2 →
      (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j).1[i]! = c →
      next ≤ (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j).2.2 →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf
        (if j + 1 < E then 82 else 98)⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 82⟩ := by
  have hjs : j < G.neighbors.size := by omega
  have hw := nb_lt G hjs
  have hdw := hG.dle hw
  have hge := hG.edge (g := Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) hnn hnt (j := j) hw
  refine i83 r ra G sg L v0 pd (distF n d D) dcap qSz q Qm R Q vs h i j E t hn hnd hjs hw _
    (distF_get hw) hdw s hI hm fun s1 h1 hrdx hrcx e1 => ?_
  by_cases hd : d[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j]! = n
  · rw [if_pos hd]
    have htn := hG.tlt hw hd
    have hci : distF n d D i = (c : Int) := by rw [distF_get hi, hc]
    refine i88 r ra G sg L v0 pd _ dcap qSz q Qm R Q vs h i j E t _ c hn hnd hi hw hci (by omega)
      htn (by omega) s1 h1 hrdx hrcx (e1 ▸ hm) fun s2 h2 hm2 => ?_
    refine i94 r sg pd L v0 q Q h i j E (t + 1) hj hE4 s2 h2 fun s3 h3 e3 => ?_
    rw [edge_t hd] at K hge
    have hds := hG.dsize
    have hqs := hG.qsize
    have hwi : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j ≠ i := by
      intro he; rw [he] at hd; omega
    refine K s3 _ h3 ?_ (hQ.set (by omega) _) hge.1 ?_ hge.2.1
    · rw [← distF_set hds hw, hnext]; exact e3 ▸ hm2
    · rw [get_set (by omega), if_neg hwi, hc]
  · rw [if_neg hd]
    refine i94 r sg pd L v0 q Q h i j E t hj hE4 s1 h1 fun s3 h3 e3 => ?_
    rw [edge_f hd] at K
    exact K s3 Qm h3 (e3 ▸ e1 ▸ hm) hQ hG hc hnt

/-- The scan of a row from edge `j`: ends at index 98 in the scan's result `fin`. -/
theorem iloop (h i c next E : Nat) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat)
    (hi : i < n) (hnext : next = c + 1) (hnn : next < n) (hE : E ≤ G.neighbors.size)
    (hE4 : 4 * E < 2 ^ 60) (fin : Array Nat × Array Nat × Nat)
    (K : ∀ s' Qm', S31 r sg pd L n v0 q s' → s'.regs.r10.toBitVec = BitVec.ofNat 64 (h + 1) →
      s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 fin.2.2 →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n fin.1 D) dcap qSz q Qm' R)) →
      QOk Qm' fin.2.1 fin.2.2 → Good n fin.1 fin.2.1 fin.2.2 →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 98⟩) :
    ∀ k j (d qa : Array Nat) (t : Nat) (Qm : Nat → Int) (s : MachineData), E - j = k → j < E →
      scan (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) (List.range' j (E - j)) = fin →
      IL r sg pd L n v0 q h i j E t s →
      (s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n d D) dcap qSz q Qm R)) →
      QOk Qm qa t → Good n d qa t → d[i]! = c → next ≤ t →
      Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 82⟩ := by
  intro k
  induction k with
  | zero => intro j _ _ _ _ _ hk hj; omega
  | succ k ih =>
    intro j d qa t Qm s hk hj hsc hI hm hQ hG hc hnt
    refine istep h i c next E hn hnd hnq hi hnext hnn hE hE4 j hj d qa t Qm s hI hm hQ hG hc hnt
      fun s' Qm' hI' hm' hQ' hG' hc' hnt' => ?_
    rw [show E - j = (E - (j + 1)) + 1 by omega, List.range'_succ] at hsc
    by_cases hlt : j + 1 < E
    · rw [if_pos hlt]
      exact ih (j + 1) _ _ _ Qm' s' (by omega) hlt hsc hI' hm' hQ' hG' hc' hnt'
    · rw [if_neg hlt]
      rw [show E - (j + 1) = 0 by omega] at hsc
      have hf : edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j = fin := hsc
      rw [hf] at hI' hm' hQ' hG'
      exact K s' Qm' hI'.base hI'.r10 hI'.rdi hm' hQ' hG'

end Inner

set_option maxHeartbeats 1000000 in
/-- Index 71 is a label. -/
theorem lab71 (Q : MachineState → Prop) (s : MachineData)
    (h : Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 72⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 71⟩ := by
  have hK : Hd _ := h
  clear h
  sym =>
  kstep 1
  tactic =>
  exact hK

section Outer
variable {r : BitVec 64} {ra : Int64} {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64}
  {L : SgLoc} {v0 : Nat} {pd : BitVec 64} {D : Nat → Int} {dcap : Nat} {qSz q : Int}
  {R : Mem 64 → Prop} {Q : MachineState → Prop} {vs : Nat → Int}

set_option maxHeartbeats 1000000 in
/-- The search loop from its head (index 71) with state `st` to the exit (index 106). -/
theorem oloop (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat)
    (hnde : 4 * G.neighbors.size ≤ 2 ^ 40)
    (K106 : ∀ s' Qm', S31 r sg pd L n v0 q s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd
        (distF n (run (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) n (start n v0)).dist D)
        dcap qSz q Qm' R)) →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 106⟩) :
    ∀ k (st : St) (Qm : Nat → Int) (s : MachineData), n - st.head = k →
      S31 r sg pd L n v0 q s → s.regs.r10.toBitVec = BitVec.ofNat 64 (st.head + 1) →
      s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 st.tail →
      (s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n st.dist D) dcap qSz q Qm R)) →
      QOk Qm st.queue st.tail → Good n st.dist st.queue st.tail → st.head < st.tail →
      st.tail < n →
      run (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) (n - st.head) st =
        run (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) n (start n v0) →
      Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 71⟩ := by
  intro k
  induction k with
  | zero => intro st _ _ hk _ _ _ _ _ _ hht htn _; omega
  | succ k ih =>
    intro st Qm s hk hS hr10 hrdi hm hQ hG hht htn hrun
    have hiq : st.queue[st.head]! < n := hG.qlt _ hht
    have hqi : Qm st.head = (st.queue[st.head]! : Int) := hQ _ hht
    have hdepth := hG.depth _ hht
    have hnot : ¬ Stop n st := by simp only [Stop]; omega
    have hrun' : run (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) k
        (outer (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st) =
        run (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) n (start n v0) := by
      rw [← hrun, hk, run_succ hnot]
    have k98 : ∀ fin : Array Nat × Array Nat × Nat,
        scan (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) (st.dist[st.queue[st.head]!]! + 1)
          (st.dist, st.queue, st.tail)
          (row (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st.queue[st.head]!) = fin →
        ∀ s2 Qm2, S31 r sg pd L n v0 q s2 → s2.regs.r10.toBitVec = BitVec.ofNat 64 (st.head + 1) →
        s2.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 fin.2.2 →
        (s2.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n fin.1 D) dcap qSz q Qm2 R)) →
        QOk Qm2 fin.2.1 fin.2.2 → Good n fin.1 fin.2.1 fin.2.2 →
        Eventually (step1 chunk059.toExecutable) Q ⟨s2, chunk059.toExecutable.addrOf 98⟩ := by
      intro fin hfin s2 Qm2 hS2 hr2 hrdi2 hm2 hQ2 hG2
      have ho : outer (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st =
          ⟨fin.1, fin.2.1, st.head + 1, fin.2.2⟩ := by rw [← hfin]; rfl
      refine e98 r sg pd L v0 q Q st.head fin.2.2 hn hG2.tle s2 hS2 hr2 (by omega) hrdi2
        fun s3 h3 e3 e3' e3'' => ?_
      by_cases hc : fin.2.2 < n ∧ st.head + 1 < fin.2.2
      · rw [if_pos hc]
        rw [ho] at hrun'
        exact ih ⟨fin.1, fin.2.1, st.head + 1, fin.2.2⟩ Qm2 s3 (by show n - (st.head + 1) = k; omega)
          h3 e3 (by rw [e3']; exact hrdi2) (e3'' ▸ hm2) hQ2 hG2 hc.2 hc.1
          (by show run _ (n - (st.head + 1)) _ = _; rw [show n - (st.head + 1) = k by omega]; exact hrun')
      · rw [if_neg hc]
        have hstop : Stop n (outer (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st) := by
          rw [ho]; show n ≤ fin.2.2 ∨ fin.2.2 ≤ st.head + 1; omega
        have he : run (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) n (start n v0) =
            outer (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st := by
          rw [← hrun', run_stop hstop]
        refine K106 s3 Qm2 h3 ?_
        rw [he, ho]; exact e3'' ▸ hm2
    refine lab71 _ _ (o72 r ra G sg L v0 pd _ dcap qSz q Qm R Q vs st.head _ (by omega) hiq hqi hn s
      hS hr10 hm fun s1 h1 e10 edi hrax hrcx hrdx hr11 e1 => ?_)
    have hdeg : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]! =
        G.offsets[st.queue[st.head]! + 1]! - G.offsets[st.queue[st.head]!]! := rfl
    by_cases h0 : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]! = 0
    · rw [if_pos h0]
      have hrow : row (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st.queue[st.head]! = [] := by
        show List.range' _ ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]!) = []
        rw [h0]; rfl
      exact k98 _ (by rw [hrow] <;> rfl) s1 Qm h1 (by rw [e10]; exact hr10) (by rw [edi]; exact hrdi)
        (e1 ▸ hm) hQ hG
    · rw [if_neg h0]
      have hm1 := G.offset_mono (i := st.queue[st.head]!) (j := st.queue[st.head]! + 1) (by omega)
        (by omega)
      have hl1 := G.offset_le (i := st.queue[st.head]! + 1) (by omega)
      refine o78 r sg pd L v0 q Q st.head _ _ _ st.tail (by omega) s1 h1
        (by rw [e10]; exact hr10) (by rw [edi]; exact hrdi) hrcx hrdx hr11 fun s2 h2 e2 => ?_
      exact iloop st.head _ _ _ _ hn hnd hnq hiq rfl (by omega) (by omega) (by omega) _ (k98 _ rfl)
        _ _ st.dist st.queue st.tail Qm s2 rfl (by omega)
        (by rw [Nat.add_sub_cancel_left]; rfl) h2 (e2 ▸ e1 ▸ hm) hQ hG rfl (by omega)

end Outer


theorem init_dist {n v0 : Nat} (hv0 : v0 < n) (D : Nat → Int) :
    upd (fillD n n D) v0 0 = distF n (start n v0).dist D := by
  funext k
  simp only [upd, fillD, distF, start]
  by_cases hk : k = v0
  · subst hk; rw [if_pos rfl, if_pos hv0, get_set (by simp; omega), if_pos rfl]; rfl
  · rw [if_neg hk]
    by_cases hkn : k < n
    · rw [if_pos hkn, if_pos hkn, get_set (by simp; omega), if_neg (Ne.symm hk),
        getElem!_pos _ k (by simp; omega)]
      simp
    · rw [if_neg hkn, if_neg hkn]

theorem init_q {n v0 : Nat} (hn : 0 < n) (Qm : Nat → Int) :
    QOk (upd Qm 0 v0) (start n v0).queue (start n v0).tail := by
  intro p hp
  simp only [start] at hp ⊢
  rw [show p = 0 by omega, get_set (by simp; omega)]
  simp [upd]

/-- `distvalsOut` is the search's result. -/
theorem out_eq {n : Nat} (G : Hex.SparseGraph n) (v0 : Nat) (D : Nat → Int) :
    distvalsOut G v0 D =
      distF n (run (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) n (start n v0)).dist D := by
  funext i
  simp only [distvalsOut, distF, NautyVerified.Proofs.Sparse.Distvals.distvals_eq]

section Bfs
variable {r : BitVec 64} {ra : Int64} {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64}
  {L : SgLoc} {v0 : Nat} {pd : BitVec 64} {D : Nat → Int} {dcap : Nat} {qSz q : Int}
  {Qm : Nat → Int} {R : Mem 64 → Prop} {Q : MachineState → Prop} {vs : Nat → Int}

/-- The exit continuation: `dist` holds `distvalsOut`. -/
abbrev KF : Prop := ∀ s' Qm', S31 r sg pd L n v0 q s' →
  (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distvalsOut G v0 D) dcap qSz q Qm' R)) →
  Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 106⟩

/-- The search loop (index 71) for `n ≥ 2`. -/
theorem bfs71 (hv0 : v0 < n) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat)
    (hnde : 4 * G.neighbors.size ≤ 2 ^ 40)
    (kf : KF (r := r) (ra := ra) (G := G) (sg := sg) (L := L) (v0 := v0) (pd := pd) (D := D)
      (dcap := dcap) (qSz := qSz) (q := q) (R := R) (Q := Q) (vs := vs)) :
    K71 r ra G sg L v0 pd D dcap qSz q Qm R Q vs := by
  intro s' hS hr10 hrdi h2 hm
  simp only [DX0] at hm
  rw [init_dist hv0] at hm
  refine oloop hn hnd hnq hnde (fun s3 Q3 h3 hm3 => kf s3 Q3 h3 (by rw [out_eq]; exact hm3))
    (n - 0) (start n v0) (upd Qm 0 v0) s' rfl hS hr10 hrdi hm (init_q (by omega) Qm)
    (good_start hv0) (by simp [start]) (by simp [start]; omega) rfl

/-- The exit for `n = 1`. -/
theorem bfs106 (hv0 : v0 < n)
    (kf : KF (r := r) (ra := ra) (G := G) (sg := sg) (L := L) (v0 := v0) (pd := pd) (D := D)
      (dcap := dcap) (qSz := qSz) (q := q) (R := R) (Q := Q) (vs := vs)) :
    K106 r ra G sg L v0 pd D dcap qSz q Qm R Q vs := by
  intro s' hS h1 hm
  simp only [DX0] at hm
  rw [init_dist hv0] at hm
  refine kf s' (upd Qm 0 v0) hS ?_
  have hstop : Stop n (start n v0) := by left; simp [start]; omega
  rw [out_eq, run_stop hstop]
  exact hm

end Bfs

end Track4.Sp.Fn.Distvals
