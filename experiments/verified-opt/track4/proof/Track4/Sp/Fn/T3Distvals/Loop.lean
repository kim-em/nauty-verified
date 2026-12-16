import Track4.Sp.Fn.T3Distvals.Step

/-!
# `t3s_distvals`: the search loop (any layout)

The memory holds the model's state as in gcc's proof (`distF n st.dist D`, `QOk`, `Good`).
`iloop`: the scan of a row by either edge step (`b59` at 59 or `j75` at 75, `StepSpec`), ending at
the loop head (39) with the scan's result `fin`, or at 89 with `fin.2.2 = n` (after `tail = n` the
rest of the scan is a no-op, `scan_full`). `oloop`: the loop from its head runs
`run g (n - head) st` to its end (89). `bfs39`: from the start state.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals.T3
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open NautyVerified.Proofs.Sparse.Distvals (St start edge scan row outer Stop run Good get_set
  run_stop run_succ edge_keep good_start)

variable [WellFormedLayout dvProg]

section
variable {r : BitVec 64} {ra : Int64} {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64}
  {L : SgLoc} {pd : BitVec 64} {D : Nat → Int} {dcap : Nat} {qSz q : Int}
  {R : Mem 64 → Prop} {r15 : UInt64} {Q : MachineState → Prop} {vs : Nat → Int}

/-- What both edge steps prove, for the loop at index `Lh`. -/
def StepSpec (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (pd : BitVec 64) (dcap : Nat) (qSz q : Int) (R : Mem 64 → Prop) (r15 : UInt64)
    (Q : MachineState → Prop) (vs : Nat → Int) (Lh h E next : Nat) : Prop :=
  ∀ (j t dw : Nat) (Dm Qm : Nat → Int) (s : MachineData), j < E →
    Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) = dw → dw ≤ n → t < n →
    t < qSz.toNat → IL r pd L n q r15 h j E t next s →
    (s.dmem =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R)) →
    (∀ s' Qm', IL r pd L n q r15 h (j + 1) E (if dw = n then t + 1 else t) next s' →
      (∀ p < t, Qm' p = Qm p) →
      (dw = n → Qm' t = ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int)) →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd
        (upd Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)
          ((if dw = n then next else dw : Nat) : Int)) dcap qSz q Qm' R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf
        (if n ≤ (if dw = n then t + 1 else t) then 89 else if j + 1 < E then Lh else 39)⟩) →
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf Lh⟩

theorem step59 (h E next : Nat) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hE : E ≤ G.neighbors.size)
    (hE4 : 4 * E < 2 ^ 60) (hnext : next < 2 ^ 31) :
    StepSpec r ra G sg L pd dcap qSz q R r15 Q vs 59 h E next :=
  fun j t dw Dm Qm s hj hdw hdwn ht htq hI hm K =>
    b59 r ra G sg L pd Dm dcap qSz q Qm R r15 Q vs h j E t next dw hn hnd (by omega) hj hE4
      (nb_lt G (by omega)) hdw hdwn ht htq hnext s hI hm K

theorem step75 (h E next : Nat) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hE : E ≤ G.neighbors.size)
    (hE4 : 4 * E < 2 ^ 60) (hnext : next < 2 ^ 31) :
    StepSpec r ra G sg L pd dcap qSz q R r15 Q vs 75 h E next :=
  fun j t dw Dm Qm s hj hdw hdwn ht htq hI hm K =>
    j75 r ra G sg L pd Dm dcap qSz q Qm R r15 Q vs h j E t next dw hn hnd (by omega) hj hE4
      (nb_lt G (by omega)) hdw hdwn ht htq hnext s hI hm K

/-- The scan of a row from edge `j` by the step at `Lh`: to 39 in the scan's result `fin`, or to
89 with `fin`'s tail `n`. -/
theorem iloop (Lh h i c next E : Nat) (hstep : StepSpec r ra G sg L pd dcap qSz q R r15 Q vs Lh h E next)
    (hnq : n ≤ qSz.toNat) (hi : i < n) (hnext : next = c + 1) (hnn : next < n)
    (hE : E ≤ G.neighbors.size) (fin : Array Nat × Array Nat × Nat)
    (K39 : ∀ s' Qm', H r pd L n q r15 h fin.2.2 s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n fin.1 D) dcap qSz q Qm' R)) →
      QOk Qm' fin.2.1 fin.2.2 → Good n fin.1 fin.2.1 fin.2.2 →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 39⟩)
    (K89 : fin.2.2 = n → ∀ s' Qm', B r pd L n q r15 s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n fin.1 D) dcap qSz q Qm' R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 89⟩) :
    ∀ k j (d qa : Array Nat) (t : Nat) (Qm : Nat → Int) (s : MachineData), E - j = k → j < E →
      scan (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) (List.range' j (E - j)) = fin →
      IL r pd L n q r15 h j E t next s →
      (s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n d D) dcap qSz q Qm R)) →
      QOk Qm qa t → Good n d qa t → d[i]! = c → next ≤ t → t < n →
      Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf Lh⟩ := by
  intro k
  induction k with
  | zero => intro j _ _ _ _ _ hk hj; omega
  | succ k ih =>
    intro j d qa t Qm s hk hj hsc hI hm hQ hG hc hnt htn
    have hjs : j < G.neighbors.size := by omega
    have hw := nb_lt G hjs
    have hds := hG.dsize
    have hqs := hG.qsize
    have hdw : d[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j]! ≤ n := hG.dle hw
    have hge := hG.edge (g := Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) hnn hnt (j := j) hw
    refine hstep j t _ (distF n d D) Qm s hj (distF_get hw) hdw htn (by omega) hI hm
      fun s' Qm' hI' hkeep hnew hm' => ?_
    rw [edge_dist (qa := qa) (t := t) (next := next) hds hw rfl D] at hm'
    rw [← edge_tail (qa := qa) (next := next) rfl] at hI' ⊢
    have hQ' := edge_q (next := next) hqs htn hQ rfl hkeep hnew
    have hci : (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j).1[i]! = c := by
      rw [edge_keep (by omega) (by omega), hc]
    rw [show E - j = (E - (j + 1)) + 1 by omega, List.range'_succ] at hsc
    have hsc' : scan (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next
        (edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j)
        (List.range' (j + 1) (E - (j + 1))) = fin := hsc
    generalize edge (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) next (d, qa, t) j = e at hI' hm' hQ' hge hci hsc' ⊢
    obtain ⟨d', qa', t'⟩ := e
    simp only at hI' hm' hQ' hge hci hsc' ⊢
    obtain ⟨hG', hnt', htt'⟩ := hge
    by_cases hfull : n ≤ t'
    · rw [if_pos hfull]
      have ht' : t' = n := by have := hG'.tle; omega
      subst t'
      have hf : fin = (d', qa', n) := by
        rw [← hsc', scan_full hG']
        intro j' hj'
        rw [List.mem_range'_1] at hj'
        exact nb_lt G (by omega)
      subst hf
      exact K89 rfl s' Qm' hI'.base hm'
    · rw [if_neg hfull]
      by_cases hlt : j + 1 < E
      · rw [if_pos hlt]
        exact ih (j + 1) d' qa' t' Qm' s' (by omega) hlt hsc' hI' hm' hQ' hG' hci hnt' (by omega)
      · rw [if_neg hlt]
        rw [show E - (j + 1) = 0 by omega] at hsc'
        have hf : (d', qa', t') = fin := hsc'
        subst hf
        exact K39 s' Qm' ⟨hI'.base, hI'.r10, hI'.rdi⟩ hm' hQ' hG'

end

section Outer
variable {r : BitVec 64} {ra : Int64} {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64}
  {L : SgLoc} {pd : BitVec 64} {D : Nat → Int} {dcap : Nat} {qSz q : Int}
  {R : Mem 64 → Prop} {r15 : UInt64} {Q : MachineState → Prop} {vs : Nat → Int}

/-- The search loop from its head (39) with state `st` to the exit (89) with `fn`'s distances,
where `fn = run g (n - head) st`. -/
theorem oloop (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat)
    (hnde : 4 * G.neighbors.size ≤ 2 ^ 40) (fn : St)
    (K89 : ∀ s' Qm', B r pd L n q r15 s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n fn.dist D) dcap qSz q Qm' R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 89⟩) :
    ∀ k (st : St) (Qm : Nat → Int) (s : MachineData), n - st.head = k →
      H r pd L n q r15 st.head st.tail s →
      (s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n st.dist D) dcap qSz q Qm R)) →
      QOk Qm st.queue st.tail → Good n st.dist st.queue st.tail → st.head ≤ st.tail →
      run (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) (n - st.head) st = fn →
      Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 39⟩ := by
  intro k
  induction k with
  | zero =>
    intro st Qm s hk hH hm hQ hG hht hrun
    have htle := hG.tle
    refine o39 r pd L q r15 Q st.head st.tail hn htle (by omega) s hH fun s' hH' e' => ?_
    have hstop : Stop n st := by simp only [Stop]; omega
    rw [if_pos (by simpa [Stop] using hstop)]
    rw [run_stop hstop] at hrun
    subst hrun
    exact K89 s' Qm hH'.base (e' ▸ hm)
  | succ k ih =>
    intro st Qm s hk hH hm hQ hG hht hrun
    have htle := hG.tle
    refine o39 r pd L q r15 Q st.head st.tail hn htle (by omega) s hH fun s' hH' e' => ?_
    by_cases hstop : Stop n st
    · rw [if_pos (by simpa [Stop] using hstop)]
      rw [run_stop hstop] at hrun
      subst hrun
      exact K89 s' Qm hH'.base (e' ▸ hm)
    rw [if_neg (by simpa [Stop] using hstop)]
    simp only [Stop, not_or, Nat.not_le] at hstop
    have hiq : st.queue[st.head]! < n := hG.qlt _ hstop.2
    have hqi : Qm st.head = (st.queue[st.head]! : Int) := hQ _ hstop.2
    have hdepth := hG.depth _ hstop.2
    have hnot : ¬ Stop n st := by simp only [Stop]; omega
    have hrun' : run (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) k
        (outer (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st) = fn := by
      rw [← hrun, hk, run_succ hnot]
    have hm1 := e' ▸ hm
    -- the scan of row `i` and its two ends
    have k39 : ∀ fin : Array Nat × Array Nat × Nat,
        scan (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) (st.dist[st.queue[st.head]!]! + 1)
          (st.dist, st.queue, st.tail)
          (row (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st.queue[st.head]!) = fin →
        ∀ s2 Qm2, H r pd L n q r15 (st.head + 1) fin.2.2 s2 →
        (s2.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n fin.1 D) dcap qSz q Qm2 R)) →
        QOk Qm2 fin.2.1 fin.2.2 → Good n fin.1 fin.2.1 fin.2.2 →
        Eventually (step1 dvProg.toExecutable) Q ⟨s2, dvProg.toExecutable.addrOf 39⟩ := by
      intro fin hfin s2 Qm2 hH2 hm2 hQ2 hG2
      have ho : outer (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st =
          ⟨fin.1, fin.2.1, st.head + 1, fin.2.2⟩ := by rw [← hfin]; rfl
      have hsc := Good.scan (g := Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G)
        (next := st.dist[st.queue[st.head]!]! + 1)
        (row (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st.queue[st.head]!)
        (Track4.Sp.Fn.DistvalsPure.rows_ofGraph G _ hiq) hG (by omega) (by omega)
      rw [hfin] at hsc
      rw [ho] at hrun'
      exact ih ⟨fin.1, fin.2.1, st.head + 1, fin.2.2⟩ Qm2 s2 (by show n - (st.head + 1) = k; omega)
        hH2 hm2 hQ2 hG2 (by show st.head + 1 ≤ fin.2.2; omega)
        (by show run _ (n - (st.head + 1)) _ = _; rw [show n - (st.head + 1) = k by omega]; exact hrun')
    have k89 : ∀ fin : Array Nat × Array Nat × Nat,
        scan (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) (st.dist[st.queue[st.head]!]! + 1)
          (st.dist, st.queue, st.tail)
          (row (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st.queue[st.head]!) = fin →
        fin.2.2 = n → ∀ s2 Qm2, B r pd L n q r15 s2 →
        (s2.dmem =⋆ BodyMem r vs ra (DX G sg L pd (distF n fin.1 D) dcap qSz q Qm2 R)) →
        Eventually (step1 dvProg.toExecutable) Q ⟨s2, dvProg.toExecutable.addrOf 89⟩ := by
      intro fin hfin hfull s2 Qm2 hB2 hm2
      have ho : outer (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st =
          ⟨fin.1, fin.2.1, st.head + 1, fin.2.2⟩ := by rw [← hfin]; rfl
      rw [ho, run_stop (stop_full st fin hfull)] at hrun'
      subst hrun'
      exact K89 s2 Qm2 hB2 hm2
    refine o44 r ra G sg L pd _ dcap qSz q Qm R r15 Q vs st.head st.tail _ _ (by omega) hiq hqi
      (distF_get hiq) (by omega) hn hnd hnde s' hH' hm1 fun s1 hB1 hr10 hrdi hrax hr8 hr11 e1 => ?_
    have hdeg : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]! =
        G.offsets[st.queue[st.head]! + 1]! - G.offsets[st.queue[st.head]!]! := rfl
    have hm2 := e1 ▸ hm1
    by_cases h0 : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]! = 0
    · rw [if_pos h0]
      have hrow : row (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) st.queue[st.head]! = [] := by
        show List.range' _ ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]!) = []
        rw [h0]; rfl
      exact k39 _ (by rw [hrow]) s1 Qm ⟨hB1, hr10, by rw [hrdi]; exact hH'.rdi⟩ hm2 hQ hG
    · rw [if_neg h0]
      have hm1' := G.offset_mono (i := st.queue[st.head]!) (j := st.queue[st.head]! + 1) (by omega)
        (by omega)
      have hl1 := G.offset_le (i := st.queue[st.head]! + 1) (by omega)
      have hE : G.offsets[st.queue[st.head]!]! +
          (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]! ≤ G.neighbors.size := by
        omega
      have hI1 : IL r pd L n q r15 (st.head + 1) G.offsets[st.queue[st.head]!]!
          (G.offsets[st.queue[st.head]!]! +
            (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]!) st.tail
          (st.dist[st.queue[st.head]!]! + 1) s1 :=
        ⟨hB1, hr10, by rw [hrdi]; exact hH'.rdi, hrax, hr8, hr11⟩
      have hgo : ∀ Lh, StepSpec r ra G sg L pd dcap qSz q R r15 Q vs Lh (st.head + 1)
          (G.offsets[st.queue[st.head]!]! +
            (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]!)
          (st.dist[st.queue[st.head]!]! + 1) →
          ∀ s3, IL r pd L n q r15 (st.head + 1) G.offsets[st.queue[st.head]!]!
            (G.offsets[st.queue[st.head]!]! +
              (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]!) st.tail
            (st.dist[st.queue[st.head]!]! + 1) s3 → s3.dmem = s1.dmem →
          Eventually (step1 dvProg.toExecutable) Q ⟨s3, dvProg.toExecutable.addrOf Lh⟩ :=
        fun Lh hst s3 hI3 e3 =>
          iloop Lh (st.head + 1) _ _ _ _ hst hnq hiq rfl (by omega) hE _ (k39 _ rfl) (k89 _ rfl)
            _ _ st.dist st.queue st.tail Qm s3 rfl (by omega)
            (by rw [Nat.add_sub_cancel_left]; rfl) hI3 (e3 ▸ hm2) hQ hG rfl (by omega) hstop.1
      have hE4 : 4 * (G.offsets[st.queue[st.head]!]! +
          (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree st.queue[st.head]!) < 2 ^ 60 := by omega
      exact m55 r pd L q r15 Q _ _ _ _ _ s1 hI1
        (hgo 59 (step59 _ _ _ hn hnd hE hE4 (by omega)))
        (hgo 75 (step75 _ _ _ hn hnd hE hE4 (by omega)))

end Outer

end Track4.Sp.Fn.Distvals.T3
