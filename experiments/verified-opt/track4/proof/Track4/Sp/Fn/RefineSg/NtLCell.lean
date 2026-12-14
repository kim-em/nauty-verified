import Track4.Sp.Fn.RefineSg.NtLDefs

/-!
# `refine_sg`'s nontrivial pass, the cell loop: one turn from its three pieces

`cell_of : NtRunSeg → NtInsSeg → NtTailSeg → NtCellSeg`. The pure facts: the first run's end
(`nl_firstRun`), the insertion's invariant over the cell (`nl_minv_step`, `nl_minv_fold`, with the
counts bounded on the cell only), `nl_inspre`/`nl_tailpre` (the pieces' pre-facts) and the model
equations (`nl_split_one`, `nl_split_min`, `nl_finish_tail`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash cleanup IsCell)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitCounts)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep install2 tail splitCounts_split minima_eq
  finish_split firstRun_eq runBody startsLit startsLit_eq)
open NautyVerified.Spec.SortC (iterF)

set_option linter.unusedSimpArgs false

/-! ## The first run -/

theorem nl_run_spec (lab hits : Array Nat) (w1 : Nat) : ∀ (f v : Nat),
    v ≤ iterF (runBody lab hits w1) f v ∧ iterF (runBody lab hits w1) f v ≤ v + f ∧
      (iterF (runBody lab hits w1) f v < v + f →
        hits[lab[iterF (runBody lab hits w1) f v]!]! ≠ w1)
  | 0, v => by simp only [iterF]; omega
  | f + 1, v => by
    simp only [iterF, runBody]
    by_cases h : hits[lab[v]!]! = w1
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have := nl_run_spec lab hits w1 f (v + 1)
      exact ⟨by omega, by omega, fun hl => this.2.2 (by omega)⟩
    · have hb : (hits[lab[v]!]! != w1) = true := by simpa using h
      simp only [hb, ↓reduceIte]
      exact ⟨Nat.le_refl _, by omega, fun _ => h⟩

/-- The first run of a cell `[first, last)` with `first < last`. -/
theorem nl_firstRun (lab hits : Array Nat) {first last : Nat} (h : first < last) :
    first + 1 ≤ Hex.GraphIso.Nauty.Sparse.CountSort.firstRun lab hits first last ∧
      Hex.GraphIso.Nauty.Sparse.CountSort.firstRun lab hits first last ≤ last ∧
      (Hex.GraphIso.Nauty.Sparse.CountSort.firstRun lab hits first last < last →
        hits[lab[Hex.GraphIso.Nauty.Sparse.CountSort.firstRun lab hits first last]!]! ≠
          hits[lab[first]!]!) := by
  rw [firstRun_eq]
  have := nl_run_spec lab hits hits[lab[first]!]! (last - (first + 1)) (first + 1)
  exact ⟨this.1, by omega, fun hl => this.2.2 (by omega)⟩

/-! ## The insertion's invariant, counts bounded on the cell -/

theorem nl_minv_step {n : Nat} {hits lab0 : Array Nat} {first u j : Nat} {st : MinSt}
    (h : MInv n hits lab0 first u j st) (hj : j < n) (hkj0 : hits[lab0[j]!]! ≤ n)
    (hne : u = j → hits[lab0[j]!]! ≠ st.1) :
    MInv n hits lab0 first u (j + 1) (minStep hits first st j) := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  obtain ⟨hb, h3, h23, h12, hw1, hw2, haft, hst, hsz, hlt, hl⟩ := h
  simp only at hb h3 h23 h12 hw1 hw2 haft hst hsz hlt hl hne
  have hlj : l[j]! = lab0[j]! := hl j (Nat.le_refl _)
  have hlv : ∀ q < n, l[q]! < n := hlt
  have hout : ∀ (a : Array Nat) (x y : Nat), x ≤ j → (∀ q, j + 1 ≤ q → a[q]! = lab0[q]!) →
      ∀ q, j + 1 ≤ q → (a.set! x y)[q]! = lab0[q]! := fun a x y hx ha q hq => by
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]; exact ha q hq
  have hl1 : ∀ q, j + 1 ≤ q → l[q]! = lab0[q]! := fun q hq => hl q (by omega)
  have hkj : hits[l[j]!]! ≤ n := by rw [hlj]; exact hkj0
  have hljn : l[j]! < n := hlv j hj
  unfold minStep
  simp only
  split
  · rename_i he
    have he' : hits[l[j]!]! = w1 := by simpa using he
    refine ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hw1, hw2,
      fun hbj => ?_, fun h => by omega, by simp [hsz], ?_, ?_⟩
    · by_cases hbj' : u = j
      · exact absurd (hlj ▸ he') (hne hbj')
      · have := haft (by omega); dsimp only; omega
    · exact set_lt (set_lt (set_lt hlv (hlv _ (by omega))) (set_lt hlv (hlv _ (by omega)) _
        (by omega))) hljn
    · exact hout _ _ _ (by omega) (hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1))
  · split
    · rename_i _ he
      have he' : hits[l[j]!]! = w2 := by simpa using he
      refine ⟨by omega, by dsimp only; omega, by dsimp only; omega, h12, hw1, hw2,
        fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩, fun h => by omega, by simp [hsz], ?_, ?_⟩
      · exact set_lt (set_lt hlv (hlv _ (by omega))) hljn
      · exact hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1)
    · split
      · rename_i _ _ hlt'
        refine ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega,
          fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩, fun h => by omega, by simp [hsz], ?_, ?_⟩
        · exact set_lt (set_lt (set_lt hlv (hlv _ (by omega))) (set_lt hlv (hlv _ (by omega)) _
            (by omega))) hljn
        · exact hout _ _ _ (by omega) (hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1))
      · split
        · rename_i _ _ _ hlt'
          refine ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hw1,
            by dsimp only; omega, fun _ => ⟨by dsimp only; omega, by dsimp only; omega⟩,
            fun h => by omega, by simp [hsz], ?_, ?_⟩
          · exact set_lt (set_lt hlv (hlv _ (by omega))) hljn
          · exact hout _ _ _ (by omega) (hout _ _ _ (by omega) hl1)
        · rename_i h1 h2 h3 h4
          have h1' : ¬ hits[l[j]!]! = w1 := by simpa using h1
          have h2' : ¬ hits[l[j]!]! = w2 := by simpa using h2
          have h3' : ¬ hits[l[j]!]! < w1 := h3
          have h4' : ¬ hits[l[j]!]! < w2 := h4
          refine ⟨by omega, by dsimp only; omega, h23, h12, hw1, hw2, fun hbj => ?_, fun h => by omega, hsz, hlv, hl1⟩
          by_cases hbj' : u = j
          · have := hst hbj'; omega
          · exact haft (by omega)

/-- The insertion over `[u, u + k)`. -/
theorem nl_minv_fold {n : Nat} {hits lab : Array Nat} {first u last : Nat} (hfu : first + 1 ≤ u)
    (hsz : lab.size = n) (hlt : ∀ q < n, lab[q]! < n) (hln : last ≤ n)
    (hk : ∀ q, first ≤ q → q < last → hits[lab[q]!]! ≤ n)
    (hne : u < last → hits[lab[u]!]! ≠ hits[lab[first]!]!) :
    ∀ k, u + k ≤ last → MInv n hits lab first u (u + k)
      ((List.range' u k).foldl (minStep hits first) (hits[lab[first]!]!, u, n + 2, u, lab))
  | 0, _ => minv_init hfu hsz hlt (hk first (Nat.le_refl _) (by omega))
  | k + 1, h => by
    have ih := nl_minv_fold hfu hsz hlt hln hk hne k (by omega)
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul]
    rw [show u + (k + 1) = u + k + 1 by omega]
    refine nl_minv_step ih (by omega) (hk _ (by omega) (by omega)) fun hu => ?_
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [List.range'_zero, List.foldl_nil, Nat.add_zero]
    exact hne (by omega)

/-! ## The pieces' pre-facts -/

theorem nl_lab_sz {n level : Nat} {b : RefineSt n} (h : b.Valid level) : b.lab.size = n := by
  simpa using h.lab.length_eq

theorem nl_lab_lt {n level : Nat} {b : RefineSt n} (h : b.Valid level) : ∀ q < n, b.lab[q]! < n :=
  fun _ hq => Hex.GraphIso.Nauty.Sparse.perm_bound h.lab hq

theorem nl_inspre {P : RP} {b : RefineSt P.n} {first u : Nat} (hp : NlPre P b first)
    (hu : Hex.GraphIso.Nauty.Sparse.CountSort.firstRun b.lab b.hits first (b.cellend[first]! + 1) = u)
    (hne : u ≠ b.cellend[first]! + 1) :
    NlInsPre P b first (b.cellend[first]! + 1) (nlMin b first u (b.cellend[first]! + 1)) := by
  have hr := nl_firstRun b.lab b.hits (first := first) (last := b.cellend[first]! + 1) (by
    have := hp.lt; omega)
  rw [hu] at hr
  have hlt := hp.lt
  have hen := hp.en
  have hM := nl_minv_fold (hits := b.hits) (lab := b.lab) (first := first) (u := u)
    (last := b.cellend[first]! + 1) hr.1 (nl_lab_sz hp.valid) (nl_lab_lt hp.valid) (by omega)
    (fun q h1 h2 => hp.hk q h1 (by omega)) (fun h => hr.2.2 h) (b.cellend[first]! + 1 - u)
    (by omega)
  rw [show u + (b.cellend[first]! + 1 - u) = b.cellend[first]! + 1 by omega] at hM
  have haft := hM.after (by omega)
  exact ⟨Nat.lt_of_succ_le hM.fv2, haft.2, hM.v3j, by omega, hM.w1, haft.1, hM.size, hM.labLt,
    hp.valid.scratch.starts_size, hp.valid.size, hp.valid.scratch.hits_size,
    fun i hi => (hp.valid.queue_cell hi).1, hp.qb, hp.ncb⟩

theorem nl_foldl_set_size (lab : Array Nat) (v : Nat) :
    ∀ (l : List Nat) (a : Array Nat), (l.foldl (fun a k => a.setIfInBounds lab[k]! v) a).size = a.size
  | [], _ => rfl
  | x :: l, a => by
    rw [List.foldl_cons, nl_foldl_set_size lab v l]
    simp

theorem nl_ins_cs {n : Nat} (level first : Nat) (s : RefineSt n) (v2 v3 : Nat) :
    (install2 level first s v2 v3).cellstart.size = s.cellstart.size := by
  unfold install2
  split <;> split <;> simp [startsLit_eq, nl_foldl_set_size]

theorem nl_tailpre {P : RP} {b : RefineSt P.n} {first last : Nat} {st : MinSt}
    (h : NlInsPre P b first last st) (h3 : last ≠ st.2.2.2.1) :
    NlTailPre P (nlIns P.level b first st) first st.2.1 st.2.2.2.1 last := by
  have := h.fv2; have := h.v23; have := h.v3l; have := h.qb; have := h.ncb
  refine ⟨h.fv2, h.v23, by omega, h.ln, h.labSz, h.labLt, h.hitsSz, ?_, ?_, h.qe, ?_, ?_⟩
  · rw [nl_ins_cs]; exact h.csSz
  · show (b.ptn.set! (st.2.1 - 1) P.level).size = P.n
    simp [h.ptnSz]
  · show b.queue.size + 1 + (last - st.2.2.2.1) ≤ P.n
    omega
  · show b.numcells + 1 + (last - st.2.2.2.1) ≤ 2 * P.n
    omega

/-! ## The model -/

theorem nl_split_one {n : Nat} (level first : Nat) (b : RefineSt n)
    (h : Hex.GraphIso.Nauty.Sparse.CountSort.firstRun b.lab b.hits first (b.cellend[first]! + 1) =
      b.cellend[first]! + 1) :
    splitCounts level first false b = b.hash first := by
  rw [splitCounts_split, h]
  simp

theorem nl_split_min {n : Nat} (level first u : Nat) (b : RefineSt n)
    (hu : Hex.GraphIso.Nauty.Sparse.CountSort.firstRun b.lab b.hits first (b.cellend[first]! + 1) = u)
    (hne : u ≠ b.cellend[first]! + 1) :
    splitCounts level first false b =
      Hex.GraphIso.Nauty.Sparse.CountSort.finish level first (b.cellend[first]! + 1) false
        (mstate b first (nlMin b first u (b.cellend[first]! + 1)).2.2.2.2)
        (nlMin b first u (b.cellend[first]! + 1)).1 (nlMin b first u (b.cellend[first]! + 1)).2.1
        (nlMin b first u (b.cellend[first]! + 1)).2.2.1
        (nlMin b first u (b.cellend[first]! + 1)).2.2.2.1 := by
  rw [splitCounts_split, hu, minima_eq]
  simp only [beq_iff_eq, hne, Bool.false_eq_true, ↓reduceIte, decide_false]

theorem nl_finish_tail {n : Nat} (level first last : Nat) (s : RefineSt n) (w1 v2 w2 v3 : Nat)
    (h : last ≠ v2) :
    Hex.GraphIso.Nauty.Sparse.CountSort.finish level first last false s w1 v2 w2 v3 =
      tail level first last false (install2 level first ((s.hash w1).hash v2) v2 v3) v2 v3 := by
  rw [finish_split]
  simp [h]

/-! ## One turn -/

/-- **One turn of the cell loop** from its three pieces. -/
theorem cell_of (hR : NtRunSeg) (hI : NtInsSeg) (hT : NtTailSeg) : NtCellSeg := by
  intro hSI t P T i b V m os Q hF hH hp k
  refine pro_lift (xfer (fun A m' => ∃ V',
      (m'.pc = A 674 ∧
        Hex.GraphIso.Nauty.Sparse.CountSort.firstRun b.lab b.hits T[i]! (b.cellend[T[i]!]! + 1) =
          b.cellend[T[i]!]! + 1 ∧
        NlE t P T i (b.hash T[i]!) V' m'.data) ∨
      (m'.pc = A 614 ∧
        ∃ u, Hex.GraphIso.Nauty.Sparse.CountSort.firstRun b.lab b.hits T[i]!
            (b.cellend[T[i]!]! + 1) = u ∧ u ≠ b.cellend[T[i]!]! + 1 ∧
          NlM614 t P T i b T[i]! (b.cellend[T[i]!]! + 1)
            (nlMin b T[i]! u (b.cellend[T[i]!]! + 1)) V' m'.data)) 525 (by omega) m
    fun {_} _ => hR t P T i b V m hF hH hp) hH.cm.at_.mach.rom ?_
  rintro ⟨m1, pc1⟩ ⟨V1, ⟨hpc, hfr, hE⟩ | ⟨hpc, u, hu, hne, hM⟩⟩ hrom1
  · obtain rfl : pc1 = _ := hpc
    exact k V1 m1 (by rw [nl_split_one P.level T[i]! b hfr]; exact hE)
  · obtain rfl : pc1 = _ := hpc
    have hip := nl_inspre hp hu hne
    have e := nl_split_min P.level T[i]! u b hu hne
    generalize nlMin b T[i]! u (b.cellend[T[i]!]! + 1) = st at hip hM e
    generalize b.cellend[T[i]!]! + 1 = last at hip hM e
    refine pro_lift (xfer (fun A m' => ∃ V',
        (m'.pc = A 674 ∧ (last = st.2.1 ∨ last = st.2.2.2.1) ∧
          NlE t P T i (Hex.GraphIso.Nauty.Sparse.CountSort.finish P.level T[i]! last false
            (mstate b T[i]! st.2.2.2.2) st.1 st.2.1 st.2.2.1 st.2.2.2.1) V' m'.data) ∨
        (m'.pc = A 998 ∧ last ≠ st.2.1 ∧ last ≠ st.2.2.2.1 ∧
          NlT998 t P T i (nlIns P.level b T[i]! st) T[i]! st.2.1 st.2.2.2.1 last V' m'.data))
        614 (by omega) m1
      fun {_} _ => hI t P T i b T[i]! last st V1 m1 hF hM hip) hrom1 ?_
    rintro ⟨m2, pc2⟩ ⟨V2, ⟨hpc2, -, hE2⟩ | ⟨hpc2, h2, h3, hT2⟩⟩ _
    · obtain rfl : pc2 = _ := hpc2
      exact k V2 m2 (by rw [e]; exact hE2)
    · obtain rfl : pc2 = _ := hpc2
      refine hT hSI t P T i _ T[i]! st.2.1 st.2.2.2.1 last V2 m2 os Q hF hT2 (nl_tailpre hip h3)
        fun V3 m3 hE3 => k V3 m3 ?_
      rw [e, nl_finish_tail _ _ _ _ _ _ _ _ h2]
      exact hE3

end Track4.Sp.Fn.RefineSg
