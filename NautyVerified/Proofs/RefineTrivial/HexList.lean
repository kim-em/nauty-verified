import NautyVerified.Proofs.RefineTrivial.Corr
import NautyVerified.Proofs.RefineCells.HexList
import HexGraphIso.Nauty.Spec.CellPerm
import HexGraphIso.Nauty.Equitable.Basic

/-!
# The list walk of `refine_trivial` against HexGraphIso

`run_refineTrivial : RunHex` (`Corr.lean`): with `count` holding a valid list of the cells
(`Refine/CellList.lean`), the model's list walk `RefineTrivial.cells` succeeds, leaves the
state of HexGraphIso's `refineTrivial`, and leaves in `count` the list of cells of the new
partition.

The walk is simulated against the fused pass `CellList.passGo` over the snapshot of `ptn`
(`refineTrivialFast`), which skips the singleton runs between listed starts
(`CellList.passGo_node`). The swap partition `part` is `splitCellLoop` (`part_sim`), and
`split` is `trivialSplit` (`split_sim`). The list invariant is `CellList.PassL`: unlinking
a singleton is `PassL.prune`, a cell that does not split `PassL.keep`, and a split at `c2`,
whose second fragment starts at `c1 = c2 + 1` (`splitCellLoop_spec`), `PassL.split`. Each
listed cell's end is read from `posp` (`RefineCells.PospI`), which a split keeps
(`PospI.split`).
-/

namespace NautyVerified.RefineTrivial

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine
open NautyVerified.RefineCells (upd isElt addElt isElt_eq setRep_addElt mash_lt' PospI)

theorem cvOf_upd (count : Nat → Int) (a : Nat) (v : Int) :
    cvOf (upd count a v) = CellList.upd (cvOf count) a v.toNat := by
  funext j
  simp only [cvOf, upd, CellList.upd]
  split <;> rfl

/-! ## Arrays -/

theorem upd_set {n : Nat} {f : Nat → Int} {A : Array Nat} (hA : A.size = n)
    (hf : ∀ i < n, f i = (A[i]! : Int)) {j : Nat} (v : Nat) (hj : j < n) :
    ∀ i < n, upd f j (v : Int) i = ((A.set! j v)[i]! : Int) := fun i hi => by
  simp only [upd]
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, Array.getElem!_set!_self _ _ _ (by omega)]
  · rw [ite_eq_right h, Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]; exact hf i hi

theorem labOk_set {n : Nat} {A : Array Nat} (h : LabOk A n) {j v : Nat} (hv : v < n) :
    LabOk (A.set! j v) n := fun i hi => by
  rw [Array.size_set!] at hi
  by_cases hij : j = i
  · subst hij; rw [Array.getElem!_set!_self _ _ _ hi]; exact hv
  · rw [Array.getElem!_set!_ne _ _ _ _ hij]; exact h i hi

/-! ## The swap partition -/

theorem part_sim {n M : Nat} {gr : Nat → BitVec 64} {gRow : VSet n} (hg : SetRep gr M gRow) :
    ∀ (k : Nat) (f : Nat → Int) (A : Array Nat) (c1 c2 : Int),
      A.size = n → LabOk A n → (∀ i < n, f i = (A[i]! : Int)) → 0 ≤ c1 → c2 < n →
      (part gr k f c1 c2).2.1 = (splitCellLoop gRow k A c1 c2).2.1 ∧
        (part gr k f c1 c2).2.2 = (splitCellLoop gRow k A c1 c2).2.2 ∧
        ∀ i < n, (part gr k f c1 c2).1 i = ((splitCellLoop gRow k A c1 c2).1[i]! : Int)
  | 0, f, A, c1, c2, _, _, hf, _, _ => ⟨rfl, rfl, hf⟩
  | k + 1, f, A, c1, c2, hA, hok, hf, h1, h2 => by
    rw [part, splitCellLoop]
    by_cases h12 : c1 ≤ c2
    · rw [ite_eq_left h12, ite_eq_left h12]
      have hc1 : c1.toNat < n := by omega
      have hc2 : c2.toNat < n := by omega
      have hlab : f c1.toNat = (A[c1.toNat]! : Int) := hf _ hc1
      have hin : A[c1.toNat]! < n := hok _ (by omega)
      have hmem : isElt gr (f c1.toNat).toNat = gRow.mem A[c1.toNat]! := by
        rw [hlab, Int.toNat_natCast]; exact isElt_eq hg (by have := hg.1; omega)
      dsimp only
      rw [hmem]
      by_cases hm : gRow.mem A[c1.toNat]! = true
      · rw [ite_eq_left hm, ite_eq_left hm]
        exact part_sim hg k f A (c1 + 1) c2 hA hok hf (by omega) h2
      · rw [ite_eq_right hm, ite_eq_right hm]
        have hin2 : A[c2.toNat]! < n := hok _ (by omega)
        have hA1 : (A.set! c1.toNat A[c2.toNat]!).size = n := by rw [Array.size_set!]; exact hA
        have hf1 := upd_set hA hf A[c2.toNat]! hc1
        have hf2 := upd_set hA1 hf1 A[c1.toNat]! hc2
        rw [← hf _ hc2, ← hlab] at hf2
        exact part_sim hg k _ _ c1 (c2 - 1) (by rw [Array.size_set!]; exact hA1)
          (labOk_set (labOk_set hok hin2) hin) hf2 h1 (by omega)
    · rw [ite_eq_right h12, ite_eq_right h12]
      exact ⟨rfl, rfl, hf⟩

/-! ## The split -/

theorem split_count (level : Int) (cell1 cell2 : Nat) (c1 c2 : Int) (s : St) :
    (split level cell1 cell2 c1 c2 s).count = s.count := by
  unfold split
  split
  · dsimp only; split <;> rfl
  · rfl

theorem split_posp (level : Int) (cell1 cell2 : Nat) (c1 c2 : Int) (s : St) :
    (split level cell1 cell2 c1 c2 s).posp =
      if Splits cell1 cell2 c1 c2 then upd (upd s.posp cell1 c2) c1.toNat cell2 else s.posp := by
  unfold split
  split
  · dsimp only; split <;> rfl
  · rfl

theorem split_sim {n M level cell1 cell2 : Nat} {c1 c2 : Int} {s : St} {st : RefineSt n}
    (hr : Corr M s st) (hn : st.ptn.size = n) (hc : c1 = c2 + 1) (h2n : cell2 < n) :
    Corr M (split level cell1 cell2 c1 c2 s) (trivialSplit level cell1 cell2 c1 c2 st) := by
  unfold split trivialSplit
  simp only [Splits, Int.ofNat_eq_natCast]
  by_cases hA : (cell1 : Int) ≤ c2 ∧ c1 ≤ cell2
  · simp only [ge_iff_le, hA.1, hA.2, and_self, ↓reduceIte]
    have hc1n : c1.toNat < n := by omega
    have hc2n : c2.toNat < n := by omega
    have hcell1 : cell1 < n := by omega
    have hM : n ≤ 64 * M := hr.active.1
    have hact : isElt s.active cell1 = st.active.mem cell1 := isElt_eq hr.active (by omega)
    have hptn := upd_set hn hr.ptn level hc2n
    have hB : (isElt s.active cell1 || decide (c2 - cell1 ≥ cell2 - c1)) = true ↔
        (st.active.mem cell1 = true ∨ c2.toNat - cell1 ≥ cell2 - c1.toNat) := by
      have e : (c2 - cell1 ≥ cell2 - c1) ↔ (c2.toNat - cell1 ≥ cell2 - c1.toNat) := by omega
      rw [hact, Bool.or_eq_true, decide_eq_true_iff, e]
    by_cases hb : st.active.mem cell1 = true ∨ c2.toNat - cell1 ≥ cell2 - c1.toNat
    · rw [ite_eq_left (hB.2 hb), ite_eq_left hb]
      have hact' := setRep_addElt hr.active hc1n
      by_cases hh : c1.toNat = cell2
      · rw [ite_eq_left (by omega : c1 = (cell2 : Int)), ite_eq_left (by simpa using hh)]
        exact ⟨hr.lab, hptn, hact', by rw [hr.numcells]; push_cast; rfl, by simp only; omega,
          by rw [hr.longcode]; rfl⟩
      · rw [ite_eq_right (by omega : ¬ c1 = (cell2 : Int)), ite_eq_right (by simpa using hh)]
        exact ⟨hr.lab, hptn, hact', by rw [hr.numcells]; push_cast; rfl, hr.hint,
          by rw [hr.longcode]; rfl⟩
    · rw [ite_eq_right (fun h => hb (hB.1 h)), ite_eq_right hb]
      have hact' := setRep_addElt hr.active hcell1
      by_cases hh : c2.toNat = cell1
      · rw [ite_eq_left (by omega : c2 = (cell1 : Int)), ite_eq_left (by simpa using hh)]
        exact ⟨hr.lab, hptn, hact', by rw [hr.numcells]; push_cast; rfl, by simp,
          by rw [hr.longcode]; rfl⟩
      · rw [ite_eq_right (by omega : ¬ c2 = (cell1 : Int)), ite_eq_right (by simpa using hh)]
        exact ⟨hr.lab, hptn, hact', by rw [hr.numcells]; push_cast; rfl, hr.hint,
          by rw [hr.longcode]; rfl⟩
  · rw [ite_eq_right hA, ite_eq_right (fun h => hA ⟨h.1, h.2⟩)]
    exact hr

/-! ## One nonsingleton cell -/

/-- A nonsingleton listed cell `[c, e]`: the model's partition and split hold
`trivialCell`'s state, the partition ends with `c1 = c2 + 1`, and the new partition has
`ptn[c2] = level` exactly when the cell splits. -/
theorem cell_sim {n M level c e : Nat} {gr : Nat → BitVec 64} {gRow : VSet n}
    (hg : SetRep gr M gRow) {s : St} {st : RefineSt n} (hr : Corr M s st) (hok : StOk n level st)
    (hce : c < e) (hen : e < n) :
    let r := part gr (e - c + 2) s.lab c e
    Corr M (split level c e r.2.1 r.2.2 { s with lab := r.1 }) (trivialCell level gRow c e st) ∧
      r.2.1 = r.2.2 + 1 ∧ (c : Int) ≤ r.2.1 ∧ r.2.1 ≤ e + 1 ∧
      (trivialCell level gRow c e st).ptn =
        if Splits c e r.2.1 r.2.2 then st.ptn.set! r.2.2.toNat level else st.ptn := by
  intro r
  have hls := hok.labSize
  obtain ⟨q1, q2, q3⟩ := part_sim hg (e - c + 2) s.lab st.lab c e hls
    hok.labOk hr.lab (by omega) (by omega)
  obtain ⟨p1, p2, -⟩ := splitCellLoop_spec (gRow := gRow) (e + 1 - c) (e - c + 2) st.lab c e
    (by omega) (by rw [hls]; omega) (by omega) (by omega)
  have hcnt := List.countP_le_length (p := (gRow.mem ·)) (l := segN st.lab (c : Int).toNat (e + 1 - c))
  rw [segN_length] at hcnt
  have hT : trivialCell level gRow c e st =
      trivialSplit level c e r.2.1 r.2.2 { st with lab := (splitCellLoop gRow (e - c + 2) st.lab c e).1 } := by
    rw [trivialCell, ite_eq_right (by simp; omega)]
    simp only [Int.ofNat_eq_natCast]
    rw [q1, q2]
  have hc : r.2.1 = r.2.2 + 1 := by simp only [r]; rw [q1, q2, p1, p2]; omega
  refine ⟨?_, hc, by simp only [r]; rw [q1, p1]; omega, by simp only [r]; rw [q1, p1]; omega, ?_⟩
  · rw [hT]
    exact split_sim ⟨q3, hr.ptn, hr.active, hr.numcells, hr.hint, hr.longcode⟩ hok.ptnSize hc hen
  · rw [hT, trivialSplit_ptn_eq]
    simp only [Splits, Int.ofNat_eq_natCast]

/-! ## The walk -/

theorem passGo_ge {σ : Type} (stepC : Nat → Nat → σ → σ) (ptn0 : Array Nat) (level n F c : Nat)
    (s : σ) (hc : ¬ c < n) : CellList.passGo stepC ptn0 level n F c s = s := by
  cases F <;> simp [CellList.passGo, hc]

theorem cells_ge (P : Par) (gr : Nat → BitVec 64) (k c prev : Nat) (s : St) (hc : ¬ c < P.n) :
    cells P gr k c prev s = some s := by
  cases k <;> simp [cells, hc]

theorem corr_count {n M : Nat} {s : St} {st : RefineSt n} (hr : Corr M s st) (X : Nat → Int) :
    Corr M { s with count := X } st :=
  ⟨hr.lab, hr.ptn, hr.active, hr.numcells, hr.hint, hr.longcode⟩

theorem list_sim {n level : Nat} {P : Par} {gr : Nat → BitVec 64} {gRow : VSet n}
    (hnP : P.n = n) (hl : P.level = level) (hg : SetRep gr P.m gRow) {ptn0 : Array Nat}
    (hp0 : ptn0.size = n) (hend : ptn0[n - 1]! ≤ level) (hn : 0 < n) :
    ∀ (k c prev : Nat) (s : St) (st : RefineSt n) (F : Nat), c ≤ n → n - c ≤ k → n - c ≤ F →
      Corr P.m s st → (∀ j, c ≤ j → j < n → st.ptn[j]! = ptn0[j]!) → StOk n level st →
      CellList.PassL (cvOf s.count) st.ptn level n prev c → PospI s.posp st.ptn level n →
      ∃ s', cells P gr k c prev s = some s' ∧
        Corr P.m s' (CellList.passGo (trivialCell level gRow) ptn0 level n F c st) ∧
        CellList.ListOk (cvOf s'.count)
          (CellList.passGo (trivialCell level gRow) ptn0 level n F c st).ptn level n ∧
        PospI s'.posp (CellList.passGo (trivialCell level gRow) ptn0 level n F c st).ptn level n
  | k, c, prev, s, st, F, hc, hk, hF, hr, hag, hok, hL, hP => by
    by_cases hcn : c < n
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨hs, hr'⟩ := hL.next hcn
      generalize hnx : cvOf s.count c = nx at hs hr'
      have hcnx := hs.lt
      have hnxn := hr'.le
      have hnext : s.count c = (nx : Int) := by
        rw [← hnx]; simp only [cvOf] at hnx ⊢; omega
      have hpc := hL.prev_lt
      have hsk0 : CellList.Skip ptn0 level c nx :=
        hs.congr fun j h1 h2 => (hag j h1 (by omega)).symm
      obtain ⟨F', hF', hR⟩ := CellList.passGo_node (trivialCell level gRow)
        (CellList.trivialCell_id level gRow) st hp0 hend hcn hsk0 hnxn hF
      rw [hR]
      have hspec := Spec.cellEnd_spec hp0 hcn hend
      have hcnP : c < P.n := by rw [hnP]; exact hcn
      generalize hen : Hex.GraphIso.Nauty.cellEnd ptn0 level c = e at hspec hR ⊢
      obtain ⟨he1, he2, he3, he4⟩ := hspec
      have hendc : CellList.IsEnd st.ptn level c e :=
        ⟨he1, by rw [hag e he1 he2]; exact he3,
          fun i h1 h2 => by rw [hag i h1 (by omega)]; exact he4 i h1 h2,
          by rw [hok.ptnSize]; exact he2⟩
      have hst := hL.start
      have hpe : s.posp c = (e : Int) := by
        obtain ⟨e', he', hie'⟩ := hP c hcn hst
        rw [he', hie'.unique hendc]
      rw [cells, ite_eq_left hcnP]
      dsimp only
      rw [hnext, ite_eq_right (by omega), hpe, ite_eq_right (by rw [hnP]; omega), Int.toNat_natCast]
      have hent : e < nx := (CellList.Skip.after_end hendc hs).1
      have hnat : (nx : Int).toNat = nx := Int.toNat_natCast nx
      by_cases hce' : c = e
      · subst hce'
        rw [ite_eq_left rfl, CellList.trivialCell_id, hnat]
        have hsing : st.ptn[c]! ≤ level := hendc.stop
        by_cases hc0 : c = 0
        · subst hc0
          rw [ite_eq_left rfl]
          have hp0' : prev = 0 := by omega
          subst hp0'
          have hk' := hL.keep hcn
          rw [hnx] at hk'
          exact list_sim hnP hl hg hp0 hend hn k nx 0 s st F' hnxn (by omega) hF' hr
            (fun j h1 h2 => hag j (by omega) h2) hok hk' hP
        · rw [ite_eq_right hc0]
          have hpr := hL.prune hcn hc0 hsing
          rw [hnx] at hpr
          have hcv : cvOf (upd s.count prev (nx : Int)) = CellList.upd (cvOf s.count) prev nx := by
            rw [cvOf_upd, hnat]
          exact list_sim hnP hl hg hp0 hend hn k nx prev { s with count := upd s.count prev (nx : Int) }
            st F' hnxn (by omega) hF' (corr_count hr _)
            (fun j h1 h2 => hag j (by omega) h2) hok (by simp only; rw [hcv]; exact hpr) hP
      · rw [ite_eq_right hce']
        have hlt : c < e := by omega
        obtain ⟨hr1, hc12, hc1lo, hc1hi, hptn⟩ := cell_sim (level := level) hg hr hok hlt he2
        rw [hl]
        generalize part gr (e - c + 2) s.lab c e = r at hr1 hc12 hc1lo hc1hi hptn ⊢
        obtain ⟨lab1, c1, c2⟩ := r
        simp only at hr1 hc12 hc1lo hc1hi hptn ⊢
        have hokN : StOk n level (trivialCell level gRow c e st) := trivialCell_stOk hok he2
        have hcnt : (split (level : Int) c e c1 c2 { s with lab := lab1 }).count = s.count :=
          split_count _ _ _ _ _ _
        by_cases hsp : Splits c e c1 c2
        · rw [ite_eq_left hsp]
          rw [ite_eq_left hsp] at hptn
          have hc2n : c2.toNat < e := by simp only [Splits] at hsp; omega
          have hsplit := hL.split hcn hendc (c2 := c2.toNat) (by simp only [Splits] at hsp; omega) hc2n
          rw [← hptn, hnx] at hsplit
          have hc1n : c1.toNat = c2.toNat + 1 := by simp only [Splits] at hsp; omega
          have hcv : cvOf (upd (upd (split (level : Int) c e c1 c2 { s with lab := lab1 }).count
              (c2.toNat + 1) (nx : Int)) c c1) =
              CellList.upd (CellList.upd (cvOf s.count) (c2.toNat + 1) nx) c (c2.toNat + 1) := by
            rw [cvOf_upd, cvOf_upd, hcnt, hnat, hc1n]
          have hagN : ∀ j, nx ≤ j → j < n → (trivialCell level gRow c e st).ptn[j]! = ptn0[j]! :=
            fun j h1 h2 => by
              rw [hptn, Array.getElem!_set!_ne _ _ _ _ (by omega)]; exact hag j (by omega) h2
          have hpsN : PospI (split (level : Int) c e c1 c2 { s with lab := lab1 }).posp
              (trivialCell level gRow c e st).ptn level n := by
            rw [split_posp, ite_eq_left hsp, hptn, hc1n,
              show c2 = ((c2.toNat : Nat) : Int) by simp only [Splits] at hsp; omega]
            rw [Int.toNat_natCast]
            exact hP.split hst hendc (by simp only [Splits] at hsp; omega) hc2n
          rw [hc1n]
          exact list_sim hnP hl hg hp0 hend hn k nx (c2.toNat + 1) _ _ F' hnxn (by omega) hF'
            (corr_count hr1 _) hagN hokN (by simp only; rw [hcv]; exact hsplit) hpsN
        · rw [ite_eq_right hsp]
          rw [ite_eq_right hsp] at hptn
          have hk' := hL.keep hcn
          rw [hnx, ← hptn] at hk'
          have hagN : ∀ j, nx ≤ j → j < n → (trivialCell level gRow c e st).ptn[j]! = ptn0[j]! :=
            fun j h1 h2 => by rw [hptn]; exact hag j (by omega) h2
          have hpsN : PospI (split (level : Int) c e c1 c2 { s with lab := lab1 }).posp
              (trivialCell level gRow c e st).ptn level n := by
            rw [split_posp, ite_eq_right hsp, hptn]; exact hP
          exact list_sim hnP hl hg hp0 hend hn k nx c _ _ F' hnxn (by omega) hF'
            hr1 hagN hokN (by rw [hcnt]; exact hk') hpsN
    · refine ⟨s, cells_ge P gr k c prev s (by rw [hnP]; exact hcn), ?_, ?_, ?_⟩
      · rw [passGo_ge _ _ _ _ _ _ _ hcn]; exact hr
      · rw [passGo_ge _ _ _ _ _ _ _ hcn]
        rw [show c = n by omega] at hL; exact hL.done hn
      · rw [passGo_ge _ _ _ _ _ _ _ hcn]; exact hP
  termination_by k => k

/-! ## The pass -/

theorem dom_of {n level split1 : Nat} {st : RefineSt n} {P : Par} {s : St}
    (hnP : P.n = n) (hl : P.level = (level : Int)) (hs1 : P.split1 = split1) (hm31 : 64 * P.m < 2 ^ 31)
    (hn30 : n < 2 ^ 30) (hok : StOk n level st) (hnc : st.numcells < n) (h1n : split1 < n)
    (hcode : st.longcode < 32768) (hr : Corr P.m s st) : Dom P s := by
  have hend : st.ptn[n - 1]! ≤ level := by have := hok.ptnEnd; rwa [hok.ptnSize] at this
  refine ⟨by omega, by rw [hnP]; exact hr.active.1, hm31, by omega, ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [hnP, hl, hr.ptn _ (by omega)]; exact_mod_cast hend
  · rw [hnP] at hi
    have := hok.labOk i (by rw [hok.labSize]; exact hi)
    rw [hr.lab i hi, hnP]; omega
  · rw [hr.numcells, hnP]; omega
  · rw [hr.longcode]; exact hcode

theorem run_refineTrivial : RunHex := by
  intro n ctx level split1 st P s hnP hl hs1 hm31 hn30 hg hok hnc h1n hcode hr hlist hP
  have hdom := dom_of hnP hl hs1 hm31 hn30 hok hnc h1n hcode hr
  have hend : st.ptn[n - 1]! ≤ level := by have := hok.ptnEnd; rwa [hok.ptnSize] at this
  have hv : st.lab[split1]! < n := hok.labOk split1 (by rw [hok.labSize]; exact h1n)
  have hrow : row P (s.lab P.split1).toNat = fun k => P.g (st.lab[split1]! * P.m + k) := by
    rw [hs1, hr.lab split1 h1n, Int.toNat_natCast]; rfl
  have hR : refineTrivial ctx level split1 st =
      CellList.passGo (trivialCell level ctx.g[st.lab[split1]!]!) st.ptn level n n 0 st := by
    rw [refineTrivial_eq_fast, refineTrivialFast, CellList.trivialGo_eq]
  obtain ⟨s', hs', hr', hL', hP'⟩ := list_sim hnP hl (hg _ hv) hok.ptnSize hend (by omega)
    (P.n + 1) 0 0 s st n (Nat.zero_le _) (by omega) (by omega) hr (fun _ _ _ => rfl) hok
    (CellList.PassL.init hlist) hP
  refine ⟨s', ?_, ?_, ?_, ?_⟩
  · rw [run, ite_eq_left hdom, hrow]; exact hs'
  · rw [hR]; exact hr'
  · rw [hR]; exact hL'
  · rw [hR]; exact hP'

end NautyVerified.RefineTrivial
