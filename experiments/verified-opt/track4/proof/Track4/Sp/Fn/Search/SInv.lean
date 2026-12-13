import Track4.Sp.Lib.Link
import NautyVerified.Spec.SparseSweepOk
import HexGraphIso.Nauty.Sparse.Depth
import NautyVerified.Spec.PartOk
import NautyVerified.Spec.Processnode
import NautyVerified.Spec.Firstterminal
import NautyVerified.Spec.Recover
import NautyVerified.Spec.Testcanlab
import NautyVerified.Spec.Updatecan
import NautyVerified.Spec.Bestcell

/-!
# `SInv` across the search's steps (shared by `firstpathnode0` and `othernode0`)

Verbatim port of the CompCert-free parts of the Clight development's
`NautyVerified/Proofs/Search/Node/InvSteps.lean`, `Compare.lean` (`cmpFirst`, `cmpCanon`,
`compareCodes_eq`) and `ProcFacts.lean` (`SInv.visitSt`, `SInv.broken`, `SInv.brokenSt`), stated
for `Track4.Sp.NautyState.SInv` (itself a verbatim copy of Clight `SInv`).

`SInv` splits into the partition facts (`NautyVerified.Spec.PartFacts`, closed across a node's steps by
`Spec/PartOk.lean`) and the rest, `SRest`. `SInv.of` reassembles `SInv`, and each
`SRest.<step>` keeps `SRest` across one of HexGraphIso's search steps.

Not ported (it needs `Proofs/Search/Node/OkFirst.lean`'s `SweepOkFirst₀`, outside the
importable globs): `SInv.brokenStFirst`. `SInv.broken` is the general lemma both sweep
versions are instances of.
-/

namespace Track4.Sp.NautyState

open NautyVerified.Spec NautyVerified.Spec.SearchInf
open Hex.GraphIso.Nauty hiding Search

set_option linter.unusedSimpArgs false

variable {n : Nat} {κ : Type}

/-! ## The states after `breakout` and after the refinement (Clight `Breakout.lean`, `Doref.lean`) -/

/-- The state after `breakout`. -/
abbrev brokenSt {n : Nat} {κ : Type} (level tc tv : Nat) (st : SearchState n κ) :
    SearchState n κ :=
  { st with
    lab := (breakout n st.lab st.ptn (level + 1) tc tv).1
    ptn := (breakout n st.lab st.ptn (level + 1) tc tv).2.1
    active := (breakout n st.lab st.ptn (level + 1) tc tv).2.2 }

/-- `refine`'s state after a node's refinement. -/
abbrev visitSt {n : Nat} (ctx : Hex.SparseGraph n) (level numcells : Nat) (st : Search n) : Search n :=
  { st with
    lab := (Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active numcells).lab
    ptn := (Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active numcells).ptn
    active := (Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active numcells).active }

/-! ## `compareCodes` in two steps (Clight `Compare.lean`) -/

/-- The comparison with the first leaf's code. -/
def cmpFirst (level code : Nat) (st : SearchState n κ) : SearchState n κ :=
  if st.eqlevFirst == level - 1 ∧ code == st.firstcode[level]! then
    { st with eqlevFirst := level } else st

/-- The comparison with the best leaf's code, and the update of its code. -/
def cmpCanon (level code : Nat) (st : SearchState n κ) : SearchState n κ :=
  let st :=
    if st.eqlevCanon == Int.ofNat level - 1 then
      if code < st.canoncode[level]! then { st with compCanon := -1 }
      else if code > st.canoncode[level]! then { st with compCanon := 1 }
      else { st with compCanon := 0, eqlevCanon := Int.ofNat level }
    else st
  if st.compCanon > (0 : Int) then { st with canoncode := st.canoncode.set! level code } else st

theorem compareCodes_eq (level code : Nat) (st : SearchState n κ) :
    compareCodes level code st = cmpCanon level code (cmpFirst level code st) := by
  unfold compareCodes cmpCanon cmpFirst
  simp only [Id.run, bind, pure]
  cases h1 : (st.eqlevFirst == level - 1) <;>
  cases h2 : (code == st.firstcode[level]!) <;>
  cases h3 : (st.eqlevCanon == Int.ofNat level - 1) <;>
  by_cases hc : code < st.canoncode[level]! <;>
  by_cases hd : code > st.canoncode[level]! <;>
  by_cases he : st.compCanon > (0 : Int) <;>
  simp (config := {decide := true}) only [h1, h2, h3, hc, hd, he, ite_true, ite_false, and_self,
    and_true, true_and, and_false, false_and, Bool.false_eq_true] <;> rfl

/-- The best-leaf comparison. -/
def cmpCanonA (level code : Nat) (st : SearchState n κ) : SearchState n κ :=
  if st.eqlevCanon == Int.ofNat level - 1 then
    if code < st.canoncode[level]! then { st with compCanon := -1 }
    else if code > st.canoncode[level]! then { st with compCanon := 1 }
    else { st with compCanon := 0, eqlevCanon := Int.ofNat level }
  else st

/-- Saving the code when the node is better. -/
def cmpCanonB (level code : Nat) (st : SearchState n κ) : SearchState n κ :=
  if st.compCanon > (0 : Int) then { st with canoncode := st.canoncode.set! level code } else st

theorem cmpCanon_eq (level code : Nat) (st : SearchState n κ) :
    cmpCanon level code st = cmpCanonB level code (cmpCanonA level code st) := rfl

/-! ## Partition facts (Clight `Laws.lean`'s `PartFactsG`, for any carried store) -/

/-- The partition facts of a node's state (`NautyVerified.Spec.SearchInf.PartFacts` for any
carried store; the sparse ports use it in the dense one's place). -/
structure PartFacts {κ : Type} (n level numcells : Nat) (st : SearchState n κ) : Prop where
  labSize : st.lab.size = n
  labSmall : ∀ i < n, st.lab[i]! < n
  labSurj : ∀ v < n, ∃ i < n, st.lab[i]! = v
  ptnSize : st.ptn.size = n
  ptnVals : ∀ i < n, st.ptn[i]! ≤ level ∨ st.ptn[i]! = nautyInfinity
  ptnLast : st.ptn[n - 1]! ≤ 1
  count : numcells = bcount st.ptn level n
  levelLe : level ≤ numcells
  numcellsLe : numcells ≤ n

theorem PartFacts.congr {level numcells : Nat} {s t : SearchState n κ}
    (h : PartFacts n level numcells s) (hl : t.lab = s.lab) (hp : t.ptn = s.ptn) :
    PartFacts n level numcells t := by
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := h
  exact ⟨hl ▸ a, hl ▸ b, hl ▸ c, hp ▸ d, hp ▸ e, hp ▸ f, hp ▸ g, i, j⟩

/-- The partition facts of a renamed state of the sparse run at `n + 2` (Clight
`sparse_partFacts`). -/
theorem sparse_partFacts {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level numcells : Nat}
    {s : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (hok : SearchOk G.toDense level numcells s.frame) (t : Array Int) :
    PartFacts n level numcells (twG (phi (n + 2) nautyInfinity) t s) := by
  have h := (SearchInf.PartOk.of_tw hn hok t).facts hn0 hn
  exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

/-- The partition facts at a node call satisfying `SparseNodeOk₀`. -/
theorem sparseNodeOk₀_partFacts {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {first : Bool}
    {level numcells : Nat} {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : SparseNodeOk₀ G first level numcells st) : PartFacts n level numcells st := by
  obtain ⟨t, s, rfl, -, hni, -⟩ := h
  exact sparse_partFacts hn0 hn hni.ok t

/-- The partition facts after the policy's refinement of a `SparseNodeOk₀` node (Clight
`sparse_visit_part`). -/
theorem sparse_visit_part {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {first : Bool}
    {level nc : Nat} {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (h : SparseNodeOk₀ G first level nc st) :
    PartFacts n level (Sparse.visit (.ofGraph G.graph) level nc st).1
      (Sparse.visit (.ofGraph G.graph) level nc st).2.2 := by
  obtain ⟨t, s, rfl, hlevel, hni, -⟩ := h
  have hln := sparse_level_le' hni
  rw [sparse_visit_twG t _ level nc s (by omega) (by omega)]
  exact sparse_partFacts hn0 hn (hni.visit_ready hn0 hlevel).ok t

/-! ## `SRest` (Clight `InvSteps.lean`) -/

/-- The part of `SInv` that is not about the partition. -/
structure SRest (st : Search n) : Prop where
  codesSmall : ∀ i < n + 2, st.firstcode[i]! < 32768 ∧ st.canoncode[i]! < 32768
  firsttcRange : ∀ i < n + 2, -1 ≤ st.firsttc[i]! ∧ st.firsttc[i]! < n
  workpermSmall : ∀ i < n, st.workperm[i]! < n
  samerows : st.samerows ≤ n
  workpermSize : st.workperm.size = n
  firstlabSize : st.firstlab.size = n
  canonlabSize : st.canonlab.size = n
  firstcodeSize : st.firstcode.size = n + 2
  canoncodeSize : st.canoncode.size = n + 2
  firsttcSize : st.firsttc.size = n + 2
  canongSize : st.canong.offsets.size = n + 1
  scalars : st.gcaFirst < 2147483648 ∧ st.gcaCanon < 2147483648 ∧
    st.noncheaplevel < 2147483648 ∧ st.allsamelevel < 2147483648 ∧
    st.eqlevFirst < 2147483648 ∧ -1 ≤ st.eqlevCanon ∧ st.eqlevCanon < 2147483648 ∧
    -1 ≤ st.compCanon ∧ st.compCanon ≤ 1 ∧ st.canonlevel < 2147483648 ∧
    st.stabvertex < 2147483648 ∧ st.cosetindex < 2147483648
  wsCap : st.wsCap = wsPairs
  maxlevelLe : st.maxlevel ≤ n
  numorbitsLe : st.numorbits ≤ n
  orbitsDesc : Hex.GraphIso.Nauty.Orbit.Descending st.orbits n

theorem SInv.rest {st : Search n} (h : SInv st) : SRest st :=
  { codesSmall := h.codesSmall, firsttcRange := h.firsttcRange, workpermSmall := h.workpermSmall
    samerows := h.samerows, workpermSize := h.workpermSize, firstlabSize := h.firstlabSize
    canonlabSize := h.canonlabSize, firstcodeSize := h.firstcodeSize
    canoncodeSize := h.canoncodeSize, firsttcSize := h.firsttcSize, canongSize := h.canongSize
    scalars := h.scalars, wsCap := h.wsCap, maxlevelLe := h.maxlevelLe
    numorbitsLe := h.numorbitsLe, orbitsDesc := h.orbitsDesc }

/-- `SInv` from the partition facts at a level `≤ n` and the rest. -/
theorem SInv.of {level numcells : Nat} {st : Search n} (hp : PartFacts n level numcells st)
    (hr : SRest st) : SInv st where
  labSize := hp.labSize
  labSmall := hp.labSmall
  labSurj := hp.labSurj
  ptnSize := hp.ptnSize
  ptnVals := fun i hi => by
    rcases hp.ptnVals i hi with h | h
    · have := hp.levelLe; have := hp.numcellsLe; exact .inl (by omega)
    · exact .inr h
  ptnLast := hp.ptnLast
  orbitsSmall := fun i hi => Nat.lt_of_le_of_lt (hr.orbitsDesc.2 i hi) hi
  codesSmall := hr.codesSmall
  firsttcRange := hr.firsttcRange
  workpermSmall := hr.workpermSmall
  samerows := hr.samerows
  orbitsSize := hr.orbitsDesc.1
  workpermSize := hr.workpermSize
  firstlabSize := hr.firstlabSize
  canonlabSize := hr.canonlabSize
  firstcodeSize := hr.firstcodeSize
  canoncodeSize := hr.canoncodeSize
  firsttcSize := hr.firsttcSize
  canongSize := hr.canongSize
  scalars := hr.scalars
  wsCap := hr.wsCap
  maxlevelLe := hr.maxlevelLe
  numorbitsLe := hr.numorbitsLe
  orbitsDesc := hr.orbitsDesc

/-! ## Steps that change only the partition, the active set or counters -/

/-- `SRest` reads none of `lab`, `ptn`, `active`, `fixedpts`, `autos` and the counters
other than `maxlevel` and `numorbits`. -/
theorem SRest.congr {st st' : Search n} (h : SRest st) (h1 : st'.firstcode = st.firstcode)
    (h2 : st'.canoncode = st.canoncode) (h3 : st'.firsttc = st.firsttc)
    (h4 : st'.workperm = st.workperm) (h5 : st'.samerows = st.samerows)
    (h6 : st'.firstlab = st.firstlab) (h7 : st'.canonlab = st.canonlab)
    (h8 : st'.canong = st.canong) (h9 : st'.gcaFirst = st.gcaFirst)
    (h10 : st'.gcaCanon = st.gcaCanon) (h11 : st'.noncheaplevel = st.noncheaplevel)
    (h12 : st'.allsamelevel = st.allsamelevel) (h13 : st'.eqlevFirst = st.eqlevFirst)
    (h14 : st'.eqlevCanon = st.eqlevCanon) (h15 : st'.compCanon = st.compCanon)
    (h16 : st'.canonlevel = st.canonlevel) (h17 : st'.stabvertex = st.stabvertex)
    (h18 : st'.cosetindex = st.cosetindex) (h19 : st'.wsCap = st.wsCap)
    (h20 : st'.maxlevel = st.maxlevel) (h21 : st'.numorbits = st.numorbits)
    (h22 : st'.orbits = st.orbits) : SRest st' := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, mm, o, p, q, r⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22] <;> assumption

theorem SRest.visit {ctx : Hex.SparseGraph n} {level numcells : Nat} {st : Search n} (h : SRest st) :
    SRest (Track4.Sp.Hx.visit ctx level numcells st).2.2 :=
  h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The refinement code `visit` returns is below `2^15`. -/
theorem visit_code_lt (ctx : Hex.SparseGraph n) (level numcells : Nat) (st : Search n) :
    (Track4.Sp.Hx.visit ctx level numcells st).2.1 < 32767 := by
  show (Sparse.refineWith (.ofGraph ctx) level st.lab st.ptn st.active numcells
    (.fresh n)).longcode < 32767
  exact Sparse.refineWith_code_lt _ _ _ _ _ _ _

theorem SRest.afterSweep {first : Bool} {level tcellsize index : Nat} {st : Search n}
    (h : SRest st) : SRest (Hex.GraphIso.Nauty.afterSweep first level tcellsize index st) := by
  unfold Hex.GraphIso.Nauty.afterSweep
  split
  · have := h.scalars
    exact { h with scalars := by simp only; omega }
  · exact h

theorem SRest.afterChildFirst {level tv1 : Nat} {st : Search n} (h : SRest st)
    (hl : level < 2147483648) (ht : tv1 < 2147483648) :
    SRest (Hex.GraphIso.Nauty.afterChildFirst level tv1 st) := by
  have := h.scalars
  exact { h with scalars := by simp only [Hex.GraphIso.Nauty.afterChildFirst]; omega }

theorem SRest.child {first : Bool} {level tc tv : Nat} {st : Search n} (h : SRest st)
    (ht : tv < 2147483648) : SRest (Hex.GraphIso.Nauty.child first level tc tv st) := by
  cases first
  · simp only [Hex.GraphIso.Nauty.child, Bool.false_eq_true, ite_false]
    exact h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · simp only [Hex.GraphIso.Nauty.child, ite_true]
    have := h.scalars
    exact { h with scalars := by simp only; omega }

theorem SRest.cheapCheck {first : Bool} {level : Nat} {st : Search n} (h : SRest st)
    (hl : level + 1 < 2147483648) : SRest (Hex.GraphIso.Nauty.cheapCheck first level st) := by
  unfold Hex.GraphIso.Nauty.cheapCheck
  split
  · have := h.scalars
    exact { h with scalars := by simp only; omega }
  · exact h

theorem SRest.recover {inf level : Nat} {st : Search n} (h : SRest st)
    (hl : level + 1 < 2147483648) : SRest (Hex.GraphIso.Nauty.recover inf level st) := by
  rw [← recover_eq, recoverLevels_upd]
  have h' : SRest (recoverPtn inf level st) := by
    rw [recoverPtn_eq]
    exact h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have := h'.scalars
  refine { h' with scalars := ?_ }
  simp only
  refine ⟨this.1, ?_, ?_, this.2.2.2.1, ?_, ?_, ?_, ?_, ?_, this.2.2.2.2.2.2.2.2.2.1,
    this.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2⟩ <;> split <;>
    (try simp only [Int.ofNat_eq_natCast] at *) <;> omega

/-! ## Array updates -/

theorem getElem!_set!_or {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α) (j : Nat) :
    (a.set! i v)[j]! = v ∨ (a.set! i v)[j]! = a[j]! := by
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < a.size
    · left; simp [hi]
    · right; simp [hi]
  · right
    by_cases hj : j < a.size
    · rw [getElem!_pos (a.set! i v) j (by simpa using hj), getElem!_pos a j hj]
      exact Array.getElem_setIfInBounds_ne hj hij
    · rw [getElem!_neg (a.set! i v) j (by simpa using hj), getElem!_neg a j hj]

theorem forall_set! {α : Type} [Inhabited α] {P : α → Prop} {a : Array α} {N : Nat}
    (h : ∀ j < N, P a[j]!) {v : α} (hv : P v) (i : Nat) : ∀ j < N, P (a.set! i v)[j]! :=
  fun j hj => (getElem!_set!_or a i v j).elim (fun e => by rw [e]; exact hv)
    (fun e => by rw [e]; exact h j hj)

theorem codes_set {st : Search n} (h : SRest st) {i v : Nat} (hv : v < 32768) :
    (∀ j < n + 2, (st.firstcode.set! i v)[j]! < 32768) ∧
      ∀ j < n + 2, (st.canoncode.set! i v)[j]! < 32768 :=
  ⟨forall_set! (P := (· < 32768)) (fun j hj => (h.codesSmall j hj).1) hv i,
   forall_set! (P := (· < 32768)) (fun j hj => (h.codesSmall j hj).2) hv i⟩

/-! ## The code comparisons -/

theorem SRest.recordFirst {level code : Nat} {st : Search n} (h : SRest st) (hc : code < 32768) :
    SRest (Hex.GraphIso.Nauty.recordFirst level code st) :=
  { h with
    codesSmall := fun j hj => ⟨(codes_set h hc).1 j hj, (h.codesSmall j hj).2⟩
    firstcodeSize := by simp only [Hex.GraphIso.Nauty.recordFirst, Array.size_set!]; exact h.firstcodeSize }

theorem SRest.compareCodes {level code : Nat} {st : Search n} (h : SRest st)
    (hl : level < 2147483648) (hc : code < 32768) :
    SRest (Hex.GraphIso.Nauty.compareCodes level code st) := by
  rw [compareCodes_eq]
  have h1 : SRest (cmpFirst level code st) := by
    unfold cmpFirst
    split
    · have := h.scalars
      exact { h with scalars := by simp only; omega }
    · exact h
  rw [cmpCanon_eq]
  have h2 : SRest (cmpCanonA level code (cmpFirst level code st)) := by
    have := h1.scalars
    unfold cmpCanonA
    split
    · split
      · exact { h1 with scalars := by simp only; omega }
      · split
        · exact { h1 with scalars := by simp only; omega }
        · exact { h1 with scalars := by simp only [Int.ofNat_eq_natCast]; omega }
    · exact h1
  unfold cmpCanonB
  split
  · exact { h2 with
      codesSmall := fun j hj => ⟨(h2.codesSmall j hj).1, (codes_set h2 hc).2 j hj⟩
      canoncodeSize := by simp only [Array.size_set!]; exact h2.canoncodeSize }
  · exact h2

/-! ## The first leaf -/

theorem SRest.firstterminal {level : Nat} {st : Search n} (h : SRest st) (hl : level ≤ n)
    (hn : n < 1073741824) (hlab : st.lab.size = n) :
    SRest (Hex.GraphIso.Nauty.firstterminal level st) := by
  rw [firstterminal_eq]
  have := h.scalars
  have hfc := h.firstcodeSize
  have hcc := h.canoncodeSize
  have hfs : ∀ j < n + 2, (st.firstcode.set! (level + 1) codeSentinel)[j]! < 32768 :=
    forall_set! (P := (· < 32768)) (fun j hj => (h.codesSmall j hj).1) (by decide) _
  refine
    { codesSmall := fun j hj => ⟨hfs j hj, ?_⟩
      firsttcRange := forall_set! (P := fun x : Int => -1 ≤ x ∧ x < (n : Int)) h.firsttcRange
        ⟨by decide, by omega⟩ _
      workpermSmall := h.workpermSmall
      samerows := Nat.zero_le _
      workpermSize := h.workpermSize
      firstlabSize := hlab
      canonlabSize := hlab
      firstcodeSize := by simp only [Array.size_set!]; exact hfc
      canoncodeSize := by simp only [Array.size_set!, ccCopy_size]; exact hcc
      firsttcSize := by simp only [Array.size_set!]; exact h.firsttcSize
      canongSize := h.canongSize
      scalars := by simp only [Int.ofNat_eq_natCast]; omega
      wsCap := h.wsCap
      maxlevelLe := hl
      numorbitsLe := h.numorbitsLe
      orbitsDesc := h.orbitsDesc }
  refine forall_set! (P := (· < 32768)) (fun j hj => ?_) (by decide) _ j hj
  rw [ccCopy_get _ _ _ (by omega)]
  split
  · exact hfs j hj
  · exact (h.codesSmall j hj).2

/-! ## Target cells -/

/-- Below `n` cells, some position is inside a nontrivial cell. -/
theorem exists_gt_of_bcount {ptn : Array Nat} {level : Nat} (h : bcount ptn level n < n) :
    ∃ x < n, level < ptn[x]! := by
  apply Classical.byContradiction
  intro hne
  have hall : ∀ q ∈ List.range n, decide (ptn[q]! ≤ level) = true := fun q hq => by
    have hq' : q < n := List.mem_range.1 hq
    simp only [decide_eq_true_eq]
    exact Nat.le_of_not_lt fun hlt => hne ⟨q, hq', hlt⟩
  rw [bcount, List.countP_eq_length.2 hall, List.length_range] at h
  exact Nat.lt_irrefl _ h

theorem SRest.chooseTarget {first : Bool} {ctx : Hex.SparseGraph n} {tcLevel level numcells : Nat}
    {st : Search n} (h : SRest st) (hl : level < 2147483648)
    (hpos : first = true → numcells ≠ n →
      (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tcLevel (-1)).1 < n) :
    SRest (Track4.Sp.Hx.chooseTarget first ctx tcLevel level numcells st).2.2.2 := by
  unfold Track4.Sp.Hx.chooseTarget
  have := h.scalars
  cases first <;> simp only [Id.run, pure, Bool.not_true, Bool.not_false, Bool.false_and,
    Bool.true_and, Bool.false_eq_true, ite_false, ite_true] <;> repeat' split
  all_goals first
    | exact h
    | exact { h with scalars := by simp only; omega }
    | (refine { h with
         firsttcRange := forall_set! (P := fun x : Int => -1 ≤ x ∧ x < (n : Int)) h.firsttcRange
           ⟨?_, ?_⟩ _
         firsttcSize := by simp only [Array.size_set!]; exact h.firsttcSize } <;>
       (try simp only [Int.ofNat_eq_natCast]) <;>
       first | omega | (have hp := hpos rfl (by simp_all); omega))

/-- The target cell chosen below `n` cells starts inside the partition. -/
theorem PartFacts.target_lt {ctx : Hex.SparseGraph n} {level numcells tcLevel : Nat} {st : Search n}
    (hp : PartFacts n level numcells st) (h1 : 1 ≤ level) (hlt : numcells < n)
    (hperm : st.lab.toList.Perm (List.range n)) (hint : Int) :
    (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tcLevel hint).1 < n :=
  (sparse_targetcell_lt ctx st.lab st.ptn level tcLevel hint hperm hp.ptnSize
    (Nat.le_trans hp.ptnLast h1) (hp.count ▸ hlt)).1

/-! ## Leaves -/

theorem SRest.scatter {st : Search n} (h : SRest st) (hlab : ∀ i < n, st.lab[i]! < n)
    (ref : Array Nat) : SRest (Hex.GraphIso.Nauty.scatter ref st) := by
  rw [NautyVerified.Spec.scatter_eq]
  have hsz := h.workpermSize
  refine { h with
    workpermSmall := fun i hi => scatterW_small (ref := ref) hlab
      (fun x hx => h.workpermSmall x (hsz ▸ hx)) n (Nat.le_refl _) i (by omega)
    workpermSize := by simp only [scatterW_size]; exact hsz }

-- `SRest.classifyCanon`/`SRest.classify` (dense `classifyCanon`) are not ported: the sparse
-- classification is `Track4.Sp.Hx.classify` (see PORT-NOTES, section "spSearchA").

theorem SRest.pushAuto {st : Search n} (h : SRest st) (pair : VSet n × VSet n) :
    SRest (Hex.GraphIso.Nauty.pushAuto st pair) := by
  unfold Hex.GraphIso.Nauty.pushAuto
  split
  · exact h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `SRest.congr` with new orbits and orbit count. -/
theorem SRest.congrO {st st' : Search n} (h : SRest st) (h1 : st'.firstcode = st.firstcode)
    (h2 : st'.canoncode = st.canoncode) (h3 : st'.firsttc = st.firsttc)
    (h4 : st'.workperm = st.workperm) (h5 : st'.samerows = st.samerows)
    (h6 : st'.firstlab = st.firstlab) (h7 : st'.canonlab = st.canonlab)
    (h8 : st'.canong = st.canong) (h9 : st'.gcaFirst = st.gcaFirst)
    (h10 : st'.gcaCanon = st.gcaCanon) (h11 : st'.noncheaplevel = st.noncheaplevel)
    (h12 : st'.allsamelevel = st.allsamelevel) (h13 : st'.eqlevFirst = st.eqlevFirst)
    (h14 : st'.eqlevCanon = st.eqlevCanon) (h15 : st'.compCanon = st.compCanon)
    (h16 : st'.canonlevel = st.canonlevel) (h17 : st'.stabvertex = st.stabvertex)
    (h18 : st'.cosetindex = st.cosetindex) (h19 : st'.wsCap = st.wsCap)
    (h20 : st'.maxlevel = st.maxlevel) (hk : st'.numorbits ≤ n)
    (hd : Hex.GraphIso.Nauty.Orbit.Descending st'.orbits n) : SRest st' := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k, l, mm, o, p, -, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hk, hd⟩ <;>
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20] <;> assumption

theorem pushAuto_fields {st : Search n} (pair : VSet n × VSet n) :
    (Hex.GraphIso.Nauty.pushAuto st pair).orbits = st.orbits ∧
      (Hex.GraphIso.Nauty.pushAuto st pair).workperm = st.workperm := by
  unfold Hex.GraphIso.Nauty.pushAuto; split <;> exact ⟨rfl, rfl⟩

theorem SRest.admit {st : Search n} (h : SRest st) : SRest (Hex.GraphIso.Nauty.admit st) := by
  have hpa : SRest (Hex.GraphIso.Nauty.pushAuto { st with genTrace := st.genTrace.push st.workperm }
      (fmperm st.workperm n)) :=
    (h.congr (st' := { st with genTrace := st.genTrace.push st.workperm }) rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).pushAuto _
  have hd := joins_desc h.orbitsDesc h.workpermSmall n (Nat.le_refl _)
  have hc := compresses_desc hd n (Nat.le_refl _)
  rw [← orbjoin_eq] at hc
  obtain ⟨ho, hw⟩ := pushAuto_fields (st := { st with genTrace := st.genTrace.push st.workperm })
    (fmperm st.workperm n)
  unfold Hex.GraphIso.Nauty.admit
  simp only [Id.run, pure]
  refine hpa.congrO rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    ?_ ?_
  · simp only [ho, hw]; exact hc.2
  · simp only [ho, hw]; exact hc.1

theorem SRest.install {level sr : Nat} {st : Search n} (h : SRest st) (hl : level < 2147483648)
    (hsr : sr ≤ n) (hlab : st.lab.size = n) : SRest (Hex.GraphIso.Nauty.install level sr st) := by
  have := h.scalars
  exact { h with
    codesSmall := fun j hj => ⟨(h.codesSmall j hj).1,
      forall_set! (P := (· < 32768)) (fun j hj => (h.codesSmall j hj).2) (by decide) _ j hj⟩
    canonlabSize := hlab
    canoncodeSize := by simp only [Hex.GraphIso.Nauty.install, Array.size_set!]; exact h.canoncodeSize
    samerows := hsr
    scalars := by simp only [Hex.GraphIso.Nauty.install, Int.ofNat_eq_natCast]; omega }

theorem SRest.pruneReturn {level : Nat} {st : Search n} (h : SRest st) :
    SRest (Hex.GraphIso.Nauty.pruneReturn level st).2 := by
  unfold Hex.GraphIso.Nauty.pruneReturn
  simp only [Id.run]
  split
  · exact h.pushAuto _
  · exact h

/-- `leafExit` after its `maxlevel` update. -/
def lxBody {κ : Type} (leaf : Leaf) (level : Nat) (st : SearchState n κ) : Exit × SearchState n κ :=
  match leaf with
  | .internal => (.done, st)
  | .autoFirst =>
    let st := { Hex.GraphIso.Nauty.admit st with
      numgenerators := (Hex.GraphIso.Nauty.admit st).numgenerators + 1,
      emitted := (Hex.GraphIso.Nauty.admit st).emitted.push (Hex.GraphIso.Nauty.admit st).workperm }
    (.unwind st.gcaFirst false, st)
  | .autoCanon =>
    let save := st.numorbits
    let st := Hex.GraphIso.Nauty.admit st
    if st.numorbits == save then (.unwind st.gcaCanon (st.gcaCanon != st.gcaFirst), st)
    else
      let st := { st with numgenerators := st.numgenerators + 1, emitted := st.emitted.push st.workperm }
      if st.orbits[st.cosetindex]! < st.cosetindex then (.unwind st.gcaFirst false, st)
      else (.unwind st.gcaCanon (st.gcaCanon != st.gcaFirst), st)
  | .better sr => Hex.GraphIso.Nauty.pruneReturn level (Hex.GraphIso.Nauty.install level sr st)
  | .bad => Hex.GraphIso.Nauty.pruneReturn level { st with numbadleaves := st.numbadleaves + 1 }

theorem leafExit_eq {κ : Type} (leaf : Leaf) (level : Nat) (st : SearchState n κ) :
    Hex.GraphIso.Nauty.leafExit leaf level st = lxBody leaf level
      (if leaf != .internal && level > st.maxlevel then { st with maxlevel := level } else st) := by
  cases leaf <;> simp only [Hex.GraphIso.Nauty.leafExit, lxBody, Id.run, pure] <;> split <;> rfl

theorem SRest.leafExit {leaf : Leaf} {level : Nat} {st : Search n} (h : SRest st)
    (hl : level ≤ n) (hn : n < 1073741824) (hlab : st.lab.size = n)
    (hsr : ∀ sr, leaf = .better sr → sr ≤ n) :
    SRest (Hex.GraphIso.Nauty.leafExit leaf level st).2 := by
  rw [leafExit_eq]
  have h0 : SRest (if leaf != .internal && level > st.maxlevel then { st with maxlevel := level }
      else st) := by
    split
    · exact { h with maxlevelLe := hl }
    · exact h
  have hlab0 : (if leaf != .internal && level > st.maxlevel then { st with maxlevel := level }
      else st).lab.size = n := by split <;> exact hlab
  generalize (if leaf != .internal && level > st.maxlevel then { st with maxlevel := level }
      else st) = st₀ at h0 hlab0
  cases leaf with
  | internal => exact h0
  | autoFirst =>
    exact h0.admit.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl
  | autoCanon =>
    simp only [lxBody]
    split
    · exact h0.admit
    · split
      · exact h0.admit.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl
      · exact h0.admit.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl
  | better sr => exact (h0.install (by omega) (hsr sr rfl) hlab0).pruneReturn
  | bad =>
    exact (h0.congr (st' := { st₀ with numbadleaves := st₀.numbadleaves + 1 }) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).pruneReturn

/-! ## `breakout` and the refinement keep `SInv` (Clight `ProcFacts.lean`, `SparseLaws.lean`) -/

/-- `breakout` of a vertex of the target cell, from a renamed sparse `Ready` state, gives
`SInv` back (Clight `sparse_broken`). -/
theorem SInv.broken {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level numcells tc tv : Nat}
    {cell : VSet n} {st st₂ : Search n} {t : Array Int} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (hs : SInv st) (e : st = twG (phi (n + 2) nautyInfinity) t st₂)
    (hlevel : 1 ≤ level) (hok : Sparse.Ready G level numcells st₂)
    (htarget : Generic.Target Sparse.State.frame level tc cell st₂) (htv : cell.mem tv = true) :
    SInv (Track4.Sp.NautyState.brokenSt level tc tv st) := by
  subst e
  have hln := sparse_level_le hok
  have hch := hok.child hn0 hlevel false htarget htv
  have hpf := sparse_partFacts hn0 hn hch.ok t
  rw [← sparse_child_twG t false level tc tv st₂ (by omega)] at hpf
  exact SInv.of (hpf.congr rfl rfl)
    (hs.rest.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

/-- `breakout` of an off-path sweep's current vertex keeps `SInv`. -/
theorem SInv.brokenSt {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {level numcells tc tv : Nat}
    {cell : VSet n} {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity)
    (hs : SInv st) (h : SparseSweepOff₀ G level numcells tc cell (some tv) st) :
    SInv (Track4.Sp.NautyState.brokenSt level tc tv st) := by
  obtain ⟨t, st₂, e, hlevel, hok, htarget, hcur, -⟩ := h
  exact SInv.broken hn0 hn hs e hlevel hok htarget (hcur tv rfl)

/-- `breakout` of a first-path sweep's current vertex keeps `SInv`. -/
theorem SInv.brokenStFirst {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k}
    {level numcells tc tv1 tv : Nat} {cell : VSet n} {st : Search n} (hn0 : 0 < n)
    (hn : n + 2 < nautyInfinity) (hs : SInv st)
    (h : SparseSweepFirst₀ G level numcells tc tv1 cell (some tv) st) :
    SInv (Track4.Sp.NautyState.brokenSt level tc tv st) := by
  obtain ⟨t, st₂, e, hlevel, hok, htarget, hcur, -⟩ := h
  exact SInv.broken hn0 hn hs e hlevel hok htarget (hcur tv rfl)

/-- `visitSt` (with `refine_sg`) has the policy refinement's partition. -/
theorem visitSt_lab_ptn {G : Hex.SparseGraph n} {level nc : Nat} {st : Search n}
    (hb : Sparse.Scratch.Bounded n st.canong.scratch) (h : SparseVisitOk level st) :
    (Track4.Sp.NautyState.visitSt G level nc st).lab =
        (Sparse.visit (.ofGraph G) level nc st).2.2.lab ∧
      (Track4.Sp.NautyState.visitSt G level nc st).ptn =
        (Sparse.visit (.ofGraph G) level nc st).2.2.ptn := by
  obtain ⟨⟨c, o, e⟩, -⟩ := visit_same (G := G) (numcells := nc) hb h
  have e1 := congrArg SearchState.lab e
  have e2 := congrArg SearchState.ptn e
  exact ⟨e1.symm, e2.symm⟩

/-- The refinement of a node satisfying `sparseNodeOk` keeps `SInv`, and its partition facts. -/
theorem SInv.visitSt {k : Nat} {G : Hex.GraphIso.Sparse.Colored n k} {first : Bool} {level nc : Nat}
    {st : Search n} (hn0 : 0 < n) (hn : n + 2 < nautyInfinity) (hs : SInv st)
    (h : sparseNodeOk G first level nc st) :
    SInv (Track4.Sp.NautyState.visitSt G.graph level nc st) ∧
      PartFacts n level (Sparse.visit (.ofGraph G.graph) level nc st).1
        (Track4.Sp.NautyState.visitSt G.graph level nc st) := by
  obtain ⟨⟨h0, -⟩, ha, hb⟩ := h
  have hvo : SparseVisitOk level st := by
    have hf := sparseNodeOk₀_partFacts hn0 hn h0
    obtain ⟨t, s, rfl, hl, hni, -⟩ := h0
    exact ⟨hni.spec.label, hf.ptnSize, Nat.le_trans hf.ptnLast hl, ha.1⟩
  obtain ⟨e1, e2⟩ := visitSt_lab_ptn (G := G.graph) (nc := nc) hb hvo
  have hp := (sparse_visit_part hn0 hn h0).congr e1 e2
  exact ⟨SInv.of hp
    (hs.rest.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl), hp⟩

end Track4.Sp.NautyState
