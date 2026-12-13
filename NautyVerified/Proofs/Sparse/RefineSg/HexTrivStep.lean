import NautyVerified.Proofs.Sparse.RefineSg.HexTrivPass
import NautyVerified.Proofs.Sparse.RefineSg.HexPick
import NautyVerified.Proofs.Sparse.Refine.Model
import HexGraphIso.Nauty.Sparse.SingletonMarks
import HexGraphIso.Nauty.Sparse.TouchSort

/-!
# One trivial splitter

`afterPick_triv`: after the splitter is taken off the queue, the model's trivial branch of
`step` computes HexGraphIso's `splitSingleton`.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty (IsCell bcount)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph CellQueue perm_bound sortCells)
open NautyVerified.Proofs.Sparse.Refine.Trivial (cellT markStep markScan)

variable {n : Nat}

/-- `step` after the splitter choice, the removal, `DELELEMENT` and the splitter's `MASH`. -/
def afterPick (P : Par) (isplit : Nat) (triv : Bool) (s : St) : Option St :=
  let (vm1, mv1) := resetMarks P.vm1sz s.vm1 s.mv1
  let s := { s with vm1, mv1 }
  let hits :=
    if triv then
      let (vm2, mv2) := resetMarks P.vm2sz s.vm2 s.mv2
      let s := { s with vm2, mv2 }
      let x := (s.lab isplit).toNat
      trivHits P (P.d x).toNat (P.v x) (s, 0)
    else cellHits P (P.n - isplit) isplit (s, 0)
  match hits with
  | none => none
  | some (s, hc) =>
    let s := { s with hcl := shellsort s.hcl hc, longcode := mash s.longcode hc }
    divide P triv hc 0 hc s

theorem step_eq (P : Par) (s : St) :
    step P s = afterPick P (pickC P s).1 (pickC P s).2.1
      { (pickC P s).2.2 with active := delElt (pickC P s).2.2.active (pickC P s).1, longcode := mash (pickC P s).2.2.longcode (pickC P s).1 } := by
  unfold step afterPick pickC
  rfl

theorem vals_of {x : Nat → Int} {t : Array Nat} (h : ∀ i < t.size, x i = (t[i]! : Int)) :
    Shell.vals x t.size = t.toList.map (fun k : Nat => (k : Int)) := by
  apply List.ext_getElem (by simp [Shell.vals])
  intro j h1 h2
  simp only [Shell.vals, List.length_map, List.length_range] at h1
  simp only [Shell.vals, List.getElem_map, List.getElem_range, Array.getElem_toList]
  rw [h j h1, getElem!_pos t j h1]

theorem of_vals {x : Nat → Int} {len : Nat} {l : List Nat}
    (h : Shell.vals x len = l.map (fun k : Nat => (k : Int))) : len = l.length ∧ ∀ j < len, x j = (l[j]! : Int) := by
  have hl : len = l.length := by simpa [Shell.vals] using congrArg List.length h
  refine ⟨hl, fun j hj => ?_⟩
  have := congrArg (fun m => m[j]?) h
  simp only [Shell.vals, List.getElem?_map, List.getElem?_range hj, Option.map_some] at this
  rw [List.getElem?_eq_getElem (by omega)] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [this, getElem!_pos l j (by omega)]

/-- The trivial branch of `step`, after the removal, is `splitSingleton`. -/
theorem afterPick_triv {P : Par} {G : Hex.SparseGraph n} {level split : Nat} {s : St} {R : RefineSt n}
    (hG : GraphRep P G) (hlev : P.level = (level : Int)) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m)
    (hv1 : n ≤ P.vm1sz) (hv2 : n ≤ P.vm2sz)
    (hc : Corr P s R) (hcs : CstRep s R) (hscr : ScrOk P s) (hV : R.Valid level)
    (hbud : R.numcells + n ≤ 2 * n + bcount R.ptn level n) (hsp : split < n) :
    ∃ s', afterPick P split true s = some s' ∧
      TInv P s' level (R.stamp + 1) (Hex.GraphIso.Nauty.Sparse.splitSingleton (.ofGraph G) level split R) ∧
      ScrOk P s' := by
  have hn := hG.size
  have f1 := resetMarks_fresh P.vm1sz s.vm1 s.mv1 hscr.mv1 hscr.vm1
  have f2 := resetMarks_fresh P.vm2sz s.vm2 s.mv2 hscr.mv2 hscr.vm2
  generalize hr1 : resetMarks P.vm1sz s.vm1 s.mv1 = r1 at f1
  generalize hr2 : resetMarks P.vm2sz s.vm2 s.mv2 = r2 at f2
  obtain ⟨vm1, mv1⟩ := r1
  obtain ⟨vm2, mv2⟩ := r2
  simp only at f1 f2
  have hx : (s.lab split).toNat = R.lab[split]! := by rw [hc.lab split hsp, Int.toNat_natCast]
  have hxn : R.lab[split]! < n := perm_bound hV.lab hsp
  unfold afterPick
  simp only [hr1, hr2, ↓reduceIte, hx]
  have hsc := hV.scratch
  have hx1 : R.lab[split]! + 1 ≤ n := hxn
  have hlo := G.offset_mono (i := R.lab[split]!) (j := R.lab[split]! + 1) (by omega) hx1
  have hhi := G.offset_le hx1
  have hpv : P.v R.lab[split]! = (Graph.ofGraph G).offsets[R.lab[split]!]! := hG.v _ hxn
  have hpd : (P.d R.lab[split]!).toNat = G.offsets[R.lab[split]! + 1]! - G.offsets[R.lab[split]!]! := by
    rw [hG.d _ hxn]; rfl
  have hst : ∀ v < n, R.cellstart[v]! ≤ n := fun v hv => hV.index.vertex_le hV.size hV.closed hV.lab hv
  have hE : ∀ q, P.v R.lab[split]! ≤ q → q < P.v R.lab[split]! + (P.d R.lab[split]!).toNat →
      P.e q = ((Graph.ofGraph G).neighbor q : Int) ∧ (Graph.ofGraph G).neighbor q < n := by
    intro q h1 h2
    rw [hpv, hpd] at *
    have h3 : q < G.offsets[R.lab[split]! + 1]! := by simp only [Graph.ofGraph] at h1 h2; omega
    exact ⟨hG.e q (by omega), Graph.neighbor_lt G ⟨_, hxn⟩ h3⟩
  have hMR : MarkRel n (R.stamp + 1) { s with vm1 := vm1, mv1 := mv1, vm2 := vm2, mv2 := mv2 } 0 (R.marks, #[], R.vmarks) := by
    refine ⟨rfl, fun i hi => by omega, fun k hk => ?_, fun v hv => ?_, hsc.marks_size, hsc.vmarks_size, by simp,
      fun k hk => by simp at hk⟩
    · have := (f1.2.2 k (by omega)).2; have := hsc.marks_le k hk
      simp only; constructor <;> intro h <;> first | omega | (simp only [RefineSt.toScratch] at *; omega)
    · have := (f2.2.2 v (by omega)).2; have := hsc.vmarks_le v hv
      simp only; constructor <;> intro h <;> first | omega | (simp only [RefineSt.toScratch] at *; omega)
  obtain ⟨vm1', vm2', hcl', e1, e2, e3, e4, -⟩ := trivHits_rep (g := Graph.ofGraph G) hn hst _ _ ({ s with vm1 := vm1, mv1 := mv1, vm2 := vm2, mv2 := mv2 } : St) 0 _ hE hcs hMR
  rw [e1]
  simp only
  have hfold : (List.range' (P.v R.lab[split]!) (P.d R.lab[split]!).toNat).foldl
      (markStep (Graph.ofGraph G) R.cellstart (R.stamp + 1)) (R.marks, #[], R.vmarks) =
      markScan (Graph.ofGraph G) R.cellstart R.marks R.vmarks (R.stamp + 1) R.lab[split]! := by
    unfold markScan; rw [hpv, hpd]; rfl
  have hmn := Hex.GraphIso.Nauty.Sparse.mark_neighbors G ⟨_, hxn⟩ R.lab R.ptn R.cellstart R.cellend R.marks R.vmarks
    level R.stamp hV.lab hV.size hV.closed hV.index ⟨hsc.marks_size, hsc.marks_le⟩ ⟨hsc.vmarks_size, hsc.vmarks_le⟩
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one, NautyVerified.Proofs.Sparse.Refine.Trivial.mark_loop] at hmn
  have hfold' : (List.range' G.offsets[R.lab[split]!]! (G.offsets[R.lab[split]! + 1]! - G.offsets[R.lab[split]!]!)).foldl
      (markStep (Graph.ofGraph G) R.cellstart (R.stamp + 1)) (R.marks, #[], R.vmarks) =
      markScan (Graph.ofGraph G) R.cellstart R.marks R.vmarks (R.stamp + 1) R.lab[split]! := rfl
  rw [hfold'] at hmn
  rw [hfold] at e2 ⊢
  rw [NautyVerified.Proofs.Sparse.Refine.Trivial.splitSingleton_eq]
  generalize markScan (Graph.ofGraph G) R.cellstart R.marks R.vmarks (R.stamp + 1) R.lab[split]! = M at e2 hmn ⊢
  obtain ⟨hT, -, hpend⟩ := hmn
  have hT' : Hex.GraphIso.Nauty.Sparse.Touched n R.stamp R.marks M.1 (sortCells M.2.1)
      ((List.range' G.offsets[R.lab[split]!]! (G.offsets[R.lab[split]! + 1]! - G.offsets[R.lab[split]!]!)).map
        fun e => R.cellstart[(Graph.ofGraph G).neighbor e]!) := hT
  have hpend' : ∀ a ∈ (sortCells M.2.1).toList,
      IsCell R.ptn level a (R.cellend[a]! + 1 - a) ∧ a < R.cellend[a]! ∧ R.cellend[a]! < n := hpend
  have hlen : (sortCells M.2.1).toList.length = M.2.1.size := by
    rw [(Hex.GraphIso.Nauty.Sparse.sortCells_perm M.2.1).length_eq]; simp
  have hsz : (sortCells M.2.1).size = M.2.1.size := by simpa using hlen
  obtain ⟨-, hhcl⟩ := of_vals (SortRep.shellsort_cells hcl' M.2.1.size M.2.1 (vals_of (fun i hi => e2.hcl i (by rw [← e2.size]; exact hi))))
  have hI : TInv P { s with hcl := shellsort hcl' M.2.1.size, vm1 := vm1', vm2 := vm2', mv1 := mv1, mv2 := mv2, longcode := mash s.longcode M.2.1.size } level (R.stamp + 1)
      (({ R with marks := M.1, vmarks := M.2.2, stamp := R.stamp + 1 } : RefineSt n).hash (sortCells M.2.1).size) := by
    refine ⟨⟨hc.lab, hc.ptn, hc.active, hc.nactive, hc.queue, hc.numcells, ?_⟩, hcs, fun v hv => e2.vm2 v hv,
      hV.lab, hsc.starts_size, hV.size, hV.index, hV.queue, hbud⟩
    simp only [RefineSt.hash]; rw [hc.longcode, mash_nat, hsz]
  obtain ⟨s', d1, d2, g1, g2, g3, g4, -, -, g7⟩ := divide_triv hn hn30 hM hlev (sortCells M.2.1).toList M.2.1.size 0
    M.2.1.size _ _ hI hT'.nodup hpend' (fun j hj => by rw [Nat.zero_add]; exact hhcl j (by omega)) (by omega) (by omega)
  refine ⟨s', d1, d2, ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · rw [g2]; exact ⟨f1.1, f1.2.1⟩
  · rw [g4]; exact ⟨f2.1, f2.2.1⟩
  · rw [g1, g2]; dsimp only; have := f1.2.2 i hi
    rcases e3 i with h | h <;> simp only at h <;> rw [h] <;> omega
  · rw [g3, g4]; dsimp only; have := f2.2.2 i hi
    rcases e4 i with h | h <;> simp only at h <;> rw [h] <;> omega
  · rcases g7 i with h | h
    · rw [h]; exact hscr.hits i hi
    · omega

theorem queue_lt {level : Nat} {b : RefineSt n} (hV : b.Valid level) : ∀ i < b.queue.size, b.queue[i]! < n :=
  fun _ hi => (hV.queue_cell hi).1

theorem removed_valid {level pos : Nat} {b : RefineSt n} (hV : b.Valid level) (hp : pos < b.queue.size) :
    (removed pos b).Valid level := by
  have := (hV.remove hp).hash b.queue[pos]!
  simpa only [removed, Array.set!_eq_setIfInBounds] using this

/-- A trivial splitter: `step` is HexGraphIso's `selected` at `position`. -/
theorem step_triv {P : Par} {G : Hex.SparseGraph n} {level : Nat} {s : St} {b : RefineSt n}
    (hG : GraphRep P G) (hlev : P.level = (level : Int)) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m)
    (hv1 : n ≤ P.vm1sz) (hv2 : n ≤ P.vm2sz)
    (hc : Corr P s b) (hcs : CstRep s b) (hscr : ScrOk P s) (hV : b.Valid level)
    (hbud : b.numcells + n ≤ 2 * n + bcount b.ptn level n) (hne : 0 < b.queue.size)
    (htr : b.ptn[b.queue[RefineSt.position level b]!]! ≤ level) :
    ∃ s', step P s = some s' ∧
      TInv P s' level (b.stamp + 1) (RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b) ∧
      ScrOk P s' := by
  have hp : RefineSt.position level b < b.queue.size := RefineSt.position_lt level b hne
  obtain ⟨p1, p2, ⟨A, p3⟩, p4⟩ := pick_rep hc (queue_lt hV) hlev hne (pos := RefineSt.position level b) rfl
  have hsel : RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b =
      Hex.GraphIso.Nauty.Sparse.splitSingleton (.ofGraph G) level b.queue[RefineSt.position level b]!
        (removed (RefineSt.position level b) b) := by
    unfold RefineSt.selected removed
    simp only [RefineSt.hash, htr, ↓reduceIte]
  rw [step_eq, p1, p2, decide_eq_true htr, hsel]
  rw [p3] at p4 ⊢
  have hR := removed_valid hV hp
  exact afterPick_triv hG hlev hn30 hM hv1 hv2 p4 hcs ⟨hscr.mv1, hscr.mv2, hscr.vm1, hscr.vm2, hscr.hits⟩ hR
    (by simpa [removed, RefineSt.hash] using hbud) (hV.queue_cell hp).1

end NautyVerified.Sparse.RefineSg
