import Track4.Sp.Fn.RefineSg.MainLoop
import Track4.Sp.Fn.RefineSg.MainPost
import Track4.Sp.Fn.RefineSg.Base

/-!
# `refine_sg`'s contract from its segments

`refine_of`: `RefineSgC` at every argument from the nine segments (as hypotheses) and the
callees' contracts. The prologue, then the start's three exits: the empty queue (to the
epilogue: `refineWith_parts`' early return), the loop head (`entry` = `indexed`) or the distance
split (`entry` = `distance (distanceStart …)`), then the main loop (`rm_loop`, `n` turns, `fin`
saturated by `entry_saturated`) and the finish; `rm_post_mem` gives the post's memory.
-/

namespace Track4.Sp.Fn.RefineSg

open Std.ExtHashMap
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet cleanup mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Spec.SortC (iterF)
open NautyVerified.Proofs.Sparse.Refine (Same loopStep entry refineWith_entry entry_saturated)

/-- The process post of `RefineSgC` for a final state `res`. -/
def RPost {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (M : Nat)
    (pl pp pnc pcnt pact pcode : BitVec 64) (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (os : OS) (t : MachineData) (res : RefineSt n) (σ : Proc) : Prop :=
  σ.exit = none ∧ σ.m.pc = ra ∧ σ.os = os ∧
    SysV.Ret refineSgD (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
      (RefineMemS G sg L M pl pp pnc pcnt pact res.lab res.ptn res.active res.numcells snSz sn ⋆
        cell 4 pcode res.longcode ⋆ HeapS ⋆ R)) ra t σ.m.data ∧
    RomInv sparseImage.romMem sparseBit 512 σ.m.data

/-- **`Done` gives the post** for a state `res` the values hold. -/
theorem rm_final {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {M : Nat}
    {pl pp : BitVec 64} {level : Nat} {pnc pcnt pact pcode : BitVec 64} {R : Mem 64 → Prop}
    {ra : Int64} {t : MachineData} {b : NausparseF → Int} {snSz sn : Int} {os : OS}
    (hb1 : b .snworkSz = snSz) (hb2 : b .snwork = sn)
    (hF : Fixed t (mkP G sg L M pl pp level pnc pcnt pact pcode R ra t b)) (res : RefineSt n)
    (V : BV) (hl : ∀ i < n, V.lab i = (res.lab[i]! : Int))
    (hp : ∀ i < n, V.ptn i = (res.ptn[i]! : Int)) (hnc : V.nc = (res.numcells : Int))
    (hact : NautyVerified.Spec.SetRep V.aw M res.active)
    (hmk : MarksOk (mkP G sg L M pl pp level pnc pcnt pact pcode R ra t b) V) (m : MachineState)
    (hD : Done t (mkP G sg L M pl pp level pnc pcnt pact pcode R ra t b) V res.longcode m) :
    Eventually (Proc.step sparseImage)
      (RPost G sg L M pl pp pnc pcnt pact pcode snSz sn R ra os t res) ⟨m, os, none⟩ := by
  obtain ⟨hpc, ⟨r1, r2, r3, r4⟩, hrom⟩ := hD
  refine .done _ ⟨rfl, hpc, rfl, ⟨r1, r2, r3, ?_⟩, hrom⟩
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m h =>
    rm_post_mem t _ V hF hmk rfl hb1 hb2 res.lab res.ptn res.active res.numcells hl hp hnc hact
      res.longcode m h) h) r4

theorem rm_startIdx_queue {n : Nat} (level : Nat) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) :
    (startIdx level lab ptn active numcells).queue = Hex.GraphIso.Nauty.Sparse.Refinement.queue active := rfl

theorem rm_entry_eq {n : Nat} (g : Graph n) (level : Nat) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) :
    entry g level lab ptn active numcells (.fresh n) =
      if distGuard level (startIdx level lab ptn active numcells) ptn numcells = true then
        Hex.GraphIso.Nauty.Sparse.Refinement.distance level
          (Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart g (startIdx level lab ptn active numcells))
      else startIdx level lab ptn active numcells := rfl

theorem rm_stop_of_size {a : Array Nat} {x : Bool} (h : a.size = 0) : (a.isEmpty || x) = true := by
  unfold Array.isEmpty; simp [h]

/-- **`refine_sg`'s contract** from the segments and the callees' contracts. -/
theorem refine_of {DV SI SD : Prop} {e : Int64} (hPro : SegPrologue) (hStart : SegStart)
    (hDist : SegDist DV SD) (hPick : SegPickAt e) (hT : SegTrivialAt SI e) (hN : SegNontrivial SI SD)
    (hB : SegBottom) (hFin : SegFinish) (hEpi : SegEpi) (hdv : DV) (hsi : SI) (hsd : SD) :
    ∀ {n : Nat} (G : Hex.SparseGraph n) sg L M pl pp level pnc pcnt pact pcode lab ptn active
      numcells snSz sn R ra,
      RefineSgC (Int64.ofInt refineSgA) G sg L M pl pp level pnc pcnt pact pcode lab ptn active
        numcells snSz sn R ra := by
  intro n G sg L M pl pp level pnc pcnt pact pcode lab ptn active numcells snSz sn R ra os t hpre
  rw [← sA_zero]
  let res := Hex.GraphIso.Nauty.Sparse.refine (.ofGraph G) level lab ptn active numcells
  show Eventually (Proc.step sparseImage)
    (RPost G sg L M pl pp pnc pcnt pact pcode snSz sn R ra os t res) _
  have hRP := hpre.2.2.2.2.2.2.2.2.1
  have hSRP := hpre.2.2.2.2.2.2.2.2.2.1
  refine hPro G sg L M pl pp level pnc pcnt pact pcode lab ptn active numcells snSz sn R ra os t _
    hpre ?_
  intro b V s hb1 hb2 hF hPO
  let P := mkP G sg L M pl pp level pnc pcnt pact pcode R ra t b
  let st := startIdx level lab ptn active numcells
  let fin := iterF (loopStep (.ofGraph G) level) n (entry (.ofGraph G) level lab ptn active numcells (.fresh n))
  -- the finish, from any state `Same` as `fin`
  have hne_of : 0 < st.queue.size → (Hex.GraphIso.Nauty.Sparse.Refinement.queue active).isEmpty = false := fun h =>
    rm_isEmpty_false h
  have kF : 0 < st.queue.size → FinK t P fin os
      (RPost G sg L M pl pp pnc pcnt pact pcode snSz sn R ra os t res) := by
    intro hq st' V' s' hs hE
    have hres : res = Hex.GraphIso.Nauty.Sparse.Refinement.finish fin :=
      (refineWith_entry _ _ _ _ _ _ _ (hne_of hq))
    refine pro_lift (hFin t P st' V' s' hF hE) hE.at_.mach.rom fun m hm _ => ?_
    have hrep := hE.rep
    have el : res.lab = st'.lab := by rw [hres]; exact hs.lab
    have ep : res.ptn = st'.ptn := by rw [hres]; exact hs.ptn
    have en : res.numcells = st'.numcells := by rw [hres]; exact hs.numcells
    have ea : res.active = st'.active := by rw [hres]; exact hs.active
    have ec : res.longcode = cleanup (mash st'.longcode st'.numcells) := by
      rw [hres, ← hs.longcode, ← hs.numcells]; rfl
    exact rm_final hb1 hb2 hF res V' (by rw [el]; exact hrep.lab) (by rw [ep]; exact hrep.ptn)
      (by rw [en]; exact hrep.nc) (by rw [ea]; exact hrep.act) hrep.marks m (by rw [ec]; exact hm)
  have hsat : 0 < st.queue.size → fin.queue.isEmpty = true ∨ P.n ≤ fin.numcells := fun hq =>
    entry_saturated _ _ _ _ _ _ _ (hne_of hq) hSRP.card
  refine hStart t P lab ptn active numcells V s os _ hF hPO hRP hSRP ?_ ?_ ?_
  · -- the empty queue
    intro V' s' hq0 hE hrep
    refine pro_lift (hEpi t P V' _ s' hF hE) hE.at_.mach.rom fun m hm _ => ?_
    have hemp : (Hex.GraphIso.Nauty.Sparse.Refinement.queue active).isEmpty = true := by
      rw [← rm_startIdx_queue level lab ptn active numcells]
      unfold Array.isEmpty; exact decide_eq_true hq0
    have hres : res = { Hex.GraphIso.Nauty.Sparse.Refinement.start lab ptn active numcells (.fresh n) with
        longcode := cleanup numcells } := by
      show Hex.GraphIso.Nauty.Sparse.refineWith _ _ _ _ _ _ _ = _
      rw [Hex.GraphIso.Nauty.Sparse.refineWith_parts]
      simp only [Hex.GraphIso.Nauty.Sparse.Refinement.start, hemp, ite_true]
      try rfl
    exact rm_final hb1 hb2 hF res V' (by rw [hres]; exact hrep.lab) (by rw [hres]; exact hrep.ptn)
      (by rw [hres]; exact hrep.nc) (by rw [hres]; exact hrep.act) hrep.marks m
      (by rw [hres]; exact hm)
  · -- the loop head, no distance split
    intro V' s' hg hH
    have hq := hH.ne
    have he : entry (.ofGraph G) level lab ptn active numcells (.fresh n) = st := by
      have hg' : distGuard level (startIdx level lab ptn active numcells) ptn numcells = _ := hg
      rw [rm_entry_eq, hg']; rfl
    refine rm_loop hPick hB hT hN hsi hsd hF (hsat hq) (kF hq) n st V' s' ?_ hH
    show Same (iterF (loopStep (.ofGraph G) level) n
      (entry (.ofGraph G) level lab ptn active numcells (.fresh n))) _
    rw [he]; exact Same.refl _
  · -- the distance split
    intro V' s' hg hD
    have hq : 0 < st.queue.size := by have h1 : st.queue.size = 1 := hD.q1; omega
    have he : entry (.ofGraph G) level lab ptn active numcells (.fresh n) =
        Hex.GraphIso.Nauty.Sparse.Refinement.distance level (Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart (.ofGraph G) st) := by
      have hg' : distGuard level (startIdx level lab ptn active numcells) ptn numcells = _ := hg
      rw [rm_entry_eq, hg']; rfl
    refine hDist hdv hsd t P st V' s' os _ hF hD ?_ ?_
    · intro V2 s2 _ hH
      refine rm_loop hPick hB hT hN hsi hsd hF (hsat hq) (kF hq) n _ V2 s2 ?_ hH
      show Same (iterF (loopStep (.ofGraph G) level) n
        (entry (.ofGraph G) level lab ptn active numcells (.fresh n))) _
      rw [he]; exact Same.refl _
    · intro V2 s2 hq0 hE
      refine kF hq _ V2 s2 ?_ hE
      show Same (iterF (loopStep (.ofGraph G) level) n
        (entry (.ofGraph G) level lab ptn active numcells (.fresh n))) _
      have hstop := rm_iterF_stop (g := Graph.ofGraph G) (level := level)
        (t := Hex.GraphIso.Nauty.Sparse.Refinement.distance level
          (Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart (.ofGraph G) st))
        (rm_stop_of_size hq0) n
      rw [he, hstop]
      exact Same.refl _

end Track4.Sp.Fn.RefineSg
