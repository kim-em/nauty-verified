import Track4.Fn.T3Targetcell.Entry
import Track4.Fn.T3Refine.Exit

/-!
# `t3_targetcell`'s exit: the body's memory as the contract's (Tier B)

`tc_exit`: after the `ret` (`Done`), `Body (tP …) s fr` with any work-array contents `s` and
frame `fr` is `SysV.Ret 200 (TArgs …)`'s memory: the frame and the caller's 80 bytes back to the
reservation, the return-address slot owned, the stack `int`s, `lab`/`ptn`, the graph, and
naugraph.c's statics with the blocks rejoined (`Track3.Refine.dyn_join`, same pointers and sizes).
-/

namespace Track3.Targetcell

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt arrInt words Heap cell_of_owned owned_of_cell)
open Track4.NautyState (Region setF sepList NaugraphF naugraphR NaugraphAt DynBlock GraphAt
  PartAt PartOk TArgs ArgInt TBounds)
open Track3.Refine (GuardOk pr_foc' EnDF NgRest ng_split Tails cell8_nat dyn_join sep_cast)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

/-- **The memory after the `ret`** is `targetcellContractAt`'s. -/
theorem tc_exit {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) (r : BitVec 64) (nb : NaugraphF → Int)
    (vH vM vN : BitVec 64) (hd1 : nb .dnworkSz = dnSz) (hd2 : nb .dnwork = dn)
    (hok : GuardOk n M nb) (hdf : EnDF nb)
    (hvH : vH.setWidth 32 = BitVec.ofInt 32 hint)
    (hvM : vM.setWidth 32 = BitVec.ofInt 32 (M : Int))
    (hvN : vN.setWidth 32 = BitVec.ofInt 32 (n : Int))
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hpart : PartOk n level labv ptnv) (s : St) (fr : SF → Int) (m : Mem 64)
    (h : m =⋆ Body (tP n M level tcLevel hint r ra g gw pl pp labv ptnv nb vH vM vN R) s fr) :
    m =⋆ Owned 8 r ⋆ (Reserve 200 r ⋆
      TArgs r rows g gw pl pp labv ptnv level hint M dnSz dn R) := by
  obtain ⟨okW, okB, okS⟩ := hok
  simp only [Body, items, sepList, tP, tOther, Tails, NgPtrs, ArgCells, sep_emp, ptrI,
    cell8_nat] at h
  -- the graph
  refine pr_foc' (C := CellsAt 8 g (wd gw) (M * n)) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ GraphAt g M gw rows ⋆ _ := sep_mono (fun _ h => ⟨hrows, h⟩) (fun _ h => h) h1
  clear h1
  -- `lab`, `ptn`
  refine pr_foc' (C := CellsAt 4 pl (arrInt labv) n ⋆ CellsAt 4 pp (arrInt ptnv) n)
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ PartAt pl pp n level labv ptnv ⋆ _ :=
    sep_mono (fun _ h => ⟨hpart, h⟩) (fun _ h => h) h1
  clear h1
  -- the blocks
  refine pr_foc' (C := CellsAt 4 (BitVec.ofInt 64 (nb .workperm)) s.workperm n ⋆
    Owned (4 * ((nb .workpermSz).toNat - n)) (cellAddr 4 (BitVec.ofInt 64 (nb .workperm)) n))
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ _ :=
    sep_mono (fun _ h => dyn_join okW hdf.w0 hdf.w1 h) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := CellsAt 8 (BitVec.ofInt 64 (nb .workset)) (wd s.ws) M ⋆
    Owned (8 * ((nb .worksetSz).toNat - M)) (cellAddr 8 (BitVec.ofInt 64 (nb .workset)) M))
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ _ :=
    sep_mono (fun _ h => dyn_join okS hdf.s0 hdf.s1 h) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := CellsAt 4 (BitVec.ofInt 64 (nb .bucket)) s.bucket (n + 2) ⋆
    Owned (4 * ((nb .bucketSz).toNat - (n + 2))) (cellAddr 4 (BitVec.ofInt 64 (nb .bucket)) (n + 2)))
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ _ :=
    sep_mono (fun _ h => dyn_join (need := n + 2) (by omega) hdf.b0 hdf.b1 h) (fun _ h => h) h1
  clear h1
  -- the statics
  refine pr_foc' (C := NgRest nb ⋆ (cell 8 0x4303a8#64 (nb .bucket) ⋆
    cell 8 0x4303b8#64 (nb .workperm) ⋆ cell 8 0x4303c8#64 (nb .workset)))
    (by ecancel) fun h1 => ?_
  clear h
  rw [← ng_split] at h1
  have h := h1
  clear h1
  refine pr_foc' (C := naugraphR.At nb ⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
    DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset))
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ NaugraphAt dnSz dn ⋆ _ := sep_mono (fun _ h => ⟨nb, hd1, hd2, h⟩) (fun _ h => h) h1
  clear h1
  -- the stack
  refine pr_foc' (C := (frameR r).At fr) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ Owned 120 (r - 120#64) ⋆ _ :=
    sep_mono (fun _ h => towned_of_frame h) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := RetCell ra r) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ Owned 8 r ⋆ _ := sep_mono (fun _ h => owned_of_cell h) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := cell 8 (r + 8#64) vH.toInt) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ ArgInt (r + 8) hint ⋆ _ := sep_mono (fun _ h => ⟨vH, hvH, h⟩) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := cell 8 (r + 16#64) vM.toInt) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ ArgInt (r + 16) M ⋆ _ := sep_mono (fun _ h => ⟨vM, hvM, h⟩) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := cell 8 (r + 24#64) vN.toInt) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ ArgInt (r + 24) n ⋆ _ := sep_mono (fun _ h => ⟨vN, hvN, h⟩) (fun _ h => h) h1
  clear h1
  rw [treserve_split r]
  unfold TArgs
  simp only [sep_assoc]
  simp only [sep_emp] at h
  refine sep_cast ?_ h
  ac_rfl

end Track3.Targetcell
