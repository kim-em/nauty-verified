import Track4.Fn.T3Refine.Entry
import Track4.Fn.T3Refine.PureMain

/-!
# `t3_refine`'s fast path: the memory after the `ret` (Tier B)

`ex_mem`: the body's final memory `BodyF (eP …) s fr code` (`State.lean`, `*code = code`), with
`s` holding HexGraphIso's result `r'` (`Holds`), is `SysV.Ret`'s memory of `RefineContract`'s
post: the reservation (frame, nextelement's slot, the caller's part), the stack arguments, the
contract's `RefineMem … r'` with naugraph.c's blocks back as `DynBlock`s of the same `nb`,
`*code`, the heap, `Junk` and the frame `R`.
-/

namespace Track3.Refine

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt arrInt words Heap cell_of_owned owned_of_cell)
open Track4.NautyState (Region setF sepList NaugraphF naugraphR NaugraphAt DynBlock GraphAt ptr)
open Track4.RefineC (StackArgs SetAt RefineMem RefinePre initSt)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt)

theorem junk_intro {Y : Mem 64 → Prop} {m : Mem 64} (h : Y m) : (Track4.Junk ⋆ Y) m := by
  rw [← emp_sep Y] at h
  exact sep_mono (fun _ _ => trivial) (fun _ h => h) h

theorem sep_cast {X Y : Mem 64 → Prop} {m : Mem 64} (e : X = Y) (h : X m) : Y m := e ▸ h

/-- **The memory after the `ret`** is `RefineContract`'s. -/
theorem ex_mem (d : Nat) (hd : 192 ≤ d) (hlt : d < 2 ^ 64) {n : Nat}
    (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64) (gw : Nat → BitVec 64) (M level : Nat)
    (pl pp pnc pcnt pact pcode : BitVec 64) (r' : RefineSt n) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64) (r : BitVec 64) (nb : NaugraphF → Int) (vM vN : BitVec 64)
    (hd1 : nb .dnworkSz = dnSz) (hd2 : nb .dnwork = dn) (hok : GuardOk n M nb) (hdf : EnDF nb)
    (hvM : vM.setWidth 32 = BitVec.ofInt 32 (M : Int))
    (hvN : vN.setWidth 32 = BitVec.ofInt 32 (n : Int))
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M ctx.g[v]!)
    (hn : n < 2 ^ 30) (s : St) (fr : SF → Int) (code : Int) (m : Mem 64) (hs : Holds M s r')
    (h : m =⋆ BodyF (eP d n M level r ra g gw pl pp pnc pcnt pact pcode nb vM vN R) s fr code) :
    m =⋆ Owned 8 r ⋆ (Reserve d r ⋆ (StackArgs r pact pcode M n ⋆
      (RefineMem ctx g gw M pl pp pnc pcnt pact r' dnSz dn ⋆ cell 4 pcode code ⋆ Heap ⋆
        Track4.Junk ⋆ R))) := by
  obtain ⟨okW, okB, okS⟩ := hok
  simp only [BodyF, itemsC, sepList, eP, eOther, Tails, NgPtrs, ArgCells, sep_emp, ptrI,
    cell8_nat] at h
  rw [Track4.CellsAt.congr (ws := arrInt r'.lab) fun i hi => hs.lab i hi,
    Track4.CellsAt.congr (ws := arrInt r'.ptn) fun i hi => hs.ptn i hi, hs.numcells] at h
  -- `count`
  refine pr_foc' (C := CellsAt 4 pcnt s.count n) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ Owned (4 * n) pcnt ⋆ _ :=
    sep_mono (fun m' h => Track4.CellsAt.owned 4 pcnt s.count n m' (by omega) h) (fun _ h => h) h1
  clear h1
  -- `active`
  refine pr_foc' (C := CellsAt 8 pact (wd s.active) M) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ SetAt pact M r'.active ⋆ _ :=
    sep_mono (fun _ h => ⟨s.active, hs.active, h⟩) (fun _ h => h) h1
  clear h1
  -- the graph
  refine pr_foc' (C := CellsAt 8 g (wd gw) (M * n)) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ GraphAt g M gw ctx.g ⋆ _ := sep_mono (fun _ h => ⟨hrows, h⟩) (fun _ h => h) h1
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
  have h : m =⋆ Owned 184 (r - 184#64) ⋆ _ := sep_mono (fun _ h => owned_of_frame h) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := RetCell ra r) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ Owned 8 r ⋆ _ := sep_mono (fun _ h => owned_of_cell h) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := cell 8 (r + 24#64) vM.toInt) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ Track4.StackInt (r + 24#64) M ⋆ _ := sep_mono (fun _ h => ⟨vM, hvM, h⟩) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := cell 8 (r + 32#64) vN.toInt) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ Track4.StackInt (r + 32#64) n ⋆ _ := sep_mono (fun _ h => ⟨vN, hvN, h⟩) (fun _ h => h) h1
  clear h1
  have hJ := junk_intro h
  clear h
  rw [reserve_split r d hd hlt, stackArgs_eq]
  unfold RefineMem
  simp only [sep_assoc, ptrI]
  simp only [sep_emp] at hJ
  refine sep_cast ?_ hJ
  ac_rfl

end Track3.Refine
