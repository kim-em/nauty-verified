import Track4.Sp.Fn.T3Targetcell.Entry
import Track4.Shared.Fn.T3Refine.Exit

/-!
# `t3s_targetcell`'s exit: the body's memory as the contract's (composition, agent SC)

`sc_exit`: after the `ret` (`Done`), `Body (sP …) s fr` with any work-array contents `s` whose
`work3` entries are naturals below `2^31` (`HitsAt`) and any slots `fr` is
`SysV.Ret targetcellSgD (TArgsS …)`'s memory: the slots and the caller's 104 bytes back to the
reservation, the return-address slot owned, the stack `int`s, `lab`/`ptn`, the graph, and
nausparse.c's statics with the blocks rejoined (same pointers and sizes).
-/

namespace Track3.SpTargetcell

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt arrInt cell_of_owned owned_of_cell)
open Track4.NautyState (Region setF sepList DynBlock PartAt PartOk ArgInt TBounds)
open Track4.SparseDispatch
open Track3.Refine (pr_foc' cell8_nat dyn_join sep_cast)
open Hex.GraphIso.Nauty.Sparse (Graph)

set_option maxHeartbeats 1000000 in
/-- **The memory after the `ret`** is `TargetcellSgC`'s. -/
theorem sc_exit {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (pl pp : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (snSz sn : Int)
    (R : Mem 64 → Prop) (ra : Int64) (r : BitVec 64) (b : NausparseF → Int)
    (vH vM vN : BitVec 64) (hd1 : b .snworkSz = snSz) (hd2 : b .snwork = sn) (hok : SnOk n b)
    (h16 : (b .work4Sz).toNat = 0 ∨ 16 ≤ b .work4)
    (hvH : vH.setWidth 32 = BitVec.ofInt 32 hint)
    (hvM : vM.setWidth 32 = BitVec.ofInt 32 (M : Int))
    (hvN : vN.setWidth 32 = BitVec.ofInt 32 (n : Int))
    (hsb : SgBounds sg L n G.neighbors.size) (hpart : PartOk n level labv ptnv)
    (s : St) (fr : Nat → Int) (m : Mem 64)
    (hw3 : ∀ i < (b .work3Sz).toNat, 0 ≤ s.w3 i ∧ s.w3 i < 2 ^ 31)
    (h : m =⋆ Body (sP G M level tcLevel hint r ra sg L pl pp labv ptnv b vH vM vN R) s fr) :
    m =⋆ Owned 8 r ⋆ (Reserve targetcellSgD r ⋆
      TArgsS r G sg L pl pp labv ptnv level hint M snSz sn R) := by
  have k1 := hok.c1
  have k2 := hok.c2
  have k3 := hok.c3
  have k4 := hok.c4
  simp only [Body, items, sepList, sP, sOther, SnPtrs, SgFields, ArgCells, SgRest, Tails3, sep_emp,
    ptrI, cell8_nat, Int.toNat_of_nonneg (show 0 ≤ b .work1Sz by omega),
    Int.toNat_of_nonneg (show 0 ≤ b .work2Sz by omega),
    Int.toNat_of_nonneg (show 0 ≤ b .work3Sz by omega),
    Int.toNat_of_nonneg (show 0 ≤ b .work4Sz by omega)] at h
  -- the graph
  refine pr_foc' (C := cell 8 sg (G.neighbors.size : Int) ⋆ cell 8 (sg + 8#64) (L.v.toNat : Int) ⋆
      cell 4 (sg + 16) n ⋆ Owned 4 (sg + 20) ⋆ cell 8 (sg + 24#64) (L.d.toNat : Int) ⋆
      cell 8 (sg + 32#64) (L.e.toNat : Int) ⋆ cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48) ⋆
      CellsAt 8 L.v (fun i => ((Graph.ofGraph G).offsets[i]! : Int)) n ⋆
      CellsAt 4 L.d (fun i => ((Graph.ofGraph G).degree i : Int)) n ⋆
      CellsAt 4 L.e (fun j => ((Graph.ofGraph G).neighbor j : Int)) G.neighbors.size)
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ SgAt sg L G ⋆ _ := sep_mono (fun _ h => ⟨hsb, h⟩) (fun _ h => h) h1
  clear h1
  -- `lab`, `ptn`
  refine pr_foc' (C := CellsAt 4 pl (arrInt labv) n ⋆ CellsAt 4 pp (arrInt ptnv) n)
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ PartAt pl pp n level labv ptnv ⋆ _ :=
    sep_mono (fun _ h => ⟨hpart, h⟩) (fun _ h => h) h1
  clear h1
  -- the blocks
  refine pr_foc' (C := CellsAt 4 (BitVec.ofInt 64 (b .work1)) s.w1 (b .work1Sz).toNat ⋆
    Owned (4 * ((b .work1Sz).toNat - (b .work1Sz).toNat))
      (cellAddr 4 (BitVec.ofInt 64 (b .work1)) (b .work1Sz).toNat)) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆ _ :=
    sep_mono (fun _ h => dyn_join (by omega) hok.p1 hok.e1 h) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := CellsAt 4 (BitVec.ofInt 64 (b .work2)) s.w2 (b .work2Sz).toNat ⋆
    Owned (4 * ((b .work2Sz).toNat - (b .work2Sz).toNat))
      (cellAddr 4 (BitVec.ofInt 64 (b .work2)) (b .work2Sz).toNat)) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ DynBlock 4 (b .work2Sz) (b .work2) ⋆ _ :=
    sep_mono (fun _ h => dyn_join (by omega) hok.p2 hok.e2 h) (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := CellsAt 4 (BitVec.ofInt 64 (b .work4)) s.w4 (b .work4Sz).toNat ⋆
    Owned (4 * ((b .work4Sz).toNat - (b .work4Sz).toNat))
      (cellAddr 4 (BitVec.ofInt 64 (b .work4)) (b .work4Sz).toNat)) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ DynBlock16 4 (b .work4Sz) (b .work4) ⋆ _ :=
    sep_mono (fun _ h => DynBlock16.intro h16 (dyn_join (by omega) hok.p4 hok.e4 h))
      (fun _ h => h) h1
  clear h1
  refine pr_foc' (C := CellsAt 4 (BitVec.ofInt 64 (b .work3)) s.w3 (b .work3Sz).toNat)
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ HitsAt (b .work3Sz) (b .work3) ⋆ _ :=
    sep_mono (fun _ h => ⟨s.w3, hw3, by omega, Or.inr ⟨hok.p3, hok.e3⟩, h⟩) (fun _ h => h) h1
  clear h1
  -- the statics
  refine pr_foc' (C := SnRest b ⋆
    (cell 8 0x4343c0#64 (b .work4Sz) ⋆ cell 8 0x4343c8#64 (b .work4) ⋆
     cell 8 0x4343d0#64 (b .work3Sz) ⋆ cell 8 0x4343d8#64 (b .work3) ⋆
     cell 8 0x4343e0#64 (b .work2Sz) ⋆ cell 8 0x4343e8#64 (b .work2) ⋆
     cell 8 0x4343f0#64 (b .work1Sz) ⋆ cell 8 0x4343f8#64 (b .work1))) (by ecancel) fun h1 => ?_
  clear h
  rw [← sn_split] at h1
  have h := h1
  clear h1
  refine pr_foc' (C := nausparseR.At b ⋆ MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆
      DynBlock 4 (b .work2Sz) (b .work2) ⋆ HitsAt (b .work3Sz) (b .work3) ⋆
      DynBlock16 4 (b .work4Sz) (b .work4)) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ NausparseAt snSz sn ⋆ _ := sep_mono (fun _ h => ⟨b, hd1, hd2, h⟩) (fun _ h => h) h1
  clear h1
  -- the stack
  refine pr_foc' (C := CellsAt 8 (r - 48#64) fr 6) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ Owned 48 (r - 48#64) ⋆ _ :=
    sep_mono (fun _ h => Track4.CellsAt.owned 8 _ fr 6 _ (by decide) h) (fun _ h => h) h1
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
  rw [sreserve_split r]
  unfold TArgsS
  simp only [sep_assoc]
  simp only [sep_emp] at h
  refine sep_cast ?_ h
  ac_rfl

end Track3.SpTargetcell
