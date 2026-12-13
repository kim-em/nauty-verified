import Track4.Sp.Fn.Search.Othernode.LeafAutoC

/-!
# `othernode0`: the statics opened for the automorphism leaves

* `OAV`: nauty.c's statics (`nautyR.At`), the `statsblk`, `lab`, `orbits`, `firstlab`,
  `canonlab`, `workperm`'s cells `W`, the automorphism workspace, nautil.c's statics and the
  graph.
* `OKeep`: the rest of `NautyStatics` (the arrays the automorphism leaves do not touch,
  naugraph.c's statics and the target-cell list).
* `oav_iff`: `NautyStatics` is `SInv`, `S.Ok n` and `OAV ⋆ OKeep` for some `fr` and `W`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Search.Firstpath (fp_conv)
open Track4.SparseDispatch (NausparseAt)

variable {n : Nat}

/-- The statics, the `statsblk` and the arrays the automorphism leaves read or write. -/
def OAV (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (nsp : Bool)
    (hd : BitVec 64) (fr : NautyF → Int) (W : Nat → Int) : Mem 64 → Prop :=
  nautyR.At (bssOf S n st nsp hd fr) ⋆ (StatsAt S.stats st false ⋆
    (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
    (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
    (CellsAt 4 S.pWP W n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
    (NautilAt ⋆ SgAt S.g S.gl ctx))))))))

/-- The rest of `NautyStatics`. -/
def OKeep (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (chain : List TcNode) : Mem 64 → Prop :=
  CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
  SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
  Owned (4 * (S.capWP - n)) (cellAddr 4 S.pWP n) ⋆
  Owned (4 * (S.capFL - n)) (cellAddr 4 S.pFL n) ⋆
  Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n) ⋆
  ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
  ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
  ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
  CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆
  NausparseAt S.capD (ptr S.ws) ⋆ TcChainAt S.M chain

theorem oav_iff {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n} {nsp : Bool}
    {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ NautyStatics S ctx st false nsp chain ⋆ R) ↔
      SInv st ∧ S.Ok n ∧ ∃ fr W, m =⋆ OAV S ctx st nsp (chainHead chain) fr W ⋆
        (OKeep S ctx st chain ⋆ R) := by
  rw [NautyStatics.sep_iff]
  have e : ∀ fr, (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      (NautyRest S ctx st false chain ⋆ R)) =
      ((fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
        (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (StatsAt S.stats st false ⋆
        (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
        (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
        (AutosAt S.ws S.M S.capD st.autos ⋆ (NautilAt ⋆ (SgAt S.g S.gl ctx ⋆
        ((Owned (4 * (S.capFL - n)) (cellAddr 4 S.pFL n) ⋆
          Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n) ⋆
          CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
          SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
          ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
          ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
          ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
          CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆
          NausparseAt S.capD (ptr S.ws) ⋆ TcChainAt S.M chain) ⋆ R))))))))))) := by
    intro fr
    unfold NautyRest ArraysAt WorkAt
    rw [show ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL =
      (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ Owned (4 * (S.capFL - n)) (cellAddr 4 S.pFL n))
      from rfl, show ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL =
      (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n))
      from rfl]
    ac_rfl
  have e2 : ∀ fr W, (ArrCap 4 S.pWP W n S.capWP ⋆
        (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (StatsAt S.stats st false ⋆
        (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
        (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
        (AutosAt S.ws S.M S.capD st.autos ⋆ (NautilAt ⋆ (SgAt S.g S.gl ctx ⋆
        ((Owned (4 * (S.capFL - n)) (cellAddr 4 S.pFL n) ⋆
          Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n) ⋆
          CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
          SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
          ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
          ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
          ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
          CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆
          NausparseAt S.capD (ptr S.ws) ⋆ TcChainAt S.M chain) ⋆ R))))))))))) =
      (OAV S ctx st nsp (chainHead chain) fr W ⋆ (OKeep S ctx st chain ⋆ R)) := by
    intro fr W
    unfold OAV OKeep ArrCap
    ac_rfl
  constructor
  · rintro ⟨hi, hok, fr, h⟩
    rw [e fr, sep_ex] at h
    obtain ⟨W, hW⟩ := h
    exact ⟨hi, hok, fr, W, by rw [← e2]; exact hW⟩
  · rintro ⟨hi, hok, fr, W, h⟩
    refine ⟨hi, hok, fr, ?_⟩
    rw [e fr, sep_ex]
    exact ⟨W, by rw [e2]; exact h⟩

end Track4.Sp.Search.Othernode
