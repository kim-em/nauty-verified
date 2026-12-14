import Track4.Sp.Fn.Search.Firstpath.SpView
import Track4.Sp.Fn.Longprune

/-!
# `othernode0`: the statics, cut for `longprune`

* `LpQ0`: everything `NautyStatics` holds besides `fixedpts`, the workspace and the
  target-cell list.
* `pairsAt_of`: the workspace words of `AutosAt` as `longprune`'s `PairsAt`.
* `statics_lp`: out of `NautyStatics`, node `i`'s target-cell words, `fixedpts`' `M` words and
  the `2 M K` used workspace words (`K = autos.size`, from `ws`), and the way back with the
  node's words replaced.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse
open Track4.Sp.Search.Firstpath (fp_conv tcChain_focus chain_set_self chainHead_set)
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep)

/-- Everything `NautyStatics` holds besides `fixedpts`, the workspace and the target-cell list. -/
def LpQ0 {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool)
    (head : BitVec 64) : Mem 64 → Prop :=
  BssAt S n st nsp head ⋆ (StatsAt S.stats st pre ⋆
    ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
      CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      SetCap S.pA S.M S.capA st.active ⋆
      (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
      ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
      ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
      ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
      ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
      CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆
      SgAt S.g S.gl ctx) ⋆ WorkAt S))

theorem statics_lp_eq {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (head : BitVec 64) (chain : List TcNode) (R : Mem 64 → Prop) :
    (BssAt S n st nsp head ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) ⋆ R =
    SetCap S.pF S.M S.capF st.fixedpts ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
      (TcChainAt S.M chain ⋆ (LpQ0 S ctx st pre nsp head ⋆ R))) := by
  unfold ArraysAt LpQ0
  ac_rfl

theorem pairsAt_of {n : Nat} {ww : Nat → BitVec 64} {M : Nat} :
    ∀ (L : List (VSet n × VSet n)) (k : Nat),
      (∀ i < L.length, SetRep (fun w => ww (2 * M * (k + i) + w)) M L[i]!.1 ∧
        SetRep (fun w => ww (2 * M * (k + i) + M + w)) M L[i]!.2) →
      Track4.Sp.Fn.Long.PairsAt ww M (2 * M * k) L
  | [], _, _ => trivial
  | (fx, mc) :: L, k, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem!_cons_zero] at h0
    refine ⟨h0.1, h0.2, ?_⟩
    have e : 2 * M * k + M + M = 2 * M * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e]
    refine pairsAt_of L (k + 1) fun i hi => ?_
    have := h (i + 1) (by simp; omega)
    simp only [List.getElem!_cons_succ] at this
    rw [show k + 1 + i = k + (i + 1) by omega]
    exact this

/-- **The statics, cut for `longprune`.** -/
theorem statics_lp {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) {i : Nat} {nd : TcNode}
    (hnd : chain[i]? = some nd) :
    SInv st ∧ S.Ok n ∧ ∃ (wf ww : Nat → BitVec 64) (Q : Mem 64 → Prop),
      SetRep wf S.M st.fixedpts ∧ Track4.Sp.Fn.Long.PairsAt ww S.M 0 st.autos.toList ∧
      st.autos.size ≤ 500 ∧
      (m =⋆ CellsAt 8 nd.2.1 nd.2.2 S.M ⋆ (CellsAt 8 S.pF (words wf) S.M ⋆
        (CellsAt 8 S.ws (words ww) (2 * S.M * st.autos.size) ⋆ (Q ⋆ R)))) ∧
      ∀ (vs : Nat → Int) (R' : Mem 64 → Prop) (m' : Mem 64),
        (m' =⋆ CellsAt 8 nd.2.1 vs S.M ⋆ (CellsAt 8 S.pF (words wf) S.M ⋆
          (CellsAt 8 S.ws (words ww) (2 * S.M * st.autos.size) ⋆ (Q ⋆ R')))) →
        m' =⋆ NautyStatics S ctx st pre nsp (chain.set i (nd.1, nd.2.1, vs)) ⋆ R' := by
  unfold NautyStatics at h
  rw [sep_pure, sep_pure, statics_lp_eq] at h
  obtain ⟨hi', hok, h⟩ := h
  unfold SetCap at h
  rw [sep_ex] at h
  obtain ⟨wf, h⟩ := h
  rw [sep_pure] at h
  obtain ⟨hwf, h⟩ := h
  have h2 : m =⋆ AutosAt S.ws S.M S.capD st.autos ⋆ (ArrCap 8 S.pF (words wf) S.M S.capF ⋆
      (TcChainAt S.M chain ⋆ (LpQ0 S ctx st pre nsp (chainHead chain) ⋆ R))) :=
    fp_conv (by ac_rfl) h
  unfold AutosAt at h2
  rw [sep_ex] at h2
  obtain ⟨ww, h2⟩ := h2
  rw [sep_pure] at h2
  obtain ⟨h500, h2⟩ := h2
  rw [sep_pure] at h2
  obtain ⟨hreps, h2⟩ := h2
  unfold ArrCap at h2
  obtain ⟨j, hj⟩ : ∃ j, 2 * 500 * S.M = 2 * S.M * st.autos.size + j :=
    ⟨2 * 500 * S.M - 2 * S.M * st.autos.size, by
      have : 2 * S.M * st.autos.size ≤ 2 * 500 * S.M := by
        rw [Nat.mul_right_comm 2 500 S.M]; exact Nat.mul_le_mul_left _ h500
      omega⟩
  rw [hj, CellsAt.append 8 S.ws (words ww) (2 * S.M * st.autos.size) j] at h2
  obtain ⟨H, hH⟩ := tcChain_focus S.M hnd
  have hT : TcChainAt S.M chain = CellsAt 8 nd.2.1 nd.2.2 S.M ⋆ H := by
    rw [← hH, chain_set_self hnd]
  rw [hT] at h2
  have hP : Track4.Sp.Fn.Long.PairsAt ww S.M 0 st.autos.toList := by
    have := pairsAt_of (ww := ww) (M := S.M) st.autos.toList 0 (fun i hi => by
      rw [Array.length_toList] at hi
      simp only [Nat.zero_add, Array.getElem!_toList]
      exact hreps i hi)
    simpa using this
  refine ⟨hi', hok, wf, ww,
    (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * st.autos.size))
        (fun x => words ww (2 * S.M * st.autos.size + x)) j ⋆
      (Owned (8 * (S.capD - (2 * S.M * st.autos.size + j)))
        (cellAddr 8 S.ws (2 * S.M * st.autos.size + j)) ⋆
      (Owned (8 * (S.capF - S.M)) (cellAddr 8 S.pF S.M) ⋆ (H ⋆
        LpQ0 S ctx st pre nsp (chainHead chain))))),
    hwf, hP, h500, fp_conv (by ac_rfl) h2, ?_⟩
  intro vs R' m' h'
  unfold NautyStatics
  rw [sep_pure, sep_pure, chainHead_set hnd nd.2.1 vs, statics_lp_eq]
  refine ⟨hi', hok, ?_⟩
  unfold SetCap
  rw [sep_ex]
  refine ⟨wf, ?_⟩
  rw [sep_pure]
  refine ⟨hwf, ?_⟩
  refine fp_conv (X := AutosAt S.ws S.M S.capD st.autos ⋆ (ArrCap 8 S.pF (words wf) S.M S.capF ⋆
      (TcChainAt S.M (chain.set i (nd.1, nd.2.1, vs)) ⋆
        (LpQ0 S ctx st pre nsp (chainHead chain) ⋆ R')))) (by ac_rfl) ?_
  unfold AutosAt
  rw [sep_ex]
  refine ⟨ww, ?_⟩
  rw [sep_pure]
  refine ⟨h500, ?_⟩
  rw [sep_pure]
  refine ⟨hreps, ?_⟩
  unfold ArrCap
  rw [hj, CellsAt.append 8 S.ws (words ww) (2 * S.M * st.autos.size) j, hH]
  exact fp_conv (by ac_rfl) h'

end Track4.Sp.Search.Othernode
