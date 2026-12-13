import Track4.Fn.Search.Firstpath.Nsp
import Track4.Fn.Search.Firstpath.ChooseView

/-!
# `firstpathnode0`: the statics, cut for `shortprune`

* `CellsAt.seg`: `M` consecutive cells inside a block.
* `statics_sp`: out of `NautyStatics`, node `i`'s target-cell words and the last stored pair's
  `mcr` (`M` words at `ws + 8 (2 M K - M)`, `K = autos.size`), and the way back with the node's
  words replaced.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense
open Hex.GraphIso.Nauty (Search VSet)
open NautyVerified.Spec (SetRep)

theorem chainOk_set' {M : Nat} {chain : List TcNode} (h : Track4.Search.ChainOk M chain)
    {i : Nat} {nd : TcNode} (hnd : chain[i]? = some nd) (vs : Nat → Int) :
    Track4.Search.ChainOk M (chain.set i (nd.1, nd.2.1, vs)) := by
  have hmem : nd ∈ chain := List.mem_of_getElem? hnd
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h' | h'
  · exact h x h'
  · subst h'; exact h nd hmem

/-- `M` consecutive cells from cell `i` of a block of `N`. -/
theorem CellsAt.seg (k : Nat) (a : BitVec 64) (vs : Nat → Int) {i M N : Nat} (h : i + M ≤ N) :
    ∃ F, CellsAt k a vs N = CellsAt k (cellAddr k a i) (fun x => vs (i + x)) M ⋆ F := by
  obtain ⟨j, rfl⟩ : ∃ j, N = i + M + j := ⟨N - (i + M), by omega⟩
  refine ⟨CellsAt k a vs i ⋆ CellsAt k (cellAddr k a (i + M)) (fun x => vs (i + M + x)) j, ?_⟩
  rw [CellsAt.append k a vs (i + M) j, CellsAt.append k a vs i M]
  ac_rfl

/-- Everything `NautyStatics` holds besides the workspace and the target-cell list. -/
def SpQ0 {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool)
    (head : BitVec 64) : Mem 64 → Prop :=
  BssAt S n st nsp head ⋆ (StatsAt S.stats st pre ⋆
    ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
      CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
      (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
      ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
      ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
      ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
      ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
      CanongAt S.canong S.M st.canong st.samerows ⋆
      GraphAt S.g S.M S.gw ctx.g) ⋆ WorkAt S))

theorem statics_sp_eq {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (head : BitVec 64) (chain : List TcNode) (R : Mem 64 → Prop) :
    (BssAt S n st nsp head ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) ⋆ R =
    AutosAt S.ws S.M S.capD st.autos ⋆ (TcChainAt S.M chain ⋆ (SpQ0 S ctx st pre nsp head ⋆ R)) := by
  unfold ArraysAt SpQ0
  ac_rfl

/-- The address of the last stored pair's `mcr`: `fmptr - M` words. -/
theorem mcr_addr (ws : BitVec 64) (M K : Nat) (hK : 0 < K) :
    ws + BitVec.ofNat 64 (8 * (2 * M * K)) - BitVec.ofNat 64 (8 * M) =
      cellAddr 8 ws (2 * M * (K - 1) + M) := by
  unfold cellAddr
  have e : 8 * (2 * M * K) = 8 * (2 * M * (K - 1) + M) + 8 * M := by
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]; omega
  rw [e, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8 * (2 * M * (K - 1) + M)) = X
  generalize BitVec.ofNat 64 (8 * M) = Y
  bv_omega

/-- **The statics, cut for `shortprune`.** -/
theorem statics_sp {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) {i : Nat} {nd : TcNode}
    (hnd : chain[i]? = some nd) (hK : 0 < st.autos.size) :
    SInv st ∧ S.Ok n ∧ ∃ (w2 : Nat → BitVec 64) (Q : Mem 64 → Prop),
      SetRep w2 S.M st.autos[st.autos.size - 1]!.2 ∧
      (m =⋆ CellsAt 8 nd.2.1 nd.2.2 S.M ⋆
        (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * (st.autos.size - 1) + S.M)) (words w2) S.M ⋆
          (Q ⋆ R))) ∧
      ∀ (vs : Nat → Int) (R' : Mem 64 → Prop) (m' : Mem 64),
        (m' =⋆ CellsAt 8 nd.2.1 vs S.M ⋆
          (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * (st.autos.size - 1) + S.M)) (words w2) S.M ⋆
            (Q ⋆ R'))) →
        m' =⋆ NautyStatics S ctx st pre nsp (chain.set i (nd.1, nd.2.1, vs)) ⋆ R' := by
  unfold NautyStatics at h
  rw [sep_pure, sep_pure, statics_sp_eq] at h
  obtain ⟨hi', hok, h⟩ := h
  unfold AutosAt at h
  rw [sep_ex] at h
  obtain ⟨ww, h⟩ := h
  rw [sep_pure] at h
  obtain ⟨h500, h⟩ := h
  rw [sep_pure] at h
  obtain ⟨hreps, h⟩ := h
  unfold ArrCap at h
  have hM := hok.M1
  obtain ⟨F, hF⟩ := CellsAt.seg 8 S.ws (words ww)
    (i := 2 * S.M * (st.autos.size - 1) + S.M) (M := S.M) (N := 2 * 500 * S.M) (by
      have : 2 * S.M * (st.autos.size - 1) + S.M + S.M = 2 * S.M * st.autos.size := by
        obtain ⟨j, hj⟩ : ∃ j, st.autos.size = j + 1 := ⟨st.autos.size - 1, by omega⟩
        rw [hj, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]; omega
      rw [this, Nat.mul_right_comm 2 500 S.M]
      exact Nat.mul_le_mul_left _ h500)
  have ew : (fun x => words ww (2 * S.M * (st.autos.size - 1) + S.M + x)) =
      words (fun w => ww (2 * S.M * (st.autos.size - 1) + S.M + w)) := rfl
  obtain ⟨H, hH⟩ := tcChain_focus S.M hnd
  have hT : TcChainAt S.M chain = CellsAt 8 nd.2.1 nd.2.2 S.M ⋆ H := by
    rw [← hH, chain_set_self hnd]
  rw [hF, hT, ew] at h
  refine ⟨hi', hok, fun w => ww (2 * S.M * (st.autos.size - 1) + S.M + w),
    (F ⋆ (H ⋆ (Owned (8 * (S.capD - 2 * 500 * S.M)) (cellAddr 8 S.ws (2 * 500 * S.M)) ⋆
      SpQ0 S ctx st pre nsp (chainHead chain)))),
    (hreps _ (by omega)).2, fp_conv (by ac_rfl) h, ?_⟩
  intro vs R' m' h'
  unfold NautyStatics
  rw [sep_pure, sep_pure, chainHead_set hnd nd.2.1 vs, statics_sp_eq]
  refine ⟨hi', hok, ?_⟩
  unfold AutosAt
  rw [sep_ex]
  refine ⟨ww, ?_⟩
  rw [sep_pure]
  refine ⟨h500, ?_⟩
  rw [sep_pure]
  refine ⟨hreps, ?_⟩
  unfold ArrCap
  rw [hF, hH, ew]
  exact fp_conv (by ac_rfl) h'

end Track4.Search.Firstpath
