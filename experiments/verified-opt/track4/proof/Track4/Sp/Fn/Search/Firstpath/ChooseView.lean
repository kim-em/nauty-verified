import Track4.Sp.Fn.Search.Firstpath.RefView
import Track4.Sp.Fn.Search.Firstpath.Area

/-!
# The statics as `maketargetcell` sees them

`maketargetcell` reads the graph, `lab`, `ptn` and naugraph.c's statics, and writes the target
cell of this level's `tcnode` (node `level - 1` of the list). `statics_tcv` cuts these out of
`NautyStatics` (`TcV`) and puts them back with the target cell's new words, the list becoming
`chain.set i (nd.1, nd.2.1, ws)`.

* `CellsAt.congr_bytes`: cells only depend on their values' bytes.
* `chainHead_set`, `tcChain_focus`: the list with one node's target cell replaced.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse
open Track4.SparseDispatch (NausparseAt)
open Hex.GraphIso.Nauty (VSet)

/-- Cells only depend on their values' bytes. -/
theorem CellsAt.congr_bytes {k : Nat} {a : BitVec 64} {vs ws : Nat → Int} :
    ∀ {n : Nat}, (∀ i < n, Int.toBytes k (vs i) = Int.toBytes k (ws i)) →
      CellsAt k a vs n = CellsAt k a ws n
  | 0, _ => rfl
  | n + 1, h => by
    rw [CellsAt, CellsAt, CellsAt.congr_bytes (fun i hi => h i (by omega))]
    unfold cell
    rw [h n (by omega)]

/-- The 8-byte cells of `vs` are those of the words `BitVec.ofInt 64 ∘ vs`. -/
theorem cells8_words (a : BitVec 64) (vs : Nat → Int) (n : Nat) :
    CellsAt 8 a vs n = CellsAt 8 a (words fun i => BitVec.ofInt 64 (vs i)) n :=
  CellsAt.congr_bytes fun i _ => by
    unfold words
    exact toBytes8_congr (by rw [BitVec.ofInt_toInt])

theorem chainHead_set {chain : List TcNode} {i : Nat} {nd : TcNode} (h : chain[i]? = some nd)
    (c : BitVec 64) (ws : Nat → Int) : chainHead (chain.set i (nd.1, c, ws)) = chainHead chain := by
  cases chain with
  | nil => simp at h
  | cons x rest =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rfl
    | succ i => rfl

/-- The list with node `i`'s target cell open. -/
theorem tcChain_focus (M : Nat) : ∀ {chain : List TcNode} {i : Nat} {nd : TcNode},
    chain[i]? = some nd → ∃ H : Mem 64 → Prop, ∀ ws : Nat → Int,
      TcChainAt M (chain.set i (nd.1, nd.2.1, ws)) = CellsAt 8 nd.2.1 ws M ⋆ H
  | [], _, _, h => by simp at h
  | x :: rest, 0, nd, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨cell 8 x.1 (ptr (chainHead rest)) ⋆ cell 8 (x.1 + 8) (ptr x.2.1) ⋆ TcChainAt M rest,
      fun ws => ?_⟩
    simp only [List.set_cons_zero, TcChainAt]
    ac_rfl
  | x :: rest, i + 1, nd, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨H, hH⟩ := tcChain_focus M h
    refine ⟨cell 8 x.1 (ptr (chainHead rest)) ⋆ cell 8 (x.1 + 8) (ptr x.2.1) ⋆
      CellsAt 8 x.2.1 x.2.2 M ⋆ H, fun ws => ?_⟩
    simp only [List.set_cons_succ, TcChainAt, chainHead_set h, hH]
    ac_rfl

theorem chain_set_self {chain : List TcNode} {i : Nat} {nd : TcNode} (h : chain[i]? = some nd) :
    chain.set i (nd.1, nd.2.1, nd.2.2) = chain := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self hi

/-- What `maketargetcell` reads and writes of the statics: the graph, `lab`, `ptn`,
naugraph.c's statics and the target cell at `c` (words `ws`). -/
def TcV {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (c : BitVec 64)
    (ws : Nat → Int) : Mem 64 → Prop :=
  SgAt S.g S.gl ctx ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
    (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ (NausparseAt S.capD (ptr S.ws) ⋆ CellsAt 8 c ws S.M)))

/-- **The statics, cut for `maketargetcell`**, and put back with node `i`'s new words. -/
theorem statics_tcv {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    {nd : TcNode} (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) (hnd : chain[i]? = some nd) :
    SInv st ∧ S.Ok n ∧ ∃ Q : Mem 64 → Prop, (m =⋆ TcV S ctx st nd.2.1 nd.2.2 ⋆ (Q ⋆ R)) ∧
      ∀ (ws : Nat → Int) (R' : Mem 64 → Prop) (m' : Mem 64), (m' =⋆ TcV S ctx st nd.2.1 ws ⋆ (Q ⋆ R')) →
        m' =⋆ NautyStatics S ctx st pre nsp (chain.set i (nd.1, nd.2.1, ws)) ⋆ R' := by
  obtain ⟨H, hH⟩ := tcChain_focus S.M hnd
  generalize hQ : (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆
        (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
        SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
        (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
        ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆
        ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
        ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
        ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
        ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
        CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆
        AutosAt S.ws S.M S.capD st.autos ⋆ (NautilAt ⋆ H)))) = Q
  have e : ∀ ws, (BssAt S n st nsp (chainHead (chain.set i (nd.1, nd.2.1, ws))) ⋆
      (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
        (WorkAt S ⋆ TcChainAt S.M (chain.set i (nd.1, nd.2.1, ws)))))) =
      TcV S ctx st nd.2.1 ws ⋆ Q := by
    intro ws
    rw [chainHead_set hnd, hH ws, ← hQ]
    unfold ArraysAt WorkAt TcV
    ac_rfl
  obtain ⟨m1, m2, hu, hd, ⟨hi, hok, h1⟩, h2⟩ := h
  refine ⟨hi, hok, Q, ?_, fun ws R' m' h' => ?_⟩
  · have h1' := h1
    rw [← chain_set_self hnd, e] at h1'
    rw [← sep_assoc]
    exact ⟨m1, m2, hu, hd, h1', h2⟩
  · rw [← sep_assoc, ← e ws] at h'
    obtain ⟨m3, m4, hu', hd', h3, h4⟩ := h'
    exact ⟨m3, m4, hu', hd', ⟨hi, hok, h3⟩, h4⟩

end Track4.Sp.Search.Firstpath
