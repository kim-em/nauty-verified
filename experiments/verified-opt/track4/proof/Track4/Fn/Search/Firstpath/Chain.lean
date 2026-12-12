import Track4.Fn.Search.Firstpath.Frame

/-!
# `firstpathnode0`: the target-cell list

The node at `level` reads `tcnode_parent->next` (`tcParent chain level`: `tcnode0.next` in the
statics at level 1, else the `next` cell of node `level - 2`); it holds the address of node
`level - 1` (`chainHead (chain.drop (level - 1))`), `NULL` exactly when the list has only
`level - 1` nodes (`ChainOk`).

* `parent_load`: the parent cell, out of `NautyStatics`.
* `tcell_load`: node `level - 1`'s `tcellptr` cell when it exists.
* `chain_extend`: storing a fresh node `nd` (its cells beside the statics) into the parent cell
  of a list of `level - 1` nodes gives the list `chain ++ [nd]`.
* `chainHead_drop_eq_zero`: the parent cell is `NULL` iff the list has `level - 1` nodes.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense
open Hex.GraphIso.Nauty (Search)

theorem cell_store_sep {k : Nat} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ cell k a v ⋆ F) (w : Int) : m.storeInt a k w =⋆ cell k a w ⋆ F :=
  Mem.storeInt_sep _ _ _ _ _ ⟨h, Int.toBytes_length _ _⟩ w

theorem ofInt_ptr (p : BitVec 64) : BitVec.ofInt 64 (ptr p) = p := by
  simp [ptr]

/-- The `next` cell of node `i`. -/
theorem tc_next {M : Nat} : ∀ (chain : List TcNode) (i : Nat) (hi : i < chain.length)
    {F : Mem 64 → Prop} {m : Mem 64}, (m =⋆ TcChainAt M chain ⋆ F) →
      ∃ F', m =⋆ cell 8 chain[i].1 (ptr (chainHead (chain.drop (i + 1)))) ⋆ F'
  | nd :: rest, 0, _, F, m, h => by
    refine ⟨cell 8 (nd.1 + 8) (ptr nd.2.1) ⋆ CellsAt 8 nd.2.1 nd.2.2 M ⋆ TcChainAt M rest ⋆ F, ?_⟩
    have e : TcChainAt M (nd :: rest) ⋆ F = cell 8 nd.1 (ptr (chainHead rest)) ⋆
        (cell 8 (nd.1 + 8) (ptr nd.2.1) ⋆ CellsAt 8 nd.2.1 nd.2.2 M ⋆ TcChainAt M rest ⋆ F) := by
      simp only [TcChainAt]; ac_rfl
    rw [e] at h
    simpa using h
  | nd :: rest, i + 1, hi, F, m, h => by
    have e : TcChainAt M (nd :: rest) ⋆ F = TcChainAt M rest ⋆
        (cell 8 nd.1 (ptr (chainHead rest)) ⋆ cell 8 (nd.1 + 8) (ptr nd.2.1) ⋆
          CellsAt 8 nd.2.1 nd.2.2 M ⋆ F) := by
      simp only [TcChainAt]; ac_rfl
    rw [e] at h
    simp only [List.length_cons] at hi
    simpa only [List.getElem_cons_succ, List.drop_succ_cons] using tc_next rest i (by omega) h

/-- The `tcellptr` cell of node `i`. -/
theorem tc_cell {M : Nat} : ∀ (chain : List TcNode) (i : Nat) (hi : i < chain.length)
    {F : Mem 64 → Prop} {m : Mem 64}, (m =⋆ TcChainAt M chain ⋆ F) →
      ∃ F', m =⋆ cell 8 (chain[i].1 + 8) (ptr chain[i].2.1) ⋆ F'
  | nd :: rest, 0, _, F, m, h => by
    refine ⟨cell 8 nd.1 (ptr (chainHead rest)) ⋆ CellsAt 8 nd.2.1 nd.2.2 M ⋆ TcChainAt M rest ⋆ F,
      ?_⟩
    have e : TcChainAt M (nd :: rest) ⋆ F = cell 8 (nd.1 + 8) (ptr nd.2.1) ⋆
        (cell 8 nd.1 (ptr (chainHead rest)) ⋆ CellsAt 8 nd.2.1 nd.2.2 M ⋆ TcChainAt M rest ⋆ F) := by
      simp only [TcChainAt]; ac_rfl
    rw [e] at h
    simpa using h
  | nd :: rest, i + 1, hi, F, m, h => by
    have e : TcChainAt M (nd :: rest) ⋆ F = TcChainAt M rest ⋆
        (cell 8 nd.1 (ptr (chainHead rest)) ⋆ cell 8 (nd.1 + 8) (ptr nd.2.1) ⋆
          CellsAt 8 nd.2.1 nd.2.2 M ⋆ F) := by
      simp only [TcChainAt]; ac_rfl
    rw [e] at h
    simp only [List.length_cons] at hi
    simpa only [List.getElem_cons_succ] using tc_cell rest i (by omega) h

/-- Storing `nd`'s address into the last node's `next` appends `nd`. -/
theorem tc_extend {M : Nat} (nd : TcNode) : ∀ (chain : List TcNode) (hc : 0 < chain.length)
    {F : Mem 64 → Prop} {m : Mem 64}, (m =⋆ TcChainAt M chain ⋆ (TcChainAt M [nd] ⋆ F)) →
      m.storeInt chain[chain.length - 1].1 8 (ptr nd.1) =⋆ TcChainAt M (chain ++ [nd]) ⋆ F
  | [x], _, F, m, h => by
    have e : TcChainAt M [x] ⋆ (TcChainAt M [nd] ⋆ F) = cell 8 x.1 (ptr (chainHead [])) ⋆
        (cell 8 (x.1 + 8) (ptr x.2.1) ⋆ CellsAt 8 x.2.1 x.2.2 M ⋆ TcChainAt M [nd] ⋆ F) := by
      simp only [TcChainAt]; ac_rfl
    rw [e] at h
    have h' := cell_store_sep h (ptr nd.1)
    have e' : TcChainAt M ([x] ++ [nd]) ⋆ F = cell 8 x.1 (ptr nd.1) ⋆
        (cell 8 (x.1 + 8) (ptr x.2.1) ⋆ CellsAt 8 x.2.1 x.2.2 M ⋆ TcChainAt M [nd] ⋆ F) := by
      simp only [List.singleton_append, TcChainAt, chainHead]; ac_rfl
    rw [e']; exact h'
  | x :: y :: rest, _, F, m, h => by
    have e : TcChainAt M (x :: y :: rest) ⋆ (TcChainAt M [nd] ⋆ F) = TcChainAt M (y :: rest) ⋆
        (TcChainAt M [nd] ⋆ (cell 8 x.1 (ptr y.1) ⋆ cell 8 (x.1 + 8) (ptr x.2.1) ⋆
          CellsAt 8 x.2.1 x.2.2 M ⋆ F)) := by
      simp only [TcChainAt, chainHead]; ac_rfl
    rw [e] at h
    have ih := tc_extend nd (y :: rest) (by simp) h
    have e' : TcChainAt M (x :: y :: rest ++ [nd]) ⋆ F = TcChainAt M (y :: rest ++ [nd]) ⋆
        (cell 8 x.1 (ptr y.1) ⋆ cell 8 (x.1 + 8) (ptr x.2.1) ⋆ CellsAt 8 x.2.1 x.2.2 M ⋆ F) := by
      simp only [List.cons_append, TcChainAt, chainHead]; ac_rfl
    rw [e']
    simpa only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] using ih

theorem chainHead_drop {chain : List TcNode} {i : Nat} (hi : i < chain.length) :
    chainHead (chain.drop i) = chain[i].1 := by
  rw [List.drop_eq_getElem_cons hi]; rfl

/-- With `ChainOk`, the head of `chain.drop i` is `NULL` iff `chain` has at most `i` nodes. -/
theorem chainHead_drop_eq_zero {M : Nat} {chain : List TcNode} (hok : ChainOk M chain) (i : Nat) :
    chainHead (chain.drop i) = 0 ↔ chain.length ≤ i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hc
    rw [chainHead_drop (by omega)] at h
    exact (hok _ (List.getElem_mem _)).1 h
  · intro h
    rw [List.drop_eq_nil_of_le h]; rfl

section
variable {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} {pre nsp : Bool}
  {chain : List TcNode} {F : Mem 64 → Prop} {m : Mem 64}

theorem nautyStatics_tc (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ F) :
    ∃ F', m =⋆ TcChainAt S.M chain ⋆ F' := by
  obtain ⟨_, _, fr, h⟩ := NautyStatics.open h
  refine ⟨nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (StatsAt S.stats st pre ⋆
    (ArraysAt S ctx st ⋆ WorkAt S) ⋆ F), ?_⟩
  have e : nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (NautyRest S ctx st pre chain ⋆ F) =
      TcChainAt S.M chain ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
        (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆ WorkAt S) ⋆ F)) := by
    simp only [NautyRest]; ac_rfl
  rw [e] at h; exact h

/-- **The parent cell** `tcnode_parent->next`. -/
theorem parent_load {level : Nat} (h1 : 1 ≤ level) (hl : level - 1 ≤ chain.length)
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ F) :
    ∃ F', m =⋆ cell 8 (tcParent chain level) (ptr (chainHead (chain.drop (level - 1)))) ⋆ F' := by
  by_cases hl1 : level ≤ 1
  · obtain rfl : level = 1 := by omega
    obtain ⟨fr, F', h'⟩ := NautyStatics.load h .tc0next
    have e : tcParent chain 1 = nautyBase + BitVec.ofNat 64 NautyF.tc0next.off := by
      simp [tcParent]
    refine ⟨F', ?_⟩
    rw [e]; exact h'
  · obtain ⟨F', h'⟩ := nautyStatics_tc h
    have hi : level - 2 < chain.length := by omega
    obtain ⟨F'', h''⟩ := tc_next chain (level - 2) hi h'
    refine ⟨F'', ?_⟩
    have e1 : tcParent chain level = chain[level - 2].1 := by
      simp [tcParent, hl1, List.getElem?_eq_getElem hi]
    have e2 : level - 2 + 1 = level - 1 := by omega
    rw [e1]; rw [e2] at h''; exact h''

/-- Node `level - 1`'s `tcellptr` cell. -/
theorem tcell_load {i : Nat} (hi : i < chain.length)
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ F) :
    ∃ F', m =⋆ cell 8 (chain[i].1 + 8) (ptr chain[i].2.1) ⋆ F' := by
  obtain ⟨F', h'⟩ := nautyStatics_tc h
  exact tc_cell chain i hi h'

/-- **A new last node.** With `level - 1` nodes, storing the address of `nd` (whose cells are
beside the statics) into the parent cell appends `nd`. -/
theorem chain_extend {level : Nat} (h1 : 1 ≤ level) (hlen : chain.length = level - 1)
    (nd : TcNode) (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ (TcChainAt S.M [nd] ⋆ F)) :
    m.storeInt (tcParent chain level) 8 (ptr nd.1) =⋆
      NautyStatics S ctx st pre nsp (chain ++ [nd]) ⋆ F := by
  obtain ⟨hi, hok, fr, h⟩ := NautyStatics.open h
  by_cases hl1 : level ≤ 1
  · obtain rfl : chain = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hs := nautyR.store h .tc0next (ptr nd.1)
    rw [bssOf_setF_tc0next] at hs
    have e1 : tcParent [] level = nautyR.addr .tc0next := by simp [tcParent, hl1, nautyR]
    rw [e1]
    refine NautyStatics.close hi hok (fr := fr) ?_
    have e2 : (nautyR.At (bssOf S n st nsp nd.1 fr) ⋆
        (NautyRest S ctx st pre [] ⋆ (TcChainAt S.M [nd] ⋆ F))) =
        (nautyR.At (bssOf S n st nsp (chainHead ([] ++ [nd])) fr) ⋆
          (NautyRest S ctx st pre ([] ++ [nd]) ⋆ F)) := by
      simp only [NautyRest, TcChainAt, chainHead, List.nil_append, emp_sep, sep_emp]
      ac_rfl
    rw [← e2]; exact hs
  · have hc : 0 < chain.length := by omega
    have e : nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
        (NautyRest S ctx st pre chain ⋆ (TcChainAt S.M [nd] ⋆ F)) =
        TcChainAt S.M chain ⋆ (TcChainAt S.M [nd] ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
          (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆ WorkAt S) ⋆ F))) := by
      simp only [NautyRest]; ac_rfl
    rw [e] at h
    have hs := tc_extend nd chain hc h
    have e1 : tcParent chain level = chain[chain.length - 1].1 := by
      have hi' : level - 2 < chain.length := by omega
      simp only [tcParent, hl1, ite_false, List.getElem?_eq_getElem hi', Option.map_some,
        Option.getD_some]
      congr 2; omega
    have e2 : chainHead (chain ++ [nd]) = chainHead chain := by
      cases chain with
      | nil => simp at hc
      | cons x xs => rfl
    rw [e1]
    refine NautyStatics.close hi hok (fr := fr) ?_
    rw [e2]
    have e3 : TcChainAt S.M (chain ++ [nd]) ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
        (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆ WorkAt S) ⋆ F)) =
        nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
          (NautyRest S ctx st pre (chain ++ [nd]) ⋆ F) := by
      simp only [NautyRest]; ac_rfl
    rw [← e3]; exact hs

end

end Track4.Search.Firstpath
