import Track4.Fn.Harness.MainDefs
import NautyVerified.Spec.SearchInfRun
import HexGraphIso.Nauty.Policy.Generated.Root
import HexGraphIso.Nauty.Policy.Result
import Track4.Shared.Fn.Harness.MainPure

/-!
# `main`'s pure lemmas

The facts about HexGraphIso's model that `main`'s contract (`Fn/Harness/Main*.lean`) needs,
over the definitions of `Fn/Harness/MainDefs.lean`. The proofs are copied from the Clight
development (`NautyVerified/Proofs/Harness/{Part,PartC,PartMain,Words,Tail}.lean` and
`NautyVerified/Proofs/Top/Nauty.lean`), which is CompCert-dependent and cannot be imported.

## The initial partition (`main`'s `lab`/`ptn` loops, `0x4011d0`..`0x40124a`)

The `lab` loop runs `c` from 0 to `maxc G` and `j` from 0 to `n`, appending `j` when
`keyOf G j = c`; the state after `(c, j)` is `labAfter`/`ptnAfter (keyOf G) n c j`, stepped by
* `listed_succ`: `listed key n c (j + 1) = listed key n c j ++ (if key j = c then [j] else [])`,
* `listed_next`: `listed key n c n = listed key n (c + 1) 0`,
* `labAfter_zero`/`ptnAfter_zero` (the zeroed arrays), `labAfter_succ`/`ptnAfter_succ` (the
  stores), and `listed_lt` (listed vertices are below `n`).
After the loop (`c = maxc G + 1`), `listed_full_length` and `mainLab_eq`: `lab` is
`arrInt (initialPartition G).1`. The end-marking loop runs `i` from 0 to `n` on
`endPtn (keyOf G) L n i` (`endPtn_zero`, `endPtn_mark`, `endPtn_keep`), and `mainPtn_eq`: at
`i = n` it is `arrInt (harnessPtn n (initialPartition G).2)` (on positions below `n`).
For the colour loop: `keyOf_le_maxc`, `maxc_lt` (`maxc G < k` when `0 < n`), `maxc_take_succ`.

## The output (`dnOut_expected`)

`mainOut G (setwordsNeeded n) cw = expected G` when `cw` represents the root's final canonical
graph `updatecan ⟨rowsOf G⟩ r.canong r.canonlab r.samerows` on all `n` rows (`CanongAt … n`,
as `DnOut` has it).
-/

namespace Track4.Fn.Harness.MainPure

open Track4 Track4.NautyState Track4.NautyTop Track4.Search Track4.Fn.Harness.DN
open Track4.Fn.Harness.MainDefs
open NautyVerified.Spec (SetRep SetwordsMem bitAt setRep_insert)
open NautyVerified.Statement (maxN expected setwordsNeeded rowWords finalState asInt asLong)
open Hex.GraphIso
open Hex.GraphIso.Nauty (VSet initialPartition colorClass rowsOf updatecan runColoredTraced runState
  finish TraceRun RunResult canonlab_size canonlab_cellsReach cellsReach_lt runState_orbits OrbitsOk
  OrbSound canongInv_size canong_inv emitted_admitted rowOf mem_rowOf)

/-! ## Cell ends (Clight `Part.lean`) -/

/-! ## The classes the harness lists -/

/-! ## The `lab`/`ptn` arrays during the loop -/

/-! ## `G`'s colours -/

/-! ## The loops' final states -/

/-- The initial labelling's entries are vertices. -/
theorem initialLab_lt {n k : Nat} (G : Colored n k) :
    ∀ x < n, (initialPartition G).1[x]! < n := by
  intro x hx
  have hl : (listed (keyOf G) n k 0).length = n := listed_full _ fun v hv => keyOf_bound G hv
  rw [initialPartition_eq]
  simp only
  rw [getElem!_pos _ x (by simp [hl, hx])]
  simp only [List.getElem_toArray]
  exact listed_lt _ (Nat.zero_le n) _ (List.getElem_mem _)

/-! ## The output -/

/-- Summing the set bits of the first `k` positions (from the most
significant end) of a word gives its top `k` bits. -/
theorem foldl_bits (x : BitVec 64) (p : Nat → Prop) [DecidablePred p]
    (hp : ∀ b < 64, p b ↔ x.getMsbD b = true) :
    ∀ k ≤ 64, (List.range k).foldl (fun acc b => if p b then acc + 2 ^ (63 - b) else acc) 0 =
      x.toNat / 2 ^ (64 - k) * 2 ^ (64 - k)
  | 0, _ => by
    simp only [List.range_zero, List.foldl_nil, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (by have := x.isLt; simpa using this)]
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, foldl_bits x p hp k (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [show 64 - (k + 1) = 63 - k by omega, show 64 - k = (63 - k) + 1 by omega]
    have hbit : p k ↔ x.toNat / 2 ^ (63 - k) % 2 = 1 := by
      rw [hp k (by omega), BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD, Nat.testBit,
        Nat.shiftRight_eq_div_pow]
      simp only [show k < 64 by omega, decide_true, Bool.true_and,
        show 64 - 1 - k = 63 - k by omega]
      simp [Nat.one_and_eq_mod_two]
    generalize 63 - k = j at *
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.mul_assoc]
    generalize x.toNat / 2 ^ j = y at *
    generalize 2 ^ j = P
    have hy := Nat.div_add_mod y 2
    split
    · rename_i h
      have h1 := hbit.1 h
      rw [h1] at hy
      conv => rhs; rw [← hy]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2, Nat.mul_right_comm]
    · rename_i h
      have h0 : y % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one y with h' | h'
        · exact h'
        · exact absurd (hbit.2 h') h
      rw [h0] at hy
      conv => rhs; rw [← hy]
      rw [Nat.add_zero, Nat.mul_comm 2, Nat.mul_right_comm]

/-- A word is the sum of its set bits. -/
theorem ofNat_foldl_bits (x : BitVec 64) (p : Nat → Prop) [DecidablePred p]
    (hp : ∀ b < 64, p b ↔ x.getMsbD b = true) :
    BitVec.ofNat 64 ((List.range 64).foldl
      (fun acc b => if p b then acc + 2 ^ (63 - b) else acc) 0) = x := by
  rw [foldl_bits x p hp 64 (by omega)]
  simp

theorem rowWords_of_setRep {n M : Nat} {ws : Nat → BitVec 64} {s : VSet n} (h : SetRep ws M s) :
    rowWords M s = (List.range M).map fun w => (ws w).toInt := by
  unfold rowWords
  refine List.map_congr_left fun w hw => ?_
  rw [List.mem_range] at hw
  congr 1
  refine ofNat_foldl_bits (ws w) _ fun b hb => ?_
  have hv : 64 * w + b < 64 * M := by omega
  have hm := h.2 _ hv
  simp only [SetwordsMem, show (64 * w + b) / 64 = w by omega,
    show (64 * w + b) % 64 = b by omega] at hm
  rw [hm]
  constructor
  · exact fun h => h.2
  · exact fun h' => ⟨VSet.mem_lt h', h'⟩

/-- The words of `canong`, row by row, are `expected`'s rows. -/
theorem words_eq_rowWords {n M : Nat} (cw : Nat → BitVec 64) (c : Array (VSet n))
    (hc : c.size = n) (h : ∀ v < n, SetRep (fun w => cw (M * v + w)) M c[v]!) :
    (List.range (M * n)).map (words cw) = c.toList.flatMap (rowWords M) := by
  have key : ∀ N ≤ n, ((List.range N).map fun v => c[v]!).flatMap (rowWords M) =
      (List.range (M * N)).map (words cw) := by
    intro N
    induction N with
    | zero => intro; simp
    | succ N ih =>
      intro hN
      rw [List.range_succ, List.map_append, List.flatMap_append, ih (by omega),
        Nat.mul_succ, List.range_add, List.map_append]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_map]
      rw [rowWords_of_setRep (h N (by omega))]
      rfl
  rw [← key n (Nat.le_refl _)]
  congr 1
  apply List.ext_getElem (by simp [hc])
  intro i h1 h2
  simp [getElem!_pos c i (by simp at h1; omega)]

/-- `List.range n` read off an array of size `n`, through `i32`, when its entries fit. -/
theorem range_map_i32 {a : Array Nat} {n : Nat} (h : a.size = n) (hs : ∀ j < n, a[j]! < 2 ^ 31) :
    (List.range n).map (fun j => i32 (arrInt a j)) = a.toList.map (fun (i : Nat) => (i : Int)) := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  have hi : i < n := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, arrInt, i32]
  have := hs i hi
  rw [getElem!_pos a i (by omega)] at this ⊢
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem i32_nat (v : Nat) : i32 (v : Int) = asInt v := by
  simp only [i32, asInt, BitVec.ofInt_natCast]

theorem i64_nat (v : Nat) : i64 (v : Int) = asLong v := by
  simp only [i64, asLong, BitVec.ofInt_natCast]

/-- HexGraphIso's traced run is the root node's run, finished. -/
theorem finish_rootRes {n k : Nat} (G : Colored n k) (hn0 : 0 < n) (hmax : n ≤ maxN) :
    finish (ctxOf G) (rootRes G).2 = runColoredTraced G := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    have : maxN = 65536 := rfl
    show n + 2 < 2000000002; omega
  have hf : nodeFuel n 1 = n + 2 := by simp only [nodeFuel]; omega
  have h := NautyVerified.Spec.SearchInf.runTraced_inf G hn0 hn
  simp only [rootRes, hexNode, hf]
  exact h

theorem orbits_rootRes {n k : Nat} (G : Colored n k) (hn0 : 0 < n) (hmax : n ≤ maxN) :
    (rootRes G).2.orbits = (finalState G).orbits := by
  have hn : n + 2 < NautyVerified.Spec.SearchInf.nautyInfinity := by
    have : maxN = 65536 := rfl
    show n + 2 < 2000000002; omega
  have hf : nodeFuel n 1 = n + 2 := by simp only [nodeFuel]; omega
  simp only [rootRes, hexNode, hf]
  exact NautyVerified.Spec.SearchInf.orbits_inf G hn0 hn

/-- At the root, `emWords` is the words of HexGraphIso's emitted generators. -/
theorem emWords_root {n k : Nat} (G : Colored n k) (hn0 : 0 < n) (hmax : n ≤ maxN) :
    emWords (ctxOf G) true 1 (rootCells G) (rootSt G) =
      gensWords (runColoredTraced G).emitted.toList n := by
  have h := congrArg TraceRun.emitted (finish_rootRes G hn0 hmax)
  rw [emWords]
  simp only [added]
  rw [show (rootSt G).emitted = #[] from rfl, Array.size_empty, List.drop_zero]
  exact congrArg (gensWords · n) (congrArg Array.toList h)

theorem size_of_autom {n k : Nat} {G : Colored n k} {γ : Array Nat} {p : Hex.Perm n}
    (h : autom? G γ = some p) : γ.size = n := by
  rw [autom?] at h
  split at h
  · rename_i q hq
    rw [Hex.Perm.ofNatArray?] at hq
    split at hq
    · rename_i hc; exact hc.1
    · simp at hq
  · simp at h

theorem genWords_eq {n : Nat} {γ : Array Nat} (hs : γ.size = n) :
    genWords γ n = 1 :: γ.toList.map (fun (i : Nat) => (i : Int)) := by
  simp only [genWords, List.cons.injEq, true_and]
  apply List.ext_getElem
  · simp [hs]
  · intro i h1 h2
    have hi : i < γ.size := by simpa [hs] using h1
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [getElem!_pos γ i hi]

/-- The words of arrays of size `n` are their entries, tagged 1. -/
theorem gensWords_sized {n : Nat} (l : List (Array Nat)) (hl : ∀ γ ∈ l, γ.size = n) :
    gensWords l n = l.flatMap (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [gensWords, List.flatMap_cons] at ih ⊢
    rw [ih (fun γ h => hl γ (List.mem_cons_of_mem _ h)), genWords_eq (hl g List.mem_cons_self)]

/-- The words of the emitted generators are `expected`'s first block. -/
theorem gensWords_emitted {n k : Nat} (G : Colored n k) :
    gensWords (runColoredTraced G).emitted.toList n =
      (runColoredTraced G).emitted.toList.flatMap
        (fun p => 1 :: p.toList.map (fun (i : Nat) => (i : Int))) :=
  gensWords_sized _ fun γ hγ => (emitted_admitted G hγ).elim fun _ hp => size_of_autom hp

/-- **Everything `main` writes is `expected G`**: the generators `nauty()` emitted (`DnOut`'s
output), then `mainTail` as read off `DnOut`'s cells, with `cw` the setwords of the canonical
graph on all `n` rows (`CanongAt pc M (updatecan …) n` with `M = setwordsNeeded n`). -/
theorem dnOut_expected {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN)
    (cw : Nat → BitVec 64)
    (hcw : ∀ v < n, SetRep (fun w => cw (setwordsNeeded n * v + w)) (setwordsNeeded n)
      (updatecan ⟨rowsOf G⟩ (rootRes G).2.canong (rootRes G).2.canonlab (rootRes G).2.samerows)[v]!) :
    mainOut G (setwordsNeeded n) cw = expected G := by
  have hfin := finish_rootRes G hn hmax
  have hn' : n < 2 ^ 31 := by have : maxN = 65536 := rfl; omega
  -- the canonical labelling
  have hcl : (rootRes G).2.canonlab = (runColoredTraced G).result.canonlab :=
    congrArg (fun T => T.result.canonlab) hfin
  have hsz : (runColoredTraced G).result.canonlab.size = n := canonlab_size G
  have hlab : (List.range n).map (fun i => i32 (arrInt (rootRes G).2.canonlab i)) =
      (runColoredTraced G).result.canonlab.toList.map (fun (i : Nat) => (i : Int)) := by
    rw [hcl]
    refine range_map_i32 hsz fun j hj => ?_
    have := cellsReach_lt (canonlab_cellsReach G) j hj
    exact Nat.lt_trans (by exact this) hn'
  -- the orbits
  have horb := runState_orbits G
  unfold OrbitsOk OrbSound at horb
  have hfs : finalState G = (runState n (rowsOf G) (initialPartition G).1 (initialPartition G).2).2 :=
    rfl
  have hob : (List.range n).map (fun i => i32 (arrInt (rootRes G).2.orbits i)) =
      (finalState G).orbits.toList.map (fun (i : Nat) => (i : Int)) := by
    rw [orbits_rootRes G hn hmax]
    refine range_map_i32 (by rw [hfs]; exact horb.1) fun j hj => ?_
    have := (horb.2 j hj).1
    rw [hfs]; omega
  -- the canonical graph
  have hcg : updatecan ⟨rowsOf G⟩ (rootRes G).2.canong (rootRes G).2.canonlab
      (rootRes G).2.samerows = (runColoredTraced G).result.canong :=
    congrArg (fun T => T.result.canong) hfin
  have hcs : (runColoredTraced G).result.canong.size = n := canongInv_size (canong_inv G)
  have hwords : (List.range (setwordsNeeded n * n)).map (words cw) =
      (runColoredTraced G).result.canong.toList.flatMap (rowWords (setwordsNeeded n)) := by
    rw [← hcg]
    exact words_eq_rowWords cw _ (by rw [hcg]; exact hcs) hcw
  -- the statistics
  have hR : ∀ {α : Type} (f : RunResult n → α), f (finish (ctxOf G) (rootRes G).2).result =
      f (runColoredTraced G).result := fun f => by rw [hfin]
  have s1 := hR (·.numorbits)
  have s2 := hR (·.numgenerators)
  have s3 := hR (·.numnodes)
  have s4 := hR (·.numbadleaves)
  have s5 := hR (·.maxlevel)
  have s6 := hR (·.tctotal)
  have s7 := hR (·.canupdates)
  simp only [finish] at s1 s2 s3 s4 s5 s6 s7
  rw [mainOut, mainTail, emWords_root G hn hmax, gensWords_emitted, expected]
  simp only [hlab, hob, hwords, i32_nat, i64_nat, s1, s2, s3, s4, s5, s6, s7,
    List.append_assoc]
  rfl

/-! ## The edge loop (Clight `Harness/Graph.lean`) -/

theorem edgeWords_zero {n : Nat} (M : Nat) (es : List (Fin n × Fin n)) :
    edgeWords M es 0 = fun _ => 0 := by
  simp [edgeWords]

theorem edgeWords_succ {n : Nat} (M : Nat) (es : List (Fin n × Fin n)) {k : Nat}
    (hk : k < es.length) :
    edgeWords M es (k + 1) =
      setEdge M (setEdge M (edgeWords M es k) es[k].1.val es[k].2.val) es[k].2.val es[k].1.val := by
  simp only [edgeWords, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Row `v` after one edge: `ADDONEEDGE(g, a, b)` sets `b` in row `a`, then `a` in row `b`. -/
def edgeStep {n : Nat} (v : Nat) (s : VSet n) (e : Fin n × Fin n) : VSet n :=
  let s := if e.1.val = v then s.insert e.2.val else s
  if e.2.val = v then s.insert e.1.val else s

/-- Row `v` after the first `k` edges. -/
def edgeRow {n : Nat} (es : List (Fin n × Fin n)) (k v : Nat) : VSet n :=
  (es.take k).foldl (edgeStep v) .empty

theorem row_eq {Mw v a w c : Nat} (hw : w < Mw) (hc : c < Mw) (h : Mw * v + w = Mw * a + c) :
    v = a ∧ w = c := by
  have hMw : 0 < Mw := by omega
  have h1 : (Mw * v + w) / Mw = v := by rw [Nat.mul_add_div hMw, Nat.div_eq_of_lt hw]; omega
  have h2 : (Mw * a + c) / Mw = a := by rw [Nat.mul_add_div hMw, Nat.div_eq_of_lt hc]; omega
  rw [h] at h1
  have hva : v = a := by omega
  subst hva
  omega

theorem setRep_congr {n M : Nat} {ws wt : Nat → BitVec 64} {s : VSet n} (h : SetRep ws M s)
    (he : ∀ w < M, ws w = wt w) : SetRep wt M s :=
  ⟨h.1, fun u hu => by
    rw [← h.2 u hu]; simp only [SetwordsMem]; rw [he _ (by omega)]⟩

theorem setRep_setEdge {n M : Nat} {W : Nat → BitVec 64} {s : VSet n} {a b v : Nat}
    (h : SetRep (fun w => W (M * v + w)) M s) (hb : b < n) :
    SetRep (fun w => setEdge M W a b (M * v + w)) M (if a = v then s.insert b else s) := by
  have hbM : b / 64 < M := by have := h.1; omega
  by_cases hav : a = v
  · subst hav
    rw [if_pos rfl]
    refine setRep_congr (setRep_insert h hb) fun w hw => ?_
    simp only [setEdge]
    by_cases hwb : w = b / 64
    · subst hwb; simp
    · rw [ite_eq_right hwb, ite_eq_right (by omega)]
  · rw [if_neg hav]
    refine setRep_congr h fun w hw => ?_
    simp only [setEdge]
    rw [ite_eq_right fun he => hav (row_eq hw hbM he).1.symm]

theorem setRep_edgeWords {n M : Nat} (es : List (Fin n × Fin n)) (hn : n ≤ 64 * M) :
    ∀ k v, SetRep (fun w => edgeWords M es k (M * v + w)) M (edgeRow es k v) := by
  intro k
  induction k with
  | zero =>
    intro v
    simp only [edgeWords, edgeRow, List.take_zero, List.foldl_nil]
    exact ⟨hn, fun u _ => by simp [SetwordsMem]⟩
  | succ k ih =>
    intro v
    rcases Nat.lt_or_ge k es.length with hk | hk
    · simp only [edgeWords, edgeRow, List.take_add_one, List.getElem?_eq_getElem hk,
        Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := setRep_setEdge (a := es[k].1.val) (b := es[k].2.val) (ih v) es[k].2.isLt
      have h2 := setRep_setEdge (a := es[k].2.val) (b := es[k].1.val) h1 es[k].1.isLt
      exact h2
    · rw [show edgeWords M es (k + 1) = edgeWords M es k by
          simp only [edgeWords]; rw [List.take_of_length_le (by omega),
            List.take_of_length_le (by omega)],
        show edgeRow es (k + 1) v = edgeRow es k v by
          simp only [edgeRow]; rw [List.take_of_length_le (by omega),
            List.take_of_length_le (by omega)]]
      exact ih v

theorem mem_edgeStep {n : Nat} (v u : Nat) (s : VSet n) (e : Fin n × Fin n) :
    (edgeStep v s e).mem u =
      (s.mem u || decide ((e.1.val = v ∧ e.2.val = u) ∨ (e.2.val = v ∧ e.1.val = u))) := by
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  unfold edgeStep
  by_cases ha : e.1.val = v <;> by_cases hb : e.2.val = v
  · simp only [ha, hb, ite_true, VSet.mem_insert_of_lt _ (show v < n by omega)]
    cases s.mem u <;> by_cases hu : v = u <;> simp [hu]
  · simp only [ha, hb, ite_true, ite_false, VSet.mem_insert_of_lt _ h2]
    cases s.mem u <;> by_cases hu : e.2.val = u <;> simp [hu, hb, ha]
  · simp only [ha, hb, ite_true, ite_false, VSet.mem_insert_of_lt _ h1]
    cases s.mem u <;> by_cases hu : e.1.val = u <;> simp [hu, hb, ha]
  · simp only [ha, hb, ite_false]
    cases s.mem u <;> simp [ha, hb]

theorem mem_foldl_edgeStep {n : Nat} (v u : Nat) :
    ∀ (l : List (Fin n × Fin n)) (s : VSet n), (l.foldl (edgeStep v) s).mem u =
      (s.mem u || decide (∃ e ∈ l, (e.1.val = v ∧ e.2.val = u) ∨ (e.2.val = v ∧ e.1.val = u)))
  | [], s => by simp
  | e :: l, s => by
    rw [List.foldl_cons, mem_foldl_edgeStep v u l, mem_edgeStep, Bool.or_assoc, ← Bool.decide_or]
    congr 1
    apply decide_eq_decide.2
    constructor
    · rintro (h | ⟨e', he', h⟩)
      · exact ⟨e, List.mem_cons_self, h⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', h⟩
    · rintro ⟨e', he', h⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact .inl h
      · exact .inr ⟨e', he', h⟩

/-- After all edges, the rows are `G`'s. -/
theorem edgeRow_rowsOf {n k : Nat} {G : Colored n k} {es : List (Fin n × Fin n)}
    (hadj : ∀ u v : Fin n, G.graph.adj u v = true ↔ ((u, v) ∈ es ∨ (v, u) ∈ es)) {v : Nat}
    (hv : v < n) : edgeRow es es.length v = (rowsOf G)[v]! := by
  apply VSet.ext
  intro u
  simp only [edgeRow, List.take_length]
  rw [mem_foldl_edgeStep, VSet.mem_empty, Bool.false_or]
  have hrow : (rowsOf G)[v]! = rowOf G v := by
    simp [rowsOf, hv]
  rw [hrow, mem_rowOf]
  by_cases hu : u < n
  · rw [dite_eq_left ⟨hv, hu⟩]
    rcases hA : G.graph.adj ⟨v, hv⟩ ⟨u, hu⟩ with _ | _
    · simp only [decide_eq_false_iff_not]
      rintro ⟨e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
      · have : (⟨v, hv⟩, ⟨u, hu⟩) = e := by ext <;> simp [h1, h2]
        have := (hadj ⟨v, hv⟩ ⟨u, hu⟩).2 (.inl (this ▸ he))
        rw [hA] at this; cases this
      · have : (⟨u, hu⟩, ⟨v, hv⟩) = e := by ext <;> simp [h1, h2]
        have := (hadj ⟨v, hv⟩ ⟨u, hu⟩).2 (.inr (this ▸ he))
        rw [hA] at this; cases this
    · simp only [decide_eq_true_eq]
      rcases (hadj ⟨v, hv⟩ ⟨u, hu⟩).1 hA with h | h
      · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  · rw [dite_eq_right (fun h => hu h.2)]
    simp only [decide_eq_false_iff_not]
    rintro ⟨e, -, (⟨-, h2⟩ | ⟨-, h2⟩)⟩
    · exact hu (h2 ▸ e.2.isLt)
    · exact hu (h2 ▸ e.1.isLt)

/-- **The edge loop builds `G`'s rows**: after all `es.length` edges, row `v` of the words
represents `(rowsOf G)[v]!`. -/
theorem edgeWords_rows {n k : Nat} (G : Colored n k) (M : Nat) (es : List (Fin n × Fin n))
    (hn : n ≤ 64 * M)
    (hadj : ∀ u v : Fin n, G.graph.adj u v = true ↔ ((u, v) ∈ es ∨ (v, u) ∈ es)) :
    ∀ v < n, SetRep (fun w => edgeWords M es es.length (M * v + w)) M (rowsOf G)[v]! := by
  intro v hv
  rw [← edgeRow_rowsOf hadj hv]
  exact setRep_edgeWords es hn _ v

end Track4.Fn.Harness.MainPure
