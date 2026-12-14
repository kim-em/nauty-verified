import NautyVerified.Proofs.Refine.CellCount
import NautyVerified.Proofs.Refine.Trivial
import NautyVerified.Proofs.Refine.Perm
import NautyVerified.Proofs.Set.Elem
import HexGraphIso.Nauty.Equitable.Basic

/-!
# The neighbour count into a two-position splitter

The optimized `refine` (track 1, `experiments/optimization/c_source.py`, candidate
`p2h`) counts each member `labc1 = lab[i]`'s neighbours in a splitter cell of two
positions (`split2 == split1 + 1`) by testing bit `labc1` of the splitter's rows
`gptr = GRAPHROW(g, v1, m)` and `set1 = GRAPHROW(g, v2, m)`, for its members
`v1 = lab[split1]` and `v2 = lab[split2]`, read before the pass. Both tests are
unconditional: the rows are symmetric (`GSymm`) and `v1 != v2` (`LabInj`). Other
splitters use the word window (`cntBodyW`, the loop of `cntHeadW`).

- `cardInter_pair`: the count of `c`'s neighbours into `worksetOf lab s (s + 1)` is
  `pairCnt`;
- `wp_cntPair`: the two tests leave `cnt` holding `pairCnt`;
- `cntHeadP_ok`: the whole per-member count is a `CountHead` for `SpPair`, the
  window's `SpWin` with the splitter's positions and members in temporaries.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc
open NautyVerified.Proofs.Set (longs isElement)
open NautyVerified.Proofs.Graph (GraphAt)
open Hex.GraphIso.Nauty

variable {xi : ExternalCalls}

/-! ## The count -/

/-- Whether `c` is in the rows `ra` and `rb`, counted: for rows `g[a]`, `g[b]` of a symmetric
graph and `a ≠ b`, the number of `c`'s neighbours among `a` and `b`. -/
def pairCnt {n : Nat} (ra rb : VSet n) (c : Nat) : Nat :=
  (if ra.mem c then 1 else 0) + (if rb.mem c then 1 else 0)

theorem pairCnt_le {n : Nat} (ra rb : VSet n) (c : Nat) : pairCnt ra rb c ≤ 2 := by
  unfold pairCnt; split <;> split <;> omega

theorem cardInter_pair {n : Nat} {ctx : Ctx n} (hsym : GSymm ctx) (lab : Array Nat) (s : Nat)
    (hne : lab[s]! ≠ lab[s + 1]!) (ha : lab[s]! < n) (hb : lab[s + 1]! < n) {c : Nat} (hc : c < n) :
    (worksetOf n lab s (s + 1)).cardInter ctx.g[c]! =
      pairCnt ctx.g[lab[s]!]! ctx.g[lab[s + 1]!]! c := by
  rw [worksetOf_split (j := s) (Nat.le_refl s) (by omega), worksetOf_singleton,
    worksetOf_singleton, pairCnt, VSet.cardInter_union_disjoint, VSet.cardInter_singleton,
    VSet.cardInter_singleton, ← hsym c _ hc ha, ← hsym c _ hc hb]
  refine VSet.eq_empty_iff.mpr fun v => ?_
  rw [VSet.mem_inter, VSet.mem_insert, VSet.mem_insert, VSet.mem_empty]
  by_cases h1 : lab[s]! = v
  · subst h1
    have : (lab[s + 1]! == lab[s]!) = false := by simpa using hne.symm
    simp [this]
  · have : (lab[s]! == v) = false := by simpa using h1
    simp [this]

/-! ## The statements -/

/-- `GRAPHROW(g, lab[i], m)`. -/
abbrev rowPtr : expr :=
  .Ebinop .Oadd (.Ecast (Set.pv dense.id.g) (tptr tulong))
    (.Ebinop .Omul (tv dense.id.m) (.Ecast (ix dense.id.lab (tv dense.id.i)) tulong) tulong)
    (tptr tulong)

/-- `++cnt`. -/
abbrev incCnt : statement :=
  Set.sk (.Sset dense.id.cnt (.Ebinop .Oadd (tv dense.id.cnt) (ci 1 tint) tint))

/-- `GRAPHROW(g, x, m)`. -/
abbrev rowPtrV (x : Common.AST.ident) : expr :=
  .Ebinop .Oadd (.Ecast (Set.pv dense.id.g) (tptr tulong))
    (.Ebinop .Omul (tv dense.id.m) (.Ecast (tv x) tulong) tulong) (tptr tulong)

/-- `if ((long)(s[SETWD(labc1)] << SETBT(labc1)) < 0) ++cnt;` -/
abbrev rowInc (s : Common.AST.ident) : statement :=
  .Sifthenelse (inRowE s (tv dense.id.labc1)) incCnt .Sskip

/-- `gptr = GRAPHROW(g, v1, m); set1 = GRAPHROW(g, v2, m); labc1 = lab[i];` and the two
tests of bit `labc1` of `gptr` and `set1`. -/
abbrev cntPair : statement :=
  .Ssequence (Set.sk (.Sset dense.id.gptr (rowPtrV dense.id.v1)))
    (.Ssequence (Set.sk (.Sset dense.id.set1 (rowPtrV dense.id.v2)))
      (.Ssequence (Set.sk (.Sset dense.id.labc1 (ix dense.id.lab (tv dense.id.i))))
        (.Ssequence (Set.sk (rowInc dense.id.gptr)) (Set.sk (rowInc dense.id.set1)))))

/-- `set1 = workset + wlo; set2 = GRAPHROW(g, lab[i], m) + wlo;` and the word loop over
`wn` words with temporaries `a b c d`. -/
abbrev cntBodyW (a b c d : Common.AST.ident) : statement :=
  .Ssequence (Set.sk (.Sset dense.id.set1 (winPtr (.Evar dense.id.«naugraph:workset» (tptr tulong)))))
    (.Ssequence (Set.sk (.Sset dense.id.set2 (winPtr rowPtr))) (popLoopG dense.id.wn a b c d))

/-- `cnt = 0; if (split2 == split1 + 1) cntPair else cntBodyW;` then `rest`. -/
abbrev cntHeadP (a b c d : Common.AST.ident) (rest : statement) : statement :=
  .Ssequence (Set.sk (.Sset dense.id.cnt (ci 0 tint)))
    (.Ssequence
      (Set.sk (.Sifthenelse
        (.Ebinop .Oeq (tv dense.id.split2) (.Ebinop .Oadd (tv dense.id.split1) (ci 1 tint) tint) tint)
        cntPair (cntBodyW a b c d)))
      rest)

theorem countRest_D0 : countRest =
    countRestTG (cntHeadP (idOf 724) (idOf 725) (idOf 726) (idOf 727)) (idOf 723) := rfl

/-! ## The row pointer -/

theorem eval_rowPtr {le : temp_env} {m : mem} {n : Nat} {L : Loc} {st : RefineSt n} {i : Nat}
    (hok : Ok n L) (ht : Tmp le L st) (hlab : ArrayAt m .Mint32 L.bl L.lb (ints st.lab) n)
    (hi : PTree.get dense.id.i le = some (.Vint (ir i))) (hin : i < n) (hli : st.lab[i]! < n) :
    Exec.evalExpr ge empty_env le m rowPtr =
      some (.Vptr L.bg (ptrTo (intOfZ (Ptrofs.unsigned L.gofs)) 8 (L.M * st.lab[i]!))) := by
  have hM := hok.Mlt
  have hn := hok.nlt
  have hle := eval_at (ge := ge) (e := empty_env) (le := le) (m := m) hlab (by omega)
    dense.id.lab ht.lab (tv dense.id.i) i hin hi rfl
  have e3 : Exec.evalExpr ge empty_env le m
      (.Ecast (ix dense.id.lab (tv dense.id.i)) tulong) = some (.Vlong (lr (st.lab[i]! : Int))) := by
    rw [Exec.evalExpr, hle]
    simp only [ints, typeof, cop, cast_int_long_ir (a := (st.lab[i]! : Int)) ⟨by omega, by omega⟩]
  rw [Exec.evalExpr, show Exec.evalExpr ge empty_env le m (.Ecast (Set.pv dense.id.g) (tptr tulong)) =
    some (.Vptr L.bg L.gofs) by simp only [Exec.evalExpr]; rw [ht.g]; simp only [typeof, cop],
    Exec.evalExpr, show Exec.evalExpr ge empty_env le m (tv dense.id.m) = some (.Vint (ir L.M)) from ht.m,
    e3]
  simp only [typeof, cop, Graph.mul_lr (show L.M < 2147483648 by omega)]
  rw [show ((L.M : Int) * (st.lab[i]! : Int)) = ((L.M * st.lab[i]! : Nat) : Int) by push_cast; rfl,
    Graph.add_ptrTo_long]

/-- `GRAPHROW(g, x, m)`, for `x` holding a vertex `v`. -/
theorem eval_rowPtrV {le : temp_env} {m : mem} {n : Nat} {L : Loc} {st : RefineSt n}
    {x : Common.AST.ident} {v : Nat}
    (hok : Ok n L) (ht : Tmp le L st) (hx : PTree.get x le = some (.Vint (ir v))) (hv : v < n) :
    Exec.evalExpr ge empty_env le m (rowPtrV x) =
      some (.Vptr L.bg (ptrTo (intOfZ (Ptrofs.unsigned L.gofs)) 8 (L.M * v))) := by
  have hM := hok.Mlt
  have hn := hok.nlt
  have e3 : Exec.evalExpr ge empty_env le m (.Ecast (tv x) tulong) = some (.Vlong (lr (v : Int))) := by
    rw [Exec.evalExpr, show Exec.evalExpr ge empty_env le m (tv x) = some (.Vint (ir v)) from hx]
    simp only [typeof, cop, cast_int_long_ir (a := (v : Int)) ⟨by omega, by omega⟩]
  rw [Exec.evalExpr, show Exec.evalExpr ge empty_env le m (.Ecast (Set.pv dense.id.g) (tptr tulong)) =
    some (.Vptr L.bg L.gofs) by simp only [Exec.evalExpr]; rw [ht.g]; simp only [typeof, cop],
    Exec.evalExpr, show Exec.evalExpr ge empty_env le m (tv dense.id.m) = some (.Vint (ir L.M)) from ht.m,
    e3]
  simp only [typeof, cop, Graph.mul_lr (show L.M < 2147483648 by omega)]
  rw [show ((L.M : Int) * (v : Int)) = ((L.M * v : Nat) : Int) by push_cast; rfl,
    Graph.add_ptrTo_long]

/-! ## One bit test -/

theorem wp_rowInc {f : function} {Q : Post} {le : temp_env} {m : mem} {s : Common.AST.ident}
    {n : Nat} {L : Loc} {rows : Array (VSet n)} {v c k : Nat}
    (hok : Ok n L) (hg : GraphAt m L.bg L.gofs L.gw rows L.M) (hv : v < n)
    (hs : PTree.get s le = some (.Vptr L.bg (ptrTo (intOfZ (Ptrofs.unsigned L.gofs)) 8 (L.M * v))))
    (hcv : PTree.get dense.id.labc1 le = some (.Vint (ir c))) (hc : c < n)
    (hk : PTree.get dense.id.cnt le = some (.Vint (ir k)))
    (hQ : ∀ le', PTree.get dense.id.cnt le' =
        some (.Vint (ir (k + (if rows[v]!.mem c then 1 else 0) : Nat))) →
      (∀ z, z ≠ dense.id.cnt → PTree.get z le' = PTree.get z le) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (rowInc s) Q empty_env le m := by
  have hM := hok.Mlt
  have hn := hok.nlt
  have hnM := hok.nM
  have hel : Exec.evalExpr ge empty_env le m (inRowE s (tv dense.id.labc1)) =
      some (Val.of_bool (rows[v]!.mem c)) := by
    rw [eval_inRowE (hg.row hv) (by omega) hs (by simp only [Exec.evalExpr]; exact hcv) rfl
      (by omega) (by omega), (hg.rep v hv).2 c (by omega)]
  apply wp_if_eval
  rw [hel]
  by_cases hm : rows[v]!.mem c = true
  · rw [hm]
    simp only [Val.of_bool, ite_true, Vtrue, typeof, cop]
    simp only [incCnt, Set.sk]
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hk, typeof, cop, ir_add]
    refine hQ _ ?_ fun z hz => temps_gso _ _ hz
    rw [temps_gss]; simp only [hm, ite_true]; push_cast; rfl
  · rw [Bool.eq_false_iff.mpr hm]
    simp (config := {decide := true}) only [ite_false, Vfalse, cop, Val.of_bool]
    apply wp_skip
    refine hQ _ ?_ fun _ _ => rfl
    rw [hk, Bool.eq_false_iff.mpr hm]; simp

/-! ## The two tests -/

theorem wp_cntPair {f : function} {Q : Post} {le : temp_env} {m : mem}
    {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n} {i a b : Nat}
    (hok : Ok n L) (ht : Tmp le L st)
    (hg : GraphAt m L.bg L.gofs L.gw ctx.g L.M)
    (hlab : ArrayAt m .Mint32 L.bl L.lb (ints st.lab) n)
    (hi : PTree.get dense.id.i le = some (.Vint (ir i))) (hin : i < n) (hli : st.lab[i]! < n)
    (hv1 : PTree.get dense.id.v1 le = some (.Vint (ir a)))
    (hv2 : PTree.get dense.id.v2 le = some (.Vint (ir b))) (ha : a < n) (hb : b < n)
    (hc0 : PTree.get dense.id.cnt le = some (.Vint (ir 0)))
    (hQ : ∀ le', PTree.get dense.id.cnt le' =
        some (.Vint (ir (pairCnt ctx.g[a]! ctx.g[b]! st.lab[i]! : Nat))) →
      (∀ z, z ≠ dense.id.gptr → z ≠ dense.id.set1 → z ≠ dense.id.labc1 → z ≠ dense.id.cnt →
        PTree.get z le' = PTree.get z le) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f cntPair Q empty_env le m := by
  have hn := hok.nlt
  simp only [cntPair, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_rowPtrV hok ht hv1 ha]
  dsimp only
  let le1 := PTree.set dense.id.gptr
    (.Vptr L.bg (ptrTo (intOfZ (Ptrofs.unsigned L.gofs)) 8 (L.M * a))) le
  have ht1 : Tmp le1 L st := ht.temps fun x hx => temps_gso _ _ (by
    rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_rowPtrV hok ht1 (by show PTree.get _ le1 = _; rw [temps_gso _ _ (by decide)]; exact hv2) hb]
  dsimp only
  let le2 := PTree.set dense.id.set1
    (.Vptr L.bg (ptrTo (intOfZ (Ptrofs.unsigned L.gofs)) 8 (L.M * b))) le1
  have ht2 : Tmp le2 L st := ht1.temps fun x hx => temps_gso _ _ (by
    rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
  have hle := eval_at (ge := ge) (e := empty_env) (le := le2) (m := m) hlab (by omega)
    dense.id.lab ht2.lab (tv dense.id.i) i hin
    (by show PTree.get _ le2 = _; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hi) rfl
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [hle]
  dsimp only
  simp only [ints]
  wp_step; wp_step; wp_step
  refine wp_rowInc (k := 0) hok hg ha
    (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss])
    (temps_gss _ _ _) hli
    (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hc0)
    ?_
  intro le3 hc3 ho3
  wp_step; wp_step
  refine wp_rowInc hok hg hb
    (by rw [ho3 _ (by decide), temps_gso _ _ (by decide), temps_gss])
    (by rw [ho3 _ (by decide), temps_gss]) hli hc3 ?_
  intro le4 hc4 ho4
  refine hQ le4 ?_ fun z h1 h2 h3 h4 => ?_
  · rw [hc4]; simp [pairCnt]
  · rw [ho4 z h4, ho3 z h4, temps_gso _ _ h3, temps_gso _ _ h2, temps_gso _ _ h1]

/-! ## The window loop, without its `cnt = 0` -/

theorem wp_cntBodyW {f : function} {Q : Post} {le : temp_env} {m : mem} {a b c d : Common.AST.ident}
    (hd : [dense.id.c1, a, b, c, d, dense.id.x, dense.id.set1, dense.id.set2, dense.id.cnt,
      dense.id.wn].Pairwise (· ≠ ·))
    {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n} {ws : VSet n} {wsw : Nat → Lib.Integers.int64}
    {i lo w : Nat} (hok : Ok n L) (ht : Tmp le L st)
    (hg : GraphAt m L.bg L.gofs L.gw ctx.g L.M)
    (hlab : ArrayAt m .Mint32 L.bl L.lb (ints st.lab) n)
    (hwsA : ArrayAt m .Mint64 L.bS 0 (longs wsw) L.M)
    (hwsR : SetRep (fun w => bv64 (wsw w)) L.M ws)
    (hwp : Mem.load .Mint64 m Block.naugraphWorkset (zOfInt 0) = some (.Vptr L.bS Ptrofs.zero))
    (hlo : PTree.get dense.id.wlo le = some (.Vint (ir lo)))
    (hwn : PTree.get dense.id.wn le = some (.Vint (ir w))) (hwin : lo + w ≤ L.M)
    (hz : ∀ j < L.M, (j < lo ∨ lo + w ≤ j) → bv64 (wsw j) = 0)
    (hi : PTree.get dense.id.i le = some (.Vint (ir i))) (hin : i < n) (hli : st.lab[i]! < n)
    (hc0 : PTree.get dense.id.cnt le = some (.Vint (ir 0)))
    (hQ : ∀ le', PTree.get dense.id.cnt le' = some (.Vint (ir (ws.cardInter ctx.g[st.lab[i]!]! : Nat))) →
      (∀ z, z ≠ dense.id.c1 → z ≠ a → z ≠ b → z ≠ c → z ≠ d → z ≠ dense.id.x →
        z ≠ dense.id.set1 → z ≠ dense.id.set2 → z ≠ dense.id.cnt →
        PTree.get z le' = PTree.get z le) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (cntBodyW a b c d) Q empty_env le m := by
  have hM := hok.Mlt
  have hnM := hok.nM
  have hn := hok.nlt
  have hlo31 : (lo : Int) < 2147483648 := by omega
  have s1w : dense.id.set1 ≠ dense.id.wlo := by decide
  have s2w : dense.id.set2 ≠ dense.id.wlo := by decide
  have s1m : dense.id.set1 ≠ dense.id.m := by decide
  have s1g : dense.id.set1 ≠ dense.id.g := by decide
  have s1l : dense.id.set1 ≠ dense.id.lab := by decide
  have s1i : dense.id.set1 ≠ dense.id.i := by decide
  simp only [cntBodyW, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [Exec.evalExpr, Set.eval_gptr rfl find_naugraphWorkset hwp,
    show Exec.evalExpr ge empty_env le m (tv dense.id.wlo) = some (.Vint (ir lo)) from hlo]
  simp only [typeof, cop, add_ptrTo _ _ lo hlo31, Set.sizeof_tulong]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  let le1 := PTree.set dense.id.set1 (.Vptr L.bS (ptrTo (intOfZ (Ptrofs.unsigned Ptrofs.zero)) 8 lo)) le
  have ht1 : Tmp le1 L st := ht.temps fun x hx => temps_gso _ _ (by
    rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
  rw [Exec.evalExpr, eval_rowPtr hok ht1 hlab (by show PTree.get _ _ = _; rw [temps_gso _ _ s1i.symm]; exact hi)
      hin hli,
    show Exec.evalExpr ge empty_env le1 m (tv dense.id.wlo) = some (.Vint (ir lo)) from by
      show PTree.get _ _ = _; rw [temps_gso _ _ s1w.symm]; exact hlo]
  simp only [typeof, cop]
  rw [add_ptrTo _ _ lo hlo31, Set.sizeof_tulong]
  have hrow := hg.row hli
  have hrowW := hrow.slice lo w hwin
  have hwsW := hwsA.slice lo w hwin
  refine wp_popLoopG hd (bA := L.bS) (baseA := 0 + csize .Mint64 * lo) (bB := L.bg)
    (baseB := intOfZ (Ptrofs.unsigned (ptrTo (intOfZ (Ptrofs.unsigned L.gofs)) 8 (L.M * st.lab[i]!)))
      + csize .Mint64 * lo)
    (wa := fun j => wsw (lo + j)) (wb := fun j => L.gw (L.M * st.lab[i]! + (lo + j)))
    hwsW hrowW ?_ ?_ ?_ (k := 0) ?_ (by show 0 + 64 * w < 2147483648; omega) ?_
  · rw [← ptrTo_window]
    simp (disch := decide) only [temps_gso, temps_gss]
    rfl
  · rw [← ptrTo_window]
    simp (disch := decide) only [temps_gss]
  · simp (disch := decide) only [temps_gso]; exact hwn
  · simp (disch := decide) only [temps_gso]; exact hc0
  · intro le' hc ho
    apply hQ le'
    · rw [hc, Nat.zero_add, pops_window (b := fun j => L.gw (L.M * st.lab[i]! + j)) hwin hz, pops,
        cardInter_words hwsR (hg.rep _ hli)]
    · intro z h0 h1 h2 h3 h4 h5 h6 h7 h8
      rw [ho z h0 h1 h2 h3 h4 h5 h6 h7 h8, temps_gso _ _ h7, temps_gso _ _ h6]

/-! ## The per-member count -/

/-- The optimized `refine`'s splitter, for `cntHeadP`: the window (`SpWin`), the
positions `s1`, `s2` in `split1`, `split2`, the members `a`, `b` in `v1`, `v2`, and, for
a two-position splitter, its counts as `pairCnt` of the members' rows. -/
def SpPair {n : Nat} (L : Loc) (ctx : Ctx n) (ws : VSet n) (wsw : Nat → Lib.Integers.int64) (lo w s1 s2 a b : Nat)
    (le : temp_env) (m : mem) : Prop :=
  SpWin L ws wsw lo w le m ∧
    PTree.get dense.id.split1 le = some (.Vint (ir s1)) ∧
    PTree.get dense.id.split2 le = some (.Vint (ir s2)) ∧
    PTree.get dense.id.v1 le = some (.Vint (ir a)) ∧
    PTree.get dense.id.v2 le = some (.Vint (ir b)) ∧
    a < n ∧ b < n ∧ s1 < s2 ∧ s2 < n ∧ (s2 = s1 + 1 → ∀ c < n, ws.cardInter ctx.g[c]! = pairCnt ctx.g[a]! ctx.g[b]! c)

theorem SpPair.ok {n : Nat} {L : Loc} {ctx : Ctx n} {ws : VSet n} {wsw : Nat → Lib.Integers.int64}
    {lo w s1 s2 a b : Nat} (d : WDist L) (T : List Common.AST.ident)
    (hT : dense.id.wlo ∉ T ∧ dense.id.wn ∉ T ∧ dense.id.split1 ∉ T ∧ dense.id.split2 ∉ T ∧
      dense.id.v1 ∉ T ∧ dense.id.v2 ∉ T) :
    SpOk (SpPair L ctx ws wsw lo w s1 s2 a b) L T where
  unch := fun ⟨hs, h1⟩ hu hS => ⟨(SpWin.ok d T ⟨hT.1, hT.2.1⟩).unch hs hu hS, h1⟩
  temps := fun ⟨hs, h1, h2, h3, h4, h5⟩ ho =>
    ⟨(SpWin.ok d T ⟨hT.1, hT.2.1⟩).temps hs ho, by rw [ho _ hT.2.2.1]; exact h1,
      by rw [ho _ hT.2.2.2.1]; exact h2, by rw [ho _ hT.2.2.2.2.1]; exact h3,
      by rw [ho _ hT.2.2.2.2.2]; exact h4, h5⟩

theorem cntHeadP_ok {f : function} {a b c d : Common.AST.ident}
    (hd : [dense.id.c1, a, b, c, d, dense.id.x, dense.id.set1, dense.id.set2, dense.id.cnt,
      dense.id.wn].Pairwise (· ≠ ·)) {n : Nat} {L : Loc} {ctx : Ctx n} {ws : VSet n}
    {wsw : Nat → Lib.Integers.int64} {lo w s1 s2 va vb : Nat} :
    CountHead xi f (cntHeadP a b c d) [a, b, c, d] L ctx ws (SpPair L ctx ws wsw lo w s1 s2 va vb) := by
  intro Q le m rest st i ⟨⟨⟨hA, hR, hp⟩, hlo, hwn, hwin, hz⟩, hs1, hs2, hv1, hv2, ha, hb, hs12', hs2n, hcard⟩
    hf ht hi hin hQ
  have hn := hf.ok.nlt
  have e : ∀ {z}, z ≠ dense.id.cnt → PTree.get z (PTree.set dense.id.cnt (.Vint (ir 0)) le) =
      PTree.get z le := fun h => temps_gso _ _ h
  have ht0 : Tmp (PTree.set dense.id.cnt (.Vint (ir 0)) le) L st := ht.temps fun x hx => e (by
    rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
  simp only [cntHeadP, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  wp_step; wp_step; wp_step
  apply wp_if_eval
  simp only [Exec.evalExpr]
  rw [e (by decide), e (by decide), hs1, hs2]
  have hs12 : s1 < n := by omega
  simp only [typeof, cop, ir_add]
  rw [ir_eq (a := (s2 : Int)) (b := (s1 : Int) + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  have hQ' : ∀ le', PTree.get dense.id.cnt le' = some (.Vint (ir (ws.cardInter ctx.g[st.lab[i]!]! : Nat))) →
      (∀ z, z ∉ hdTemps [a, b, c, d] → PTree.get z le' = PTree.get z le) →
      Wp xi ge f rest Q empty_env le' m := hQ
  by_cases hpair : s2 = s1 + 1
  · rw [show decide ((s2 : Int) = (s1 : Int) + 1) = true by simp; omega]
    simp only [ite_true, cop]
    refine wp_cntPair hf.ok ht0 hf.graph hf.larr (by rw [e (by decide)]; exact hi) hin
      (hf.labs i hin) (by rw [e (by decide)]; exact hv1) (by rw [e (by decide)]; exact hv2) ha hb
      (temps_gss _ _ _) ?_
    intro le' hc ho
    refine hQ' le' (by rw [hc, hcard hpair _ (hf.labs i hin)]) fun z hz => ?_
    have e' : ∀ y ∈ hdTemps [a, b, c, d], z ≠ y := fun y hy h => hz (h ▸ hy)
    rw [ho z (e' _ (by simp)) (e' _ (by simp)) (e' _ (by simp)) (e' _ (by simp)), e (e' _ (by simp))]
  · rw [show decide ((s2 : Int) = (s1 : Int) + 1) = false by simp; omega]
    simp (config := {decide := true}) only [ite_false, cop]
    refine wp_cntBodyW hd hf.ok ht0 hf.graph hf.larr hA hR hp (by rw [e (by decide)]; exact hlo)
      (by rw [e (by decide)]; exact hwn) hwin hz (by rw [e (by decide)]; exact hi) hin
      (hf.labs i hin) (temps_gss _ _ _) ?_
    intro le' hc ho
    refine hQ' le' hc fun z hz => ?_
    have e' : ∀ y ∈ hdTemps [a, b, c, d], z ≠ y := fun y hy h => hz (h ▸ hy)
    rw [ho z (e' _ (by simp)) (e' _ (by simp)) (e' _ (by simp)) (e' _ (by simp)) (e' _ (by simp))
      (e' _ (by simp)) (e' _ (by simp)) (e' _ (by simp)) (e' _ (by simp)), e (e' _ (by simp))]

end NautyVerified.Proofs.Refine
