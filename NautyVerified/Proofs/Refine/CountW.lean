import NautyVerified.Proofs.Refine.CountN

/-!
# The neighbour counts over the splitter's word window

The optimized `refine` (track 1, `experiments/optimization/c_source.py`, candidate
`window`) intersects each row only with the words `[wlo, wlo + wn)` of the
splitter set, the span of its nonzero words. `wp_cntHeadW`:
`set1 = workset + wlo; set2 = GRAPHROW(g, lab[i], m) + wlo; cnt = 0;` and the
word loop over `wn` words leave `cnt` holding the same neighbour count as the
stock loop over all `m` words (`wp_cntHead`), because the words outside the
window are zero (`pops_window`).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs
open NautyVerified.Proofs.Init (BytecountTable)
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Graph (GraphAt)
open Hex.GraphIso.Nauty

variable {xi : ExternalCalls}

/-! ## Counting over a window -/

theorem popCount_and_zero {x y : Lib.Integers.int64} (h : bv64 x = 0) :
    popCount (bv64 (Int64.and x y)).toNat = 0 := by
  rw [bv64_and, h]
  show popCount ((0#64) &&& _).toNat = 0
  rw [BitVec.zero_and, BitVec.toNat_zero]
  exact Hex.GraphIso.Nauty.popCount_zero

theorem pops_add (a b : Nat → Lib.Integers.int64) (lo : Nat) :
    ∀ w, pops a b (lo + w) = pops a b lo + pops (fun j => a (lo + j)) (fun j => b (lo + j)) w
  | 0 => by simp [pops]
  | w + 1 => by
    rw [← Nat.add_assoc, pops_succ, pops_add a b lo w, pops_succ, Nat.add_assoc]

theorem pops_zero_below {a b : Nat → Lib.Integers.int64} :
    ∀ {lo : Nat}, (∀ j < lo, bv64 (a j) = 0) → pops a b lo = 0
  | 0, _ => by simp [pops]
  | lo + 1, h => by
    rw [pops_succ, pops_zero_below fun j hj => h j (by omega), popCount_and_zero (h lo (by omega))]

theorem pops_zero_above {a b : Nat → Lib.Integers.int64} {K : Nat}
    (h : ∀ j, K ≤ j → bv64 (a j) = 0) : ∀ d, pops a b (K + d) = pops a b K
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, pops_succ, pops_zero_above h d, popCount_and_zero (h _ (by omega)),
      Nat.add_zero]

/-- The common-bit count of the window `[lo, lo + w)` is that of the first `M`
words, when `a` is zero outside the window. -/
theorem pops_window {a b : Nat → Lib.Integers.int64} {lo w M : Nat} (hM : lo + w ≤ M)
    (hz : ∀ j < M, (j < lo ∨ lo + w ≤ j) → bv64 (a j) = 0) :
    pops (fun j => a (lo + j)) (fun j => b (lo + j)) w = pops a b M := by
  -- Only the words below `M` matter: compare with `a` cut off at `M`.
  let a' : Nat → Lib.Integers.int64 := fun j => if j < M then a j else Int64.repr .Z0
  have ha' : ∀ j < M, a' j = a j := fun j hj => by simp [a', hj]
  have hsame : ∀ {N : Nat}, N ≤ M → pops a' b N = pops a b N := by
    intro N hN
    simp only [pops]
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [ha' j (by simp at hj; omega)]
  have hz' : ∀ j, lo + w ≤ j → bv64 (a' j) = 0 := by
    intro j hj
    by_cases hjM : j < M
    · rw [ha' j hjM]; exact hz j hjM (.inr hj)
    · simp only [a', hjM, ite_false]; rfl
  symm
  calc pops a b M = pops a' b M := (hsame (Nat.le_refl M)).symm
    _ = pops a' b (lo + w + (M - (lo + w))) := by rw [Nat.add_sub_cancel' hM]
    _ = pops a' b (lo + w) := pops_zero_above hz' _
    _ = pops a' b lo + pops (fun j => a' (lo + j)) (fun j => b (lo + j)) w := pops_add _ _ _ _
    _ = pops (fun j => a (lo + j)) (fun j => b (lo + j)) w := by
        rw [pops_zero_below (fun j hj => by rw [ha' j (by omega)]; exact hz j (by omega) (.inl hj)),
          Nat.zero_add]
        simp only [pops]
        congr 1
        apply List.map_congr_left
        intro j hj
        simp at hj
        rw [ha' _ (by omega)]

/-! ## The window head -/

/-- `set1 = workset + wlo; set2 = GRAPHROW(g, lab[i], m) + wlo; cnt = 0;` then the
word loop over `wn` words with temporaries `a b c d`, then `rest`. -/
abbrev cntHeadW (a b c d : Common.AST.ident) (rest : statement) : statement :=
  .Ssequence (Set.sk (.Sset dense.id.set1 (winPtr (.Evar dense.id.«naugraph:workset» (tptr tulong)))))
    (.Ssequence
      (Set.sk (.Sset dense.id.set2
        (winPtr (.Ebinop .Oadd (.Ecast (Set.pv dense.id.g) (tptr tulong))
          (.Ebinop .Omul (tv dense.id.m) (.Ecast (ix dense.id.lab (tv dense.id.i)) tulong) tulong)
          (tptr tulong)))))
      (.Ssequence (Set.sk (.Sset dense.id.cnt (ci 0 tint)))
        (.Ssequence (popLoopG dense.id.wn a b c d) rest)))

/-- The pointer `p + lo` to the `lo`th word after `p`. -/
theorem ptrTo_window (base : Int) (lo : Nat) :
    ptrTo base 8 lo = ptrTo (base + csize .Mint64 * lo) 8 0 := by
  show Ptrofs.repr (zOfInt (base + 8 * lo)) = Ptrofs.repr (zOfInt (base + 8 * lo + 8 * (0 : Nat)))
  simp

theorem wp_cntHeadW {f : function} {Q : Post} {le : temp_env} {m : mem} {a b c d : Common.AST.ident}
    (hd : [dense.id.c1, a, b, c, d, dense.id.x, dense.id.set1, dense.id.set2, dense.id.cnt,
      dense.id.wn].Pairwise (· ≠ ·)) {rest : statement}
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
    (hbt : BytecountTable m)
    (hQ : ∀ le', PTree.get dense.id.cnt le' = some (.Vint (ir (ws.cardInter ctx.g[st.lab[i]!]! : Nat))) →
      (∀ z, z ≠ dense.id.c1 → z ≠ a → z ≠ b → z ≠ c → z ≠ d → z ≠ dense.id.x →
        z ≠ dense.id.set1 → z ≠ dense.id.set2 → z ≠ dense.id.cnt →
        PTree.get z le' = PTree.get z le) →
      Wp xi ge f rest Q empty_env le' m) :
    Wp xi ge f (cntHeadW a b c d rest) Q empty_env le m := by
  have hM := hok.Mlt
  have hnM := hok.nM
  have hn := hok.nlt
  have hlo31 : (lo : Int) < 2147483648 := by omega
  have n68 := pwNe hd 6 7 (by decide) (by simp)
  have n89 := pwNe hd 8 9 (by decide) (by simp)
  have n69 := pwNe hd 6 9 (by decide) (by simp)
  have n79 := pwNe hd 7 9 (by decide) (by simp)
  have n78 := pwNe hd 7 8 (by decide) (by simp)
  have n68' := pwNe hd 6 8 (by decide) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at n68 n89 n69 n79 n78 n68'
  have s1w : dense.id.set1 ≠ dense.id.wlo := by decide
  have s2w : dense.id.set2 ≠ dense.id.wlo := by decide
  have s1m : dense.id.set1 ≠ dense.id.m := by decide
  have s1g : dense.id.set1 ≠ dense.id.g := by decide
  have s1l : dense.id.set1 ≠ dense.id.lab := by decide
  have s1i : dense.id.set1 ≠ dense.id.i := by decide
  simp only [cntHeadW, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [Exec.evalExpr, Set.eval_gptr rfl find_naugraphWorkset hwp,
    show Exec.evalExpr ge empty_env le m (tv dense.id.wlo) = some (.Vint (ir lo)) from hlo]
  simp only [typeof, cop, add_ptrTo _ _ lo hlo31, Set.sizeof_tulong]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  let le1 := PTree.set dense.id.set1 (.Vptr L.bS (ptrTo (intOfZ (Ptrofs.unsigned Ptrofs.zero)) 8 lo)) le
  have hle := eval_at (ge := ge) (e := empty_env) (le := le1) (m := m) hlab (by omega)
    dense.id.lab (by rw [temps_gso _ _ s1l.symm]; exact ht.lab) (tv dense.id.i) i hin
    (by show PTree.get _ _ = _; rw [temps_gso _ _ s1i.symm]; exact hi) rfl
  have e3 : Exec.evalExpr ge empty_env le1 m
      (.Ecast (ix dense.id.lab (tv dense.id.i)) tulong) = some (.Vlong (lr (st.lab[i]! : Int))) := by
    rw [Exec.evalExpr, hle]
    simp only [ints, typeof, cop, cast_int_long_ir (a := (st.lab[i]! : Int)) ⟨by omega, by omega⟩]
  have einner : Exec.evalExpr ge empty_env le1 m
      (.Ebinop .Oadd (.Ecast (Set.pv dense.id.g) (tptr tulong))
        (.Ebinop .Omul (tv dense.id.m) (.Ecast (ix dense.id.lab (tv dense.id.i)) tulong) tulong)
        (tptr tulong)) =
      some (.Vptr L.bg (ptrTo (intOfZ (Ptrofs.unsigned L.gofs)) 8 (L.M * st.lab[i]!))) := by
    rw [Exec.evalExpr, show Exec.evalExpr ge empty_env le1 m (.Ecast (Set.pv dense.id.g) (tptr tulong)) =
      some (.Vptr L.bg L.gofs) by
        simp only [Exec.evalExpr]; rw [temps_gso _ _ s1g.symm, ht.g]; simp only [typeof, cop],
      Exec.evalExpr, show Exec.evalExpr ge empty_env le1 m (tv dense.id.m) = some (.Vint (ir L.M)) from by
        show PTree.get _ _ = _; rw [temps_gso _ _ s1m.symm]; exact ht.m, e3]
    simp only [typeof, cop, Graph.mul_lr (show L.M < 2147483648 by omega)]
    rw [show ((L.M : Int) * (st.lab[i]! : Int)) = ((L.M * st.lab[i]! : Nat) : Int) by push_cast; rfl,
      Graph.add_ptrTo_long]
  rw [Exec.evalExpr, einner, show Exec.evalExpr ge empty_env le1 m (tv dense.id.wlo) = some (.Vint (ir lo)) from by
      show PTree.get _ _ = _; rw [temps_gso _ _ s1w.symm]; exact hlo]
  simp only [typeof, cop]
  rw [add_ptrTo _ _ lo hlo31, Set.sizeof_tulong]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  wp_step
  have hrow := hg.row hli
  have hrowW := hrow.slice lo w hwin
  have hwsW := hwsA.slice lo w hwin
  refine wp_popLoopG hd (bA := L.bS) (baseA := 0 + csize .Mint64 * lo) (bB := L.bg)
    (baseB := intOfZ (Ptrofs.unsigned (ptrTo (intOfZ (Ptrofs.unsigned L.gofs)) 8 (L.M * st.lab[i]!)))
      + csize .Mint64 * lo)
    (wa := fun j => wsw (lo + j)) (wb := fun j => L.gw (L.M * st.lab[i]! + (lo + j)))
    hwsW hrowW ?_ ?_ ?_ (k := 0) (temps_gss _ _ _) (by show 0 + 64 * w < 2147483648; omega) hbt ?_
  · rw [← ptrTo_window]
    simp (disch := decide) only [temps_gso, temps_gss]
    rfl
  · rw [← ptrTo_window]
    simp (disch := decide) only [temps_gso, temps_gss]
  · simp (disch := decide) only [temps_gso, temps_gss]; exact hwn
  · intro le' hc ho
    apply hQ le'
    · rw [hc, Nat.zero_add, pops_window (b := fun j => L.gw (L.M * st.lab[i]! + j)) hwin hz, pops,
        cardInter_words hwsR (hg.rep _ hli)]
    · intro z h0 h1 h2 h3 h4 h5 h6 h7 h8
      rw [ho z h0 h1 h2 h3 h4 h5 h6 h7 h8, temps_gso _ _ h8, temps_gso _ _ h7, temps_gso _ _ h6]

end NautyVerified.Proofs.Refine
