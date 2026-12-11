import Refine1Count
import NautyVerified.Proofs.Refine.Pop

namespace NautyVerified.Optimization.Candidate

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Spec NautyVerified.Proofs
open NautyVerified.Proofs.Set (sk pv)
open NautyVerified.Proofs.Refine
open NautyVerified.Proofs.Set (longs)
open Hex.GraphIso.Nauty (popCount)

variable {xi : ExternalCalls}

private abbrev ge := globalenv dense.locals

/-- `for (c1 = m; --c1 >= 0;) if ((x = *set1++ & *set2++) != 0) cnt += nv_popcount(x);`
with SimplExpr's temporaries `a b c d r`. -/
abbrev popLoop (a b c d r : Common.AST.ident) : statement :=
  .Ssequence (sk (.Sset dense.id.«c1» (tv dense.id.«m»)))
    (.Sloop
      (.Ssequence
        (.Ssequence
          (.Ssequence (sk (.Sset a (.Ecast (.Ebinop .Osub (tv dense.id.«c1») (ci 1 tint) tint) tint)))
            (.Sset dense.id.«c1» (tv a)))
          (.Sifthenelse (.Ebinop .Oge (tv a) (ci 0 tint) tint) .Sskip .Sbreak))
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset b (pv dense.id.«set1»)))
                    (.Sset dense.id.«set1» (.Ebinop .Oadd (pv b) (ci 1 tint) (tptr tulong))))
                  (.Sset c (pv dense.id.«set2»)))
                (.Sset dense.id.«set2» (.Ebinop .Oadd (pv c) (ci 1 tint) (tptr tulong))))
              (.Sset d (.Ecast (.Ebinop .Oand (.Ederef (pv b) tulong) (.Ederef (pv c) tulong) tulong)
                tulong)))
            (.Sset dense.id.«x» (.Etempvar d tulong)))
          (.Sifthenelse (.Ebinop .One (.Etempvar d tulong) (ci 0 tint) tint)
            (.Ssequence
              (sk (.Scall (some r) (.Evar dense.id.«naugraph:nv_popcount» (tfun [tulong] tint))
                [.Etempvar dense.id.x tulong]))
              (.Sset dense.id.cnt (.Ebinop .Oadd (tv dense.id.cnt) (tv r) tint))) .Sskip)))
      .Sskip)

private def loopPath : List Bool :=
  [true, true, true, true, true, true, true, false, false, true, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true]

private def firstLoop : Option statement :=
  statementAt (loopPath ++ [false]) dense.fn.refine.fn_body

private def subsequentLoop : Option statement :=
  statementAt (loopPath ++ [true, true, true, false, false, true, true, true, true, false]) dense.fn.refine.fn_body

private def loopShape (body : Option statement) : statement :=
  let loopBody := body.bind (statementAt [true, false])
  let intersection := loopBody.bind (statementAt [true, false])
  popLoop (setDestination loopBody [false, false, false, true])
    (setDestination intersection [false, false, false, false, false, true])
    (setDestination intersection [false, false, false, true])
    (setDestination intersection [false, true])
    (callDestination loopBody [true, true, false, false, true])

private def loopTempsDistinct (body : Option statement) : Prop :=
  let loopBody := body.bind (statementAt [true, false])
  let intersection := loopBody.bind (statementAt [true, false])
  [dense.id.c1, setDestination loopBody [false, false, false, true],
    setDestination intersection [false, false, false, false, false, true],
    setDestination intersection [false, false, false, true],
    setDestination intersection [false, true], dense.id.x, dense.id.set1, dense.id.set2,
    dense.id.cnt, dense.id.m, callDestination loopBody [true, true, false, false, true]].Pairwise (· ≠ ·)

theorem firstLoop_temps_distinct : loopTempsDistinct firstLoop := by
  unfold loopTempsDistinct
  decide +kernel

theorem subsequentLoop_temps_distinct : loopTempsDistinct subsequentLoop := by
  unfold loopTempsDistinct
  decide +kernel

kernel_rfl firstLoop_eq : firstLoop = some (loopShape firstLoop)

kernel_rfl subsequentLoop_eq : subsequentLoop = some (loopShape subsequentLoop)

/-- `for (c1 = m; --c1 >= 0;) if ((x = *set1++ & *set2++) != 0) cnt += nv_popcount(x);` -/
theorem wp_popLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {a b c d r : Common.AST.ident}
    (hd : [dense.id.c1, a, b, c, d, dense.id.x, dense.id.set1, dense.id.set2, dense.id.cnt,
      dense.id.m, r].Pairwise (· ≠ ·))
    {bA bB : block} {baseA baseB : Int} {wa wb : Nat → Lib.Integers.int64} {M k : Nat}
    (ha : ArrayAt m .Mint64 bA baseA (longs wa) M) (hb : ArrayAt m .Mint64 bB baseB (longs wb) M)
    (hs1 : PTree.get dense.id.set1 le = some (.Vptr bA (ptrTo baseA 8 0)))
    (hs2 : PTree.get dense.id.set2 le = some (.Vptr bB (ptrTo baseB 8 0)))
    (hm : PTree.get dense.id.m le = some (.Vint (ir M)))
    (hc : PTree.get dense.id.cnt le = some (.Vint (ir k)))
    (hk : k + 64 * M < 2147483648)
    (hQ : ∀ le', PTree.get dense.id.cnt le' = some (.Vint (ir (k + pops wa wb M : Nat))) →
      (∀ z, z ≠ dense.id.c1 → z ≠ a → z ≠ b → z ≠ c → z ≠ d → z ≠ dense.id.x →
        z ≠ dense.id.set1 → z ≠ dense.id.set2 → z ≠ dense.id.cnt → z ≠ r →
        PTree.get z le' = PTree.get z le) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (popLoop a b c d r) Q empty_env le m := by
  have n01 := pwNe hd 0 1 (by decide) (by simp)
  have n02 := pwNe hd 0 2 (by decide) (by simp)
  have n03 := pwNe hd 0 3 (by decide) (by simp)
  have n04 := pwNe hd 0 4 (by decide) (by simp)
  have n05 := pwNe hd 0 5 (by decide) (by simp)
  have n06 := pwNe hd 0 6 (by decide) (by simp)
  have n07 := pwNe hd 0 7 (by decide) (by simp)
  have n08 := pwNe hd 0 8 (by decide) (by simp)
  have n12 := pwNe hd 1 2 (by decide) (by simp)
  have n13 := pwNe hd 1 3 (by decide) (by simp)
  have n14 := pwNe hd 1 4 (by decide) (by simp)
  have n15 := pwNe hd 1 5 (by decide) (by simp)
  have n16 := pwNe hd 1 6 (by decide) (by simp)
  have n17 := pwNe hd 1 7 (by decide) (by simp)
  have n18 := pwNe hd 1 8 (by decide) (by simp)
  have n23 := pwNe hd 2 3 (by decide) (by simp)
  have n24 := pwNe hd 2 4 (by decide) (by simp)
  have n25 := pwNe hd 2 5 (by decide) (by simp)
  have n26 := pwNe hd 2 6 (by decide) (by simp)
  have n27 := pwNe hd 2 7 (by decide) (by simp)
  have n28 := pwNe hd 2 8 (by decide) (by simp)
  have n34 := pwNe hd 3 4 (by decide) (by simp)
  have n35 := pwNe hd 3 5 (by decide) (by simp)
  have n36 := pwNe hd 3 6 (by decide) (by simp)
  have n37 := pwNe hd 3 7 (by decide) (by simp)
  have n38 := pwNe hd 3 8 (by decide) (by simp)
  have n45 := pwNe hd 4 5 (by decide) (by simp)
  have n46 := pwNe hd 4 6 (by decide) (by simp)
  have n47 := pwNe hd 4 7 (by decide) (by simp)
  have n48 := pwNe hd 4 8 (by decide) (by simp)
  have n09 := pwNe hd 0 9 (by decide) (by simp)
  have n19 := pwNe hd 1 9 (by decide) (by simp)
  have n29 := pwNe hd 2 9 (by decide) (by simp)
  have n39 := pwNe hd 3 9 (by decide) (by simp)
  have n49 := pwNe hd 4 9 (by decide) (by simp)
  have n0r := pwNe hd 0 10 (by decide) (by simp)
  have n6r := pwNe hd 6 10 (by decide) (by simp)
  have n7r := pwNe hd 7 10 (by decide) (by simp)
  have n8r := pwNe hd 8 10 (by decide) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at *
  have hM : M < 33554432 := by omega
  let Oth := fun le' : temp_env => ∀ z, z ≠ dense.id.c1 → z ≠ a → z ≠ b → z ≠ c → z ≠ d →
    z ≠ dense.id.x → z ≠ dense.id.set1 → z ≠ dense.id.set2 → z ≠ dense.id.cnt → z ≠ r →
    PTree.get z le' = PTree.get z le
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ j, j ≤ M ∧ v = M - j ∧
      PTree.get dense.id.c1 le' = some (.Vint (ir ((M - j : Nat) : Int))) ∧
      PTree.get dense.id.set1 le' = some (.Vptr bA (ptrTo baseA 8 j)) ∧
      PTree.get dense.id.set2 le' = some (.Vptr bB (ptrTo baseB 8 j)) ∧
      PTree.get dense.id.cnt le' = some (.Vint (ir ((k + pops wa wb j : Nat) : Int))) ∧ Oth le'
  simp only [popLoop, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hm, E0_append]
  refine wp_loop (I := I) (J := fun v t e' le' m' => ∃ v', v' < v ∧ I v' t e' le' m') ?_ ?_
    (n := M) ⟨rfl, rfl, rfl, 0, Nat.zero_le _, by simp, by simp,
      by rw [temps_gso _ _ (Ne.symm n06)]; exact hs1,
      by rw [temps_gso _ _ (Ne.symm n07)]; exact hs2,
      by rw [temps_gso _ _ (Ne.symm n08)]; simpa [pops] using hc,
      fun z h0 _ _ _ _ _ _ _ _ _ => temps_gso _ _ h0⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj, rfl, hc1, hp1, hp2, hcn, ho⟩
    have hpj := pops_le wa wb j
    wp_step; wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hc1, typeof, cop, ir_sub]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gso _ _ (Ne.symm n01), temps_gss, typeof, cop]
    rw [ir_lt (a := ((M - j : Nat) : Int) - 1) (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
    by_cases hjM : j = M
    · subst hjM
      rw [ite_eq_right (by simp)]
      apply wp_break
      apply hQ
      · rw [temps_gso _ _ (Ne.symm n08), temps_gso _ _ (Ne.symm n18)]
        simpa using hcn
      · intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hr
        rw [temps_gso _ _ h0, temps_gso _ _ h1]
        exact ho z h0 h1 h2 h3 h4 h5 h6 h7 h8 hr
    · rw [ite_eq_left (by simp; omega)]
      apply wp_skip
      have hjM' : j < M := by omega
      have hl1 := load_ptr8 ha hjM'
      have hl2 := load_ptr8 hb hjM'
      wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
      apply wp_set_eval
      simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [Exec.evalExpr,
        temps_gso, hp1]
      apply wp_set_eval
      simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [Exec.evalExpr, temps_gss,
        typeof, cop, add_ptr8]
      apply wp_set_eval
      simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [Exec.evalExpr,
        temps_gso, hp2]
      apply wp_set_eval
      simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [Exec.evalExpr, temps_gss,
        typeof, cop, add_ptr8]
      apply wp_set_eval
      simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [Exec.evalExpr, temps_gss,
        temps_gso, typeof, cop, Exec.derefLoc, Cfrontend.Ctypes.access_mode, hl1, hl2]
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss]
      apply wp_if_eval
      simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [Exec.evalExpr,
        temps_gss, temps_gso, typeof, cop,
        cast_int_long_ir (a := 0) ⟨by decide, by decide⟩, bv64_eq]
      have hnext : ∀ le2 : temp_env,
          PTree.get dense.id.c1 le2 = some (.Vint (ir ((M - (j + 1) : Nat) : Int))) →
          PTree.get dense.id.set1 le2 = some (.Vptr bA (ptrTo baseA 8 (j + 1))) →
          PTree.get dense.id.set2 le2 = some (.Vptr bB (ptrTo baseB 8 (j + 1))) →
          PTree.get dense.id.cnt le2 = some (.Vint (ir ((k + pops wa wb (j + 1) : Nat) : Int))) →
          Oth le2 → ∃ v', v' < M - j ∧ I v' E0 empty_env le2 m' := fun le2 h1 h2 h3 h4 h5 =>
        ⟨M - (j + 1), by omega, rfl, rfl, rfl, j + 1, by omega, rfl, h1, h2, h3, h4, h5⟩
      have hc1' : ((M - j : Nat) : Int) - 1 = ((M - (j + 1) : Nat) : Int) := by omega
      by_cases hz : bv64 (Int64.and (wa j) (wb j)) = bv64 (lr 0)
      · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
        apply wp_skip
        simp only [E0_append]
        apply hnext
        · simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [temps_gso, temps_gss, hc1']
        · simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [temps_gso, temps_gss]
        · simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [temps_gso, temps_gss]
        · simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [temps_gso]
          have h0 : popCount (bv64 (lr 0)).toNat = 0 := by
            rw [show (bv64 (lr 0)).toNat = 0 from rfl, Hex.GraphIso.Nauty.popCount_zero]
          rw [pops_succ, hz, h0, Nat.add_zero]
          exact hcn
        · intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hr
          simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [temps_gso]
          exact ho z h0 h1 h2 h3 h4 h5 h6 h7 h8 hr
      · simp only [hz, decide_false, Bool.not_false, ite_true]
        apply wp_seq
        apply wp_seq
        apply wp_skip
        apply wp_nv_popcount (x := Int64.and (wa j) (wb j)) rfl rfl
        · exact temps_gss _ _ _
        dsimp only [set_opttemp, seqPost, Post.after]
        apply wp_set_eval
        simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [Exec.evalExpr,
          temps_gss, temps_gso, hcn, typeof, cop, ir_add]
        simp only [E0_append]
        apply hnext
        · simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [temps_gso, temps_gss, hc1']
        · simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [temps_gso, temps_gss]
        · simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [temps_gso, temps_gss]
        · rw [temps_gss, pops_succ]; push_cast; rw [Int.add_assoc]
        · intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hr
          simp (disch := first | assumption | exact Ne.symm ‹_› | decide) only [temps_gso]
          exact ho z h0 h1 h2 h3 h4 h5 h6 h7 h8 hr
  · rintro v t e' le' m' hJ
    apply wp_skip
    simpa using hJ

end NautyVerified.Optimization.Candidate
