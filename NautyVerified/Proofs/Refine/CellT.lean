import NautyVerified.Proofs.Refine.CellN

/-!
# One cell of the optimized `refine`'s nontrivial pass: the bucket tally

The optimized `refine` keeps only `bmin` and `bmax` while it counts a cell's
members (`countRestTG`, `wp_countRestT`), and fills `bucket` only for a cell
that splits: `for (i = bmin; i <= bmax; ++i) bucket[i] = 0;` (`wp_zeroLoop`)
then `for (i = cell1; i <= cell2; ++i) ++bucket[count[i]];` (`wp_tallyLoop`).
That leaves `bucket[v]` the multiplicity of `v` on `[bmin, bmax]`, as the
window scan (`wp_splitRest`) expects. A cell that does not split leaves
`bucket` as it was.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Spec.Ntc
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc
open Hex.GraphIso.Nauty

variable {xi : ExternalCalls}

/-- `for (i = A; i <= B; ++i) bucket[i] = 0;`, from `i = A`. -/
theorem wp_zeroLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {bB : block}
    {bv0 : Nat → val} {cap A B : Nat}
    (hi : PTree.get dense.id.i le = some (.Vint (ir (A : Nat))))
    (hb : PTree.get dense.id.bmax le = some (.Vint (ir (B : Nat))))
    (harr : ArrayAt m .Mint32 bB 0 bv0 cap)
    (hp : Mem.load .Mint64 m Block.naugraphBucket (zOfInt 0) = some (.Vptr bB Ptrofs.zero))
    (hbg : Block.naugraphBucket ≠ bB) (hAB : A ≤ B) (hB : B < cap) (hcap : cap < 2147483648)
    (hQ : ∀ le' m',
      ArrayAt m' .Mint32 bB 0 (fun v => if A ≤ v ∧ v ≤ B then .Vint (ir 0) else bv0 v) cap →
      Unch m m' (· = bB) → Alloc.KeepA m m' →
      (∀ z, z ≠ dense.id.i → PTree.get z le' = PTree.get z le) →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f zeroLoop Q empty_env le m := by
  let N := B + 1 - A
  let I := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ k, k ≤ N ∧ v = N - k ∧
      PTree.get dense.id.i le' = some (.Vint (ir (A + k : Nat))) ∧
      ArrayAt m' .Mint32 bB 0 (fun v => if A ≤ v ∧ v < A + k then .Vint (ir 0) else bv0 v) cap ∧
      Unch m m' (· = bB) ∧ Alloc.KeepA m m' ∧
      (∀ z, z ≠ dense.id.i → PTree.get z le' = PTree.get z le)
  let J := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ k, k < N ∧ v = N - k ∧
      PTree.get dense.id.i le' = some (.Vint (ir (A + k : Nat))) ∧
      ArrayAt m' .Mint32 bB 0 (fun v => if A ≤ v ∧ v < A + (k + 1) then .Vint (ir 0) else bv0 v)
        cap ∧
      Unch m m' (· = bB) ∧ Alloc.KeepA m m' ∧
      (∀ z, z ≠ dense.id.i → PTree.get z le' = PTree.get z le)
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := N) ⟨rfl, rfl, 0, Nat.zero_le _, rfl,
    by simpa using hi, harr.congr fun v _ => (ite_eq_right (by omega)).symm, Unch.refl _ _,
    Alloc.KeepA.refl _, fun _ _ => rfl⟩
  · rintro v tr e' le' m' ⟨rfl, rfl, k, hk, rfl, hik, harr', hu, hkA, ho⟩
    have hb' : PTree.get dense.id.bmax le' = some (.Vint (ir (B : Nat))) := by
      rw [ho _ (by decide)]; exact hb
    have hp' : Mem.load .Mint64 m' Block.naugraphBucket (zOfInt 0) =
        some (.Vptr bB Ptrofs.zero) := by rw [hu.load _ _ _ hbg]; exact hp
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hik, hb', typeof, cop]
    rw [ir_lt (a := ((B : Nat) : Int)) (b := ((A + k : Nat) : Int)) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩]
    by_cases hkN : k = N
    · rw [ite_eq_right (by simp; omega)]
      apply wp_break
      subst hkN
      exact hQ le' m' (harr'.congr fun v _ => by
        by_cases h : A ≤ v ∧ v ≤ B
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]) hu hkA ho
    · rw [ite_eq_left (by simp; omega)]
      apply wp_skip
      wp_step; wp_step
      refine wp_gstore rfl find_naugraphBucket hp' harr' hcap (tv dense.id.i) (A + k) (by omega)
        hik rfl (ci 0 tint) 0 rfl rfl ?_
      intro m2 harr2 hu2 hk2
      refine ⟨by simp, rfl, k, by omega, rfl, hik, harr2.congr fun v _ => ?_, hu.trans hu2,
        hkA.trans (Alloc.KeepA.of_keep hu2 hk2), ho⟩
      simp only [upd]
      by_cases hv : v = A + k
      · rw [ite_eq_left hv, ite_eq_left (by omega)]
      · rw [ite_eq_right hv]
        by_cases h : A ≤ v ∧ v < A + k
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
  · rintro v tr e' le' m' ⟨rfl, rfl, k, hk, rfl, hik, harr', hu, hkA, ho⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hik, typeof, cop, ir_add]
    refine ⟨N - (k + 1), by omega, by simp, rfl, k + 1, by omega, rfl, ?_, harr', hu, hkA,
      fun z h => by rw [temps_gso _ _ h, ho z h]⟩
    rw [temps_gss]; push_cast; rw [Int.add_assoc]

/-- The bucket after the tally of the first `o` members, on `[A, B]`. -/
def tallyVals (cs : List Nat) (A B o : Nat) (bv0 : Nat → val) (v : Nat) : val :=
  if A ≤ v ∧ v ≤ B then .Vint (ir ((cs.take o).countP (· == v) : Nat)) else bv0 v

theorem tallyVals_succ {cs : List Nat} {A B o : Nat} (bv0 : Nat → val) (ho : o < cs.length)
    (hA : A ≤ cs[o]!) (hB : cs[o]! ≤ B) (v : Nat) :
    upd (tallyVals cs A B o bv0) cs[o]!
      (.Vint (ir (((cs.take o).countP (· == cs[o]!) : Nat) + 1))) v =
      tallyVals cs A B (o + 1) bv0 v := by
  unfold tallyVals upd
  rw [take_succ_get ho, List.countP_append]
  by_cases hv : v = cs[o]!
  · subst hv
    rw [ite_eq_left rfl, ite_eq_left ⟨hA, hB⟩]
    simp
  · rw [ite_eq_right hv]
    dsimp only
    by_cases h : A ≤ v ∧ v ≤ B
    · rw [ite_eq_left h, ite_eq_left h]
      have : (cs[o]! == v) = false := by simpa using Ne.symm hv
      simp only [List.countP_cons, List.countP_nil, this, Bool.false_eq_true, if_false,
        Nat.add_zero]
    · rw [ite_eq_right h, ite_eq_right h]

/-- `for (i = cell1; i <= cell2; ++i) ++bucket[count[i]];`, from `i = cell1`. -/
theorem wp_tallyLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {n : Nat} {L : Loc}
    {cs : List Nat} {cell1 cell2 A B : Nat} {cv0 bv0 : Nat → val}
    (hok : Ok n L) (hcapB : L.capB < 2147483648)
    (hlen : cs.length = cell2 + 1 - cell1) (h12 : cell1 < cell2) (h2n : cell2 < n)
    (hAc : ∀ c ∈ cs, A ≤ c ∧ c ≤ B) (hBn : B ≤ n)
    (hi : PTree.get dense.id.i le = some (.Vint (ir cell1)))
    (hcl2 : PTree.get dense.id.cell2 le = some (.Vint (ir cell2)))
    (hcount : PTree.get dense.id.count le = some (.Vptr L.bc L.cofs))
    (hcnt : ArrayAt m .Mint32 L.bc L.cb (cntVals cs cell1 (cell2 - cell1) cv0) n)
    (hbkt : ArrayAt m .Mint32 L.bB 0 (tallyVals cs A B 0 bv0) L.capB)
    (hbkp : Mem.load .Mint64 m Block.naugraphBucket (zOfInt 0) = some (.Vptr L.bB Ptrofs.zero))
    (hQ : ∀ le' m',
      ArrayAt m' .Mint32 L.bB 0 (tallyVals cs A B cs.length bv0) L.capB →
      Unch m m' (· = L.bB) → Alloc.KeepA m m' →
      (∀ z, z ≠ dense.id.i → PTree.get z le' = PTree.get z le) →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f tallyLoop Q empty_env le m := by
  have d := hok.wd
  have hnl := hok.nlt
  have hcB := hok.capB
  generalize hlen' : cs.length = len at *
  have hmem : ∀ q, q < len → cs[q]! ∈ cs := fun q hq => by
    rw [getElem!_pos cs q (by omega)]; exact List.getElem_mem _
  let I := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ o, o ≤ len ∧ v = len - o ∧
      PTree.get dense.id.i le' = some (.Vint (ir (cell1 + o : Nat))) ∧
      ArrayAt m' .Mint32 L.bB 0 (tallyVals cs A B o bv0) L.capB ∧
      Unch m m' (· = L.bB) ∧ Alloc.KeepA m m' ∧
      (∀ z, z ≠ dense.id.i → PTree.get z le' = PTree.get z le)
  let J := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ o, o < len ∧ v = len - o ∧
      PTree.get dense.id.i le' = some (.Vint (ir (cell1 + o : Nat))) ∧
      ArrayAt m' .Mint32 L.bB 0 (tallyVals cs A B (o + 1) bv0) L.capB ∧
      Unch m m' (· = L.bB) ∧ Alloc.KeepA m m' ∧
      (∀ z, z ≠ dense.id.i → PTree.get z le' = PTree.get z le)
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := len) ⟨rfl, rfl, 0, Nat.zero_le _, rfl,
    by simpa using hi, hbkt, Unch.refl _ _, Alloc.KeepA.refl _, fun _ _ => rfl⟩
  · rintro v tr e' le' m' ⟨rfl, rfl, o, ho, rfl, hio, hbk, hu, hkA, hoth⟩
    have hcl2' : PTree.get dense.id.cell2 le' = some (.Vint (ir cell2)) := by
      rw [hoth _ (by nscr)]; exact hcl2
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hio, hcl2', typeof, cop]
    rw [ir_lt (a := (cell2 : Int)) (b := ((cell1 + o : Nat) : Int)) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩]
    by_cases hoL : o = len
    · rw [ite_eq_right (by simp; omega)]
      apply wp_break
      subst hoL
      exact hQ le' m' hbk hu hkA hoth
    · rw [ite_eq_left (by simp; omega)]
      apply wp_skip
      have hol : o < len := by omega
      have hcm := hAc _ (hmem o hol)
      have hcount' : PTree.get dense.id.count le' = some (.Vptr L.bc L.cofs) := by
        rw [hoth _ (by nscr)]; exact hcount
      have hcnt' := hcnt.unch hu d.bc_bB
      have hbkp' : Mem.load .Mint64 m' Block.naugraphBucket (zOfInt 0) =
          some (.Vptr L.bB Ptrofs.zero) := by rw [hu.load _ _ _ (Ne.symm d.bB_g4)]; exact hbkp
      have hcread : Exec.evalExpr ge empty_env le' m' (ix dense.id.count (tv dense.id.i)) =
          some (.Vint (ir (cs[o]! : Nat))) := by
        rw [eval_atV hcnt' (by omega) dense.id.count hcount' (tv dense.id.i) (cell1 + o) (by omega)
          hio rfl]
        simp only [cntVals]
        rw [ite_eq_left (by omega), show cell1 + o - cell1 = o by omega]
      have hbread := eval_gat (e := empty_env) (le := le') rfl find_naugraphBucket hbkp' hbk hcapB
        (ix dense.id.count (tv dense.id.i)) cs[o]! (by omega) hcread rfl
      simp only [tallyVals] at hbread
      rw [ite_eq_left ⟨hcm.1, hcm.2⟩] at hbread
      wp_step; wp_step
      refine wp_gstore rfl find_naugraphBucket hbkp' hbk hcapB (ix dense.id.count (tv dense.id.i))
        cs[o]! (by omega) hcread rfl _ (((cs.take o).countP (· == cs[o]!) : Nat) + 1)
        (eval_add_ii (y := 1) hbread rfl rfl rfl) rfl ?_
      intro m1 hbk1 hu1 hk1
      refine ⟨by simp, rfl, o, hol, rfl, hio,
        hbk1.congr fun v _ => tallyVals_succ bv0 (by omega) hcm.1 hcm.2 v,
        hu.trans hu1, hkA.trans (Alloc.KeepA.of_keep hu1 hk1), hoth⟩
  · rintro v tr e' le' m' ⟨rfl, rfl, o, ho, rfl, hio, hbk, hu, hkA, hoth⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hio, typeof, cop, ir_add]
    refine ⟨len - (o + 1), by omega, by simp, rfl, o + 1, by omega, rfl, ?_, hbk, hu, hkA,
      fun z h => by rw [temps_gso _ _ h, hoth z h]⟩
    rw [temps_gss]; push_cast; rw [Int.add_assoc]

end NautyVerified.Proofs.Refine
