import NautyVerified.Proofs.Alloc.KeepV
import NautyVerified.Proofs.Refine.Frame
import NautyVerified.Proofs.Alloc.Global
import NautyVerified.Logic.For
import NautyVerified.Proofs.Refine.Arr

/-!
# `refine` zeroes its work arrays

`wp_zeroThen`: `for (i = 0; i < n; ++i) { count[i] = 0; workperm[i] = 0;
bucket[i] = 0; bucket[n+2+i] = 0; } bucket[n] = 0; bucket[n+1] = 0;` leaves `count`,
`workperm` and all `2n + 2` entries of `bucket` (its upper half is `posp`) holding zeros,
changing only their blocks and `i`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc

variable {xi : ExternalCalls}

set_option linter.unusedSimpArgs false

theorem zeroLoop_eq : zeroLoop =
    forLoop dense.id.i dense.id.n
      (.Ssequence (Set.sk (.Sassign (ix dense.id.count (tv dense.id.i)) (ci 0 tint)))
        (.Ssequence (Set.sk (.Sassign (gix dense.id.«naugraph:workperm» (tv dense.id.i)) (ci 0 tint)))
          (.Ssequence (Set.sk (.Sassign (gix dense.id.«naugraph:bucket» (tv dense.id.i)) (ci 0 tint)))
            (Set.sk (.Sassign (gix dense.id.«naugraph:bucket»
              (.Ebinop .Oadd (.Ebinop .Oadd (tv dense.id.n) (ci 2 tint) tint) (tv dense.id.i) tint))
              (ci 0 tint)))))) := rfl

/-- The zeroing of `count` (at `bc`), `workperm` (at `bW`, through its pointer
cell) and `bucket` (at `bB`), then `rest`. -/
theorem wp_zeroThen {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement}
    {n : Nat} {bc bW bB : block} {cofs : ptrofs} {vc vw vb : Nat → val}
    (hnl : 2 * n + 2 < 2147483648)
    (hcp : PTree.get dense.id.count le = some (.Vptr bc cofs))
    (hn : PTree.get dense.id.n le = some (.Vint (ir n)))
    (hc : ArrayAt m .Mint32 bc (intOfZ (Ptrofs.unsigned cofs)) vc n)
    (hW : ArrayAt m .Mint32 bW 0 vw n)
    (hWp : Mem.load .Mint64 m Block.naugraphWorkperm (zOfInt 0) = some (.Vptr bW Ptrofs.zero))
    (hB : ArrayAt m .Mint32 bB 0 vb (2 * n + 2))
    (hBp : Mem.load .Mint64 m Block.naugraphBucket (zOfInt 0) = some (.Vptr bB Ptrofs.zero))
    (dcW : bc ≠ bW) (dcB : bc ≠ bB) (dWB : bW ≠ bB)
    (dPc : Block.naugraphWorkperm ≠ bc) (dPW : Block.naugraphWorkperm ≠ bW)
    (dPB : Block.naugraphWorkperm ≠ bB)
    (dKc : Block.naugraphBucket ≠ bc) (dKW : Block.naugraphBucket ≠ bW)
    (dKB : Block.naugraphBucket ≠ bB)
    (hQ : ∀ le' m', (∀ x, x ≠ dense.id.i → PTree.get x le' = PTree.get x le) →
      ArrayAt m' .Mint32 bc (intOfZ (Ptrofs.unsigned cofs)) (fun _ => .Vint (ir 0)) n →
      ArrayAt m' .Mint32 bW 0 (fun _ => .Vint (ir 0)) n →
      ArrayAt m' .Mint32 bB 0 (fun _ => .Vint (ir 0)) (2 * n + 2) →
      Unch m m' (fun z => z = bc ∨ z = bW ∨ z = bB) → Alloc.KeepA m m' →
      Wp xi ge f rest Q empty_env le' m') :
    Wp xi ge f (zeroThen rest) Q empty_env le m := by
  let S3 : block → Prop := fun z => z = bc ∨ z = bW ∨ z = bB
  let A (k : Nat) (le' : temp_env) (m' : mem) : Prop :=
    (∀ x, x ≠ dense.id.i → PTree.get x le' = PTree.get x le) ∧
    (∃ v, ArrayAt m' .Mint32 bc (intOfZ (Ptrofs.unsigned cofs)) v n ∧ ∀ j < k, v j = .Vint (ir 0)) ∧
    (∃ v, ArrayAt m' .Mint32 bW 0 v n ∧ ∀ j < k, v j = .Vint (ir 0)) ∧
    (∃ v, ArrayAt m' .Mint32 bB 0 v (2 * n + 2) ∧ ∀ j < k, v j = .Vint (ir 0) ∧ v (n + 2 + j) = .Vint (ir 0)) ∧
    Unch m m' S3 ∧ Alloc.KeepA m m'
  have nW : ¬ S3 Block.naugraphWorkperm := by rintro (h | h | h) <;> simp_all
  have nK : ¬ S3 Block.naugraphBucket := by rintro (h | h | h) <;> simp_all
  have hupd : ∀ {v : Nat → val} {k : Nat}, (∀ j < k, v j = .Vint (ir 0)) →
      ∀ j < k + 1, upd v k (.Vint (ir 0)) j = .Vint (ir 0) := by
    intro v k h j hj
    by_cases e : j = k
    · subst e; exact upd_same _ _ _
    · rw [upd_ne _ _ e]; exact h j (by omega)
  simp only [zeroThen]
  wp_step
  rw [zeroLoop_eq]
  refine wp_forLoop dense.id.i dense.id.n _ n (by omega)
    (fun k le' m' => k ≤ n ∧ PTree.get dense.id.i le' = some (.Vint (ir k)) ∧ A k le' m')
    (fun k le' m' => k < n ∧ PTree.get dense.id.i le' = some (.Vint (ir k)) ∧ A (k + 1) le' m')
    ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, ho, -⟩
    exact ⟨hk, hi, by rw [ho _ (by decide)]; exact hn⟩
  · refine ⟨Nat.zero_le _, temps_gss _ _ _, fun x hx => temps_gso _ _ hx,
      ⟨vc, hc, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨vw, hW, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨vb, hB, fun _ h => absurd h (Nat.not_lt_zero _)⟩, Unch.refl _ _, Alloc.KeepA.refl _⟩
  · rintro k le' m' hk ⟨-, hi, ho, ⟨c1, hc1, ec1⟩, ⟨w1, hw1, ew1⟩, ⟨b1, hb1, eb1⟩, hu1, hk1⟩
    have hcp' : PTree.get dense.id.count le' = some (.Vptr bc cofs) := by
      rw [ho _ (by decide)]; exact hcp
    have hik : Exec.evalExpr ge empty_env le' m' (tv dense.id.i) = some (.Vint (ir k)) := hi
    wp_step; wp_step; wp_step
    refine wp_storeV hc1 (by omega) dense.id.count hcp' (tv dense.id.i) k hk hi rfl (ci 0 tint) 0
      rfl rfl ?_
    intro m2 hc2 hu2 hk2
    wp_step; wp_step; wp_step
    have hWp2 : Mem.load .Mint64 m2 Block.naugraphWorkperm (zOfInt 0) =
        some (.Vptr bW Ptrofs.zero) := by
      rw [hu2.load _ _ _ dPc, hu1.load _ _ _ nW]; exact hWp
    refine wp_gstore rfl find_naugraphWorkperm hWp2 (hw1.unch hu2 (Ne.symm dcW)) (by omega)
      (tv dense.id.i) k hk hi rfl (ci 0 tint) 0 rfl rfl ?_
    intro m3 hw3 hu3 hk3
    wp_step; wp_step; wp_step
    have hBp3 : Mem.load .Mint64 m3 Block.naugraphBucket (zOfInt 0) =
        some (.Vptr bB Ptrofs.zero) := by
      rw [hu3.load _ _ _ dKW, hu2.load _ _ _ dKc, hu1.load _ _ _ nK]; exact hBp
    refine wp_gstore rfl find_naugraphBucket hBp3
      ((hb1.unch hu2 (Ne.symm dcB)).unch hu3 (Ne.symm dWB)) (by omega)
      (tv dense.id.i) k (by omega) hi rfl (ci 0 tint) 0 rfl rfl ?_
    intro m4 hb4 hu4 hk4
    wp_step; wp_step
    have hn4 : PTree.get dense.id.n le' = some (.Vint (ir n)) := by rw [ho _ (by decide)]; exact hn
    refine wp_gstore rfl find_naugraphBucket (by rw [hu4.load _ _ _ dKB]; exact hBp3) hb4 (by omega)
      (.Ebinop .Oadd (.Ebinop .Oadd (tv dense.id.n) (ci 2 tint) tint) (tv dense.id.i) tint) (n + 2 + k)
      (by omega) (by simp only [Exec.evalExpr, hn4, hi, typeof, cop, ir_add]; push_cast; rfl) rfl
      (ci 0 tint) 0 rfl rfl ?_
    intro m5 hb5 hu5 hk5
    refine ⟨rfl, hk, hi, ho, ⟨_, ((hc2.unch hu3 dcW).unch hu4 dcB).unch hu5 dcB, hupd ec1⟩,
      ⟨_, (hw3.unch hu4 dWB).unch hu5 dWB, hupd ew1⟩, ⟨_, hb5, fun j hj => ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · rw [upd_ne _ _ (show j ≠ n + 2 + k by omega)]
      by_cases e : j = k
      · subst e; exact upd_same _ _ _
      · rw [upd_ne _ _ e]; exact (eb1 j (by omega)).1
    · by_cases e : j = k
      · subst e; exact upd_same _ _ _
      · rw [upd_ne _ _ (show n + 2 + j ≠ n + 2 + k by omega), upd_ne _ _ (show n + 2 + j ≠ k by omega)]
        exact (eb1 j (by omega)).2
    · exact hu1.trans ((((hu2.mono fun _ h => .inl h).trans (hu3.mono fun _ h => .inr (.inl h))).trans
        (hu4.mono fun _ h => .inr (.inr h))).trans (hu5.mono fun _ h => .inr (.inr h)))
    · exact hk1.trans (((hk2.trans (Alloc.KeepA.of_keep hu3 hk3)).trans (Alloc.KeepA.of_keep hu4 hk4)).trans
        (Alloc.KeepA.of_keep hu5 hk5))
  · rintro k le' m' ⟨hkn, hi, ho, hc', hw', hb', hu', hk'⟩
    exact ⟨hi, hkn, temps_gss _ _ _, fun x hx => by
      rw [temps_gso _ _ hx, ho x hx], hc', hw', hb', hu', hk'⟩
  · rintro le' m' ⟨-, hi, ho, ⟨c1, hc1, ec1⟩, ⟨w1, hw1, ew1⟩, ⟨b1, hb1, eb1⟩, hu1, hk1⟩
    have hn' : PTree.get dense.id.n le' = some (.Vint (ir n)) := by rw [ho _ (by decide)]; exact hn
    have hBp1 : Mem.load .Mint64 m' Block.naugraphBucket (zOfInt 0) =
        some (.Vptr bB Ptrofs.zero) := by rw [hu1.load _ _ _ nK]; exact hBp
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step; wp_step
    refine wp_gstore rfl find_naugraphBucket hBp1 hb1 (by omega) (tv dense.id.n) n (by omega)
      hn' rfl (ci 0 tint) 0 rfl rfl ?_
    intro m2 hb2 hu2 hk2
    wp_step; wp_step; wp_step
    refine wp_gstore rfl find_naugraphBucket (by rw [hu2.load _ _ _ dKB]; exact hBp1) hb2 (by omega)
      (.Ebinop .Oadd (tv dense.id.n) (ci 1 tint) tint) (n + 1) (by omega)
      (by simp only [Exec.evalExpr, hn', typeof, cop, ir_add]; rfl) rfl (ci 0 tint) 0 rfl rfl ?_
    intro m3 hb3 hu3 hk3
    simp only [E0_append]
    refine hQ le' m3 ho ((hc1.unch hu2 dcB).unch hu3 dcB |>.congr fun j hj => ec1 j hj)
      ((hw1.unch hu2 dWB).unch hu3 dWB |>.congr fun j hj => ew1 j hj)
      (hb3.congr fun j hj => ?_)
      (hu1.trans ((hu2.mono fun _ h => .inr (.inr h)).trans (hu3.mono fun _ h => .inr (.inr h))))
      (hk1.trans ((Alloc.KeepA.of_keep hu2 hk2).trans (Alloc.KeepA.of_keep hu3 hk3)))
    simp only [upd]
    split
    · rfl
    · split
      · rfl
      · by_cases hjn : j < n
        · exact (eb1 j hjn).1
        · have := (eb1 (j - (n + 2)) (by omega)).2
          rwa [show n + 2 + (j - (n + 2)) = j by omega] at this

/-! ### Up to the capacities

`wp_zeroThenW`: the same loop, with `workperm` and `bucket` given up to capacities `cW ≥ n`
and `cB ≥ 2n + 2`: the entries past the zeroed ones keep their values. -/

/-- `workperm` after zeroing its first `k` entries. -/
def zeroW (k : Nat) (vw : Nat → val) (j : Nat) : val := if j < k then .Vint (ir 0) else vw j

/-- `bucket` after zeroing its entries `j` and `n + 2 + j` for `j < k`. -/
def zeroB (n k : Nat) (vb : Nat → val) (j : Nat) : val :=
  if j < k ∨ (n + 2 ≤ j ∧ j < n + 2 + k) then .Vint (ir 0) else vb j

theorem wp_zeroThenW {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement}
    {n cW cB : Nat} {bc bW bB : block} {cofs : ptrofs} {vc vw vb : Nat → val}
    (hnl : 2 * n + 2 < 2147483648) (hcW : n ≤ cW) (hcB : 2 * n + 2 ≤ cB)
    (hcWl : cW < 2147483648) (hcBl : cB < 2147483648)
    (hcp : PTree.get dense.id.count le = some (.Vptr bc cofs))
    (hn : PTree.get dense.id.n le = some (.Vint (ir n)))
    (hc : ArrayAt m .Mint32 bc (intOfZ (Ptrofs.unsigned cofs)) vc n)
    (hW : ArrayAt m .Mint32 bW 0 vw cW)
    (hWp : Mem.load .Mint64 m Block.naugraphWorkperm (zOfInt 0) = some (.Vptr bW Ptrofs.zero))
    (hB : ArrayAt m .Mint32 bB 0 vb cB)
    (hBp : Mem.load .Mint64 m Block.naugraphBucket (zOfInt 0) = some (.Vptr bB Ptrofs.zero))
    (dcW : bc ≠ bW) (dcB : bc ≠ bB) (dWB : bW ≠ bB)
    (dPc : Block.naugraphWorkperm ≠ bc) (dPW : Block.naugraphWorkperm ≠ bW)
    (dPB : Block.naugraphWorkperm ≠ bB)
    (dKc : Block.naugraphBucket ≠ bc) (dKW : Block.naugraphBucket ≠ bW)
    (dKB : Block.naugraphBucket ≠ bB)
    (hQ : ∀ le' m', (∀ x, x ≠ dense.id.i → PTree.get x le' = PTree.get x le) →
      ArrayAt m' .Mint32 bc (intOfZ (Ptrofs.unsigned cofs)) (fun _ => .Vint (ir 0)) n →
      ArrayAt m' .Mint32 bW 0 (zeroW n vw) cW →
      ArrayAt m' .Mint32 bB 0 (zeroW (2 * n + 2) vb) cB →
      Unch m m' (fun z => z = bc ∨ z = bW ∨ z = bB) → Alloc.KeepA m m' →
      Wp xi ge f rest Q empty_env le' m') :
    Wp xi ge f (zeroThen rest) Q empty_env le m := by
  let S3 : block → Prop := fun z => z = bc ∨ z = bW ∨ z = bB
  let A (k : Nat) (le' : temp_env) (m' : mem) : Prop :=
    (∀ x, x ≠ dense.id.i → PTree.get x le' = PTree.get x le) ∧
    (∃ v, ArrayAt m' .Mint32 bc (intOfZ (Ptrofs.unsigned cofs)) v n ∧ ∀ j < k, v j = .Vint (ir 0)) ∧
    ArrayAt m' .Mint32 bW 0 (zeroW k vw) cW ∧
    ArrayAt m' .Mint32 bB 0 (zeroB n k vb) cB ∧
    Unch m m' S3 ∧ Alloc.KeepA m m'
  have nW : ¬ S3 Block.naugraphWorkperm := by rintro (h | h | h) <;> simp_all
  have nK : ¬ S3 Block.naugraphBucket := by rintro (h | h | h) <;> simp_all
  have hupd : ∀ {v : Nat → val} {k : Nat}, (∀ j < k, v j = .Vint (ir 0)) →
      ∀ j < k + 1, upd v k (.Vint (ir 0)) j = .Vint (ir 0) := by
    intro v k h j hj
    by_cases e : j = k
    · subst e; exact upd_same _ _ _
    · rw [upd_ne _ _ e]; exact h j (by omega)
  simp only [zeroThen]
  wp_step
  rw [zeroLoop_eq]
  refine wp_forLoop dense.id.i dense.id.n _ n (by omega)
    (fun k le' m' => k ≤ n ∧ PTree.get dense.id.i le' = some (.Vint (ir k)) ∧ A k le' m')
    (fun k le' m' => k < n ∧ PTree.get dense.id.i le' = some (.Vint (ir k)) ∧ A (k + 1) le' m')
    ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, ho, -⟩
    exact ⟨hk, hi, by rw [ho _ (by decide)]; exact hn⟩
  · refine ⟨Nat.zero_le _, temps_gss _ _ _, fun x hx => temps_gso _ _ hx,
      ⟨vc, hc, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      hW.congr fun j _ => by simp [zeroW],
      hB.congr fun j _ => by simp only [zeroB]; rw [if_neg (by omega)],
      Unch.refl _ _, Alloc.KeepA.refl _⟩
  · rintro k le' m' hk ⟨-, hi, ho, ⟨c1, hc1, ec1⟩, hw1, hb1, hu1, hk1⟩
    have hcp' : PTree.get dense.id.count le' = some (.Vptr bc cofs) := by
      rw [ho _ (by decide)]; exact hcp
    wp_step; wp_step; wp_step
    refine wp_storeV hc1 (by omega) dense.id.count hcp' (tv dense.id.i) k hk hi rfl (ci 0 tint) 0
      rfl rfl ?_
    intro m2 hc2 hu2 hk2
    wp_step; wp_step; wp_step
    have hWp2 : Mem.load .Mint64 m2 Block.naugraphWorkperm (zOfInt 0) =
        some (.Vptr bW Ptrofs.zero) := by
      rw [hu2.load _ _ _ dPc, hu1.load _ _ _ nW]; exact hWp
    refine wp_gstore rfl find_naugraphWorkperm hWp2 (hw1.unch hu2 (Ne.symm dcW)) hcWl
      (tv dense.id.i) k (by omega) hi rfl (ci 0 tint) 0 rfl rfl ?_
    intro m3 hw3 hu3 hk3
    wp_step; wp_step; wp_step
    have hBp3 : Mem.load .Mint64 m3 Block.naugraphBucket (zOfInt 0) =
        some (.Vptr bB Ptrofs.zero) := by
      rw [hu3.load _ _ _ dKW, hu2.load _ _ _ dKc, hu1.load _ _ _ nK]; exact hBp
    refine wp_gstore rfl find_naugraphBucket hBp3
      ((hb1.unch hu2 (Ne.symm dcB)).unch hu3 (Ne.symm dWB)) hcBl
      (tv dense.id.i) k (by omega) hi rfl (ci 0 tint) 0 rfl rfl ?_
    intro m4 hb4 hu4 hk4
    wp_step; wp_step
    have hn4 : PTree.get dense.id.n le' = some (.Vint (ir n)) := by rw [ho _ (by decide)]; exact hn
    refine wp_gstore rfl find_naugraphBucket (by rw [hu4.load _ _ _ dKB]; exact hBp3) hb4 hcBl
      (.Ebinop .Oadd (.Ebinop .Oadd (tv dense.id.n) (ci 2 tint) tint) (tv dense.id.i) tint) (n + 2 + k)
      (by omega) (by simp only [Exec.evalExpr, hn4, hi, typeof, cop, ir_add]; push_cast; rfl) rfl
      (ci 0 tint) 0 rfl rfl ?_
    intro m5 hb5 hu5 hk5
    refine ⟨rfl, hk, hi, ho, ⟨_, ((hc2.unch hu3 dcW).unch hu4 dcB).unch hu5 dcB, hupd ec1⟩,
      ((hw3.unch hu4 dWB).unch hu5 dWB).congr fun j _ => ?_, hb5.congr fun j _ => ?_, ?_, ?_⟩
    · simp only [zeroW, upd]
      split
      · rename_i h; subst h; simp
      · rename_i h
        by_cases hj : j < k
        · simp [hj, show j < k + 1 by omega]
        · simp [hj, show ¬ j < k + 1 by omega]
    · simp only [zeroB, upd]
      split
      · rename_i h; subst h; simp
      · split
        · rename_i _ h; subst h; simp
        · rename_i h1 h2
          by_cases hj : j < k ∨ (n + 2 ≤ j ∧ j < n + 2 + k)
          · rw [if_pos hj, if_pos (by omega)]
          · rw [if_neg hj, if_neg (by omega)]
    · exact hu1.trans ((((hu2.mono fun _ h => .inl h).trans (hu3.mono fun _ h => .inr (.inl h))).trans
        (hu4.mono fun _ h => .inr (.inr h))).trans (hu5.mono fun _ h => .inr (.inr h)))
    · exact hk1.trans (((hk2.trans (Alloc.KeepA.of_keep hu3 hk3)).trans (Alloc.KeepA.of_keep hu4 hk4)).trans
        (Alloc.KeepA.of_keep hu5 hk5))
  · rintro k le' m' ⟨hkn, hi, ho, hc', hw', hb', hu', hk'⟩
    exact ⟨hi, hkn, temps_gss _ _ _, fun x hx => by
      rw [temps_gso _ _ hx, ho x hx], hc', hw', hb', hu', hk'⟩
  · rintro le' m' ⟨-, hi, ho, ⟨c1, hc1, ec1⟩, hw1, hb1, hu1, hk1⟩
    have hn' : PTree.get dense.id.n le' = some (.Vint (ir n)) := by rw [ho _ (by decide)]; exact hn
    have hBp1 : Mem.load .Mint64 m' Block.naugraphBucket (zOfInt 0) =
        some (.Vptr bB Ptrofs.zero) := by rw [hu1.load _ _ _ nK]; exact hBp
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step; wp_step
    refine wp_gstore rfl find_naugraphBucket hBp1 hb1 hcBl (tv dense.id.n) n (by omega)
      hn' rfl (ci 0 tint) 0 rfl rfl ?_
    intro m2 hb2 hu2 hk2
    wp_step; wp_step; wp_step
    refine wp_gstore rfl find_naugraphBucket (by rw [hu2.load _ _ _ dKB]; exact hBp1) hb2 hcBl
      (.Ebinop .Oadd (tv dense.id.n) (ci 1 tint) tint) (n + 1) (by omega)
      (by simp only [Exec.evalExpr, hn', typeof, cop, ir_add]; rfl) rfl (ci 0 tint) 0 rfl rfl ?_
    intro m3 hb3 hu3 hk3
    simp only [E0_append]
    refine hQ le' m3 ho ((hc1.unch hu2 dcB).unch hu3 dcB |>.congr fun j hj => ec1 j hj)
      ((hw1.unch hu2 dWB).unch hu3 dWB)
      (hb3.congr fun j hj => ?_)
      (hu1.trans ((hu2.mono fun _ h => .inr (.inr h)).trans (hu3.mono fun _ h => .inr (.inr h))))
      (hk1.trans ((Alloc.KeepA.of_keep hu2 hk2).trans (Alloc.KeepA.of_keep hu3 hk3)))
    simp only [zeroW, zeroB]
    by_cases h1 : j = n + 1
    · subst h1; rw [upd_same, if_pos (by omega)]
    · rw [upd_ne _ _ h1]
      by_cases h2 : j = n
      · subst h2; rw [upd_same, if_pos (by omega)]
      · rw [upd_ne _ _ h2]
        unfold zeroB
        by_cases hj : j < n ∨ (n + 2 ≤ j ∧ j < n + 2 + n)
        · rw [if_pos hj, if_pos (by omega)]
        · rw [if_neg hj, if_neg (by omega)]

end NautyVerified.Proofs.Refine
