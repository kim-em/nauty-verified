import NautyVerified.Proofs.RefineCore.C.Frame

/-!
# The entry walk of `refine_core` with the exact `count`

`wp_linkLoopGC` is `wp_linkLoopGA` (the cell-list walk with the byte-level frame) with one
more invariant `Cm v prev p` on `count`'s values `v`, the last listed cell `prev` and the
walk's position `p`, which the walk's two stores keep (`hCs` for a cell it does not link,
`hCl` for one it links). `refine_core`'s entry instantiates it with the model's cell scan,
so that `count` after the walk is exactly the model's.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc
open NautyVerified.Hybrid.Footprint (AgreesB InWritten PlainV)
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Spec Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

theorem wp_linkLoopGC {x y : Common.AST.ident} (hid : LinkIds x y) {hd : statement → statement}
    {cond base nxt : expr}
    {f : function} {Q : Post} {le : temp_env} {m m₀ : mem} {ls : List Hybrid.Footprint.Loc} {n : Nat} {L : Loc} {ptn : Array Nat}
    {v : Nat → val} {c e nx : Nat} {W : block → Prop} {Xm : mem → Nat → Prop}
    {Cm : (Nat → val) → Nat → Nat → Prop}
    (hok : Ok n L) (hpsz : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ L.level)
    (hcnt : PTree.get dense.id.count le = some (.Vptr L.bc L.cofs))
    (hce : c ≤ e) (hen : e < n) (hstop : ptn[e]! ≤ L.level) (hnx : nx ≤ n)
    (hcs : CellList.Start ptn L.level c)
    (hW : ¬ W L.bc) (hhd : LinkHeadA m₀ ls xi f x y hd L ptn c e le W Xm)
    (hXu : ∀ m1 m2 p, Xm m1 p → Unch m1 m2 (· = L.bc) → Xm m2 p) (hX0 : Xm m c)
    (hcond : ∀ (s1 s2 : statement) (Q' : Post) le' m' (p : Nat),
      PTree.get x le' = some (.Vint (ir p)) → Away x y le' le → p ≤ e + 1 →
      (if p < e + 1 then Wp xi ge f s1 Q' empty_env le' m' else Wp xi ge f s2 Q' empty_env le' m') →
      Wp xi ge f (.Sifthenelse cond s1 s2) Q' empty_env le' m')
    (hbase : ∀ le' m', Away x y le' le →
      Exec.evalExpr ge empty_env le' m' base = some (.Vint (ir (c : Int))))
    (htb : typeof base = tint)
    (hnxt : ∀ le' m', Away x y le' le →
      Exec.evalExpr ge empty_env le' m' nxt = some (.Vint (ir (nx : Int))))
    (htn : typeof nxt = tint)
    (hx0 : PTree.get x le = some (.Vint (ir (c : Int))))
    (hprev : PTree.get dense.id.prev le = some (.Vint (ir (c : Int))))
    (hv : ArrayAt m .Mint32 L.bc L.cb v n) (hvi : IntArr v)
    (hinit : CellList.SpliceInv (fun j => dec (v j)) ptn L.level c nx c c)
    (hag : AgreesB m₀ ls m)
    (hC0 : Cm v c c)
    (hCs : ∀ v' prev' p, c ≤ p → p ≤ e → CellList.Start ptn L.level p → Cm v' prev' p →
      (p = cellEnd ptn L.level p ∨ p = c) → Cm v' prev' (cellEnd ptn L.level p + 1))
    (hCl : ∀ v' prev' p, c ≤ p → p ≤ e → CellList.Start ptn L.level p → Cm v' prev' p →
      p ≠ cellEnd ptn L.level p → p ≠ c →
      Cm (upd (upd v' p (.Vint (ir (nx : Int)))) prev' (.Vint (ir (p : Int)))) p
        (cellEnd ptn L.level p + 1))
    (hcv : Covers ls L.bc (intOfZ (Ptrofs.unsigned L.cofs)) (intOfZ (Ptrofs.unsigned L.cofs) + 4 * n))
    (hQ : ∀ le' m' (prev' : Nat) v', PTree.get dense.id.prev le' = some (.Vint (ir (prev' : Int))) →
      ArrayAt m' .Mint32 L.bc L.cb v' n → IntArr v' → Unch m m' (fun z => z = L.bc ∨ W z) →
      Alloc.KeepA m m' → Away x y le' le →
      CellList.SpliceInv (fun j => dec (v' j)) ptn L.level c nx prev' (e + 1) →
      (∀ j, j < c ∨ e < j → v' j = v j) → Xm m' (e + 1) → AgreesB m₀ ls m' →
      Cm v' prev' (e + 1) → Q.normal E0 empty_env le' m') :
    Wp xi ge f (linkLoopG x y hd cond base nxt) Q empty_env le m := by
  have hn := hok.nlt
  let U : block → Prop := fun z => z = L.bc ∨ W z
  let I := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (p prev' : Nat) (v' : Nat → val), k = e + 1 - p ∧ c ≤ p ∧ p ≤ e + 1 ∧
      PTree.get x le' = some (.Vint (ir (p : Int))) ∧
      PTree.get dense.id.prev le' = some (.Vint (ir (prev' : Int))) ∧ Away x y le' le ∧
      ArrayAt m' .Mint32 L.bc L.cb v' n ∧ IntArr v' ∧ Unch m m' U ∧ Alloc.KeepA m m' ∧
      CellList.SpliceInv (fun j => dec (v' j)) ptn L.level c nx prev' p ∧
      (∀ j, j < c ∨ e < j → v' j = v j) ∧ CellList.Start ptn L.level p ∧ Xm m' p ∧ AgreesB m₀ ls m' ∧
      Cm v' prev' p
  let J := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (p q prev' : Nat) (v' : Nat → val), k = e + 1 - p ∧ c ≤ p ∧ p ≤ q ∧ q ≤ e ∧
      PTree.get y le' = some (.Vint (ir (q : Int))) ∧
      PTree.get dense.id.prev le' = some (.Vint (ir (prev' : Int))) ∧
      (∀ z, z ≠ x → z ≠ y → z ≠ dense.id.prev → PTree.get z le' = PTree.get z le) ∧
      ArrayAt m' .Mint32 L.bc L.cb v' n ∧ IntArr v' ∧ Unch m m' U ∧ Alloc.KeepA m m' ∧
      CellList.SpliceInv (fun j => dec (v' j)) ptn L.level c nx prev' (q + 1) ∧
      (∀ j, j < c ∨ e < j → v' j = v j) ∧ ptn[q]! ≤ L.level ∧ Xm m' (q + 1) ∧ AgreesB m₀ ls m' ∧
      Cm v' prev' (q + 1)
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := e + 1 - c)
    ⟨rfl, rfl, c, c, v, rfl, Nat.le_refl _, by omega, hx0, hprev, fun _ _ _ _ => rfl, hv, hvi,
      Unch.refl _ _, Alloc.KeepA.refl _, hinit, fun _ _ => rfl, hcs, hX0, hag, hC0⟩
  · rintro k t e' le' m'0 ⟨rfl, rfl, p, prev', v', rfl, hcp, hpe, hxp, hpv, ho, hv'0, hvi', hu0, hk0, hS,
      hfr, hst, hX, hgA, hCm⟩
    wp_step; wp_step; wp_step
    refine hcond _ _ _ le' m'0 p hxp ho hpe ?_
    by_cases hpe' : p < e + 1
    · rw [if_pos hpe']
      apply wp_skip
      have hpn : p < n := by omega
      obtain ⟨hq1, hq2, hq3, hq4⟩ := Spec.cellEnd_spec hpsz hpn hlast
      generalize hq : cellEnd ptn L.level p = q at hq1 hq2 hq3 hq4
      have hqe : q ≤ e := by
        by_cases h : q ≤ e
        · exact h
        · have := hq4 e (by omega) (by omega); omega
      refine hhd _ _ le' m'0 p hcp (by omega) hst hxp ho hX hgA ?_
      intro le1 m' hy1 ho1 hub hkb hX1 hg1
      rw [hq] at hy1 hX1
      have hv' := hv'0.unch hub hW
      have hu : Unch m m' U := hu0.trans (hub.mono fun z h => .inr h)
      have hk := hk0.trans hkb
      have hx1 : PTree.get x le1 = some (.Vint (ir (p : Int))) := by rw [ho1 _ hid.xy]; exact hxp
      have ho1' : Away x y le1 le := fun z h1 h2 h3 => by rw [ho1 z h2]; exact ho z h1 h2 h3
      have hpv1 : PTree.get dense.id.prev le1 = some (.Vint (ir (prev' : Int))) := by
        rw [ho1 _ (Ne.symm hid.yv)]; exact hpv
      have hc1 : PTree.get dense.id.count le1 = some (.Vptr L.bc L.cofs) := by
        rw [ho1' _ (Ne.symm hid.xc) (Ne.symm hid.yc) (by decide)]; exact hcnt
      have hpe2 := hS.prev_le
      -- the J state
      have hJ : ∀ le2 m2 prev2 v2, PTree.get y le2 = some (.Vint (ir (q : Int))) →
          PTree.get dense.id.prev le2 = some (.Vint (ir (prev2 : Int))) → Away x y le2 le →
          ArrayAt m2 .Mint32 L.bc L.cb v2 n → IntArr v2 → Unch m m2 U → Alloc.KeepA m m2 →
          CellList.SpliceInv (fun j => dec (v2 j)) ptn L.level c nx prev2 (q + 1) →
          (∀ j, j < c ∨ e < j → v2 j = v j) → Xm m2 (q + 1) → AgreesB m₀ ls m2 →
          Cm v2 prev2 (q + 1) → J (e + 1 - p) E0 empty_env le2 m2 :=
        fun le2 m2 prev2 v2 h1 h2 h3 h4 h4' h5 h6 h7 h8 h9 h10 h11 =>
          ⟨rfl, rfl, p, q, prev2, v2, rfl, hcp, hq1, hqe, h1, h2, h3, h4, h4', h5, h6, h7, h8, hq3, h9, h10, h11⟩
      wp_step; wp_step
      apply wp_if_eval
      simp only [Exec.evalExpr, hx1, hy1, typeof, cop]
      rw [ir_eq (a := (p : Int)) (b := (q : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hpq : p = q
      · -- a singleton
        subst hpq
        rw [if_neg (by simp)]
        apply wp_skip
        refine hJ le1 m' prev' v' hy1 hpv1 ho1' hv' hvi' hu hk ?_ hfr hX1 hg1
          (by have := hCs v' prev' _ hcp (by omega) hst hCm (.inl hq.symm); rwa [hq] at this)
        by_cases hpc' : p = c
        · subst hpc'; exact hS.first (Nat.le_refl _) (fun i h1 h2 => by omega) hq3
        · exact hS.single hpc' hq3
      · rw [if_pos (by simp; omega)]
        wp_step; wp_step
        apply wp_if_eval
        simp only [Exec.evalExpr, hx1, hbase le1 m' ho1', htb]
        simp only [typeof, cop]
        rw [ir_eq (a := (p : Int)) (b := (c : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
        by_cases hpc' : p = c
        · subst hpc'
          rw [if_neg (by simp)]
          apply wp_skip
          exact hJ le1 m' prev' v' hy1 hpv1 ho1' hv' hvi' hu hk (hS.first hq1 hq4 hq3) hfr hX1 hg1
            (by have := hCs v' prev' _ hcp (by omega) hst hCm (.inr rfl); rwa [hq] at this)
        · rw [if_pos (by simp; omega)]
          have ex : ∀ mm, Exec.evalExpr ge empty_env le1 mm (tv x) = some (.Vint (ir (p : Int))) :=
            fun _ => by show PTree.get _ _ = _; exact hx1
          have ep : ∀ mm, Exec.evalExpr ge empty_env le1 mm (tv dense.id.prev) =
              some (.Vint (ir (prev' : Int))) := fun _ => by show PTree.get _ _ = _; exact hpv1
          have hpvp : prev' < p := by rcases hpe2.2 with h | ⟨-, h⟩ <;> omega
          wp_step; wp_step; wp_step
          refine wp_storeVF hv' (by omega) dense.id.count hc1 (tv x) p hpn (ex _) rfl
            nxt nx (hnxt le1 _ ho1') htn hg1 hcv ?_
          intro m1 hv1 hu1 hk1 hg2
          wp_step; wp_step; wp_step
          refine wp_storeVF hv1 (by omega) dense.id.count hc1 (tv dense.id.prev) prev' (by omega)
            (ep _) rfl (tv x) p (ex _) rfl hg2 hcv ?_
          intro m2 hv2 hu2 hk2 hg3
          wp_step; wp_step
          apply wp_set_eval
          simp only [Exec.evalExpr, hx1]
          refine hJ _ m2 p _ (by rw [temps_gso _ _ hid.yv]; exact hy1) (temps_gss _ _ _)
            (fun z h1 h2 h3 => by rw [temps_gso _ _ h3]; exact ho1' z h1 h2 h3) hv2
            ((hvi'.upd _ _).upd _ _) (hu.trans ((hu1.trans hu2).mono fun z h => .inl h)) (hk.trans (hk1.trans hk2)) ?_ ?_
            (hXu _ _ _ (hXu _ _ _ hX1 hu1) hu2) hg3
            (by have := hCl v' prev' p hcp (by omega) hst hCm (by rw [hq]; exact hpq) hpc'; rwa [hq] at this)
          · rw [dec_upd (by omega), dec_upd (by omega)]
            exact hS.link_in hpc' hq1 hq4 hq3
          · intro j hj
            have h1 : j ≠ prev' := by have := hpe2.1; omega
            have h2 : j ≠ p := by omega
            simp only [upd, h1, h2, if_false]
            exact hfr j hj
    · rw [if_neg hpe']
      apply wp_break
      have hpe1 : p = e + 1 := by omega
      subst hpe1
      exact hQ le' m'0 prev' v' hpv hv'0 hvi' hu0 hk0 ho hS hfr hX hgA hCm
  · rintro k t e' le' m' ⟨rfl, rfl, p, q, prev', v', rfl, hcp, hpq, hqe, hy, hpv, ho, hv', hvi', hu, hk,
      hS, hfr, hq2, hX, hgA, hCm⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hy, typeof, cop, ir_add]
    refine ⟨e + 1 - (q + 1), by omega, by simp, rfl, q + 1, prev', v', rfl, by omega, by omega,
      ?_, by rw [temps_gso _ _ (Ne.symm hid.xv)]; exact hpv,
      fun z h1 h2 h3 => by rw [temps_gso _ _ h1]; exact ho z h1 h2 h3, hv', hvi', hu, hk, hS, hfr,
      .inr (by simpa using hq2), hX, hgA, hCm⟩
    rw [temps_gss]; push_cast; rfl



end NautyVerified.Proofs.Refine
