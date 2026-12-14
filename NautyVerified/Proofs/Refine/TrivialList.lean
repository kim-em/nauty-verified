import NautyVerified.Proofs.Refine.TrivialCall
import NautyVerified.Proofs.Refine.Step
import NautyVerified.Proofs.Refine.Arr

/-!
# `refine_trivial` walks the list of cells

`refine_trivial` walks the list of listed cells that `refine` keeps in `count`
(`Refine/CellList.lean`) instead of all of `ptn`: a singleton listed cell other than `0`
is unlinked, a nonsingleton one is split as before, and a split links its second
fragment in after it.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open Hex.GraphIso.Nauty

/-- After the split: link the second fragment in after `cell1`. -/
abbrev relinkT : statement :=
  .Ssequence (sk (.Sset dense.id.«prev» (tv dense.id.«cell1»)))
    (sk (.Sifthenelse (.Ebinop .Oge (tv dense.id.«c2») (tv dense.id.«cell1») tint)
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«c1») (tv dense.id.«cell2») tint)
        (.Ssequence (sk (cntStore (tv dense.id.«c1») (tv dense.id.«next»)))
          (.Ssequence (sk (cntStore (tv dense.id.«cell1») (tv dense.id.«c1»)))
            (sk (.Sset dense.id.«prev» (tv dense.id.«c1»)))))
        .Sskip))
      .Sskip))

/-- `refine_trivial`'s walk over the listed cells. -/
abbrev cellLoopTL : statement :=
  .Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (tv dense.id.«cell1») (tv dense.id.«n») tint) .Sskip .Sbreak))
      (.Ssequence (sk (.Sset dense.id.«next» (ix dense.id.«count» (tv dense.id.«cell1»))))
        (.Ssequence (sk (pospLoad dense.id.«cell2» dense.id.«cell1»))
          (.Ssequence pruneG
            (.Ssequence (sk (.Sset dense.id.«c1» (tv dense.id.«cell1»)))
              (.Ssequence (sk (.Sset dense.id.«c2» (tv dense.id.«cell2»)))
                (.Ssequence (sk (.Sset dense.id.«labc1» (ix dense.id.«lab» (tv dense.id.«c1»))))
                  (.Ssequence (swapLoopT (idOf 703) (idOf 704))
                    (.Ssequence (trivSplitG D0 (idOf 706) (idOf 705)) relinkT)))))))))
    (sk (.Sset dense.id.«cell1» (tv dense.id.«next»)))

/-- `refine_trivial`'s body. -/
abbrev trivialBodyL : statement :=
  .Ssequence
    (sk
      (.Sset dense.id.«gptr»
        (.Ebinop .Oadd
          (.Ecast (Set.pv dense.id.«g») (tptr tulong))
          (.Ebinop .Omul D0.mE (.Ecast (ix dense.id.«lab» (tv dense.id.«split1»)) tulong) tulong)
          (tptr tulong))))
    (.Ssequence (sk (.Sset dense.id.«posp» pospE))
      (.Ssequence (sk (.Sset dense.id.«prev» (ci 0 tint)))
        (.Ssequence (.Ssequence (sk (.Sset dense.id.«cell1» (ci 0 tint))) cellLoopTL) calleeRet)))

theorem callee_bodyL : dense.body.«naugraph:refine_trivial» = trivialBodyL := rfl

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-! ## `count` as the list -/

theorem dec_upd {v : Nat → val} {c k : Nat} (hk : k < 2147483648) :
    (fun j => dec (upd v c (.Vint (ir (k : Int))) j)) = CellList.upd (fun j => dec (v j)) c k := by
  funext j
  by_cases h : j = c
  · subst h; simp [upd, CellList.upd, dec_ir hk]
  · simp [upd, CellList.upd, h]

/-- Only `count` changed. -/
theorem Mem.setCnt {n : Nat} {m m' : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {v : Nat → val} (hok : Ok n L) (hm : Mem m L ctx st aw)
    (hu : Unch m m' (· = L.bc)) (hc : ArrayAt m' .Mint32 L.bc L.cb v n) : Mem m' L ctx st aw := by
  have d := hok.distinct
  have nb : ∀ k : Nat, (hk : k < L.blocks.length) → k ≠ 4 → L.blocks[k] ≠ L.bc := fun k hk h4 => by
    rcases Nat.lt_or_gt_of_ne h4 with h | h
    · exact pw_ne d k 4 h (by simp [Loc.blocks])
    · exact (pw_ne d 4 k h hk).symm
  exact Mem.frame hok hm (hu.mono fun _ h => .inr (.inr (.inr (.inl h))))
    (Alloc.Keep.unch hu (nb 7 (by simp [Loc.blocks]) (by decide)))
    (Alloc.Keep.unch hu (nb 8 (by simp [Loc.blocks]) (by decide)))
    (Alloc.Keep.unch hu (nb 9 (by simp [Loc.blocks]) (by decide)))
    (hm.lab.unch hu (nb 1 (by simp [Loc.blocks]) (by decide)))
    (hm.ptn.unch hu (nb 2 (by simp [Loc.blocks]) (by decide)))
    (hm.nc.unch hu (nb 3 (by simp [Loc.blocks]) (by decide)))
    (hm.act.unch hu (nb 5 (by simp [Loc.blocks]) (by decide))) hm.actRep ⟨v, hc⟩

/-- The listed start `c` has a successor below `n + 1`, held as an `int`. -/
theorem PassL.succ_val {n : Nat} {v : Nat → val} {ptn : Array Nat} {level prev c : Nat}
    (h : CellList.PassL (fun j => dec (v j)) ptn level n prev c) (hc : c < n) :
    v c = .Vint (ir (dec (v c) : Int)) ∧ c < dec (v c) ∧ dec (v c) ≤ n := by
  obtain ⟨hs, hr⟩ := h.next hc
  have := hs.lt
  exact ⟨(dec_eq (by omega)).1, hs.lt, hr.le⟩

theorem IsEnd.congr {ptn ptn' : Array Nat} {level c e : Nat} (h : CellList.IsEnd ptn level c e)
    (hs : ptn'.size = ptn.size) (he : ∀ j, c ≤ j → j ≤ e → ptn'[j]! = ptn[j]!) :
    CellList.IsEnd ptn' level c e :=
  ⟨h.le, by rw [he e h.le (Nat.le_refl _)]; exact h.stop,
    fun i h1 h2 => by rw [he i h1 (by omega)]; exact h.run i h1 h2, by rw [hs]; exact h.size⟩

/-- `relinkT`: `prev = cell1`, and after a split (`c2 ≥ cell1`, `c1 ≤ cell2`) link `c1` in
after `cell1`. -/
theorem wp_relinkT {f : function} {Q : Post} {le : temp_env} {m : mem} {n : Nat} {L : Loc}
    {v : Nat → val} {cell1 cell2 c1 nx : Nat} {c2 : Int} (hn : n < 1073741824)
    (harr : ArrayAt m .Mint32 L.bc L.cb v n) (hcnt : PTree.get dense.id.count le = some (.Vptr L.bc L.cofs))
    (hcell1 : PTree.get dense.id.cell1 le = some (.Vint (ir cell1)))
    (hcell2 : PTree.get dense.id.cell2 le = some (.Vint (ir cell2)))
    (hc1 : PTree.get dense.id.c1 le = some (.Vint (ir c1)))
    (hc2 : PTree.get dense.id.c2 le = some (.Vint (ir c2)))
    (hnext : PTree.get dense.id.next le = some (.Vint (ir nx)))
    (h1n : cell1 < n) (h2n : cell2 < n) (hc1n : c1 ≤ n) (hc2r : -1 ≤ c2 ∧ c2 < n) (hnx : nx ≤ n)
    (hQ : ∀ le' m' p' v', PTree.get dense.id.prev le' = some (.Vint (ir p')) →
      ArrayAt m' .Mint32 L.bc L.cb v' n → Unch m m' (· = L.bc) → Alloc.KeepA m m' →
      (∀ z, z ≠ dense.id.prev → PTree.get z le' = PTree.get z le) →
      (((cell1 : Int) ≤ c2 ∧ c1 ≤ cell2) →
        p' = c1 ∧ v' = upd (upd v c1 (.Vint (ir (nx : Int)))) cell1 (.Vint (ir (c1 : Int)))) →
      (¬ ((cell1 : Int) ≤ c2 ∧ c1 ≤ cell2) → p' = cell1 ∧ v' = v) →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f relinkT Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hcell1]
  generalize hle1 : PTree.set dense.id.prev _ le = le1
  have ho1 : ∀ z, z ≠ dense.id.prev → PTree.get z le1 = PTree.get z le := fun z hz => by
    rw [← hle1]; exact temps_gso _ _ hz
  have hp1 : PTree.get dense.id.prev le1 = some (.Vint (ir cell1)) := by rw [← hle1]; exact temps_gss _ _ _
  have stop : ¬ ((cell1 : Int) ≤ c2 ∧ c1 ≤ cell2) → Q.normal E0 empty_env le1 m := fun h =>
    hQ le1 m cell1 v hp1 harr (Unch.refl _ _) (Alloc.KeepA.refl _) ho1 (fun h' => absurd h' h)
      fun _ => ⟨rfl, rfl⟩
  wp_step; wp_step
  apply wp_if_eval
  simp only [Exec.evalExpr, ho1 _ (by decide : dense.id.c2 ≠ dense.id.prev), hc2,
    ho1 _ (by decide : dense.id.cell1 ≠ dense.id.prev), hcell1, typeof, cop]
  rw [ir_lt (a := c2) (b := (cell1 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases hA : (cell1 : Int) ≤ c2
  · rw [ite_eq_left (by simp; omega)]
    wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, ho1 _ (by decide : dense.id.c1 ≠ dense.id.prev), hc1,
      ho1 _ (by decide : dense.id.cell2 ≠ dense.id.prev), hcell2, typeof, cop]
    rw [ir_lt (a := (cell2 : Int)) (b := (c1 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hB : c1 ≤ cell2
    · rw [ite_eq_left (by simp; omega)]
      have hcnt1 : PTree.get dense.id.count le1 = some (.Vptr L.bc L.cofs) := by
        rw [ho1 _ (by decide)]; exact hcnt
      have ec1 : ∀ mm, Exec.evalExpr ge empty_env le1 mm (tv dense.id.c1) = some (.Vint (ir c1)) :=
        fun _ => by show PTree.get _ _ = _; rw [ho1 _ (by decide)]; exact hc1
      have ecell1 : ∀ mm, Exec.evalExpr ge empty_env le1 mm (tv dense.id.cell1) =
          some (.Vint (ir cell1)) :=
        fun _ => by show PTree.get _ _ = _; rw [ho1 _ (by decide)]; exact hcell1
      have enext : ∀ mm, Exec.evalExpr ge empty_env le1 mm (tv dense.id.next) = some (.Vint (ir nx)) :=
        fun _ => by show PTree.get _ _ = _; rw [ho1 _ (by decide)]; exact hnext
      wp_step; wp_step; wp_step
      refine wp_storeV harr (by omega) dense.id.count hcnt1 (tv dense.id.c1) c1 (by omega) (ec1 _) rfl
        (tv dense.id.next) nx (enext _) rfl ?_
      intro m1 ha1 hu1 hk1
      wp_step; wp_step; wp_step
      refine wp_storeV ha1 (by omega) dense.id.count hcnt1 (tv dense.id.cell1) cell1 h1n (ecell1 _) rfl
        (tv dense.id.c1) c1 (ec1 _) rfl ?_
      intro m2 ha2 hu2 hk2
      wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, ho1 _ (by decide : dense.id.c1 ≠ dense.id.prev), hc1]
      refine hQ _ m2 c1 _ (temps_gss _ _ _) ha2 (hu1.trans hu2) (hk1.trans hk2)
        (fun z hz => by rw [temps_gso _ _ hz, ho1 z hz]) (fun _ => ⟨rfl, rfl⟩)
        (fun h => absurd ⟨hA, hB⟩ h)
    · rw [ite_eq_right (by simp; omega)]
      apply wp_skip
      exact stop fun h => hB h.2
  · rw [ite_eq_right (by simp; omega)]
    apply wp_skip
    exact stop fun h => hA h.1

/-! ## The walk over the listed cells -/

/-- The pass invariant with the list: `count` holds the list for the current partition,
valid before `p` with `prev` the last listed start, and from `p` on. -/
def PassInvL {n : Nat} (le : temp_env) (m0 m : mem) (L : Loc) (ctx : Ctx n)
    (st0 : RefineSt n) (v0 : Nat) (R : RefineSt n) (p : Nat) (stc : RefineSt n) : Prop :=
  PassInv le m0 m L ctx st0 v0 R p stc ∧ (∃ (prev : Nat) (v : Nat → val), PTree.get dense.id.prev le = some (.Vint (ir prev)) ∧
    ArrayAt m .Mint32 L.bc L.cb v n ∧ CellList.PassL (fun j => dec (v j)) stc.ptn L.level n prev p) ∧
    ∃ pv, PTree.get dense.id.posp le = some (.Vptr L.bB (pospOfs n)) ∧
      ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) pv n ∧ PospOk pv stc.ptn L.level n

theorem goT_passGo {n : Nat} (level : Nat) (gRow : VSet n) (ptn0 : Array Nat) (F c : Nat)
    (st : RefineSt n) :
    Hex.GraphIso.Nauty.refineTrivialFast.go level gRow ptn0 F c st =
      CellList.passGo (trivialCell level gRow) ptn0 level n F c st :=
  CellList.trivialGo_eq level gRow ptn0 F c st

theorem wp_cellLoopTL {tA tB : Common.AST.ident} (hsA : Scratch tA) (hsB : Scratch tB)
    (hA : tA = idOf 706) (hB : tB = idOf 705)
    {f : function} {Q : Post} {le : temp_env} {m0 m : mem}
    {n : Nat} {L : Loc} {ctx : Ctx n} {st0 : RefineSt n} {v0 : Nat} {R stc : RefineSt n}
    (hok : Ok n L) (hv0 : v0 < n) (hok0 : Hex.GraphIso.Nauty.StOk n L.level st0)
    (hI : PassInvL le m0 m L ctx st0 v0 R 0 stc)
    (hc : PTree.get dense.id.cell1 le = some (.Vint (ir (0 : Nat))))
    (hQ : ∀ le' m', PassInvL le' m0 m' L ctx st0 v0 R n R → Q.normal E0 empty_env le' m') :
    Wp xi ge f cellLoopTL Q empty_env le m := by
  subst hA hB
  have hAB : idOf 706 ≠ idOf 705 := by decide
  have a0 := hsA.notArg; have a1 := hsA.longcode; have a2 := hsA.hint; have a3 := hsA.maxpos
  have a4 := hsA.cell1; have a5 := hsA.cell2; have a6 := hsA.c1; have a7 := hsA.c2
  have a8 := hsA.gptr; have a9 := hsA.labc1
  have b0 := hsB.notArg; have b1 := hsB.longcode; have b2 := hsB.hint; have b3 := hsB.maxpos
  have b4 := hsB.cell1; have b5 := hsB.cell2; have b6 := hsB.c1; have b7 := hsB.c2
  have b8 := hsB.gptr; have b9 := hsB.labc1
  have hn := hok.nlt
  have hsz0 : st0.ptn.size = n := hok0.ptnSize
  have hend0 : st0.ptn[n - 1]! ≤ L.level := by have := hok0.ptnEnd; rwa [hsz0] at this
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c stc, v = n - c ∧ PTree.get dense.id.cell1 le' = some (.Vint (ir c)) ∧
      PassInvL le' m0 m' L ctx st0 v0 R c stc
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c nx stc, c < nx ∧ nx ≤ n ∧ v = n - c ∧
      PTree.get dense.id.next le' = some (.Vint (ir nx)) ∧
      PassInvL le' m0 m' L ctx st0 v0 R nx stc
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := n - 0) ⟨rfl, rfl, 0, stc, rfl, hc, hI⟩
  · rintro v t e' le' m' ⟨rfl, rfl, c, stc, rfl, hc, hP, ⟨prev, cv, hprev, hcv, hL⟩, pv, hpt, hpa, hpo⟩
    have ht := hP.tmp
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hc, ht.n, typeof, cop]
    have := hP.pn
    rw [ir_lt (a := (c : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hcn : c < n
    · rw [ite_eq_left (by simpa using hcn)]
      apply wp_skip
      obtain ⟨aw, hm⟩ := hP.mem
      obtain ⟨hvc, hcnx, hnxn⟩ := PassL.succ_val hL hcn
      generalize hnx : dec (cv c) = nx at hvc hcnx hnxn
      have hpc := hL.prev_lt
      -- next = count[cell1]
      wp_step; wp_step; wp_step
      apply wp_set_eval
      rw [show Exec.evalExpr ge empty_env le' m' (ix dense.id.count (tv dense.id.cell1)) = some (cv c) from
        eval_atV hcv (by omega) dense.id.count ht.count (tv dense.id.cell1) c hcn hc rfl, hvc]
      dsimp only
      generalize hle0 : PTree.set dense.id.next (.Vint (ir (nx : Int))) le' = le0
      have ho0 : ∀ z, z ≠ dense.id.next → PTree.get z le0 = PTree.get z le' := fun z hz => by
        rw [← hle0]; exact temps_gso _ _ hz
      have hnext0 : PTree.get dense.id.next le0 = some (.Vint (ir nx)) := by
        rw [← hle0]; exact temps_gss _ _ _
      have ht0 : Tmp le0 L stc := ht.temps fun x hx => ho0 x (by
        rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
      have hc0 : PTree.get dense.id.cell1 le0 = some (.Vint (ir c)) := by rw [ho0 _ (by decide)]; exact hc
      have hspec := Spec.cellEnd_spec hsz0 hcn hend0
      obtain ⟨F, hF, hR⟩ := hP.fuel
      rw [goT_passGo] at hR
      -- the next listed start, in the snapshot
      have hsk : CellList.Skip st0.ptn L.level c nx := by
        have := (hL.next hcn).1
        rw [hnx] at this
        exact this.congr fun j h1 h2 => (hP.agree j h1 (by omega)).symm
      obtain ⟨F', hF', hR'⟩ := CellList.passGo_node (trivialCell L.level ctx.g[v0]!)
        (CellList.trivialCell_id L.level ctx.g[v0]!) stc hsz0 hend0 hcn hsk hnxn hF
      rw [hR'] at hR
      generalize hen : cellEnd st0.ptn L.level c = en at hspec hR
      obtain ⟨hce, hen', hstop, hgo⟩ := hspec
      have hendc : CellList.IsEnd stc.ptn L.level c en :=
        IsEnd.congr ⟨hce, hstop, hgo, by omega⟩ (by rw [hP.ok.ptnSize, hsz0])
          fun j h1 h2 => hP.agree j h1 (by omega)
      have henx : en < nx := by have := (CellList.Skip.after_end hendc (hL.next hcn).1).1; omega
      -- cell2 = posp[cell1]
      have hst : CellList.Start stc.ptn L.level c := by
        rcases hL.link with ⟨-, h⟩ | ⟨-, h⟩
        · exact .inl h
        · exact .inr h.start
      obtain ⟨e', hpe, hie⟩ := hpo c hcn hst
      have hee : e' = en := hie.unique hendc
      rw [hee] at hpe
      wp_step; wp_step; wp_step
      apply wp_set_eval
      rw [eval_atV hpa (by omega) dense.id.posp (by rw [ho0 _ (by decide)]; exact hpt)
        (tv dense.id.cell1) c hcn hc0 rfl, hpe]
      dsimp only
      generalize hle1 : PTree.set dense.id.cell2 (.Vint (ir (en : Int))) le0 = le1
      have hcell2 : PTree.get dense.id.cell2 le1 = some (.Vint (ir en)) := by
        rw [← hle1]; exact temps_gss _ _ _
      have ho1 : ∀ z, z ≠ dense.id.cell2 → PTree.get z le1 = PTree.get z le0 := fun z hz => by
        rw [← hle1]; exact temps_gso _ _ hz
      have hpt1 : PTree.get dense.id.posp le1 = some (.Vptr L.bB (pospOfs n)) := by
        rw [ho1 _ (by decide), ho0 _ (by decide)]; exact hpt
      have hc1 : PTree.get dense.id.cell1 le1 = some (.Vint (ir c)) := by
        rw [ho1 _ (by scr)]; exact hc0
      have hnext1 : PTree.get dense.id.next le1 = some (.Vint (ir nx)) := by
        rw [ho1 _ (by decide)]; exact hnext0
      have hprev1 : PTree.get dense.id.prev le1 = some (.Vint (ir prev)) := by
        rw [ho1 _ (by decide), ho0 _ (by decide)]; exact hprev
      have ht1 : Tmp le1 L stc := ht0.temps fun x hx => ho1 x (by
        rcases hx with hx | rfl | rfl | rfl
        · intro h; subst h; revert hx; decide
        all_goals decide)
      -- pruneG
      wp_step; wp_step; wp_step
      apply wp_if_eval
      simp only [Exec.evalExpr, hc1, hcell2, typeof, cop]
      rw [ir_eq (a := (c : Int)) (b := (en : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hce' : c = en
      · rw [ite_eq_left (by simp; omega)]
        subst hce'
        have hsing : stc.ptn[c]! ≤ L.level := by rw [hP.agree c (Nat.le_refl _) hcn]; exact hstop
        rw [CellList.trivialCell_id] at hR
        -- the state at `nx`
        have hJ : ∀ le2 m2, PassInv le2 m0 m2 L ctx st0 v0 R nx stc →
            (∃ (prev : Nat) (v : Nat → val), PTree.get dense.id.prev le2 = some (.Vint (ir prev)) ∧
              ArrayAt m2 .Mint32 L.bc L.cb v n ∧
              CellList.PassL (fun j => dec (v j)) stc.ptn L.level n prev nx) →
            PTree.get dense.id.next le2 = some (.Vint (ir nx)) →
            ArrayAt m2 .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) pv n →
            PTree.get dense.id.posp le2 = some (.Vptr L.bB (pospOfs n)) →
            J (n - c) E0 empty_env le2 m2 := fun le2 m2 h1 h2 h3 h4 h5 =>
          ⟨rfl, rfl, c, nx, stc, hcnx, hnxn, rfl, h3, h1, h2, pv, h5, h4, hpo⟩
        have hPn : ∀ le2 m2, Tmp le2 L stc → (∃ aw, Mem m2 L ctx stc aw) →
            Unch m0 m2 L.writes → Alloc.KeepA m0 m2 →
            PTree.get dense.id.gptr le2 = PTree.get dense.id.gptr le' →
            PassInv le2 m0 m2 L ctx st0 v0 R nx stc := fun le2 m2 h1 h2 h3 h4 h5 =>
          { hP with
            mem := h2, unch := h3, keep := h4, tmp := h1
            gptr := by rw [h5]; exact hP.gptr
            pn := hnxn
            fuel := ⟨F', hF', by rw [goT_passGo]; exact hR⟩
            agree := fun j h1 h2 => hP.agree j (by omega) h2
            nc := by have := hP.nc; omega }
        by_cases hc0' : c = 0
        · -- cell 0 stays listed
          subst hc0'
          wp_step; wp_step; wp_step
          apply wp_if_eval
          simp only [Exec.evalExpr, hc1, typeof, cop]
          rw [ite_eq_right (by decide)]
          apply wp_skip
          apply wp_continue
          have hp0 : prev = 0 := by omega
          subst hp0
          have hk := hL.keep hcn
          rw [hnx] at hk
          exact hJ le1 m' (hPn le1 m' ht1 ⟨aw, hm⟩ hP.unch hP.keep (by rw [ho1 _ (by decide), ho0 _ (by decide)]))
            ⟨0, cv, hprev1, hcv, hk⟩ hnext1 hpa hpt1
        · -- unlink the singleton `c`
          wp_step; wp_step; wp_step
          apply wp_if_eval
          simp only [Exec.evalExpr, hc1, typeof, cop]
          rw [show Lib.Integers.Int.repr (zOfInt 0) = ir ((0 : Nat) : Int) from rfl,
            ir_eq (a := (c : Int)) (b := ((0 : Nat) : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
          rw [ite_eq_left (by simp; omega)]
          wp_step; wp_step
          refine wp_storeV hcv (by omega) dense.id.count ht1.count (tv dense.id.prev) prev (by omega)
            hprev1 rfl (tv dense.id.next) nx hnext1 rfl ?_
          intro m2 hcv2 hu2 hk2
          apply wp_continue
          have hpr := hL.prune hcn hc0' hsing
          rw [hnx, ← dec_upd (by omega)] at hpr
          exact hJ le1 m2 (hPn le1 m2 ht1 ⟨aw, Mem.setCnt hok hm hu2 hcv2⟩
              (hP.unch.trans (hu2.mono fun _ h => .inr (.inr (.inr (.inl h))))) (hP.keep.trans hk2)
              (by rw [ho1 _ (by decide), ho0 _ (by decide)]))
            ⟨prev, _, hprev1, hcv2, hpr⟩ hnext1
            (hpa.unch hu2 fun h => (hok.ne 4 9 (by omega)) h.symm) hpt1
      · rw [ite_eq_right (by simp; omega)]
        apply wp_skip
        have hlt : c < en := by omega
        wp_step; wp_step; wp_step
        apply wp_set_eval
        simp only [Exec.evalExpr, hc1]
        wp_step; wp_step; wp_step
        apply wp_set_eval
        simp only [Exec.evalExpr, temps_gso _ _ (show dense.id.cell2 ≠ dense.id.c1 by decide), hcell2]
        generalize hle2 : PTree.set dense.id.c2 _ (PTree.set dense.id.c1 _ le1) = le2
        have ho2 : ∀ x, x ≠ dense.id.c1 → x ≠ dense.id.c2 → PTree.get x le2 = PTree.get x le1 :=
          fun x h1 h2 => by rw [← hle2, temps_gso _ _ h2, temps_gso _ _ h1]
        have hok' := hP.ok
        have hlsz : stc.lab.size = n := hok'.labSize
        refine wp_swap ⟨scratch_of _ (by decide), by decide⟩ ⟨scratch_of _ (by decide), by decide⟩
          (v := v0) hm.graph hv0 hok.Mlt hok.nM (hok.ne 0 1 (by omega)) hm.lab hlsz (fun j hj => hok'.labOk j (by omega))
          (Nat.le_of_lt hlt) hen'
          (by rw [ho2 _ (by scr) (by scr), ho1 _ (by scr), ho0 _ (by decide)]; exact hP.gptr)
          (by rw [ho2 _ (by scr) (by scr)]; exact ht1.lab)
          (by rw [← hle2, temps_gso _ _ (by scr), temps_gss])
          (by rw [← hle2, temps_gss]) ?_
        intro le3 m3 lab' c1 c2 hRs harr3 hu3 hk3 hs hcc hc13 hc23 ho3
        have ho13 : ∀ x, x ≠ dense.id.c1 → x ≠ dense.id.c2 → x ≠ dense.id.labc1 → x ≠ dense.id.i →
            x ≠ idOf 703 → x ≠ idOf 704 →
            PTree.get x le3 = PTree.get x le1 := fun x h1 h2 h3 h4 h5 h6 => by
          rw [ho3 x h1 h2 h3 h4 h5 h6, ho2 x h1 h2]
        let stL : RefineSt n := { stc with lab := lab' }
        have hw3 : Unch m' m3 L.writes := hu3.mono fun _ h => .inl h
        have nl : ∀ k : Nat, (hk : 1 < k) → (hk' : k < L.blocks.length) → L.blocks[k] ≠ L.bl :=
          fun k hk hk' => (hok.ne 1 k hk hk').symm
        obtain ⟨cv', hcv'⟩ := hm.cnt
        have hmL : Mem m3 L ctx stL aw :=
          Mem.frame hok hm hw3 (Alloc.Keep.unch hu3 (nl 7 (by omega) (by simp [Loc.blocks])))
            (Alloc.Keep.unch hu3 (nl 8 (by omega) (by simp [Loc.blocks])))
            (Alloc.Keep.unch hu3 (nl 9 (by omega) (by simp [Loc.blocks]))) harr3
            (hm.ptn.unch hu3 (nl 2 (by omega) (by simp [Loc.blocks])))
            (hm.nc.unch hu3 (nl 3 (by omega) (by simp [Loc.blocks])))
            (hm.act.unch hu3 (nl 5 (by omega) (by simp [Loc.blocks]))) hm.actRep
            ⟨cv', hcv'.unch hu3 (nl 4 (by omega) (by simp [Loc.blocks]))⟩
        have hcv3 := hcv.unch hu3 (nl 4 (by omega) (by simp [Loc.blocks]))
        have hpa3 := hpa.unch hu3 (nl 9 (by omega) (by simp [Loc.blocks]))
        have hpt3 : PTree.get dense.id.posp le3 = some (.Vptr L.bB (pospOfs n)) := by
          rw [ho13 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hpt1
        have htL : Tmp le3 L stL := (ht1.temps fun x hx => ho13 x
          (by rintro rfl; rcases hx with hx | h | h | h <;> first | (revert hx; decide) | (revert h; decide))
          (by rintro rfl; rcases hx with hx | h | h | h <;> first | (revert hx; decide) | (revert h; decide))
          (by rintro rfl; rcases hx with hx | h | h | h <;> first | (revert hx; decide) | (revert h; decide))
          (by rintro rfl; rcases hx with hx | h | h | h <;> first | (revert hx; decide) | (revert h; decide))
          (by rintro rfl; rcases hx with hx | h | h | h <;> first | (revert hx; decide) | (revert h; decide))
          (by rintro rfl; rcases hx with hx | h | h | h <;> first | (revert hx; decide) | (revert h; decide))).congr
            rfl rfl rfl
        wp_step
        refine wp_trivSplit D0_sem hsA hsB hAB True.intro hok hmL htL hP.code hok'.ptnSize hs.lo hcc hs.hi hen'
          (by rw [ho13 _ (by scr) (by scr) (by scr) (by scr) (by scr) (by scr)]; exact hc1)
          (by rw [ho3 _ (by scr) (by scr) (by scr) (by scr) (by scr) (by scr), ho2 _ (by scr) (by scr)]
              exact hcell2)
          hc13 hc23 (pv := pv) (fun _ => ⟨hpt3, hpa3⟩) ?_
        intro le4 m4 aw4 hm4 ht4 hpp4 hu4 hk4 ho4
        have hTC : trivialCell L.level ctx.g[v0]! c en stc =
            trivialSplit L.level c en (c1 : Int) c2 stL := by
          rw [trivialCell_ne _ _ _ hce', hRs]
        have hcv4 := hcv3.unch hu4 (by
          rintro (h | h | h | h)
          · exact (hok.ne 2 4 (by omega)) h.symm
          · exact (hok.ne 3 4 (by omega)) h.symm
          · exact (hok.ne 4 5 (by omega)) h
          · exact (hok.ne 4 9 (by omega)) h)
        rw [← hTC] at hm4 ht4
        have hpsz := hok'.ptnSize
        have hF : (∀ j, en < j → (trivialCell L.level ctx.g[v0]! c en stc).ptn[j]! = stc.ptn[j]!) ∧
            (∀ i < n, (trivialCell L.level ctx.g[v0]! c en stc).ptn[i]! < 2147483648) ∧
            (trivialCell L.level ctx.g[v0]! c en stc).numcells ≤ stc.numcells + 1 ∧
            (trivialCell L.level ctx.g[v0]! c en stc).hint < n ∧
            (trivialCell L.level ctx.g[v0]! c en stc).maxpos = stc.maxpos ∧
            (trivialCell L.level ctx.g[v0]! c en stc).longcode < 2 ^ 62 := by
          rw [hTC]
          rcases trivialSplit_fields L.level c en (c1 : Int) c2 stL with
            heq | ⟨hA, hB, -, hmax, hnum, hptn, hhint, hcd⟩
          · rw [heq]
            exact ⟨fun _ _ => rfl, hP.small, Nat.le_succ _, hP.hint, rfl, hP.code⟩
          · have hlev := hok.levlt
            refine ⟨fun j hj => ?_, fun i hi => ?_, by rw [hnum]; exact Nat.le_refl _, ?_, hmax, by omega⟩
            · rw [hptn, Array.getElem!_set!_ne _ _ _ _ (by omega)]
            · rw [hptn]
              by_cases hi' : i = c2.toNat
              · subst hi'; rw [Array.getElem!_set!_self _ _ _ (by simp [stL]; omega)]; exact hlev
              · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi')]; exact hP.small i hi
            · rcases hhint with h | h | h <;> rw [h]
              · exact hP.hint
              · simp; omega
              · omega
        obtain ⟨hagr, hsm, hnum, hhint, hmax, hcd⟩ := hF
        have g4 : ∀ x, x ≠ idOf 705 → x ≠ idOf 706 → x ≠ dense.id.longcode → x ≠ dense.id.hint →
            x ≠ dense.id.c1 → x ≠ dense.id.c2 → x ≠ dense.id.labc1 → x ≠ dense.id.i → x ≠ idOf 703 →
            x ≠ idOf 704 →
            PTree.get x le4 = PTree.get x le1 := fun x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
          rw [ho4 x h1 h2 h3 h4, ho13 x h5 h6 h7 h8 h9 h10]
        -- relink
        refine wp_relinkT (c1 := c1) (c2 := c2) (nx := nx) (cell1 := c) (cell2 := en) (by omega) hcv4
          (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
              exact ht1.count)
          (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
              exact hc1)
          (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
              exact hcell2)
          (by rw [ho4 _ (by scr) (by scr) (by scr) (by scr)]; exact hc13)
          (by rw [ho4 _ (by scr) (by scr) (by scr) (by scr)]; exact hc23)
          (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
              exact hnext1)
          hcn hen' (by have := hs.le; have := hs.hi; have := hs.lo; omega)
          (by have := hs.le; have := hs.hi; have := hs.lo; omega) hnxn ?_
        intro le5 m5 p' v' hp5 hcv5 hu5 hk5 ho5 hyes hno
        have hm5 : Mem m5 L ctx (trivialCell L.level ctx.g[v0]! c en stc) aw4 :=
          Mem.setCnt hok hm4 hu5 hcv5
        have hT5 : Tmp le5 L (trivialCell L.level ctx.g[v0]! c en stc) :=
          ht4.temps fun x hx => ho5 x (by
            rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
        have hlist : CellList.PassL (fun j => dec (v' j)) (trivialCell L.level ctx.g[v0]! c en stc).ptn
            L.level n p' nx := by
          rw [hTC]
          by_cases hsplit : ((c : Int) ≤ c2 ∧ c1 ≤ en)
          · obtain ⟨hp', hv'⟩ := hyes hsplit
            rw [hp', hv']
            rcases trivialSplit_fields L.level c en (c1 : Int) c2 stL with
              heq | ⟨-, -, -, -, -, hptn, -, -⟩
            · exfalso
              have := congrArg RefineSt.numcells heq
              unfold trivialSplit at this
              simp only [Int.ofNat_eq_natCast] at this
              rw [if_pos (show c2 ≥ (c : Int) ∧ ((c1 : Nat) : Int) ≤ (en : Int) by omega)] at this
              split at this <;> (try split at this) <;> simp at this
            · rw [hptn]
              have hsp := hL.split hcn hendc (c2 := c2.toNat) (by omega) (by omega)
              rw [hnx, show c2.toNat + 1 = c1 by omega] at hsp
              rw [dec_upd (by omega), dec_upd (by omega)]
              exact hsp
          · obtain ⟨hp', hv'⟩ := hno hsplit
            rw [hp', hv']
            rw [trivialSplit_stop L.level c en c1 c2 stL hsplit]
            have hk := hL.keep hcn
            rw [hnx] at hk
            exact hk
        have hpa5 := (hpp4 rfl).unch hu5 fun h => (hok.ne 4 9 (by omega)) h.symm
        have hpt5 : PTree.get dense.id.posp le5 = some (.Vptr L.bB (pospOfs n)) := by
          rw [ho5 _ (by decide), g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact hpt1
        have hpo5 : PospOk (if (c : Int) ≤ c2 ∧ c1 ≤ en then
            upd (upd pv c (.Vint (ir c2))) c1 (.Vint (ir ((en : Nat) : Int))) else pv)
            (trivialCell L.level ctx.g[v0]! c en stc).ptn L.level n := by
          rw [hTC]
          by_cases hsplit : ((c : Int) ≤ c2 ∧ c1 ≤ en)
          · rw [if_pos hsplit]
            rcases trivialSplit_fields L.level c en (c1 : Int) c2 stL with
              heq | ⟨-, -, -, -, -, hptn, -, -⟩
            · exfalso
              have := congrArg RefineSt.numcells heq
              unfold trivialSplit at this
              simp only [Int.ofNat_eq_natCast] at this
              rw [if_pos (show c2 ≥ (c : Int) ∧ ((c1 : Nat) : Int) ≤ (en : Int) by omega)] at this
              split at this <;> (try split at this) <;> simp at this
            · rw [hptn]
              have := PospOk.split hpo hst hendc (k := c2.toNat) (by omega) (by omega)
              rw [show c2.toNat + 1 = c1 by omega, show ((c2.toNat : Nat) : Int) = c2 by omega] at this
              exact this
          · rw [if_neg hsplit, trivialSplit_stop L.level c en c1 c2 stL hsplit]
            exact hpo
        refine ⟨rfl, rfl, c, nx, _, hcnx, hnxn, rfl, ?_,
          { mem := ⟨aw4, hm5⟩
            unch := hP.unch.trans (hw3.trans ((hu4.mono fun _ h => by
              rcases h with h | h | h | h
              · exact .inr (.inl h)
              · exact .inr (.inr (.inl h))
              · exact .inr (.inr (.inr (.inr (.inl h))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))).trans
                (hu5.mono fun _ h => .inr (.inr (.inr (.inl h))))))
            keep := hP.keep.trans (hk3.trans (hk4.trans hk5))
            tmp := hT5
            gptr := by
              rw [ho5 _ (by decide), ho4 _ (by scr) (by scr) (by scr) (by scr),
                ho13 _ (by scr) (by scr) (by scr) (by scr) (by scr) (by scr), ho1 _ (by scr),
                ho0 _ (by decide)]
              exact hP.gptr
            pn := hnxn
            fuel := ⟨F', hF', by rw [goT_passGo]; exact hR⟩
            agree := fun j h1 h2 => by rw [hagr j (by omega)]; exact hP.agree j (by omega) h2
            ok := Hex.GraphIso.Nauty.trivialCell_stOk hok' hen'
            small := hsm
            nc := by have := hP.nc; omega
            hint := hhint
            maxpos := by rw [hmax]; exact hP.maxpos
            code := hcd }, ⟨p', v', hp5, hcv5, hlist⟩, _, hpt5, hpa5, hpo5⟩
        rw [ho5 _ (by decide), g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hnext1
    · rw [ite_eq_right (by simpa using hcn)]
      apply wp_break
      have hcn' : c = n := by omega
      subst hcn'
      obtain ⟨F, -, hR⟩ := hP.fuel
      rw [goT_ge _ _ _ _ _ _ hcn] at hR
      subst hR
      exact hQ le' m' ⟨hP, ⟨prev, cv, hprev, hcv, hL⟩, pv, hpt, hpa, hpo⟩
  · rintro v t e' le' m' ⟨rfl, rfl, c, nx, stc, hcx, hnx, rfl, hn2, hP, ⟨prev, cv, hprev, hcv, hL⟩,
      pv, hpt, hpa, hpo⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hn2]
    refine ⟨n - nx, by omega, by simp, rfl, nx, stc, rfl, temps_gss _ _ _, ?_⟩
    exact ⟨{ hP with
        tmp := hP.tmp.set _ (by scr)
        gptr := by rw [temps_gso _ _ (by scr)]; exact hP.gptr },
      ⟨prev, cv, by rw [temps_gso _ _ (by decide)]; exact hprev, hcv, hL⟩,
      pv, by rw [temps_gso _ _ (by decide)]; exact hpt, hpa, hpo⟩

/-! ## `refine_trivial` with the list -/

theorem wp_trivialBodyL (f : function) {n : Nat} {Q : Post}
    {le : temp_env} {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {split1 : Nat}
    (hok : Ok n L) (hm : Mem m L ctx st aw) (ht : Tmp le L st)
    (hi : StInv n L st) (hnc : st.numcells < n)
    (hs1 : PTree.get dense.id.split1 le = some (.Vint (ir split1))) (hsp : split1 < n)
    (hx : CntList L m st)
    (hQ : ∀ le' m', Done le' m' L ctx (refineTrivial ctx L.level split1 st) →
      CntList L m' (refineTrivial ctx L.level split1 st) →
      Unch m m' L.writes → Alloc.KeepA m m' → Wp xi ge f calleeRet Q empty_env le' m') :
    Wp xi ge f trivialBodyL Q empty_env le m := by
  have hn := hok.nlt
  have hok0 := hi.ok
  have hlsz : st.lab.size = n := hok0.labSize
  have hv0 : st.lab[split1]! < n := hok0.labOk split1 (by omega)
  have hle := eval_at (ge := ge) (e := empty_env) hm.lab (by omega) dense.id.lab ht.lab
    (tv dense.id.split1) split1 hsp hs1 rfl
  wp_step; wp_step; wp_step
  apply wp_set_eval
  have e1 : Exec.evalExpr ge empty_env le m (.Ecast (Set.pv dense.id.g) (tptr tulong)) =
      some (.Vptr L.bg L.gofs) := by simp only [Exec.evalExpr, ht.g, typeof, cop]
  have e3 : Exec.evalExpr ge empty_env le m (.Ecast (ix dense.id.lab (tv dense.id.split1)) tulong) =
      some (.Vlong (lr (st.lab[split1]! : Int))) := by
    rw [Exec.evalExpr, hle]
    simp only [ints, typeof, cop, cast_int_long_ir (a := (st.lab[split1]! : Int)) ⟨by omega, by omega⟩]
  obtain ⟨hmE, hmT⟩ := D0_sem.mE (e := empty_env) (le := le) (m := m) True.intro ht.m
  rw [Exec.evalExpr, e1, Exec.evalExpr, hmE, e3]
  have hMlt := hok.Mlt
  simp only [hmT]
  simp only [typeof, cop, Graph.mul_lr (show L.M < 2147483648 by omega)]
  rw [show ((L.M : Int) * (st.lab[split1]! : Int)) = ((L.M * st.lab[split1]! : Nat) : Int) by
    push_cast; rfl, Graph.add_ptrTo_long]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_pospE rfl find_naugraphBucket (hm.dB.ptr (by have := hok.capB; omega))
    (by rw [temps_gso _ _ (by decide)]; exact ht.n) (by omega)]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  wp_step; wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  have hR : Hex.GraphIso.Nauty.refineTrivial ctx L.level split1 st =
      Hex.GraphIso.Nauty.refineTrivialFast.go L.level ctx.g[st.lab[split1]!]! st.ptn n 0 st := by
    rw [refineTrivial_eq_fast]; rfl
  obtain ⟨⟨cv, hcv, hL⟩, pv, hpa, hpo⟩ := hx
  refine wp_cellLoopTL (scratch_of _ (by decide)) (scratch_of _ (by decide)) rfl rfl
    (st0 := st) (v0 := st.lab[split1]!) hok hv0 hok0
    ⟨{  mem := ⟨aw, hm⟩
        unch := Unch.refl _ _
        keep := Alloc.KeepA.refl _
        tmp := (((ht.set _ (by decide)).set _ (by decide)).set _ (by decide)).set _ (by decide)
        gptr := by
          rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]
        pn := Nat.zero_le _
        fuel := ⟨n, by omega, hR⟩
        agree := fun _ _ _ => rfl
        ok := hok0
        small := hi.ptnSmall
        nc := Nat.le_add_right _ _
        hint := hi.hint
        maxpos := hi.maxpos
        code := hi.code }, ⟨0, cv, by rw [temps_gso _ _ (by decide), temps_gss]; rfl, hcv,
          CellList.PassL.init hL⟩,
      pv, by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss], hpa, hpo⟩
    (by rw [temps_gss]; rfl) ?_
  rintro le' m' ⟨hP, ⟨prev, cv', -, hcv', hL'⟩, pv', -, hpa', hpo'⟩
  obtain ⟨aw', hm'⟩ := hP.mem
  exact hQ le' m' ⟨aw', hm', hP.tmp,
    { ok := hP.ok, ptnSmall := hP.small, ncSmall := by have := hP.nc; omega, hint := hP.hint,
      maxpos := hP.maxpos, code := hP.code }⟩ ⟨⟨cv', hcv', CellList.PassL.done (by omega) hL'⟩, pv', hpa', hpo'⟩
    hP.unch hP.keep

/-- `refine_trivial`'s specification: the pass is `refineTrivial`, the result packs its
`hint` and `longcode`, and `count` keeps the list of cells. -/
def trivialSpecL {n : Nat} (L : Loc) (ctx : Ctx n) (st : RefineSt n)
    (aw : Nat → Lib.Integers.int64) (split1 : Nat) : FunSpec where
  pre args m := args = trivialArgs L st split1 ∧ Ok n L ∧ Mem m L ctx st aw ∧ StInv n L st ∧
    st.numcells < n ∧ split1 < n ∧ CntList L m st
  post _ m t v m' := t = E0 ∧
    v = .Vlong (lr (((refineTrivial ctx L.level split1 st).hint * 32768 +
      (refineTrivial ctx L.level split1 st).longcode : Nat) : Int)) ∧
    (∃ aw', Mem m' L ctx (refineTrivial ctx L.level split1 st) aw') ∧
    StInv n L (refineTrivial ctx L.level split1 st) ∧ Unch m m' L.writes ∧ Alloc.KeepA m m' ∧
    CntList L m' (refineTrivial ctx L.level split1 st)

theorem refineTrivial_satisfiesL {n : Nat} (L : Loc) (ctx : Ctx n)
    (st : RefineSt n) (aw : Nat → Lib.Integers.int64) (split1 : Nat) :
    Satisfies xi ge (.Internal dense.fn.«naugraph:refine_trivial») (trivialSpecL L ctx st aw split1) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = trivialEntry L st split1 ∧ m = m₀) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, trivialEntry L st split1, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hok, hm, hi, hnc, hsp, hx⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [dense.fn.«naugraph:refine_trivial».fn_body_eq, callee_bodyL]
    have ht : Tmp (trivialEntry L st split1) L st := by
      constructor <;> rfl
    have hs1 : PTree.get dense.id.split1 (trivialEntry L st split1) = some (.Vint (ir split1)) := rfl
    have hhn := hok.nlt
    refine wp_trivialBodyL _ hok hm ht hi hnc hs1 hsp hx ?_
    intro le' m' ⟨aw', hm', ht', hi'⟩ hx' hu hk
    have hh := hi'.hint
    wp_step; wp_step
    apply wp_return_some (v := .Vlong (lr (((refineTrivial ctx L.level split1 st).hint * 32768 +
      (refineTrivial ctx L.level split1 st).longcode : Nat) : Int)))
    · simp only [Exec.evalExpr, ht'.hint, ht'.longcode, typeof, cop]
      rw [pack_eq (by omega)]
    · simp only [typeof, dense.fn.«naugraph:refine_trivial».fn_return_eq, cop]
      rfl
    · exact Nextelement.free_empty m'
    · exact ⟨rfl, rfl, ⟨aw', hm'⟩, hi', hu, hk, hx'⟩

/-- `refine`'s pass for a trivial splitting cell is HexGraphIso's `refineTrivial`, and keeps
the list of cells in `count`. -/
theorem wp_trivial : TrivialPass xi := by
  intro n Q le m L ctx st aw split1 hok hm ht hi hc hnc hs1 hsp hx hQ
  have hnl := hok.nlt
  have hMl := hok.Mlt
  wp_step; wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.refineTrivial Ptrofs.zero) (targs := trivialArgTys)
    (tres := tlong) (cc := cc_default) _ (trivialSpecL L ctx st aw split1)
    (refineTrivial_satisfiesL L ctx st aw split1) ?_ ?_ ?_ ?_ type_refineTrivial
    ⟨rfl, hok, hm, hi, hnc, hsp, hx.1⟩ ?_
  · rfl
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get dense.id.«naugraph:refine_trivial» (empty_env : env) = none from rfl,
      find_refineTrivial, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, ht.g, ht.lab, ht.ptn, ht.level, ht.numcells,
      ht.count, ht.active, ht.code, ht.m, ht.n, hs1, ht.longcode, ht.hint, ht.maxpos, typeof,
      cop, trivialArgs]
  · simp [Genv.find_funct, funct_refineTrivial]
  rintro t v m' ⟨rfl, rfl, ⟨aw', hm'⟩, hi', hu, hk, hx'⟩
  let st' := refineTrivial ctx L.level split1 st
  have hh : st'.hint < n := hi'.hint
  have hcode : st'.longcode < 32768 := refineTrivial_code ctx L.level split1 st hc
  have hp : st'.hint * 32768 + st'.longcode < 2 ^ 62 := by omega
  obtain ⟨hdiv, hmod⟩ := divs_mods_32768 hp
  have hq : (st'.hint * 32768 + st'.longcode) / 32768 = st'.hint := by omega
  have hr : (st'.hint * 32768 + st'.longcode) % 32768 = st'.longcode := by omega
  simp only [set_opttemp, seqPost, Post.after, E0_append]
  wp_step
  simp only [temps_gss]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, typeof, cop]
  rw [hdiv, hq, repr_unsigned_lr (by omega)]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, typeof, cop]
  rw [temps_gso _ _ (by decide), temps_gss]
  simp only [typeof, cop]
  rw [hmod, hr]
  refine hQ _ m' ⟨aw', hm', ?_, hi'⟩
    ⟨hx', by
      rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
        temps_gso _ _ (by decide)]
      exact hx.2.1, hx.2.2⟩
    hu hk
  refine ht.update (fun x hx => ?_) (temps_gss _ _ _)
    (by rw [temps_gso _ _ (by decide), temps_gss])
    (by
      rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
        temps_gso _ _ (by decide), refineTrivial_maxpos]
      exact ht.maxpos)
  simp only [args, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [temps_gso]

end NautyVerified.Proofs.Refine
