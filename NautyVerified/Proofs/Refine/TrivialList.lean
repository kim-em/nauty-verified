import NautyVerified.Proofs.Refine.TrivialCall
import NautyVerified.Proofs.Refine.Step
import NautyVerified.Proofs.Refine.Arr
import NautyVerified.Proofs.Refine.CntMem
import NautyVerified.Proofs.Refine.TrivModel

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
                (.Ssequence (swapLoopG DT)
                  (.Ssequence (trivSplitG DT (idOf 704) (idOf 703)) relinkT))))))))
    (sk (.Sset dense.id.«cell1» (tv dense.id.«next»)))

/-- `a->bucket + (n + 2)`. -/
abbrev pospT : expr :=
  .Ebinop .Oadd (afld dense.id.«bucket» (tptr tint))
    (.Ebinop .Oadd (tv dense.id.«n») (ci 2 tint) tint) (tptr tint)

/-- `refine_trivial`'s body after the loads. -/
abbrev trivialBodyL : statement :=
  .Ssequence
    (sk
      (.Sset dense.id.«gptr»
        (.Ebinop .Oadd
          (.Ecast (Set.pv dense.id.«g») (tptr tulong))
          (.Ebinop .Omul DT.mE (.Ecast (ix dense.id.«lab» (tv dense.id.«split1»)) tulong) tulong)
          (tptr tulong))))
    (.Ssequence (sk (.Sset dense.id.«posp» pospT))
      (.Ssequence (sk (.Sset dense.id.«prev» (ci 0 tint)))
        (.Ssequence (.Ssequence (sk (.Sset dense.id.«cell1» (ci 0 tint))) cellLoopTL) trivTail)))

theorem callee_bodyL : dense.body.refine_trivial = trivLoads trivialBodyL := rfl

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-! ## The footprint and the model -/

/-- `nv_triv_arg.hint`'s offset, as `locate` computes it. -/
abbrev ofs72 : ptrofs := Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72))

/-- `refine_trivial`'s regions in `refine`'s memory, in `RefineTrivial.regions`' order. -/
def trivLocs (L : Loc) (n : Nat) : List Hybrid.Footprint.Loc :=
  [⟨L.bg, L.gofs, 8 * L.M * n, false, true⟩, ⟨L.bl, L.lofs, 4 * n, true, false⟩,
   ⟨L.bp, L.pofs, 4 * n, true, false⟩, ⟨L.bn, L.nofs, 4, true, false⟩,
   ⟨L.bc, L.cofs, 4 * n, true, false⟩, ⟨L.ba, L.aofs, 8 * L.M, true, true⟩,
   ⟨Block.nvCellsArg, ofs72, 4, true, false⟩, ⟨L.bB, pospOfs n, 4 * n, true, false⟩]

/-- `trivLocs` with the struct's `hint` region `lh` (`trivLocs L n` is
`trivLocsAt ⟨Block.nvCellsArg, ofs72, 4, true, false⟩ L n`). -/
def trivLocsAt (lh : Hybrid.Footprint.Loc) (L : Loc) (n : Nat) : List Hybrid.Footprint.Loc :=
  [⟨L.bg, L.gofs, 8 * L.M * n, false, true⟩, ⟨L.bl, L.lofs, 4 * n, true, false⟩,
   ⟨L.bp, L.pofs, 4 * n, true, false⟩, ⟨L.bn, L.nofs, 4, true, false⟩,
   ⟨L.bc, L.cofs, 4 * n, true, false⟩, ⟨L.ba, L.aofs, 8 * L.M, true, true⟩,
   lh, ⟨L.bB, pospOfs n, 4 * n, true, false⟩]

theorem trivLocs_eq (L : Loc) (n : Nat) :
    trivLocs L n = trivLocsAt ⟨Block.nvCellsArg, ofs72, 4, true, false⟩ L n := rfl

theorem mem_labL {lh : Hybrid.Footprint.Loc} {L : Loc} {n : Nat} : (⟨L.bl, L.lofs, 4 * n, true, false⟩ : Hybrid.Footprint.Loc) ∈ trivLocsAt lh L n :=
  .tail _ (.head _)
theorem mem_cntL {lh : Hybrid.Footprint.Loc} {L : Loc} {n : Nat} : (⟨L.bc, L.cofs, 4 * n, true, false⟩ : Hybrid.Footprint.Loc) ∈ trivLocsAt lh L n :=
  .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

theorem trivLocs_sub {lh : Hybrid.Footprint.Loc} {L : Loc} {n : Nat} {b : block} {o : ptrofs} {len : Nat} {w : Bool}
    (hl : (⟨b, o, len, true, w⟩ : Hybrid.Footprint.Loc) ∈ trivLocsAt lh L n) :
    ∀ b' z, Hybrid.Footprint.InWritten [⟨b, o, len, true, w⟩] b' z →
      Hybrid.Footprint.InWritten (trivLocsAt lh L n) b' z :=
  Hybrid.Footprint.inWritten_sub hl (Int.le_refl _) (Int.le_refl _)

theorem splitLocs_sub {lh : Hybrid.Footprint.Loc} {L : Loc} {n : Nat} : ∀ b z, Hybrid.Footprint.InWritten (splitLocs L n) b z →
    Hybrid.Footprint.InWritten (trivLocsAt lh L n) b z := by
  rintro b z ⟨l, hl, hw, rfl, h1, h2⟩
  simp only [splitLocs, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨_, by simp [trivLocsAt], rfl, rfl, h1, h2⟩
  · exact ⟨⟨L.bn, L.nofs, 4, true, false⟩, by simp [trivLocsAt], rfl, rfl, h1, by simpa using h2⟩
  · exact ⟨_, by simp [trivLocsAt], rfl, rfl, h1, h2⟩
  · exact ⟨_, by simp [trivLocsAt], rfl, rfl, h1, h2⟩

/-- `count`'s values are the model's. -/
def CntRel (n : Nat) (v : Nat → val) (s : RefineTrivial.St) : Prop :=
  ∀ j < n, v j = .Vint (ir (s.count j)) ∧ -2147483648 ≤ s.count j ∧ s.count j < 2147483648

theorem CntRel.upd {n : Nat} {v : Nat → val} {s : RefineTrivial.St} (h : CntRel n v s) (c : Nat)
    (x : Int) (hx : -2147483648 ≤ x ∧ x < 2147483648) :
    CntRel n (upd v c (.Vint (ir x))) { s with count := RefineCells.upd s.count c x } := fun j hj => by
  by_cases e : j = c
  · subst e; simp only [NautyVerified.Logic.upd, RefineCells.upd, ite_true]; exact ⟨by simp, hx⟩
  · simp only [NautyVerified.Logic.upd, RefineCells.upd, e, ite_false]; exact h j hj

theorem CntRel.next {n : Nat} {v : Nat → val} {s : RefineTrivial.St} (h : CntRel n v s) {c nx : Nat}
    (hc : c < n) (hv : v c = .Vint (ir (nx : Int))) (hnx : nx < 2147483648) : s.count c = nx := by
  obtain ⟨h1, h2, h3⟩ := h c hc
  rw [h1] at hv
  have := congrArg (fun x : val => match x with | .Vint i => (bv32 i).toInt | _ => 0) hv
  simp only [toInt_ir (a := s.count c) ⟨h2, h3⟩, toInt_ir (a := (nx : Int)) ⟨by omega, by omega⟩] at this
  exact this

/-- `posp`'s values are the model's ends `p`. -/
def PospRel (n : Nat) (v : Nat → val) (p : Nat → Int) : Prop :=
  ∀ j < n, v j = .Vint (ir (p j)) ∧ -2147483648 ≤ p j ∧ p j < 2147483648

theorem PospRel.upd {n : Nat} {v : Nat → val} {p : Nat → Int} (h : PospRel n v p) (c : Nat)
    (x : Int) (hx : -2147483648 ≤ x ∧ x < 2147483648) :
    PospRel n (upd v c (.Vint (ir x))) (RefineCells.upd p c x) := fun j hj => by
  by_cases e : j = c
  · subst e; simp only [NautyVerified.Logic.upd, RefineCells.upd, ite_true]; exact ⟨by simp, hx⟩
  · simp only [NautyVerified.Logic.upd, RefineCells.upd, e, ite_false]; exact h j hj

/-- `bucket`'s count part `[0, n + 2)` and its upper half `posp` hold `int`s. -/
def BucketInts (n : Nat) (L : Loc) (m : mem) : Prop :=
  (∃ v : Nat → Lib.Integers.int, ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (v i)) (n + 2)) ∧
  (∃ v : Nat → Lib.Integers.int, ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n)))
    (fun i => .Vint (v i)) n)

/-- `cell2 = posp[cell1]`. -/
theorem wp_pospLoad {f : function} {Q : Post} {le : temp_env} {m : mem} {b : block}
    {n c en : Nat} {pv : Nat → val}
    (hpa : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned (pospOfs n))) pv n) (hn : n < 2147483648)
    (hpt : PTree.get dense.id.posp le = some (.Vptr b (pospOfs n)))
    (hy : PTree.get dense.id.cell1 le = some (.Vint (ir c))) (hc : c < n)
    (hv : pv c = .Vint (ir (en : Int)))
    (hQ : ∀ le', PTree.get dense.id.cell2 le' = some (.Vint (ir en)) →
      (∀ z, z ≠ dense.id.cell2 → PTree.get z le' = PTree.get z le) → Q.normal E0 empty_env le' m) :
    Wp xi ge f (sk (pospLoad dense.id.«cell2» dense.id.«cell1»)) Q empty_env le m := by
  wp_step; wp_step
  apply wp_set_eval
  rw [eval_atV hpa hn dense.id.posp hpt (tv dense.id.cell1) c hc hy rfl, hv]
  exact hQ _ (temps_gss _ _ _) fun z hz => temps_gso _ _ hz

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
      Hybrid.Footprint.AgreesB m [⟨L.bc, L.cofs, 4 * n, true, false⟩] m' →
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
    hQ le1 m cell1 v hp1 harr (Unch.refl _ _) (Alloc.KeepA.refl _) (Hybrid.Footprint.AgreesB.refl _ _) ho1
      (fun h' => absurd h' h)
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
      refine wp_storeVA harr (by omega) dense.id.count hcnt1 (tv dense.id.c1) c1 (by omega) (ec1 _) rfl
        (tv dense.id.next) nx (enext _) rfl ?_
      intro m1 ha1 hu1 hk1 hg1
      wp_step; wp_step; wp_step
      refine wp_storeVA ha1 (by omega) dense.id.count hcnt1 (tv dense.id.cell1) cell1 h1n (ecell1 _) rfl
        (tv dense.id.c1) c1 (ec1 _) rfl ?_
      intro m2 ha2 hu2 hk2 hg2
      wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, ho1 _ (by decide : dense.id.c1 ≠ dense.id.prev), hc1]
      refine hQ _ m2 c1 _ (temps_gss _ _ _) ha2 (hu1.trans hu2) (hk1.trans hk2) (hg1.trans hg2)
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
valid before `p` with `prev` the last listed start, and from `p` on; `posp` holds the
model's ends, each cell's end (`RefineCells.PospI`); `bucket`'s count part holds `lv`. -/
def PassInvL (lh : Hybrid.Footprint.Loc) {n : Nat} (lb le : temp_env) (m0 m : mem) (L : Loc) (ctx : Ctx n)
    (st0 : RefineSt n) (v0 : Nat) (R : RefineSt n) (p : Nat) (stc : RefineSt n)
    (P : RefineTrivial.Par) (gr : Nat → BitVec 64) (sF : RefineTrivial.St)
    (lv : Nat → Lib.Integers.int) : Prop :=
  PassInv lb le m0 m L ctx st0 v0 R p stc ∧ Hybrid.Footprint.AgreesB m0 (trivLocsAt lh L n) m ∧
  ∃ (prev : Nat) (v : Nat → val), PTree.get dense.id.prev le = some (.Vint (ir prev)) ∧
    ArrayAt m .Mint32 L.bc L.cb v n ∧ IntArr v ∧
    CellList.PassL (fun j => dec (v j)) stc.ptn L.level n prev p ∧
    ∃ (s : RefineTrivial.St) (K : Nat), RefineTrivial.Corr L.M s stc ∧ CntRel n v s ∧
      RefineTrivial.cells P gr K p prev s = some sF ∧
      PTree.get dense.id.posp le = some (.Vptr L.bB (pospOfs n)) ∧
      (∃ pv, ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) pv n ∧
        PospRel n pv s.posp) ∧
      RefineCells.PospI s.posp stc.ptn L.level n ∧
      ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (lv i)) (n + 2)

theorem goT_passGo {n : Nat} (level : Nat) (gRow : VSet n) (ptn0 : Array Nat) (F c : Nat)
    (st : RefineSt n) :
    Hex.GraphIso.Nauty.refineTrivialFast.go level gRow ptn0 F c st =
      CellList.passGo (trivialCell level gRow) ptn0 level n F c st :=
  CellList.trivialGo_eq level gRow ptn0 F c st

theorem wp_cellLoopTL {tA tB : Common.AST.ident} (hsA : Scratch tA) (hsB : Scratch tB)
    (hA : tA = idOf 704) (hB : tB = idOf 703) {lh : Hybrid.Footprint.Loc}
    {f : function} {Q : Post} {le : temp_env} {m0 m : mem}
    {n : Nat} {L : Loc} {ctx : Ctx n} {st0 : RefineSt n} {v0 : Nat} {R stc : RefineSt n}
    {lb : temp_env} {P : RefineTrivial.Par} {gr : Nat → BitVec 64} {sF : RefineTrivial.St}
    (hPN : P.n = n) (hPL : P.level = (L.level : Int)) (hgr : SetRep gr L.M ctx.g[v0]!)
    (hok : Ok n L) (hv0 : v0 < n) (hok0 : Hex.GraphIso.Nauty.StOk n L.level st0)
    {lv : Nat → Lib.Integers.int}
    (hI : PassInvL lh lb le m0 m L ctx st0 v0 R 0 stc P gr sF lv)
    (hc : PTree.get dense.id.cell1 le = some (.Vint (ir (0 : Nat))))
    (hQ : ∀ le' m', PassInvL lh lb le' m0 m' L ctx st0 v0 R n R P gr sF lv →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f cellLoopTL Q empty_env le m := by
  subst hA hB
  have hAB : idOf 704 ≠ idOf 703 := by decide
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
      PassInvL lh lb le' m0 m' L ctx st0 v0 R c stc P gr sF lv
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c nx stc, c < nx ∧ nx ≤ n ∧ v = n - c ∧
      PTree.get dense.id.next le' = some (.Vint (ir nx)) ∧
      PassInvL lh lb le' m0 m' L ctx st0 v0 R nx stc P gr sF lv
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := n - 0) ⟨rfl, rfl, 0, stc, rfl, hc, hI⟩
  · rintro v t e' le' m' ⟨rfl, rfl, c, stc, rfl, hc, hP, hag, prev, cv, hprev, hcv, hiv, hL, s, K, hcr,
      hcs, hK, hpt, ⟨pv, hpa, hpr⟩, hpI, hlv⟩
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
      have hsc : s.count c = nx := hcs.next hcn hvc (by omega)
      have hPc : c < P.n := by rw [hPN]; exact hcn
      obtain ⟨K', rfl⟩ := model_fuel hPc hK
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
      have ht0 : TmpB lb le0 L stc := ht.temps fun x hx => ho0 x (by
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
      -- cell2 = posp[cell1], the model's end
      have hst : CellList.Start stc.ptn L.level c := hL.start
      have hme : s.posp c = (en : Int) := by
        obtain ⟨h0, hie⟩ := hpI.isEnd hcn hst
        have := hie.unique hendc
        omega
      have hpvc : pv c = .Vint (ir (en : Int)) := by rw [(hpr c hcn).1, hme]
      wp_step
      refine wp_pospLoad hpa (by omega) (by rw [ho0 _ (by decide)]; exact hpt) hc0 hcn hpvc ?_
      intro le1 hcell2 ho1
      have hpt1 : PTree.get dense.id.posp le1 = some (.Vptr L.bB (pospOfs n)) := by
        rw [ho1 _ (by decide), ho0 _ (by decide)]; exact hpt
      have hc1 : PTree.get dense.id.cell1 le1 = some (.Vint (ir c)) := by
        rw [ho1 _ (by scr)]; exact hc0
      have hnext1 : PTree.get dense.id.next le1 = some (.Vint (ir nx)) := by
        rw [ho1 _ (by decide)]; exact hnext0
      have hprev1 : PTree.get dense.id.prev le1 = some (.Vint (ir prev)) := by
        rw [ho1 _ (by decide), ho0 _ (by decide)]; exact hprev
      have ht1 : TmpB lb le1 L stc := ht0.temps fun x hx => ho1 x (by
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
        have hJ : ∀ le2 m2, PassInv lb le2 m0 m2 L ctx st0 v0 R nx stc →
            Hybrid.Footprint.AgreesB m0 (trivLocsAt lh L n) m2 →
            (∃ (prev : Nat) (v : Nat → val), PTree.get dense.id.prev le2 = some (.Vint (ir prev)) ∧
              ArrayAt m2 .Mint32 L.bc L.cb v n ∧ IntArr v ∧
              CellList.PassL (fun j => dec (v j)) stc.ptn L.level n prev nx ∧
              ∃ (s : RefineTrivial.St) (K : Nat), RefineTrivial.Corr L.M s stc ∧ CntRel n v s ∧
                RefineTrivial.cells P gr K nx prev s = some sF ∧
                PTree.get dense.id.posp le2 = some (.Vptr L.bB (pospOfs n)) ∧
                (∃ pv, ArrayAt m2 .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) pv n ∧
                  PospRel n pv s.posp) ∧
                RefineCells.PospI s.posp stc.ptn L.level n ∧
                ArrayAt m2 .Mint32 L.bB 0 (fun i => .Vint (lv i)) (n + 2)) →
            PTree.get dense.id.next le2 = some (.Vint (ir nx)) →
            J (n - c) E0 empty_env le2 m2 := fun le2 m2 h1 hg h2 h3 =>
          ⟨rfl, rfl, c, nx, stc, hcnx, hnxn, rfl, h3, h1, hg, h2⟩
        have hms := model_single hPc hsc hcnx hme hK
        have hPn : ∀ le2 m2, TmpB lb le2 L stc → (∃ aw, Mem m2 L ctx stc aw) →
            Unch m0 m2 L.writesC → Alloc.KeepA m0 m2 →
            PTree.get dense.id.gptr le2 = PTree.get dense.id.gptr le' →
            PassInv lb le2 m0 m2 L ctx st0 v0 R nx stc := fun le2 m2 h1 h2 h3 h4 h5 =>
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
            hag ⟨0, cv, hprev1, hcv, hiv, hk, s, K', hcr, hcs, by simpa using hms, hpt1, ⟨pv, hpa, hpr⟩,
              hpI, hlv⟩ hnext1
        · -- unlink the singleton `c`
          wp_step; wp_step; wp_step
          apply wp_if_eval
          simp only [Exec.evalExpr, hc1, typeof, cop]
          rw [show Lib.Integers.Int.repr (zOfInt 0) = ir ((0 : Nat) : Int) from rfl,
            ir_eq (a := (c : Int)) (b := ((0 : Nat) : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
          rw [ite_eq_left (by simp; omega)]
          wp_step; wp_step
          refine wp_storeVA hcv (by omega) dense.id.count ht1.count (tv dense.id.prev) prev (by omega)
            hprev1 rfl (tv dense.id.next) nx hnext1 rfl ?_
          intro m2 hcv2 hu2 hk2 hg2
          apply wp_continue
          have hpru := hL.prune hcn hc0' hsing
          rw [hnx, ← dec_upd (by omega)] at hpru
          have hcB : L.bB ≠ L.bc := hok.ne 4 9 (by omega) |>.symm
          exact hJ le1 m2 (hPn le1 m2 ht1 ⟨aw, Mem.setCnt hok hm hu2 hcv2⟩
              (hP.unch.trans (hu2.mono fun _ h => .inr (.inl h))) (hP.keep.trans hk2)
              (by rw [ho1 _ (by decide), ho0 _ (by decide)]))
            (hag.then hg2 (trivLocs_sub mem_cntL))
            ⟨prev, _, hprev1, hcv2, hiv.upd _ _, hpru, _, K', RefineTrivial.corr_count hcr _,
              hcs.upd prev nx ⟨by omega, by omega⟩, by rw [ite_eq_right hc0'] at hms; exact hms,
              hpt1, ⟨pv, hpa.unch hu2 hcB, hpr⟩, hpI, hlv.unch hu2 hcB⟩ hnext1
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
        wp_step
        refine wp_swap DT_sem (v := v0) True.intro hm.graph hv0 hok.Mlt hok.nM hm.bit (hok.ne 0 1 (by omega))
          (hok.ne 1 16 (by omega)).symm rfl hm.lab hlsz (fun j hj => hok'.labOk j (by omega))
          (Nat.le_of_lt hlt) hen'
          (by rw [ho2 _ (by scr) (by scr), ho1 _ (by scr), ho0 _ (by decide)]; exact hP.gptr)
          (by rw [ho2 _ (by scr) (by scr)]; exact ht1.lab)
          (by rw [← hle2, temps_gso _ _ (by scr), temps_gss])
          (by rw [← hle2, temps_gss]) ?_
        intro le3 m3 lab' c1 c2 hRs harr3 hu3 hk3 hag3 hs hcc hc13 hc23 ho3
        obtain ⟨s', hcr', hcnt', hpos', hyes', hno'⟩ :=
          model_cell hgr hcr hok' hPN hPL hlt hen' hsc hcnx hme hRs hK
        have ho13 : ∀ x, x ≠ dense.id.c1 → x ≠ dense.id.c2 → x ≠ dense.id.labc1 →
            PTree.get x le3 = PTree.get x le1 := fun x h1 h2 h3 => by
          rw [ho3 x h1 h2 h3, ho2 x h1 h2]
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
        have hlv3 := hlv.unch hu3 (nl 9 (by omega) (by simp [Loc.blocks]))
        have hpt3 : PTree.get dense.id.posp le3 = some (.Vptr L.bB (pospOfs n)) := by
          rw [ho13 _ (by decide) (by decide) (by decide)]; exact hpt1
        have htL : TmpB lb le3 L stL := (ht1.temps fun x hx => ho13 x
          (by rintro rfl; rcases hx with hx | h | h | h <;> first | (revert hx; decide) | (revert h; decide))
          (by rintro rfl; rcases hx with hx | h | h | h <;> first | (revert hx; decide) | (revert h; decide))
          (by rintro rfl; rcases hx with hx | h | h | h <;> first | (revert hx; decide) | (revert h; decide))).congr
            rfl rfl rfl
        wp_step
        refine wp_trivSplit DT_sem hsA hsB hAB True.intro hok hmL htL hP.code hok'.ptnSize hs.lo hcc hs.hi hen'
          (by rw [ho13 _ (by scr) (by scr) (by scr)]; exact hc1)
          (by rw [ho3 _ (by scr) (by scr) (by scr), ho2 _ (by scr) (by scr)]; exact hcell2)
          hc13 hc23 (pv := pv) (lv := fun i => .Vint (lv i)) (fun _ => ⟨hpt3, hpa3, hlv3⟩) ?_
        intro le4 m4 aw4 hm4 ht4 hpp4 hu4 hk4 hag4 ho4
        obtain ⟨hpa4, hlv4⟩ := hpp4 rfl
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
        have g4 : ∀ x, x ≠ idOf 703 → x ≠ idOf 704 → x ≠ dense.id.longcode → x ≠ dense.id.hint →
            x ≠ dense.id.c1 → x ≠ dense.id.c2 → x ≠ dense.id.labc1 →
            PTree.get x le4 = PTree.get x le1 := fun x h1 h2 h3 h4 h5 h6 h7 => by
          rw [ho4 x h1 h2 h3 h4, ho13 x h5 h6 h7]
        -- relink
        refine wp_relinkT (c1 := c1) (c2 := c2) (nx := nx) (cell1 := c) (cell2 := en) (by omega) hcv4
          (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
              exact ht1.count)
          (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
              exact hc1)
          (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
              exact hcell2)
          (by rw [ho4 _ (by scr) (by scr) (by scr) (by scr)]; exact hc13)
          (by rw [ho4 _ (by scr) (by scr) (by scr) (by scr)]; exact hc23)
          (by rw [g4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];
              exact hnext1)
          hcn hen' (by have := hs.le; have := hs.hi; have := hs.lo; omega)
          (by have := hs.le; have := hs.hi; have := hs.lo; omega) hnxn ?_
        intro le5 m5 p' v' hp5 hcv5 hu5 hk5 hag5 ho5 hyes hno
        have hm5 : Mem m5 L ctx (trivialCell L.level ctx.g[v0]! c en stc) aw4 :=
          Mem.setCnt hok hm4 hu5 hcv5
        have hT5 : TmpB lb le5 L (trivialCell L.level ctx.g[v0]! c en stc) :=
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
              rw [ite_eq_left (show c2 ≥ (c : Int) ∧ ((c1 : Nat) : Int) ≤ (en : Int) by omega)] at this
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
        refine ⟨rfl, rfl, c, nx, _, hcnx, hnxn, rfl, ?_,
          { mem := ⟨aw4, hm5⟩
            unch := hP.unch.trans ((hu3.mono fun _ h => .inl (.inl h)).trans ((hu4.mono fun _ h => by
              rcases h with h | h | h | h
              · exact .inl (.inr (.inl h))
              · exact .inl (.inr (.inr (.inl h)))
              · exact .inl (.inr (.inr (.inr h)))
              · exact .inr (.inr h)).trans
                (hu5.mono fun _ h => .inr (.inl h))))
            keep := hP.keep.trans (hk3.trans (hk4.trans hk5))
            tmp := hT5
            gptr := by
              rw [ho5 _ (by decide), ho4 _ (by scr) (by scr) (by scr) (by scr),
                ho13 _ (by scr) (by scr) (by scr), ho1 _ (by scr), ho0 _ (by decide)]
              exact hP.gptr
            pn := hnxn
            fuel := ⟨F', hF', by rw [goT_passGo]; exact hR⟩
            agree := fun j h1 h2 => by rw [hagr j (by omega)]; exact hP.agree j (by omega) h2
            ok := Hex.GraphIso.Nauty.trivialCell_stOk hok' hen'
            small := hsm
            nc := by have := hP.nc; omega
            hint := hhint
            maxpos := by rw [hmax]; exact hP.maxpos
            code := hcd },
          ((hag.then hag3 (trivLocs_sub mem_labL)).then hag4 splitLocs_sub).then hag5
            (trivLocs_sub mem_cntL), p', v', hp5, hcv5, ?_, hlist, ?_⟩
        · rw [ho5 _ (by decide), g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)]
          exact hnext1
        · by_cases hsplit : ((c : Int) ≤ c2 ∧ c1 ≤ en)
          · rw [(hyes hsplit).2]; exact (hiv.upd _ _).upd _ _
          · rw [(hno hsplit).2]; exact hiv
        · have hcs' : CntRel n cv s' := by intro j hj; rw [hcnt']; exact hcs j hj
          have hcB : L.bB ≠ L.bc := hok.ne 4 9 (by omega) |>.symm
          have hpt5 : PTree.get dense.id.posp le5 = some (.Vptr L.bB (pospOfs n)) := by
            rw [ho5 _ (by decide), g4 _ (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)]
            exact hpt1
          have hlv5 := hlv4.unch hu5 hcB
          have hpa5 := hpa4.unch hu5 hcB
          by_cases hsplit : ((c : Int) ≤ c2 ∧ c1 ≤ en)
          · obtain ⟨hp', hv'⟩ := hyes hsplit
            rw [hp', hv']
            have hsp' : NautyVerified.RefineTrivial.Splits c en c1 c2 :=
              ⟨hsplit.1, by exact_mod_cast hsplit.2⟩
            rw [ite_eq_left hsplit] at hpa5
            have e2 : (c2 : Int) = ((c2.toNat : Nat) : Int) := by omega
            have hpI' : RefineCells.PospI s'.posp (trivialCell L.level ctx.g[v0]! c en stc).ptn
                L.level n := by
              rw [hTC, hpos', ite_eq_left hsp']
              rcases trivialSplit_fields L.level c en (c1 : Int) c2 stL with
                heq | ⟨-, -, -, -, -, hptn, -, -⟩
              · exfalso
                have := congrArg RefineSt.numcells heq
                unfold trivialSplit at this
                simp only [Int.ofNat_eq_natCast] at this
                rw [ite_eq_left (show c2 ≥ (c : Int) ∧ ((c1 : Nat) : Int) ≤ (en : Int) by omega)] at this
                split at this <;> (try split at this) <;> simp at this
              · rw [hptn]
                have := hpI.split hst hendc (k := c2.toNat) (by omega) (by omega)
                rw [← e2, show c2.toNat + 1 = c1 by omega] at this
                exact this
            exact ⟨_, K', RefineTrivial.corr_count hcr' _,
              (hcs'.upd c1 nx ⟨by omega, by omega⟩).upd c c1 ⟨by omega, by omega⟩,
              hyes' hsp', hpt5,
              ⟨_, hpa5, by
                rw [show ({ s' with count := RefineCells.upd (RefineCells.upd s'.count c1 nx) c c1 } :
                    RefineTrivial.St).posp = s'.posp from rfl, hpos', ite_eq_left hsp']
                exact (hpr.upd c c2 ⟨by omega, by omega⟩).upd c1 en ⟨by omega, by omega⟩⟩,
              hpI', hlv5⟩
          · obtain ⟨hp', hv'⟩ := hno hsplit
            rw [hp', hv']
            have hsp' : ¬ NautyVerified.RefineTrivial.Splits c en c1 c2 :=
              fun h => hsplit ⟨h.1, by exact_mod_cast h.2⟩
            rw [ite_eq_right hsplit] at hpa5
            exact ⟨s', K', hcr', hcs', hno' hsp', hpt5, ⟨pv, hpa5, by rw [hpos', ite_eq_right hsp']; exact hpr⟩,
              by rw [hpos', ite_eq_right hsp', hTC, trivialSplit_stop L.level c en c1 c2 stL hsplit]; exact hpI,
              hlv5⟩
    · rw [ite_eq_right (by simpa using hcn)]
      apply wp_break
      have hcn' : c = n := by omega
      subst hcn'
      obtain ⟨F, -, hR⟩ := hP.fuel
      rw [goT_ge _ _ _ _ _ _ hcn] at hR
      subst hR
      exact hQ le' m' ⟨hP, hag, prev, cv, hprev, hcv, hiv, hL, s, K, hcr, hcs, hK, hpt, ⟨pv, hpa, hpr⟩,
        hpI, hlv⟩
  · rintro v t e' le' m' ⟨rfl, rfl, c, nx, stc, hcx, hnx, rfl, hn2, hP, hag, prev, cv, hprev, hcv, hiv,
      hL, s, K, hcr, hcs, hK, hpt, hpp, hpI, hlv⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hn2]
    refine ⟨n - nx, by omega, by simp, rfl, nx, stc, rfl, temps_gss _ _ _, ?_⟩
    exact ⟨{ hP with
        tmp := hP.tmp.set _ (by scr)
        gptr := by rw [temps_gso _ _ (by scr)]; exact hP.gptr },
      hag, prev, cv, by rw [temps_gso _ _ (by decide)]; exact hprev, hcv, hiv, hL, s, K, hcr, hcs, hK,
      by rw [temps_gso _ _ (by decide)]; exact hpt, hpp, hpI, hlv⟩

/-! ## `refine_trivial` with the list -/

/-- `a->bucket + (n + 2)`, for `a` pointing at a struct at `(bN, oN)`. -/
theorem eval_pospT {le : temp_env} {m : mem} {n : Nat} {b bN : block} {oN : ptrofs}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 88 < 2 ^ 64)
    (ha : PTree.get dense.id.a le = some (.Vptr bN oN))
    (hB : Mem.load .Mint64 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 48)) = some (.Vptr b Ptrofs.zero))
    (hn : PTree.get dense.id.n le = some (.Vint (ir n))) (hnl : n < 1073741824) :
    Exec.evalExpr ge empty_env le m pospT = some (.Vptr b (pospOfs n)) := by
  rw [pospT, Exec.evalExpr, eval_afldAt ha (fieldT_bucketAt _ _) (k := 48) (by omega) rfl hB]
  simp only [tv, Exec.evalExpr, hn, typeof, cop, ir_add]
  have := add_ptrTo Ptrofs.zero (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) (n + 2) (by omega)
  rw [show ((n : Int) + 2) = ((n + 2 : Nat) : Int) by push_cast; rfl, this]
  rfl

theorem wp_trivialBodyL (f : function) {n : Nat} {Q : Post} {lh : Hybrid.Footprint.Loc}
    {bN : block} {oN : ptrofs} (hfit : intOfZ (Ptrofs.unsigned oN) + 88 < 2 ^ 64)
    {le0 le : temp_env} {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {split1 : Nat}
    (hok : Ok n L) (hm : Mem m L ctx st aw) (ht : TmpB le0 le L st)
    (hi : StInv n L st) (hnc : st.numcells < n)
    (hs1 : PTree.get dense.id.split1 le = some (.Vint (ir split1))) (hsp : split1 < n)
    (hx : CntList L m st) (hbk : BucketInts n L m)
    (ha : PTree.get dense.id.a le = some (.Vptr bN oN))
    (hB : Mem.load .Mint64 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 48)) = some (.Vptr L.bB Ptrofs.zero))
    {P : RefineTrivial.Par} {gr : Nat → BitVec 64} {s0 sF : RefineTrivial.St}
    (hPN : P.n = n) (hPL : P.level = (L.level : Int)) (hgr : SetRep gr L.M ctx.g[st.lab[split1]!]!)
    (hcr0 : RefineTrivial.Corr L.M s0 st)
    (hcs0 : ∀ v, ArrayAt m .Mint32 L.bc L.cb v n → CntRel n v s0)
    (hps0 : ∀ v, ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) v n →
      PospRel n v s0.posp)
    (hpI0 : RefineCells.PospI s0.posp st.ptn L.level n)
    (hrun : RefineTrivial.cells P gr (n + 1) 0 0 s0 = some sF)
    (hQ : ∀ le' m', (∃ aw', Mem m' L ctx (refineTrivial ctx L.level split1 st) aw') →
      TmpB le0 le' L (refineTrivial ctx L.level split1 st) →
      StInv n L (refineTrivial ctx L.level split1 st) →
      CntList L m' (refineTrivial ctx L.level split1 st) → BucketInts n L m' →
      Unch m m' L.writesC → Alloc.KeepA m m' →
      Hybrid.Footprint.AgreesB m (trivLocsAt lh L n) m' →
      RefineTrivial.Corr L.M sF (refineTrivial ctx L.level split1 st) →
      (∃ v, ArrayAt m' .Mint32 L.bc L.cb v n ∧ CntRel n v sF) →
      (∃ v, ArrayAt m' .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) v n ∧
        PospRel n v sF.posp) →
      Wp xi ge f trivTail Q empty_env le' m') :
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
  obtain ⟨hmE, hmT⟩ := DT_sem.mE (e := empty_env) (le := le) (m := m) True.intro ht.m
  rw [Exec.evalExpr, e1, Exec.evalExpr, hmE, e3]
  have hMlt := hok.Mlt
  simp only [hmT]
  simp only [typeof, cop, Graph.mul_lr (show L.M < 2147483648 by omega)]
  rw [show ((L.M : Int) * (st.lab[split1]! : Int)) = ((L.M * st.lab[split1]! : Nat) : Int) by
    push_cast; rfl, Graph.add_ptrTo_long]
  -- posp = a->bucket + (n + 2)
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_pospT hfit (by rw [temps_gso _ _ (by decide)]; exact ha) hB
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
  obtain ⟨⟨cv, hcv, hiv, hL⟩, ⟨pv, hpv, -⟩, hcap⟩ := hx
  obtain ⟨⟨lv, hlv⟩, -⟩ := hbk
  refine wp_cellLoopTL (scratch_of _ (by decide)) (scratch_of _ (by decide)) rfl rfl (lh := lh)
    (st0 := st) (v0 := st.lab[split1]!) hPN hPL hgr hok hv0 hok0
    ⟨{  mem := ⟨aw, hm⟩
        unch := Unch.refl _ _
        keep := Alloc.KeepA.refl _
        tmp := (((ht.set _ (by decide)).set _ (by decide)).set _ (by decide)).set _ (by decide)
        gptr := by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
          temps_gss]
        pn := Nat.zero_le _
        fuel := ⟨n, by omega, hR⟩
        agree := fun _ _ _ => rfl
        ok := hok0
        small := hi.ptnSmall
        nc := Nat.le_add_right _ _
        hint := hi.hint
        maxpos := hi.maxpos
        code := hi.code }, Hybrid.Footprint.AgreesB.refl _ _, 0, cv,
      by rw [temps_gso _ _ (by decide), temps_gss]; rfl, hcv, hiv, CellList.PassL.init hL,
      s0, n + 1, hcr0, hcs0 cv hcv, hrun,
      by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss],
      ⟨pv, hpv, hps0 pv hpv⟩, hpI0, hlv⟩
    (by rw [temps_gss]; rfl) ?_
  rintro le' m' ⟨hP, hag, prev, cv', -, hcv', hiv', hL', s, K, hcr, hcs, hK, -, ⟨pv', hpa', hpr'⟩,
    hpI', hlv'⟩
  obtain rfl := model_done (by rw [hPN]; omega) hK
  have hsz : (refineTrivial ctx L.level split1 st).ptn.size < 2147483648 := by
    rw [hP.ok.ptnSize]; omega
  exact hQ le' m' hP.mem hP.tmp
    { ok := hP.ok, ptnSmall := hP.small, ncSmall := by have := hP.nc; omega, hint := hP.hint,
      maxpos := hP.maxpos, code := hP.code }
    ⟨⟨cv', hcv', hiv', CellList.PassL.done (by omega) hL'⟩,
      ⟨pv', hpa', (RefineCells.pospOk_iff hsz (fun c hc => (hpr' c hc).1)
        (fun c hc => (hpr' c hc).2)).2 hpI'⟩, hcap⟩
    ⟨⟨lv, hlv'⟩, ⟨fun i => ir (sF.posp i), hpa'.congr fun i hi => (hpr' i hi).1⟩⟩
    hP.unch hP.keep hag hcr ⟨cv', hcv', hcs⟩ ⟨pv', hpa', hpr'⟩

local notation "N" => Block.nvCellsArg

/-- `refine_trivial`'s specification, as `refine`'s call uses it: called on `nv_triv_arg`
holding `refine`'s state (`trivFields`), with `nv_arg` writable, the function returns the
pass `refineTrivial`'s code and leaves its `hint` in the struct (offset 72); memory holds
the pass's state, `count` keeps the list of cells, and only the pass's blocks and the
struct's changed. -/
def trivSpec {n : Nat} (L : Loc) (ctx : Ctx n) (st : RefineSt n)
    (aw : Nat → Lib.Integers.int64) (split1 : Nat) : FunSpec where
  pre args m := args = [.Vptr N Ptrofs.zero] ∧ FieldsAt m (trivFields L st split1) ∧
    CellsOk m ∧ Ok n L ∧ Mem m L ctx st aw ∧ StInv n L st ∧ st.numcells < n ∧ split1 < n ∧
    CntList L m st ∧ BucketInts n L m
  post _ m t v m' := t = E0 ∧
    v = .Vlong (lr (refineTrivial ctx L.level split1 st).longcode) ∧
    (∃ aw', Mem m' L ctx (refineTrivial ctx L.level split1 st) aw') ∧
    StInv n L (refineTrivial ctx L.level split1 st) ∧
    CntList L m' (refineTrivial ctx L.level split1 st) ∧ BucketInts n L m' ∧
    Mem.load .Mint32 m' N (zOfInt 72) = some (.Vint (ir (refineTrivial ctx L.level split1 st).hint)) ∧
    Unch m m' (fun z => L.writesC z ∨ z = N) ∧ Alloc.KeepA m m'

/-- `trivSpec` for the struct at any block `bN` and offset `oN` (88 bytes that do not wrap,
the first eleven words writable, `bN` apart from `refine`'s blocks): `trivSpec` is the
instance `Block.nvCellsArg`, `Ptrofs.zero` (`trivSpec_pre_at`). -/
def trivSpecAt (bN : block) (oN : ptrofs) {n : Nat} (L : Loc) (ctx : Ctx n) (st : RefineSt n)
    (aw : Nat → Lib.Integers.int64) (split1 : Nat) : FunSpec where
  pre args m := args = [.Vptr bN oN] ∧ intOfZ (Ptrofs.unsigned oN) + 88 < 2 ^ 64 ∧ L.Apart bN ∧
    FieldsAtB bN oN m (trivFields L st split1) ∧ StructOk bN oN 11 m ∧
    Ok n L ∧ Mem m L ctx st aw ∧ StInv n L st ∧ st.numcells < n ∧ split1 < n ∧
    CntList L m st ∧ BucketInts n L m
  post _ m t v m' := t = E0 ∧
    v = .Vlong (lr (refineTrivial ctx L.level split1 st).longcode) ∧
    (∃ aw', Mem m' L ctx (refineTrivial ctx L.level split1 st) aw') ∧
    StInv n L (refineTrivial ctx L.level split1 st) ∧
    CntList L m' (refineTrivial ctx L.level split1 st) ∧ BucketInts n L m' ∧
    Mem.load .Mint32 m' bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 72)) =
      some (.Vint (ir (refineTrivial ctx L.level split1 st).hint)) ∧
    Unch m m' (fun z => L.writesC z ∨ z = bN) ∧ Alloc.KeepA m m'

theorem trivSpec_pre_at {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {split1 : Nat} {args : List val} {m : mem}
    (h : (trivSpec L ctx st aw split1).pre args m) : (trivSpecAt N Ptrofs.zero L ctx st aw split1).pre args m :=
  ⟨h.1, by decide, h.2.2.2.1.apartN, h.2.1.toB, h.2.2.1.structOk.mono (by decide), h.2.2.2⟩

theorem trivSpec_post_at {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {split1 : Nat} {args : List val} {m : mem} {t : trace} {v : val}
    {m' : mem} (h : (trivSpecAt N Ptrofs.zero L ctx st aw split1).post args m t v m') :
    (trivSpec L ctx st aw split1).post args m t v m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have e : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := by decide
  rw [e, Int.zero_add] at h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end NautyVerified.Proofs.Refine
