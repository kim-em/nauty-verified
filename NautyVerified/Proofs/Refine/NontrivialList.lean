import NautyVerified.Proofs.Refine.NontrivialN
import NautyVerified.Proofs.Refine.LinkLoop
import NautyVerified.Proofs.Refine.CellT

/-!
# The nontrivial pass walks the list of cells

`wp_cellLoopNL`: the nontrivial pass of `refine` walks the cells listed in `count`
(`Refine/CellList.lean`). A singleton listed cell other than `0` is unlinked; a nonsingleton
one is processed by the unchanged one-cell statement (`wp_cellN`, which writes `count` only
on the cell), and its fragments are linked back in (`wp_linkLoopG`).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs NautyVerified.Proofs.Alloc
open NautyVerified.Proofs.Set (sk)
open Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-! ## What one nontrivial cell leaves of `ptn` and `count` -/

theorem windowScan_ptn_out2 {n : Nat} (level cell1 cell2 : Nat) (counts : List Nat) {j : Nat} :
    ∀ (vs : List Nat) (c1 : Nat) (mc : Int) (s : RefineSt n), cell1 ≤ c1 →
      (j < cell1 ∨ cell2 ≤ j) →
      (windowScan level cell1 cell2 counts vs c1 mc s).ptn[j]! = s.ptn[j]!
  | [], _, _, _, _, _ => rfl
  | v :: vs, c1, mc, s, h1, hj => by
    rw [windowScan]
    split
    · rw [windowScan_ptn_out2 level cell1 cell2 counts vs _ _ _ (by omega) hj]
      obtain ⟨-, -, -, -, -, -, e7⟩ := windowStep_eq level cell1 cell2 v c1 (multOf counts v) mc s
      rw [e7]; split
      · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
      · rfl
    · exact windowScan_ptn_out2 level cell1 cell2 counts vs c1 mc s h1 hj

/-- One nontrivial cell `[c, e]` changes `ptn` only on `[c, e)`. -/
theorem nontrivialCell_ptn_out2 {n : Nat} (ctx : Ctx n) (level : Nat) (ws : VSet n) {c e j : Nat}
    (st : RefineSt n) (hce : c < e) (hj : j < c ∨ e ≤ j) :
    (nontrivialCell ctx level ws c e st).ptn[j]! = st.ptn[j]! := by
  by_cases hE : cmin (countsOf ctx st.lab ws c e) = cmax (countsOf ctx st.lab ws c e)
  · rw [nontrivialCell_eqc ctx level ws st hce hE]
  · rw [nontrivialCell_nec ctx level ws st hce hE]
    have : ∀ s : RefineSt n, (nontrivialFix c s).ptn = s.ptn := fun s => by
      simp only [nontrivialFix]; split <;> rfl
    rw [this]
    exact windowScan_ptn_out2 level c e _ _ _ _ _ (Nat.le_refl _) hj

theorem cntVals_out (cs : List Nat) (c k : Nat) (cv : Nat → val) {j : Nat}
    (hj : j < c ∨ c + k < j) : cntVals cs c k cv j = cv j := by
  simp only [cntVals]; rw [if_neg (by omega)]

/-- `do { body } while (0)`, for a body that ends normally or by `continue`. -/
theorem wp_do0 {f : function} {body : statement} {Q : Post} {e : env} {le : temp_env} {m : mem}
    (P : temp_env → mem → Prop)
    (h : Wp xi ge f body
      { normal := (fun t e' le' m' => t = E0 ∧ e' = e ∧ P le' m')
        cont := (fun t e' le' m' => t = E0 ∧ e' = e ∧ P le' m')
        brk := (fun _ _ _ _ => False)
        ret := (fun _ _ _ => False) } e le m)
    (hP : ∀ le' m', P le' m' → Q.normal E0 e le' m') :
    Wp xi ge f (.Sloop body (Set.sk .Sbreak)) Q e le m := by
  refine wp_loop (I := fun k t e' le' m' => k = 0 ∧ t = E0 ∧ e' = e ∧ le' = le ∧ m' = m)
    (J := fun _ t e' le' m' => t = E0 ∧ e' = e ∧ P le' m') ?_ ?_ (n := 0) ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro k t e' le' m' ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine wp_conseq ?_ ?_ ?_ ?_ h
    · rintro t e' le' m' ⟨rfl, rfl, hp⟩; exact ⟨rfl, rfl, hp⟩
    · intro _ _ _ _ h; exact h.elim
    · rintro t e' le' m' ⟨rfl, rfl, hp⟩; exact ⟨rfl, rfl, hp⟩
    · intro _ _ _ h; exact h.elim
  · rintro k t e' le' m' ⟨rfl, rfl, hp⟩
    wp_step; wp_step
    apply wp_break
    exact hP le' m' hp

/-! ## The walk over the listed cells -/

/-- The nontrivial pass invariant with the list (as `PassInvL` for the trivial pass). -/
def PassInvNL {n : Nat} (le : temp_env) (m0 m : mem) (L : Loc) (ctx : Ctx n)
    (st0 : RefineSt n) (ws : VSet n) (Sp : temp_env → mem → Prop) (R : RefineSt n) (p : Nat)
    (stc : RefineSt n) : Prop :=
  PassInvN le m0 m L ctx st0 ws Sp R p stc ∧ (∃ (prev : Nat) (v : Nat → val),
    PTree.get dense.id.prev le = some (.Vint (ir prev)) ∧ ArrayAt m .Mint32 L.bc L.cb v n ∧
    CellList.PassL (fun j => dec (v j)) stc.ptn L.level n prev p) ∧
    ∃ pv, PTree.get dense.id.posp le = some (.Vptr L.bB (pospOfs n)) ∧
      ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) pv n ∧ PospOk pv stc.ptn L.level n

/-- `CellPass` for `refine`: given the cell's end at `posp[cell1]`, the cell leaves the ends of
its new cells in `posp` and the rest of `posp` alone. -/
def CellPassP (xi : ExternalCalls) (f : function) (cn : statement) (T : List Common.AST.ident)
    {n : Nat} (L : Loc) (ctx : Ctx n) (ws : VSet n) (Sp : temp_env → mem → Prop) : Prop :=
  ∀ {Q : Post} {le : temp_env} {m : mem} {st : RefineSt n} {aw : Nat → Lib.Integers.int64}
    {cell1 cell2 : Nat} {bv0 wv0 cv0 : Nat → val},
    Sp le m → CFrame m L ctx st.lab → Mem m L ctx st aw → Tmp le L st →
    StOk n L.level st → SBound n st st cell1 cell1 → cell1 < cell2 → cell2 < n →
    PTree.get dense.id.cell1 le = some (.Vint (ir cell1)) →
    PTree.get dense.id.cell2 le = some (.Vint (ir cell2)) →
    ArrayAt m .Mint32 L.bB 0 bv0 L.capB → ArrayAt m .Mint32 L.bW 0 wv0 L.capW →
    ArrayAt m .Mint32 L.bc L.cb cv0 n →
    PTree.get dense.id.posp le = some (.Vptr L.bB (pospOfs n)) → 2 * n + 2 ≤ L.capB →
    CellList.IsEnd st.ptn L.level cell1 cell2 → bv0 (n + 2 + cell1) = .Vint (ir (cell2 : Int)) →
    (∀ le' m' aw', Mem m' L ctx (nontrivialCell ctx L.level ws cell1 cell2 st) aw' →
      Tmp le' L (nontrivialCell ctx L.level ws cell1 cell2 st) →
      CellOut n L.level st (nontrivialCell ctx L.level ws cell1 cell2 st) cell1 cell2 →
      (∃ bv, ArrayAt m' .Mint32 L.bB 0 bv L.capB ∧
        (∀ x, (x < n + 2 + cell1 ∨ n + 2 + cell2 < x) → n + 2 ≤ x → bv x = bv0 x) ∧
        (∀ c, cell1 ≤ c → c ≤ cell2 →
          CellList.Start (nontrivialCell ctx L.level ws cell1 cell2 st).ptn L.level c →
          ∃ e : Nat, bv (n + 2 + c) = .Vint (ir (e : Int)) ∧
            CellList.IsEnd (nontrivialCell ctx L.level ws cell1 cell2 st).ptn L.level c e)) →
      (∃ wv, ArrayAt m' .Mint32 L.bW 0 wv L.capW) →
      Unch m m' (cellW L) → Alloc.KeepA m m' →
      ArrayAt m' .Mint32 L.bc L.cb
        (cntVals (countsOf ctx st.lab ws cell1 cell2) cell1 (cell2 - cell1) cv0) n →
      (∀ z, z ∉ T → PTree.get z le' = PTree.get z le) →
      Q.normal E0 empty_env le' m' ∧ Q.cont E0 empty_env le' m') →
    Wp xi ge f cn Q empty_env le m

theorem goN_passGo {n : Nat} (ctx : Ctx n) (level : Nat) (ws : VSet n) (ptn0 : Array Nat)
    (F c : Nat) (st : RefineSt n) :
    refineNontrivialFast.go ctx level ws ptn0 F c st =
      CellList.passGo (nontrivialCell ctx level ws) ptn0 level n F c st :=
  CellList.nontrivialGo_eq ctx level ws ptn0 F c st

theorem wp_cellLoopNL {T : List Common.AST.ident}
    (hcT : dense.id.cell2 ∉ T ∧ dense.id.cell1 ∉ T ∧ dense.id.next ∉ T) (hpT : dense.id.posp ∉ T)
    {f : function} {Q : Post}
    {le : temp_env} {m0 m : mem} {n : Nat} {L : Loc} {ctx : Ctx n}
    {st0 : RefineSt n} {ws : VSet n} {Sp : temp_env → mem → Prop} {R stc : RefineSt n}
    (hCP : CellPassP xi f cellN T L ctx ws Sp)
    (hSo : SpOk Sp L (dense.id.cell1 :: dense.id.cell2 :: dense.id.next :: dense.id.prev ::
      dense.id.c1 :: dense.id.c2 :: T))
    (hok : Ok n L) (hcap2 : 2 * n + 2 ≤ L.capB) (hok0 : StOk n L.level st0)
    (hI : PassInvNL le m0 m L ctx st0 ws Sp R 0 stc)
    (hc : PTree.get dense.id.cell1 le = some (.Vint (ir (0 : Nat))))
    (hQ : ∀ le' m', PassInvNL le' m0 m' L ctx st0 ws Sp R n R → Q.normal E0 empty_env le' m') :
    Wp xi ge f cellLoopNL Q empty_env le m := by
  have hn := hok.nlt
  have d := hok.wd
  have hsz0 : st0.ptn.size = n := hok0.ptnSize
  have hend0 : st0.ptn[n - 1]! ≤ L.level := by have := hok0.ptnEnd; rwa [hsz0] at this
  have nT : ∀ {z}, z ∈ T → z ∈ dense.id.cell1 :: dense.id.cell2 :: dense.id.next ::
      dense.id.prev :: dense.id.c1 :: dense.id.c2 :: T := fun h => by simp [h]
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c stc, v = n - c ∧ PTree.get dense.id.cell1 le' = some (.Vint (ir c)) ∧
      PassInvNL le' m0 m' L ctx st0 ws Sp R c stc
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c nx stc, c < nx ∧ nx ≤ n ∧ v = n - c ∧
      PTree.get dense.id.next le' = some (.Vint (ir nx)) ∧
      PassInvNL le' m0 m' L ctx st0 ws Sp R nx stc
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
      have hc0 : PTree.get dense.id.cell1 le0 = some (.Vint (ir c)) := by
        rw [ho0 _ (by decide)]; exact hc
      have hspec := Spec.cellEnd_spec hsz0 hcn hend0
      obtain ⟨F, hF, hR⟩ := hP.fuel
      rw [goN_passGo] at hR
      have hsk : CellList.Skip st0.ptn L.level c nx := by
        have := (hL.next hcn).1
        rw [hnx] at this
        exact this.congr fun j h1 h2 => (hP.agree j h1 (by omega)).symm
      obtain ⟨F', hF', hR'⟩ := CellList.passGo_node (nontrivialCell ctx L.level ws)
        (CellList.nontrivialCell_id ctx L.level ws) stc hsz0 hend0 hcn hsk hnxn hF
      rw [hR'] at hR
      generalize hen : cellEnd st0.ptn L.level c = en at hspec hR
      obtain ⟨hce, hen', hstop, hgo⟩ := hspec
      have hendc : CellList.IsEnd stc.ptn L.level c en :=
        IsEnd.congr ⟨hce, hstop, hgo, by omega⟩ (by rw [hP.ok.ptnSize, hsz0])
          fun j h1 h2 => hP.agree j h1 (by omega)
      have henx : en < nx := by
        have := (CellList.Skip.after_end hendc (hL.next hcn).1).1; omega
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
      have hBc : ¬ (L.bB = L.bc) := fun h => (hok.ne 4 9 (by omega)) h.symm
      have hc1 : PTree.get dense.id.cell1 le1 = some (.Vint (ir c)) := by
        rw [ho1 _ (by decide)]; exact hc0
      have hnext1 : PTree.get dense.id.next le1 = some (.Vint (ir nx)) := by
        rw [ho1 _ (by decide)]; exact hnext0
      have hprev1 : PTree.get dense.id.prev le1 = some (.Vint (ir prev)) := by
        rw [ho1 _ (by decide), ho0 _ (by decide)]; exact hprev
      have ht1 : Tmp le1 L stc := ht0.temps fun x hx => ho1 x (by
        rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
      have ho01 : ∀ z, z ∉ dense.id.cell1 :: dense.id.cell2 :: dense.id.next :: dense.id.prev ::
          dense.id.c1 :: dense.id.c2 :: T → PTree.get z le1 = PTree.get z le' := fun z hz => by
        rw [ho1 z fun h => hz (h ▸ by simp), ho0 z fun h => hz (h ▸ by simp)]
      have hSp1 : Sp le1 m' := hSo.temps hP.sp ho01
      -- pruneG
      wp_step; wp_step; wp_step
      apply wp_if_eval
      simp only [Exec.evalExpr, hc1, hcell2, typeof, cop]
      rw [ir_eq (a := (c : Int)) (b := (en : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hce' : c = en
      · rw [ite_eq_left (by simp; omega)]
        subst hce'
        have hsing : stc.ptn[c]! ≤ L.level := by rw [hP.agree c (Nat.le_refl _) hcn]; exact hstop
        rw [CellList.nontrivialCell_id] at hR
        have hJ : ∀ m2 (v2 : Nat → val), Unch m' m2 (· = L.bc) → Alloc.KeepA m' m2 →
            ArrayAt m2 .Mint32 L.bc L.cb v2 n →
            CellList.PassL (fun j => dec (v2 j)) stc.ptn L.level n prev nx →
            J (n - c) E0 empty_env le1 m2 := fun m2 v2 hu2 hk2 hv2 hL2 =>
          ⟨rfl, rfl, c, nx, stc, hcnx, hnxn, rfl, hnext1,
            { hP with
              mem := ⟨aw, Mem.setCnt hok hm hu2 hv2⟩
              unch := hP.unch.trans (hu2.mono fun _ h => .inr (.inr (.inr (.inl h))))
              keep := hP.keep.trans hk2
              tmp := ht1
              sp := hSo.unch hSp1 hu2 fun _ h => .inr (.inr (.inr (.inl h)))
              pn := hnxn
              fuel := ⟨F', hF', by rw [goN_passGo]; exact hR⟩
              agree := fun j h1 h2 => hP.agree j (by omega) h2
              nc := by have := hP.nc; omega }, ⟨prev, v2, hprev1, hv2, hL2⟩, pv, hpt1,
            hpa.unch hu2 hBc, hpo⟩
        by_cases hc0' : c = 0
        · subst hc0'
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
          exact hJ m' cv (Unch.refl _ _) (Alloc.KeepA.refl _) hcv hk
        · wp_step; wp_step; wp_step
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
          exact hJ m2 _ hu2 hk2 hcv2 hpr
      · rw [ite_eq_right (by simp; omega)]
        apply wp_skip
        have hlt : c < en := by omega
        have hf := CFrame.of hok hm hP.ok
        obtain ⟨bv0, hbv0⟩ := malloced_array (hm.dB.mal (by have := hok.capB; omega)) .Mint32 4
          rfl rfl L.capB (Nat.le_refl _)
        obtain ⟨wv0, hwv0⟩ := malloced_array (hm.dW.mal (by have := hok.capW; have := hok.n0; omega))
          .Mint32 4 rfl rfl L.capW (Nat.le_refl _)
        have hb0 : SBound n stc stc c c := ⟨rfl, hP.ok.ptnSize, hP.small, hP.code, hP.hint, hP.maxpos,
          by omega⟩
        let stN := nontrivialCell ctx L.level ws c en stc
        wp_step
        have hpa' : ArrayAt m' .Mint32 L.bB (4 * ((n + 2 : Nat) : Int)) pv n := by
          rw [← pospOfs_base (by omega)]; exact hpa
        have hbv0p : ∀ j, j < n → bv0 (n + 2 + j) = pv j := fun j hj =>
          hbv0.upper_eq hpa' hj (by omega)
        refine wp_do0 (P := fun le2 m2 => ∃ aw2, Mem m2 L ctx stN aw2 ∧ Tmp le2 L stN ∧
            CellOut n L.level stc stN c en ∧ Unch m' m2 (cellW L) ∧ Alloc.KeepA m' m2 ∧
            ArrayAt m2 .Mint32 L.bc L.cb
              (cntVals (countsOf ctx stc.lab ws c en) c (en - c) cv) n ∧
            (∀ z, z ∉ T → PTree.get z le2 = PTree.get z le1) ∧
            ∃ bv, ArrayAt m2 .Mint32 L.bB 0 bv L.capB ∧
              (∀ x, (x < n + 2 + c ∨ n + 2 + en < x) → n + 2 ≤ x → bv x = bv0 x) ∧
              (∀ c', c ≤ c' → c' ≤ en → CellList.Start stN.ptn L.level c' →
                ∃ e : Nat, bv (n + 2 + c') = .Vint (ir (e : Int)) ∧
                  CellList.IsEnd stN.ptn L.level c' e)) ?_ ?_
        · refine hCP hSp1 hf hm ht1 hP.ok hb0 hlt hen' hc1 hcell2 hbv0 hwv0 hcv hpt1 hcap2 hendc
            ((hbv0p c hcn).trans hpe) ?_
          intro le2 m2 aw2 hm2 ht2 hco2 hbk2 _ hu2 hk2 hcv2 g2
          exact ⟨⟨rfl, rfl, aw2, hm2, ht2, hco2, hu2, hk2, hcv2, g2, hbk2⟩,
            ⟨rfl, rfl, aw2, hm2, ht2, hco2, hu2, hk2, hcv2, g2, hbk2⟩⟩
        rintro le2 m2 ⟨aw2, hm2, ht2, hco2, hu2, hk2, hcv2, g2, bv2, hbv2, hbf2, hbi2⟩
        have hc2 : PTree.get dense.id.cell1 le2 = some (.Vint (ir c)) := by
          rw [g2 _ hcT.2.1]; exact hc1
        have hcell22 : PTree.get dense.id.cell2 le2 = some (.Vint (ir en)) := by
          rw [g2 _ hcT.1]; exact hcell2
        have hnext2 : PTree.get dense.id.next le2 = some (.Vint (ir nx)) := by
          rw [g2 _ hcT.2.2]; exact hnext1
        have hpsz : stN.ptn.size = n := hco2.ok.ptnSize
        have hlastN : stN.ptn[n - 1]! ≤ L.level := by have := hco2.ok.ptnEnd; rwa [hpsz] at this
        have hstopN : stN.ptn[en]! ≤ L.level := by
          rw [nontrivialCell_ptn_out2 _ _ _ _ hlt (.inr (Nat.le_refl _)), hP.agree en hce hen']
          exact hstop
        -- the new cells' ends, in `posp`
        let pv2 : Nat → val := fun j => bv2 (n + 2 + j)
        have hpa2 : ArrayAt m2 .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) pv2 n := by
          rw [pospOfs_base (by omega)]; exact hbv2.upper (by omega)
        have hpo2 : PospOk pv2 stN.ptn L.level n :=
          PospOk.cell hpo hst (by rw [hpsz, hP.ok.ptnSize])
            (fun i hi => nontrivialCell_ptn_out2 _ _ _ _ hlt hi)
            (fun j hj hj' => by
              show bv2 (n + 2 + j) = pv j
              rw [hbf2 _ (by omega) (by omega), hbv0p j hj])
            hbi2
        have hpt2 : PTree.get dense.id.posp le2 = some (.Vptr L.bB (pospOfs n)) := by
          rw [g2 _ hpT]; exact hpt1
        -- count[cell1] = next
        wp_step; wp_step; wp_step
        refine wp_storeV hcv2 (by omega) dense.id.count ht2.count (tv dense.id.cell1) c hcn hc2 rfl
          (tv dense.id.next) nx hnext2 rfl ?_
        intro m3 hcv3 hu3 hk3
        have hm3 := Mem.setCnt hok hm2 hu3 hcv3
        have hpa3 := hpa2.unch hu3 hBc
        -- prev = cell1; c1 = cell1
        wp_step; wp_step; wp_step
        apply wp_set_eval
        simp only [Exec.evalExpr, hc2]
        wp_step; wp_step; wp_step
        apply wp_set_eval
        simp only [Exec.evalExpr, temps_gso _ _ (show dense.id.cell1 ≠ dense.id.prev by decide), hc2]
        generalize hle4 : PTree.set dense.id.c1 (.Vint (ir (c : Int)))
          (PTree.set dense.id.prev (.Vint (ir (c : Int))) le2) = le4
        have ho4 : ∀ z, z ≠ dense.id.c1 → z ≠ dense.id.prev → PTree.get z le4 = PTree.get z le2 :=
          fun z h1 h2 => by rw [← hle4, temps_gso _ _ h1, temps_gso _ _ h2]
        have ht4 : Tmp le4 L stN := ht2.temps fun x hx => ho4 x
          (by rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
          (by rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
        have hc4 : PTree.get dense.id.cell1 le4 = some (.Vint (ir c)) := by
          rw [ho4 _ (by decide) (by decide)]; exact hc2
        have hcell24 : PTree.get dense.id.cell2 le4 = some (.Vint (ir en)) := by
          rw [ho4 _ (by decide) (by decide)]; exact hcell22
        have hnext4 : PTree.get dense.id.next le4 = some (.Vint (ir nx)) := by
          rw [ho4 _ (by decide) (by decide)]; exact hnext2
        have hpt4 : PTree.get dense.id.posp le4 = some (.Vptr L.bB (pospOfs n)) := by
          rw [ho4 _ (by decide) (by decide)]; exact hpt2
        have hstN : CellList.Start stN.ptn L.level c := by
          by_cases h0 : c = 0
          · exact .inl h0
          rcases hst with h | h
          · exact .inl h
          · right; rw [nontrivialCell_ptn_out2 _ _ _ _ hlt (.inl (by omega))]; exact h
        refine wp_linkLoopG (x := dense.id.c1) (y := dense.id.c2) (W := fun _ => False)
          (Xm := fun mm _ => ArrayAt mm .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) pv2 n)
          ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
            by decide⟩ hok hpsz hlastN ht4.count
          (Nat.le_of_lt hlt) hen' hstopN hnxn hstN id ?_ (fun _ _ _ h hu => h.unch hu hBc) hpa3
          ?_ ?_ rfl ?_ rfl
          (by rw [← hle4, temps_gss])
          (by rw [← hle4, temps_gso _ _ (by decide), temps_gss])
          hcv3 (by rw [dec_upd (by omega)]; exact CellList.SpliceInv.init _ _ _ _ _) ?_
        · intro r Q' le' m'' p _ hpe hstp hxp ho hX hk
          have hpn : p < n := by omega
          obtain ⟨e2, hpe2, hie2⟩ := hpo2 p hpn hstp
          have he2 : e2 = cellEnd stN.ptn L.level p :=
            hie2.unique (CellList.isEnd_cellEnd hpsz hlastN hpn)
          rw [he2] at hpe2
          wp_step; wp_step; wp_step
          apply wp_set_eval
          rw [eval_atV hX (by omega) dense.id.posp
            (by rw [ho _ (by decide) (by decide) (by decide)]; exact hpt4) (tv dense.id.c1) p hpn hxp rfl,
            hpe2]
          exact hk _ m'' (temps_gss _ _ _) (fun z hz => temps_gso _ _ hz) (Unch.refl _ _)
            (Alloc.KeepA.refl _) hX
        · intro s1 s2 Q' le' m'' p hx ho hp hW
          have h2 := ho dense.id.cell2 (by decide) (by decide) (by decide)
          apply wp_if_eval
          simp only [Exec.evalExpr, hx, h2, hcell24, typeof, cop]
          rw [ir_lt (a := (en : Int)) (b := (p : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
          by_cases h : p < en + 1
          · rw [if_pos h] at hW; rw [if_pos (by simp; omega)]; exact hW
          · rw [if_neg h] at hW; rw [if_neg (by simp; omega)]; exact hW
        · intro le' m'' ho
          show PTree.get _ _ = _
          rw [ho _ (by decide) (by decide) (by decide)]; exact hc4
        · intro le' m'' ho
          show PTree.get _ _ = _
          rw [ho _ (by decide) (by decide) (by decide)]; exact hnext4
        intro le5 m5 prev' v' hp5 hv5 hu5' hk5 ho5 hS5 hfr5 hpa5
        have hu5 : Unch m3 m5 (· = L.bc) := hu5'.mono fun z h => h.resolve_right id
        have hm5 := Mem.setCnt hok hm3 hu5 hv5
        have hcvfr : ∀ j, j < c ∨ en < j → dec (v' j) = dec (cv j) := fun j hj => by
          rw [hfr5 j hj]
          have hjc : j ≠ c := by omega
          simp only [upd, hjc, if_false]
          rw [cntVals_out _ _ _ _ (by omega)]
        have hlist : CellList.PassL (fun j => dec (v' j)) stN.ptn L.level n prev' nx := by
          have := hL.splice hcn hendc
            (fun j hj => nontrivialCell_ptn_out2 _ _ _ _ hlt (.inl hj))
            (fun j hj => nontrivialCell_ptn_out2 _ _ _ _ hlt (.inr hj))
            (fun j hj => hcvfr j (.inl hj)) (fun j hj => hcvfr j (.inr hj)) (by rw [hnx]; exact hS5)
          rwa [hnx] at this
        have ho52 : ∀ z, z ≠ dense.id.c1 → z ≠ dense.id.c2 → z ≠ dense.id.prev →
            PTree.get z le5 = PTree.get z le2 := fun z h1 h2 h3 => by
          rw [ho5 z h1 h2 h3, ho4 z h1 h3]
        refine ⟨rfl, rfl, c, nx, stN, hcnx, hnxn, rfl, ?_,
          { mem := ⟨aw2, hm5⟩
            unch := hP.unch.trans (hu2.trans ((hu3.trans hu5).mono fun _ h => .inr (.inr (.inr (.inl h)))))
            keep := hP.keep.trans (hk2.trans (hk3.trans hk5))
            tmp := ht2.temps fun x hx => ho52 x
              (by rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
              (by rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
              (by rintro rfl; rcases hx with hx | hx | hx | hx <;> revert hx <;> decide)
            sp := by
              refine hSo.temps (hSo.unch (hSo.unch hSp1 hu2 fun z hz => hz) (hu3.trans hu5)
                fun _ h => .inr (.inr (.inr (.inl h)))) fun z hz => ?_
              rw [ho52 z (fun h => hz (h ▸ by simp)) (fun h => hz (h ▸ by simp))
                (fun h => hz (h ▸ by simp))]
              exact g2 z fun h => hz (nT h)
            pn := hnxn
            fuel := ⟨F', hF', by rw [goN_passGo]; exact hR⟩
            agree := fun j h1 h2 => by
              rw [nontrivialCell_ptn_out2 _ _ _ _ hlt (.inr (by omega))]
              exact hP.agree j (by omega) h2
            ok := hco2.ok
            small := hco2.psmall
            nc := by have := hco2.nc; have := hP.nc; omega
            hint := hco2.hint
            maxpos := hco2.maxpos
            code := hco2.code }, ⟨prev', v', hp5, hv5, hlist⟩, pv2,
            by rw [ho52 _ (by decide) (by decide) (by decide)]; exact hpt2, hpa5, hpo2⟩
        rw [ho52 _ (by decide) (by decide) (by decide)]; exact hnext2
    · rw [ite_eq_right (by simpa using hcn)]
      apply wp_break
      have hcn' : c = n := by omega
      subst hcn'
      obtain ⟨F, -, hR⟩ := hP.fuel
      rw [goN_ge _ _ _ _ _ _ _ hcn] at hR
      subst hR
      exact hQ le' m' ⟨hP, ⟨prev, cv, hprev, hcv, hL⟩, pv, hpt, hpa, hpo⟩
  · rintro v t e' le' m' ⟨rfl, rfl, c, nx, stc, hcx, hnx, rfl, hn2, hP, ⟨prev, cv, hprev, hcv, hL⟩,
      pv, hpt, hpa, hpo⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hn2]
    refine ⟨n - nx, by omega, by simp, rfl, nx, stc, rfl, temps_gss _ _ _, ?_⟩
    exact ⟨{ hP with
        tmp := hP.tmp.set _ (by decide)
        sp := hSo.temps hP.sp fun z hz => temps_gso _ _ fun h => hz (h ▸ by simp) },
      ⟨prev, cv, by rw [temps_gso _ _ (by decide)]; exact hprev, hcv, hL⟩,
      pv, by rw [temps_gso _ _ (by decide)]; exact hpt, hpa, hpo⟩

/-- `refine`'s pass for a nontrivial splitting cell is HexGraphIso's `refineNontrivial`. -/
theorem wp_nontrivial : NontrivialPass xi := by
  intro n Q le m L ctx st aw split1 split2 hok hcS hm ht hi hinj hsym hnc hs1 hs2 h12 hse h2n hx hQ
  obtain ⟨⟨⟨cvx, hcvx, hLx⟩, pvx, hpax, hpox⟩, hptx, hcap2⟩ := hx
  have d := hok.wd
  have hn := hok.nlt
  have hnM := hok.nM
  have hMl := hok.Mlt
  have hM1 := hok.M1
  have hso := hi.ok
  have hlabs : ∀ i < n, st.lab[i]! < n := fun i hi' => hso.labOk i (by rw [hso.labSize]; exact hi')
  -- EMPTYSET(workset, m)
  obtain ⟨v0, hv0⟩ := malloced_array (hm.dS.mal (by omega)) .Mint64 8 rfl rfl L.M
    (Nat.mul_le_mul_left 8 hcS)
  have hwsp := hm.dS.ptr (by omega)
  simp only [nontrivial]
  wp_step
  refine Set.wp_emptySetG (g := dense.id.«naugraph:workset») (mv := dense.id.m) (es := dense.id.es_)
    (tmp := idOf 716) (by decide) rfl find_naugraphWorkset hwsp (Ne.symm d.bS_g2) hv0 hM1 (by omega)
    ht.m ?_
  intro le1 m1 hw1 hu1 _ hk1 g1
  have hm1 : Mem m1 L ctx st aw := by
    obtain ⟨cv, hcv⟩ := hm.cnt
    have nS : ∀ {z}, L.bS ≠ z → ¬ (z = L.bS) := fun h1 h => h1 h.symm
    exact hm.frame hok (hu1.mono fun z hz => .inr (.inr (.inr (.inr (.inr (.inr (.inl hz)))))))
      (Keep.unch hu1 d.bW_bS) hk1 (Keep.unch hu1 (Ne.symm d.bS_bB)) (hm.lab.unch hu1 d.bl_bS)
      (hm.ptn.unch hu1 d.bp_bS) (hm.nc.unch hu1 d.bn_bS) (hm.act.unch hu1 d.ba_bS) hm.actRep
      ⟨cv, hcv.unch hu1 d.bc_bS⟩
  have ht1 : Tmp le1 L st := ht.away [dense.id.es_, idOf 716] (by decide) fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    exact g1 z hz.1 hz.2
  have hwsp1 : Mem.load .Mint64 m1 Block.naugraphWorkset (zOfInt 0) =
      some (.Vptr L.bS Ptrofs.zero) := by rw [hu1.load _ _ _ (Ne.symm d.bS_g2)]; exact hwsp
  wp_step
  refine wp_fillWS (lab := st.lab) hok (by rw [g1 _ (by decide) (by decide)]; exact hs1)
    (by rw [g1 _ (by decide) (by decide)]; exact hs2) ht1.lab hm1.lab hlabs (by omega) h2n hw1
    (Set.setRep_zero hnM) hwsp1 hm1.bit ?_
  intro le2 m2 w2 hw2 hr2 hu2 hk2 g2
  have hm2 : Mem m2 L ctx st aw := by
    obtain ⟨cv, hcv⟩ := hm1.cnt
    exact hm1.frame hok (hu2.mono fun z hz => .inr (.inr (.inr (.inr (.inr (.inr (.inl hz)))))))
      (Keep.unch hu2 d.bW_bS) (hk2 L.bS) (Keep.unch hu2 (Ne.symm d.bS_bB)) (hm1.lab.unch hu2 d.bl_bS)
      (hm1.ptn.unch hu2 d.bp_bS) (hm1.nc.unch hu2 d.bn_bS) (hm1.act.unch hu2 d.ba_bS) hm1.actRep
      ⟨cv, hcv.unch hu2 d.bc_bS⟩
  have ht2 : Tmp le2 L st := ht1.temps fun x hx => g2 x (by
    rcases hx with hx | rfl | rfl | rfl
    · intro h; subst h; revert hx; decide
    all_goals decide)
  have hcvx2 := (hcvx.unch hu1 d.bc_bS).unch hu2 d.bc_bS
  have hpax2 := (hpax.unch hu1 (Ne.symm d.bS_bB)).unch hu2 (Ne.symm d.bS_bB)
  have hwsp2 : Mem.load .Mint64 m2 Block.naugraphWorkset (zOfInt 0) =
      some (.Vptr L.bS Ptrofs.zero) := by rw [hu2.load _ _ _ (Ne.symm d.bS_g2)]; exact hwsp1
  -- the splitter's word window
  dsimp only
  refine wp_windowThen hwsp2 hw2 (by omega) ht2.m
    (worksetOf_words_ne (Nat.le_of_lt h12) (hlabs split1 (by omega)) hr2) ?_
  intro lo w hwin _ hz le2' hlo hwn gw
  have ht2' : Tmp le2' L st := ht2.temps fun x hx => gw x (by
    rcases hx with hx | rfl | rfl | rfl
    · intro h; subst h; revert hx; decide
    all_goals decide) (by
    rcases hx with hx | rfl | rfl | rfl
    · intro h; subst h; revert hx; decide
    all_goals decide)
  have gs : ∀ z, z ≠ dense.id.i → z ≠ dense.id.es_ → z ≠ idOf 716 → z ≠ dense.id.wlo →
      z ≠ dense.id.wn → PTree.get z le2' = PTree.get z le := fun z h1 h2 h3 h4 h5 => by
    rw [gw z h4 h5, g2 z h1, g1 z h2 h3]
  clear ht2
  have hs1' : PTree.get dense.id.split1 le2' = some (.Vint (ir split1)) := by
    rw [gs _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs1
  have hs2' : PTree.get dense.id.split2 le2' = some (.Vint (ir split2)) := by
    rw [gs _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs2
  -- v1 = lab[split1]; v2 = lab[split2];
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_at hm2.lab (by omega) dense.id.lab ht2'.lab (tv dense.id.split1) split1 (by omega) hs1' rfl]
  dsimp only
  have ht2v := ht2'.set (x := dense.id.v1) (ints st.lab split1) (by decide)
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_at hm2.lab (by omega) dense.id.lab ht2v.lab (tv dense.id.split2) split2 (by omega)
    (by show PTree.get _ _ = _; rw [temps_gso _ _ (by decide)]; exact hs2') rfl]
  dsimp only
  have ht2 := ht2v.set (x := dense.id.v2) (ints st.lab split2) (by decide)
  -- MASH(longcode, split2 - split1 + 1)
  wp_step; wp_step; wp_step
  refine wp_mash ht2.longcode hi.code (i := split2 - split1 + 1) ?_ rfl (by omega) ?_
  · simp only [Exec.evalExpr, typeof, cop]
    simp (disch := decide) only [temps_gso]
    rw [hs1', hs2']
    simp only [cop, ir_sub, ir_add]
    congr 3; omega
  let st1 : RefineSt n := { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) }
  have ht3 := ht2.setCode (Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1))
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  have hR : refineNontrivial ctx L.level split1 split2 st =
      refineNontrivialFast.go ctx L.level (worksetOf n st.lab split1 split2) st1.ptn n 0 st1 := by
    rw [refineNontrivial_eq_fast]; rfl
  have hCP : CellPassP xi Source.dense.fn.refine cellN cellTemps L ctx
      (worksetOf n st.lab split1 split2) (SpPair L ctx (worksetOf n st.lab split1 split2) w2 lo w split1
        split2 st.lab[split1]! st.lab[split2]!) :=
    fun hSp hf hm ht hso hb0 h12 h2n hcl1 hcl2 hbkt hwp hcv hp1 hp2 hp3 hp4 hQ =>
      wp_cellNT (by decide) D0_sem (cntHeadP_ok (by decide)) (cntHeadP_ok (by decide)) hSp
        (SpPair.ok d _ (by decide)) True.intro hf hm ht hso hb0 h12 h2n hcl1 hcl2 hbkt hwp hcv
        (fun _ => ⟨hp1, hp2, hp3, hp4⟩)
        fun le' m' aw' h1 h2 h3 h4 => hQ le' m' aw' h1 h2 h3
          (h4.elim fun bv h => ⟨bv, h.1, fun x hx => h.2.1 x (.inr hx), h.2.2 rfl⟩)
  refine wp_cellLoopNL (by decide) (by decide) hCP (SpPair.ok d _ (by decide)) (st0 := st1)
    (stc := st1) (R := refineNontrivial ctx L.level split1 split2 st)
    hok hcap2 ⟨hso.labSize, hso.labOk, hso.ptnSize, hso.ptnEnd⟩
    ⟨{  mem := ⟨aw, hm2.congr rfl rfl rfl rfl⟩
        unch := Unch.refl _ _
        keep := Alloc.KeepA.refl _
        tmp := (ht3.set _ (by decide)).set _ (by decide)
        sp := ⟨⟨⟨hw2, hr2, hwsp2⟩,
          by simp (disch := decide) only [temps_gso]; exact hlo,
          by simp (disch := decide) only [temps_gso]; exact hwn,
          hwin, hz⟩,
          by simp (disch := decide) only [temps_gso]; exact hs1',
          by simp (disch := decide) only [temps_gso]; exact hs2',
          by simp (disch := decide) only [temps_gso, temps_gss]; rfl,
          by simp (disch := decide) only [temps_gso, temps_gss]; rfl,
          hlabs _ (by omega), hlabs _ (by omega), h12, h2n,
          fun hp c hc => by
            subst hp
            exact cardInter_pair hsym st.lab split1
              (fun he => by have := hinj _ _ (by omega) (by omega) he; omega)
              (hlabs _ (by omega)) (hlabs _ (by omega)) hc⟩
        pn := Nat.zero_le _
        fuel := ⟨n, by omega, hR⟩
        agree := fun _ _ _ => rfl
        ok := ⟨hso.labSize, hso.labOk, hso.ptnSize, hso.ptnEnd⟩
        small := hi.ptnSmall
        nc := Nat.le_add_right _ _
        hint := hi.hint
        maxpos := hi.maxpos
        code := by have := mash_lt st.longcode (split2 - split1 + 1); exact Nat.lt_trans this (by decide) },
      ⟨0, cvx, by rw [temps_gso _ _ (by decide), temps_gss]; rfl, hcvx2, CellList.PassL.init hLx⟩,
      pvx, by
        simp (disch := decide) only [temps_gso]
        rw [gs _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hptx,
      hpax2, hpox⟩
    (by rw [temps_gss]; rfl) ?_
  rintro le' m' ⟨hP, ⟨prev', cv', -, hcv', hL'⟩, pv', hpt', hpa', hpo'⟩
  obtain ⟨aw', hm'⟩ := hP.mem
  refine hQ le' m' ⟨aw', hm', hP.tmp,
    { ok := hP.ok, ptnSmall := hP.small,
      ncSmall := by have := hP.nc; have h2 : st1.numcells = st.numcells := rfl; omega,
      hint := hP.hint, maxpos := hP.maxpos, code := hP.code }⟩
    ⟨⟨⟨cv', hcv', CellList.PassL.done (by omega) hL'⟩, pv', hpa', hpo'⟩, hpt', hcap2⟩ ?_
    (((Alloc.KeepA.of_keep hu1 hk1).trans hk2).trans hP.keep)
  refine ((hu1.trans hu2).mono fun z hz => .inr (.inr (.inr (.inr (.inr (.inr (.inl hz))))))).trans
    (hP.unch.mono fun z hz => ?_)
  rcases hz with h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

end NautyVerified.Proofs.Refine
