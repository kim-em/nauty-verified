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
      simp only [List.countP_cons, List.countP_nil, this, Bool.false_eq_true, ite_false,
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

/-- The split of one cell after its counts, with the bucket tally: in dialect `D`,
with the placement's temporary `t`. -/
abbrev splitNTG (D : Dialect) (t : Common.AST.ident) : statement :=
  .Ssequence splitEq
    (.Ssequence (.Ssequence (Set.sk (.Sset dense.id.i (tv dense.id.bmin))) zeroLoop)
      (.Ssequence (.Ssequence (Set.sk (.Sset dense.id.i (tv dense.id.cell1))) tallyLoop)
        (splitRestG D t)))

theorem wp_splitNT {D : Dialect} (hD : D.Sem) {t : Common.AST.ident} (hT : NTemps [t])
    {f : function} {Q : Post} {le : temp_env} {m : mem} {n : Nat} {L : Loc} {ctx : Ctx n}
    {st : RefineSt n} {aw : Nat → Lib.Integers.int64} {ws : VSet n}
    {cell1 cell2 : Nat} {cv0 bv0 wv0 : Nat → val}
    (hMok : D.okM L.M) (hf : CFrame m L ctx st.lab) (hm : Mem m L ctx st aw) (ht : Tmp le L st)
    (hso : StOk n L.level st) (hb0 : SBound n st st cell1 cell1) (h12 : cell1 < cell2)
    (h2n : cell2 < n)
    (hbmin : PTree.get dense.id.bmin le =
      some (.Vint (ir (cmin (countsOf ctx st.lab ws cell1 cell2) : Nat))))
    (hbmax : PTree.get dense.id.bmax le =
      some (.Vint (ir (cmax (countsOf ctx st.lab ws cell1 cell2) : Nat))))
    (hcl1 : PTree.get dense.id.cell1 le = some (.Vint (ir cell1)))
    (hcl2 : PTree.get dense.id.cell2 le = some (.Vint (ir cell2)))
    (hcnt : ArrayAt m .Mint32 L.bc L.cb
      (cntVals (countsOf ctx st.lab ws cell1 cell2) cell1 (cell2 - cell1) cv0) n)
    (hbkt : ArrayAt m .Mint32 L.bB 0 bv0 L.capB)
    (hwp : ArrayAt m .Mint32 L.bW 0 wv0 L.capW)
    (hpos : D.pos = true → PTree.get dense.id.posp le = some (.Vptr L.bB (pospOfs n)) ∧
      2 * n + 2 ≤ L.capB ∧ CellList.IsEnd st.ptn L.level cell1 cell2 ∧
      bv0 (n + 2 + cell1) = .Vint (ir (cell2 : Int)))
    (hQ : ∀ le' m' aw', Mem m' L ctx (nontrivialCell ctx L.level ws cell1 cell2 st) aw' →
      Tmp le' L (nontrivialCell ctx L.level ws cell1 cell2 st) →
      CellOut n L.level st (nontrivialCell ctx L.level ws cell1 cell2 st) cell1 cell2 →
      (∃ bv, ArrayAt m' .Mint32 L.bB 0 bv L.capB ∧
        (∀ x, (D.pos = false ∨ x < n + 2 + cell1 ∨ n + 2 + cell2 < x) → n + 2 ≤ x → bv x = bv0 x) ∧
        (D.pos = true → ∀ c, cell1 ≤ c → c ≤ cell2 →
          CellList.Start (nontrivialCell ctx L.level ws cell1 cell2 st).ptn L.level c →
          ∃ e : Nat, bv (n + 2 + c) = .Vint (ir (e : Int)) ∧
            CellList.IsEnd (nontrivialCell ctx L.level ws cell1 cell2 st).ptn L.level c e)) →
      (∃ wv, ArrayAt m' .Mint32 L.bW 0 wv L.capW) →
      Unch m m' (cellW L) → Alloc.KeepA m m' →
      ArrayAt m' .Mint32 L.bc L.cb
        (cntVals (countsOf ctx st.lab ws cell1 cell2) cell1 (cell2 - cell1) cv0) n →
      (∀ z, z ∉ splitTempsG t → PTree.get z le' = PTree.get z le) →
      Q.normal E0 empty_env le' m' ∧ Q.cont E0 empty_env le' m') :
    Wp xi ge f (splitNTG D t) Q empty_env le m := by
  have hok := hf.ok
  have d := hok.wd
  have hnl := hok.nlt
  have hcapB := hf.capB
  have hcB := hok.capB
  generalize hcs : countsOf ctx st.lab ws cell1 cell2 = cs at *
  have hlen : cs.length = cell2 + 1 - cell1 := by rw [← hcs, countsOf_length]
  have hcle : ∀ o, cs[o]! ≤ n := fun o => by rw [← hcs]; exact countsOf_le ctx st.lab ws cell1 cell2 o
  have hBn : cmax cs ≤ n := by
    rw [cmax, ← pmax_last (k := cell2 - cell1) (by omega)]; exact pmax_le hcle (by omega)
  have hAB : cmin cs ≤ cmax cs := by
    rw [cmin, cmax, ← pmin_last (k := cell2 - cell1) (by omega),
      ← pmax_last (k := cell2 - cell1) (by omega)]
    exact pmin_le_pmax (by omega)
  wp_step; wp_step; wp_step
  apply wp_if_eval
  simp only [Exec.evalExpr, hbmin, hbmax, typeof, cop]
  rw [ir_eq (a := ((cmin cs : Nat) : Int)) (b := ((cmax cs : Nat) : Int)) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩]
  by_cases hE : cmin cs = cmax cs
  · rw [ite_eq_left (by simp [hE])]
    have heq := nontrivialCell_eqc ctx L.level ws st h12 (hcs ▸ hE)
    rw [hcs] at heq
    wp_step; wp_step; wp_step
    refine wp_mash ht.longcode hb0.code (i := cmin cs + cell1)
      (by rw [eval_add_ii (x := ((cmin cs : Nat) : Int)) (y := (cell1 : Int)) (e := empty_env)
            (le := le) (m := m) (a := tv dense.id.bmin) (b := tv dense.id.cell1) hbmin rfl hcl1 rfl]
          push_cast; rfl) rfl (by omega) ?_
    apply wp_continue
    simp only [E0_append]
    refine (hQ _ m aw ?_ ?_ ?_ ⟨_, hbkt, fun x _ _ => rfl, fun h c hc1 hc2 hst => ?_⟩ ⟨_, hwp⟩
      (Unch.refl _ _) (Alloc.KeepA.refl _) hcnt ?_).2
    · rw [heq]; exact hm.congr rfl rfl rfl rfl
    · rw [heq]; exact ht.setCode _
    · have hok2 := nontrivialCell_stOk (ctx := ctx) (workset := ws) (cell1 := cell1) hso h2n
      rw [heq] at hok2 ⊢
      have := mash_lt st.longcode (cmin cs + cell1)
      exact ⟨hok2, hb0.psmall, by simp only; omega, hb0.hint, hb0.maxpos, by simp only; omega⟩
    · obtain ⟨-, -, hie, hpe⟩ := hpos h
      rw [heq] at hst ⊢
      have hc : c = cell1 := by
        refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => ?_) hc1
        rcases hst with h0 | h0
        · omega
        · have := hie.run (c - 1) (by omega) (by omega); simp only at h0; omega
      subst hc
      exact ⟨cell2, hpe, hie⟩
    · intro z hz
      have : z ≠ dense.id.longcode := fun h => hz (h ▸ by simp [splitTempsG])
      rw [temps_gso _ _ this]
  · rw [ite_eq_right (by simp; omega)]
    apply wp_skip
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hbmin]
    refine wp_zeroLoop (temps_gss _ _ _) (by rw [temps_gso _ _ (by nscr)]; exact hbmax) hbkt hf.bkp
      (Ne.symm d.bB_g4) hAB (by omega) hcapB ?_
    intro le2 m2 hbk2 hu2 hk2 g2
    have hbkp2 : Mem.load .Mint64 m2 Block.naugraphBucket (zOfInt 0) =
        some (.Vptr L.bB Ptrofs.zero) := by rw [hu2.load _ _ _ (Ne.symm d.bB_g4)]; exact hf.bkp
    have g2' : ∀ z, z ≠ dense.id.i → PTree.get z le2 = PTree.get z le := fun z hz => by
      rw [g2 z hz, temps_gso _ _ hz]
    have hcnt2 := hcnt.unch hu2 d.bc_bB
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    rw [g2' _ (by nscr), hcl1]
    refine wp_tallyLoop (cs := cs) (A := cmin cs) (B := cmax cs) (bv0 := bv0) hok hcapB hlen h12
      h2n (fun c hc => ⟨cmin_le hc, le_cmax hc⟩) hBn (temps_gss _ _ _)
      (by rw [temps_gso _ _ (by nscr), g2' _ (by nscr)]; exact hcl2)
      (by rw [temps_gso _ _ (by nscr), g2' _ (by nscr)]; exact ht.count) hcnt2
      (hbk2.congr fun v _ => by simp [tallyVals]) hbkp2 ?_
    intro le3 m3 hbk3 hu3 hk3 g3
    have g3' : ∀ z, z ≠ dense.id.i → PTree.get z le3 = PTree.get z le := fun z hz => by
      rw [g3 z hz, temps_gso _ _ hz, g2' z hz]
    have hu13 : Unch m m3 (· = L.bB) := hu2.trans hu3
    have hk13 : Alloc.KeepA m m3 := hk2.trans hk3
    have hf3 := hf.unch (hu13.mono fun z hz => by simp [hz])
    have hcnt3 := hcnt.unch hu13 d.bc_bB
    have hm3 : Mem m3 L ctx st aw := hm.away hok (hu13.mono fun z hz => .inr (.inl hz))
      (hk13 L.bB) (hk13 L.bW) ⟨_, hcnt3⟩
    have ht3 : Tmp le3 L st := ht.away [dense.id.i] (by decide) fun z hz =>
      g3' z fun h => hz (h ▸ List.mem_singleton_self _)
    subst hcs
    refine wp_splitRest hD hT hMok hf3 hm3 ht3 hso hb0 h12 h2n
      (by rw [g3' _ (by nscr)]; exact hbmin) (by rw [g3' _ (by nscr)]; exact hbmax)
      (by rw [g3' _ (by nscr)]; exact hcl1) (by rw [g3' _ (by nscr)]; exact hcl2) hcnt3
      (bv0 := bv0) (hbk3.congr fun v _ => ?_) (hwp.unch hu13 d.bW_bB)
      (fun h => ⟨by rw [g3' _ (by nscr)]; exact (hpos h).1, (hpos h).2⟩) hE ?_
    · simp only [tallyVals, List.take_length]
      rfl
    intro le' m' aw' h1 h2 h3 h4 h5 hu' hk' hc' g'
    refine hQ le' m' aw' h1 h2 h3 h4 h5 ((hu13.mono fun z hz => ?_).trans hu') (hk13.trans hk') hc'
      fun z hz => by rw [g' z hz, g3' z fun h => hz (h ▸ by simp [splitTempsG])]
    exact .inr (.inr (.inr (.inr (.inr (.inr hz)))))

/-- One nonsingleton cell of the optimized `refine`: the first member's count `hd1`, the
window's start (SimplExpr's temporaries `tA`, `tB`), the other counts `cr`, then the split
`sp`. -/
abbrev cellNTG (hd1 : statement → statement) (tA tB : Common.AST.ident) (cr sp : statement) :
    statement :=
  .Ssequence (Set.sk (.Sset dense.id.i (tv dense.id.cell1)))
    (hd1 (.Ssequence
      (.Ssequence
        (.Ssequence
          (.Ssequence
            (.Ssequence (Set.sk (.Sset tA (.Ecast (tv dense.id.cnt) tint))) (.Sset dense.id.bmax (tv tA)))
            (.Sset tB (.Ecast (tv tA) tint)))
          (.Sset dense.id.bmin (tv tB)))
        (.Sassign (ix dense.id.count (tv dense.id.i)) (tv tB)))
      (.Ssequence cr sp)))

theorem cellN_D0 : cellN = cellNTG (cntHeadP (idOf 717) (idOf 718) (idOf 719) (idOf 720))
    (idOf 721) (idOf 722) (countRestTG (cntHeadP (idOf 724) (idOf 725) (idOf 726) (idOf 727))
      (idOf 723)) (splitNTG D0 (idOf 728)) := rfl

/-- The temporaries one cell of the optimized pass assigns. -/
abbrev cellTempsTG (t1 : Common.AST.ident) (hts2 : List Common.AST.ident)
    (hts1 : List Common.AST.ident) (tA tB t : Common.AST.ident) : List Common.AST.ident :=
  cntTempsTG t1 hts2 ++ (hdTemps hts1 ++ [tA, tB]) ++ splitTempsG t

/-- `refine`'s temporaries of `splitN`. -/
abbrev splitTemps : List Common.AST.ident := splitTempsG (idOf 728)

/-- `refine`'s temporaries of one cell. -/
abbrev cellTemps : List Common.AST.ident :=
  cellTempsTG (idOf 723) [idOf 724, idOf 725, idOf 726, idOf 727]
    [idOf 717, idOf 718, idOf 719, idOf 720] (idOf 721) (idOf 722) (idOf 728)

theorem wp_cellNT {hd1 hd2 : statement → statement} {hts1 hts2 : List Common.AST.ident}
    {tA tB t t1 : Common.AST.ident} (hT : NTemps ([tA, tB, t, t1] ++ hts2 ++ hts1))
    {D : Dialect} (hD : D.Sem)
    {f : function} {Q : Post} {le : temp_env} {m : mem} {n : Nat} {L : Loc} {ctx : Ctx n}
    {st : RefineSt n} {aw : Nat → Lib.Integers.int64} {ws : VSet n}
    {Sp : temp_env → mem → Prop} {cell1 cell2 : Nat} {bv0 wv0 cv0 : Nat → val}
    (hH1 : CountHead xi f hd1 hts1 L ctx ws Sp) (hH2 : CountHead xi f hd2 hts2 L ctx ws Sp)
    (hSp : Sp le m) (hSo : SpOk Sp L (cellTempsTG t1 hts2 hts1 tA tB t)) (hMok : D.okM L.M)
    (hf : CFrame m L ctx st.lab) (hm : Mem m L ctx st aw) (ht : Tmp le L st)
    (hso : StOk n L.level st) (hb0 : SBound n st st cell1 cell1) (h12 : cell1 < cell2)
    (h2n : cell2 < n)
    (hcl1 : PTree.get dense.id.cell1 le = some (.Vint (ir cell1)))
    (hcl2 : PTree.get dense.id.cell2 le = some (.Vint (ir cell2)))
    (hbkt : ArrayAt m .Mint32 L.bB 0 bv0 L.capB)
    (hwp : ArrayAt m .Mint32 L.bW 0 wv0 L.capW) (hcv0 : ArrayAt m .Mint32 L.bc L.cb cv0 n)
    (hpos : D.pos = true → PTree.get dense.id.posp le = some (.Vptr L.bB (pospOfs n)) ∧
      2 * n + 2 ≤ L.capB ∧ CellList.IsEnd st.ptn L.level cell1 cell2 ∧
      bv0 (n + 2 + cell1) = .Vint (ir (cell2 : Int)))
    (hQ : ∀ le' m' aw', Mem m' L ctx (nontrivialCell ctx L.level ws cell1 cell2 st) aw' →
      Tmp le' L (nontrivialCell ctx L.level ws cell1 cell2 st) →
      CellOut n L.level st (nontrivialCell ctx L.level ws cell1 cell2 st) cell1 cell2 →
      (∃ bv, ArrayAt m' .Mint32 L.bB 0 bv L.capB ∧
        (∀ x, (D.pos = false ∨ x < n + 2 + cell1 ∨ n + 2 + cell2 < x) → n + 2 ≤ x → bv x = bv0 x) ∧
        (D.pos = true → ∀ c, cell1 ≤ c → c ≤ cell2 →
          CellList.Start (nontrivialCell ctx L.level ws cell1 cell2 st).ptn L.level c →
          ∃ e : Nat, bv (n + 2 + c) = .Vint (ir (e : Int)) ∧
            CellList.IsEnd (nontrivialCell ctx L.level ws cell1 cell2 st).ptn L.level c e)) →
      (∃ wv, ArrayAt m' .Mint32 L.bW 0 wv L.capW) →
      Unch m m' (cellW L) → Alloc.KeepA m m' →
      ArrayAt m' .Mint32 L.bc L.cb
        (cntVals (countsOf ctx st.lab ws cell1 cell2) cell1 (cell2 - cell1) cv0) n →
      (∀ z, z ∉ cellTempsTG t1 hts2 hts1 tA tB t → PTree.get z le' = PTree.get z le) →
      Q.normal E0 empty_env le' m' ∧ Q.cont E0 empty_env le' m') :
    Wp xi ge f (cellNTG hd1 tA tB (countRestTG hd2 t1) (splitNTG D t)) Q empty_env le m := by
  have hok := hf.ok
  have d := hok.wd
  have hnl := hok.nlt
  have hli := hf.labs cell1 (by omega)
  simp only [cellNTG, Set.sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hcl1]
  have ht1 : Tmp (PTree.set dense.id.i (.Vint (ir cell1)) le) L st := ht.set _ (by nscr)
  refine hH1 (hSo.temps hSp fun z hz => temps_gso _ _ fun h => hz (h ▸ by simp [cellTempsTG]))
    hf ht1 (temps_gss _ _ _) (by omega) ?_
  intro le2 hcnt2 g2
  have hc0 : ws.cardInter ctx.g[st.lab[cell1]!]! = (countsOf ctx st.lab ws cell1 cell2)[0]! := by
    rw [countsOf_get ctx st.lab ws (by omega), Nat.add_zero]
  rw [hc0] at hcnt2
  generalize hcs : countsOf ctx st.lab ws cell1 cell2 = cs at *
  have hlen : cs.length = cell2 + 1 - cell1 := by rw [← hcs, countsOf_length]
  have hc0n : cs[0]! ≤ n := by rw [← hcs]; exact countsOf_le ctx st.lab ws cell1 cell2 0
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hcnt2, typeof, cop]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gso _ _ (show tA ≠ dense.id.bmax by nscr), temps_gss,
    typeof, cop]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  have hT2 : Tmp le2 L st := ht1.of (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr)) (g2 _ (by nscr))
  let c0 := ((cs[0]! : Nat) : Int)
  let le3 := PTree.set dense.id.bmin (.Vint (ir c0)) (PTree.set tB (.Vint (ir c0))
    (PTree.set dense.id.bmax (.Vint (ir c0)) (PTree.set tA (.Vint (ir c0)) le2)))
  have ht3 : Tmp le3 L st := (((hT2.set _ (by nscr)).set _ (by nscr)).set _ (by nscr)).set _
    (by nscr)
  have g3 : ∀ z, z ≠ dense.id.bmin → z ≠ tB → z ≠ dense.id.bmax → z ≠ tA →
      PTree.get z le3 = PTree.get z le2 := fun z h1 h2 h3 h4 => by
    simp only [le3]; rw [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3, temps_gso _ _ h4]
  have hi3 : PTree.get dense.id.i le3 = some (.Vint (ir cell1)) := by
    rw [g3 _ (by nscr) (by nscr) (by nscr) (by nscr),
      g2 _ (by nscr), temps_gss]
  refine wp_storeV hcv0 (by omega) dense.id.count ht3.count (tv dense.id.i) cell1 (by omega) hi3 rfl
    (tv tB) c0 (by
      show PTree.get _ _ = _
      simp only [le3]; rw [temps_gso _ _ (show tB ≠ dense.id.bmin by nscr), temps_gss])
    rfl ?_
  intro m1 hca1 hu1 hk1
  have hf1 := hf.unch (hu1.mono fun z hz => by simp [hz])
  have hne0 : 0 < cs.length := by omega
  wp_step
  have hsub : ([t1] ++ hts2).Sublist ([tA, tB, t, t1] ++ hts2 ++ hts1) :=
    List.Sublist.trans (List.sublist_append_right [tA, tB, t] _) (List.sublist_append_left _ _)
  have hSp3 : Sp le3 m1 := by
    refine hSo.temps (hSo.unch hSp hu1 fun z hz => .inr (.inr (.inr (.inl hz)))) fun z hz => ?_
    have e : ∀ y ∈ cellTempsTG t1 hts2 hts1 tA tB t, z ≠ y := fun y hy h => hz (h ▸ hy)
    rw [g3 z (e _ (by simp)) (e _ (by simp)) (e _ (by simp)) (e _ (by simp)),
      g2 z (fun h => hz (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h)))),
      temps_gso _ _ (e _ (by simp))]
  refine wp_countRestT (hT.sublist hsub) hH2 hSp3
    (hSo.mono fun z hz => List.mem_append_left _ (List.mem_append_left _ hz))
    (cv0 := cv0) hf1 ht3 h12 h2n hi3
    (by rw [g3 _ (by nscr) (by nscr) (by nscr) (by nscr),
      g2 _ (by nscr), temps_gso _ _ (by nscr)]; exact hcl2)
    (by rw [hcs, pmin_zero hne0]; simp only [le3, temps_gss]; rfl)
    (by
      rw [hcs, pmax_zero hne0]; simp only [le3]
      rw [temps_gso _ _ (show dense.id.bmax ≠ dense.id.bmin by nscr),
        temps_gso _ _ (show dense.id.bmax ≠ tB by nscr), temps_gss])
    (by
      rw [hcs]
      refine hca1.congr fun p _ => ?_
      simp only [cntVals, upd]
      by_cases hp : p = cell1
      · subst hp; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]
      · rw [ite_eq_right hp, ite_eq_right (by omega)]) ?_
  intro le4 m4 hmin4 hmax4 hca4 hu4 hk4 g4
  rw [hcs] at hmin4 hmax4 hca4
  have hk : cell2 - cell1 + 1 = cs.length := by omega
  rw [pmin_last hk] at hmin4
  rw [pmax_last hk] at hmax4
  have hu14 : Unch m m4 (· = L.bc) := hu1.trans hu4
  have hf4 := hf.unch (hu14.mono fun z hz => by simp [hz])
  have hkA : Alloc.KeepA m m4 := hk1.trans hk4
  have hm4 : Mem m4 L ctx st aw := hm.away hok (hu14.mono fun z hz => .inl hz)
    (hkA L.bB) (hkA L.bW) ⟨_, hca4⟩
  have hwp4 := hwp.unch hu14 (Ne.symm d.bc_bW)
  have hbkt4 := hbkt.unch hu14 (Ne.symm d.bc_bB)
  have g43 : ∀ z, z ∉ cntTempsTG t1 hts2 → z ∉ hdTemps hts1 → z ≠ tB → z ≠ tA →
      PTree.get z le4 = PTree.get z le := fun z hz hz2 h1 h2 => by
    have e : ∀ y ∈ cntTempsTG t1 hts2, z ≠ y := fun y hy h => hz (h ▸ hy)
    rw [g4 z hz, g3 z (e _ (by simp)) h1 (e _ (by simp)) h2, g2 z hz2, temps_gso _ _ (e _ (by simp))]
  have hcl14 : PTree.get dense.id.cell1 le4 = some (.Vint (ir cell1)) := by
    rw [g43 _ (by nscr) (by nscr) (by nscr) (by nscr)]
    exact hcl1
  have hcl24 : PTree.get dense.id.cell2 le4 = some (.Vint (ir cell2)) := by
    rw [g43 _ (by nscr) (by nscr) (by nscr) (by nscr)]
    exact hcl2
  have ht4 : Tmp le4 L st := ht.of (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr)) (g43 _ (by nscr) (by nscr) (by nscr) (by nscr))
  have hcs0 := hcs
  rw [← hcs] at hmin4 hmax4 hca4 hcs
  refine wp_splitNT hD (hT.sublist (List.singleton_sublist.2 (by simp))) (wv0 := wv0) (bv0 := bv0)
    hMok hf4 hm4 ht4 hso hb0 h12 h2n hmin4 hmax4 hcl14 hcl24 hca4 hbkt4 hwp4
    (fun h => ⟨by rw [g43 _ (by nscr) (by nscr) (by nscr) (by nscr)]; exact (hpos h).1, (hpos h).2⟩) ?_
  intro le5 m5 aw5 hm5 ht5 hco5 hbk5 hwk5 hu5 hk5 hc5 g5
  refine hQ le5 m5 aw5 hm5 ht5 hco5 hbk5 hwk5 ?_ (hkA.trans hk5) (hcs0 ▸ hc5) ?_
  · exact (hu14.mono fun z hz => .inr (.inr (.inr (.inl hz)))).trans hu5
  · intro z hz
    rw [g5 z fun h => hz (List.mem_append_right _ h)]
    exact g43 z (fun h => hz (List.mem_append_left _ (List.mem_append_left _ h)))
      (fun h => hz (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h))))
      (fun h => hz (h ▸ by simp)) (fun h => hz (h ▸ by simp))

end NautyVerified.Proofs.Refine
