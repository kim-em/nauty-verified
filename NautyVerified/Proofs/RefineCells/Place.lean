import NautyVerified.Proofs.RefineCells.Temps

/-!
# The bucket loops and the placement

`wp_zero`, `wp_fill`, `wp_place`, `wp_copy`: the model's `zero`, `fill`, `place`
and `copy`.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.RefineCells (Par St Scan bit mash)

variable {xi : ExternalCalls}

/-- `i = lo; for (; i <= hi; ++i) body`, with `A k` holding after `k` rounds
(`i = lo + k`). -/
theorem plc_forLe {f : function} {Q : Post} {le : temp_env} {m : mem}
    (iv hv lv : ident) (body : statement) (lo hi : Nat) (hlo : lo ≤ hi + 1)
    (hhi : hi + 1 < 2147483648)
    (hlv : PTree.get lv le = some (.Vint (ir lo)))
    (A : Nat → temp_env → mem → Prop)
    (hA : ∀ k le m, A k le m → PTree.get hv le = some (.Vint (ir hi)))
    (hset : ∀ k le m v, A k le m → A k (PTree.set iv v le) m)
    (hinit : A 0 le m)
    (hbody : ∀ k le m, lo + k ≤ hi → A k le m → PTree.get iv le = some (.Vint (ir (lo + k : Nat))) →
      Wp xi ge f body { normal := fun t _ le' m' => (t = E0 ∧
        PTree.get iv le' = some (.Vint (ir (lo + k : Nat))) ∧ A (k + 1) le' m') } empty_env le m)
    (hexit : ∀ le m, A (hi + 1 - lo) le m → Q.normal E0 empty_env le m) :
    Wp xi ge f (.Ssequence (sk (.Sset iv (tv lv)))
      (.Sloop (.Ssequence (sk (.Sifthenelse (.Ebinop .Ole (tv iv) (tv hv) tint) .Sskip .Sbreak)) body)
        (incr iv))) Q empty_env le m := by
  let K := hi + 1 - lo
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hlv, E0_append]
  refine wp_loop (I := fun v t e' le' m' => t = E0 ∧ e' = empty_env ∧ ∃ k, k ≤ K ∧ v = K - k ∧
      PTree.get iv le' = some (.Vint (ir (lo + k : Nat))) ∧ A k le' m')
    (J := fun v t e' le' m' => t = E0 ∧ e' = empty_env ∧ ∃ k, k < K ∧ v = K - k ∧
      PTree.get iv le' = some (.Vint (ir (lo + k : Nat))) ∧ A (k + 1) le' m') ?_ ?_
    (n := K) ⟨rfl, rfl, 0, Nat.zero_le _, rfl, by simp, hset _ _ _ _ hinit⟩
  · rintro v t e' le' m' ⟨rfl, rfl, k, hk, rfl, hi', hAk⟩
    have hh := hA _ _ _ hAk
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hi', hh, typeof, cop]
    rw [ir_lt (a := (hi : Int)) (b := ((lo + k : Nat) : Int)) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩]
    by_cases hkK : k = K
    · rw [ite_eq_right (by simp; omega)]
      apply wp_break
      subst hkK
      exact hexit _ _ hAk
    · rw [ite_eq_left (by simp; omega)]
      apply wp_skip
      simp only [E0_append]
      refine wp_conseq ?_ ?_ ?_ ?_ (wp_env (hbody k le' m' (by omega) hAk hi'))
      · rintro t e'' le'' m'' ⟨rfl, rfl, hi'', hA''⟩
        exact ⟨by simp, rfl, k, by omega, rfl, hi'', hA''⟩
      · intro _ _ _ _ h; exact h.elim
      · intro _ _ _ _ h; exact h.elim
      · intro _ _ _ h; exact h.elim
  · rintro v t e' le' m' ⟨rfl, rfl, k, hk, rfl, hi', hAk⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hi', typeof, cop, ir_add]
    refine ⟨K - (k + 1), by omega, by simp, by simp, k + 1, by omega, rfl, ?_, hset _ _ _ _ hAk⟩
    rw [temps_gss]; push_cast; rw [Int.add_assoc]

theorem wp_zero {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    {bmin bmax : Nat} (hbmax : bmax ≤ C.P.n + 1) (hbmin : bmin ≤ bmax)
    (hbmin' : PTree.get dense.id.«bmin» le = some (.Vint (ir bmin)))
    (hbmax' : PTree.get dense.id.«bmax» le = some (.Vint (ir bmax)))
    (hQ : ∀ le' m', Frame [dense.id.«i»] le le' →
      MemOk C m' { s with bucket := RefineCells.zero s.bucket (bmax + 1 - bmin) bmin } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«bmin»))) zeroLoop) Q empty_env le m := by
  have hm := hD.m_lt
  have hn := hD.n_le
  refine plc_forLe _ _ _ _ bmin bmax (by omega) (by omega) hbmin'
    (fun k le' m' => Frame [dense.id.«i»] le le' ∧ ∃ b,
      RefineCells.zero b (bmax + 1 - bmin - k) (bmin + k) = RefineCells.zero s.bucket (bmax + 1 - bmin) bmin ∧
      MemOk C m' { s with bucket := b })
    (fun k le' m' h => by rw [h.1.get (by decide)]; exact hbmax')
    (fun k le' m' v h => ⟨h.1.set' (by simp) v, h.2⟩)
    ⟨Frame.refl _ _, s.bucket, by simp, hM⟩ ?_ ?_
  · rintro k le' m' hk ⟨hfr, b, hz, hM'⟩ hi'
    have hF' := hF.frame hfr
    wp_step; wp_step
    refine wp_storeI hM'.bucket (by omega) hF'.bucket (c := bmin + k) (by omega) (a := tv dense.id.«i») hi' rfl
      (x := 0) rfl rfl ?_
    intro m2 hst harr
    refine ⟨rfl, hi', hfr, RefineCells.upd b (bmin + k) 0, ?_, hM'.setBucket (by omega) hst harr⟩
    rw [show bmax + 1 - bmin - k = (bmax + 1 - bmin - (k + 1)) + 1 by omega, RefineCells.zero] at hz
    rw [← hz, show bmin + (k + 1) = bmin + k + 1 by omega]
  · rintro le' m' ⟨hfr, b, hz, hM'⟩
    rw [show bmax + 1 - bmin - (bmax + 1 - bmin) = 0 by omega, RefineCells.zero] at hz
    exact hQ le' m' hfr (hz ▸ hM')

theorem wp_fill {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    {cell1 cell2 : Nat} (h12 : cell1 ≤ cell2) (h2 : cell2 < C.P.n)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ s.count j ∧ s.count j ≤ C.P.n + 1)
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hc2 : PTree.get dense.id.«cell2» le = some (.Vint (ir cell2)))
    (hQ : ∀ le' m', Frame [dense.id.«i»] le le' →
      MemOk C m' { s with bucket := RefineCells.fill s.count s.bucket (cell2 + 1 - cell1) cell1 } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«cell1»))) fillLoop) Q empty_env le m := by
  have hm := hD.m_lt
  have hn := hD.n_le
  refine plc_forLe _ _ _ _ cell1 cell2 (by omega) (by omega) hc1
    (fun k le' m' => Frame [dense.id.«i»] le le' ∧ ∃ b,
      RefineCells.fill s.count b (cell2 + 1 - cell1 - k) (cell1 + k) =
        RefineCells.fill s.count s.bucket (cell2 + 1 - cell1) cell1 ∧
      MemOk C m' { s with bucket := b })
    (fun k le' m' h => by rw [h.1.get (by decide)]; exact hc2)
    (fun k le' m' v h => ⟨h.1.set' (by simp) v, h.2⟩)
    ⟨Frame.refl _ _, s.bucket, by simp, hM⟩ ?_ ?_
  · rintro k le' m' hk ⟨hfr, b, hz, hM'⟩ hi'
    have hF' := hF.frame hfr
    obtain ⟨h0, h1⟩ := hcnt (cell1 + k) (by omega) hk
    have hcr : Exec.evalExpr ge empty_env le' m' (ix dense.id.«count» (tv dense.id.«i»)) =
        some (.Vint (ir (((s.count (cell1 + k)).toNat : Nat) : Int))) := by
      rw [eval_ix hM'.count (by omega) hF'.count (c := cell1 + k) (by omega) (a := tv dense.id.«i») hi' rfl,
        Int.toNat_of_nonneg h0]
    have hbr := eval_ix hM'.bucket (by omega) hF'.bucket (c := (s.count (cell1 + k)).toNat) (by omega)
      hcr rfl
    wp_step; wp_step
    refine wp_storeI hM'.bucket (by omega) hF'.bucket (c := (s.count (cell1 + k)).toNat) (by omega) hcr rfl
      (x := b (s.count (cell1 + k)).toNat + 1) ?_ rfl ?_
    · rw [Exec.evalExpr, hbr]
      simp only [Exec.evalExpr, typeof, cop, ir_add]
    intro m2 hst harr
    refine ⟨rfl, hi', hfr, RefineCells.upd b (s.count (cell1 + k)).toNat (b (s.count (cell1 + k)).toNat + 1),
      ?_, hM'.setBucket (by omega) hst harr⟩
    rw [show cell2 + 1 - cell1 - k = (cell2 + 1 - cell1 - (k + 1)) + 1 by omega, RefineCells.fill] at hz
    rw [← hz, show cell1 + (k + 1) = cell1 + k + 1 by omega]
  · rintro le' m' ⟨hfr, b, hz, hM'⟩
    rw [show cell2 + 1 - cell1 - (cell2 + 1 - cell1) = 0 by omega, RefineCells.fill] at hz
    exact hQ le' m' hfr (hz ▸ hM')

/-- `S` is the scan's start of each group (`ScanInv.start`); `place` then writes
`workperm` inside the cell only, with vertices. -/
theorem wp_place {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    (hlab : ∀ i < C.P.n, 0 ≤ s.lab i ∧ s.lab i < C.P.n)
    {cell1 cell2 bmin bmax : Nat} (h12 : cell1 < cell2) (h2 : cell2 < C.P.n) (hbmax : bmax ≤ C.P.n + 1)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ s.count j ∧ bmin ≤ (s.count j).toNat ∧ (s.count j).toNat ≤ bmax)
    (hS : ∀ v, bmin ≤ v → v ≤ bmax → 0 < N s.count cell1 cell2 v →
      (cell1 : Int) ≤ s.bucket v ∧ s.bucket v + N s.count cell1 cell2 v ≤ cell2 + 1)
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hc2 : PTree.get dense.id.«cell2» le = some (.Vint (ir cell2)))
    (hQ : ∀ le' m', Frame [dense.id.«i», idOf 706] le le' →
      PlaceInv C.P.n s.count cell1 cell2 bmin bmax s.bucket (cell2 + 1)
        (RefineCells.place s.count s.lab (cell2 + 1 - cell1) cell1 s.bucket s.workperm).1
        (RefineCells.place s.count s.lab (cell2 + 1 - cell1) cell1 s.bucket s.workperm).2 →
      (∀ p, (p < cell1 ∨ cell2 < p) →
        (RefineCells.place s.count s.lab (cell2 + 1 - cell1) cell1 s.bucket s.workperm).2 p = s.workperm p) →
      MemOk C m' { s with
        bucket := (RefineCells.place s.count s.lab (cell2 + 1 - cell1) cell1 s.bucket s.workperm).1,
        workperm := (RefineCells.place s.count s.lab (cell2 + 1 - cell1) cell1 s.bucket s.workperm).2 } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«cell1»))) placeLoop) Q empty_env le m := by
  have hm := hD.m_lt
  have hn := hD.n_le
  refine plc_forLe _ _ _ _ cell1 cell2 (by omega) (by omega) hc1
    (fun k le' m' => Frame [dense.id.«i», idOf 706] le le' ∧ ∃ b w,
      RefineCells.place s.count s.lab (cell2 + 1 - cell1 - k) (cell1 + k) b w =
        RefineCells.place s.count s.lab (cell2 + 1 - cell1) cell1 s.bucket s.workperm ∧
      PlaceInv C.P.n s.count cell1 cell2 bmin bmax s.bucket (cell1 + k) b w ∧
      (∀ p, (p < cell1 ∨ cell2 < p) → w p = s.workperm p) ∧
      MemOk C m' { s with bucket := b, workperm := w })
    (fun k le' m' h => by rw [h.1.get (by decide)]; exact hc2)
    (fun k le' m' v h => ⟨h.1.set' (by simp) v, h.2⟩)
    ⟨Frame.refl _ _, s.bucket, s.workperm, by simp, PlaceInv.init s.bucket s.workperm,
      fun _ _ => rfl, hM⟩ ?_ ?_
  · rintro k le' m' hk ⟨hfr, b, w, hz, hP, hout, hM'⟩ hi'
    have hF' := hF.frame hfr
    obtain ⟨h0, h1, h1'⟩ := hcnt (cell1 + k) (by omega) hk
    obtain ⟨hp1, hp2, hP'⟩ := PlaceInv.step s.lab hP (by omega) hk
      (fun j a b => (hcnt j a b).2) hS (hlab (cell1 + k) (by omega))
    have hcr : ∀ {le2 : temp_env} {m2 : mem} {s2 : St}, Fix C le2 → MemOk C m2 s2 → s2.count = s.count →
        PTree.get dense.id.«i» le2 = some (.Vint (ir (cell1 + k : Nat))) →
        Exec.evalExpr ge empty_env le2 m2 (ix dense.id.«count» (tv dense.id.«i»)) =
          some (.Vint (ir (((s.count (cell1 + k)).toNat : Nat) : Int))) := by
      intro le2 m2 s2 hF2 hM2 hs2 hi2
      rw [eval_ix hM2.count (by omega) hF2.count (c := cell1 + k) (by omega) (a := tv dense.id.«i») hi2 rfl,
        Int.toNat_of_nonneg h0, ← hs2]
    have hbr := eval_ix hM'.bucket (by omega) hF'.bucket (c := (s.count (cell1 + k)).toNat) (by omega)
      (hcr hF' hM' rfl hi') rfl
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [hbr]
    dsimp only
    generalize hc : (s.count (cell1 + k)).toNat = c at hp1 hp2 hP' hcr
    have hfr2 := hfr.set' (x := idOf 706) (by simp) (.Vint (ir (b c)))
    have hF2 := hF.frame hfr2
    have hi2 : PTree.get dense.id.«i» (PTree.set (idOf 706) (.Vint (ir (b c))) le') =
        some (.Vint (ir (cell1 + k : Nat))) := by rw [temps_gso _ _ (by decide)]; exact hi'
    have hc' : c < C.P.n + 2 := by omega
    refine wp_storeI hM'.bucket (by omega) hF2.bucket hc' (hcr hF2 hM' rfl hi2) rfl
      (x := b c + 1) ?_ rfl ?_
    · simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add]
    intro m3 hst3 harr3
    have hM3 := hM'.setBucket hc' hst3 harr3
    have hpn : (b c).toNat < C.P.n := by omega
    refine wp_storeI hM3.wp (by omega) hF2.wp (c := (b c).toNat) hpn (a := tv (idOf 706)) ?_ rfl
      (x := s.lab (cell1 + k))
      (eval_ix (e := empty_env) hM3.lab (by omega) hF2.lab (c := cell1 + k) (by omega) (a := tv dense.id.«i»)
        hi2 rfl) rfl ?_
    · show PTree.get _ _ = _
      rw [temps_gss, Int.toNat_of_nonneg (by omega)]
    intro m4 hst4 harr4
    have hM4 := hM3.setWp hpn hst4 harr4
    refine ⟨rfl, hi2, hfr2, RefineCells.upd b c (b c + 1), RefineCells.upd w (b c).toNat (s.lab (cell1 + k)),
      ?_, ?_, ?_, hM4⟩
    · rw [show cell2 + 1 - cell1 - k = (cell2 + 1 - cell1 - (k + 1)) + 1 by omega, RefineCells.place] at hz
      rw [← hz, show cell1 + (k + 1) = cell1 + k + 1 by omega, hc]
    · rw [show cell1 + (k + 1) = cell1 + k + 1 by omega]; exact hP'
    · intro q hq
      simp only [RefineCells.upd]
      rw [ite_eq_right (by omega)]
      exact hout q hq
  · rintro le' m' ⟨hfr, b, w, hz, hP, hout, hM'⟩
    rw [show cell2 + 1 - cell1 - (cell2 + 1 - cell1) = 0 by omega, RefineCells.place] at hz
    have h := hQ le' m' hfr
    rw [← hz] at h
    rw [show cell1 + (cell2 + 1 - cell1) = cell2 + 1 by omega] at hP
    exact h hP hout hM'

theorem wp_copy {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    {cell1 cell2 : Nat} (h12 : cell1 ≤ cell2) (h2 : cell2 < C.P.n)
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hc2 : PTree.get dense.id.«cell2» le = some (.Vint (ir cell2)))
    (hQ : ∀ le' m', Frame [dense.id.«i»] le le' →
      MemOk C m' { s with lab := RefineCells.copy s.workperm (cell2 + 1 - cell1) cell1 s.lab } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«cell1»))) copyLoop) Q empty_env le m := by
  have hm := hD.m_lt
  have hn := hD.n_le
  refine plc_forLe _ _ _ _ cell1 cell2 (by omega) (by omega) hc1
    (fun k le' m' => Frame [dense.id.«i»] le le' ∧ ∃ l,
      RefineCells.copy s.workperm (cell2 + 1 - cell1 - k) (cell1 + k) l =
        RefineCells.copy s.workperm (cell2 + 1 - cell1) cell1 s.lab ∧
      MemOk C m' { s with lab := l })
    (fun k le' m' h => by rw [h.1.get (by decide)]; exact hc2)
    (fun k le' m' v h => ⟨h.1.set' (by simp) v, h.2⟩)
    ⟨Frame.refl _ _, s.lab, by simp, hM⟩ ?_ ?_
  · rintro k le' m' hk ⟨hfr, l, hz, hM'⟩ hi'
    have hF' := hF.frame hfr
    have hwr := eval_ix (e := empty_env) hM'.wp (by omega) hF'.wp (c := cell1 + k) (by omega) (a := tv dense.id.«i»)
      hi' rfl
    wp_step; wp_step
    refine wp_storeI hM'.lab (by omega) hF'.lab (c := cell1 + k) (by omega) (a := tv dense.id.«i») hi' rfl
      (x := s.workperm (cell1 + k)) hwr rfl ?_
    intro m2 hst harr
    refine ⟨rfl, hi', hfr, RefineCells.upd l (cell1 + k) (s.workperm (cell1 + k)),
      ?_, hM'.setLab (by omega) hst harr⟩
    rw [show cell2 + 1 - cell1 - k = (cell2 + 1 - cell1 - (k + 1)) + 1 by omega, RefineCells.copy] at hz
    rw [← hz, show cell1 + (k + 1) = cell1 + k + 1 by omega]
  · rintro le' m' ⟨hfr, l, hz, hM'⟩
    rw [show cell2 + 1 - cell1 - (cell2 + 1 - cell1) = 0 by omega, RefineCells.copy] at hz
    exact hQ le' m' hfr (hz ▸ hM')

end NautyVerified.Proofs.RefineCells
