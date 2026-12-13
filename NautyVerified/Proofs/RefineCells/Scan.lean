import NautyVerified.Proofs.RefineCells.Temps
import NautyVerified.Proofs.RefineCells.Mash

/-!
# The group scan

`wp_scan`: `for (i = bmin; i <= bmax; ++i) if (bucket[i]) { ... }` is the model's
`scan` from `scan0`, keeping `ScanInv`.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.RefineCells (Par St Scan bit mash)

variable {xi : ExternalCalls}

/-! ## The pieces of one group -/

abbrev gMaxS : statement :=
  .Sifthenelse
    (.Ebinop .Ogt (.Ebinop .Osub (tv dense.id.«c2») (tv dense.id.«c1») tint) (tv dense.id.«maxcell») tint)
    (.Ssequence
      (sk (.Sset dense.id.«maxcell» (.Ebinop .Osub (tv dense.id.«c2») (tv dense.id.«c1») tint)))
      (sk (.Sset dense.id.«maxpos» (tv dense.id.«c1»))))
    .Sskip

abbrev gActS : statement :=
  .Sifthenelse
    (.Ebinop .One (tv dense.id.«c1») (tv dense.id.«cell1») tint)
    (.Ssequence
      (sk
        (.Sassign
          (aword (tv dense.id.«c1»))
          (.Ebinop .Oor (aword (tv dense.id.«c1»)) (nvBit (tv dense.id.«c1»)) tulong)))
      (.Ssequence
        (sk
          (.Sifthenelse
            (.Ebinop .Oeq
              (.Ebinop .Osub (tv dense.id.«c2») (tv dense.id.«c1») tint)
              (ci 1 tint)
              tint)
            (sk (.Sset dense.id.«hint» (tv dense.id.«c1»)))
            .Sskip))
        (sk
          (.Sassign
            (.Ederef (pi dense.id.«numcells») tint)
            (.Ebinop .Oadd (.Ederef (pi dense.id.«numcells») tint) (ci 1 tint) tint)))))
    .Sskip

abbrev gPtnS : statement :=
  .Sifthenelse
    (.Ebinop .Ole (tv dense.id.«c2») (tv dense.id.«cell2») tint)
    (sk
      (.Sassign
        (ix dense.id.«ptn» (.Ebinop .Osub (tv dense.id.«c2») (ci 1 tint) tint))
        (tv dense.id.«level»)))
    .Sskip

abbrev gPospS : statement :=
  .Sassign (ix dense.id.«posp» (tv dense.id.«c1»)) (.Ebinop .Osub (tv dense.id.«c2») (ci 1 tint) tint)

theorem scanGroup_eq : scanGroup =
    (.Ssequence
      (sk (.Sset dense.id.«c2» (.Ebinop .Oadd (tv dense.id.«c1») (ix dense.id.«bucket__1» (tv dense.id.«i»)) tint)))
      (.Ssequence
        (sk (.Sassign (ix dense.id.«bucket__1» (tv dense.id.«i»)) (tv dense.id.«c1»)))
        (.Ssequence
          (sk (mashS (.Ebinop .Oadd (tv dense.id.«i») (tv dense.id.«c1») tint)))
          (.Ssequence (sk gMaxS)
            (.Ssequence (sk gActS)
              (.Ssequence (sk gPtnS)
                (.Ssequence (sk gPospS) (sk (.Sset dense.id.«c1» (tv dense.id.«c2»)))))))))) := rfl

theorem wp_gMax {f : function} {Q : Post} {le : temp_env} {m : mem} {c k mc mp : Int}
    (hcc : PTree.get dense.id.«c1» le = some (.Vint (ir c)))
    (hc2 : PTree.get dense.id.«c2» le = some (.Vint (ir (c + k))))
    (hmc : PTree.get dense.id.«maxcell» le = some (.Vint (ir mc)))
    (hmp : PTree.get dense.id.«maxpos» le = some (.Vint (ir mp)))
    (hk : InInt k) (hmc' : InInt mc)
    (hQ : ∀ le', Frame [dense.id.«maxcell», dense.id.«maxpos»] le le' →
      PTree.get dense.id.«maxcell» le' = some (.Vint (ir (if k > mc then k else mc))) →
      PTree.get dense.id.«maxpos» le' = some (.Vint (ir (if k > mc then c else mp))) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f gMaxS Q empty_env le m := by
  apply wp_if_eval
  simp only [Exec.evalExpr, hcc, hc2, hmc, typeof, cop, ir_sub]
  have hk' : c + k - c = k := by omega
  rw [hk', ir_lt hmc' hk]
  by_cases h : k > mc
  · rw [ite_eq_left (by simpa using h)]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hcc, hc2, typeof, cop, ir_sub, hk']
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gso _ _ (show dense.id.«c1» ≠ dense.id.«maxcell» by decide), hcc]
    refine hQ _ ?_ ?_ ?_
    · exact ((Frame.refl _ _).set' (by simp) _).set' (by simp) _
    · rw [temps_gso _ _ (by decide), temps_gss, ite_eq_left h]
    · rw [temps_gss, ite_eq_left h]
  · rw [ite_eq_right (by simpa using h)]
    apply wp_skip
    refine hQ _ (Frame.refl _ _) ?_ ?_
    · rw [ite_eq_right h]; exact hmc
    · rw [ite_eq_right h]; exact hmp

theorem scanS_ofs_cell (ofs : ptrofs) :
    Ptrofs.unsigned ofs = elemOfs .Mint32 (base ofs) 0 := by
  unfold elemOfs
  rw [show csize .Mint32 * ((0 : Nat) : Int) = 0 by simp, Int.add_zero, zOfInt_intOfZ]

/-- `++*numcells`. -/
theorem wp_ncIncr {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s0 : St}
    (hF : Fix C le) (hM : MemOk C m s0)
    (hQ : ∀ m', MemOk C m' { s0 with numcells := s0.numcells + 1 } → Q.normal E0 empty_env le m') :
    Wp xi ge f (.Sassign (.Ederef (pi dense.id.«numcells») tint)
      (.Ebinop .Oadd (.Ederef (pi dense.id.«numcells») tint) (ci 1 tint) tint)) Q empty_env le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array hM.nc (show 0 < 1 by decide)
    (.Vint (ir (s0.numcells + 1))) rfl
  have hld : Exec.derefLoc tint m C.bnc C.onc .Full = some (.Vint (ir s0.numcells)) := by
    simp only [Exec.derefLoc, Cfrontend.Ctypes.access_mode]
    exact load_array hM.nc (i := 0) (by decide) (scanS_ofs_cell _)
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hF.nc, hld]
  simp only [typeof, cop, ir_add, Exec.assignLoc, Cfrontend.Ctypes.access_mode, Mem.storev]
  rw [scanS_ofs_cell C.onc, hst]
  exact hQ m' (MemOk.setNc hM hst harr')

theorem wp_gAct {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s0 : St}
    (hF : Fix C le) (hM : MemOk C m s0) (hD : Dims C.P) {c cell1 : Nat} {k h : Int}
    (hc : c < C.P.n) (hcl : cell1 < C.P.n) (hk : InInt k)
    (hcc : PTree.get dense.id.«c1» le = some (.Vint (ir c)))
    (hc2 : PTree.get dense.id.«c2» le = some (.Vint (ir (c + k))))
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hh : PTree.get dense.id.«hint» le = some (.Vint (ir h)))
    (hQ : ∀ le' m', Frame [dense.id.«hint»] le le' →
      PTree.get dense.id.«hint» le' = some (.Vint (ir (if c ≠ cell1 ∧ k = 1 then (c : Int) else h))) →
      MemOk C m' { s0 with
        active := if c ≠ cell1 then RefineCells.addElt s0.active c else s0.active,
        numcells := if c ≠ cell1 then s0.numcells + 1 else s0.numcells } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f gActS Q empty_env le m := by
  have hnl := hD.n_le
  have hml := hD.m_lt
  apply wp_if_eval
  simp only [Exec.evalExpr, hcc, hc1, typeof, cop]
  rw [ir_eq (a := (c : Int)) (b := (cell1 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases hce : c = cell1
  · subst hce
    rw [ite_eq_right (by simp)]
    apply wp_skip
    refine hQ le m (Frame.refl _ _) ?_ ?_
    · simpa using hh
    · simpa using hM
  · rw [ite_eq_left (by simp; omega)]
    have hce' : c ≠ cell1 := hce
    simp only [hce', ne_eq, not_false_eq_true, ite_true, true_and] at hQ
    have hcv : Exec.evalExpr ge empty_env le m (tv dense.id.«c1») = some (.Vint (ir (c : Nat))) := by
      simp only [Exec.evalExpr, hcc]
    wp_step; wp_step; wp_step
    refine wp_storeA hM.act (by omega) hF.act (c := c) (by omega) (by omega) hcv rfl
      (eval_orA hM.act (by omega) hF.act (by omega) (by omega) hcv rfl) rfl ?_
    intro m1 hst harr
    have hM1 := MemOk.setAct hM (by omega) hst harr
    have hrest : ∀ le1, Frame [dense.id.«hint»] le le1 →
        PTree.get dense.id.«hint» le1 = some (.Vint (ir (if k = 1 then (c : Int) else h))) →
        Wp xi ge f (sk (.Sassign (.Ederef (pi dense.id.«numcells») tint)
          (.Ebinop .Oadd (.Ederef (pi dense.id.«numcells») tint) (ci 1 tint) tint)))
          (Post.after E0 (Post.after E0 Q)) empty_env le1 m1 := by
      intro le1 hfr hh1
      wp_step; wp_step
      refine wp_ncIncr (hF.frame hfr) hM1 ?_
      intro m2 hM2
      exact hQ le1 m2 hfr hh1 hM2
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hcc, hc2, typeof, cop, ir_sub]
    have hkk : (c : Int) + k - c = k := by omega
    rw [hkk, show Lib.Integers.Int.repr (zOfInt 1) = ir 1 from rfl, ir_eq hk ⟨by decide, by decide⟩]
    by_cases hk1 : k = 1
    · rw [ite_eq_left (by simp [hk1])]
      wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, hcc]
      refine hrest _ ((Frame.refl _ _).set' (by simp) _) ?_
      rw [temps_gss, ite_eq_left hk1]
    · rw [ite_eq_right (by simpa using hk1)]
      apply wp_skip
      refine hrest _ (Frame.refl _ _) ?_
      rw [ite_eq_right hk1]; exact hh

theorem wp_gPtn {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s0 : St}
    (hF : Fix C le) (hM : MemOk C m s0) (hD : Dims C.P) {c2 cell2 : Nat}
    (hc2 : PTree.get dense.id.«c2» le = some (.Vint (ir c2)))
    (hcl2 : PTree.get dense.id.«cell2» le = some (.Vint (ir cell2)))
    (h0 : 0 < c2) (hc2n : c2 ≤ C.P.n) (h2 : cell2 < C.P.n)
    (hQ : ∀ m', MemOk C m' { s0 with
        ptn := if c2 ≤ cell2 then RefineCells.upd s0.ptn (c2 - 1) C.P.level else s0.ptn } →
      Q.normal E0 empty_env le m') :
    Wp xi ge f gPtnS Q empty_env le m := by
  have hnl := hD.n_le
  have hml := hD.m_lt
  apply wp_if_eval
  simp only [Exec.evalExpr, hc2, hcl2, typeof, cop]
  rw [ir_lt (a := (cell2 : Int)) (b := (c2 : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases h : c2 ≤ cell2
  · rw [ite_eq_left (by simp; omega)]
    simp only [h, ite_true] at hQ
    wp_step; wp_step
    have hidx : Exec.evalExpr ge empty_env le m
        (.Ebinop .Osub (tv dense.id.«c2») (ci 1 tint) tint) = some (.Vint (ir (c2 - 1 : Nat))) := by
      simp only [Exec.evalExpr, hc2, typeof, cop, ir_sub]
      congr 3; omega
    refine wp_storeI hM.ptn (by omega) hF.ptn (c := c2 - 1) (by omega) hidx rfl
      (x := C.P.level) (by simp only [Exec.evalExpr, hF.level]) rfl ?_
    intro m' hst harr
    exact hQ m' (MemOk.setPtn hM (by omega) hst harr)
  · rw [ite_eq_right (by simp; omega)]
    apply wp_skip
    simp only [h, ite_false] at hQ
    exact hQ m hM

/-- Memory's view of a scan state. -/
abbrev sW (s : St) (st : Scan) : St :=
  { s with bucket := st.bucket, ptn := st.ptn, active := st.active, numcells := st.numcells,
           posp := st.posp }

/-- The temporaries' view of a scan state. -/
abbrev sT (s : St) (st : Scan) : St :=
  { s with hint := st.hint, maxpos := st.maxpos, longcode := st.longcode }

abbrev grpIds : List ident :=
  [dense.id.«c1», dense.id.«c2», dense.id.«maxcell», dense.id.«maxpos», dense.id.«hint»,
   dense.id.«longcode»]

theorem wp_group {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    {st : Scan} {cell1 cell2 i c k : Nat}
    (hF : Fix C le) (hD : Dims C.P) (hM : MemOk C m (sW s st)) (hT : StT le (sT s st))
    (hcst : st.c1 = c) (hkst : st.bucket i = k) (hk0 : 0 < k) (hck : c + k ≤ cell2 + 1)
    (hlo : cell1 ≤ c) (h2 : cell2 < C.P.n) (hin : i ≤ C.P.n + 1)
    (hmc1 : -1 ≤ st.maxcell) (hmc2 : st.maxcell ≤ C.P.n) (hcode : st.longcode < 32768)
    (hit : PTree.get dense.id.«i» le = some (.Vint (ir i)))
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hc2 : PTree.get dense.id.«cell2» le = some (.Vint (ir cell2)))
    (hcc : PTree.get dense.id.«c1» le = some (.Vint (ir c)))
    (hmc : PTree.get dense.id.«maxcell» le = some (.Vint (ir st.maxcell)))
    (hQ : ∀ le' m', Frame grpIds le le' →
      PTree.get dense.id.«c1» le' = some (.Vint (ir (RefineCells.scanStep C.P.level cell1 cell2 i st).c1)) →
      PTree.get dense.id.«maxcell» le' = some (.Vint (ir (RefineCells.scanStep C.P.level cell1 cell2 i st).maxcell)) →
      StT le' (sT s (RefineCells.scanStep C.P.level cell1 cell2 i st)) →
      MemOk C m' (sW s (RefineCells.scanStep C.P.level cell1 cell2 i st)) → Q.normal E0 empty_env le' m') :
    Wp xi ge f scanGroup Q empty_env le m := by
  have hnl := hD.n_le
  have hml := hD.m_lt
  rw [scanStep_eq _ _ _ _ _ (by omega)] at hQ
  simp only [hcst, hkst] at hQ
  have hiv : Exec.evalExpr ge empty_env le m (tv dense.id.«i») = some (.Vint (ir (i : Nat))) := by
    simp only [Exec.evalExpr, hit]
  have hbk := eval_ix hM.bucket (by omega) hF.bucket (c := i) (by omega) hiv rfl
  simp only [I32, hkst] at hbk
  rw [scanGroup_eq]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [Exec.evalExpr, hbk]
  simp only [Exec.evalExpr, hcc, typeof, cop, ir_add]
  -- c2 = c1 + bucket[i]
  have g1 : ∀ z, z ≠ dense.id.«c2» → PTree.get z (PTree.set dense.id.«c2» (.Vint (ir ((c : Int) + k))) le) =
      PTree.get z le := fun z hz => temps_gso _ _ hz
  have hc2t : PTree.get dense.id.«c2» (PTree.set dense.id.«c2» (.Vint (ir ((c : Int) + k))) le) =
      some (.Vint (ir ((c : Int) + k))) := temps_gss _ _ _
  generalize PTree.set dense.id.«c2» (.Vint (ir ((c : Int) + k))) le = le1 at g1 hc2t
  have hF1 : Fix C le1 := hF.frame (xs := grpIds) fun z hz => g1 z (fun e => hz (e ▸ by simp))
  -- bucket[i] = c1
  wp_step; wp_step; wp_step
  refine wp_storeI hM.bucket (by omega) hF1.bucket (c := i) (by omega)
    (by simp only [Exec.evalExpr, g1 dense.id.«i» (by decide), hit]) rfl (x := c)
    (by simp only [Exec.evalExpr, g1 dense.id.«c1» (by decide), hcc]) rfl ?_
  intro m1 hst1 harr1
  have hM1 := MemOk.setBucket hM (by omega) hst1 harr1
  -- MASH
  wp_step; wp_step; wp_step
  refine wp_mashU (l := st.longcode) (i := i + c)
    (by rw [g1 dense.id.«longcode» (by decide)]; exact hT.longcode) (by omega)
    (by simp only [Exec.evalExpr, g1 dense.id.«i» (by decide), g1 dense.id.«c1» (by decide), hit, hcc,
      typeof, cop, ir_add]; push_cast; rfl)
    rfl (by omega) ?_
  have g2 : ∀ z, z ≠ dense.id.«longcode» → z ≠ dense.id.«c2» →
      PTree.get z (PTree.set dense.id.«longcode» (.Vlong (lr (mash st.longcode (i + c) : Nat))) le1) =
      PTree.get z le := fun z h1 h2 => by rw [temps_gso _ _ h1, g1 z h2]
  have hlc2 : PTree.get dense.id.«longcode»
      (PTree.set dense.id.«longcode» (.Vlong (lr (mash st.longcode (i + c) : Nat))) le1) =
      some (.Vlong (lr (mash st.longcode (i + c) : Nat))) := temps_gss _ _ _
  have hc2t' : PTree.get dense.id.«c2»
      (PTree.set dense.id.«longcode» (.Vlong (lr (mash st.longcode (i + c) : Nat))) le1) =
      some (.Vint (ir ((c : Int) + k))) := by rw [temps_gso _ _ (by decide)]; exact hc2t
  generalize PTree.set dense.id.«longcode» (.Vlong (lr (mash st.longcode (i + c) : Nat))) le1 = le2
    at g2 hlc2 hc2t'
  -- the largest group
  wp_step; wp_step; wp_step
  refine wp_gMax (c := (c : Int)) (k := (k : Int)) (by rw [g2 dense.id.«c1» (by decide) (by decide)]; exact hcc) hc2t'
    (by rw [g2 dense.id.«maxcell» (by decide) (by decide)]; exact hmc)
    (by rw [g2 dense.id.«maxpos» (by decide) (by decide)]; exact hT.maxpos) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ?_
  intro le3 fr3 hmc3 hmp3
  have g3 : ∀ z, z ∉ grpIds → PTree.get z le3 = PTree.get z le := fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    rw [fr3 z (by simp [hz.2.2.1, hz.2.2.2.1]), g2 z hz.2.2.2.2.2 hz.2.1]
  have g3' : ∀ z, z ≠ dense.id.«maxcell» → z ≠ dense.id.«maxpos» → PTree.get z le3 = PTree.get z le2 :=
    fun z h1 h2 => fr3 z (by simp [h1, h2])
  have hF3 : Fix C le3 := hF.frame (xs := grpIds) g3
  -- the new cell's activation
  wp_step; wp_step; wp_step
  refine wp_gAct hF3 hM1 hD (c := c) (cell1 := cell1) (k := (k : Int)) (h := st.hint) (by omega) (by omega)
    ⟨by omega, by omega⟩ (by rw [g3' dense.id.«c1» (by decide) (by decide), g2 dense.id.«c1» (by decide) (by decide)]; exact hcc)
    (by rw [g3' dense.id.«c2» (by decide) (by decide)]; exact hc2t') (by rw [g3 dense.id.«cell1» (by decide)]; exact hc1)
    (by rw [g3' dense.id.«hint» (by decide) (by decide), g2 dense.id.«hint» (by decide) (by decide)]; exact hT.hint) ?_
  intro le4 m4 fr4 hh4 hM4
  have g4 : ∀ z, z ≠ dense.id.«hint» → PTree.get z le4 = PTree.get z le3 :=
    fun z h1 => fr4 z (by simp [h1])
  have hF4 : Fix C le4 := hF3.frame (xs := [dense.id.«hint»]) fr4
  -- the end of the previous cell
  wp_step; wp_step; wp_step
  refine wp_gPtn hF4 hM4 hD (c2 := c + k) (cell2 := cell2)
    (by rw [g4 dense.id.«c2» (by decide), g3' dense.id.«c2» (by decide) (by decide), hc2t']; push_cast; rfl)
    (by rw [g4 dense.id.«cell2» (by decide), g3 dense.id.«cell2» (by decide)]; exact hc2) (by omega) (by omega) h2 ?_
  intro m5 hM5
  -- posp[c1] = c2 - 1
  wp_step; wp_step; wp_step
  have hcc4 : PTree.get dense.id.«c1» le4 = some (.Vint (ir c)) := by
    rw [g4 dense.id.«c1» (by decide), g3' dense.id.«c1» (by decide) (by decide),
      g2 dense.id.«c1» (by decide) (by decide)]; exact hcc
  have hc24 : PTree.get dense.id.«c2» le4 = some (.Vint (ir ((c : Int) + k))) := by
    rw [g4 dense.id.«c2» (by decide), g3' dense.id.«c2» (by decide) (by decide), hc2t']
  refine wp_storeI hM5.posp (by omega) hF4.posp (c := c) (by omega)
    (by simp only [Exec.evalExpr, hcc4]) rfl (x := (c : Int) + k - 1)
    (by simp only [Exec.evalExpr, hc24, typeof, cop, ir_sub]) rfl ?_
  intro m6 hst6 harr6
  have hM6 := MemOk.setPosp hM5 (by omega) hst6 harr6
  simp only [E0_append]
  wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, g4 dense.id.«c2» (by decide), g3' dense.id.«c2» (by decide) (by decide), hc2t']
  have fr : Frame grpIds le le4 := fun z hz => by
    rw [g4 z (fun e => hz (e ▸ by simp)), g3 z hz]
  refine hQ _ m6 (fr.set' (by simp) _) (temps_gss _ _ _) ?_ ⟨?_, ?_, ?_⟩ ?_
  · rw [temps_gso _ _ (by decide), g4 dense.id.«maxcell» (by decide)]; exact hmc3
  · rw [temps_gso _ _ (by decide), hh4]
    by_cases e : c = cell1
    · simp [e]
    · have e' : ¬ (c : Int) = cell1 := by omega
      simp [e, e']
  · rw [temps_gso _ _ (by decide), g4 dense.id.«maxpos» (by decide)]; exact hmp3
  · rw [temps_gso _ _ (by decide), g4 dense.id.«longcode» (by decide),
      g3' dense.id.«longcode» (by decide) (by decide), hlc2]
    simp
  · refine cast (congrArg (MemOk C m6) ?_) hM6
    have ht : ((c : Int) + k - 1).toNat = c + k - 1 := by omega
    have hc' : (c : Int).toNat = c := by omega
    rw [ht, hc']
    by_cases e : c = cell1 <;> by_cases h : c + k ≤ cell2
    · have h' : (c : Int) + k ≤ cell2 := by omega
      subst e; simp [h, h']
    · have h' : ¬ (c : Int) + k ≤ cell2 := by omega
      subst e; simp [h, h']
    · have h' : (c : Int) + k ≤ cell2 := by omega
      have e' : ¬ (c : Int) = cell1 := by omega
      simp [e, e', h, h']
    · have h' : ¬ (c : Int) + k ≤ cell2 := by omega
      have e' : ¬ (c : Int) = cell1 := by omega
      simp [e, e', h, h']


theorem scanS_ptn {level : Int} {cell1 cell2 i : Nat} {st : Scan} (hlev : InInt level)
    (h : ∀ p, InInt (st.ptn p)) (p : Nat) :
    InInt ((RefineCells.scanStep level cell1 cell2 i st).ptn p) := by
  by_cases hb : st.bucket i = 0
  · rw [show RefineCells.scanStep level cell1 cell2 i st = st by simp [RefineCells.scanStep, hb]]
    exact h p
  · rw [scanStep_eq _ _ _ _ _ hb]
    simp only
    split
    · simp only [RefineCells.upd]; split
      · exact hlev
      · exact h p
    · exact h p

/-- The temporaries the scan sets. -/
abbrev scanIds : List ident :=
  [dense.id.«i», dense.id.«c1», dense.id.«c2», dense.id.«maxcell», dense.id.«maxpos»,
   dense.id.«hint», dense.id.«longcode»]

/-- The scan's start, as `RefineCells.cell` builds it. -/
abbrev scan0 (s : St) (cell1 : Nat) : Scan :=
  { c1 := cell1, maxcell := -1, bucket := s.bucket, ptn := s.ptn, active := s.active,
    numcells := s.numcells, hint := s.hint, maxpos := s.maxpos, longcode := s.longcode,
    posp := s.posp }

theorem wp_scan {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s)
    (hptn : ∀ j, InInt (s.ptn j)) (hlev : InInt C.P.level)
    {cell1 cell2 bmin bmax : Nat} (h12 : cell1 < cell2) (h2 : cell2 < C.P.n)
    (hbmax : bmax ≤ C.P.n + 1) (hbmin : bmin ≤ bmax)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ s.count j ∧ bmin ≤ (s.count j).toNat ∧ (s.count j).toNat ≤ bmax)
    (hinv : ScanInv C.P.n C.P.level s.count cell1 cell2 bmin bmax bmin (scan0 s cell1))
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hc2 : PTree.get dense.id.«cell2» le = some (.Vint (ir cell2)))
    (hbmin' : PTree.get dense.id.«bmin» le = some (.Vint (ir bmin)))
    (hbmax' : PTree.get dense.id.«bmax» le = some (.Vint (ir bmax)))
    (hcc : PTree.get dense.id.«c1» le = some (.Vint (ir cell1)))
    (hmc : PTree.get dense.id.«maxcell» le = some (.Vint (ir (-1))))
    (hQ : ∀ le' m', Frame scanIds le le' →
      ScanInv C.P.n C.P.level s.count cell1 cell2 bmin bmax (bmax + 1)
        (RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1)) →
      (∀ j, InInt ((RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1)).ptn j)) →
      StT le' { s with
        hint := (RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1)).hint,
        maxpos := (RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1)).maxpos,
        longcode := (RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1)).longcode } →
      MemOk C m' { s with
        bucket := (RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1)).bucket,
        ptn := (RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1)).ptn,
        active := (RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1)).active,
        numcells := (RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1)).numcells,
        posp := (RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1)).posp } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«bmin»))) scanLoop) Q empty_env le m := by
  have hnl := hD.n_le
  have hml := hD.m_lt
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hbmin']
  generalize hR : RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - bmin) bmin (scan0 s cell1) = R at hQ
  let P := fun (j : Nat) (st : Scan) (le' : temp_env) (m' : mem) =>
    bmin ≤ j ∧ j ≤ bmax + 1 ∧
    RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - j) j st = R ∧
    ScanInv C.P.n C.P.level s.count cell1 cell2 bmin bmax j st ∧ (∀ p, InInt (st.ptn p)) ∧
    Frame scanIds le le' ∧
    PTree.get dense.id.«c1» le' = some (.Vint (ir st.c1)) ∧
    PTree.get dense.id.«maxcell» le' = some (.Vint (ir st.maxcell)) ∧
    StT le' (sT s st) ∧ MemOk C m' (sW s st)
  let I := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ j st, v = bmax + 1 - j ∧ PTree.get dense.id.«i» le' = some (.Vint (ir j)) ∧
      P j st le' m'
  let J := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ j st, j ≤ bmax ∧ v = bmax + 1 - j ∧
      PTree.get dense.id.«i» le' = some (.Vint (ir j)) ∧ P (j + 1) st le' m'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := bmax + 1 - bmin)
    ⟨rfl, rfl, bmin, scan0 s cell1, rfl, temps_gss _ _ _, Nat.le_refl _, by omega, hR, hinv,
      hptn, (Frame.refl _ _).set' (by simp) _, by rw [temps_gso _ _ (by decide)]; exact hcc,
      by rw [temps_gso _ _ (by decide)]; exact hmc,
      ⟨by rw [temps_gso _ _ (by decide)]; exact hT.hint, by rw [temps_gso _ _ (by decide)]; exact hT.maxpos,
        by rw [temps_gso _ _ (by decide)]; exact hT.longcode⟩,
      hM⟩
  · rintro v tr e' le' m' ⟨rfl, rfl, j, st, rfl, hij, hj1, hj2, hS, hI, hP, fr, hcc', hmc', hT', hM'⟩
    have hF' := hF.frame fr
    have hbmax2 : PTree.get dense.id.«bmax» le' = some (.Vint (ir bmax)) := by
      rw [fr _ (by decide)]; exact hbmax'
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hij, hbmax2, typeof, cop]
    rw [ir_lt (a := (bmax : Int)) (b := (j : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hjB : j ≤ bmax
    · rw [ite_eq_left (by simp; omega)]
      apply wp_skip
      obtain ⟨hbN, hNle, hpos⟩ := hI.visit hjB
      have hiv : Exec.evalExpr ge empty_env le' m' (tv dense.id.«i») = some (.Vint (ir (j : Nat))) := by
        simp only [Exec.evalExpr, hij]
      have hbk := eval_ix hM'.bucket (by omega) hF'.bucket (c := j) (by omega) hiv rfl
      simp only [I32, hbN] at hbk
      have hS' : RefineCells.scan C.P.level cell1 cell2 (bmax + 1 - (j + 1)) (j + 1)
          (RefineCells.scanStep C.P.level cell1 cell2 j st) = R := by
        rw [← hS, show bmax + 1 - j = (bmax + 1 - (j + 1)) + 1 by omega]; rfl
      have hI' := hI.step hj1 hjB
      wp_step; wp_step
      apply wp_if_eval
      rw [hbk]
      simp only [typeof, cop]
      rw [show Lib.Integers.Int.zero = ir 0 from rfl,
        ir_eq (a := ((N s.count cell1 cell2 j : Nat) : Int)) (b := 0) ⟨by omega, by omega⟩
          ⟨by decide, by decide⟩]
      by_cases hN0 : N s.count cell1 cell2 j = 0
      · rw [ite_eq_right (by simp [hN0])]
        apply wp_skip
        have e : RefineCells.scanStep C.P.level cell1 cell2 j st = st := by
          simp [RefineCells.scanStep, hbN, hN0]
        rw [e] at hS' hI'
        exact ⟨rfl, rfl, j, st, hjB, rfl, hij, by omega, by omega, hS', hI', hP, fr, hcc', hmc', hT', hM'⟩
      · rw [ite_eq_left (by simp; omega)]
        obtain ⟨hp1, hp2⟩ := hpos (by omega)
        have hlo := hI.c1_lo
        have hmx : -1 ≤ st.maxcell ∧ st.maxcell ≤ C.P.n := by
          rcases hI.max with ⟨-, h⟩ | ⟨h1, h2', -⟩ <;> omega
        refine wp_group (cell1 := cell1) (cell2 := cell2) (i := j) (c := st.c1.toNat)
          (k := N s.count cell1 cell2 j) hF' hD hM' hT'
          (by omega) hbN (by omega) (by omega) (by omega) h2 (by omega) hmx.1 hmx.2 hI.code hij
          (by rw [fr _ (by decide)]; exact hc1) (by rw [fr _ (by decide)]; exact hc2)
          (by rw [hcc']; congr 3; omega) hmc' ?_
        intro le2 m2 fr2 hcc2 hmc2 hT2 hM2
        refine ⟨rfl, rfl, j, _, hjB, rfl, by rw [fr2 _ (by decide)]; exact hij, by omega, by omega,
          hS', hI', scanS_ptn hlev hP, fr.trans (fr2.mono fun z hz => List.mem_cons_of_mem _ hz),
          hcc2, hmc2, hT2, hM2⟩
    · rw [ite_eq_right (by simp; omega)]
      apply wp_break
      have hjB1 : j = bmax + 1 := by omega
      subst hjB1
      rw [Nat.sub_self] at hS
      simp only [RefineCells.scan] at hS
      subst hS
      exact hQ le' m' fr hI hP hT' hM'
  · rintro v tr e' le' m' ⟨rfl, rfl, j, st, hjB, rfl, hij, hj1, hj2, hS, hI, hP, fr, hcc', hmc', hT', hM'⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hij, typeof, cop, ir_add]
    refine ⟨bmax + 1 - (j + 1), by omega, rfl, rfl, j + 1, st, rfl, ?_, hj1, hj2, hS, hI, hP,
      fr.set' (by simp) _, ?_, ?_, ⟨?_, ?_, ?_⟩, hM'⟩
    · rw [temps_gss]; push_cast; rfl
    · rw [temps_gso _ _ (by decide)]; exact hcc'
    · rw [temps_gso _ _ (by decide)]; exact hmc'
    · rw [temps_gso _ _ (by decide)]; exact hT'.hint
    · rw [temps_gso _ _ (by decide)]; exact hT'.maxpos
    · rw [temps_gso _ _ (by decide)]; exact hT'.longcode

end NautyVerified.Proofs.RefineCells
