import NautyVerified.Proofs.Sparse.IsautomSgCore.C.Mem

/-!
# `isautom_sg_core`'s pieces

The field offsets and loads, the exit `retS r` (`a->val = val; return r;`, `wp_retS`),
`RESETMARKS1` on the local `val` (`wp_reset`), and the two do-while loops: `wp_markLoop`
runs the model's `markLoop` and `wp_checkLoop` its `check`, returning through `retS 0` on
a failure.
-/

namespace NautyVerified.Proofs.IsautomSgCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memdata CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Hybrid.Footprint
open NautyVerified.Sparse.IsautomSgCore (Par St lo)
open NautyVerified.Proofs.RefineCells (base base_nonneg I32 RO toMem fofs fofs_unsigned w2l unch_of inW)
open NautyVerified.Proofs.RefineSg (ROI epOf ep_unsigned)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

abbrev F : function := sparse.fn.isautom_sg_core

/-! ## The model's loops, one step at a time -/

theorem markLoop_succ (P : Par) (t : Nat) : ∀ (q x : Nat) (mk : Nat → Nat),
    Sparse.IsautomSgCore.markLoop P t (q + 1) x mk =
      Sparse.RefineSg.upd (Sparse.IsautomSgCore.markLoop P t q x mk) (P.p (P.e (x + q)).toNat).toNat t
  | 0, x, mk => by simp [Sparse.IsautomSgCore.markLoop]
  | q + 1, x, mk => by
    rw [Sparse.IsautomSgCore.markLoop, markLoop_succ P t q (x + 1), Sparse.IsautomSgCore.markLoop,
      show x + 1 + q = x + (q + 1) by omega]

theorem check_iff (P : Par) (t : Nat) (mk : Nat → Nat) : ∀ (k x : Nat),
    Sparse.IsautomSgCore.check P t mk k x = true ↔ ∀ j < k, mk (P.e (x + j)).toNat = t
  | 0, x => by simp [Sparse.IsautomSgCore.check]
  | k + 1, x => by
    rw [Sparse.IsautomSgCore.check, Bool.and_eq_true, check_iff P t mk k (x + 1), beq_iff_eq]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases j with _ | j
      · simpa using h0
      · rw [show x + (j + 1) = x + 1 + j by omega]; exact h j (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun j hj => by
        rw [show x + 1 + j = x + (j + 1) by omega]; exact h (j + 1) (by omega)⟩

theorem markLoop_small (P : Par) {t : Nat} (ht : t < 65536) : ∀ (q x : Nat) (mk : Nat → Nat),
    (∀ i, mk i < 65536) → ∀ i, Sparse.IsautomSgCore.markLoop P t q x mk i < 65536
  | 0, _, _, h => h
  | q + 1, x, mk, h => markLoop_small P ht q (x + 1) _ fun i => by
      simp only [Sparse.RefineSg.upd]; split
      · exact ht
      · exact h i

/-! ## The struct's fields -/

kernel_rfl lf_v : ∀ b, Exec.lvalOfField sge sTy sparse.id.«v» (.Vptr b Ptrofs.zero) =
  some (b, fofs 0, .Full)
kernel_rfl lf_d : ∀ b, Exec.lvalOfField sge sTy sparse.id.«d» (.Vptr b Ptrofs.zero) =
  some (b, fofs 8, .Full)
kernel_rfl lf_e : ∀ b, Exec.lvalOfField sge sTy sparse.id.«e» (.Vptr b Ptrofs.zero) =
  some (b, fofs 16, .Full)
kernel_rfl lf_p : ∀ b, Exec.lvalOfField sge sTy sparse.id.«p» (.Vptr b Ptrofs.zero) =
  some (b, fofs 24, .Full)
kernel_rfl lf_mark : ∀ b, Exec.lvalOfField sge sTy sparse.id.«mark» (.Vptr b Ptrofs.zero) =
  some (b, fofs 32, .Full)
kernel_rfl lf_marksz : ∀ b, Exec.lvalOfField sge sTy sparse.id.«marksz» (.Vptr b Ptrofs.zero) =
  some (b, fofs 40, .Full)
kernel_rfl lf_digraph : ∀ b, Exec.lvalOfField sge sTy sparse.id.«digraph» (.Vptr b Ptrofs.zero) =
  some (b, fofs 48, .Full)
kernel_rfl lf_n : ∀ b, Exec.lvalOfField sge sTy sparse.id.«n» (.Vptr b Ptrofs.zero) =
  some (b, fofs 52, .Full)
kernel_rfl lf_val : ∀ b, Exec.lvalOfField sge sTy sparse.id.«val» (.Vptr b Ptrofs.zero) =
  some (b, fofs 56, .Full)

theorem eval_fld {e : env} {le : temp_env} {m : mem} {b : block} {X : ident} {ty : type}
    {c : memory_chunk} {k : Nat} {v : val}
    (ha : PTree.get sparse.id.«a» le = some (.Vptr b Ptrofs.zero))
    (hl : Exec.lvalOfField sge sTy X (.Vptr b Ptrofs.zero) = some (b, fofs k, .Full))
    (hmode : access_mode ty = .By_value c) (hv : Mem.loadv c m (.Vptr b (fofs k)) = some v) :
    Exec.evalExpr sge e le m (fld X ty) = some v := by
  simp only [fld, Exec.evalExpr, ha, Exec.derefLoc, typeof,
    show access_mode sTy = .By_copy from rfl, hl, hmode, hv]

theorem lval_fld {e : env} {le : temp_env} {m : mem} {b : block} {X : ident} {ty : type} {k : Nat}
    (ha : PTree.get sparse.id.«a» le = some (.Vptr b Ptrofs.zero))
    (hl : Exec.lvalOfField sge sTy X (.Vptr b Ptrofs.zero) = some (b, fofs k, .Full)) :
    Exec.evalLvalue sge e le m (fld X ty) = some (b, fofs k, .Full) := by
  simp only [fld, Exec.evalLvalue, Exec.evalExpr, ha, Exec.derefLoc, access_mode, typeof, hl]

theorem cast_i (x : Lib.Integers.int) (m : mem) : Cfrontend.Cop.sem_cast (.Vint x) tint tint m = some (.Vint x) := rfl
theorem cast_il (x : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vint x) tint tlong m = some (.Vlong (Cfrontend.Cop.cast_int_long .Signed x)) := rfl

/-! ## The exit -/

/-- `a->val = val; return r;` -/
theorem wp_retS {Q : Post} {C : Ctx} {le : temp_env} {m : mem} {mk : Nat → Nat} {w r : Int}
    (hF : Fix C le) (hM : MemOk C m mk) (hr : InInt r)
    (hv : PTree.get sparse.id.«val» le = some (.Vint (ir w)))
    (hQ : ∀ m', MemOk C m' mk →
      Mem.loadbytes m' C.bs (zOfInt 56) (zOfInt 4) = some (toMem (Sparse.RefineSg.sBytes 4 w)) →
      Q.ret E0 (.Vlong (lr r)) m') :
    Wp xi sge F (retS r) Q empty_env le m := by
  obtain ⟨m', hst⟩ := Mem.valid_access_store m .Mint32 C.bs (zOfInt 56) (.Vint (ir w)) hM.valW
  have hu := unch_of hst
  have hM' : MemOk C m' mk := by
    refine ⟨?_, ⟨hM.v.base_nonneg, hM.v.fits, fun k hk => by rw [hu.load _ _ _ bs_ne_bv.symm]; exact hM.v.load k hk⟩,
      hM.d.unch hu bs_ne_bd.symm, hM.e.unch hu bs_ne_be.symm, hM.p.unch hu bs_ne_bp.symm,
      hM.mark.unch hu bm_ne_bs, hM.small, Mem.store_valid_access_1 _ _ _ _ _ _ hst _ _ _ _ hM.valW⟩
    refine hM.agrees.store hst (inW (l := ⟨C.bs, fofs 56, 4, true, false⟩) (by simp [Ctx.locs]) rfl ?_ ?_)
    · dsimp only; rw [fofs_unsigned (by decide), intOfZ_zOfInt]; omega
    · dsimp only; rw [fofs_unsigned (by decide), intOfZ_zOfInt, show size_chunk_nat .Mint32 = 4 from rfl]; omega
  have hb : Mem.loadbytes m' C.bs (zOfInt 56) (zOfInt 4) = some (toMem (Sparse.RefineSg.sBytes 4 w)) := by
    rw [← RefineSg.encode_ir]
    exact Mem.loadbytes_store_same _ _ _ _ _ _ hst
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_assign_eval
  rw [lval_fld hF.a (lf_val _)]
  simp only [Exec.evalExpr, hv]
  simp only [typeof, cast_i, Exec.assignLoc, access_mode, Mem.storev,
    (show Ptrofs.unsigned (fofs 56) = zOfInt 56 from fofs_unsigned (by decide)), hst, E0_append]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_return_some_eval
  simp only [Exec.evalExpr, typeof, sparse.fn.isautom_sg_core.fn_return_eq, cast_il,
    show blocks_of_env sge empty_env = [] from rfl, Mem.free_list, E0_append]
  rw [show Lib.Integers.Int.repr (zOfInt r) = ir r from rfl, cast_int_long_ir hr]
  exact hQ m' hM' hb

/-! ## `RESETMARKS1` -/

theorem wp_reset {Q : Post} {C : Ctx} {le : temp_env} {m : mem} {mk : Nat → Nat} {w : Int}
    (hF : Fix C le) (hM : MemOk C m mk) (hD : Dims C.P) (hw : InInt w)
    (hval : PTree.get sparse.id.«val» le = some (.Vint (ir w)))
    (hQ : ∀ le' m', MemOk C m' (Sparse.IsautomSgCore.reset ⟨mk, w⟩).mark →
      PTree.get sparse.id.«val» le' = some (.Vint (ir (Sparse.IsautomSgCore.reset ⟨mk, w⟩).val)) →
      Frame [sparse.id.«ij», sparse.id.«val»] le le' → Q.normal E0 empty_env le' m') :
    Wp xi sge F resetS Q empty_env le m := by
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_if_eval
  simp only [Exec.evalExpr, hval]
  simp only [typeof, cop]
  rw [ir_lt (a := w) (b := 32000) hw ⟨by decide, by decide⟩]
  by_cases hge : 32000 ≤ w
  · have hr : Sparse.IsautomSgCore.reset ⟨mk, w⟩ = ⟨fun _ => 0, 1⟩ := by
      simp [Sparse.IsautomSgCore.reset, hge]
    rw [hr] at hQ
    simp only [show ¬ w < 32000 by omega, decide_false, Bool.not_false, ite_true]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop, E0_append]
    have hfr1 : Frame [sparse.id.«ij», sparse.id.«val»] le
        (PTree.set sparse.id.«ij» (.Vlong (lr ((0 : Nat) : Int))) le) :=
      RefineCells.Frame.set' (RefineCells.Frame.refl _ _) (by simp) _
    have hF1 := hF.frame hfr1
    refine RefineSg.wp_clearLoop (vals := fun i => sx (mk i)) (N := C.P.marksz)
      (R := fun m' vs => ∃ mk', (∀ i, vs i = sx (mk' i)) ∧ MemOk C m' mk')
      ⟨mk, fun _ => rfl, hM⟩ (fun m' vs ⟨mk', hvs, h⟩ => by
        have : vs = fun i => sx (mk' i) := funext hvs
        subst this; exact h.mark)
      (fun m' m'' vs k ⟨mk', hvs, h⟩ hk hst => ?_) (by have := hD.dom.marksz_lt; omega)
      hF1.mark hF1.marksz (by decide) (by decide) (temps_gss _ _ _) ?_
    · have : vs = fun i => sx (mk' i) := funext hvs
      subst this
      obtain ⟨m3, hst3, harr3, -⟩ := store_array h.mark hk (.Vint (ir (sx 0))) rfl
      rw [show sx 0 = 0 from rfl] at hst3
      rw [hst3] at hst; cases hst
      refine ⟨Sparse.RefineSg.upd mk' k 0, fun i => ?_, h.setMark hk (by decide) hst3 harr3⟩
      simp only [Sparse.RefineSg.upd]; split <;> rfl
    · rintro le2 m2 hfr2 ⟨mk2, hvs2, hM2⟩
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip
      apply wp_set_eval
      simp only [Exec.evalExpr, E0_append]
      refine hQ _ m2 (hM2.congr (fun i hi => ?_) (fun _ => by show (0 : Nat) < 65536; decide)) (temps_gss _ _ _) ?_
      · have h1 := hvs2 i
        simp only [hi, ite_true] at h1
        have := hM2.small i
        exact (sx_inj (u := mk2 i) (w := 0) this (by decide)).1 h1.symm
      · exact RefineCells.Frame.set' (fun z hz => (hfr2 z (by simp at hz ⊢; exact hz.1)).trans (hfr1 z hz))
          (by simp) _
  · have hr : Sparse.IsautomSgCore.reset ⟨mk, w⟩ = ⟨mk, w + 1⟩ := by
      simp [Sparse.IsautomSgCore.reset, hge]
    rw [hr] at hQ
    simp only [show w < 32000 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, hval, typeof, cop, ir_add, E0_append]
    exact hQ _ m hM (temps_gss _ _ _) (RefineCells.Frame.set' (RefineCells.Frame.refl _ _) (by simp) _)

/-! ## The two do-while loops -/

/-- `mark[x] = tv;` for a `short`-pattern `tv`. -/
theorem wp_mxStore {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {b : block}
    {ofs : ptrofs} {vals : Nat → val} {N : Nat} (harr : ArrayAt m .Mint16signed b (base ofs) vals N)
    (hp : PTree.get sparse.id.«mark» le = some (.Vptr b ofs)) {a : expr} {c : Nat} (hc : c < N)
    (hc31 : c < 2147483648) (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    {u : Nat} (hu : u < 65536) (htv : PTree.get sparse.id.«tv» le = some (.Vint (ir (sx u))))
    (hQ : ∀ m', Mem.store .Mint16signed m b (elemOfs .Mint16signed (base ofs) c) (.Vint (ir (sx u))) = some m' →
      ArrayAt m' .Mint16signed b (base ofs) (upd vals c (.Vint (ir (sx u)))) N → Q.normal E0 e le m') :
    Wp xi sge f (.Sassign (mx a) (.Etempvar sparse.id.«tv» tshort)) Q e le m := by
  have hsx := sx_sx u hu
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint (ir (sx u))) (congrArg val.Vint hsx)
  apply wp_assign_eval
  simp only [mx, Exec.evalLvalue, Exec.evalExpr, hp, ha, htv]
  rw [hty]
  simp only [typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode,
    NautyVerified.Proofs.Search.cast_ss, hsx]
  show match Mem.store .Mint16signed m b (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 e le m' | none => False
  rw [RefineSg.addr_short harr hc hc31, hst]
  exact hQ m' hst harr'

/-- The temporaries the mark loop changes. -/
abbrev mlIds : List ident := [sparse.id.«wp», sparse.id.«di», NautyVerified.Proofs.idOf 703]

/-- The mark loop, from `wp = e + X`, `di = D > 0` and `tv = (short)t`. -/
theorem wp_markLoop {Q : Post} {C : Ctx} {le : temp_env} {m : mem} {mk : Nat → Nat} {t X D : Nat}
    (hF : Fix C le) (hM : MemOk C m mk) (hD : Dims C.P) (ht : t < 65536)
    (hD0 : 0 < D) (hD31 : D < 2147483648) (hXD : X + D ≤ C.P.elen)
    (hE : ∀ j < D, 0 ≤ C.P.e (X + j) ∧ C.P.e (X + j) < C.P.n)
    (hwp : PTree.get sparse.id.«wp» le = some (.Vptr C.be (epOf C.oe X)))
    (hdi : PTree.get sparse.id.«di» le = some (.Vint (ir D)))
    (htv : PTree.get sparse.id.«tv» le = some (.Vint (ir (sx t))))
    (hQ : ∀ le' m', MemOk C m' (Sparse.IsautomSgCore.markLoop C.P t D X mk) → Frame mlIds le le' →
      Q.normal E0 empty_env le' m') :
    Wp xi sge F markLoop Q empty_env le m := by
  have hn31 := hD.dom.n_lt
  have hnm := hD.dom.n_le
  let P := fun (q : Nat) (le' : temp_env) (m' : mem) =>
    MemOk C m' (Sparse.IsautomSgCore.markLoop C.P t q X mk) ∧
      PTree.get sparse.id.«wp» le' = some (.Vptr C.be (epOf C.oe (X + q))) ∧ Frame mlIds le le'
  refine DoWhile.wp_downLoop P hD0 hD31 (by decide) ?_ ?_ ?_ ⟨hM, by simpa using hwp, RefineCells.Frame.refl _ _⟩ hdi
  · rintro q le' m' hq ⟨hM', hwp', hfr⟩ hdi'
    have hF' := hF.frame hfr
    have htv' : PTree.get sparse.id.«tv» le' = some (.Vint (ir (sx t))) := (hfr _ (by decide)).trans htv
    obtain ⟨he0, hen⟩ := hE q hq
    have hc := Int.toNat_of_nonneg he0
    have hcn : (C.P.e (X + q)).toNat < C.P.n := by omega
    obtain ⟨hp0, hpn⟩ := hD.dom.p _ hcn
    have hc' := Int.toNat_of_nonneg hp0
    have hcn' : (C.P.p (C.P.e (X + q)).toNat).toNat < C.P.n := by omega
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip; simp only [E0_append]
    have hwat := eval_wat (ge := sge) (e := empty_env) hM' (by omega) hwp'
    rw [← hc] at hwat
    have hix := eval_ixE (ge := sge) (e := empty_env) hM'.p hF'.p hcn (by omega) hwat rfl
    rw [← hc'] at hix
    refine wp_mxStore hM'.mark hF'.mark (by omega) (by omega) hix rfl ht htv' ?_
    intro m'' hst harr
    have hM'' := hM'.setMark (by omega) ht hst harr
    rw [← markLoop_succ] at hM''
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip; simp only [E0_append]
    apply wp_set_eval
    rw [eval_wpInc hwp']
    refine ⟨rfl, rfl, ⟨hM'', ?_, ?_⟩, ?_⟩
    · rw [temps_gss, Nat.add_assoc]
    · exact RefineCells.Frame.set' hfr (by simp) _
    · rw [temps_gso _ _ (by decide)]; exact hdi'
  · rintro q le' m' v w ⟨hM', hwp', hfr⟩
    refine ⟨hM', ?_, ?_⟩
    · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hwp'
    · exact RefineCells.Frame.set' (RefineCells.Frame.set' hfr (by simp) _) (by simp) _
  · rintro le' m' ⟨hM', -, hfr⟩
    exact hQ le' m' hM' hfr

/-- The temporaries the check loop changes. -/
abbrev clIds : List ident := [sparse.id.«wp», sparse.id.«di», NautyVerified.Proofs.idOf 704]

/-- The check loop, from `wp = e + Y`, `di = D > 0` and `tv = (short)t`. -/
theorem wp_checkLoop {Q : Post} {C : Ctx} {le : temp_env} {m : mem} {mk : Nat → Nat} {t Y D : Nat}
    {w : Int} (hF : Fix C le) (hM : MemOk C m mk) (hD : Dims C.P) (ht : t < 65536)
    (hD0 : 0 < D) (hD31 : D < 2147483648) (hYD : Y + D ≤ C.P.elen)
    (hE : ∀ j < D, 0 ≤ C.P.e (Y + j) ∧ C.P.e (Y + j) < C.P.n)
    (hwp : PTree.get sparse.id.«wp» le = some (.Vptr C.be (epOf C.oe Y)))
    (hdi : PTree.get sparse.id.«di» le = some (.Vint (ir D)))
    (htv : PTree.get sparse.id.«tv» le = some (.Vint (ir (sx t))))
    (hval : PTree.get sparse.id.«val» le = some (.Vint (ir w)))
    (hQn : Sparse.IsautomSgCore.check C.P t mk D Y = true → ∀ le', Frame clIds le le' →
      Q.normal E0 empty_env le' m)
    (hQr : Sparse.IsautomSgCore.check C.P t mk D Y = false → ∀ m', MemOk C m' mk →
      Mem.loadbytes m' C.bs (zOfInt 56) (zOfInt 4) = some (toMem (Sparse.RefineSg.sBytes 4 w)) →
      Q.ret E0 (.Vlong (lr 0)) m') :
    Wp xi sge F checkLoop Q empty_env le m := by
  have hn31 := hD.dom.n_lt
  have hnm := hD.dom.n_le
  let P := fun (q : Nat) (le' : temp_env) (m' : mem) => m' = m ∧
      (∀ j < q, mk (C.P.e (Y + j)).toNat = t) ∧
      PTree.get sparse.id.«wp» le' = some (.Vptr C.be (epOf C.oe (Y + q))) ∧ Frame clIds le le'
  refine DoWhile.wp_downLoop P hD0 hD31 (by decide) ?_ ?_ ?_
    ⟨rfl, fun j hj => absurd hj (by omega), by simpa using hwp, RefineCells.Frame.refl _ _⟩ hdi
  · rintro q le' m' hq ⟨rfl, hok, hwp', hfr⟩ hdi'
    have hF' := hF.frame hfr
    have htv' : PTree.get sparse.id.«tv» le' = some (.Vint (ir (sx t))) := (hfr _ (by decide)).trans htv
    have hval' : PTree.get sparse.id.«val» le' = some (.Vint (ir w)) := (hfr _ (by decide)).trans hval
    obtain ⟨he0, hen⟩ := hE q hq
    have hc := Int.toNat_of_nonneg he0
    have hcn : (C.P.e (Y + q)).toNat < C.P.n := by omega
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip; simp only [E0_append]
    have hwat := eval_wat (ge := sge) (e := empty_env) hM (by omega) hwp'
    rw [← hc] at hwat
    have hel := eval_mx (ge := sge) (e := empty_env) hM.mark hF'.mark (c := (C.P.e (Y + q)).toNat)
      (by omega) (by omega) hwat rfl
    apply wp_if_eval
    rw [Exec.evalExpr, hel, show Exec.evalExpr sge empty_env le' _ (.Etempvar sparse.id.«tv» tshort) = _ from htv']
    have hs1 := hM.small (C.P.e (Y + q)).toNat
    simp only [mVals, RefineCells.I32, typeof, cop]
    have r1 : InInt (sx (mk (C.P.e (Y + q)).toNat)) := by unfold sx; split <;> constructor <;> omega
    have r2 : InInt (sx t) := by unfold sx; split <;> constructor <;> omega
    rw [ir_eq r1 r2]
    by_cases hm : mk (C.P.e (Y + q)).toNat = t
    · rw [show decide (sx (mk (C.P.e (Y + q)).toNat) = sx t) = true from decide_eq_true (by rw [hm])]
      simp (config := {decide := true}) only [Bool.not_true, cop, ite_false]
      apply wp_skip
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip; simp only [E0_append]
      apply wp_set_eval
      rw [eval_wpInc hwp']
      refine ⟨rfl, rfl, ⟨rfl, fun j hj' => ?_, ?_, ?_⟩, ?_⟩
      · rcases Nat.lt_or_ge j q with h | h
        · exact hok j h
        · rw [show j = q by omega]; exact hm
      · rw [temps_gss, Nat.add_assoc]
      · exact RefineCells.Frame.set' hfr (by simp) _
      · rw [temps_gso _ _ (by decide)]; exact hdi'
    · rw [show decide (sx (mk (C.P.e (Y + q)).toNat) = sx t) = false from
        decide_eq_false (fun h => hm ((sx_inj hs1 ht).1 h))]
      simp (config := {decide := true}) only [Bool.not_false, cop, ite_true]
      refine wp_retS hF' hM ⟨by decide, by decide⟩ hval' fun m' hM' hb => hQr ?_ m' hM' hb
      cases hck : Sparse.IsautomSgCore.check C.P t mk D Y
      · rfl
      · exact absurd ((check_iff C.P t mk D Y).1 hck q hq) hm
  · rintro q le' m' v w' ⟨hm, hok, hwp', hfr⟩
    refine ⟨hm, hok, ?_, ?_⟩
    · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hwp'
    · exact RefineCells.Frame.set' (RefineCells.Frame.set' hfr (by simp) _) (by simp) _
  · rintro le' m' ⟨rfl, hok, -, hfr⟩
    exact hQn ((check_iff C.P t mk D Y).2 hok) le' hfr

end NautyVerified.Proofs.IsautomSgCore
