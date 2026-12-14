import NautyVerified.Proofs.Refine.TrivFoot
import NautyVerified.Proofs.Refine.ActiveCopy
import NautyVerified.Proofs.Refine.CellCount
import NautyVerified.Proofs.Alloc.WordsB

/-!
# `refine`'s call of `refine_trivial`

For a singleton splitter, `refine` stores `refine_trivial`'s arguments into `nv_triv_arg`
(`wp_trivArgs`), stores `active`'s words back to themselves (`wp_activeLoop`) and calls
`refine_trivial(&nv_triv_arg)`, which returns the code and leaves `hint` in the struct
(`wp_trivCall`). `wp_trivial` is the whole pass, `TrivialPass`.

`wp_trivCall` takes the call through `trivSpec`, which `refineTrivial_satisfies` proves for
the C function. Its hypotheses are those of `wp_cellsCall`'s footprint call (the struct's
fields, `nv_arg` writable, `active`'s bytes plain, the `count` list), so making
`refine_trivial` a recorded footprint call changes only `wp_trivCall`'s proof: it needs
the callee's post-state `trivSpec.post` (the returned code, `hint` at offset 72 of the
struct, `Mem`/`StInv`/`CntList` for `refineTrivial`, and that only `lab`, `ptn`,
`numcells`, `active`, `count` and the struct changed, permissions kept).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty
open NautyVerified.Proofs.Alloc (Keep)

local notation "N" => Block.nvCellsArg

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

theorem eval_fieldT_int {le : temp_env} {m : mem} {fld : ident} {o : Nat} {v : Lib.Integers.int}
    (hl : Exec.lvalOfField ge trivTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full))
    (ho : o < 2 ^ 63) (hv : Mem.load .Mint32 m N (zOfInt o) = some (.Vint v)) :
    Exec.evalExpr ge empty_env le m (.Efield trivArg fld tint) = some (.Vint v) := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalExpr, eval_trivArg]
  simp only [show typeof trivArg = trivTy from rfl, hl, Exec.derefLoc, Cfrontend.Ctypes.access_mode,
    Mem.loadv, hu, hv]

/-- `longcode = refine_trivial(&nv_triv_arg); hint = nv_triv_arg.hint;` -/
theorem wp_trivCall {Q : Post} {le : temp_env} {n : Nat} {L : Loc} {ctx : Ctx n}
    {st : RefineSt n} {aw : Nat → Lib.Integers.int64} {split1 : Nat} {m : mem}
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (hsp : split1 < n) (hC : CellsOk m) (hf : FieldsAt m (trivFields L st split1))
    (hcode : st.longcode < 32768) (hpa : PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M))
    (hx : CntList L m st) (hbk : BucketInts n L m) (ht : Tmp le L st)
    (hQ : ∀ le' m', Done le' m' L ctx (refineTrivial ctx L.level split1 st) →
      CntList L m' (refineTrivial ctx L.level split1 st) → BucketInts n L m' →
      Unch m m' (fun z => L.writesC z ∨ z = N) → Alloc.KeepA m m' →
      Hybrid.Footprint.AgreesB m (trivLocs L n) m' → Q.normal E0 empty_env le' m') :
    Wp xi ge dense.fn.refine trivCall Q empty_env le m := by
  wp_step; wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.refineTrivial Ptrofs.zero) (targs := [tptr trivTy])
    (tres := tlong) (cc := cc_default) _ (trivSpecC L ctx st aw split1)
    (refineTrivial_satisfies L ctx st aw split1) rfl ?_ ?_ ?_ rfl
    ⟨⟨rfl, hf, hC, hok, hm, hi, hnc, hsp, hx, hbk⟩, hcode, hpa⟩ ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get dense.id.refine_trivial (empty_env : env) = none from rfl,
      find_refineTrivial, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, lval_trivArg, typeof]
    rfl
  · simp [Genv.find_funct, funct_refineTrivial]
  rintro t v m' ⟨⟨rfl, rfl, ⟨aw', hm'⟩, hi', hx', hbk', lh, hu, hk⟩, -, hag⟩
  simp only [set_opttemp, seqPost, Post.after, E0_append]
  wp_step
  simp only [temps_gss]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step
  apply wp_set_eval
  rw [eval_fieldT_int fieldT_hint (by decide) lh]
  refine hQ _ m' ⟨aw', hm', ?_, hi'⟩ hx' hbk' hu hk hag
  refine ht.update (fun x hx => ?_) (by rw [temps_gso _ _ (by decide), temps_gss]) (temps_gss _ _ _)
    (by
      rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
        refineTrivial_maxpos]
      exact ht.maxpos)
  simp only [args, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [temps_gso]

/-- `for (i = 0; i < m; ++i) active[i] = active[i];` and then the call of `refine_trivial`. -/
theorem wp_activeCallT {Q : Post} {le : temp_env} {n : Nat} {L : Loc} {ctx : Ctx n}
    {st : RefineSt n} {aw : Nat → Lib.Integers.int64} {split1 : Nat} {m : mem}
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (hsp : split1 < n) (hC : CellsOk m) (hf : FieldsAt m (trivFields L st split1))
    (hcode : st.longcode < 32768) (hx : CntList L m st) (hbk : BucketInts n L m)
    (ht : Tmp le L st) (hwk : WorkT L m)
    (hQ : ∀ le' m', Done le' m' L ctx (refineTrivial ctx L.level split1 st) →
      CntList L m' (refineTrivial ctx L.level split1 st) → BucketInts n L m' →
      Unch m m' (fun z => L.writesC z ∨ z = N) → Alloc.KeepA m m' → WorkT L m' →
      Q.normal E0 empty_env le' m') :
    Wp xi ge dense.fn.refine (.Ssequence activeLoop trivCall) Q empty_env le m := by
  have D := hok.distinct
  have aN : N ≠ L.ba := (pw_ne D 5 19 (by decide) (by simp [Loc.blocks])).symm
  have aW : L.bW ≠ L.ba := (pw_ne D 5 7 (by decide) (by simp [Loc.blocks])).symm
  have aS : L.bS ≠ L.ba := (pw_ne D 5 8 (by decide) (by simp [Loc.blocks])).symm
  have aB : L.bB ≠ L.ba := (pw_ne D 5 9 (by decide) (by simp [Loc.blocks])).symm
  have aC : L.bc ≠ L.ba := pw_ne D 4 5 (by decide) (by simp [Loc.blocks])
  wp_step
  refine wp_activeLoop hm.act (by have := hok.Mlt; omega) ht.active ht.m ?_
  intro le5 m5 ho5 ha5 hpa5 hu5 hk5
  simp only [seqPost, Post.after, E0_append]
  obtain ⟨cv0, hcv0⟩ := hm.cnt
  have hm5 : Mem m5 L ctx st aw :=
    hm.frame hok (hu5.mono fun z hz => .inr (.inr (.inr (.inr (.inl hz)))))
      (Keep.unch hu5 aW) (Keep.unch hu5 aS) (Keep.unch hu5 aB)
      (hm.lab.unch hu5 (pw_ne D 1 5 (by decide) (by simp [Loc.blocks])))
      (hm.ptn.unch hu5 (pw_ne D 2 5 (by decide) (by simp [Loc.blocks])))
      (hm.nc.unch hu5 (pw_ne D 3 5 (by decide) (by simp [Loc.blocks]))) ha5 hm.actRep
      ⟨cv0, hcv0.unch hu5 aC⟩
  have hx5 : CntList L m5 st := by
    obtain ⟨⟨v, hv, hiv, hl⟩, ⟨pv, hpv, hpo⟩, hcap⟩ := hx
    exact ⟨⟨v, hv.unch hu5 aC, hiv, hl⟩, ⟨pv, hpv.unch hu5 aB, hpo⟩, hcap⟩
  have hbk5 : BucketInts n L m5 := by
    obtain ⟨⟨lv, hlv⟩, ⟨pv, hpv⟩⟩ := hbk
    exact ⟨⟨lv, hlv.unch hu5 aB⟩, ⟨pv, hpv.unch hu5 aB⟩⟩
  refine wp_trivCall hok hm5 hi hnc hsp (hC.unch hu5 aN)
    (fun x hx => by rw [hu5.load _ _ _ aN]; exact hf x hx) hcode hpa5 hx5 hbk5
    (ht.away [dense.id.i] (by decide) fun z hz => ho5 z (by simpa using hz)) ?_
  intro le' m' hD hcl hbk' hu hk hag
  refine hQ le' m' hD hcl hbk' ((hu5.mono fun z hz => .inl (.inl (.inr (.inr (.inr hz))))).trans hu)
    (hk5.trans hk) ?_
  -- frame (work arrays): `workperm` and `workset` are not written, `bucket` by plain bytes
  have hw5 := hwk.unch hu5 aW aS aB
  have nW : ¬ (L.writesC L.bW ∨ L.bW = N) :=
    fun h => h.elim (notWC hok).1 (pw_ne D 7 19 (by decide) (by simp [Loc.blocks]))
  have nS : ¬ (L.writesC L.bS ∨ L.bS = N) := by
    rintro (((h | h | h | h) | h | h) | h)
    · exact pw_ne D 1 8 (by decide) (by simp [Loc.blocks]) h.symm
    · exact pw_ne D 2 8 (by decide) (by simp [Loc.blocks]) h.symm
    · exact pw_ne D 3 8 (by decide) (by simp [Loc.blocks]) h.symm
    · exact aS h
    · exact pw_ne D 4 8 (by decide) (by simp [Loc.blocks]) h.symm
    · exact pw_ne D 8 9 (by decide) (by simp [Loc.blocks]) h
    · exact pw_ne D 8 19 (by decide) (by simp [Loc.blocks]) h
  exact ⟨hw5.1.unch hu nW, hw5.2.1.unch hu nS, hw5.2.2.agreesB' hag⟩

/-- `refine`'s pass for a singleton splitting cell is HexGraphIso's `refineTrivial`, and keeps
the list of cells in `count`. -/
theorem wp_trivial : TrivialPass xi := by
  intro n Q le m L ctx st aw split1 hok hm hpl ht hi hc hnc hs1 hsp hx hwk hQ
  have D := hok.distinct
  obtain ⟨-, ⟨wv, hwv⟩, ⟨bv, hbv⟩, hC, ⟨pv, hpv⟩⟩ := hpl
  have hBp : Mem.load .Mint64 m Block.naugraphBucket (zOfInt 0) = some (.Vptr L.bB Ptrofs.zero) :=
    hm.dB.ptr (by have := hok.capB; omega)
  have nW : ¬ (L.writesC L.bW ∨ L.bW = N) :=
    fun h => h.elim (notWC hok).1 (pw_ne D 7 19 (by decide) (by simp [Loc.blocks]))
  have hBN : L.bB ≠ N := pw_ne D 9 19 (by decide) (by simp [Loc.blocks])
  refine wp_trivArgs ht hs1 hBp hC ?_
  intro m4 hf4 hc4 hu4 hk4
  have hx4 : CntList L m4 st := by
    obtain ⟨⟨v, hv, hiv, hl⟩, ⟨pv', hpv', hpo⟩, hcap⟩ := hx
    exact ⟨⟨v, hv.unch hu4 (pw_ne D 4 19 (by decide) (by simp [Loc.blocks])), hiv, hl⟩,
      ⟨pv', hpv'.unch hu4 hBN, hpo⟩, hcap⟩
  refine wp_activeCallT hok (hm.unchN hok hu4) hi hnc hsp hc4 hf4 hc hx4
    ⟨⟨bv, hbv.unch hu4 hBN⟩, ⟨pv, hpv.unch hu4 hBN⟩⟩ ht
    (hwk.unch hu4 (pw_ne D 7 19 (by decide) (by simp [Loc.blocks]))
      (pw_ne D 8 19 (by decide) (by simp [Loc.blocks])) hBN) ?_
  intro le' m' hD hcl hbk' hu hk hw'
  have hu' : Unch m m' (fun z => L.writesC z ∨ z = N) := (hu4.mono fun _ h => .inr h).trans hu
  obtain ⟨⟨bv', hbv'⟩, ⟨pv'', hpv''⟩⟩ := hbk'
  refine hQ le' m' hD ⟨hcl.ints, ⟨wv, hwv.unch hu' nW⟩, ⟨bv', hbv'⟩,
    hC.keep ((hk4.trans hk).keep N), ⟨pv'', hpv''⟩⟩ hcl ?_ (hk4.trans hk) hw'
  exact hu'.mono fun _ h => h.elim (fun h => .inl (L.writesC_writes h)) .inr

end NautyVerified.Proofs.Refine
