import NautyVerified.Proofs.RefineCore.C.Args
import NautyVerified.Proofs.RefineCore.C.Spec
import NautyVerified.Proofs.Bestcell.Agree

/-!
# `refine_core`'s trivial pass

`trivialC` stores `refine_trivial`'s arguments into `r->triv` (`wp_trivArgsC`) and calls
`refine_trivial(&r->triv)` (`wp_trivCallC`, through `refineTrivial_satisfiesAt` at
`(bR, 328)`), then reloads `hint` from the struct. `wp_trivialCR` is the pass with the
callee's whole post-state for the continuation (the memory `m₁` at the call, its
`RefineTrivial.Cert` and `AgreesB`), for the certificate; `wp_trivialC` is the pass as a
`TrivialPassK` with the loop invariant `XC` (the work arrays, the struct's fields and
callee structs, and `active`'s plain bytes), keeping `KR` (`r = &bR[0]`) and writing only
`L.writesAt bR`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-! ## Frame facts -/

/-- Plain bytes in a block no written region touches stay plain. -/
theorem PlainAt.agrees {m m' : mem} {ls : List Hybrid.Footprint.Loc} {b : block} {o : Z} {len : Nat}
    (hp : PlainAt m b o len) (h : Hybrid.Footprint.Agrees m ls m')
    (hout : ∀ z, ¬ Hybrid.Footprint.InWritten ls b z) : PlainAt m' b o len := by
  obtain ⟨ys, hys⟩ := hp
  refine ⟨ys, ?_⟩
  have hg : ∀ k, Mem.getN k o (PMap.get b m'.mem_contents) = Mem.getN k o (PMap.get b m.mem_contents) :=
    fun k => Mem.getN_exten _ _ _ _ fun z _ => h.outside b z (hout z)
  have hr := Mem.loadbytes_range_perm _ _ _ _ _ hys
  have hr' : Mem.range_perm m' b o (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat len)) .Cur .Readable :=
    fun z hz => by
      have := hr z hz
      unfold Mem.perm at this ⊢
      rw [h.access]
      exact this
  unfold Mem.loadbytes at hys ⊢
  split at hys
  · split
    · rw [hg]; exact hys
    · rename_i hne
      exfalso
      apply hne
      cases hdec : Mem.range_perm_dec m' b o (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat len)) .Cur .Readable with
      | left _ => rfl
      | right hn => exact absurd hr' hn
  · cases hys

theorem StructOk.agrees {b : block} {o : ptrofs} {w : Nat} {m m' : mem} {ls : List Hybrid.Footprint.Loc}
    (h : StructOk b o w m) (ha : Hybrid.Footprint.Agrees m ls m') : StructOk b o w m' := by
  intro i hi
  have := h i hi
  unfold Mem.valid_access Mem.range_perm Mem.perm at this ⊢
  rw [ha.access]; exact this

/-- The struct's fields `[0, 84)` lie outside the written regions. -/
theorem FieldsR.agrees {m m' : mem} {bR : block} {L : Loc} {n : Nat} {ls : List Hybrid.Footprint.Loc}
    (h : FieldsR m bR L n) (ha : Hybrid.Footprint.Agrees m ls m')
    (hout : ∀ z : Z, intOfZ z < 88 → ¬ Hybrid.Footprint.InWritten ls bR z) : FieldsR m' bR L n := by
  have e : ∀ (c : memory_chunk) (k : Nat), k + size_chunk_nat c ≤ 88 →
      Mem.load c m' bR (zOfInt k) = Mem.load c m bR (zOfInt k) := fun c k hk =>
    ha.load_eq fun z _ h2 => hout z (by rw [intOfZ_zOfInt] at h2; omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨(e .Mint64 0 (by decide)).trans h0, (e .Mint64 8 (by decide)).trans h1,
    (e .Mint64 16 (by decide)).trans h2, (e .Mint64 24 (by decide)).trans h3,
    (e .Mint64 32 (by decide)).trans h4, (e .Mint64 40 (by decide)).trans h5,
    (e .Mint64 48 (by decide)).trans h6, (e .Mint64 56 (by decide)).trans h7,
    (e .Mint64 64 (by decide)).trans h8, (e .Mint32 72 (by decide)).trans h9,
    (e .Mint32 76 (by decide)).trans h10, (e .Mint32 80 (by decide)).trans h11⟩

theorem oT_zero : intOfZ (Ptrofs.unsigned (oT Ptrofs.zero)) = 328 := by decide
theorem oC_zero : intOfZ (Ptrofs.unsigned (oC Ptrofs.zero)) = 216 := by decide

/-- `refine_trivial`'s regions touch `bR` only at the hint (offset `400`). -/
theorem trivLocs_outR {n : Nat} {L : Loc} {bR : block} (hA : L.Apart bR) (z : Z) (hz : intOfZ z < 88) :
    ¬ Hybrid.Footprint.InWritten (trivLocsAt (hintLoc bR (oT Ptrofs.zero)) L n) bR z := by
  rintro ⟨l, hl, -, hb, h1, -⟩
  simp only [trivLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hA 0 (by decide) hb
  · exact hA 1 (by decide) hb
  · exact hA 2 (by decide) hb
  · exact hA 3 (by decide) hb
  · exact hA 4 (by decide) hb
  · exact hA 5 (by decide) hb
  · have e : intOfZ (Ptrofs.unsigned (Ptrofs.add (oT Ptrofs.zero) (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72)))) = 400 := by
      decide
    simp only [hintLoc] at h1
    rw [e] at h1; omega
  · exact hA 9 (by decide) hb

/-- `refine_trivial`'s regions miss `bR` below `r->triv`'s hint, in particular `r->cells`. -/
theorem trivLocs_outC {n : Nat} {L : Loc} {bR : block} (hA : L.Apart bR) (z : Z)
    (hz : intOfZ z < 328) :
    ¬ Hybrid.Footprint.InWritten (trivLocsAt (hintLoc bR (oT Ptrofs.zero)) L n) bR z := by
  rintro ⟨l, hl, -, hb, h1, -⟩
  simp only [trivLocsAt, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hA 0 (by decide) hb
  · exact hA 1 (by decide) hb
  · exact hA 2 (by decide) hb
  · exact hA 3 (by decide) hb
  · exact hA 4 (by decide) hb
  · exact hA 5 (by decide) hb
  · have e : intOfZ (Ptrofs.unsigned (Ptrofs.add (oT Ptrofs.zero) (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72)))) = 400 := by
      decide
    simp only [hintLoc] at h1
    rw [e] at h1; omega
  · exact hA 9 (by decide) hb

/-! ## The call -/

theorem lval_trivArgC {le : temp_env} {m : mem} {bR : block} {o : ptrofs}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR o)) :
    Exec.evalLvalue ge empty_env le m trivArgC = some (bR, oT o, .Full) := by
  simp only [trivArgC, rDeref, Exec.evalLvalue, Exec.evalExpr, hr, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode refTy = .By_copy from rfl, typeof, fieldR_triv]

/-- `longcode = refine_trivial(&r->triv); hint = r->triv.hint;`, the callee's post for the
continuation. -/
theorem wp_trivCallC {Q : Post} {le : temp_env} {n : Nat} {L : Loc} {ctx : Ctx n}
    {st : RefineSt n} {aw : Nat → Lib.Integers.int64} {split1 : Nat} {m : mem} {bR : block}
    (hr : PTree.get dense.id.«r» le = some (.Vptr bR Ptrofs.zero))
    (hpre : (trivSpecCAt bR (oT Ptrofs.zero) L ctx st aw split1).pre [.Vptr bR (oT Ptrofs.zero)] m)
    (hQ : ∀ m', (trivSpecCAt bR (oT Ptrofs.zero) L ctx st aw split1).post [.Vptr bR (oT Ptrofs.zero)] m E0
        (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode)) m' →
      Q.normal E0 empty_env
        (PTree.set dense.id.hint (.Vint (ir (refineTrivial ctx L.level split1 st).hint))
          (PTree.set dense.id.longcode (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode))
            (PTree.set (idOf 709) (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode)) le))) m') :
    Wp xi ge dense.fn.refine_core trivCallC Q empty_env le m := by
  wp_step; wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.refineTrivial Ptrofs.zero) (targs := [tptr trivTy])
    (tres := tlong) (cc := cc_default) _ (trivSpecCAt bR (oT Ptrofs.zero) L ctx st aw split1)
    (refineTrivial_satisfiesAt bR (oT Ptrofs.zero) L ctx st aw split1) rfl ?_ ?_ ?_ rfl hpre ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get dense.id.refine_trivial (empty_env : env) = none from rfl,
      find_refineTrivial, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, lval_trivArgC hr, typeof]
    rfl
  · simp [Genv.find_funct, funct_refineTrivial]
  rintro t v m' hpost
  have hp2 := hpost
  obtain ⟨⟨rfl, rfl, -, -, -, -, lh, -, -⟩, -⟩ := hp2
  simp only [set_opttemp, seqPost, Post.after, E0_append]
  wp_step
  simp only [temps_gss]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step
  apply wp_set_eval
  have hfit : intOfZ (Ptrofs.unsigned (oT Ptrofs.zero)) + 72 < 2 ^ 64 := by rw [oT_zero]; decide
  have hev : Exec.evalExpr ge empty_env
      (PTree.set dense.id.longcode (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode))
        (PTree.set (idOf 709) (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode)) le)) m'
      (.Efield trivArgC dense.id.hint tint) = some (.Vint (ir (refineTrivial ctx L.level split1 st).hint)) := by
    have hr2 : PTree.get dense.id.«r»
        (PTree.set dense.id.longcode (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode))
          (PTree.set (idOf 709) (.Vlong (lr (refineTrivial ctx L.level split1 st).longcode)) le)) =
        some (.Vptr bR Ptrofs.zero) := by
      rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hr
    rw [Exec.evalExpr, eval_trivArgC hr2]
    simp only [show typeof trivArgC = trivTy from rfl, fieldT_hintAt, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode, Mem.loadv, unsigned_addK hfit]
    exact lh
  rw [hev]
  exact hQ m' hpost

end NautyVerified.Proofs.Refine
