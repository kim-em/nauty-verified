import NautyVerified.Proofs.Sparse.Refine.SgPost
import NautyVerified.Proofs.Sparse.Refine.Code

/-!
# `refine_sg`'s call of `refine_sg_pure` and the copy back

`wp_callCopy`: `longcode = refine_sg_pure(&nv_sg_arg); *numcells = nv_sg_arg.numcells;
vmark1_val = nv_sg_arg.mv1; vmark2_val = nv_sg_arg.mv2; *code = CLEANUP(longcode);`
leaves the main loop's result in memory (`Mem`, through `Mem.ofWrites`), from
`refine_sg_pure`'s contract (`funSpecB`) and `RunHex`.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source NautyVerified.Proofs.Sparse
open NautyVerified.Proofs.Set (longs sk)
open NautyVerified.Proofs.Alloc (DynAt Keep)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Spec.SortC (iterF)

attribute [local instance] NautyEnv.sparse

local notation "N" => Block.nvSgArg

theorem Ok.nS {n : Nat} {L : Loc} (hok : Ok n L) {z : block} (h : z ∈ L.rblocks) :
    ¬ (L.writes z ∨ z = N) := fun e => e.elim (hok.rw z h) (hok.sgr z h)

/-- `Mem` after a change of `refine_sg`'s written blocks and `nv_sg_arg` that keeps every
block's permissions, given the new contents. -/
theorem Mem.ofWrites {n : Nat} {m m' : mem} {L : Loc} {G : Hex.SparseGraph n} {t t' : RefineSt n}
    {S S' : Scr} (hok : Ok n L) (hm : Mem m L G t S)
    (hu : Unch m m' (fun z => L.writes z ∨ z = N)) (hk : Alloc.KeepA m m')
    (lab : ArrayAt m' .Mint32 L.bl L.lb (ints t'.lab) n)
    (ptn : ArrayAt m' .Mint32 L.bp L.pb (ints t'.ptn) n)
    (nc : ArrayAt m' .Mint32 L.bn L.nb (fun _ => .Vint (ir t'.numcells)) 1)
    (act : ArrayAt m' .Mint64 L.ba L.ab (longs S'.aw) L.M)
    (actRep : Spec.SetRep (fun w => bv64 (S'.aw w)) L.M t'.active)
    (code : ∃ kv, ArrayAt m' .Mint32 L.bk L.kb kv 1)
    (w1 : ArrayAt m' .Mint32 L.b1 0 S'.w1 L.c1) (w2 : ArrayAt m' .Mint32 L.b2 0 S'.w2 L.c2)
    (w3 : ArrayAt m' .Mint32 L.b3 0 (ints S'.w3) n) (hi : W3Hi m' L n)
    (w4 : ArrayAt m' .Mint32 L.b4 0 S'.w4 L.c4)
    (v1 : Mem.load .Mint16signed m' Block.vmark1Val (zOfInt 0) = some (.Vint (ir S'.st1)))
    (s1 : 1 ≤ S'.st1 ∧ S'.st1 ≤ 32000)
    (a1 : ArrayAt m' .Mint16signed L.mb1 0 (markVals S'.mk1) L.mc1)
    (b1 : ∀ i < L.mc1, 0 ≤ S'.mk1 i ∧ S'.mk1 i ≤ S'.st1)
    (v2 : Mem.load .Mint16signed m' Block.vmark2Val (zOfInt 0) = some (.Vint (ir S'.st2)))
    (s2 : 1 ≤ S'.st2 ∧ S'.st2 ≤ 32000)
    (a2 : ArrayAt m' .Mint16signed L.mb2 0 (markVals S'.mk2) L.mc2)
    (b2 : ∀ i < L.mc2, 0 ≤ S'.mk2 i ∧ S'.mk2 i ≤ S'.st2) (vints : ScrInts S') :
    Mem m' L G t' S' where
  graph := hm.graph.unch hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks]))
    (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks]))
  lab := lab
  ptn := ptn
  nc := nc
  act := act
  actRep := actRep
  code := code
  d1 := hm.d1.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks])) fun _ => hk _
  d2 := hm.d2.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks])) fun _ => hk _
  d3 := hm.d3.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks])) fun _ => hk _
  d4 := hm.d4.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks])) fun _ => hk _
  w1 := w1
  w2 := w2
  w3 := w3
  hi := hi
  w4 := w4
  k1 :=
    { dyn := hm.k1.dyn.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks]))
        fun _ => hk _
      valLd := v1
      valW := ⟨fun z hz => (hk _).perm z _ (hm.k1.valW.1 z hz), hm.k1.valW.2⟩
      val1 := s1.1
      val32 := s1.2
      arr := a1
      bounds := b1
      bval := hm.k1.bval }
  k2 :=
    { dyn := hm.k2.dyn.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks]))
        fun _ => hk _
      valLd := v2
      valW := ⟨fun z hz => (hk _).perm z _ (hm.k2.valW.1 z hz), hm.k2.valW.2⟩
      val1 := s2.1
      val32 := s2.2
      arr := a2
      bounds := b2
      bval := hm.k2.bval }
  bit := fun q hq => by
    rw [hu.load _ _ _ (hok.nS (z := Block.bit) (by simp [Loc.rblocks]))]; exact hm.bit q hq
  left := fun q hq => by
    erw [hu.load _ _ _ (hok.nS (z := (NautyEnv.leftbit : block)) (by simp [Loc.rblocks]))]
    exact hm.left q hq
  vints := vints

/-- `nv_sg_arg.f` for an `int` field at offset `o`. -/
theorem eval_nvf32 {le : temp_env} {m : mem} {fld : ident} {o : Nat} {v : Lib.Integers.int}
    (hl : FieldOfs fld o) (ho : o < 2 ^ 63) (hv : Mem.load .Mint32 m N (zOfInt o) = some (.Vint v)) :
    Exec.evalExpr sge empty_env le m (nvf fld tint) = some (.Vint v) := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalExpr, eval_sgArg]
  simp only [show typeof (.Evar id.«nausparse:nv_sg_arg» sgArgTy) = sgArgTy from rfl,
    show Exec.lvalOfField sge sgArgTy fld (.Vptr N Ptrofs.zero) = _ from hl, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode, Mem.loadv, hu, hv]

/-- `*numcells = x`, given only the array. -/
theorem wp_storeNcA {f : function} {Q : Post} {le : temp_env} {m : mem} {L : Loc} {old : Nat → val}
    {rhs : expr} {x : Nat}
    (hle : PTree.get id.numcells le = some (.Vptr L.bn L.nofs))
    (hnc : ArrayAt m .Mint32 L.bn L.nb old 1)
    (hrhs : Exec.evalExpr sge empty_env le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', ArrayAt m' .Mint32 L.bn L.nb (fun _ => .Vint (ir x)) 1 → Unch m m' (· = L.bn) →
      Alloc.KeepA m m' → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (.Ederef (pi id.numcells) tint) rhs) Q empty_env le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array hnc (show 0 < 1 by decide) (.Vint (ir x)) rfl
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hle, hrhs, hrty]
  simp only [typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode, Mem.storev]
  have he : elemOfs .Mint32 L.nb 0 = Ptrofs.unsigned L.nofs := by
    unfold elemOfs
    rw [show csize .Mint32 * ((0 : Nat) : Int) = 0 by simp, Int.add_zero, zOfInt_intOfZ]
  rw [← he, hst]
  refine hQ m' (harr'.congr fun i hi => ?_) (Unch.store hst rfl) (Alloc.KeepA.storeArr hnc hst)
    (fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ hz)
  have : i = 0 := by omega
  subst this; rfl

/-- `nv_sg_arg.f` for an `unsigned long` field at offset `o`. -/
theorem eval_nvf64 {le : temp_env} {m : mem} {fld : ident} {o : Nat} {v : Lib.Integers.int64}
    (hl : FieldOfs fld o) (ho : o < 2 ^ 63) (hv : Mem.load .Mint64 m N (zOfInt o) = some (.Vlong v)) :
    Exec.evalExpr sge empty_env le m (nvf fld tulong) = some (.Vlong v) := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalExpr, eval_sgArg]
  simp only [show typeof (.Evar id.«nausparse:nv_sg_arg» sgArgTy) = sgArgTy from rfl,
    show Exec.lvalOfField sge sgArgTy fld (.Vptr N Ptrofs.zero) = _ from hl, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode, Mem.loadv, hu, hv]

/-- `nv_sg_arg.f = rhs;` for a field at offset `o` with chunk `c`, storing `rhs`'s value cast to
the field's type. -/
theorem wp_setFieldSC {Q : Post} {le : temp_env} {m : mem} {fld : ident}
    {ty : Cfrontend.Ctypes.type} {rhs : expr} {o : Nat} {c : memory_chunk} {v v' : val}
    (hl : FieldOfs fld o) (ho : o < 2 ^ 63)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr sge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v')
    (hacc : Mem.valid_access m c N (zOfInt o) .Writable)
    (hQ : ∀ m', Mem.store c m N (zOfInt o) v' = some m' → Q.normal E0 empty_env le m') :
    Wp xi sge sparse.fn.refine_sg
      (sk (.Sassign (.Efield (.Evar id.«nausparse:nv_sg_arg» sgArgTy) fld ty) rhs)) Q empty_env le m := by
  obtain ⟨m', hst⟩ := Mem.valid_access_store m c N _ v' hacc
  wp_step; wp_step
  apply wp_assign_eval
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalLvalue, eval_sgArg]
  have e1 : typeof (expr.Efield (.Evar id.«nausparse:nv_sg_arg» sgArgTy) fld ty) = ty := rfl
  simp only [show typeof (.Evar id.«nausparse:nv_sg_arg» sgArgTy) = sgArgTy from rfl,
    show Exec.lvalOfField sge sgArgTy fld (.Vptr N Ptrofs.zero) = _ from hl, hv]
  rw [e1, hcast]
  simp only [Exec.assignLoc, hmode, Mem.storev, hu, hst]
  exact hQ m' hst

/-- The `e` region `refine_sg_pure` reads: `g->e` with `g->nde` entries, or `nv_sg_e0` for a
graph without edges. -/
def eLoc (b : block) (o : ptrofs) (k : Nat) : ELoc :=
  if k = 0 then ⟨Block.nvSgE0, Ptrofs.zero, 1⟩ else ⟨b, o, k⟩

/-- A field apart from `e` and `elen`. -/
def notEL (x : Nat × memory_chunk × val) : Bool := SgApart 40 .Mint64 x && SgApart 112 .Mint64 x

theorem SgFieldsAt.filter {m : mem} {fs : List (Nat × memory_chunk × val)} (h : SgFieldsAt m fs)
    (p : Nat × memory_chunk × val → Bool) : SgFieldsAt m (fs.filter p) :=
  fun x hx => h x ((List.mem_filter.1 hx).1)

/-- `if (nv_sg_arg.elen == 0) { nv_sg_arg.e = nv_sg_e0; nv_sg_arg.elen = 1; }` -/
theorem wp_e0Fix {Q : Post} {le : temp_env} {m : mem} {fs : List (Nat × memory_chunk × val)}
    {b : block} {o : ptrofs} {nde : Nat}
    (hf : SgFieldsAt m fs) (hc : SgArgOk m)
    (hl : Mem.load .Mint64 m N (zOfInt 112) = some (.Vlong (lr nde)))
    (he : Mem.load .Mint64 m N (zOfInt 40) = some (.Vptr b o)) (hnde : nde < 2 ^ 63)
    (hQ : ∀ m', SgFieldsAt m' ((112, .Mint64, .Vlong (lr (eLoc b o nde).len)) ::
        (40, .Mint64, .Vptr (eLoc b o nde).b (eLoc b o nde).ofs) :: fs.filter notEL) →
      SgArgOk m' → Unch m m' (· = N) → Alloc.KeepA m m' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Q.normal E0 empty_env le m') :
    Wp xi sge F e0Fix Q empty_env le m := by
  have hfa : (fs.filter notEL).all (SgApart 40 .Mint64) = true := List.all_eq_true.2 fun x hx => by
    have := (List.mem_filter.1 hx).2
    simp only [notEL, Bool.and_eq_true] at this
    exact this.1
  have hfb : (fs.filter notEL).all (SgApart 112 .Mint64) = true := List.all_eq_true.2 fun x hx => by
    have := (List.mem_filter.1 hx).2
    simp only [notEL, Bool.and_eq_true] at this
    exact this.2
  apply wp_if_eval
  rw [Exec.evalExpr, eval_nvf64 field_elen (by decide) hl]
  simp only [Exec.evalExpr, typeof, cop]
  have heq := Sparse.Prep.eq_lr (a := nde) (b := 0) hnde (by decide)
  simp only [Int.natCast_zero] at heq
  rw [show Lib.Integers.Int.repr (zOfInt 0) = ir 0 from rfl, cast_int_long_ir (by unfold InInt; omega), heq]
  by_cases h0 : nde = 0
  · subst h0
    simp only [decide_true, ite_true]
    wp_step
    refine wp_setFieldS (v := .Vptr Block.nvSgE0 Ptrofs.zero) field_e (by decide) rfl ?_ rfl
      (hc.access (by decide) (by decide)) ?_
    · simp only [Exec.evalExpr, Exec.lvalOfVar,
        show PTree.get id.«nausparse:nv_sg_e0» (empty_env : env) = none from rfl,
        find_nvSgE0, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
    intro m1 hst1
    simp only [E0_append]
    have hc1 := hc.store hst1 (by decide)
    refine wp_setFieldSC (v := .Vint (ir 1)) (v' := .Vlong (lr 1)) field_elen (by decide) rfl rfl rfl
      (hc1.access (by decide) (by decide)) ?_
    intro m2 hst2
    have f1 := (hf.filter notEL).store hst1 rfl hfa
    refine hQ m2 (f1.store hst2 rfl ?_) (hc1.store hst2 (by decide))
      ((Unch.store hst1 (S := (· = N)) rfl).trans (Unch.store hst2 (S := (· = N)) rfl))
      ((Alloc.KeepA.store hst1 (by rw [intOfZ_zOfInt]; omega)).trans
        (Alloc.KeepA.store hst2 (by rw [intOfZ_zOfInt]; omega)))
      (fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst2 _ (Mem.store_valid_block_1 _ _ _ _ _ _ hst1 _ h))
    simp only [List.all_cons, hfb, Bool.and_true]
    decide
  · simp only [h0, decide_false]
    apply wp_skip
    refine hQ m (fun x hx => ?_) hc (Unch.refl _ _) (Alloc.KeepA.refl _) (fun _ h => h)
    simp only [eLoc, h0, ite_false, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hl
    · exact he
    · exact hf.filter notEL x hx

/-- `longcode = refine_sg_pure(&nv_sg_arg);` then the copy back and `*code = CLEANUP(longcode)`. -/
theorem wp_callCopy {xi : ExternalCalls}
    (hP : Satisfies xi sge (.Internal sparse.fn.refine_sg_pure) (NautyVerified.Sparse.RefineSg.funSpecB sge))
    (hR : NautyVerified.Sparse.RefineSg.RunHex) {Q : Post} {le : temp_env} {n : Nat} {L : Loc}
    {G : Hex.SparseGraph n} {t : RefineSt n} {S : Scr} {E : ELoc} {d : Bool}
    {ev cv av kv : Nat → Lib.Integers.int} {m : mem}
    (hok : Ok n L) (hm : Mem m L G t S) (hr : RepD d L t S) (hv : t.Valid L.level)
    (hb : Budget L.level t) (hc : t.longcode < 2 ^ 31)
    (hsat : (iterF (loopStep (.ofGraph G) L.level) n t).queue.isEmpty = true ∨
      n ≤ (iterF (loopStep (.ofGraph G) L.level) n t).numcells)
    (hf : SgFieldsAt m (callFields L t S E d)) (hsg : SgArgOk m)
    (he : ArrayAt m .Mint32 E.b (intOfZ (Ptrofs.unsigned E.ofs)) (fun j => .Vint (ev j)) E.len)
    (he0 : 0 < E.len) (hel : G.neighbors.size ≤ E.len) (helt : E.len < 2 ^ 62)
    (hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int))
    (hcv : ArrayAt m .Mint32 L.b1 0 (fun i => .Vint (cv i)) n)
    (hav : ArrayAt m .Mint32 L.b2 0 (fun i => .Vint (av i)) n)
    (hkv : ArrayAt m .Mint32 L.b4 0 (fun i => .Vint (kv i)) n)
    (hcst : d = true → ∀ v < n, cv v = ir (t.cellstart[v]! : Int))
    (hq : ∀ i < t.queue.size, av i = ir (t.queue[i]! : Int))
    (hdist : [L.bl, L.bp, L.ba, L.bv, L.bd, E.b, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N].Pairwise (· ≠ ·))
    (hpa : NautyVerified.Proofs.Refine.PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M))
    (ht : Tmp le L t)
    (hQ : ∀ le' m' S', Mem m' L G (iterF (loopStep (.ofGraph G) L.level) n t) S' →
      (∀ i < n, S'.w3[i]! < 2147483648) →
      ArrayAt m' .Mint32 L.bk L.kb (fun _ => .Vint (ir (Hex.GraphIso.Nauty.cleanup
        (Hex.GraphIso.Nauty.mash (iterF (loopStep (.ofGraph G) L.level) n t).longcode
          (iterF (loopStep (.ofGraph G) L.level) n t).numcells)))) 1 →
      Unch m m' (fun z => L.writes z ∨ z = N) → Alloc.KeepA m m' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → SgArgOk m' →
      Q.normal E0 empty_env le' m') :
    Wp xi sge F (.Ssequence callPure copyBack) Q empty_env le m := by
  have hdist' : [N, L.bl, L.bp, L.ba, L.bv, L.bd, E.b, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2].Pairwise (· ≠ ·) :=
    List.Pairwise.perm (l := [L.bl, L.bp, L.ba, L.bv, L.bd, E.b, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2] ++ [N])
      hdist (List.perm_append_singleton _ _) fun h => Ne.symm h
  have hpre := pre_sg hR hok hm hr hv hb hc hsat hf hsg he he0 hel helt hev hcv hav hkv hcst hq hdist'
  obtain ⟨stk, ins, hread, -⟩ := readAll_sg (d := d) hok hm hf hsg he he0 hcv hav hkv
  have hwr := written_sg (by have := hok.Mlt; omega) (by have := hok.nlt; omega)
    (by have := hm.k1.dyn.capLt; omega) (by have := hm.k2.dyn.capLt; omega) (by omega) hf hread hpa
  wp_step; wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.pure Ptrofs.zero) (targs := [tptr (Cfrontend.Ctypes.type.Tstruct id.«nv_sg» Cfrontend.Ctypes.noattr)])
    (tres := tlong) (cc := cc_default) _ (NautyVerified.Sparse.RefineSg.funSpecB sge) hP rfl ?_ ?_ ?_ rfl
    ⟨hpre, hwr⟩ ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get id.refine_sg_pure (empty_env : env) = none from rfl,
      find_pure, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, Exec.evalLvalue, Exec.lvalOfVar,
      show PTree.get id.«nausparse:nv_sg_arg» (empty_env : env) = none from rfl,
      find_nvSgArg, typeof]
    rfl
  · simp [Genv.find_funct, funct_pure]
  rintro tr v m1 ⟨rfl, hcert⟩
  obtain ⟨rfl, sa, hval, hbud⟩ := post_sg hR hok hm hr hv hb hc hsat hf hsg he he0 hel helt hev hcv hav
    hkv hcst hq hdist hcert
  simp only [set_opttemp, E0_append]
  wp_step
  simp only [temps_gss, E0_append]
  have pw := pw_ne hok.wdistinct
  have hWN : ∀ z ∈ L.wblocks, z ≠ N := hok.sgw
  have hnN : L.bn ≠ N := hWN _ (by simp [Loc.wblocks])
  have h1N : Block.vmark1Val ≠ N := hWN _ (by simp [Loc.wblocks])
  have h2N : Block.vmark2Val ≠ N := hWN _ (by simp [Loc.wblocks])
  have hnL : L.bn ∉ [L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
    exact ⟨Ne.symm (pw 0 2 (by decide) (by simp [Loc.wblocks])),
      Ne.symm (pw 1 2 (by decide) (by simp [Loc.wblocks])), pw 2 3 (by decide) (by simp [Loc.wblocks]),
      pw 2 5 (by decide) (by simp [Loc.wblocks]), pw 2 6 (by decide) (by simp [Loc.wblocks]),
      pw 2 7 (by decide) (by simp [Loc.wblocks]), pw 2 8 (by decide) (by simp [Loc.wblocks]),
      pw 2 9 (by decide) (by simp [Loc.wblocks]), pw 2 10 (by decide) (by simp [Loc.wblocks]), hnN⟩
  have h1L : Block.vmark1Val ∉ [L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
    exact ⟨Ne.symm (pw 0 11 (by decide) (by simp [Loc.wblocks])),
      Ne.symm (pw 1 11 (by decide) (by simp [Loc.wblocks])), Ne.symm (pw 3 11 (by decide) (by simp [Loc.wblocks])),
      Ne.symm (pw 5 11 (by decide) (by simp [Loc.wblocks])), Ne.symm (pw 6 11 (by decide) (by simp [Loc.wblocks])),
      Ne.symm (pw 7 11 (by decide) (by simp [Loc.wblocks])), Ne.symm (pw 8 11 (by decide) (by simp [Loc.wblocks])),
      Ne.symm (pw 9 11 (by decide) (by simp [Loc.wblocks])), Ne.symm (pw 10 11 (by decide) (by simp [Loc.wblocks])), h1N⟩
  have h2L : Block.vmark2Val ∉ [L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
    exact ⟨Ne.symm (pw 0 12 (by decide) (by simp [Loc.wblocks])),
      Ne.symm (pw 1 12 (by decide) (by simp [Loc.wblocks])), Ne.symm (pw 3 12 (by decide) (by simp [Loc.wblocks])),
      Ne.symm (pw 5 12 (by decide) (by simp [Loc.wblocks])), Ne.symm (pw 6 12 (by decide) (by simp [Loc.wblocks])),
      Ne.symm (pw 7 12 (by decide) (by simp [Loc.wblocks])), Ne.symm (pw 8 12 (by decide) (by simp [Loc.wblocks])),
      Ne.symm (pw 9 12 (by decide) (by simp [Loc.wblocks])), Ne.symm (pw 10 12 (by decide) (by simp [Loc.wblocks])), h2N⟩
  have hle_nc : PTree.get id.numcells (PTree.set id.longcode (Vlong (lr (Hex.GraphIso.Nauty.mash
      (iterF (loopStep (Graph.ofGraph G) L.level) n t).longcode (iterF (loopStep (Graph.ofGraph G) L.level) n t).numcells : Nat)))
      (PTree.set (idOf 729) (Vlong (lr (Hex.GraphIso.Nauty.mash
      (iterF (loopStep (Graph.ofGraph G) L.level) n t).longcode (iterF (loopStep (Graph.ofGraph G) L.level) n t).numcells : Nat))) le)) =
      some (.Vptr L.bn L.nofs) := by
    rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact ht.numcells
  wp_step; wp_step; wp_step
  refine wp_storeNcA hle_nc (hm.nc.unch sa.unch hnL) (eval_nvf32 field_numcells (by decide) sa.nc) rfl ?_
  intro m2 hnc2 hu2 hk2 hv2
  have pwb : ∀ i j (hij : i < j) (hj : j < 13), L.wblocks[i]'(by simp [Loc.wblocks]; omega) ≠
      L.wblocks[j]'(by simp [Loc.wblocks]; omega) :=
    fun i j hij hj => pw i j hij (by simp [Loc.wblocks]; omega)
  have nS : ∀ i (hi : i < 13), i ≠ 2 → i ≠ 11 → i ≠ 12 →
      ¬ (L.wblocks[i]'(by simp [Loc.wblocks]; omega) = L.bn ∨
        L.wblocks[i]'(by simp [Loc.wblocks]; omega) = Block.vmark1Val ∨
        L.wblocks[i]'(by simp [Loc.wblocks]; omega) = Block.vmark2Val) := by
    intro i hi h2 h11 h12 e
    rcases e with e | e | e
    · rcases Nat.lt_or_gt_of_ne h2 with h | h
      · exact pwb i 2 h (by decide) e
      · exact pwb 2 i h hi e.symm
    · rcases Nat.lt_or_gt_of_ne h11 with h | h
      · exact pwb i 11 h (by decide) e
      · exact pwb 11 i h hi e.symm
    · exact pwb i 12 (by omega) (by decide) e
  obtain ⟨st1', mk1', s1a, s1b, l152, a1, b1⟩ := sa.k1
  obtain ⟨st2', mk2', s2a, s2b, l156, a2, b2⟩ := sa.k2
  have hW1 : Mem.valid_access m2 .Mint16signed Block.vmark1Val (zOfInt 0) .Writable :=
    hu2.access _ _ _ _ (pwb 2 11 (by decide) (by decide)).symm (sa.unch.access _ _ _ _ h1L hm.k1.valW)
  simp only [E0_append]
  wp_step; wp_step; wp_step
  refine Sparse.wp_storeVal (x := st1') (by omega)
    (eval_nvf32 field_mv1 (by decide) ((hu2.load _ _ _ (fun e => hnN e.symm)).trans l152)) rfl hW1 ?_
  intro m3 hst3
  have hu3 : Unch m2 m3 (· = Block.vmark1Val) := Unch.store hst3 rfl
  have hW2 : Mem.valid_access m3 .Mint16signed Block.vmark2Val (zOfInt 0) .Writable :=
    hu3.access _ _ _ _ (pwb 11 12 (by decide) (by decide)).symm
      (hu2.access _ _ _ _ (pwb 2 12 (by decide) (by decide)).symm (sa.unch.access _ _ _ _ h2L hm.k2.valW))
  simp only [E0_append]
  wp_step; wp_step; wp_step
  refine Marks2.wp_storeVal (x := st2') (by omega)
    (eval_nvf32 field_mv2 (by decide) (((hu3.load _ _ _ (fun e => h1N e.symm)).trans
      (hu2.load _ _ _ (fun e => hnN e.symm))).trans l156)) rfl hW2 ?_
  intro m4 hst4
  have hu4 : Unch m3 m4 (· = Block.vmark2Val) := Unch.store hst4 rfl
  have U : Unch m1 m4 (fun z => z = L.bn ∨ z = Block.vmark1Val ∨ z = Block.vmark2Val) :=
    ((hu2.mono fun _ h => .inl h).trans (hu3.mono fun _ h => .inr (.inl h))).trans
      (hu4.mono fun _ h => .inr (.inr h))
  have U34 : Unch m2 m4 (fun z => z = Block.vmark1Val ∨ z = Block.vmark2Val) :=
    (hu3.mono fun _ h => .inl h).trans (hu4.mono fun _ h => .inr h)
  have hk4 : Alloc.KeepA m m4 :=
    ((sa.keep.trans hk2).trans (Alloc.KeepA.store hst3 (by rw [intOfZ_zOfInt]; omega))).trans
      (Alloc.KeepA.store hst4 (by rw [intOfZ_zOfInt]; omega))
  have hv4 : ∀ z, Mem.valid_block m z → Mem.valid_block m4 z := fun z h =>
    Mem.store_valid_block_1 _ _ _ _ _ _ hst4 _ (Mem.store_valid_block_1 _ _ _ _ _ _ hst3 _
      (hv2 _ (sa.valid _ h)))
  have hU4 : Unch m m4 (fun z => L.writes z ∨ z = N) := by
    refine (sa.unch.mono fun z hz => ?_).trans (U.mono fun z hz => ?_)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact .inr rfl | exact .inl (by simp [Loc.writes, Loc.wblocks])
    · rcases hz with rfl | rfl | rfl <;> exact .inl (by simp [Loc.writes, Loc.wblocks])
  obtain ⟨aw, haw, hrep⟩ := sa.act
  obtain ⟨c1, hc1⟩ := sa.w1
  obtain ⟨c2, hc2⟩ := sa.w2
  obtain ⟨c4, hc4⟩ := sa.w4
  obtain ⟨h3, hsz3, hlt3, ha3⟩ := sa.w3
  obtain ⟨kv, hkv⟩ := hm.code
  have hkL : L.bk ∉ [L.bl, L.bp, L.ba, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2, N] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
    exact ⟨Ne.symm (pw 0 4 (by decide) (by simp [Loc.wblocks])),
      Ne.symm (pw 1 4 (by decide) (by simp [Loc.wblocks])), Ne.symm (pw 3 4 (by decide) (by simp [Loc.wblocks])),
      pw 4 5 (by decide) (by simp [Loc.wblocks]), pw 4 6 (by decide) (by simp [Loc.wblocks]),
      pw 4 7 (by decide) (by simp [Loc.wblocks]), pw 4 8 (by decide) (by simp [Loc.wblocks]),
      pw 4 9 (by decide) (by simp [Loc.wblocks]), pw 4 10 (by decide) (by simp [Loc.wblocks]),
      hWN _ (by simp [Loc.wblocks])⟩
  have hse1 := Search.sign_ext16_ir (a := (st1' : Int)) (by omega) (by omega)
  have hse2 := Search.sign_ext16_ir (a := (st2' : Int)) (by omega) (by omega)
  let S' : Scr :=
    { w1 := fun i => if i < n then .Vint (c1 i) else S.w1 i
      w2 := fun i => if i < n then .Vint (c2 i) else S.w2 i
      w3 := h3
      w4 := fun i => if i < n then .Vint (c4 i) else S.w4 i
      st1 := st1', mk1 := mk1', st2 := st2', mk2 := mk2', aw := aw }
  have hm4 : Mem m4 L G (iterF (loopStep (.ofGraph G) L.level) n t) S' :=
    Mem.ofWrites (S' := S') hok hm hU4 hk4
      (sa.lab.unch U (nS 0 (by decide) (by decide) (by decide) (by decide)))
      (sa.ptn.unch U (nS 1 (by decide) (by decide) (by decide) (by decide)))
      (hnc2.unch U34 fun e => e.elim (pwb 2 11 (by decide) (by decide)) (pwb 2 12 (by decide) (by decide)))
      (haw.unch U (nS 3 (by decide) (by decide) (by decide) (by decide))) hrep
      ⟨kv, (hkv.unch sa.unch hkL).unch U (nS 4 (by decide) (by decide) (by decide) (by decide))⟩
      (hc1.unch U (nS 5 (by decide) (by decide) (by decide) (by decide)))
      (hc2.unch U (nS 6 (by decide) (by decide) (by decide) (by decide)))
      (ha3.unch U (nS 7 (by decide) (by decide) (by decide) (by decide)))
      (sa.hi.unch U (nS 7 (by decide) (by decide) (by decide) (by decide)))
      (hc4.unch U (nS 8 (by decide) (by decide) (by decide) (by decide)))
      (by
        rw [hu4.load _ _ _ (show ¬ Block.vmark1Val = Block.vmark2Val from pwb 11 12 (by decide) (by decide)),
          Mem.load_store_same _ _ _ _ _ _ hst3]
        exact congrArg (fun x => some (Vint x)) hse1)
      ⟨s1a, s1b⟩
      (a1.unch U (nS 9 (by decide) (by decide) (by decide) (by decide))) b1
      (by
        rw [Mem.load_store_same _ _ _ _ _ _ hst4]
        exact congrArg (fun x => some (Vint x)) hse2)
      ⟨s2a, s2b⟩
      (a2.unch U (nS 10 (by decide) (by decide) (by decide) (by decide))) b2
      ⟨hm.vints.1.ite n c1, hm.vints.2.1.ite n c2, hm.vints.2.2.ite n c4⟩
  simp only [E0_append]
  wp_step; wp_step
  refine wp_code hok hm4 (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact ht.code)
    (temps_gss _ _ _) (Nat.lt_trans (NautyVerified.Proofs.Refine.mash_lt _ _) (by decide)) ?_
  intro m5 hm5 hcode5 hu5 hk5 hv5
  refine hQ _ m5 S' hm5 (fun i hi => by simpa [S'] using hlt3 i hi) hcode5
    (hU4.trans (hu5.mono fun z hz => .inl (by rw [hz]; simp [Loc.writes, Loc.wblocks])))
    (hk4.trans hk5) (fun z h => hv5 _ (hv4 _ h)) ?_
  refine (sa.sg.unch U (fun e => ?_) (fun e => ?_)).unch hu5 (fun e => ?_) (fun e => ?_)
  · rcases e with e | e | e
    · exact hnN e.symm
    · exact h1N e.symm
    · exact h2N e.symm
  · rcases e with e | e | e
    · exact hok.e0w _ (by simp [Loc.wblocks]) e.symm
    · exact hok.e0w _ (by simp [Loc.wblocks]) e.symm
    · exact hok.e0w _ (by simp [Loc.wblocks]) e.symm
  · exact hWN _ (by simp [Loc.wblocks]) e.symm
  · exact hok.e0w _ (by simp [Loc.wblocks]) e.symm

end NautyVerified.Proofs.Sparse.Refine
