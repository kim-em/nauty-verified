import NautyVerified.Proofs.Refine.Trivial
import NautyVerified.Proofs.Refine.Finish
import NautyVerified.Proofs.Nextelement.Satisfies

/-!
# `refine`'s trivial-splitter pass, outlined

`refine` calls the static `refine_trivial` for a singleton splitter. Its body
is the pass `trivialG D0` followed by `return (long)hint * 32768 + longcode;`,
and `refine` unpacks the result with `/ 32768` and `% 32768`.
`refineTrivial_satisfies`: `refine_trivial` satisfies `trivialSpec`, from
`wp_trivialG`. `wp_trivial`: the call and the unpacking are `TrivialPass`.
The packing is exact because the code entering the pass is a `MASH` result,
below `2^15`, and the pass keeps it there (`refineTrivial_code`).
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
open Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-! ## The pass keeps `maxpos` and a small code -/

theorem trivialSplit_props {n : Nat} (level cell1 cell2 : Nat) (c1 c2 : Int) (st : RefineSt n) :
    (trivialSplit level cell1 cell2 c1 c2 st).maxpos = st.maxpos ∧
      (st.longcode < 32768 → (trivialSplit level cell1 cell2 c1 c2 st).longcode < 32768) := by
  unfold trivialSplit
  repeat' split
  all_goals first | exact ⟨rfl, fun _ => mash_lt _ _⟩ | exact ⟨rfl, id⟩

theorem trivialCell_props {n : Nat} (level : Nat) (gRow : VSet n) (cell1 cell2 : Nat)
    (st : RefineSt n) :
    (trivialCell level gRow cell1 cell2 st).maxpos = st.maxpos ∧
      (st.longcode < 32768 → (trivialCell level gRow cell1 cell2 st).longcode < 32768) := by
  unfold trivialCell
  split
  · exact ⟨rfl, id⟩
  · exact trivialSplit_props _ _ _ _ _ _

theorem refineTrivial_go_props {n : Nat} (level : Nat) (gRow : VSet n) :
    ∀ (cs : List (Nat × Nat)) (st : RefineSt n),
      (refineTrivial.go level gRow cs st).maxpos = st.maxpos ∧
        (st.longcode < 32768 → (refineTrivial.go level gRow cs st).longcode < 32768)
  | [], _ => ⟨rfl, id⟩
  | (a, b) :: rest, st => by
    have h1 := trivialCell_props level gRow a b st
    have h2 := refineTrivial_go_props level gRow rest (trivialCell level gRow a b st)
    exact ⟨h2.1.trans h1.1, fun h => h2.2 (h1.2 h)⟩

theorem refineTrivial_maxpos {n : Nat} (ctx : Ctx n) (level split1 : Nat) (st : RefineSt n) :
    (refineTrivial ctx level split1 st).maxpos = st.maxpos :=
  (refineTrivial_go_props level _ _ st).1

theorem refineTrivial_code {n : Nat} (ctx : Ctx n) (level split1 : Nat) (st : RefineSt n)
    (h : st.longcode < 32768) : (refineTrivial ctx level split1 st).longcode < 32768 :=
  (refineTrivial_go_props level _ _ st).2 h

/-! ## `long` arithmetic of the packing -/

section Cop
variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
variable (ce : composite_env) (m : mem) (a b : attr) (x y : Lib.Integers.int64)
  (k : Lib.Integers.int)

@[simp, cop] theorem mul_sli : sem_binary_operation ce .Omul (.Vlong x) (Tlong .Signed a)
    (.Vint k) (Tint .I32 .Signed b) m =
      some (.Vlong (Lib.Integers.Int64.mul x (Lib.Integers.Int64.repr (Lib.Integers.Int.signed k)))) :=
  rfl

@[simp, cop] theorem add_sll : sem_binary_operation ce .Oadd (.Vlong x) (Tlong .Signed a)
    (.Vlong y) (Tlong .Signed b) m = some (.Vlong (Lib.Integers.Int64.add x y)) := rfl

@[simp, cop] theorem cast_sll : sem_cast (.Vlong x) (Tlong .Signed a) (Tlong .Signed b) m =
    some (.Vlong x) := rfl

/-- `x / 32768` on a signed `long`. -/
@[simp, cop] theorem div_sl32768 : sem_binary_operation ce .Odiv (.Vlong x) (Tlong .Signed a)
    (.Vint (ir 32768)) (Tint .I32 .Signed b) m =
      some (.Vlong (Lib.Integers.Int64.divs x
        (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 32768))))) := by
  simp [sem_binary_operation, sem_div, sem_binarith, classify_binarith, sem_cast, classify_cast,
    binarith_type, CompCert4Lean.X86_64.Archi.ptr64]
  exact ⟨⟨by decide, fun _ => by decide⟩, rfl⟩

/-- `x % 32768` on a signed `long`. -/
@[simp, cop] theorem mod_sl32768 : sem_binary_operation ce .Omod (.Vlong x) (Tlong .Signed a)
    (.Vint (ir 32768)) (Tint .I32 .Signed b) m =
      some (.Vlong (Lib.Integers.Int64.mods x
        (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 32768))))) := by
  simp [sem_binary_operation, sem_mod, sem_binarith, classify_binarith, sem_cast, classify_cast,
    binarith_type, CompCert4Lean.X86_64.Archi.ptr64]
  exact ⟨⟨by decide, fun _ => by decide⟩, rfl⟩

end Cop

theorem lr_add' (a b : Nat) :
    Lib.Integers.Int64.add (lr a) (lr b) = lr ((a + b : Nat) : Int) := by
  apply bv64_inj.1
  simp only [bv64_add, bv64_repr, intOfZ_zOfInt]
  push_cast
  rw [BitVec.ofInt_add]

/-- The packed result. -/
theorem pack_eq {h c : Nat} (hh : h < 2147483648) :
    Lib.Integers.Int64.add
      (Lib.Integers.Int64.mul (cast_int_long .Signed (ir h))
        (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 32768)))) (lr c) =
      lr ((h * 32768 + c : Nat) : Int) := by
  rw [cast_int_long_ir (a := h) ⟨by omega, by omega⟩]
  have h2 : Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 32768)) = lr (32768 : Nat) := by
    apply bv64_inj.1
    rw [bv64_repr, bv64_repr, intOfZ_zOfInt, show intOfZ (Lib.Integers.Int.signed (ir 32768)) =
      ((32768 : Nat) : Int) from signed_ir (by decide)]
  rw [h2, Alloc.lr_mul, ← Int.natCast_mul, lr_add']

/-- `quot` and `rem` of small nonnegative `long`s by `32768`. -/
theorem divs_mods_32768 {p : Nat} (hp : p < 2 ^ 62) :
    Lib.Integers.Int64.divs (lr p) (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 32768))) =
        lr ((p / 32768 : Nat) : Int) ∧
      Lib.Integers.Int64.mods (lr p) (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir 32768))) =
        lr ((p % 32768 : Nat) : Int) := by
  have ed : ∀ x y : Lib.Integers.int64, Lib.Integers.Int64.divs x y = Lib.Integers.Int64.repr
      (ZArith.BinInt.Z.quot (Lib.Integers.Int64.signed x) (Lib.Integers.Int64.signed y)) :=
    fun _ _ => rfl
  have em : ∀ x y : Lib.Integers.int64, Lib.Integers.Int64.mods x y = Lib.Integers.Int64.repr
      (ZArith.BinInt.Z.sub (Lib.Integers.Int64.signed x) (ZArith.BinInt.Z.mul
        (ZArith.BinInt.Z.quot (Lib.Integers.Int64.signed x) (Lib.Integers.Int64.signed y))
        (Lib.Integers.Int64.signed y))) := fun _ _ => rfl
  have h32 : intOfZ (Lib.Integers.Int.signed (ir 32768)) = ((32768 : Nat) : Int) :=
    signed_ir (by decide)
  have h1 : (BitVec.ofInt 64 (p : Int)).toInt = p := by
    rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> omega
  have h2 : (BitVec.ofInt 64 ((32768 : Nat) : Int)).toInt = 32768 := by
    rw [BitVec.toInt_ofInt]; apply Int.bmod_eq_of_le <;> decide
  constructor
  · apply bv64_inj.1
    rw [ed, bv64_repr, bv64_repr]
    simp only [ZArith.BinInt.Z.quot, intOfZ_zOfInt, intOfZ_Int64_signed, bv64_repr, h32]
    rw [h1, h2]
    congr 1
    try (rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega)
  · apply bv64_inj.1
    rw [em, bv64_repr, bv64_repr]
    simp only [intOfZ_sub, intOfZ_mul, ZArith.BinInt.Z.quot, intOfZ_zOfInt, intOfZ_Int64_signed,
      bv64_repr, h32]
    rw [h1, h2]
    congr 1
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega

/-! ## `refine_trivial` -/

/-- `refine_trivial`'s `return`. -/
abbrev calleeRet : statement :=
  .Ssequence .Sskip (.Sreturn (some (.Ebinop .Oadd
    (.Ebinop .Omul (.Ecast (tv dense.id.hint) tlong) (ci 32768 tint) tlong)
    (.Etempvar dense.id.longcode tlong) tlong)))

/-- `trivialG D` followed by `tail`, as C's `gptr = …; for (…) …; tail` parses. -/
abbrev trivialThenG (D : Dialect) (tA tB : Common.AST.ident) (tail : statement) : statement :=
  (.Ssequence
    (Set.sk
      (.Sset dense.id.«gptr»
        (.Ebinop .Oadd
          (.Ecast (Set.pv dense.id.«g») (tptr tulong))
          (.Ebinop .Omul D.mE (.Ecast (ix dense.id.«lab» (tv dense.id.«split1»)) tulong) tulong)
          (tptr tulong))))
    (.Ssequence (.Ssequence (Set.sk (.Sset dense.id.«cell1» (ci 0 tint))) (cellLoopTG D tA tB))
      tail))

theorem wp_trivialThenG {D : Dialect} (hD : D.Sem) {tA tB : Common.AST.ident} (hsA : Scratch tA)
    (hsB : Scratch tB) (hAB : tA ≠ tB) (f : function) (tail : statement) {n : Nat} {Q : Post}
    {le : temp_env} {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {split1 : Nat}
    (hMok : D.okM L.M) (hok : Ok n L) (hm : Mem m L ctx st aw) (ht : Tmp le L st)
    (hi : StInv n L st) (hnc : st.numcells < n)
    (hs1 : PTree.get dense.id.split1 le = some (.Vint (ir split1))) (hsp : split1 < n)
    (hQ : ∀ le' m', Done le' m' L ctx (refineTrivial ctx L.level split1 st) →
      Unch m m' L.writesT → Alloc.KeepA m m' → Wp xi ge f tail Q empty_env le' m') :
    Wp xi ge f (trivialThenG D tA tB tail) Q empty_env le m := by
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
  obtain ⟨hmE, hmT⟩ := hD.mE (e := empty_env) (le := le) (m := m) hMok ht.m
  rw [Exec.evalExpr, e1, Exec.evalExpr, hmE, e3]
  have hMlt := hok.Mlt
  simp only [hmT]
  simp only [typeof, cop, Graph.mul_lr (show L.M < 2147483648 by omega)]
  rw [show ((L.M : Int) * (st.lab[split1]! : Int)) = ((L.M * st.lab[split1]! : Nat) : Int) by
    push_cast; rfl, Graph.add_ptrTo_long]
  wp_step; wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr]
  have hR : Hex.GraphIso.Nauty.refineTrivial ctx L.level split1 st =
      Hex.GraphIso.Nauty.refineTrivialFast.go L.level ctx.g[st.lab[split1]!]! st.ptn n 0 st := by
    rw [refineTrivial_eq_fast]; rfl
  refine wp_cellLoopT hD hsA hsB hAB (st0 := st) (v0 := st.lab[split1]!) hMok hok hv0 hok0
    { mem := ⟨aw, hm⟩
      unch := Unch.refl _ _
      keep := Alloc.KeepA.refl _
      tmp := (ht.set _ (by decide)).set _ (by decide)
      gptr := by rw [temps_gso _ _ (by decide), temps_gss]
      pn := Nat.zero_le _
      fuel := ⟨n, by omega, hR⟩
      agree := fun _ _ _ => rfl
      ok := hok0
      small := hi.ptnSmall
      nc := Nat.le_add_right _ _
      hint := hi.hint
      maxpos := hi.maxpos
      code := hi.code } (by rw [temps_gss]; rfl) ?_
  intro le' m' hP
  obtain ⟨aw', hm'⟩ := hP.mem
  exact hQ le' m' ⟨aw', hm', hP.tmp,
    { ok := hP.ok, ptnSmall := hP.small, ncSmall := by have := hP.nc; omega, hint := hP.hint,
      maxpos := hP.maxpos, code := hP.code }⟩ hP.unch hP.keep

theorem callee_body : dense.body.«naugraph:refine_trivial» =
    trivialThenG D0 (idOf 704) (idOf 703) calleeRet := rfl

/-- The arguments of `refine_trivial`. -/
def trivialArgs {n : Nat} (L : Loc) (st : RefineSt n) (split1 : Nat) : List val :=
  [.Vptr L.bg L.gofs, .Vptr L.bl L.lofs, .Vptr L.bp L.pofs, .Vint (ir L.level),
   .Vptr L.bn L.nofs, .Vptr L.bc L.cofs, .Vptr L.ba L.aofs, .Vptr L.bk L.kofs, .Vint (ir L.M),
   .Vint (ir n), .Vint (ir split1), .Vlong (lr st.longcode), .Vint (ir st.hint),
   .Vint (ir st.maxpos)]

/-- `refine_trivial`'s specification: the pass is `refineTrivial`, and the result packs its
`hint` and `longcode`. -/
def trivialSpec {n : Nat} (L : Loc) (ctx : Ctx n) (st : RefineSt n)
    (aw : Nat → Lib.Integers.int64) (split1 : Nat) : FunSpec where
  pre args m := args = trivialArgs L st split1 ∧ Ok n L ∧ Mem m L ctx st aw ∧ StInv n L st ∧
    st.numcells < n ∧ split1 < n
  post _ m t v m' := t = E0 ∧
    v = .Vlong (lr (((refineTrivial ctx L.level split1 st).hint * 32768 +
      (refineTrivial ctx L.level split1 st).longcode : Nat) : Int)) ∧
    (∃ aw', Mem m' L ctx (refineTrivial ctx L.level split1 st) aw') ∧
    StInv n L (refineTrivial ctx L.level split1 st) ∧ Unch m m' L.writesT ∧ Alloc.KeepA m m'

/-- `refine_trivial`'s temporaries on entry. -/
def trivialEntry {n : Nat} (L : Loc) (st : RefineSt n) (split1 : Nat) : temp_env :=
  PTree.set dense.id.maxpos (.Vint (ir st.maxpos)) (PTree.set dense.id.hint (.Vint (ir st.hint))
    (PTree.set dense.id.longcode (.Vlong (lr st.longcode))
      (PTree.set dense.id.split1 (.Vint (ir split1))
        (PTree.set dense.id.n (.Vint (ir n)) (PTree.set dense.id.m (.Vint (ir L.M))
          (PTree.set dense.id.code (.Vptr L.bk L.kofs) (PTree.set dense.id.active (.Vptr L.ba L.aofs)
            (PTree.set dense.id.count (.Vptr L.bc L.cofs)
              (PTree.set dense.id.numcells (.Vptr L.bn L.nofs)
                (PTree.set dense.id.level (.Vint (ir L.level))
                  (PTree.set dense.id.ptn (.Vptr L.bp L.pofs)
                    (PTree.set dense.id.lab (.Vptr L.bl L.lofs)
                      (PTree.set dense.id.g (.Vptr L.bg L.gofs)
                        (create_undef_temps dense.fn.«naugraph:refine_trivial».fn_temps))))))))))))))

theorem refineTrivial_satisfies {n : Nat} (L : Loc) (ctx : Ctx n)
    (st : RefineSt n) (aw : Nat → Lib.Integers.int64) (split1 : Nat) :
    Satisfies xi ge (.Internal dense.fn.«naugraph:refine_trivial») (trivialSpec L ctx st aw split1) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = trivialEntry L st split1 ∧ m = m₀) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, trivialEntry L st split1, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hok, hm, hi, hnc, hsp⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [dense.fn.«naugraph:refine_trivial».fn_body_eq, callee_body]
    have ht : Tmp (trivialEntry L st split1) L st := by
      constructor <;> rfl
    have hs1 : PTree.get dense.id.split1 (trivialEntry L st split1) = some (.Vint (ir split1)) := rfl
    have hhn := hok.nlt
    refine wp_trivialThenG D0_sem (scratch_of _ (by decide)) (scratch_of _ (by decide)) (by decide)
      _ _ True.intro hok hm ht hi hnc hs1 hsp ?_
    intro le' m' ⟨aw', hm', ht', hi'⟩ hu hk
    have hh := hi'.hint
    wp_step; wp_step
    apply wp_return_some (v := .Vlong (lr (((refineTrivial ctx L.level split1 st).hint * 32768 +
      (refineTrivial ctx L.level split1 st).longcode : Nat) : Int)))
    · simp only [Exec.evalExpr, ht'.hint, ht'.longcode, typeof, cop]
      rw [pack_eq (by omega)]
    · simp only [typeof, dense.fn.«naugraph:refine_trivial».fn_return_eq, cop]
      rfl
    · exact Nextelement.free_empty m'
    · exact ⟨rfl, rfl, ⟨aw', hm'⟩, hi', hu, hk⟩

/-! ## The call in `refine` -/

theorem type_refineTrivial :
    type_of_fundef (.Internal dense.fn.«naugraph:refine_trivial») =
      .Tfunction trivialArgTys tlong cc_default := rfl

/-- `refine`'s pass for a trivial splitting cell is HexGraphIso's `refineTrivial`. -/
theorem wp_trivial : TrivialPass xi := by
  intro n Q le m L ctx st aw split1 hok hm ht hi hc hnc hs1 hsp hQ
  have hnl := hok.nlt
  have hMl := hok.Mlt
  wp_step; wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.refineTrivial Ptrofs.zero) (targs := trivialArgTys)
    (tres := tlong) (cc := cc_default) _ (trivialSpec L ctx st aw split1)
    (refineTrivial_satisfies L ctx st aw split1) ?_ ?_ ?_ ?_ type_refineTrivial
    ⟨rfl, hok, hm, hi, hnc, hsp⟩ ?_
  · rfl
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get dense.id.«naugraph:refine_trivial» (empty_env : env) = none from rfl,
      find_refineTrivial, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, ht.g, ht.lab, ht.ptn, ht.level, ht.numcells,
      ht.count, ht.active, ht.code, ht.m, ht.n, hs1, ht.longcode, ht.hint, ht.maxpos, typeof,
      cop, trivialArgs]
  · simp [Genv.find_funct, funct_refineTrivial]
  rintro t v m' ⟨rfl, rfl, ⟨aw', hm'⟩, hi', hu, hk⟩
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
  refine hQ _ m' ⟨aw', hm', ?_, hi'⟩ hu hk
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
