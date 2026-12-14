import NautyVerified.Proofs.Refine.Trivial
import NautyVerified.Proofs.Refine.DialectT
import NautyVerified.Proofs.Refine.CellsArgs
import NautyVerified.Proofs.Nextelement.Satisfies

/-!
# `refine_trivial`'s entry and exit

`long refine_trivial(struct nv_triv *a)` loads its arguments from the struct into its
temporaries (`trivLoads`, `wp_trivLoads`: the fields `refine` stored, `trivFields`), runs the
pass `trivialG`'s list-walking form (`Refine/TrivialList.lean`), and ends with
`a->hint = hint; return longcode;` (`trivTail`). Its temporaries have no `code` or
`maxpos`, so the pass runs from `TmpB` rather than `Tmp`.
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
open Hex.GraphIso.Nauty (RefineSt)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

local notation "N" => Block.nvCellsArg

/-- `a->f` in `refine_trivial`. -/
abbrev afld (f : Common.AST.ident) (t : type) : expr :=
  .Efield (.Ederef (.Etempvar dense.id.«a» (tptr trivTy)) trivTy) f t

/-- `refine_trivial`'s loads of its arguments, then `rest`. -/
abbrev trivLoads (rest : statement) : statement :=
  .Ssequence (sk (.Sset dense.id.«g» (afld dense.id.«g» (tptr tulong))))
  (.Ssequence (sk (.Sset dense.id.«lab» (afld dense.id.«lab» (tptr tint))))
  (.Ssequence (sk (.Sset dense.id.«ptn» (afld dense.id.«ptn» (tptr tint))))
  (.Ssequence (sk (.Sset dense.id.«numcells» (afld dense.id.«numcells» (tptr tint))))
  (.Ssequence (sk (.Sset dense.id.«count» (afld dense.id.«count» (tptr tint))))
  (.Ssequence (sk (.Sset dense.id.«active» (afld dense.id.«active» (tptr tulong))))
  (.Ssequence (sk (.Sset dense.id.«level» (afld dense.id.«level» tint)))
  (.Ssequence (sk (.Sset dense.id.«m» (afld dense.id.«m» tint)))
  (.Ssequence (sk (.Sset dense.id.«n» (afld dense.id.«n» tint)))
  (.Ssequence (sk (.Sset dense.id.«split1» (afld dense.id.«split1» tint)))
  (.Ssequence (sk (.Sset dense.id.«hint» (afld dense.id.«hint» tint)))
  (.Ssequence (sk (.Sset dense.id.«longcode» (afld dense.id.«longcode» tlong))) rest)))))))))))

/-- `a->hint = hint; return longcode;` -/
abbrev trivTail : statement :=
  .Ssequence (sk (.Sassign (afld dense.id.«hint» tint) (tv dense.id.«hint»)))
    (sk (.Sreturn (some (.Etempvar dense.id.«longcode» tlong))))

/-- `refine_trivial`'s temporaries on entry. -/
def trivEntry : temp_env :=
  PTree.set dense.id.a (.Vptr N Ptrofs.zero)
    (create_undef_temps dense.fn.refine_trivial.fn_temps)

/-- `refine_trivial`'s temporaries after the loads. -/
def trivLoaded {n : Nat} (L : Loc) (st : RefineSt n) (split1 : Nat) : temp_env :=
  PTree.set dense.id.longcode (.Vlong (lr st.longcode))
  (PTree.set dense.id.hint (.Vint (ir st.hint))
  (PTree.set dense.id.split1 (.Vint (ir split1))
  (PTree.set dense.id.n (.Vint (ir n))
  (PTree.set dense.id.m (.Vint (ir L.M))
  (PTree.set dense.id.level (.Vint (ir L.level))
  (PTree.set dense.id.active (.Vptr L.ba L.aofs)
  (PTree.set dense.id.count (.Vptr L.bc L.cofs)
  (PTree.set dense.id.numcells (.Vptr L.bn L.nofs)
  (PTree.set dense.id.ptn (.Vptr L.bp L.pofs)
  (PTree.set dense.id.lab (.Vptr L.bl L.lofs)
  (PTree.set dense.id.g (.Vptr L.bg L.gofs) trivEntry)))))))))))

theorem trivLoaded_tmp {n : Nat} (L : Loc) (st : RefineSt n) (split1 : Nat) :
    TmpB (trivLoaded L st split1) (trivLoaded L st split1) L st := by
  constructor <;> rfl

/-- `a->f`, for `a` pointing at `nv_triv_arg`. -/
theorem eval_afld {le : temp_env} {m : mem} {fld : ident} {t : type} {o : Nat}
    {c : memory_chunk} {v : val}
    (ha : PTree.get dense.id.a le = some (.Vptr N Ptrofs.zero))
    (hl : Exec.lvalOfField ge trivTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full))
    (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m N (zOfInt o) = some v) :
    Exec.evalExpr ge empty_env le m (afld fld t) = some v := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  simp only [afld, Exec.evalExpr, ha, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode trivTy = .By_copy from rfl, typeof, hl, Exec.derefLoc, hmode, Mem.loadv, hu, hv]

/-- One load `x = a->f;`. -/
theorem wp_load1 {f : function} {Q : Post} {le : temp_env} {m : mem} {x fld : ident} {t : type}
    {o : Nat} {c : memory_chunk} {v : val} {rest : statement}
    (ha : PTree.get dense.id.a le = some (.Vptr N Ptrofs.zero))
    (hl : Exec.lvalOfField ge trivTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full))
    (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m N (zOfInt o) = some v)
    (hQ : Wp xi ge f rest Q empty_env (PTree.set x v le) m) :
    Wp xi ge f (.Ssequence (sk (.Sset x (afld fld t))) rest) Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_afld ha hl ho hmode hv]
  simp only [seqPost, Post.after, E0_append]
  exact hQ

/-- The twelve loads: the temporaries then hold the fields `refine` stored. -/
theorem wp_trivLoads {f : function} {Q : Post} {m : mem} {rest : statement} {n : Nat} {L : Loc}
    {st : RefineSt n} {split1 : Nat} (hf : FieldsAt m (trivFields L st split1))
    (hQ : Wp xi ge f rest Q empty_env (trivLoaded L st split1) m) :
    Wp xi ge f (trivLoads rest) Q empty_env trivEntry m := by
  have g : ∀ o c v, (o, c, v) ∈ trivFields L st split1 → Mem.load c m N (zOfInt o) = some v :=
    fun o c v h => hf _ h
  refine wp_load1 rfl fieldT_g (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_lab (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_ptn (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_numcells (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_count (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_active (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_level (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_m (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_n (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_split1 (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_hint (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1 rfl fieldT_longcode (by decide) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  exact hQ

/-- `a->hint = hint;`: the store into `nv_triv_arg`, at offset 72. -/
theorem wp_storeHint {f : function} {Q : Post} {le : temp_env} {m : mem} {h : Nat}
    (ha : PTree.get dense.id.a le = some (.Vptr N Ptrofs.zero))
    (hh : PTree.get dense.id.hint le = some (.Vint (ir h))) (hc : CellsOk m)
    (hQ : ∀ m', Mem.store .Mint32 m N (zOfInt 72) (.Vint (ir h)) = some m' →
      Q.normal E0 empty_env le m') :
    Wp xi ge f (sk (.Sassign (afld dense.id.«hint» tint) (tv dense.id.«hint»))) Q empty_env le m := by
  have hacc : Mem.valid_access m .Mint32 N (zOfInt 72) .Writable :=
    hc.access (i := 9) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨m', hst⟩ := Mem.valid_access_store m .Mint32 N _ (.Vint (ir h)) hacc
  wp_step; wp_step
  apply wp_assign_eval
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt 72)) = zOfInt 72 := by decide
  simp only [afld, Exec.evalLvalue, Exec.evalExpr, ha, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  simp only [typeof, fieldT_hint, hh, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode,
    Mem.storev, hu, hst]
  exact hQ m' hst

/-! ## The struct at any block and offset -/

kernel_rfl fieldT_gAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«g» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), .Full)
kernel_rfl fieldT_labAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«lab» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 8)), .Full)
kernel_rfl fieldT_ptnAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«ptn» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 16)), .Full)
kernel_rfl fieldT_numcellsAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«numcells» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 24)), .Full)
kernel_rfl fieldT_countAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«count» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 32)), .Full)
kernel_rfl fieldT_activeAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«active» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 40)), .Full)
kernel_rfl fieldT_bucketAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«bucket» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 48)), .Full)
kernel_rfl fieldT_levelAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«level» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 56)), .Full)
kernel_rfl fieldT_mAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«m» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 60)), .Full)
kernel_rfl fieldT_nAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«n» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 64)), .Full)
kernel_rfl fieldT_split1At : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«split1» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 68)), .Full)
kernel_rfl fieldT_hintAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«hint» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 72)), .Full)
kernel_rfl fieldT_longcodeAt : ∀ b o, Exec.lvalOfField ge trivTy dense.id.«longcode» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 80)), .Full)

/-- `refine_trivial`'s temporaries on entry, its struct at `(b, o)`
(`trivEntry` is `trivEntryAt Block.nvCellsArg Ptrofs.zero`). -/
def trivEntryAt (b : block) (o : ptrofs) : temp_env :=
  PTree.set dense.id.a (.Vptr b o) (create_undef_temps dense.fn.refine_trivial.fn_temps)

theorem trivEntry_eq : trivEntry = trivEntryAt N Ptrofs.zero := rfl

/-- `refine_trivial`'s temporaries after the loads, its struct at `(b, o)`. -/
def trivLoadedAt (b : block) (o : ptrofs) {n : Nat} (L : Loc) (st : RefineSt n) (split1 : Nat) :
    temp_env :=
  PTree.set dense.id.longcode (.Vlong (lr st.longcode))
  (PTree.set dense.id.hint (.Vint (ir st.hint))
  (PTree.set dense.id.split1 (.Vint (ir split1))
  (PTree.set dense.id.n (.Vint (ir n))
  (PTree.set dense.id.m (.Vint (ir L.M))
  (PTree.set dense.id.level (.Vint (ir L.level))
  (PTree.set dense.id.active (.Vptr L.ba L.aofs)
  (PTree.set dense.id.count (.Vptr L.bc L.cofs)
  (PTree.set dense.id.numcells (.Vptr L.bn L.nofs)
  (PTree.set dense.id.ptn (.Vptr L.bp L.pofs)
  (PTree.set dense.id.lab (.Vptr L.bl L.lofs)
  (PTree.set dense.id.g (.Vptr L.bg L.gofs) (trivEntryAt b o))))))))))))

theorem trivLoaded_eq {n : Nat} (L : Loc) (st : RefineSt n) (split1 : Nat) :
    trivLoaded L st split1 = trivLoadedAt N Ptrofs.zero L st split1 := rfl

theorem trivLoadedAt_tmp (b : block) (o : ptrofs) {n : Nat} (L : Loc) (st : RefineSt n) (split1 : Nat) :
    TmpB (trivLoadedAt b o L st split1) (trivLoadedAt b o L st split1) L st := by
  constructor <;> rfl

/-- `a->f`, for `a` pointing at a struct at `(b, o)`. -/
theorem eval_afldAt {le : temp_env} {m : mem} {fld : ident} {t : type} {b : block} {o : ptrofs}
    {k : Nat} {c : memory_chunk} {v : val}
    (ha : PTree.get dense.id.a le = some (.Vptr b o))
    (hl : Exec.lvalOfField ge trivTy fld (.Vptr b o) =
      some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat k)), .Full))
    (hk : intOfZ (Ptrofs.unsigned o) + k < 2 ^ 64) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m b (zOfInt (intOfZ (Ptrofs.unsigned o) + k)) = some v) :
    Exec.evalExpr ge empty_env le m (afld fld t) = some v := by
  simp only [afld, Exec.evalExpr, ha, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode trivTy = .By_copy from rfl, typeof, hl, Exec.derefLoc,
    hmode, Mem.loadv, unsigned_addK hk, hv]

theorem wp_load1At {f : function} {Q : Post} {le : temp_env} {m : mem} {x fld : ident} {t : type}
    {b : block} {o : ptrofs} {k : Nat} {c : memory_chunk} {v : val} {rest : statement}
    (ha : PTree.get dense.id.a le = some (.Vptr b o))
    (hl : Exec.lvalOfField ge trivTy fld (.Vptr b o) =
      some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat k)), .Full))
    (hk : intOfZ (Ptrofs.unsigned o) + k < 2 ^ 64) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m b (zOfInt (intOfZ (Ptrofs.unsigned o) + k)) = some v)
    (hQ : Wp xi ge f rest Q empty_env (PTree.set x v le) m) :
    Wp xi ge f (.Ssequence (sk (.Sset x (afld fld t))) rest) Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_afldAt ha hl hk hmode hv]
  simp only [seqPost, Post.after, E0_append]
  exact hQ

/-- `wp_trivLoads` for the struct at `(b, o)`, whose 88 bytes do not wrap. -/
theorem wp_trivLoadsAt {f : function} {Q : Post} {m : mem} {rest : statement} {n : Nat} {L : Loc}
    {st : RefineSt n} {split1 : Nat} {b : block} {o : ptrofs}
    (hfit : intOfZ (Ptrofs.unsigned o) + 88 < 2 ^ 64) (hf : FieldsAtB b o m (trivFields L st split1))
    (hQ : Wp xi ge f rest Q empty_env (trivLoadedAt b o L st split1) m) :
    Wp xi ge f (trivLoads rest) Q empty_env (trivEntryAt b o) m := by
  have g : ∀ k c v, (k, c, v) ∈ trivFields L st split1 →
      Mem.load c m b (zOfInt (intOfZ (Ptrofs.unsigned o) + k)) = some v :=
    fun k c v h => hf _ h
  refine wp_load1At rfl (fieldT_gAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_labAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_ptnAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_numcellsAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_countAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_activeAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_levelAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_mAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_nAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_split1At _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_hintAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  refine wp_load1At rfl (fieldT_longcodeAt _ _) (by omega) rfl (g _ _ _ (by simp [trivFields, Alloc.Mptr_eq] <;> rfl)) ?_
  exact hQ

/-- `a->hint = hint;` for the struct at `(b, o)`: the store at offset 72. -/
theorem wp_storeHintAt {f : function} {Q : Post} {le : temp_env} {m : mem} {h : Nat} {b : block}
    {o : ptrofs} (hfit : intOfZ (Ptrofs.unsigned o) + 88 < 2 ^ 64)
    (ha : PTree.get dense.id.a le = some (.Vptr b o))
    (hh : PTree.get dense.id.hint le = some (.Vint (ir h))) (hc : StructOk b o 11 m)
    (hQ : ∀ m', Mem.store .Mint32 m b (zOfInt (intOfZ (Ptrofs.unsigned o) + 72)) (.Vint (ir h)) = some m' →
      Q.normal E0 empty_env le m') :
    Wp xi ge f (sk (.Sassign (afld dense.id.«hint» tint) (tv dense.id.«hint»))) Q empty_env le m := by
  have hacc : Mem.valid_access m .Mint32 b (zOfInt (intOfZ (Ptrofs.unsigned o) + (72 : Nat))) .Writable :=
    hc.access (i := 9) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨m', hst⟩ := Mem.valid_access_store m .Mint32 b _ (.Vint (ir h)) hacc
  wp_step; wp_step
  apply wp_assign_eval
  simp only [afld, Exec.evalLvalue, Exec.evalExpr, ha, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  simp only [typeof, fieldT_hintAt, hh, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode,
    Mem.storev, unsigned_addK (o := o) (k := 72) (by omega), hst]
  exact hQ m' hst

end NautyVerified.Proofs.Refine
