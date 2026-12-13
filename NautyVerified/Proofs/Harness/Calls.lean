import NautyVerified.Proofs.Harness.Options
import NautyVerified.Proofs.Alloc.Zero

/-!
# The harness's calls

`wp_rd`: `t = nv_read()` returning any chosen `long`, reading any values that spell it. `wp_wr`: `nv_write(e)`
for an `int` or `long` expression. `wp_za`: `t = nauty_zalloc(e)`, giving a
fresh zero-filled block. All in `main`'s environment `e`, which holds only the
local `stats`.
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search (Writes)
open NautyVerified.Proofs.Alloc (Fresh zallocSpec zalloc_satisfies zb)

/-- Two identifiers differ: by evaluation, or by a hypothesis either way round. -/
macro "id_ne" : tactic => `(tactic| first | decide | assumption | (apply Ne.symm; assumption))

/-- `nv_read` and `nv_write` in a program's global environment: their blocks,
their functions, and the functions' specifications. -/
structure IOEnv (ge : genv) where
  nvRead : block
  nvWrite : block
  fRead : function
  fWrite : function
  find_nvRead : Genv.find_symbol ge.genv_genv dense.id.nv_read = some nvRead
  find_nvWrite : Genv.find_symbol ge.genv_genv dense.id.nv_write = some nvWrite
  funct_nvRead : Genv.find_funct_ptr ge.genv_genv nvRead = some (.Internal fRead)
  funct_nvWrite : Genv.find_funct_ptr ge.genv_genv nvWrite = some (.Internal fWrite)
  ty_read : type_of_fundef (.Internal fRead) = .Tfunction [] tlong cc_default
  ty_write : type_of_fundef (.Internal fWrite) = .Tfunction [tlong] .Tvoid cc_default
  sat_read : ∀ x w, IO.Seg (intOfZ (Lib.Integers.Int64.signed x)) w →
    Satisfies Statement.xi ge (.Internal fRead) (readSpec x w)
  sat_write : ∀ x, Satisfies Statement.xi ge (.Internal fWrite) (writeSpec x)

theorem read_body : dense.fn.nv_read.fn_body = IO.readBody dense.id.nv_getc dense.id.nv_fail := by
  rw [dense.fn.nv_read.fn_body_eq]; with_unfolding_all rfl

theorem write_body : dense.fn.nv_write.fn_body = IO.writeBody dense.id.nv_putc := by
  rw [dense.fn.nv_write.fn_body_eq]; with_unfolding_all rfl

theorem write_disjoint :
    CompCert4Lean.Lib.Coqlib.list_disjoint [IO.W.x] (var_names dense.fn.nv_write.fn_temps) := by
  intro a b ha hb; simp only [List.mem_singleton] at ha; subst ha; revert b hb; decide +kernel

/-- The dense program's `nv_read` and `nv_write`. -/
def ioDense : IOEnv ge where
  nvRead := Block.nvRead
  nvWrite := Block.nvWrite
  fRead := dense.fn.nv_read
  fWrite := dense.fn.nv_write
  find_nvRead := find_nvRead
  find_nvWrite := find_nvWrite
  funct_nvRead := funct_nvRead
  funct_nvWrite := funct_nvWrite
  ty_read := rfl
  ty_write := rfl
  sat_read := read_satisfiesB shimDense read_body rfl rfl rfl
    (fun eq => absurd (congrArg (fun g : function => g.fn_params.map Prod.fst) eq) (by decide +kernel))
    (Logic.unrecorded_of_params (by decide +kernel))
  sat_write := write_satisfiesB shimDense write_body rfl rfl write_disjoint
    (fun eq => absurd (congrArg (fun g : function => g.fn_params.map Prod.fst) eq) (by decide +kernel))
    (Logic.unrecorded_of_params (by decide +kernel))

/-- `nv_read()` in an environment without a local of that name, in any program. -/
theorem wp_rdG {ge : genv} (io : IOEnv ge) {f : function} {Q : Post} {e : env} {le : temp_env}
    {m : mem} (t : ident) (x : Lib.Integers.int64) (w : List Int)
    (hw : IO.Seg (intOfZ (Lib.Integers.Int64.signed x)) w)
    (he : PTree.get dense.id.nv_read e = none)
    (hQ : Q.normal (rdTr w) e (PTree.set t (.Vlong x) le) m) :
    Wp Statement.xi ge f (rd t) Q e le m := by
  refine wp_call (vf := .Vptr io.nvRead Ptrofs.zero) (targs := []) (tres := tlong)
    (cc := cc_default) _ (readSpec x w) (io.sat_read x w hw) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, io.find_nvRead, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    rfl (by simp [Genv.find_funct, io.funct_nvRead]) io.ty_read rfl ?_
  rintro t' v m' ⟨rfl, rfl, rfl⟩
  exact hQ

/-- `nv_read()` in an environment without a local of that name. -/
theorem wp_rd {Q : Post} {e : env} {le : temp_env} {m : mem} (t : ident) (x : Lib.Integers.int64)
    (w : List Int) (hw : IO.Seg (intOfZ (Lib.Integers.Int64.signed x)) w)
    (he : PTree.get dense.id.nv_read e = none)
    (hQ : Q.normal (rdTr w) e (PTree.set t (.Vlong x) le) m) :
    Wp Statement.xi ge dense.fn.main (rd t) Q e le m :=
  wp_rdG ioDense t x w hw he hQ

/-- `nv_write(a)` for a `long` value, in any program. -/
theorem wp_wrG {ge : genv} (io : IOEnv ge) {f : function} {Q : Post} {e : env} {le : temp_env}
    {m : mem} {a : expr} {x : Lib.Integers.int64}
    (he : PTree.get dense.id.nv_write e = none)
    (ha : Exec.evalExprlist ge e le m [a] [tlong] = some [.Vlong x])
    (hQ : ∀ t, Writes t [intOfZ (Lib.Integers.Int64.signed x)] → Q.normal t e le m) :
    Wp Statement.xi ge f (wr a) Q e le m := by
  refine wp_call (vf := .Vptr io.nvWrite Ptrofs.zero) (targs := [tlong]) (tres := .Tvoid)
    (cc := cc_default) _ (writeSpec x) (io.sat_write x) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, io.find_nvWrite, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, io.funct_nvWrite]) io.ty_write rfl ?_
  rintro t' v m' ⟨hw, rfl⟩
  exact hQ t' hw

/-- `nv_write(a)` for a `long` value. -/
theorem wp_wr {Q : Post} {e : env} {le : temp_env} {m : mem} {a : expr} {x : Lib.Integers.int64}
    (he : PTree.get dense.id.nv_write e = none)
    (ha : Exec.evalExprlist ge e le m [a] [tlong] = some [.Vlong x])
    (hQ : ∀ t, Writes t [intOfZ (Lib.Integers.Int64.signed x)] → Q.normal t e le m) :
    Wp Statement.xi ge dense.fn.main (wr a) Q e le m :=
  wp_wrG ioDense he ha hQ

/-- `t = nauty_zalloc(a)`, in any program with a `NautyEnv`. -/
theorem wp_zaG {ge : genv} [E : NautyEnv ge] {f : function} {Q : Post} {e : env} {le : temp_env}
    {m : mem} {a : expr} (t : ident) {sz : Nat}
    (he : PTree.get dense.id.nauty_zalloc e = none)
    (ha : Exec.evalExprlist ge e le m [a] [tulong] = some [.Vlong (lr sz)]) (hsz : sz < 2 ^ 62)
    (hQ : ∀ b m', Fresh m m' b sz →
      Mem.loadbytes m' b (zOfInt 0) (zOfInt sz) = some (List.replicate sz zb) →
      Q.normal E0 e (PTree.set t (.Vptr b Ptrofs.zero) le) m') :
    Wp Statement.xi ge f (za t a) Q e le m := by
  refine wp_call (vf := .Vptr E.zalloc Ptrofs.zero) (targs := [tulong]) (tres := tptr .Tvoid)
    (cc := cc_default) _ (zallocSpec sz) (zalloc_satisfies sz) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, E.find_zalloc, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, E.funct_zalloc]) rfl ⟨rfl, hsz⟩ ?_
  rintro t' v m' ⟨rfl, b, rfl, hfr, hz⟩
  exact hQ b m' hfr hz

/-- `t = nauty_zalloc(a)`. -/
theorem wp_za {Q : Post} {e : env} {le : temp_env} {m : mem} {a : expr} (t : ident) {sz : Nat}
    (he : PTree.get dense.id.nauty_zalloc e = none)
    (ha : Exec.evalExprlist ge e le m [a] [tulong] = some [.Vlong (lr sz)]) (hsz : sz < 2 ^ 62)
    (hQ : ∀ b m', Fresh m m' b sz →
      Mem.loadbytes m' b (zOfInt 0) (zOfInt sz) = some (List.replicate sz zb) →
      Q.normal E0 e (PTree.set t (.Vptr b Ptrofs.zero) le) m') :
    Wp Statement.xi ge dense.fn.main (za t a) Q e le m :=
  wp_zaG t he ha hsz hQ

/-- `Logic.wp_store`, also reporting that every valid block stays valid. -/
theorem wp_storeV {ge : genv} {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {bo : block}
    {ofs : ptrofs} {o : Array Nat} {n : Nat}
    (harr : ArrayAt m .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) (ints o) n)
    (hn : n < 2147483648) (p : ident) (hp : PTree.get p le = some (.Vptr bo ofs))
    (a : expr) (c : Nat) (hc : c < n)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (x : Int) (hrhs : Exec.evalExpr ge e le m rhs = some (.Vint (ir x)))
    (hrty : typeof rhs = tint)
    (hQ : ∀ m', ArrayAt m' .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) (upd (ints o) c (.Vint (ir x))) n →
      Unch m m' (· = bo) → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Q.normal E0 e le m') :
    Wp Statement.xi ge f (.Sassign (.Ederef (.Ebinop .Oadd (.Etempvar p (tptr tint)) a (tptr tint)) tint) rhs)
      Q e le m := by
  have haddr : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof ge.genv_cenv tint)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint32 (intOfZ (Ptrofs.unsigned ofs)) c := by
    apply addr_elem ofs _ .Mint32 rfl rfl (by omega)
    have hf := harr.fits
    have h4 : csize .Mint32 = 4 := rfl
    rw [h4] at hf ⊢
    omega
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint (ir x)) rfl
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hrhs, hrty]
  simp only [typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode]
  show match Mem.store .Mint32 m bo (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 e le m' | none => False
  rw [haddr, hst]
  exact hQ m' harr' (Unch.store hst rfl) fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ hz

end NautyVerified.Proofs.Harness
