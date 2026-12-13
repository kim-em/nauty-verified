import NautyVerified.Proofs.IO.Block
import NautyVerified.Program.IOBlocks
import NautyVerified.Logic.Wp
import NautyVerified.Proofs.IO.WriteLink

/-!
# The sparse harness's calls of `nv_io.c`

`IOFacts`: the two input functions of `nv_io.c` in the sparse program meet
their block contracts (the output ones are proved, `Proofs/IO/WriteLink.lean`) (`Proofs/IO/Block.lean`), for the sparse program's buffers
`nv_inbuf` (`ibS`) and `nv_outbuf` (`obS`). The proof of `main` takes these
as a hypothesis; the proofs of `nv_io.c` discharge it.

`wp_readS`, `wp_readIntsS`, `wp_putS`, `wp_putIntsS`, `wp_flushS`: a call of
each in an environment without a local of its name, in any function of the
sparse program.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.IO (readSpecB readIntsSpecB putSpecB putIntsSpecB flushSpecB)
open NautyVerified.Statement (InState)

/-- The sparse program's `nv_inbuf`. -/
abbrev ibS : ident := sparse.id.nv_inbuf
/-- The sparse program's `nv_outbuf`. -/
abbrev obS : ident := sparse.id.nv_outbuf

/-- The functions of `nv_io.c` in the sparse program meet their contracts. -/
structure IOFacts : Prop where
  read : ∀ (σ : InState) pos len rem x rem', Satisfies Statement.xi sparseGe
    (.Internal sparse.fn.nv_read) (readSpecB ibS σ pos len rem x rem')
  readInts : ∀ (σ : InState) pos len rem xs rem' b ofs, Satisfies Statement.xi sparseGe
    (.Internal sparse.fn.nv_read_ints) (readIntsSpecB ibS σ pos len rem xs rem' b ofs)

/-- The output functions, from `Proofs/IO/WriteLink.lean`. -/
theorem IOFacts.put (_ : IOFacts) (P : List Nat) (x : Int) :
    Satisfies Statement.xi sparseGe (.Internal sparse.fn.nv_put) (putSpecB obS P x) :=
  IO.sparse_put_satisfies P x
theorem IOFacts.putInts (_ : IOFacts) (P : List Nat) (b : block) (ofs : ptrofs) (xs : List Int) :
    Satisfies Statement.xi sparseGe (.Internal sparse.fn.nv_put_ints) (putIntsSpecB obS P b ofs xs) :=
  IO.sparse_put_ints_satisfies P b ofs xs
theorem IOFacts.flush (_ : IOFacts) (P : List Nat) :
    Satisfies Statement.xi sparseGe (.Internal sparse.fn.nv_flush) (flushSpecB obS P) :=
  IO.sparse_flush_satisfies P

theorem ty_read : type_of_fundef (.Internal sparse.fn.nv_read : fundef) = tfun [tlong] tlong := rfl
theorem ty_readInts : type_of_fundef (.Internal sparse.fn.nv_read_ints : fundef) =
    tfun [tlong, tptr tint, tlong] tlong := rfl
theorem ty_put : type_of_fundef (.Internal sparse.fn.nv_put : fundef) = tfun [tint, tlong] tint := rfl
theorem ty_putInts : type_of_fundef (.Internal sparse.fn.nv_put_ints : fundef) =
    tfun [tint, tptr tint, tlong] tint := rfl
theorem ty_flush : type_of_fundef (.Internal sparse.fn.nv_flush : fundef) = tfun [tint] .Tvoid := rfl

variable {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}

/-- `t = nv_read(al)`. -/
theorem wp_readS (io : IOFacts) (t : ident) {al : List expr} {vargs : List val} {σ : InState}
    {pos len : Nat} {rem : List Nat} {x : Int} {rem' : List Nat}
    (he : PTree.get sparse.id.nv_read e = none)
    (ha : Exec.evalExprlist sparseGe e le m al [tlong] = some vargs)
    (hpre : (readSpecB ibS σ pos len rem x rem').pre vargs m)
    (hQ : ∀ t' v m', (readSpecB ibS σ pos len rem x rem').post vargs m t' v m' →
      Q.normal t' e (PTree.set t v le) m') :
    Wp Statement.xi sparseGe f
      (.Scall (some t) (.Evar sparse.id.nv_read (tfun [tlong] tlong)) al) Q e le m :=
  wp_call (vf := .Vptr SparseIOBlock.nvRead Ptrofs.zero) _ _ (io.read σ pos len rem x rem') rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, SparseIOBlock.find_nvRead, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, SparseIOBlock.funct_nvRead]) ty_read hpre hQ

/-- `t = nv_read_ints(al)`. -/
theorem wp_readIntsS (io : IOFacts) (t : ident) {al : List expr} {vargs : List val} {σ : InState}
    {pos len : Nat} {rem : List Nat} {xs : List Int} {rem' : List Nat} {b : block} {ofs : ptrofs}
    (he : PTree.get sparse.id.nv_read_ints e = none)
    (ha : Exec.evalExprlist sparseGe e le m al [tlong, tptr tint, tlong] = some vargs)
    (hpre : (readIntsSpecB ibS σ pos len rem xs rem' b ofs).pre vargs m)
    (hQ : ∀ t' v m', (readIntsSpecB ibS σ pos len rem xs rem' b ofs).post vargs m t' v m' →
      Q.normal t' e (PTree.set t v le) m') :
    Wp Statement.xi sparseGe f
      (.Scall (some t) (.Evar sparse.id.nv_read_ints (tfun [tlong, tptr tint, tlong] tlong)) al)
      Q e le m :=
  wp_call (vf := .Vptr SparseIOBlock.nvReadInts Ptrofs.zero) _ _
    (io.readInts σ pos len rem xs rem' b ofs) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, SparseIOBlock.find_nvReadInts, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, SparseIOBlock.funct_nvReadInts]) ty_readInts hpre hQ

/-- `t = nv_put(al)`. -/
theorem wp_putS (io : IOFacts) (t : ident) {al : List expr} {vargs : List val} {P : List Nat}
    {x : Int}
    (he : PTree.get sparse.id.nv_put e = none)
    (ha : Exec.evalExprlist sparseGe e le m al [tint, tlong] = some vargs)
    (hpre : (putSpecB obS P x).pre vargs m)
    (hQ : ∀ t' v m', (putSpecB obS P x).post vargs m t' v m' → Q.normal t' e (PTree.set t v le) m') :
    Wp Statement.xi sparseGe f
      (.Scall (some t) (.Evar sparse.id.nv_put (tfun [tint, tlong] tint)) al) Q e le m :=
  wp_call (vf := .Vptr SparseIOBlock.nvPut Ptrofs.zero) _ _ (io.put P x) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, SparseIOBlock.find_nvPut, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, SparseIOBlock.funct_nvPut]) ty_put hpre hQ

/-- `t = nv_put_ints(al)`. -/
theorem wp_putIntsS (io : IOFacts) (t : ident) {al : List expr} {vargs : List val} {P : List Nat}
    {b : block} {ofs : ptrofs} {xs : List Int}
    (he : PTree.get sparse.id.nv_put_ints e = none)
    (ha : Exec.evalExprlist sparseGe e le m al [tint, tptr tint, tlong] = some vargs)
    (hpre : (putIntsSpecB obS P b ofs xs).pre vargs m)
    (hQ : ∀ t' v m', (putIntsSpecB obS P b ofs xs).post vargs m t' v m' →
      Q.normal t' e (PTree.set t v le) m') :
    Wp Statement.xi sparseGe f
      (.Scall (some t) (.Evar sparse.id.nv_put_ints (tfun [tint, tptr tint, tlong] tint)) al)
      Q e le m :=
  wp_call (vf := .Vptr SparseIOBlock.nvPutInts Ptrofs.zero) _ _ (io.putInts P b ofs xs) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, SparseIOBlock.find_nvPutInts, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, SparseIOBlock.funct_nvPutInts]) ty_putInts hpre hQ

/-- `nv_flush(al)`. -/
theorem wp_flushS (io : IOFacts) {al : List expr} {vargs : List val} {P : List Nat}
    (he : PTree.get sparse.id.nv_flush e = none)
    (ha : Exec.evalExprlist sparseGe e le m al [tint] = some vargs)
    (hpre : (flushSpecB obS P).pre vargs m)
    (hQ : ∀ t' v m', (flushSpecB obS P).post vargs m t' v m' → Q.normal t' e le m') :
    Wp Statement.xi sparseGe f
      (.Scall none (.Evar sparse.id.nv_flush (tfun [tint] .Tvoid)) al) Q e le m :=
  wp_call (vf := .Vptr SparseIOBlock.nvFlush Ptrofs.zero) _ _ (io.flush P) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, SparseIOBlock.find_nvFlush, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, SparseIOBlock.funct_nvFlush]) ty_flush hpre hQ

end NautyVerified.Proofs.SparseHarness
