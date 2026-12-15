import NautyVerified.Proofs.IO.Block
import NautyVerified.Proofs.IO.Pis
import NautyVerified.Program.IOBlocks
import NautyVerified.Logic.Wp
import NautyVerified.Proofs.IO.WriteLink
import NautyVerified.Proofs.IO.ReadLink
import NautyVerified.Proofs.SparseHarness.PutNil
import NautyVerified.Proofs.Set.Syntax

/-!
# The sparse harness's calls of `nv_io.c`

`IOFacts`: the functions of `nv_io.c` in the sparse program meet their
block contracts (`Proofs/IO/Block.lean`) for the sparse program's buffers
`nv_inbuf` (`ibS`) and `nv_outbuf` (`obS`). `ioFacts` proves this, from
`Proofs/IO/ReadLink.lean`, `Proofs/IO/WriteLink.lean` and `PutNil.lean`.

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
/-- The sparse program's `nv_pis`. -/
abbrev pisS : Common.Values.block := SparseIOBlock.nvPis

/-- The functions of `nv_io.c` in the sparse program meet their contracts. -/
structure IOFacts : Prop where
  read : ∀ (σ : InState) pos len rem x rem', Satisfies Statement.xi sparseGe
    (.Internal sparse.fn.nv_read) (readSpecB ibS σ pos len rem x rem')
  readInts : ∀ (σ : InState) pos len rem xs rem' b ofs, Satisfies Statement.xi sparseGe
    (.Internal sparse.fn.nv_read_ints) (readIntsSpecB ibS σ pos len rem xs rem' b ofs)
  /-- `nv_put_ints` with no entries, at any pointer (`canong.e` is `NULL` when
  the canonical graph has no edges). -/
  putIntsNil : ∀ P p, Satisfies Statement.xi sparseGe
    (.Internal sparse.fn.nv_put_ints) (IO.putIntsNilSpecB obS P p)

/-- The facts, from `Proofs/IO/ReadLink.lean` and `PutNil.lean`. -/
theorem ioFacts : IOFacts where
  read := IO.sparse_read_satisfies
  readInts := IO.sparse_readInts_satisfies
  putIntsNil := IO.sparse_put_ints_nil_satisfies

/-- The output functions, from `Proofs/IO/WriteLink.lean`. -/
theorem IOFacts.put (_ : IOFacts) (P : List Nat) (x : Int) :
    Satisfies Statement.xi sparseGe (.Internal sparse.fn.nv_put) (putSpecB obS P x) :=
  IO.sparse_put_satisfies P x
theorem IOFacts.putInts (_ : IOFacts) (P : List Nat) (b : block) (ofs : ptrofs) (xs : List Int) :
    Satisfies Statement.xi sparseGe (.Internal sparse.fn.nv_put_ints) (putIntsSpecB obS pisS P b ofs xs) :=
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
    (hpre : (putIntsSpecB obS pisS P b ofs xs).pre vargs m)
    (hQ : ∀ t' v m', (putIntsSpecB obS pisS P b ofs xs).post vargs m t' v m' →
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

/-! ## The calls as `sparse_main` makes them -/

open NautyVerified.Proofs.IO (Cursor ConsumesL Consumes packSt lo32 SysIn inRunS Appends putMax)
open NautyVerified.Proofs.Set (sk)

/-- `tmp = nv_read_ints(st, p, c); st = tmp;`. -/
theorem wp_readIntsSt (io : IOFacts) (tmp st : ident) {p c : expr} {σ : InState}
    {pos len lo : Nat} {rem : List Nat} {xs : List Int} {rem' : List Nat} {b : block} {ofs : ptrofs}
    {vals : Nat → val}
    (he : PTree.get sparse.id.nv_read_ints e = none)
    (ha : Exec.evalExprlist sparseGe e le m [.Etempvar st tlong, p, c] [tlong, tptr tint, tlong] =
      some [.Vlong (packSt pos len lo), .Vptr b ofs, .Vlong (lr xs.length)])
    (hlo : lo < 2 ^ 32) (hcur : Cursor ibS σ pos len rem) (hcons : ConsumesL xs rem rem')
    (hlen : xs.length < 2 ^ 62)
    (harr : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) vals xs.length)
    (hQ : ∀ t σ' pos' len' m', inRunS σ t = some σ' → SysIn ibS t → Cursor ibS σ' pos' len' rem' →
      ArrayAt m' .Mint32 b (intOfZ (Ptrofs.unsigned ofs))
        (fun i => .Vint (ir (lo32 xs[i]! : Int))) xs.length →
      Unch m m' (· = b) → (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) →
      (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p) →
      Q.normal t e (PTree.set st (.Vlong (packSt pos' len' 0))
        (PTree.set tmp (.Vlong (packSt pos' len' 0)) le)) m') :
    Wp Statement.xi sparseGe f
      (.Ssequence
        (sk (.Scall (some tmp) (.Evar sparse.id.nv_read_ints (tfun [tlong, tptr tint, tlong] tlong))
          [.Etempvar st tlong, p, c]))
        (.Sset st (.Etempvar tmp tlong))) Q e le m := by
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_readIntsS io tmp (σ := σ) (pos := pos) (len := len) (rem := rem) (xs := xs) (rem' := rem')
    (b := b) (ofs := ofs) he ha ⟨⟨lo, hlo, rfl⟩, hcur, hcons, hlen, vals, harr⟩ ?_
  rintro t' v m' ⟨σ', pos', len', hrun, hok, hin, hcur', rfl, harr', hu, hv, hp⟩
  simp only [seqPost, Post.after]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, append_E0]
  exact hQ t' σ' pos' len' m' hrun ⟨hok, hin⟩ hcur' harr' hu hv hp

/-- `tmp = nv_put(op, x); op = tmp;`. -/
theorem wp_putOp (io : IOFacts) (tmp op : ident) {a : expr} {P : List Nat} {x : Int}
    (he : PTree.get sparse.id.nv_put e = none)
    (ha : Exec.evalExprlist sparseGe e le m [.Etempvar op tint, a] [tint, tlong] =
      some [.Vint (ir P.length), .Vlong (lr x)])
    (hP : P.length ≤ putMax) (hx : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) (hb : ∀ c ∈ P, c < 256)
    (hQ : ∀ t P', P'.length ≤ putMax → Appends obS t P (IO.lineD x) P' →
      Q.normal t e (PTree.set op (.Vint (ir P'.length)) (PTree.set tmp (.Vint (ir P'.length)) le)) m) :
    Wp Statement.xi sparseGe f
      (.Ssequence
        (sk (.Scall (some tmp) (.Evar sparse.id.nv_put (tfun [tint, tlong] tint)) [.Etempvar op tint, a]))
        (.Sset op (.Etempvar tmp tint))) Q e le m := by
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_putS io tmp (P := P) (x := x) he ha ⟨rfl, hP, hx.1, hx.2, hb⟩ ?_
  rintro t' v m' ⟨rfl, P', hP', rfl, hap⟩
  simp only [seqPost, Post.after]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, append_E0]
  exact hQ t' P' hP' hap

/-- `tmp = nv_put_ints(op, p, c); op = tmp;`. -/
theorem wp_putIntsOp (io : IOFacts) (tmp op : ident) {p c : expr} {P : List Nat} {b : block}
    {ofs : ptrofs} {xs : List Int}
    (he : PTree.get sparse.id.nv_put_ints e = none)
    (ha : Exec.evalExprlist sparseGe e le m [.Etempvar op tint, p, c] [tint, tptr tint, tlong] =
      some [.Vint (ir P.length), .Vptr b ofs, .Vlong (lr xs.length)])
    (hP : P.length ≤ putMax) (hlen : xs.length < 2 ^ 31) (hb : ∀ c ∈ P, c < 256)
    (hxs : ∀ x ∈ xs, -2 ^ 31 ≤ x ∧ x < 2 ^ 31)
    (harr : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) (fun i => .Vint (ir xs[i]!)) xs.length)
    (hpis : IO.PisOk m pisS) (hne : b ≠ pisS)
    (hQ : ∀ t P' m', P'.length ≤ putMax → Appends obS t P (xs.flatMap IO.lineD) P' →
      Unch m m' (· = pisS) → (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) →
      (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p) → IO.PisOk m' pisS →
      Q.normal t e (PTree.set op (.Vint (ir P'.length)) (PTree.set tmp (.Vint (ir P'.length)) le)) m') :
    Wp Statement.xi sparseGe f
      (.Ssequence
        (sk (.Scall (some tmp) (.Evar sparse.id.nv_put_ints (tfun [tint, tptr tint, tlong] tint))
          [.Etempvar op tint, p, c]))
        (.Sset op (.Etempvar tmp tint))) Q e le m := by
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_putIntsS io tmp (P := P) (b := b) (ofs := ofs) (xs := xs) he ha
    ⟨rfl, hP, hlen, hb, hxs, harr, hpis, hne⟩ ?_
  rintro t' v m' ⟨hu, hv, hp, hpis', P', hP', rfl, hap⟩
  simp only [seqPost, Post.after]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, append_E0]
  exact hQ t' P' m' hP' hap hu hv hp hpis'

/-- `tmp = nv_put_ints(op, p, c); op = tmp;` with `c = 0`, at any pointer. -/
theorem wp_putIntsNilOp (io : IOFacts) (tmp op : ident) {p c : expr} {P : List Nat} {vp : val}
    (he : PTree.get sparse.id.nv_put_ints e = none)
    (ha : Exec.evalExprlist sparseGe e le m [.Etempvar op tint, p, c] [tint, tptr tint, tlong] =
      some [.Vint (ir P.length), vp, .Vlong (lr 0)])
    (hP : P.length ≤ putMax) (hb : ∀ c ∈ P, c < 256)
    (hQ : ∀ t P', P'.length ≤ putMax → Appends obS t P [] P' →
      Q.normal t e (PTree.set op (.Vint (ir P'.length)) (PTree.set tmp (.Vint (ir P'.length)) le)) m) :
    Wp Statement.xi sparseGe f
      (.Ssequence
        (sk (.Scall (some tmp) (.Evar sparse.id.nv_put_ints (tfun [tint, tptr tint, tlong] tint))
          [.Etempvar op tint, p, c]))
        (.Sset op (.Etempvar tmp tint))) Q e le m := by
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_call (vf := .Vptr SparseIOBlock.nvPutInts Ptrofs.zero) _ _ (io.putIntsNil P vp) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, SparseIOBlock.find_nvPutInts, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, SparseIOBlock.funct_nvPutInts]) ty_putInts ⟨rfl, hP, hb⟩ ?_
  rintro t' v m' ⟨rfl, P', hP', rfl, hap⟩
  simp only [seqPost, Post.after]
  apply wp_set_eval
  simp only [Exec.evalExpr, set_opttemp, temps_gss, append_E0]
  exact hQ t' P' hP' hap

end NautyVerified.Proofs.SparseHarness
