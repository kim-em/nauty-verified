import NautyVerified.Proofs.IO.BlockOut
import NautyVerified.Proofs.IO.Pis
import NautyVerified.Proofs.IO.WriteLink
import NautyVerified.Proofs.IO.ReadLink
import NautyVerified.Proofs.Syntax
import NautyVerified.Program.IOBlocks
import NautyVerified.Logic.Wp

/-!
# `nv_io.c`'s functions in a program

`IOEnv ge`: the identifiers, blocks and functions of `nv_read`,
`nv_read_ints`, `nv_put`, `nv_put_ints` and `nv_flush` in `ge`, the shim's
buffers `ib` (`nv_inbuf`) and `ob` (`nv_outbuf`), and each function meeting
its contract (`Proofs/IO/Block.lean`). The `wp_*G` lemmas are the calls of
these functions, in any function of any such program.

`ReadOK ge ib fRead fReadInts`: `nv_read` and `nv_read_ints` meet their
contracts. `ioDense` is the dense program's `IOEnv`, from
`Proofs/IO/ReadLink.lean` and `Proofs/IO/WriteLink.lean`.
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source
open NautyVerified.Proofs.IO (readSpecB readIntsSpecB putSpecB putIntsSpecB flushSpecB Cursor
  Consumes ConsumesL packSt lo32 Appends inRunS SysOK putMax)
open NautyVerified.Statement (InState)

/-- `nv_read` and `nv_read_ints` (the functions `fRead`, `fReadInts` of
`ge`) meet their contracts over the input buffer `ib`. -/
def ReadOK (ge : genv) (ib : ident) (fRead fReadInts : function) : Prop :=
  (∀ (σ : InState) (pos len : Nat) (rem : List Nat) (x : Int) (rem' : List Nat),
    Satisfies Statement.xi ge (.Internal fRead) (readSpecB ib σ pos len rem x rem')) ∧
  (∀ (σ : InState) (pos len : Nat) (rem : List Nat) (xs : List Int) (rem' : List Nat)
    (b : block) (ofs : ptrofs),
    Satisfies Statement.xi ge (.Internal fReadInts) (readIntsSpecB ib σ pos len rem xs rem' b ofs))

/-- `ReadOK` for the dense program (`Proofs/IO/ReadLink.lean`). -/
theorem denseReadOK : ReadOK ge dense.id.nv_inbuf dense.fn.nv_read dense.fn.nv_read_ints :=
  ⟨IO.dense_read_satisfies, IO.dense_readInts_satisfies⟩

/-- `nv_put`, `nv_put_ints` and `nv_flush` in `ge`, over the output buffer `ob`. -/
structure PutEnv (ge : genv) where
  ob : ident
  idPut : ident
  idPutInts : ident
  idFlush : ident
  bPut : block
  bPutInts : block
  bFlush : block
  /-- `nv_pis`'s block, `nv_put_ints`'s scratch. -/
  bPis : block
  fPut : function
  fPutInts : function
  fFlush : function
  find_put : Genv.find_symbol ge.genv_genv idPut = some bPut
  find_putInts : Genv.find_symbol ge.genv_genv idPutInts = some bPutInts
  find_flush : Genv.find_symbol ge.genv_genv idFlush = some bFlush
  funct_put : Genv.find_funct_ptr ge.genv_genv bPut = some (.Internal fPut)
  funct_putInts : Genv.find_funct_ptr ge.genv_genv bPutInts = some (.Internal fPutInts)
  funct_flush : Genv.find_funct_ptr ge.genv_genv bFlush = some (.Internal fFlush)
  ty_put : type_of_fundef (.Internal fPut) = .Tfunction [tint, tlong] tint cc_default
  ty_putInts : type_of_fundef (.Internal fPutInts) =
    .Tfunction [tint, tptr tint, tlong] tint cc_default
  ty_flush : type_of_fundef (.Internal fFlush) = .Tfunction [tint] .Tvoid cc_default
  sat_put : ∀ P x, Satisfies Statement.xi ge (.Internal fPut) (putSpecB ob P x)
  sat_putInts : ∀ P b ofs xs, Satisfies Statement.xi ge (.Internal fPutInts) (putIntsSpecB ob bPis P b ofs xs)
  sat_flush : ∀ P, Satisfies Statement.xi ge (.Internal fFlush) (flushSpecB ob P)

/-- `nv_io.c`'s functions in `ge`: the output functions and `nv_read`,
`nv_read_ints` over the input buffer `ib`. -/
structure IOEnv (ge : genv) extends PutEnv ge where
  ib : ident
  idRead : ident
  idReadInts : ident
  bRead : block
  bReadInts : block
  fRead : function
  fReadInts : function
  find_read : Genv.find_symbol ge.genv_genv idRead = some bRead
  find_readInts : Genv.find_symbol ge.genv_genv idReadInts = some bReadInts
  funct_read : Genv.find_funct_ptr ge.genv_genv bRead = some (.Internal fRead)
  funct_readInts : Genv.find_funct_ptr ge.genv_genv bReadInts = some (.Internal fReadInts)
  ty_read : type_of_fundef (.Internal fRead) = .Tfunction [tlong] tlong cc_default
  ty_readInts : type_of_fundef (.Internal fReadInts) =
    .Tfunction [tlong, tptr tint, tlong] tlong cc_default
  sat_read : ReadOK ge ib fRead fReadInts

/-- The dense program's output functions. -/
def putDense : PutEnv ge where
  ob := dense.id.nv_outbuf
  idPut := dense.id.nv_put
  idPutInts := dense.id.nv_put_ints
  idFlush := dense.id.nv_flush
  bPut := IOBlock.nvPut
  bPutInts := IOBlock.nvPutInts
  bFlush := IOBlock.nvFlush
  bPis := IOBlock.nvPis
  fPut := dense.fn.nv_put
  fPutInts := dense.fn.nv_put_ints
  fFlush := dense.fn.nv_flush
  find_put := IOBlock.find_nvPut
  find_putInts := IOBlock.find_nvPutInts
  find_flush := IOBlock.find_nvFlush
  funct_put := IOBlock.funct_nvPut
  funct_putInts := IOBlock.funct_nvPutInts
  funct_flush := IOBlock.funct_nvFlush
  ty_put := rfl
  ty_putInts := rfl
  ty_flush := rfl
  sat_put := IO.dense_put_satisfies
  sat_putInts := IO.dense_put_ints_satisfies
  sat_flush := IO.dense_flush_satisfies

/-- The dense program's `nv_io.c` functions. -/
def ioDense : IOEnv ge where
  toPutEnv := putDense
  ib := dense.id.nv_inbuf
  idRead := dense.id.nv_read
  idReadInts := dense.id.nv_read_ints
  bRead := IOBlock.nvRead
  bReadInts := IOBlock.nvReadInts
  fRead := dense.fn.nv_read
  fReadInts := dense.fn.nv_read_ints
  find_read := IOBlock.find_nvRead
  find_readInts := IOBlock.find_nvReadInts
  funct_read := IOBlock.funct_nvRead
  funct_readInts := IOBlock.funct_nvReadInts
  ty_read := rfl
  ty_readInts := rfl
  sat_read := denseReadOK

section
variable {ge : genv} (io : PutEnv ge)

/-- `tmp = nv_put(a1, a2)` with `P` pending, writing `x`'s line. -/
theorem wp_putG {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} (tmp : ident)
    {a1 a2 : expr} {P : List Nat} {x : Int} (he : PTree.get io.idPut e = none)
    (ha : Exec.evalExprlist ge e le m [a1, a2] [tint, tlong] =
      some [.Vint (ir P.length), .Vlong (lr x)])
    (hP : P.length ≤ putMax) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63) (hb : ∀ b ∈ P, b < 256)
    (hQ : ∀ t P', P'.length ≤ putMax → Appends io.ob t P (IO.lineD x) P' →
      Q.normal t e (PTree.set tmp (.Vint (ir P'.length)) le) m) :
    Wp Statement.xi ge f (.Scall (some tmp) (.Evar io.idPut (tfun [tint, tlong] tint)) [a1, a2])
      Q e le m := by
  refine wp_call (vf := .Vptr io.bPut Ptrofs.zero) (targs := [tint, tlong]) (tres := tint)
    (cc := cc_default) _ (putSpecB io.ob P x) (io.sat_put P x) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, io.find_put, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, io.funct_put]) io.ty_put ⟨rfl, hP, hx1, hx2, hb⟩ ?_
  rintro t v m' ⟨rfl, P', hP', rfl, hap⟩
  exact hQ t P' hP' hap

/-- `tmp = nv_put_ints(a1, a2, a3)` with `P` pending, writing the lines of
the `int`s `xs` of the array at `a2`. -/
theorem wp_putIntsG {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} (tmp : ident)
    {a1 a2 a3 : expr} {P : List Nat} {b : block} {ofs : ptrofs} {xs : List Int}
    (he : PTree.get io.idPutInts e = none)
    (ha : Exec.evalExprlist ge e le m [a1, a2, a3] [tint, tptr tint, tlong] =
      some [.Vint (ir P.length), .Vptr b ofs, .Vlong (lr xs.length)])
    (hP : P.length ≤ putMax) (hxs : xs.length < 2 ^ 31) (hb : ∀ c ∈ P, c < 256)
    (hr : ∀ x ∈ xs, -2 ^ 31 ≤ x ∧ x < 2 ^ 31)
    (harr : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) (fun i => .Vint (ir xs[i]!)) xs.length)
    (hpis : IO.PisOk m io.bPis) (hne : b ≠ io.bPis)
    (hQ : ∀ t P' m', P'.length ≤ putMax → Appends io.ob t P (xs.flatMap IO.lineD) P' →
      Unch m m' (· = io.bPis) → (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) →
      (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p) → IO.PisOk m' io.bPis →
      Q.normal t e (PTree.set tmp (.Vint (ir P'.length)) le) m') :
    Wp Statement.xi ge f (.Scall (some tmp)
      (.Evar io.idPutInts (tfun [tint, tptr tint, tlong] tint)) [a1, a2, a3]) Q e le m := by
  refine wp_call (vf := .Vptr io.bPutInts Ptrofs.zero) (targs := [tint, tptr tint, tlong])
    (tres := tint) (cc := cc_default) _ (putIntsSpecB io.ob io.bPis P b ofs xs) (io.sat_putInts P b ofs xs) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, io.find_putInts, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, io.funct_putInts]) io.ty_putInts ⟨rfl, hP, hxs, hb, hr, harr, hpis, hne⟩ ?_
  rintro t v m' ⟨hu, hv, hp, hpis', P', hP', rfl, hap⟩
  exact hQ t P' m' hP' hap hu hv hp hpis'

/-- `nv_flush(a)` with `P` pending. -/
theorem wp_flushG {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {a : expr}
    {P : List Nat} (he : PTree.get io.idFlush e = none)
    (ha : Exec.evalExprlist ge e le m [a] [tint] = some [.Vint (ir P.length)])
    (hP : P.length ≤ putMax) (hb : ∀ b ∈ P, b < 256)
    (hQ : ∀ t, Appends io.ob t P [] [] → Q.normal t e le m) :
    Wp Statement.xi ge f (.Scall none (.Evar io.idFlush (tfun [tint] .Tvoid)) [a]) Q e le m := by
  refine wp_call (vf := .Vptr io.bFlush Ptrofs.zero) (targs := [tint]) (tres := .Tvoid)
    (cc := cc_default) _ (flushSpecB io.ob P) (io.sat_flush P) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, io.find_flush, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, io.funct_flush]) io.ty_flush ⟨rfl, hP, hb⟩ ?_
  rintro t v m' ⟨rfl, hap⟩
  exact hQ t hap

end

section
variable {ge : genv} (io : IOEnv ge)

/-- `tmp = nv_read(a)` at the cursor `(pos, len)`, reading `x`. -/
theorem wp_readG {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} (tmp : ident)
    {a : expr} {σ : InState} {pos len lo : Nat} {rem rem' : List Nat} {x : Int}
    (he : PTree.get io.idRead e = none)
    (ha : Exec.evalExprlist ge e le m [a] [tlong] = some [.Vlong (packSt pos len lo)])
    (hlo : lo < 2 ^ 32) (hc : Cursor io.ib σ pos len rem) (hx : Consumes x rem rem')
    (hQ : ∀ t σ' pos' len', inRunS σ t = some σ' → SysOK io.ib io.ib t → IO.InOnly t →
      Cursor io.ib σ' pos' len' rem' →
      Q.normal t e (PTree.set tmp (.Vlong (packSt pos' len' (lo32 x))) le) m) :
    Wp Statement.xi ge f (.Scall (some tmp) (.Evar io.idRead (tfun [tlong] tlong)) [a]) Q e le m := by
  refine wp_call (vf := .Vptr io.bRead Ptrofs.zero) (targs := [tlong]) (tres := tlong)
    (cc := cc_default) _ (readSpecB io.ib σ pos len rem x rem')
    (io.sat_read.1 σ pos len rem x rem') rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, io.find_read, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, io.funct_read]) io.ty_read ⟨⟨lo, hlo, rfl⟩, hc, hx⟩ ?_
  rintro t v m' ⟨rfl, σ', pos', len', hr, hok, hin, hc', rfl⟩
  exact hQ t σ' pos' len' hr hok hin hc'

/-- `tmp = nv_read_ints(a1, a2, a3)` at the cursor `(pos, len)`, reading
`xs` into the `int` array at `a2`. -/
theorem wp_readIntsG {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} (tmp : ident)
    {a1 a2 a3 : expr} {σ : InState} {pos len lo : Nat} {rem rem' : List Nat} {xs : List Int}
    {b : block} {ofs : ptrofs} {vals : Nat → val}
    (he : PTree.get io.idReadInts e = none)
    (ha : Exec.evalExprlist ge e le m [a1, a2, a3] [tlong, tptr tint, tlong] =
      some [.Vlong (packSt pos len lo), .Vptr b ofs, .Vlong (lr xs.length)])
    (hlo : lo < 2 ^ 32) (hc : Cursor io.ib σ pos len rem) (hx : ConsumesL xs rem rem')
    (hxs : xs.length < 2 ^ 62)
    (harr : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) vals xs.length)
    (hQ : ∀ t σ' pos' len' m', inRunS σ t = some σ' → SysOK io.ib io.ib t → IO.InOnly t →
      Cursor io.ib σ' pos' len' rem' →
      ArrayAt m' .Mint32 b (intOfZ (Ptrofs.unsigned ofs))
        (fun i => .Vint (ir (lo32 xs[i]! : Int))) xs.length →
      Unch m m' (· = b) → (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) →
      (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p) →
      Q.normal t e (PTree.set tmp (.Vlong (packSt pos' len' 0)) le) m') :
    Wp Statement.xi ge f (.Scall (some tmp)
      (.Evar io.idReadInts (tfun [tlong, tptr tint, tlong] tlong)) [a1, a2, a3]) Q e le m := by
  refine wp_call (vf := .Vptr io.bReadInts Ptrofs.zero) (targs := [tlong, tptr tint, tlong])
    (tres := tlong) (cc := cc_default) _ (readIntsSpecB io.ib σ pos len rem xs rem' b ofs)
    (io.sat_read.2 σ pos len rem xs rem' b ofs) rfl
    (by simp only [Exec.evalExpr, Exec.lvalOfVar, he, io.find_readInts, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode])
    ha (by simp [Genv.find_funct, io.funct_readInts]) io.ty_readInts
    ⟨⟨lo, hlo, rfl⟩, hc, hx, hxs, vals, harr⟩ ?_
  rintro t v m' ⟨σ', pos', len', hr, hok, hin, hc', rfl, harr', hu, hv, hp⟩
  exact hQ t σ' pos' len' m' hr hok hin hc' harr' hu hv hp

end

end NautyVerified.Proofs.Harness
