import NautyVerified.Proofs.Harness.Spec
import NautyVerified.Proofs.IO.Write

/-!
# `nv_read` and `nv_write`

`readSpec x`: `nv_read()` returns the `long` `x`, its trace the `nv_getc`
events of `x`'s line (`rdTr x`). `writeSpec x`: `nv_write(x)`, its trace the
`nv_putc` events of `x`'s line. `Reads t l` is the read analogue of
`Search.Writes`, and `Reads.reads`/`Writes.writes` compute the statement's
`reads`/`writes` of such traces. `read_satisfiesB`/`write_satisfiesB` derive
both from `nv_io.c`'s proofs (`Proofs/IO`).
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search (Writes)
open NautyVerified.Proofs.IO (getcTr lineD Putcs)

/-- `Int64.signed (lr a) = a` in range. -/
theorem signed_lr {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) :
    intOfZ (Lib.Integers.Int64.signed (lr a)) = a := by
  rw [intOfZ_Int64_signed, bv64_repr, intOfZ_zOfInt, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem signed_range (x : Lib.Integers.int64) :
    -2 ^ 63 ≤ intOfZ (Lib.Integers.Int64.signed x) ∧ intOfZ (Lib.Integers.Int64.signed x) < 2 ^ 63 := by
  rw [intOfZ_Int64_signed]
  exact ⟨by have := BitVec.le_toInt (bv64 x); omega, by have := BitVec.toInt_lt (x := bv64 x); omega⟩

theorem lr_signed (x : Lib.Integers.int64) : lr (intOfZ (Lib.Integers.Int64.signed x)) = x := by
  apply bv64_inj.1
  rw [bv64_repr, intOfZ_zOfInt, intOfZ_Int64_signed, BitVec.ofInt_toInt]

/-- The `nv_getc` events of `x`'s line. -/
abbrev rdTr (x : Lib.Integers.int64) : trace := getcTr (lineD (intOfZ (Lib.Integers.Int64.signed x)))

/-- `t` is `nv_read` calls returning `l`. -/
inductive Reads : trace → List Int → Prop
  | nil : Reads [] []
  | cons (x : Lib.Integers.int64) {t : trace} {l : List Int} :
      Reads t l → Reads (rdTr x ++ t) (intOfZ (Lib.Integers.Int64.signed x) :: l)

theorem Reads.append {t₁ t₂ : trace} {l₁ l₂ : List Int} (h₁ : Reads t₁ l₁) (h₂ : Reads t₂ l₂) :
    Reads (t₁ ++ t₂) (l₁ ++ l₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons x _ ih => rw [IO.tapp_assoc]; exact .cons x ih

theorem Reads.one (x : Lib.Integers.int64) :
    Reads (rdTr x) [intOfZ (Lib.Integers.Int64.signed x)] := by
  have := Reads.cons x .nil
  rwa [IO.tapp_nil] at this

theorem Reads.reads {t : trace} {l : List Int} (h : Reads t l) (s : trace) :
    Statement.reads (t ++ s) = (Statement.inputBytes l).map some ++ Statement.reads s := by
  induction h with
  | nil => rfl
  | @cons x t' l' _ ih =>
    rw [IO.tapp_assoc, IO.reads_getcTr _ (IO.lineD_lt _), ih]
    simp [Statement.inputBytes, IO.render_eq]

theorem Reads.writes {t : trace} {l : List Int} (h : Reads t l) (s : trace) :
    Statement.writes (t ++ s) = Statement.writes s := by
  induction h with
  | nil => rfl
  | @cons x t' l' _ ih => rw [IO.tapp_assoc, IO.writes_getcTr, ih]

theorem Writes.reads {t : trace} {l : List Int} (h : Writes t l) (s : trace) :
    Statement.reads (t ++ s) = Statement.reads s := by
  induction h with
  | nil => rfl
  | @cons x t₀ t' l' hp _ ih => rw [IO.tapp_assoc, IO.reads_Putcs hp, ih]

theorem Writes.writes {t : trace} {l : List Int} (h : Writes t l) (s : trace) :
    Statement.writes (t ++ s) = Statement.render l ++ Statement.writes s := by
  induction h with
  | nil => rfl
  | @cons x t₀ t' l' hp _ ih =>
    rw [IO.tapp_assoc, IO.writes_Putcs hp (IO.lineD_lt _), ih]
    simp [IO.render_eq]

/-- `nv_read()` returning `x`. -/
def readSpec (x : Lib.Integers.int64) : FunSpec where
  pre args _ := args = []
  post _ m t v m' := t = rdTr x ∧ v = .Vlong x ∧ m' = m

/-- `nv_write(x)`. -/
def writeSpec (x : Lib.Integers.int64) : FunSpec where
  pre args _ := args = [.Vlong x]
  post _ m t _ m' := Writes t [intOfZ (Lib.Integers.Int64.signed x)] ∧ m' = m

/-- The dense program's `nv_getc` and `nv_putc`. -/
def shimDense : IO.ShimEnv ge dense.id.nv_getc dense.id.nv_putc :=
  ⟨_, _, find_nvGetc, find_nvPutc, funct_nvGetc, funct_nvPutc⟩

theorem read_satisfiesB {ge : genv} {getc putc fail : ident} (S : IO.ShimEnv ge getc putc)
    {f : function} (hbody : f.fn_body = IO.readBody getc fail) (hparams : f.fn_params = [])
    (hvars : f.fn_vars = []) (hret : f.fn_return = tlong) (hne : f ≠ dense.fn.nextelement) (hrec : Unrecorded f)
    (x : Lib.Integers.int64) : Satisfies Statement.xi ge (.Internal f) (readSpec x) := by
  obtain ⟨h1, h2⟩ := signed_range x
  have h := IO.read_satisfies S hbody hparams hvars hret hne hrec _ h1 h2
  intro args m hp k hk
  obtain ⟨t, v, m', hs, ht, hv, hm⟩ := h args m hp k hk
  exact ⟨t, v, m', hs, ht, by rw [hv, lr_signed], hm⟩

theorem write_satisfiesB {ge : genv} {getc putc : ident} (S : IO.ShimEnv ge getc putc)
    {f : function} (hbody : f.fn_body = IO.writeBody putc) (hparams : f.fn_params = [(IO.W.x, tlong)])
    (hvars : f.fn_vars = []) (hdis : CompCert4Lean.Lib.Coqlib.list_disjoint [IO.W.x] (var_names f.fn_temps))
    (hne : f ≠ dense.fn.nextelement) (hrec : Unrecorded f) (x : Lib.Integers.int64) :
    Satisfies Statement.xi ge (.Internal f) (writeSpec x) := by
  obtain ⟨h1, h2⟩ := signed_range x
  have h := IO.write_satisfies S hbody hparams hvars hdis hne hrec _ h1 h2
  intro args m hp k hk
  obtain ⟨t, v, m', hs, hpt, hm⟩ := h args m (by show args = _; rw [hp, lr_signed]) k hk
  refine ⟨t, v, m', hs, ?_, hm⟩
  have := Writes.cons x hpt .nil
  rwa [IO.tapp_nil] at this

end NautyVerified.Proofs.Harness
