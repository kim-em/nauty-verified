import NautyVerified.Proofs.Harness.Spec
import NautyVerified.Proofs.IO.Write

/-!
# `nv_read` and `nv_write`

`readSpec x w`: `nv_read()` returns the `long` `x`, its trace the `nv_getc`
events returning the values `w` (`rdTr w`), which spell `x` (`IO.Seg`). `writeSpec x`: `nv_write(x)`, its trace the
`nv_putc` events of `x`'s line. `Reads W o t l` is the read analogue of
`Search.Writes`: `t` is `nv_read` calls returning `l` that read the segments
`W o, W (o + 1), ...` of the input; and `Reads.reads`/`Writes.writes` compute the statement's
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
open NautyVerified.Proofs.IO (getcTr lineD Putcs Seg SegsFor segsAt)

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

/-- The `nv_getc` events returning the values `w`. -/
abbrev rdTr (w : List Int) : trace := IO.getcTrI w

/-- `t` is `nv_read` calls returning `l`, the call returning `l[i]` reading
the values `W (o + i)`, which spell it. -/
inductive Reads (W : Nat → List Int) : Nat → trace → List Int → Prop
  | nil {o : Nat} : Reads W o [] []
  | cons {o : Nat} (x : Lib.Integers.int64) {t : trace} {l : List Int} :
      Seg (intOfZ (Lib.Integers.Int64.signed x)) (W o) → Reads W (o + 1) t l →
      Reads W o (rdTr (W o) ++ t) (intOfZ (Lib.Integers.Int64.signed x) :: l)

theorem Reads.append {W : Nat → List Int} {o : Nat} {t₁ t₂ : trace} {l₁ l₂ : List Int}
    (h₁ : Reads W o t₁ l₁) (h₂ : Reads W (o + l₁.length) t₂ l₂) : Reads W o (t₁ ++ t₂) (l₁ ++ l₂) := by
  induction h₁ with
  | nil => exact h₂
  | @cons o x t l hs _ ih =>
    rw [IO.tapp_assoc]
    refine .cons x hs (ih ?_)
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at h₂

theorem Reads.one {W : Nat → List Int} {o : Nat} (x : Lib.Integers.int64)
    (hs : Seg (intOfZ (Lib.Integers.Int64.signed x)) (W o)) :
    Reads W o (rdTr (W o)) [intOfZ (Lib.Integers.Int64.signed x)] := by
  have := Reads.cons x hs (.nil (o := o + 1))
  rwa [IO.tapp_nil] at this

/-- `x`'s segment, for the `long` holding `a`. -/
theorem seg_lr {a : Int} {w : List Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) (h : Seg a w) :
    Seg (intOfZ (Lib.Integers.Int64.signed (lr a))) w := by
  rw [signed_lr h1 h2]; exact h

/-- The segment of the `k`-th of the numbers `cs`. -/
theorem _root_.NautyVerified.Proofs.IO.SegsFor.seg_map {W : Nat → List Int} {o k : Nat} {cs : List Nat}
    (h : SegsFor W o (cs.map (fun c : Nat => (c : Int)))) (hk : k < cs.length) :
    Seg (cs[k]! : Int) (W (o + k)) := by
  have := h k (by simpa using hk)
  simpa [getElem!_pos cs k hk] using this

/-- One more read of a loop over the numbers `cs`. -/
theorem Reads.snoc_map {W : Nat → List Int} {o k : Nat} {t : trace} {cs : List Nat}
    (hr : Reads W o t ((cs.take k).map (fun c : Nat => (c : Int)))) (hk : k < cs.length)
    {x : Lib.Integers.int64} (hs : Seg (intOfZ (Lib.Integers.Int64.signed x)) (W (o + k)))
    (hx : intOfZ (Lib.Integers.Int64.signed x) = (cs[k]! : Int)) :
    Reads W o (t ++ rdTr (W (o + k))) ((cs.take (k + 1)).map (fun c : Nat => (c : Int))) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append]
  refine hr.append ?_
  have e : o + ((cs.take k).map (fun c : Nat => (c : Int))).length = o + k := by simp; omega
  rw [e]
  have := Reads.one x hs
  rw [hx] at this
  simpa [getElem!_pos cs k hk] using this

theorem Reads.reads {W : Nat → List Int} {o : Nat} {t : trace} {l : List Int} (h : Reads W o t l)
    (s : trace) : Statement.reads (t ++ s) = (segsAt W o l.length).map some ++ Statement.reads s := by
  induction h with
  | nil => rfl
  | @cons o x t' l' hs _ ih =>
    rw [IO.tapp_assoc, IO.reads_getcTrI _ hs.getcVal, ih]
    simp [IO.segsAt_succ]

theorem Reads.writes {W : Nat → List Int} {o : Nat} {t : trace} {l : List Int} (h : Reads W o t l)
    (s : trace) : Statement.writes (t ++ s) = Statement.writes s := by
  induction h with
  | nil => rfl
  | cons x _ _ ih => rw [IO.tapp_assoc, IO.writes_getcTrI, ih]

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

/-- `nv_read()` returning `x`, reading the values `w`. -/
def readSpec (x : Lib.Integers.int64) (w : List Int) : FunSpec where
  pre args _ := args = []
  post _ m t v m' := t = rdTr w ∧ v = .Vlong x ∧ m' = m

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
    (x : Lib.Integers.int64) (w : List Int) (hw : Seg (intOfZ (Lib.Integers.Int64.signed x)) w) :
    Satisfies Statement.xi ge (.Internal f) (readSpec x w) := by
  have h := IO.read_satisfies S hbody hparams hvars hret hne hrec _ w hw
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
