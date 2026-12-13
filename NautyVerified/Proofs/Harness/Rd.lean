import NautyVerified.Proofs.Harness.IOEnv
import NautyVerified.Proofs.IO.Token
import NautyVerified.Proofs.Set.Syntax

/-!
# Reading through the cursor `st`

`RdAt ib σ₀ t pos len rem`: the trace `t` read so far passes the strict input
check from `σ₀` (`inRunS`), makes only the shim calls the shim accepts, writes
nothing, and leaves the cursor at `(pos, len)` with `rem` not yet consumed.
`wp_rdstG`/`wp_readIntsStG`: `st = nv_read(st)` and
`st = nv_read_ints(st, a, n)` extend it. `repr_unsigned_packSt`: `(int)st`
after reading `x` is `x` as an `int`.
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.IO (Cursor Consumes ConsumesL packSt lo32 inRunS SysOK InOnly)
open NautyVerified.Statement (InState)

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

theorem repr_unsigned_packSt {pos len : Nat} (x : Int) (hp : pos < 2 ^ 16) (hl : len < 2 ^ 16) :
    Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned (packSt pos len (lo32 x))) = ir x := by
  apply bv32_inj.1
  rw [bv32_repr, bv32_repr, intOfZ_Int64_unsigned, packSt, bv64_repr, intOfZ_zOfInt, intOfZ_zOfInt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, lo32]
  omega

theorem lo32_lt (x : Int) : lo32 x < 2 ^ 32 := by
  unfold lo32; omega

theorem lo32_of {x : Nat} (h : x < 2 ^ 32) : lo32 (x : Int) = x := by
  unfold lo32; omega

theorem packSt_zero : packSt 0 0 0 = lr 0 := rfl

theorem consumesL_append : ∀ {xs ys : List Int} {rem rem'' : List Nat},
    ConsumesL (xs ++ ys) rem rem'' ↔ ∃ r, ConsumesL xs rem r ∧ ConsumesL ys r rem''
  | [], _, _, _ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, h1, h2⟩ => by
      simp only [ConsumesL] at h1; subst h1; exact h2⟩
  | x :: xs, ys, rem, rem'' => by
    simp only [List.cons_append, ConsumesL]
    constructor
    · rintro ⟨r, h1, h2⟩
      obtain ⟨r', h3, h4⟩ := consumesL_append.1 h2
      exact ⟨r', ⟨r, h1, h3⟩, h4⟩
    · rintro ⟨r', ⟨r, h1, h3⟩, h4⟩
      exact ⟨r, h1, consumesL_append.2 ⟨r', h3, h4⟩⟩

theorem InOnly.nil : InOnly [] := fun _ h => absurd h List.not_mem_nil

theorem InOnly.append {t₁ t₂ : trace} (h₁ : InOnly t₁) (h₂ : InOnly t₂) : InOnly (t₁ ++ t₂) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact h₁ e h
  · exact h₂ e h

/-- The input read so far: `t` passes `inRunS` from `σ₀`, its shim calls are
accepted reads of `ib`, it writes nothing, and the cursor is at `(pos, len)`
with `rem` left. -/
def RdAt (ib : ident) (σ₀ : InState) (t : trace) (pos len : Nat) (rem : List Nat) : Prop :=
  ∃ σ, inRunS σ₀ t = some σ ∧ SysOK ib ib t ∧ InOnly t ∧ Cursor ib σ pos len rem

theorem RdAt.start {ib : ident} {σ₀ : InState} {rem : List Nat} (h : Cursor ib σ₀ 0 0 rem) :
    RdAt ib σ₀ [] 0 0 rem :=
  ⟨σ₀, rfl, IO.SysOK.nil ib ib, InOnly.nil, h⟩

theorem RdAt.bound {ib : ident} {σ₀ : InState} {t : trace} {pos len : Nat} {rem : List Nat}
    (h : RdAt ib σ₀ t pos len rem) : pos < 2 ^ 16 ∧ len < 2 ^ 16 := by
  obtain ⟨_, _, _, _, h1, h2, _⟩ := h
  have : Statement.nvCap = 32768 := rfl
  omega

theorem E0_eq : (E0 : trace) = [] := rfl

section
variable {ge : genv} (io : IOEnv ge)

/-- `st = nv_read(st)` through the temporary `tmp`, reading `x`. -/
theorem wp_rdstG {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} (tmp st : ident)
    {σ₀ : InState} {t₀ : trace} {pos len lo : Nat} {rem rem' : List Nat} {x : Int}
    (he : PTree.get io.idRead e = none)
    (hst : PTree.get st le = some (.Vlong (packSt pos len lo))) (hlo : lo < 2 ^ 32)
    (hR : RdAt io.ib σ₀ t₀ pos len rem) (hx : Consumes x rem rem')
    (hQ : ∀ t pos' len', RdAt io.ib σ₀ (t₀ ++ t) pos' len' rem' →
      Q.normal t e (PTree.set st (.Vlong (packSt pos' len' (lo32 x)))
        (PTree.set tmp (.Vlong (packSt pos' len' (lo32 x))) le)) m) :
    Wp Statement.xi ge f (.Ssequence (sk (.Scall (some tmp) (.Evar io.idRead (tfun [tlong] tlong))
      [.Etempvar st tlong])) (.Sset st (.Etempvar tmp tlong))) Q e le m := by
  obtain ⟨σ, hσ, hok, hin, hc⟩ := hR
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_readG io tmp he (by simp only [Exec.evalExprlist, Exec.evalExpr, hst, typeof, cop]; rfl)
    hlo hc hx ?_
  intro t σ' pos' len' hr hok' hin' hc'
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  simp only [append_E0]
  refine hQ t pos' len' ⟨σ', ?_, IO.SysOK.append hok hok', InOnly.append hin hin', hc'⟩
  rw [IO.inRunS_append, hσ]; exact hr

/-- `st = nv_read_ints(st, a, n)` through the temporary `tmp`, reading `xs`
into the `int` array at `a`. -/
theorem wp_readIntsStG {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    (tmp st : ident) {a2 a3 : expr}
    {σ₀ : InState} {t₀ : trace} {pos len lo : Nat} {rem rem' : List Nat} {xs : List Int}
    {b : block} {ofs : ptrofs} {vals : Nat → val}
    (he : PTree.get io.idReadInts e = none)
    (hst : PTree.get st le = some (.Vlong (packSt pos len lo))) (hlo : lo < 2 ^ 32)
    (ha : Exec.evalExprlist ge e le m [.Etempvar st tlong, a2, a3] [tlong, tptr tint, tlong] =
      some [.Vlong (packSt pos len lo), .Vptr b ofs, .Vlong (lr xs.length)])
    (hR : RdAt io.ib σ₀ t₀ pos len rem) (hx : ConsumesL xs rem rem') (hxs : xs.length < 2 ^ 31)
    (harr : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) vals xs.length)
    (hQ : ∀ t pos' len' m', RdAt io.ib σ₀ (t₀ ++ t) pos' len' rem' →
      ArrayAt m' .Mint32 b (intOfZ (Ptrofs.unsigned ofs))
        (fun i => .Vint (ir (lo32 xs[i]! : Int))) xs.length →
      Unch m m' (· = b) → (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) →
      Q.normal t e (PTree.set st (.Vlong (packSt pos' len' 0))
        (PTree.set tmp (.Vlong (packSt pos' len' 0)) le)) m') :
    Wp Statement.xi ge f (.Ssequence (sk (.Scall (some tmp)
      (.Evar io.idReadInts (tfun [tlong, tptr tint, tlong] tlong)) [.Etempvar st tlong, a2, a3]))
      (.Sset st (.Etempvar tmp tlong))) Q e le m := by
  obtain ⟨σ, hσ, hok, hin, hc⟩ := hR
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_readIntsG io tmp he ha hlo hc hx hxs harr ?_
  intro t σ' pos' len' m' hr hok' hin' hc' harr' hu hv
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  simp only [append_E0]
  refine hQ t pos' len' m' ⟨σ', ?_, IO.SysOK.append hok hok', InOnly.append hin hin', hc'⟩ harr' hu hv
  rw [IO.inRunS_append, hσ]; exact hr

end

end NautyVerified.Proofs.Harness
