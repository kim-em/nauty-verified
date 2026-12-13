import NautyVerified.Statement.Harness
import NautyVerified.Proofs.IO.Trace
import NautyVerified.Logic.Call
import NautyVerified.Logic.Array
import NautyVerified.Logic.Ints

/-!
# The block I/O layer: the contracts of `nv_io.c`

The interface between the proofs of `c/harness/nv_io.c` and the harness
proofs (not trusted: the statement is `Statement/Harness.lean`).

`ib` and `ob` are the identifiers of the shim's buffers `nv_inbuf` and
`nv_outbuf` in the program. They are parameters because the proofs of
`nv_io.c` are stated once for the dense and the sparse link.

* Input. The reference execution for chunks `cs` checks its trace with
  `inRunS` (as `Statement.inRun`, but every byte load hits a known byte, so
  any other execution consistent with `cs` must load the same values).
  `Cursor ib σ pos len rem`: `nv_inbuf[0..len)` holds the chunk `read` last
  returned, the program is at `pos`, and `rem` is the text not yet consumed.
  `Consumes x rem rem'`: one `nv_read` of `x` takes `rem` to `rem'`.
* Output. `OutOnly ob t`: `t` is only byte stores into `nv_outbuf` (below
  `nvCap`) and well-formed `nv_syswrite(nv_outbuf, len)` events.
  `Pending ob s P`: `nv_outbuf[0..|P|)` holds `P` in the output state `s`.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Statement (InState OutState Cells offsetOf longOf nvCap inStep outStep)

/-! ## Input -/

/-- `Statement.inStep`, failing also on a byte load of an unknown byte. -/
def inStepS (s : InState) (e : event) : Option InState :=
  match e with
  | .Event_vload .Mint8unsigned id ofs _ =>
      match s.cells id (offsetOf ofs) with
      | some _ => inStep s e
      | none => none
  | _ => inStep s e

/-- The events of `t` checked in order by `inStepS`. -/
def inRunS (s : InState) (t : trace) : Option InState :=
  (show List event from t).foldlM inStepS s

/-- The input cursor: `nv_inbuf`'s first `len` bytes are the chunk `cur`,
the program is at `pos` in it, and the text not yet consumed is the rest of
`cur` and the chunks `read` has not yet returned (each nonempty, of at most
`nvCap` bytes); every byte of `rem` is below 256. -/
def Cursor (ib : ident) (σ : InState) (pos len : Nat) (rem : List Nat) : Prop :=
  pos ≤ len ∧ len ≤ nvCap ∧ (∀ c ∈ σ.rest, c ≠ [] ∧ c.length ≤ nvCap) ∧ (∀ b ∈ rem, b < 256) ∧
    ∃ cur : List Nat, cur.length = len ∧ (∀ i < len, σ.cells ib i = some cur[i]!) ∧
      rem = cur.drop pos ++ σ.rest.flatten

/-- The cursor value `st`: `pos` in bits 32..47, `len` in bits 48..63 and
`lo` in bits 0..31. -/
def packSt (pos len lo : Nat) : int64 := lr (len * 2 ^ 48 + pos * 2 ^ 32 + lo : Nat)

/-- One `nv_read` of `x` consumes a token of `x` from `rem`, then either one
byte that is not a digit (leaving `rem'`) or the end of the text. -/
def Consumes (x : Int) (rem rem' : List Nat) : Prop :=
  ∃ tok, Statement.Token x tok ∧
    ((∃ c, rem = tok ++ c :: rem' ∧ ¬ Statement.IsDigit c) ∨ (rem = tok ∧ rem' = []))

/-- `nv_read`s of the numbers `xs` in turn take `rem` to `rem'`. -/
def ConsumesL : List Int → List Nat → List Nat → Prop
  | [], rem, rem' => rem' = rem
  | x :: xs, rem, rem' => ∃ r, Consumes x rem r ∧ ConsumesL xs r rem'

/-- Every shim call in `t` is one the shim accepts (it exits with status 4
otherwise): `nv_sysread(nv_inbuf, nvCap)` and `nv_syswrite(nv_outbuf, len)`
with `0 ≤ len ≤ nvCap`, at offset 0. -/
def SysOK (ib ob : ident) (t : trace) : Prop :=
  ∀ e ∈ (show List event from t), ∀ name args res, e = .Event_syscall name args res →
    (name = Statement.nameSysread → args = [.EVptr_global ib Ptrofs.zero, .EVlong (lr nvCap)]) ∧
    (name = Statement.nameSyswrite → ∃ len, args = [.EVptr_global ob Ptrofs.zero, .EVlong len] ∧
      0 ≤ longOf len ∧ longOf len ≤ nvCap)

/-- `t` is only input events: volatile byte loads from `nv_inbuf` and
`nv_sysread(nv_inbuf, nvCap)` calls. Such a trace calls the shim only as it
accepts (`InOnly.sysOK`) and changes no output. -/
def InOnly (ib : ident) (t : trace) : Prop :=
  ∀ e ∈ (show List event from t),
    (∃ o v, e = .Event_vload .Mint8unsigned ib o v) ∨
    (∃ r, e = .Event_syscall Statement.nameSysread [.EVptr_global ib Ptrofs.zero, .EVlong (lr nvCap)] r)

theorem InOnly.nil (ib : ident) : InOnly ib [] := fun _ h => absurd h List.not_mem_nil

theorem InOnly.append {ib : ident} {t₁ t₂ : trace} (h₁ : InOnly ib t₁) (h₂ : InOnly ib t₂) :
    InOnly ib (t₁ ++ t₂) := fun e he => by
  rcases List.mem_append.1 he with h | h
  · exact h₁ e h
  · exact h₂ e h

theorem InOnly.sysOK {ib : ident} {t : trace} (h : InOnly ib t) (ob : ident) : SysOK ib ob t := by
  intro e he name args res hev
  rcases h e he with ⟨o, v, rfl⟩ | ⟨r, rfl⟩
  · cases hev
  · simp only [event.Event_syscall.injEq] at hev
    obtain ⟨rfl, rfl, rfl⟩ := hev
    exact ⟨fun _ => rfl, fun h => absurd h (by decide +kernel)⟩

/-- The low 32 bits of a value read, as `(int)` keeps them. -/
def lo32 (x : Int) : Nat := (x % 2 ^ 32).toNat

/-- `nv_read(st)` at cursor `(pos, len)` reading `x`: an execution whose
trace passes `inRunS` from `σ`, leaving the cursor at `rem'`, returning the
new cursor with `x`'s low 32 bits; memory is unchanged. -/
def readSpecB (ib : ident) (σ : InState) (pos len : Nat) (rem : List Nat) (x : Int)
    (rem' : List Nat) : FunSpec where
  pre args _ := (∃ lo < 2 ^ 32, args = [.Vlong (packSt pos len lo)]) ∧
    Cursor ib σ pos len rem ∧ Consumes x rem rem'
  post _ m t v m' := m' = m ∧ ∃ σ' pos' len', inRunS σ t = some σ' ∧ InOnly ib t ∧
    Cursor ib σ' pos' len' rem' ∧ v = .Vlong (packSt pos' len' (lo32 x))

/-- `nv_read_ints(st, a, n)` reading `xs` (`n` of them) into the `int`
array at `a`: as `readSpecB` for each in turn; memory changes only in the
array, which then holds the low 32 bits of each; no permission changes (so
the array's block stays readable even when `n = 0`). -/
def readIntsSpecB (ib : ident) (σ : InState) (pos len : Nat) (rem : List Nat) (xs : List Int)
    (rem' : List Nat) (b : block) (ofs : ptrofs) : FunSpec where
  pre args m := (∃ lo < 2 ^ 32, args = [.Vlong (packSt pos len lo), .Vptr b ofs,
      .Vlong (lr xs.length)]) ∧ Cursor ib σ pos len rem ∧ ConsumesL xs rem rem' ∧
    xs.length < 2 ^ 31 ∧
    ∃ vals, ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) vals xs.length
  post _ m t v m' := ∃ σ' pos' len', inRunS σ t = some σ' ∧ InOnly ib t ∧
    Cursor ib σ' pos' len' rem' ∧ v = .Vlong (packSt pos' len' 0) ∧
    ArrayAt m' .Mint32 b (intOfZ (Ptrofs.unsigned ofs))
      (fun i => .Vint (ir (lo32 xs[i]! : Int))) xs.length ∧
    Unch m m' (· = b) ∧ (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) ∧
    (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p)

/-! ## Output -/

/-- `t` is only byte stores into `nv_outbuf` below `nvCap` and
`nv_syswrite(nv_outbuf, len)` events with `len ≤ nvCap`. -/
def OutOnly (ob : ident) (t : trace) : Prop :=
  ∀ e ∈ (show List event from t),
    (∃ o v, e = .Event_vstore .Mint8unsigned ob o (.EVint v) ∧ offsetOf o < nvCap) ∨
    (∃ len r, e = .Event_syscall Statement.nameSyswrite [.EVptr_global ob Ptrofs.zero, .EVlong len]
      (.EVint r) ∧ 0 ≤ longOf len ∧ longOf len ≤ nvCap)

/-- The output state after `t`. -/
def outRun (s : OutState) (t : trace) : OutState := (show List event from t).foldl outStep s

/-- `nv_outbuf[0..|P|)` holds the bytes `P`, waiting to be written. -/
def Pending (ob : ident) (s : OutState) (P : List Nat) : Prop :=
  P.length ≤ nvCap ∧ ∀ i < P.length, s.cells ob i = some P[i]!

/-- From any state with `P` pending, `t` writes `F` and leaves `P'` pending,
where `F ++ P' = P ++ bs`. -/
def Appends (ob : ident) (t : trace) (P bs P' : List Nat) : Prop :=
  OutOnly ob t ∧ ∀ s, Pending ob s P → ∃ F, (outRun s t).out = s.out ++ F ∧
    Pending ob (outRun s t) P' ∧ F ++ P' = P ++ bs

/-- The largest position `nv_put` accepts (and leaves). -/
def putMax : Nat := nvCap - 3

/-- `nv_put(pos, x)` with `P` pending (`|P| = pos`): appends `lineD x`. -/
def putSpecB (ob : ident) (P : List Nat) (x : Int) : FunSpec where
  pre args _ := args = [.Vint (ir P.length), .Vlong (lr x)] ∧ P.length ≤ putMax ∧
    -2 ^ 63 ≤ x ∧ x < 2 ^ 63 ∧ ∀ b ∈ P, b < 256
  post _ m t v m' := m' = m ∧ ∃ P', P'.length ≤ putMax ∧ v = .Vint (ir P'.length) ∧
    Appends ob t P (lineD x) P'

/-- `nv_put_ints(pos, a, n)` with `P` pending: appends the lines of the `n`
`int`s of the array at `a`. -/
def putIntsSpecB (ob : ident) (P : List Nat) (b : block) (ofs : ptrofs) (xs : List Int) :
    FunSpec where
  pre args m := args = [.Vint (ir P.length), .Vptr b ofs, .Vlong (lr xs.length)] ∧
    P.length ≤ putMax ∧ xs.length < 2 ^ 31 ∧ (∀ c ∈ P, c < 256) ∧
    (∀ x ∈ xs, -2 ^ 31 ≤ x ∧ x < 2 ^ 31) ∧
    ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) (fun i => .Vint (ir xs[i]!)) xs.length
  post _ m t v m' := m' = m ∧ ∃ P', P'.length ≤ putMax ∧ v = .Vint (ir P'.length) ∧
    Appends ob t P (xs.flatMap lineD) P'

/-- `nv_put_ints(pos, p, 0)` with `P` pending, for any pointer value `p` (the
loop never reads it; `sparse_main` passes `canong.e + canong.v[i]`, `NULL + 0`
when the canonical graph has no edges): appends nothing. -/
def putIntsNilSpecB (ob : ident) (P : List Nat) (p : Common.Values.val) : FunSpec where
  pre args _ := args = [.Vint (ir P.length), p, .Vlong (lr 0)] ∧ P.length ≤ putMax ∧
    ∀ c ∈ P, c < 256
  post _ m t v m' := m' = m ∧ ∃ P', P'.length ≤ putMax ∧ v = .Vint (ir P'.length) ∧
    Appends ob t P [] P'

/-- `nv_flush(pos)` with `P` pending: writes `P`, appending nothing. -/
def flushSpecB (ob : ident) (P : List Nat) : FunSpec where
  pre args _ := args = [.Vint (ir P.length)] ∧ P.length ≤ putMax ∧ ∀ b ∈ P, b < 256
  post _ m t _ m' := m' = m ∧ Appends ob t P [] []

end NautyVerified.Proofs.IO
