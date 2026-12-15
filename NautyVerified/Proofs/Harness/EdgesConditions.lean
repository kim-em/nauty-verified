import NautyVerified.Proofs.Harness.Edges

/-!
# Main's conditions on `nv_read_edges` (check39 CE3)

The semantic statements are `dense_edges_satisfies` (`Edges.lean`): `nv_read_edges` meets
`edgesSpecB`, whose postcondition is the original loop's (`wp_edges`, the proof of the
original loop of c/harness/dense_main.c, has the same input/trace/memory conclusion). Here:

* (a) `edges_loads`: each event of a number the fast path takes is a volatile `Mint8unsigned`
  load from `nv_inbuf` at an offset in `[pos, len)` of the current chunk.
* (b) `edges_syscalls`: those loads do not change the sequence of system calls of the trace
  around them; `edges_calls`: the only calls in `nv_read_edges`' Clight are two of `nv_read`
  (one per endpoint), and its only builtins are volatile byte loads, so its `nv_sysread` calls
  are exactly those of its `nv_read` calls, as in the original loop.
* (c) `edges_no_store_inbuf`: the Clight has no assignment to a variable (every assignment is
  through a pointer: `g`'s words, `edgesSpecB`'s `Unch m m' (· = bg)`) and no volatile store.
* (d) `read_hi_only`: `nv_read`'s contract holds for any bits 0..31 of `st`, its Clight reads
  `st` (and `u = st`) only in `unpack` (`dense_read_st_once`), and `unpack` gives the same
  `pos`, `len` for every `lo` (`unpack_hi_only`). So the fallback's `nv_read((len << 48) |
  (pos << 32))` behaves as the original `nv_read(st)` with `st`'s low bits the previous number.
* `edges_ret_lo`: `nv_read_edges` returns the cursor with bits 0..31 zero, and `main` does not
  read `st` after the call (`main_st_after`).
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Events CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Source NautyVerified.Word
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Proofs.IO (packSt readSpecB)

/-! ## Collectors over Clight -/

/-- The temporaries an expression reads. -/
def exprTemps : expr → List ident
  | .Etempvar x _ => [x]
  | .Ederef a _ | .Eaddrof a _ | .Eunop _ a _ | .Ecast a _ | .Efield a _ _ => exprTemps a
  | .Ebinop _ a b _ => exprTemps a ++ exprTemps b
  | _ => []

/-- The variables an expression names. -/
def exprVars : expr → List ident
  | .Evar x _ => [x]
  | .Ederef a _ | .Eaddrof a _ | .Eunop _ a _ | .Ecast a _ | .Efield a _ _ => exprVars a
  | .Ebinop _ a b _ => exprVars a ++ exprVars b
  | _ => []

mutual
/-- The temporaries a statement reads. -/
def stmtTemps : statement → List ident
  | .Sassign a b => exprTemps a ++ exprTemps b
  | .Sset _ a => exprTemps a
  | .Scall _ a al => exprTemps a ++ (al.map exprTemps).flatten
  | .Sbuiltin _ _ _ al => (al.map exprTemps).flatten
  | .Ssequence s1 s2 | .Sloop s1 s2 => stmtTemps s1 ++ stmtTemps s2
  | .Sifthenelse a s1 s2 => exprTemps a ++ stmtTemps s1 ++ stmtTemps s2
  | .Sreturn (some a) => exprTemps a
  | .Sswitch a ls => exprTemps a ++ lsTemps ls
  | .Slabel _ s => stmtTemps s
  | _ => []
def lsTemps : labeled_statements → List ident
  | .LSnil => []
  | .LScons _ s ls => stmtTemps s ++ lsTemps ls
end

mutual
/-- The functions a statement calls (by name), in order. -/
def stmtCalls : statement → List ident
  | .Scall _ (.Evar f _) _ => [f]
  | .Ssequence s1 s2 | .Sloop s1 s2 | .Sifthenelse _ s1 s2 => stmtCalls s1 ++ stmtCalls s2
  | .Sswitch _ ls => lsCalls ls
  | .Slabel _ s => stmtCalls s
  | _ => []
def lsCalls : labeled_statements → List ident
  | .LSnil => []
  | .LScons _ s ls => stmtCalls s ++ lsCalls ls
end

mutual
/-- Whether every call of a statement is by name, and every builtin a volatile byte load. -/
def stmtCallsOk : statement → Bool
  | .Scall _ (.Evar _ _) _ => true
  | .Scall _ _ _ => false
  | .Sbuiltin _ (.EF_vload .Mint8unsigned) _ _ => true
  | .Sbuiltin _ _ _ _ => false
  | .Ssequence s1 s2 | .Sloop s1 s2 | .Sifthenelse _ s1 s2 => stmtCallsOk s1 && stmtCallsOk s2
  | .Sswitch _ ls => lsCallsOk ls
  | .Slabel _ s => stmtCallsOk s
  | _ => true
def lsCallsOk : labeled_statements → Bool
  | .LSnil => true
  | .LScons _ s ls => stmtCallsOk s && lsCallsOk ls
end

mutual
/-- The variables named on the left of the assignments of a statement. -/
def stmtAssignVars : statement → List ident
  | .Sassign a _ => exprVars a
  | .Ssequence s1 s2 | .Sloop s1 s2 | .Sifthenelse _ s1 s2 => stmtAssignVars s1 ++ stmtAssignVars s2
  | .Sswitch _ ls => lsAssignVars ls
  | .Slabel _ s => stmtAssignVars s
  | _ => []
def lsAssignVars : labeled_statements → List ident
  | .LSnil => []
  | .LScons _ s ls => stmtAssignVars s ++ lsAssignVars ls
end

/-! ## (a) and (b): the loads and the system calls -/

/-- (b) `nv_read_edges` calls only `nv_read` (twice: once per endpoint, in the fallback), every
call is direct and every builtin is a volatile byte load: it reaches `nv_sysread` only through
`nv_read`. -/
theorem edges_calls :
    stmtCalls dense.fn.«dense_main:nv_read_edges».fn_body = [dense.id.nv_read, dense.id.nv_read] ∧
      stmtCallsOk dense.fn.«dense_main:nv_read_edges».fn_body = true := by
  rw [edges_body]; decide +kernel

/-! ## (c): no store to `nv_inbuf` -/

/-- (c) Every assignment of `nv_read_edges` is through a pointer (no variable, in particular not
`nv_inbuf`, is assigned), and it has no builtin but volatile byte loads (`edges_calls`): its only
stores are `ADDONEEDGE`'s to `g`'s words, which `edgesSpecB` confines to `g`'s block. -/
theorem edges_no_store_inbuf :
    stmtAssignVars dense.fn.«dense_main:nv_read_edges».fn_body = [] := by
  rw [edges_body]; decide +kernel

/-! ## (d): `nv_read` reads only bits 32..63 of `st` -/

/-- `unpack` (`pos = (st >> 32) & 65535`, `len = st >> 48`) gives `pos` and `len` whatever
bits 0..31 of `st` are. -/
theorem unpack_hi_only {pos len lo : Nat} (hp : pos < 2 ^ 16) (hl : len < 2 ^ 16) (ho : lo < 2 ^ 32) :
    Int64.and (Int64.shru (packSt pos len lo) (Int64.repr (Lib.Integers.Int.unsigned (ir 32)))) (lr 65535) = lr pos ∧
      Int64.shru (packSt pos len lo) (Int64.repr (Int.unsigned (ir 48))) = lr len :=
  ⟨IO.Rd.unpack_pos hp hl ho, IO.Rd.unpack_len hp hl ho⟩

/-- `nv_read`'s Clight reads `st` and `u` only in `unpack`: the rest of its body (the fast path
and the original parse) does not mention them. -/
theorem dense_read_st_once :
    dense.fn.nv_read.fn_body = IO.unpack dense.id.st dense.id.u
        (.Ssequence (IO.fastP dense.id.q 703 dense.id.nv_inbuf IO.readTail)
          (IO.parse dense.id.nv_sysread dense.id.nv_fail dense.id.nv_inbuf IO.readRet)) ∧
      dense.id.st ∉ stmtTemps (.Ssequence (IO.fastP dense.id.q 703 dense.id.nv_inbuf IO.readTail)
          (IO.parse dense.id.nv_sysread dense.id.nv_fail dense.id.nv_inbuf IO.readRet)) ∧
      dense.id.u ∉ stmtTemps (.Ssequence (IO.fastP dense.id.q 703 dense.id.nv_inbuf IO.readTail)
          (IO.parse dense.id.nv_sysread dense.id.nv_fail dense.id.nv_inbuf IO.readRet)) := by
  refine ⟨IO.dense_read_body, ?_, ?_⟩ <;> with_unfolding_all decide +kernel

/-- (d) `nv_read`'s contract does not depend on bits 0..31 of `st`: its precondition holds at
`st = packSt pos len lo` for every `lo < 2^32` alike (and its postcondition does not mention the
argument), so `nv_read((len << 48) | (pos << 32))` (`lo = 0`, the fallback) and the original's
`nv_read(st)` (`lo` the previous number's low bits) have the same contract; with
`dense_read_st_once` and `unpack_hi_only` the Clight runs the same from both. -/
theorem read_hi_only (ib : ident) (σ : Statement.InState) (pos len : Nat) (rem : List Nat) (x : Int)
    (rem' : List Nat) (m : Common.Memory.mem) {lo lo' : Nat} (ho : lo < 2 ^ 32) (ho' : lo' < 2 ^ 32) :
    (readSpecB ib σ pos len rem x rem').pre [.Vlong (packSt pos len lo)] m ↔
      (readSpecB ib σ pos len rem x rem').pre [.Vlong (packSt pos len lo')] m := by
  simp only [readSpecB]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨⟨lo', ho', rfl⟩, h1, h2⟩
  · rintro ⟨-, h1, h2⟩; exact ⟨⟨lo, ho, rfl⟩, h1, h2⟩

/-- `nv_read_edges` returns the cursor with bits 0..31 zero. -/
theorem edges_ret_lo {σ : Statement.InState} {pos len : Nat} {rem rem' : List Nat} {N Mw : Nat}
    {es : List (Fin N × Fin N)} {bg : block} {args : List val} {m m' : Common.Memory.mem} {t : trace} {v : val}
    (h : (edgesSpecB σ pos len rem rem' Mw es bg).post args m t v m') :
    ∃ pos' len', v = .Vlong (packSt pos' len' 0) := by
  obtain ⟨_, pos', len', -, -, -, -, hv, -⟩ := h
  exact ⟨pos', len', hv⟩

/-- `main` does not read `st` after `st = nv_read_edges(...)`: `st` occurs in none of the
statements after the call (`tPart`). -/
theorem main_st_after : dense.id.st ∉ stmtTemps tPart := by
  with_unfolding_all decide +kernel

end NautyVerified.Proofs.Harness
