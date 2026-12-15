import NautyVerified.Proofs.Sparse.RefineSg.Model

/-!
# The model of `isautom_sg_core`

`long isautom_sg_core(struct nv_iasg *a)` (`c/opt/nausparse.c`) is the loop of nausparse.c's
`isautom_sg` after its `PREPAREMARKS1`, with `vmark1`, `vmark1_sz` and `vmark1_val` passed in
the struct as `mark`, `marksz` and `val`. `isautom_sg` fills the struct, calls it and stores
`val` back into `vmark1_val`. On track 2 the core is replaced by
`experiments/hybrid/asm/isautom_sg_core.S`. This file is the meeting point of the proofs: the
C function against the model (Clight), the assembly against the model (Kraken), and the model
against `isautom_sg`'s specification (`Proofs/Sparse/Isautom`).

The model is the C state machine on the marks (`mark`, 16-bit entries) and the counter
`val` (an `int`). For `i = 0 .. n-1` in order, skip `i` if `p[i] = i` and `digraph = 0`.
Otherwise, with `pi = p[i]`: stop with result 0 if `d[pi] ≠ d[i]`; `RESETMARKS1` (if
`val ≥ 32000`, every mark becomes 0 and `val` becomes 1, otherwise `val` grows by one); for
`j < d[i]` in order `mark[p[e[v[i]+j]]] := val mod 2^16`; then stop with result 0 if some
`j < d[i]` has `mark[e[v[pi]+j]] ≠ val mod 2^16`. Without a stop the result is 1. The final
marks and `val` are kept on both exits.
-/

namespace NautyVerified.Sparse.IsautomSgCore

open NautyVerified.Sparse.RefineSg (upd uAt sAt leBytes sBytes)

/-- The inputs `isautom_sg_core` only reads: the scalar fields and the arrays `v`, `d`, `e`,
`p`. -/
structure Par where
  n : Nat
  digraph : Int
  marksz : Nat
  elen : Nat
  v : Nat → Nat
  d : Nat → Int
  e : Nat → Int
  p : Nat → Int

/-- The state: the marks (each below `2^16`) and the counter. -/
structure St where
  mark : Nat → Nat
  val : Int

/-- The domain of the model, on the read-only inputs. -/
structure Dom (P : Par) : Prop where
  n_pos : 0 < P.n
  n_lt : P.n < 2 ^ 31
  n_le : P.n ≤ P.marksz
  marksz_lt : P.marksz < 2 ^ 61
  elen_lt : P.elen < 2 ^ 61
  p : ∀ i < P.n, 0 ≤ P.p i ∧ P.p i < P.n
  deg : ∀ k < P.n, 0 ≤ P.d k ∧ P.v k + (P.d k).toNat ≤ P.elen
  e : ∀ k < P.n, ∀ j < (P.d k).toNat, 0 ≤ P.e (P.v k + j) ∧ P.e (P.v k + j) < P.n

instance (P : Par) : Decidable (Dom P) :=
  if h : 0 < P.n ∧ P.n < 2 ^ 31 ∧ P.n ≤ P.marksz ∧ P.marksz < 2 ^ 61 ∧ P.elen < 2 ^ 61 ∧
      (∀ i < P.n, 0 ≤ P.p i ∧ P.p i < P.n) ∧
      (∀ k < P.n, 0 ≤ P.d k ∧ P.v k + (P.d k).toNat ≤ P.elen) ∧
      (∀ k < P.n, ∀ j < (P.d k).toNat, 0 ≤ P.e (P.v k + j) ∧ P.e (P.v k + j) < P.n) then
    isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩
  else
    isFalse fun d => h ⟨d.n_pos, d.n_lt, d.n_le, d.marksz_lt, d.elen_lt, d.p, d.deg, d.e⟩

/-- The stored stamp: `(short)val` as its 16 bits. -/
def lo (x : Int) : Nat := (x % 65536).toNat

/-- `RESETMARKS1`. -/
def reset (s : St) : St :=
  if 32000 ≤ s.val then ⟨fun _ => 0, 1⟩ else ⟨s.mark, s.val + 1⟩

/-- `mark[p[e[q]]] = t` for `k` consecutive `q`. -/
def markLoop (P : Par) (t : Nat) : Nat → Nat → (Nat → Nat) → (Nat → Nat)
  | 0, _, mk => mk
  | k + 1, q, mk => markLoop P t k (q + 1) (upd mk (P.p (P.e q).toNat).toNat t)

/-- Every `mark[e[q]]` equals `t`, for `k` consecutive `q`. -/
def check (P : Par) (t : Nat) (mk : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, q => mk (P.e q).toNat == t && check P t mk k (q + 1)

/-- Row `i`: whether to go on, and the state. -/
def row (P : Par) (i : Nat) (s : St) : Bool × St :=
  if P.p i = i ∧ P.digraph = 0 then (true, s) else
  let pi := (P.p i).toNat
  if P.d pi ≠ P.d i then (false, s) else
  let s := reset s
  let t := lo s.val
  let di := (P.d i).toNat
  let mk := markLoop P t di (P.v i) s.mark
  (check P t mk di (P.v pi), ⟨mk, s.val⟩)

/-- Rows `i .. i+k-1`: the result (`true` for 1) and the state. -/
def loop (P : Par) : Nat → Nat → St → Bool × St
  | 0, _, s => (true, s)
  | k + 1, i, s =>
    match row P i s with
    | (true, s) => loop P k (i + 1) s
    | (false, s) => (false, s)

/-- `isautom_sg_core` on its domain. -/
def run (P : Par) (s : St) : Option (Bool × St) :=
  if Dom P then some (loop P P.n 0 s) else none

/-! ## Bytes

The regions, as byte lists, in the order the external semantics lists them: `v` (`8n`,
read), `d` (`4n`, read), `e` (`4 elen`, read), `p` (`4n`, read), `mark` (`2 marksz`) and the
struct's `val` (4 bytes at offset 56). The other inputs are the fields `marksz`, `elen`
(`size_t`), `digraph` and `n` (`int`). -/

/-- The bytes of the marks. -/
def markBytes (mk : Nat → Nat) (len : Nat) : List Nat := (List.range len).flatMap fun i => leBytes 2 (mk i)

/-- The model's inputs from the scalar fields and the region bytes. -/
def decode (marksz digraph n elen : Int) : List (List Nat) → Option (Par × St)
  | [v, d, e, p, mark, val] =>
    if 0 ≤ marksz ∧ 0 ≤ n ∧ 0 ≤ elen then
      some ({ n := n.toNat, digraph, marksz := marksz.toNat, elen := elen.toNat, v := uAt 8 v,
              d := sAt 4 d, e := sAt 4 e, p := sAt 4 p },
            { mark := uAt 2 mark, val := sAt 4 val 0 })
    else none
  | _ => none

/-- The new contents of every region (the read-only ones unchanged). -/
def encode (P : Par) (s : St) (ins : List (List Nat)) : List (List Nat) :=
  [ins.getD 0 [], ins.getD 1 [], ins.getD 2 [], ins.getD 3 [], markBytes s.mark P.marksz,
   sBytes 4 s.val]

/-- `isautom_sg_core` on bytes: the result (1 or 0) and the new region contents. -/
def onBytes (marksz digraph n elen : Int) (ins : List (List Nat)) : Option (Int × List (List Nat)) :=
  match decode marksz digraph n elen ins with
  | some (P, s) => (run P s).map fun (r, s') => (if r then 1 else 0, encode P s' ins)
  | none => none

end NautyVerified.Sparse.IsautomSgCore
