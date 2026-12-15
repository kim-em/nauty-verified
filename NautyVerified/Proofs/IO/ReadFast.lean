import NautyVerified.Proofs.IO.ReadSteps

/-!
# The fast path of `nv_read` and `nv_read_ints` (check36)

`fastP ib tl` (`ReadSyntax`): when `len - pos >= 12` and `nv_inbuf[pos]` is a digit, the
loads `q[0]`, `q[1]`, ... (`q = nv_inbuf + pos`) up to the first non-digit `q[i]`, `i ≤ 10`,
accumulating `v = 10 v + d`; then `tl` (`if (i > 0) ...`).

`wp_fastP` describes it from a cursor `At ib σ0 t0 pos len rem`. Either the number is
taken (`rem = ds ++ c :: more`, `1 ≤ |ds| ≤ 10` digits, `c` not a digit; `v = dval 0 ds`,
`i = |ds|`), or the fast path falls through to the original code with `pos` and `len`
unchanged. In both cases:

* the trace is `pk ib pos rem 0 k` for some `k ≤ 11`: the volatile byte loads
  (`Mint8unsigned`) of `nv_inbuf[pos]`, ..., `nv_inbuf[pos + k - 1]`, each in `[pos, len)`
  of the current chunk, each returning the byte the cursor knows (`pk_loads`);
* there are no `nv_sysread` calls (`pk_no_syscall`) and no stores: the memory is unchanged
  (the postconditions are at the entry memory `m`);
* the cursor is unchanged (`At.pk`): the original code then runs from the entry state
  `(pos, len)`, and resets `k` and `v` itself.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs
open NautyVerified.Statement (InState Cells offsetOf longOf nvCap inStep)

/-! ## Operators -/

namespace Rd
open CompCert4Lean.Cfrontend.Ctypes CompCert4Lean.Cfrontend.Cop

section Cop
variable (ce : composite_env) (m : mem) (a b : attr) (x y : Lib.Integers.int64) (n i : Lib.Integers.int)
  (blk : block) (ofs : ptrofs) (t : type)

theorem sub_ss : sem_binary_operation ce .Osub (.Vlong x) (Tlong .Signed a) (.Vlong y) (Tlong .Signed b) m =
    some (.Vlong (Lib.Integers.Int64.sub x y)) := rfl
theorem add_ss : sem_binary_operation ce .Oadd (.Vlong x) (Tlong .Signed a) (.Vlong y) (Tlong .Signed b) m =
    some (.Vlong (Lib.Integers.Int64.add x y)) := rfl
theorem ge_si : sem_binary_operation ce .Oge (.Vlong x) (Tlong .Signed a) (.Vint n) (Tint .I32 .Signed b) m =
    some (Val.of_bool (Lib.Integers.Int64.cmp .Cge x (cast_int_long .Signed n))) := rfl
theorem gt_si : sem_binary_operation ce .Ogt (.Vlong x) (Tlong .Signed a) (.Vint n) (Tint .I32 .Signed b) m =
    some (Val.of_bool (Lib.Integers.Int64.cmp .Cgt x (cast_int_long .Signed n))) := rfl
theorem le_uiui : sem_binary_operation ce .Ole (.Vint n) (Tint .I32 .Unsigned a) (.Vint i) (Tint .I32 .Unsigned b) m =
    some (Val.of_bool (Lib.Integers.Int.cmpu .Cle n i)) := rfl
theorem sub_bi : sem_binary_operation ce .Osub (.Vint n) (Tint .I8 .Unsigned a) (.Vint i) (Tint .I32 .Signed b) m =
    some (.Vint (Lib.Integers.Int.sub n i)) := rfl
theorem add_pi : sem_binary_operation ce .Oadd (.Vptr blk ofs) (Tpointer t a) (.Vint n) (Tint .I32 .Signed b) m =
    some (.Vptr blk (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ce t)) (Ptrofs.of_ints n)))) := rfl
theorem cast_iul' : sem_cast (.Vint n) (Tint .I32 .Signed a) (Tlong .Unsigned b) m =
    some (.Vlong (cast_int_long .Signed n)) := rfl
end Cop

theorem ge12_lr {p l : Nat} (hp : p ≤ l) (hl : l < 2 ^ 16) :
    Lib.Integers.Int64.cmp .Cge (Lib.Integers.Int64.sub (lr l) (lr p)) (cast_int_long .Signed (ir 12)) =
      decide (12 ≤ l - p) := by
  rw [cast_int_long_ir (by unfold InInt; omega), lrI_sub]
  show (!Lib.Integers.Int64.lt _ _) = _
  rw [show ((l : Int) - p) = ((l - p : Nat) : Int) by omega, show (lr 12) = lr ((12 : Nat) : Int) from rfl,
    lr_lt_nat (by omega) (by omega)]
  by_cases h : 12 ≤ l - p <;> simp [h] <;> omega

theorem gt0_lr {a : Nat} (ha : a < 2 ^ 63) :
    Lib.Integers.Int64.cmp .Cgt (lr a) (cast_int_long .Signed (ir 0)) = decide (0 < a) := by
  rw [cast_int_long_ir (by unfold InInt; omega)]
  show Lib.Integers.Int64.lt _ _ = _
  rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, lr_lt_nat (by omega) ha]

theorem le9_ltu {b : Nat} (hb : b < 256) :
    Lib.Integers.Int.cmpu .Cle (Lib.Integers.Int.sub (ir b) (ir 48)) (Lib.Integers.Int.repr (zOfInt 9)) =
      decide (48 ≤ b ∧ b ≤ 57) := by
  show (!Lib.Integers.Int.ltu _ _) = _
  rw [show ir 48 = Lib.Integers.Int.repr (zOfInt 48) from rfl, not_digit_ltu hb]
  by_cases h : 48 ≤ b ∧ b ≤ 57 <;> simp [h]

theorem cast_d {b : Nat} (hb : b < 256) :
    cast_int_long .Signed (Lib.Integers.Int.sub (ir b) (ir 48)) = lr (dval 0 [b]) := by
  rw [ir_sub, cast_int_long_ir (by unfold InInt; omega)]
  simp [dval]

theorem cast_k (k : Nat) (hk : k < 2 ^ 31) :
    cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt (k : Int))) = lr k :=
  cast_int_long_ir (by unfold InInt; omega)

theorem ofs_q (ce : composite_env) (p k : Nat) (hp : p < 2 ^ 16) (hk : k < 2 ^ 16) :
    Ptrofs.add (Ptrofs.repr (zOfInt p)) (Ptrofs.mul (Ptrofs.repr (sizeof ce (Tint .I8 .Unsigned
      { attr_volatile := true, attr_alignas := none }))) (Ptrofs.of_ints (Lib.Integers.Int.repr (zOfInt (k : Int))))) =
      Ptrofs.repr (zOfInt (p + k : Nat)) := by
  apply bvp_inj.1
  rw [show sizeof ce (Tint .I8 .Unsigned { attr_volatile := true, attr_alignas := none }) = zOfInt 1 from rfl]
  simp only [bvp_add, bvp_mul, bvp_repr, bvp_of_ints, bv32_repr, intOfZ_zOfInt]
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by simp; omega) (by simp; omega),
    ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  congr 1; push_cast; omega

end Rd

/-! ## The loads of the fast path -/

/-- The loads of `nv_inbuf[pos + x]` for `a ≤ x < b`, each returning `rem[x]`. -/
def pk (ib : ident) (pos : Nat) (rem : List Nat) (a b : Nat) : trace :=
  (List.range' a (b - a)).map fun x => byteEv ib (pos + x) rem[x]!

theorem pk_self (ib : ident) (pos : Nat) (rem : List Nat) (a : Nat) : pk ib pos rem a a = E0 := by
  simp [pk]; rfl

theorem pk_snoc (ib : ident) (pos : Nat) (rem : List Nat) {a b : Nat} (h : a ≤ b) :
    pk ib pos rem a b ++ (show trace from [byteEv ib (pos + b) rem[b]!]) = pk ib pos rem a (b + 1) := by
  unfold pk
  rw [show b + 1 - a = (b - a) + 1 by omega, List.range'_concat, List.map_append]
  simp [show a + (b - a) = b by omega]
  rfl

/-- CONDITION (2), the loads: every event of the fast path's trace `pk ib pos rem 0 k`
(`pos + k ≤ len`) is a volatile `Mint8unsigned` load from `nv_inbuf` at an offset in
`[pos, len)`. -/
theorem pk_loads {ib : ident} {pos len k : Nat} {rem : List Nat} (hk : pos + k ≤ len) :
    ∀ e ∈ (show List event from pk ib pos rem 0 k), ∃ o b, e = byteEv ib o b ∧ pos ≤ o ∧ o < len := by
  intro e he
  simp only [pk, List.mem_map, List.mem_range'] at he
  obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := he
  exact ⟨pos + x, _, rfl, by omega, by omega⟩

/-- CONDITION (2), no `nv_sysread`: the fast path's trace has no system call (and no store). -/
theorem pk_no_syscall {ib : ident} {pos : Nat} {rem : List Nat} {a b : Nat} :
    ∀ e ∈ (show List event from pk ib pos rem a b),
      (∀ n args r, e ≠ .Event_syscall n args r) ∧ (∀ c i o v, e ≠ .Event_vstore c i o v) := by
  intro e he
  simp only [pk, List.mem_map, List.mem_range'] at he
  obtain ⟨x, -, rfl⟩ := he
  refine ⟨?_, ?_⟩ <;> intros <;> simp [byteEv]

theorem pk_no_syscall' {ib : ident} {pos : Nat} {rem : List Nat} {a b : Nat} :
    ∀ e ∈ (show List event from pk ib pos rem a b), ∀ n args r, e ≠ .Event_syscall n args r := by
  intro e he
  simp only [pk, List.mem_map, List.mem_range'] at he
  obtain ⟨x, -, rfl⟩ := he
  intros; simp [byteEv]

/-- The system calls of a trace, in order. -/
def syscalls (t : trace) : List event :=
  (show List event from t).filter fun e => match e with | .Event_syscall .. => true | _ => false

/-- CONDITION (2), the `nv_sysread` sequence: putting the fast path's loads before a trace
does not change its system calls (their count, arguments, results and order). -/
theorem syscalls_pk_append (ib : ident) (pos : Nat) (rem : List Nat) (a b : Nat) (t : trace) :
    syscalls (pk ib pos rem a b ++ t) = syscalls t := by
  have key : ∀ (l t : List event), (∀ e ∈ l, ∀ n args r, e ≠ .Event_syscall n args r) →
      List.filter (fun e => match e with | .Event_syscall .. => true | _ => false) (l ++ t) =
        List.filter (fun e => match e with | .Event_syscall .. => true | _ => false) t := by
    intro l t hl
    rw [List.filter_append, List.filter_eq_nil_iff.2, List.nil_append]
    intro e he
    cases e <;> first | exact absurd rfl (hl _ he _ _ _) | simp
  exact key _ t fun e he => (pk_no_syscall' e he)

/-- Re-reading known bytes of the current chunk leaves the cursor where it is. -/
theorem At.pk {ib : ident} {σ0 : InState} {t : trace} {pos len : Nat} {rem : List Nat}
    (h : At ib σ0 t pos len rem) {a b : Nat} (hab : a ≤ b) (hb : pos + b ≤ len) :
    At ib σ0 (t ++ pk ib pos rem a b) pos len rem := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear hab
  induction d with
  | zero => rw [Nat.add_zero, pk_self, append_E0]; exact h
  | succ d ih =>
    have ih := ih (by omega)
    have hab : a ≤ a + d := by omega
    rw [show a + (d + 1) = a + d + 1 by omega] at hb ⊢
    generalize a + d = b at hab hb ih
    rw [← pk_snoc ib pos rem hab, ← trace_append_assoc]
    obtain ⟨σ, hrun, hok, hc⟩ := ih
    obtain ⟨hpl, hln, hch, hby, cur, hcl, hcells, hrem⟩ := hc
    have hpb : pos + b < cur.length := by omega
    have hrb : rem[b]! = cur[pos + b]! := by
      rw [hrem, getElem!_pos _ b (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_drop, getElem!_pos cur (pos + b) hpb]
    have hcell : σ.cells ib (pos + b) = some rem[b]! := by rw [hrb]; exact hcells _ (by omega)
    have hnv : nvCap = 32768 := rfl
    exact ⟨σ, inRunS_append_of hrun (inRunS_byte (by omega) hcell), hok.append (sysIn_byte _ _ _),
      ⟨hpl, hln, hch, hby, cur, hcl, hcells, hrem⟩⟩

/-- The byte `rem[x]` of the current chunk, `pos + x < len`, is below 256. -/
theorem At.byte {ib : ident} {σ0 : InState} {t : trace} {pos len : Nat} {rem : List Nat}
    (h : At ib σ0 t pos len rem) {x : Nat} (hx : pos + x < len) : rem[x]! < 256 ∧ x < rem.length := by
  obtain ⟨σ, -, -, hpl, hln, hch, hby, cur, hcl, hcells, hrem⟩ := h
  have hxl : x < rem.length := by rw [hrem]; simp; omega
  exact ⟨by rw [getElem!_pos rem x hxl]; exact hby _ (List.getElem_mem hxl), hxl⟩

/-- The cursor moved over `j` bytes of the current chunk. -/
theorem Cursor.drop {ib : ident} {σ : InState} {pos len : Nat} {rem : List Nat}
    (h : Cursor ib σ pos len rem) {j : Nat} (hj : pos + j ≤ len) : Cursor ib σ (pos + j) len (rem.drop j) := by
  obtain ⟨hpl, hln, hch, hby, cur, hcl, hcells, hrem⟩ := h
  refine ⟨hj, hln, hch, fun b hb => hby b (List.mem_of_mem_drop hb), cur, hcl, hcells, ?_⟩
  rw [hrem, List.drop_append_of_le_length (by simp; omega), List.drop_drop]

theorem At.drop {ib : ident} {σ0 : InState} {t : trace} {pos len : Nat} {rem : List Nat}
    (h : At ib σ0 t pos len rem) {j : Nat} (hj : pos + j ≤ len) : At ib σ0 t (pos + j) len (rem.drop j) :=
  let ⟨σ, hrun, hok, hc⟩ := h; ⟨σ, hrun, hok, hc.drop hj⟩

theorem pk_cons (ib : ident) (pos : Nat) (rem : List Nat) {a b : Nat} (h : a < b) :
    (show trace from [byteEv ib (pos + a) rem[a]!]) ++ pk ib pos rem (a + 1) b = pk ib pos rem a b := by
  unfold pk
  rw [show b - a = (b - (a + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem pk_append (ib : ident) (pos : Nat) (rem : List Nat) {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    pk ib pos rem a b ++ pk ib pos rem b c = pk ib pos rem a c := by
  have e : ∀ g : Nat → event, List.map g (List.range' a (b - a)) ++ List.map g (List.range' b (c - b)) =
      List.map g (List.range' a (c - a)) := fun g => by
    rw [← List.map_append, show c - a = (b - a) + (c - b) by omega, ← List.range'_append_1,
      show a + (b - a) = b by omega]
  exact e _

/-! ## The steps -/

theorem v_ne_tq : ∀ k, k ≤ 10 → R.v ≠ R.tq 703 k := by decide
theorem d_ne_tq : ∀ k, k ≤ 10 → R.d ≠ R.tq 703 k := by decide

/-- The fast path's pointer temporary `q` (numbered differently in the dense and the sparse
link) is none of the other temporaries the proofs track, and the loads' temporaries
`R.tq tb k` (from `tb`) are none of `v`, `d`, `i`, `pos`, `len`. -/
structure QOk (q : ident) (tb : Nat) : Prop where
  v : q ≠ R.v
  d : q ≠ R.d
  i : q ≠ R.i
  pos : q ≠ R.pos
  len : q ≠ R.len
  j : q ≠ R.j
  a : q ≠ R.a
  n : q ≠ R.n
  tq : ∀ k ≤ 10, q ≠ R.tq tb k
  vt : ∀ k ≤ 10, R.v ≠ R.tq tb k
  dt : ∀ k ≤ 10, R.d ≠ R.tq tb k
  it : ∀ k ≤ 10, R.i ≠ R.tq tb k
  pt : ∀ k ≤ 10, R.pos ≠ R.tq tb k
  lt : ∀ k ≤ 10, R.len ≠ R.tq tb k

/-- The temporaries the fast path may change: `v`, `d`, `i`, `q` and the loads' `tq k`. -/
def FastFrame (q : ident) (tb : Nat) (le le' : temp_env) : Prop :=
  ∀ y, y ≠ R.v → y ≠ R.d → y ≠ R.i → y ≠ q → (∀ k ≤ 10, y ≠ R.tq tb k) → PTree.get y le' = PTree.get y le

variable {q : ident} {tb : Nat}

set_option hygiene false in
/-- An inequality of tracked temporaries, from `decide` or from `hQ : QOk q`. -/
macro "qd" : tactic => `(tactic| first
  | decide
  | exact hQ.v | exact hQ.d | exact hQ.i | exact hQ.pos | exact hQ.len | exact hQ.j | exact hQ.a | exact hQ.n
  | exact hQ.v.symm | exact hQ.d.symm | exact hQ.i.symm | exact hQ.pos.symm | exact hQ.len.symm
  | exact hQ.j.symm | exact hQ.a.symm | exact hQ.n.symm
  | exact hQ.tq _ (by omega) | exact (hQ.tq _ (by omega)).symm
  | exact hQ.vt _ (by omega) | exact (hQ.vt _ (by omega)).symm
  | exact hQ.dt _ (by omega) | exact (hQ.dt _ (by omega)).symm
  | exact hQ.it _ (by omega) | exact (hQ.it _ (by omega)).symm
  | exact hQ.pt _ (by omega) | exact (hQ.pt _ (by omega)).symm
  | exact hQ.lt _ (by omega) | exact (hQ.lt _ (by omega)).symm)

theorem FastFrame.refl (le : temp_env) : FastFrame q tb le le := fun _ _ _ _ _ _ => rfl

theorem FastFrame.trans {le1 le2 le3 : temp_env} (h1 : FastFrame q tb le1 le2) (h2 : FastFrame q tb le2 le3) :
    FastFrame q tb le1 le3 := fun y a b c d e => (h2 y a b c d e).trans (h1 y a b c d e)

theorem FastFrame.set {le le' : temp_env} (h : FastFrame q tb le le') {x : ident} (v : Common.Values.val)
    (hx : x = R.v ∨ x = R.d ∨ x = R.i ∨ x = q ∨ ∃ k ≤ 10, x = R.tq tb k) : FastFrame q tb le (PTree.set x v le') := by
  intro y a b c d e
  have hyx : y ≠ x := by
    rintro rfl
    rcases hx with h | h | h | h | ⟨k, hk, h⟩
    · exact a h
    · exact b h
    · exact c h
    · exact d h
    · exact e k hk h
  rw [temps_gso _ _ hyx]; exact h y a b c d e

section
variable {ge : genv} {sr ib : ident}

/-- `d = q[k] - 48;` at `q = nv_inbuf + pos`, loading the byte `b` of `nv_inbuf[pos + k]`. -/
theorem wp_loadQ (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {pos k b : Nat} (hp : pos < 2 ^ 16) (hk : k ≤ 10) (hb : b < 256)
    (hq : PTree.get q le = some (.Vptr E.bIb (Ptrofs.repr (zOfInt pos))))
    (hQ : Q.normal [byteEv ib (pos + k) b] empty_env
      (PTree.set R.d (.Vint (Lib.Integers.Int.sub (ir b) (ir 48))) (PTree.set (R.tq tb k) (.Vint (ir b)) le)) m) :
    Wp Statement.xi ge f (loadQ q tb k) Q empty_env le m := by
  unfold loadQ
  apply wp_seq
  apply wp_seq
  apply wp_skip
  simp only [seqPost, Post.after]
  refine wp_builtin (vargs := [.Vptr E.bIb (Ptrofs.repr (zOfInt (pos + k : Nat)))]) (t := [byteEv ib (pos + k) b])
    (vres := Val.load_result .Mint8unsigned (.Vint (ir b))) (m' := m) ?_ ?_ ?_
  · simp only [Exec.evalExprlist, Exec.evalExpr, Exec.evalLvalue, hq, typeof, Rd.add_pi,
      Rd.ofs_q _ pos k hp (by omega), Exec.cast_pp]
  · exact volatile_load_sem_intro _ _ _ _ _ (volatile_load_vol _ m E.bIb _ ib (.EVint (ir b)) _
      E.volatile_ib E.find_ib (.ev_match_int _))
  simp only [set_opttemp, seqPost, Post.after]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  rw [show Val.load_result .Mint8unsigned (.Vint (ir b)) = .Vint (Lib.Integers.Int.zero_ext (zOfInt 8) (ir b))
    from rfl, Rd.zext8_ir hb]
  simp only [typeof, Rd.sub_bi]
  exact hQ

end

theorem dval_take_succ {rem : List Nat} {k : Nat} (hk : k < rem.length) :
    dval 0 (rem.take (k + 1)) = dval 0 (rem.take k) * 10 + ((rem[k]! : Int) - 48) := by
  rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, dval_snoc, getElem!_pos rem k hk]

section
variable {ge : genv} {sr ib : ident}

/-- The rungs from the test of `q[k]` (`n + k = 10`): the first non-digit `rem[j]`,
`k ≤ j ≤ 10`, sets `i = j` with `v` the value of `rem[0..j)`; eleven digits set `i = 0`.
The trace is the loads of `q[k+1]`, ..., `q[j]` (`pk`). -/
theorem wp_rungIf (E : InEnv ge sr ib) (hQ : QOk q tb) {f : function} {m : mem} {pos : Nat} {rem : List Nat}
    (hp : pos < 2 ^ 16) (hb : ∀ x ≤ 10, rem[x]! < 256 ∧ x < rem.length)
    (n : Nat) : ∀ (k : Nat) {Q : Post} {le : temp_env}, n + k = 10 → 1 ≤ k →
    PTree.get q le = some (.Vptr E.bIb (Ptrofs.repr (zOfInt pos))) →
    PTree.get R.d le = some (.Vint (Lib.Integers.Int.sub (ir rem[k]!) (ir 48))) →
    PTree.get R.v le = some (.Vlong (lr (dval 0 (rem.take k)))) →
    (∀ x < k, Statement.IsDigit rem[x]!) →
    (∀ j le', k ≤ j → j ≤ 10 → (∀ x < j, Statement.IsDigit rem[x]!) → ¬ Statement.IsDigit rem[j]! →
      PTree.get R.i le' = some (.Vlong (lr j)) → PTree.get R.v le' = some (.Vlong (lr (dval 0 (rem.take j)))) →
      FastFrame q tb le le' → Q.normal (pk ib pos rem (k + 1) (j + 1)) empty_env le' m) →
    (∀ le', (∀ x < 11, Statement.IsDigit rem[x]!) → PTree.get R.i le' = some (.Vlong (lr 0)) →
      FastFrame q tb le le' → Q.normal (pk ib pos rem (k + 1) 11) empty_env le' m) →
    Wp Statement.xi ge f (rungIf q tb n k) Q empty_env le m := by
  have hvstep : ∀ {Q : Post} {le : temp_env} {k : Nat} {s : statement}, rem[k]! < 256 →
      PTree.get R.d le = some (.Vint (Lib.Integers.Int.sub (ir rem[k]!) (ir 48))) →
      PTree.get R.v le = some (.Vlong (lr (dval 0 (rem.take k)))) → k < rem.length →
      Wp Statement.xi ge f s Q empty_env
        (PTree.set R.v (.Vlong (lr (dval 0 (rem.take (k + 1))))) le) m →
      Wp Statement.xi ge f (.Ssequence vstep s) Q empty_env le m := by
    intro Q le k s hbk hd hv hkl h
    apply wp_seq; apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
    apply wp_set_eval
    simp only [Exec.evalExpr, hv, hd, typeof, Rd.cast_iul', cop, Rd.mul_ui, Rd.lr_digit _ _ hbk]
    rw [← dval_take_succ hkl]
    simpa only [seqPost, Post.after_nil] using h
  have hseti : ∀ {Q : Post} {le : temp_env} (k : Nat), k ≤ 10 →
      Q.normal E0 empty_env (PTree.set R.i (.Vlong (lr (k : Nat))) le) m →
      Wp Statement.xi ge f (setI k) Q empty_env le m := by
    intro Q le k hk h
    apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, Rd.cast_is, Rd.cast_k k (by omega)]
    exact h
  have htest : ∀ {Q : Post} {le : temp_env} {k : Nat} {s1 s2 : statement}, rem[k]! < 256 →
      PTree.get R.d le = some (.Vint (Lib.Integers.Int.sub (ir rem[k]!) (ir 48))) →
      (¬ Statement.IsDigit rem[k]! → Wp Statement.xi ge f s1 Q empty_env le m) →
      (Statement.IsDigit rem[k]! → Wp Statement.xi ge f s2 Q empty_env le m) →
      Wp Statement.xi ge f (sk (.Sifthenelse gtD s1 s2)) Q empty_env le m := by
    intro Q le k s1 s2 hbk hd h1 h2
    apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
    apply wp_if_eval
    simp only [Exec.evalExpr, hd, typeof, Rd.cast_iui, Rd.gt_uiui, Rd.not_digit_ltu hbk, Rd.bool_val_ofbool_int]
    by_cases hdk : Statement.IsDigit rem[k]!
    · rw [decide_eq_false (by unfold Statement.IsDigit at hdk; omega)]
      exact h2 hdk
    · rw [decide_eq_true (by unfold Statement.IsDigit at hdk; omega)]
      exact h1 hdk
  have hdig' : ∀ {k : Nat}, (∀ x < k, Statement.IsDigit rem[x]!) → Statement.IsDigit rem[k]! →
      ∀ x < k + 1, Statement.IsDigit rem[x]! := by
    intro k h1 h2 x hx
    by_cases h : x < k
    · exact h1 x h
    · rw [show x = k by omega]; exact h2
  induction n with
  | zero =>
    intro k Q le hnk hk1 hq hd hv hdig hT hZ
    obtain rfl : k = 10 := by omega
    obtain ⟨hbk, hkl⟩ := hb 10 (by omega)
    unfold rungIf
    refine htest hbk hd (fun hdk => hseti 10 (by omega) ?_) (fun hdk => hvstep hbk hd hv hkl ?_)
    · have hT' := hT 10 (PTree.set R.i (.Vlong (lr ((10 : Nat) : Int))) le) (Nat.le_refl 10) (by omega) hdig hdk
        (temps_gss _ _ _)
        (by rw [temps_gso _ _ (by qd)]; exact hv) (FastFrame.refl le |>.set _ (.inr (.inr (.inl rfl))))
      rwa [pk_self] at hT'
    · refine hseti 0 (by omega) ?_
      have hZ' := hZ (PTree.set R.i (.Vlong (lr ((0 : Nat) : Int)))
          (PTree.set R.v (.Vlong (lr (dval 0 (rem.take (10 + 1))))) le))
        (hdig' hdig hdk) (temps_gss _ _ _)
        ((FastFrame.refl le |>.set _ (.inl rfl)).set _ (.inr (.inr (.inl rfl))))
      rw [pk_self] at hZ'
      exact hZ'
  | succ n ih =>
    intro k Q le hnk hk1 hq hd hv hdig hT hZ
    obtain ⟨hbk, hkl⟩ := hb k (by omega)
    obtain ⟨hbk1, hkl1⟩ := hb (k + 1) (by omega)
    rw [rungIf]
    refine htest hbk hd (fun hdk => hseti k (by omega) ?_) (fun hdk => hvstep hbk hd hv hkl ?_)
    · have hT' := hT k (PTree.set R.i (.Vlong (lr ((k : Nat) : Int))) le) (Nat.le_refl k) (by omega) hdig hdk
        (temps_gss _ _ _)
        (by rw [temps_gso _ _ (by qd)]; exact hv) (FastFrame.refl le |>.set _ (.inr (.inr (.inl rfl))))
      rwa [pk_self] at hT'
    · apply wp_seq
      refine wp_loadQ E (k := k + 1) hp (by omega) hbk1 (by rw [temps_gso _ _ (by qd)]; exact hq) ?_
      simp only [seqPost]
      have hfr : FastFrame q tb le (PTree.set R.d (.Vint (Lib.Integers.Int.sub (ir rem[k + 1]!) (ir 48)))
          (PTree.set (R.tq tb (k + 1)) (.Vint (ir rem[k + 1]!))
            (PTree.set R.v (.Vlong (lr (dval 0 (rem.take (k + 1))))) le))) :=
        (((FastFrame.refl le).set _ (.inl rfl)).set _ (.inr (.inr (.inr (.inr ⟨k + 1, by omega, rfl⟩))))).set _
          (.inr (.inl rfl))
      refine ih (k + 1) (by omega) (by omega) ?_ (by rw [temps_gss]) ?_ (hdig' hdig hdk) ?_ ?_
      · rw [temps_gso _ _ (by qd), temps_gso _ _ (hQ.tq _ (by omega)), temps_gso _ _ (by qd)]; exact hq
      · rw [temps_gso _ _ (by qd), temps_gso _ _ (hQ.vt _ (by omega)), temps_gss]
      · intro j le' h1 h2 h3 h4 h5 h6 h7
        simp only [Post.after]
        rw [pk_cons ib pos rem (by omega)]
        exact hT j le' (by omega) h2 h3 h4 h5 h6 (hfr.trans h7)
      · intro le' h1 h2 h3
        simp only [Post.after]
        rw [pk_cons ib pos rem (by omega)]
        exact hZ le' h1 h2 (hfr.trans h3)

end

section
variable {ge : genv} {sr ib : ident}

theorem pk01 (ib : ident) (pos : Nat) (rem : List Nat) :
    (show trace from [byteEv ib (pos + 0) rem[0]!]) = pk ib pos rem 0 1 := rfl

/-- `if (i > 0) X` at `i = j`. -/
theorem wp_gtI {f : function} {Q : Post} {le : temp_env} {m : mem} {X : statement} {j : Nat} (hj : j < 2 ^ 31)
    (hi : PTree.get R.i le = some (.Vlong (lr ((j : Nat) : Int))))
    (h1 : 0 < j → Wp Statement.xi ge f X Q empty_env le m) (h0 : j = 0 → Q.normal E0 empty_env le m) :
    Wp Statement.xi ge f (sk (.Sifthenelse gtI X .Sskip)) Q empty_env le m := by
  apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
  apply wp_if_eval
  simp only [Exec.evalExpr, hi, typeof, Rd.gt_si, Rd.gt0_lr (show j < 2 ^ 63 by omega), Rd.bool_val_ofbool_int]
  by_cases h : 0 < j
  · rw [decide_eq_true h]; exact h1 h
  · rw [decide_eq_false h]; apply wp_skip; exact h0 (by omega)

/-- The fast path (`fastP ib tl`, `tl = if (i > 0) X`) from the cursor `(pos, len)` over `rem`.
Taken (`hX`): `rem[0..j)` are digits, `1 ≤ j ≤ 10`, `rem[j]` is not, `pos + j < len`; `X` runs with
`i = j` and `v` their value, after the loads `pk ib pos rem 0 (j + 1)`. Not taken (`hF`): the
statement ends normally after the loads `pk ib pos rem 0 k`, `k ≤ 11`, `pos + k ≤ len`. In both cases
only the fast path's temporaries change (`FastFrame`) and the memory is `m`. -/
theorem wp_fastP (E : InEnv ge sr ib) (hQ : QOk q tb) {f : function} {Q : Post} {le : temp_env} {m : mem} {X : statement}
    {pos len : Nat} {rem : List Nat} (hpl : pos ≤ len) (hl : len ≤ 32768)
    (hb : pos + 11 < len → ∀ x ≤ 10, rem[x]! < 256 ∧ x < rem.length) (hPL : PL le pos len)
    (hX : ∀ j le', 1 ≤ j → j ≤ 10 → pos + j < len → (∀ x < j, Statement.IsDigit rem[x]!) →
      ¬ Statement.IsDigit rem[j]! → PTree.get R.i le' = some (.Vlong (lr ((j : Nat) : Int))) →
      PTree.get R.v le' = some (.Vlong (lr (dval 0 (rem.take j)))) → FastFrame q tb le le' →
      Wp Statement.xi ge f X (Q.after (pk ib pos rem 0 (j + 1))) empty_env le' m)
    (hF : ∀ k le', k ≤ 11 → pos + k ≤ len → FastFrame q tb le le' → Q.normal (pk ib pos rem 0 k) empty_env le' m) :
    Wp Statement.xi ge f (fastP q tb ib (sk (.Sifthenelse gtI X .Sskip))) Q empty_env le m := by
  unfold fastP
  apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
  apply wp_if_eval
  simp only [Exec.evalExpr, hPL.1, hPL.2, typeof, Rd.sub_ss, Rd.ge_si, Rd.ge12_lr hpl (by omega),
    Rd.bool_val_ofbool_int]
  by_cases h12 : 12 ≤ len - pos
  · rw [decide_eq_true h12]
    simp only [ite_true]
    have hb := hb (by omega)
    obtain ⟨hb0, hl0⟩ := hb 0 (by omega)
    obtain ⟨hb1, hl1⟩ := hb 1 (by omega)
    have hp : pos < 2 ^ 16 := by omega
    apply wp_seq
    apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
    apply wp_set_eval
    simp only [Exec.evalExpr, Exec.evalLvalue, lval_ib E, deref_ib, hPL.1, typeof, Rd.add_as, Rd.ofs_pos]
    simp only [seqPost, Post.after_nil]
    have hq : PTree.get q (PTree.set q (.Vptr E.bIb (Ptrofs.repr (zOfInt pos))) le) =
        some (.Vptr E.bIb (Ptrofs.repr (zOfInt pos))) := temps_gss _ _ _
    apply wp_seq
    refine wp_loadQ E (k := 0) hp (by omega) hb0 hq ?_
    simp only [seqPost]
    apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, Rd.cast_iui, Rd.le_uiui, Rd.le9_ltu hb0, Rd.bool_val_ofbool_int]
    have hfr0 : FastFrame q tb le (PTree.set R.d (.Vint (Lib.Integers.Int.sub (ir rem[0]!) (ir 48)))
        (PTree.set (R.tq tb 0) (.Vint (ir rem[0]!)) (PTree.set q (.Vptr E.bIb (Ptrofs.repr (zOfInt pos))) le))) :=
      (((FastFrame.refl le).set _ (.inr (.inr (.inr (.inl rfl))))).set _ (.inr (.inr (.inr (.inr ⟨0, by omega, rfl⟩))))).set _
        (.inr (.inl rfl))
    by_cases hd0 : Statement.IsDigit rem[0]!
    · rw [decide_eq_true (show 48 ≤ rem[0]! ∧ rem[0]! ≤ 57 from hd0)]
      simp only [ite_true]
      apply wp_seq
      apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss, typeof, Rd.cast_iul', Rd.cast_d hb0]
      have e1 : rem.take (0 + 1) = [rem[0]!] := by
        rw [List.take_succ, List.getElem?_eq_getElem hl0, getElem!_pos rem 0 hl0]; rfl
      rw [← e1]
      simp only [seqPost, Post.after_nil]
      apply wp_seq
      refine wp_loadQ E (k := 1) hp (by omega) hb1 ?_ ?_
      · rw [temps_gso _ _ (by qd), temps_gso _ _ (by qd), temps_gso _ _ (by qd)]; exact hq
      simp only [seqPost]
      apply wp_seq
      have hfr1 : FastFrame q tb le (PTree.set R.d (.Vint (Lib.Integers.Int.sub (ir rem[1]!) (ir 48)))
          (PTree.set (R.tq tb 1) (.Vint (ir rem[1]!)) (PTree.set R.v (.Vlong (lr (dval 0 (rem.take (0 + 1)))))
            (PTree.set R.d (.Vint (Lib.Integers.Int.sub (ir rem[0]!) (ir 48)))
              (PTree.set (R.tq tb 0) (.Vint (ir rem[0]!)) (PTree.set q (.Vptr E.bIb (Ptrofs.repr (zOfInt pos))) le)))))) :=
        ((hfr0.set _ (.inl rfl)).set _ (.inr (.inr (.inr (.inr ⟨1, by omega, rfl⟩))))).set _ (.inr (.inl rfl))
      refine wp_rungIf E hQ hp hb 9 1 (by omega) (by omega) ?_ (by rw [temps_gss]) ?_ ?_ ?_ ?_
      · rw [temps_gso _ _ (by qd), temps_gso _ _ (by qd), temps_gso _ _ (by qd),
          temps_gso _ _ (by qd), temps_gso _ _ (by qd)]; exact hq
      · rw [temps_gso _ _ (by qd), temps_gso _ _ (by qd), temps_gss]
      · intro x hx; rw [show x = 0 by omega]; exact hd0
      · intro j le' h1 h2 h3 h4 h5 h6 h7
        simp only [seqPost]
        refine wp_gtI (j := j) (by omega) h5 (fun _ => ?_) (fun h => absurd h (by omega))
        have hX' := hX j le' (by omega) h2 (by omega) h3 h4 h5 h6 (hfr1.trans h7)
        rw [← pk_append ib pos rem (b := 2) (by omega) (by omega), ← pk_append ib pos rem (a := 0) (b := 1) (c := 2)
          (by omega) (by omega)] at hX'
        rw [← Post.after_after, ← Post.after_after] at hX'
        exact hX'
      · intro le' h1 h2 h3
        simp only [seqPost]
        refine wp_gtI (j := 0) (by omega) h2 (fun h => absurd h (by omega)) (fun _ => ?_)
        have hF' := hF 11 le' (by omega) (by omega) (hfr1.trans h3)
        rw [← pk_append ib pos rem (b := 2) (by omega) (by omega), ← pk_append ib pos rem (a := 0) (b := 1) (c := 2)
          (by omega) (by omega)] at hF'
        exact hF'
    · rw [decide_eq_false (show ¬ (48 ≤ rem[0]! ∧ rem[0]! ≤ 57) from hd0)]
      simp only [Bool.false_eq_true, ite_false]
      apply wp_skip
      exact hF 1 _ (by omega) (by omega) hfr0
  · rw [decide_eq_false h12]
    simp only [Bool.false_eq_true, ite_false]
    apply wp_skip
    rw [← pk_self ib pos rem 0]
    exact hF 0 le (by omega) (by omega) (FastFrame.refl le)


/-- `wp_fastP` for `fastP0` (no tail, `nv_read_edges`): taken (`hX`), the statement ends with
`i = j` and `v` the value of the digits, after the loads `pk ib pos rem 0 (j + 1)`; not taken
(`hF`), it ends with `i = 0` (given `i = 0` on entry) after the loads `pk ib pos rem 0 k`. -/
theorem wp_fastP0 (E : InEnv ge sr ib) (hQ : QOk q tb) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {pos len : Nat} {rem : List Nat} (hpl : pos ≤ len) (hl : len ≤ 32768)
    (hb : pos + 11 < len → ∀ x ≤ 10, rem[x]! < 256 ∧ x < rem.length) (hPL : PL le pos len)
    (hi0 : PTree.get R.i le = some (.Vlong (lr ((0 : Nat) : Int))))
    (hX : ∀ j le', 1 ≤ j → j ≤ 10 → pos + j < len → (∀ x < j, Statement.IsDigit rem[x]!) →
      ¬ Statement.IsDigit rem[j]! → PTree.get R.i le' = some (.Vlong (lr ((j : Nat) : Int))) →
      PTree.get R.v le' = some (.Vlong (lr (dval 0 (rem.take j)))) → FastFrame q tb le le' →
      Q.normal (pk ib pos rem 0 (j + 1)) empty_env le' m)
    (hF : ∀ k le', k ≤ 11 → pos + k ≤ len → FastFrame q tb le le' →
      PTree.get R.i le' = some (.Vlong (lr ((0 : Nat) : Int))) → Q.normal (pk ib pos rem 0 k) empty_env le' m) :
    Wp Statement.xi ge f (fastP0 q tb ib) Q empty_env le m := by
  unfold fastP0
  apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
  apply wp_if_eval
  simp only [Exec.evalExpr, hPL.1, hPL.2, typeof, Rd.sub_ss, Rd.ge_si, Rd.ge12_lr hpl (by omega),
    Rd.bool_val_ofbool_int]
  by_cases h12 : 12 ≤ len - pos
  · rw [decide_eq_true h12]
    simp only [ite_true]
    have hb := hb (by omega)
    obtain ⟨hb0, hl0⟩ := hb 0 (by omega)
    obtain ⟨hb1, hl1⟩ := hb 1 (by omega)
    have hp : pos < 2 ^ 16 := by omega
    apply wp_seq
    apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
    apply wp_set_eval
    simp only [Exec.evalExpr, Exec.evalLvalue, lval_ib E, deref_ib, hPL.1, typeof, Rd.add_as, Rd.ofs_pos]
    simp only [seqPost, Post.after_nil]
    have hq : PTree.get q (PTree.set q (.Vptr E.bIb (Ptrofs.repr (zOfInt pos))) le) =
        some (.Vptr E.bIb (Ptrofs.repr (zOfInt pos))) := temps_gss _ _ _
    apply wp_seq
    refine wp_loadQ E (k := 0) hp (by omega) hb0 hq ?_
    simp only [seqPost]
    apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, Rd.cast_iui, Rd.le_uiui, Rd.le9_ltu hb0, Rd.bool_val_ofbool_int]
    have hfr0 : FastFrame q tb le (PTree.set R.d (.Vint (Lib.Integers.Int.sub (ir rem[0]!) (ir 48)))
        (PTree.set (R.tq tb 0) (.Vint (ir rem[0]!)) (PTree.set q (.Vptr E.bIb (Ptrofs.repr (zOfInt pos))) le))) :=
      (((FastFrame.refl le).set _ (.inr (.inr (.inr (.inl rfl))))).set _ (.inr (.inr (.inr (.inr ⟨0, by omega, rfl⟩))))).set _
        (.inr (.inl rfl))
    by_cases hd0 : Statement.IsDigit rem[0]!
    · rw [decide_eq_true (show 48 ≤ rem[0]! ∧ rem[0]! ≤ 57 from hd0)]
      simp only [ite_true]
      apply wp_seq
      apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss, typeof, Rd.cast_iul', Rd.cast_d hb0]
      have e1 : rem.take (0 + 1) = [rem[0]!] := by
        rw [List.take_succ, List.getElem?_eq_getElem hl0, getElem!_pos rem 0 hl0]; rfl
      rw [← e1]
      simp only [seqPost, Post.after_nil]
      apply wp_seq
      refine wp_loadQ E (k := 1) hp (by omega) hb1 ?_ ?_
      · rw [temps_gso _ _ (by qd), temps_gso _ _ (by qd), temps_gso _ _ (by qd)]; exact hq
      simp only [seqPost]
      have hfr1 : FastFrame q tb le (PTree.set R.d (.Vint (Lib.Integers.Int.sub (ir rem[1]!) (ir 48)))
          (PTree.set (R.tq tb 1) (.Vint (ir rem[1]!)) (PTree.set R.v (.Vlong (lr (dval 0 (rem.take (0 + 1)))))
            (PTree.set R.d (.Vint (Lib.Integers.Int.sub (ir rem[0]!) (ir 48)))
              (PTree.set (R.tq tb 0) (.Vint (ir rem[0]!)) (PTree.set q (.Vptr E.bIb (Ptrofs.repr (zOfInt pos))) le)))))) :=
        ((hfr0.set _ (.inl rfl)).set _ (.inr (.inr (.inr (.inr ⟨1, by omega, rfl⟩))))).set _ (.inr (.inl rfl))
      refine wp_rungIf E hQ hp hb 9 1 (by omega) (by omega) ?_ (by rw [temps_gss]) ?_ ?_ ?_ ?_
      · rw [temps_gso _ _ (by qd), temps_gso _ _ (by qd), temps_gso _ _ (by qd),
          temps_gso _ _ (by qd), temps_gso _ _ (by qd)]; exact hq
      · rw [temps_gso _ _ (by qd), temps_gso _ _ (by qd), temps_gss]
      · intro x hx; rw [show x = 0 by omega]; exact hd0
      · intro j le' h1 h2 h3 h4 h5 h6 h7
        have hX' := hX j le' (by omega) h2 (by omega) h3 h4 h5 h6 (hfr1.trans h7)
        rw [← pk_append ib pos rem (b := 2) (by omega) (by omega), ← pk_append ib pos rem (a := 0) (b := 1) (c := 2)
          (by omega) (by omega)] at hX'
        exact hX'
      · intro le' h1 h2 h3
        have hF' := hF 11 le' (by omega) (by omega) (hfr1.trans h3) h2
        rw [← pk_append ib pos rem (b := 2) (by omega) (by omega), ← pk_append ib pos rem (a := 0) (b := 1) (c := 2)
          (by omega) (by omega)] at hF'
        exact hF'
    · rw [decide_eq_false (show ¬ (48 ≤ rem[0]! ∧ rem[0]! ≤ 57) from hd0)]
      simp only [Bool.false_eq_true, ite_false]
      apply wp_skip
      exact hF 1 _ (by omega) (by omega) hfr0
        (by rw [temps_gso _ _ (by qd), temps_gso _ _ (by qd), temps_gso _ _ (by qd)]; exact hi0)
  · rw [decide_eq_false h12]
    simp only [Bool.false_eq_true, ite_false]
    apply wp_skip
    rw [← pk_self ib pos rem 0]
    exact hF 0 le (by omega) (by omega) (FastFrame.refl le) hi0


/-- `if (i > 0) X else Y` at `i = j`. -/
theorem wp_gtIE {f : function} {Q : Post} {le : temp_env} {m : mem} {X Y : statement} {j : Nat} (hj : j < 2 ^ 31)
    (hi : PTree.get R.i le = some (.Vlong (lr ((j : Nat) : Int))))
    (h1 : 0 < j → Wp Statement.xi ge f X Q empty_env le m) (h0 : j = 0 → Wp Statement.xi ge f Y Q empty_env le m) :
    Wp Statement.xi ge f (sk (.Sifthenelse gtI X Y)) Q empty_env le m := by
  apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
  apply wp_if_eval
  simp only [Exec.evalExpr, hi, typeof, Rd.gt_si, Rd.gt0_lr (show j < 2 ^ 63 by omega), Rd.bool_val_ofbool_int]
  by_cases h : 0 < j
  · rw [decide_eq_true h]; exact h1 h
  · rw [decide_eq_false h]; exact h0 (by omega)

end

/-! ## The number the fast path takes -/

theorem getElem!_append_left' {l1 l2 : List Nat} {y : Nat} (h : y < l1.length) : (l1 ++ l2)[y]! = l1[y]! := by
  rw [getElem!_pos (l1 ++ l2) y (by simp; omega), getElem!_pos l1 y h, List.getElem_append_left h]

theorem getElem!_append_right' {l1 l2 : List Nat} {y : Nat} (h : l1.length ≤ y) (h2 : y - l1.length < l2.length) :
    (l1 ++ l2)[y]! = l2[y - l1.length]! := by
  rw [getElem!_pos (l1 ++ l2) y (by simp; omega), getElem!_pos l2 _ h2, List.getElem_append_right h]

/-- A text whose first `j ≥ 1` bytes are digits and whose byte `j` is not: the only number
`nv_read` can consume from it is the value of those digits, leaving the text after byte `j`. -/
theorem consumes_fast {x : Int} {rem rem' : List Nat} {j : Nat} (hx : Consumes x rem rem')
    (hj1 : 1 ≤ j) (hjl : j < rem.length) (hdig : ∀ y < j, Statement.IsDigit rem[y]!)
    (hnd : ¬ Statement.IsDigit rem[j]!) :
    x = dval 0 (rem.take j) ∧ rem' = rem.drop (j + 1) := by
  obtain ⟨tok, ⟨sp, sg, ds, rfl, hsp, hsg, hds, hdsd, rfl⟩, hafter⟩ := hx
  obtain ⟨after, hrem, hafter'⟩ : ∃ after, rem = sp ++ sg ++ ds ++ after ∧
      ((∃ c', after = c' :: rem' ∧ ¬ Statement.IsDigit c') ∨ (after = [] ∧ rem' = [])) := by
    rcases hafter with ⟨c', h, hc'⟩ | ⟨h, h'⟩
    · exact ⟨c' :: rem', h, .inl ⟨c', rfl, hc'⟩⟩
    · exact ⟨[], by simp [h], .inr ⟨rfl, h'⟩⟩
  have hd0 := hdig 0 (by omega)
  have hsp0 : sp = [] := by
    cases sp with
    | nil => rfl
    | cons s sp' =>
      exfalso
      have : rem[0]! = s := by rw [hrem]; simp
      have hs := hsp s (by simp)
      rw [this] at hd0; unfold Statement.IsSpace at hs; unfold Statement.IsDigit at hd0; omega
  subst hsp0
  have hsg0 : sg = [] := by
    rcases hsg with h | h | h
    · exact h
    · exfalso; subst h
      have : rem[0]! = 43 := by rw [hrem]; simp
      rw [this] at hd0; unfold Statement.IsDigit at hd0; omega
    · exfalso; subst h
      have : rem[0]! = 45 := by rw [hrem]; simp
      rw [this] at hd0; unfold Statement.IsDigit at hd0; omega
  subst hsg0
  simp only [List.nil_append] at hrem
  have hlen : ds.length = j := by
    rcases Nat.lt_trichotomy ds.length j with hlt | heq | hgt
    · exfalso
      have hal : 0 < after.length := by
        have : rem.length = ds.length + after.length := by rw [hrem]; simp
        omega
      have hy := hdig ds.length hlt
      rw [hrem, getElem!_append_right' (Nat.le_refl _) (by simpa using hal)] at hy
      rcases hafter' with ⟨c', rfl, hc'⟩ | ⟨rfl, -⟩
      · simp at hy; exact hc' hy
      · simp at hal
    · exact heq
    · exfalso; apply hnd
      rw [hrem, getElem!_append_left' hgt, getElem!_pos ds j hgt]
      exact hdsd _ (List.getElem_mem hgt)
  have hds' : ds = rem.take j := by rw [hrem, ← hlen]; simp
  have haft : after = rem.drop j := by rw [hrem, ← hlen]; simp
  refine ⟨?_, ?_⟩
  · rw [if_neg (by qd), digitsValue_dval ds hdsd, hds']
  · rcases hafter' with ⟨c', rfl, -⟩ | ⟨rfl, -⟩
    · rw [← List.drop_drop, ← haft]; rfl
    · have : rem.length = ds.length := by rw [hrem]; simp
      omega

end NautyVerified.Proofs.IO
