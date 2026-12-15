import NautyVerified.Proofs.Harness.PartC

/-!
# The harness's output

The output threads `op`, the number of bytes waiting in `nv_outbuf`.
`OutAt ob t bs P`: the trace `t` appends the bytes `bs` from nothing pending
and leaves `P` pending (`IO.Appends`). `wp_putopG`, `wp_putopW`,
`wp_putintsG`: `op = nv_put(op, x)` and `op = nv_put_ints(op, p, n)` extend
it; `wp_flushOutG`: `nv_flush(op)` writes out what is pending. `wp_wordsOut`:
the loop over the `m * n` words of `canong` writes them as signed `long`s.
`wp_stats`: the statistics block writes the counters as their C types hold
them (`Statement.asInt`, `Statement.asLong`), flushes, and `main` returns 0,
freeing `stats`.
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk longs)
open NautyVerified.Proofs.Search (Writes)
open NautyVerified.Proofs.IO (Appends putMax lineD)

/-- The output so far: `t` appends `bs` from nothing pending and leaves `P`
(bytes, at most `putMax` of them) pending in `ob`. -/
def OutAt (ob : ident) (t : trace) (bs P : List Nat) : Prop :=
  Appends ob t [] bs P ∧ P.length ≤ putMax ∧ ∀ b ∈ P, b < 256

theorem OutAt.start (ob : ident) : OutAt ob E0 [] [] :=
  ⟨IO.Appends.nil _ _, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩

theorem OutAt.step {ob : ident} {t t' : trace} {bs bs' P P' : List Nat} (h : OutAt ob t bs P)
    (h' : Appends ob t' P bs' P') (hP' : P'.length ≤ putMax) (hb : ∀ b ∈ bs', b < 256) :
    OutAt ob (t ++ t') (bs ++ bs') P' :=
  ⟨h.1.append h', hP', h'.emits.bytes (by have := h.2.1; unfold putMax at this; omega) h.2.2 hb⟩

section
variable {ge : genv} (io : PutEnv ge)

/-- `op = nv_put(op, a)` through the temporary `tmp`, for a `long` value `lr x`. -/
theorem wp_putopG {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} (tmp op : ident)
    {a : expr} {x : Int} {t₀ : trace} {bs P : List Nat} (he : PTree.get io.idPut e = none)
    (ha : Exec.evalExprlist ge e le m [.Etempvar op tint, a] [tint, tlong] =
      some [.Vint (ir P.length), .Vlong (lr x)])
    (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63) (hO : OutAt io.ob t₀ bs P)
    (hQ : ∀ t P', OutAt io.ob (t₀ ++ t) (bs ++ lineD x) P' →
      Q.normal t e (PTree.set op (.Vint (ir P'.length)) (PTree.set tmp (.Vint (ir P'.length)) le)) m) :
    Wp Statement.xi ge f (.Ssequence (sk (.Scall (some tmp) (.Evar io.idPut (tfun [tint, tlong] tint))
      [.Etempvar op tint, a])) (.Sset op (.Etempvar tmp tint))) Q e le m := by
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_putG io tmp he ha hO.2.1 hx1 hx2 hO.2.2 fun t P' hP' hap => ?_
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, append_E0]
  exact hQ t P' (hO.step hap hP' (IO.lineD_lt x))

/-- `op = nv_put(op, a)` for any `long` value `w`, written as its signed value. -/
theorem wp_putopW {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} (tmp op : ident)
    {a : expr} {w : Lib.Integers.int64} {t₀ : trace} {bs P : List Nat} (he : PTree.get io.idPut e = none)
    (ha : Exec.evalExprlist ge e le m [.Etempvar op tint, a] [tint, tlong] =
      some [.Vint (ir P.length), .Vlong w]) (hO : OutAt io.ob t₀ bs P)
    (hQ : ∀ t P', OutAt io.ob (t₀ ++ t) (bs ++ lineD (intOfZ (Lib.Integers.Int64.signed w))) P' →
      Q.normal t e (PTree.set op (.Vint (ir P'.length)) (PTree.set tmp (.Vint (ir P'.length)) le)) m) :
    Wp Statement.xi ge f (.Ssequence (sk (.Scall (some tmp) (.Evar io.idPut (tfun [tint, tlong] tint))
      [.Etempvar op tint, a])) (.Sset op (.Etempvar tmp tint))) Q e le m := by
  obtain ⟨h1, h2⟩ := signed_range w
  exact wp_putopG io tmp op he (by rw [ha, lr_signed]) h1 h2 hO hQ

/-- `op = nv_put_ints(op, p, n)` through the temporary `tmp`, for the array `o`. -/
theorem wp_putintsG {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} (tmp op p n : ident)
    {b : block} {N : Nat} {o : Array Nat} {t₀ : trace} {bs P : List Nat}
    (he : PTree.get io.idPutInts e = none)
    (hop : PTree.get op le = some (.Vint (ir P.length)))
    (hp : PTree.get p le = some (.Vptr b Ptrofs.zero))
    (hn : PTree.get n le = some (.Vint (ir N))) (hN : N < 2147483648)
    (hos : ∀ j < N, o[j]! < 2147483648)
    (harr : ArrayAt m .Mint32 b 0 (ints o) N) (hO : OutAt io.ob t₀ bs P)
    (hpis : IO.PisOk m io.bPis) (hne : b ≠ io.bPis)
    (hQ : ∀ t P' m', OutAt io.ob (t₀ ++ t) (bs ++ ((List.range N).map fun j => ((o[j]! : Nat) : Int)).flatMap lineD) P' →
      Unch m m' (· = io.bPis) → (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) →
      (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p) → IO.PisOk m' io.bPis →
      Q.normal t e (PTree.set op (.Vint (ir P'.length)) (PTree.set tmp (.Vint (ir P'.length)) le)) m') :
    Wp Statement.xi ge f (.Ssequence (sk (.Scall (some tmp)
      (.Evar io.idPutInts (tfun [tint, tptr tint, tlong] tint))
      [.Etempvar op tint, .Etempvar p (tptr tint), .Etempvar n tint])) (.Sset op (.Etempvar tmp tint)))
      Q e le m := by
  have hxs : ((List.range N).map fun j => ((o[j]! : Nat) : Int)).length = N := by simp
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_putIntsG io tmp (b := b) (ofs := Ptrofs.zero)
    (xs := (List.range N).map fun j => ((o[j]! : Nat) : Int)) he
    (by
      simp only [Exec.evalExprlist, Exec.evalExpr, hop, hp, hn, typeof, cop, hxs,
        cast_int_long_ir (a := N) ⟨by omega, by omega⟩])
    hO.2.1 (by omega) hO.2.2
    (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have := hos j (List.mem_range.1 hj)
      omega)
    (by
      rw [hxs]
      refine harr.congr fun j hj => ?_
      simp [ints, List.getElem!_eq_getElem?_getD, hj]) hpis hne
    fun t P' m' hP' hap hu hv hp hpis' => ?_
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, append_E0]
  exact hQ t P' m' (hO.step hap hP' (IO.flatMap_lineD_lt _)) hu hv hp hpis'

/-- `nv_flush(op)`: the output so far becomes a flushed segment. -/
theorem wp_flushOutG {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} (op : ident)
    {t₀ : trace} {bs P : List Nat} (he : PTree.get io.idFlush e = none)
    (hop : PTree.get op le = some (.Vint (ir P.length))) (hO : OutAt io.ob t₀ bs P)
    (hQ : ∀ t, Appends io.ob (t₀ ++ t) [] bs [] → Q.normal t e le m) :
    Wp Statement.xi ge f (.Scall none (.Evar io.idFlush (tfun [tint] .Tvoid)) [.Etempvar op tint])
      Q e le m := by
  refine wp_flushG io he (by simp only [Exec.evalExprlist, Exec.evalExpr, hop, typeof, cop])
    hO.2.1 hO.2.2 fun t hap => hQ t ?_
  have := hO.1.append hap
  rwa [List.append_nil] at this

end

/-- The body of `cgOut`. -/
abbrev cgBody : statement :=
  putop (idOf 721)
    (.Ecast (.Ederef (.Ebinop .Oadd (pl dense.id.canong) (tv dense.id.i) (tptr tulong)) tulong) tlong)

theorem cgOut_eq :
    .Ssequence (sk (.Sset dense.id.i (ci 0 tint))) cgOut =
      forT dense.id.i (.Ebinop .Omul (tv dense.id.m) (tv dense.id.n) tint) cgBody := rfl

theorem wp_wordsOut {Q : Post} {e : env} {le : temp_env} {m : mem} {b : block} {Mw N : Nat}
    (cw : Nat → Lib.Integers.int64) (hT : Mw * N < 2147483648)
    (hp : PTree.get dense.id.canong le = some (.Vptr b Ptrofs.zero))
    (hmv : PTree.get dense.id.m le = some (.Vint (ir Mw)))
    (hn : PTree.get dense.id.n le = some (.Vint (ir N)))
    (harr : ArrayAt m .Mint64 b 0 (longs cw) (Mw * N)) (hw : PTree.get dense.id.nv_put e = none)
    {t₀ : trace} {bs P : List Nat} (hop : PTree.get dense.id.op le = some (.Vint (ir P.length)))
    (hO : OutAt dense.id.nv_outbuf t₀ bs P)
    (hQ : ∀ t le' P', OutAt dense.id.nv_outbuf (t₀ ++ t)
        (bs ++ ((List.range (Mw * N)).map fun j => (bv64 (cw j)).toInt).flatMap lineD) P' →
      PTree.get dense.id.op le' = some (.Vint (ir P'.length)) →
      (∀ x, x ≠ dense.id.i → x ≠ dense.id.op → x ≠ idOf 721 → PTree.get x le' = PTree.get x le) →
      Q.normal t e le' m) :
    Wp Statement.xi ge dense.fn.main
      (forT dense.id.i (.Ebinop .Omul (tv dense.id.m) (tv dense.id.n) tint) cgBody) Q e le m := by
  let Inv := fun (k : Nat) (t : trace) (le' : temp_env) (m' : mem) =>
    k ≤ Mw * N ∧ PTree.get dense.id.i le' = some (.Vint (ir k)) ∧ m' = m ∧
    (∃ P', OutAt dense.id.nv_outbuf (t₀ ++ t)
      (bs ++ ((List.range k).map fun j => (bv64 (cw j)).toInt).flatMap lineD) P' ∧
      PTree.get dense.id.op le' = some (.Vint (ir P'.length))) ∧
    ∀ x, x ≠ dense.id.i → x ≠ dense.id.op → x ≠ idOf 721 → PTree.get x le' = PTree.get x le
  refine wp_forT (Inv := Inv) dense.id.i _ _ (Mw * N) hT ?_ ?_ ?_ ?_
  · rintro k t le' m' ⟨hk, hi, -, -, ho⟩
    refine ⟨hk, hi, ?_, rfl⟩
    simp only [Exec.evalExpr, tv]
    rw [ho _ (by decide) (by decide) (by decide), ho _ (by decide) (by decide) (by decide), hmv, hn]
    simp only [typeof, cop, ir_mul]
    push_cast; rfl
  · refine ⟨Nat.zero_le _, temps_gss _ _ _, rfl, ⟨P, ?_, by rw [temps_gso _ _ (by decide)]; exact hop⟩,
      fun x h1 _ _ => temps_gso _ _ h1⟩
    simp only [List.range_zero, List.map_nil, List.flatMap_nil, List.append_nil]
    first | exact hO | exact (append_E0 t₀).symm ▸ hO
  · rintro k t le' m' hk ⟨-, hi, rfl, ⟨P1, hO1, hop1⟩, ho⟩
    have hpk := Set.eval_word (e := e) harr (by omega) dense.id.canong
      (by rw [ho _ (by decide) (by decide) (by decide)]; exact hp) (tv dense.id.i) k hk hi rfl
    refine wp_putopW putDense (idOf 721) dense.id.op (w := cw k) hw ?_ hO1 fun t' P' hO' => ?_
    · simp only [Exec.evalExprlist]
      rw [show Exec.evalExpr ge e le' m'
        (.Ecast (.Ederef (.Ebinop .Oadd (pl dense.id.canong) (tv dense.id.i) (tptr tulong)) tulong) tlong) =
          some (.Vlong (cw k)) by
        rw [Exec.evalExpr, hpk]; rfl]
      simp only [Exec.evalExpr, hop1, typeof, cop]
      rfl
    · refine ⟨by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hi, by omega,
        temps_gss _ _ _, rfl, ⟨P', ?_, by rw [temps_gso _ _ (by decide), temps_gss]⟩,
        fun x h1 h2 h3 => by rw [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3, ho x h1 h2 h3]⟩
      rw [List.range_succ, List.map_append, List.flatMap_append, ← List.append_assoc,
        ← trace_append_assoc]
      have hO'' : OutAt dense.id.nv_outbuf _ _ _ := hO'
      rw [intOfZ_Int64_signed] at hO''
      simpa using hO''
  · rintro t le' m' ⟨-, -, rfl, ⟨P', hO', hop'⟩, ho⟩
    exact hQ t le' P' hO' hop' ho

end NautyVerified.Proofs.Harness
namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Source NautyVerified.Word NautyVerified.Spec
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Events CompCert4Lean.Common.AST
open NautyVerified.Proofs.Set (sk longs)
open NautyVerified.Proofs.IO (Appends lineD)

set_option maxRecDepth 100000 in
theorem lval_numorbits (b : block) :
  Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.numorbits (.Vptr b Ptrofs.zero) =
    some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 12)), .Full) := rfl
kernel_rfl ofs_numorbits : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 12))) = zOfInt 12
set_option maxRecDepth 100000 in
theorem lval_numgenerators (b : block) :
  Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.numgenerators (.Vptr b Ptrofs.zero) =
    some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 16)), .Full) := rfl
kernel_rfl ofs_numgenerators : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 16))) = zOfInt 16
set_option maxRecDepth 100000 in
theorem lval_errstatus (b : block) :
  Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.errstatus (.Vptr b Ptrofs.zero) =
    some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 20)), .Full) := rfl
kernel_rfl ofs_errstatus : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 20))) = zOfInt 20
set_option maxRecDepth 100000 in
theorem lval_numnodes (b : block) :
  Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.numnodes (.Vptr b Ptrofs.zero) =
    some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 24)), .Full) := rfl
kernel_rfl ofs_numnodes : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 24))) = zOfInt 24
set_option maxRecDepth 100000 in
theorem lval_numbadleaves (b : block) :
  Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.numbadleaves (.Vptr b Ptrofs.zero) =
    some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 32)), .Full) := rfl
kernel_rfl ofs_numbadleaves : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 32))) = zOfInt 32
set_option maxRecDepth 100000 in
theorem lval_maxlevel (b : block) :
  Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.maxlevel (.Vptr b Ptrofs.zero) =
    some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 40)), .Full) := rfl
kernel_rfl ofs_maxlevel : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 40))) = zOfInt 40
set_option maxRecDepth 100000 in
theorem lval_tctotal (b : block) :
  Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.tctotal (.Vptr b Ptrofs.zero) =
    some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 48)), .Full) := rfl
kernel_rfl ofs_tctotal : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 48))) = zOfInt 48
set_option maxRecDepth 100000 in
theorem lval_canupdates (b : block) :
  Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.canupdates (.Vptr b Ptrofs.zero) =
    some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 56)), .Full) := rfl
kernel_rfl ofs_canupdates : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 56))) = zOfInt 56

/-- Reading a member of the local `stats`. -/
theorem eval_stats {ge : genv} {e : env} {le : temp_env} {m : mem} {bst : block} {f : Common.AST.ident} {ty : type}
    {chunk : Common.AST.memory_chunk} {o : Int} {v : val}
    (he : PTree.get dense.id.stats e = some (bst, Tstruct dense.id.«_1024» noattr))
    (hl : Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) f (.Vptr bst Ptrofs.zero) =
      some (bst, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt o)), .Full))
    (ho : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt o))) = zOfInt o)
    (hmode : access_mode ty = .By_value chunk)
    (hv : Mem.load chunk m bst (zOfInt o) = some v) :
    Exec.evalExpr ge e le m (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) f ty) =
      some v := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, he, ite_true]
  simp only [Exec.derefLoc, typeof,
    show access_mode (Tstruct dense.id.«_1024» noattr) = .By_copy from rfl, hl]
  rw [hmode]
  show Mem.load _ _ _ _ = _
  rw [ho, hv]

/-- An `int` member of `statsblk`, cast to `long`, is written as `asInt`. -/
theorem write_ir (v : Nat) :
    intOfZ (Lib.Integers.Int64.signed (Cfrontend.Cop.cast_int_long .Signed (ir v))) =
      Statement.asInt v := by
  show intOfZ (Lib.Integers.Int64.signed (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir v)))) = _
  rw [intOfZ_Int64_signed, bv64_repr, intOfZ_Int_signed, bv32_ir, BitVec.toInt_ofInt,
    Statement.asInt, BitVec.ofInt_natCast]
  have h1 := BitVec.toInt_lt (x := BitVec.ofNat 32 v)
  have h2 := BitVec.le_toInt (x := BitVec.ofNat 32 v)
  apply Int.bmod_eq_of_le <;> simp at h1 h2 <;> omega

/-- An `unsigned long` member of `statsblk`, cast to `long`, is written as `asLong`. -/
theorem write_lr (v : Nat) :
    intOfZ (Lib.Integers.Int64.signed (lr v)) = Statement.asLong v := by
  rw [intOfZ_Int64_signed, bv64_repr, intOfZ_zOfInt, Statement.asLong, BitVec.ofInt_natCast]

/-- `op = nv_put(op, b)` through `tmp`, for a `PutEnv`'s `nv_put`. -/
abbrev putop' {ge : genv} (io : PutEnv ge) (tmp : ident) (b : expr) : statement :=
  .Ssequence (sk (.Scall (some tmp) (.Evar io.idPut (tfun [tint, tlong] tint)) [tv dense.id.op, b]))
    (.Sset dense.id.op (.Etempvar tmp tint))

/-- Where `statsblk`'s members lie, in a program's composite environment. -/
structure StatsLay (ge : genv) : Prop where
  numorbits : ∀ b, Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.numorbits
    (.Vptr b Ptrofs.zero) = some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 12)), .Full)
  numgenerators : ∀ b, Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.numgenerators
    (.Vptr b Ptrofs.zero) = some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 16)), .Full)
  errstatus : ∀ b, Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.errstatus
    (.Vptr b Ptrofs.zero) = some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 20)), .Full)
  numnodes : ∀ b, Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.numnodes
    (.Vptr b Ptrofs.zero) = some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 24)), .Full)
  numbadleaves : ∀ b, Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.numbadleaves
    (.Vptr b Ptrofs.zero) = some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 32)), .Full)
  maxlevel : ∀ b, Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.maxlevel
    (.Vptr b Ptrofs.zero) = some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 40)), .Full)
  tctotal : ∀ b, Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.tctotal
    (.Vptr b Ptrofs.zero) = some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 48)), .Full)
  canupdates : ∀ b, Exec.lvalOfField ge (Tstruct dense.id.«_1024» noattr) dense.id.canupdates
    (.Vptr b Ptrofs.zero) = some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 56)), .Full)

theorem statsLay_dense : StatsLay ge :=
  ⟨lval_numorbits, lval_numgenerators, lval_errstatus, lval_numnodes, lval_numbadleaves,
    lval_maxlevel, lval_tctotal, lval_canupdates⟩

set_option maxRecDepth 100000 in
open NautyVerified.Proofs.Search (FieldAt) in
/-- The statistics block, the flush and `return 0`, in any program and local
environment holding `stats`, with `op` holding the pending count. -/
theorem wp_statsG {ge : genv} (io : PutEnv ge) (L : StatsLay ge) {f : function}
    (hret : f.fn_return = tint) {Q : Post} {e : env} {le : temp_env} {m : mem} {bst : block}
    {no ng nn nb ml tc cu : Nat}
    (he : PTree.get dense.id.stats e = some (bst, Tstruct dense.id.«_1024» noattr))
    (hw : PTree.get io.idPut e = none) (hf : PTree.get io.idFlush e = none)
    (hno : FieldAt m .Mint32 bst 12 (.Vint (ir no))) (hng : FieldAt m .Mint32 bst 16 (.Vint (ir ng)))
    (her : FieldAt m .Mint32 bst 20 (.Vint (ir 0)))
    (hnn : FieldAt m .Mint64 bst 24 (.Vlong (lr nn))) (hnb : FieldAt m .Mint64 bst 32 (.Vlong (lr nb)))
    (hml : FieldAt m .Mint32 bst 40 (.Vint (ir ml)))
    (htc : FieldAt m .Mint64 bst 48 (.Vlong (lr tc))) (hcu : FieldAt m .Mint64 bst 56 (.Vlong (lr cu)))
    (hfl : ∃ m', Mem.free_list m (blocks_of_env ge e) = some m')
    {t₀ : trace} {bs P : List Nat} (hop : PTree.get dense.id.op le = some (.Vint (ir P.length)))
    (hO : OutAt io.ob t₀ bs P)
    (hQ : ∀ t m', Appends io.ob (t₀ ++ t) [] (bs ++ [5, Statement.asInt no, Statement.asInt ng,
      Statement.asLong nn, Statement.asLong nb, Statement.asInt ml, Statement.asLong tc,
      Statement.asLong cu, 0].flatMap lineD) [] → Q.ret t (.Vint (ir 0)) m') :
    Wp Statement.xi ge f
      (.Ssequence (putop' io (idOf 722) (ci 5 tint))
      (.Ssequence (putop' io (idOf 723)
        (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numorbits tint))
      (.Ssequence (putop' io (idOf 724)
        (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numgenerators tint))
      (.Ssequence (putop' io (idOf 725)
        (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numnodes tulong) tlong))
      (.Ssequence (putop' io (idOf 726)
        (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.numbadleaves tulong) tlong))
      (.Ssequence (putop' io (idOf 727)
        (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.maxlevel tint))
      (.Ssequence (putop' io (idOf 728)
        (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.tctotal tulong) tlong))
      (.Ssequence (putop' io (idOf 729)
        (.Ecast (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.canupdates tulong) tlong))
      (.Ssequence (putop' io (idOf 730)
        (.Efield (.Evar dense.id.stats (Tstruct dense.id.«_1024» noattr)) dense.id.errstatus tint))
      (.Ssequence (sk (.Scall none (.Evar io.idFlush (tfun [tint] .Tvoid)) [tv dense.id.op]))
        (sk (.Sreturn (some (ci 0 tint)))))))))))))) Q e le m := by
  have hc : ∀ (le' : temp_env) (P' : List Nat), PTree.get dense.id.op le' = some (.Vint (ir P'.length)) →
      Exec.evalExprlist ge e le' m [.Etempvar dense.id.op tint, ci 5 tint] [tint, tlong] =
      some [.Vint (ir P'.length), .Vlong (Cfrontend.Cop.cast_int_long .Signed (ir (5 : Nat)))] :=
    fun le' P' h => by simp only [Exec.evalExprlist, Exec.evalExpr, h, typeof, cop]; rfl
  have hopv : ∀ (le' : temp_env) (P' : List Nat) (tmp : ident),
      PTree.get dense.id.op (PTree.set dense.id.op (.Vint (ir P'.length)) (PTree.set tmp (.Vint (ir P'.length)) le')) =
        some (.Vint (ir P'.length)) := fun _ _ _ => temps_gss _ _ _
  have hopE : ∀ (le' : temp_env) (P' : List Nat) (tmp : ident),
      Exec.evalExpr ge e (PTree.set dense.id.op (.Vint (ir P'.length))
        (PTree.set tmp (.Vint (ir P'.length)) le')) m (.Etempvar dense.id.op tint) =
        some (.Vint (ir P'.length)) := fun _ _ _ => by simp only [Exec.evalExpr, temps_gss]
  apply wp_seq
  refine wp_putopW io (idOf 722) dense.id.op hw (hc le P hop) hO fun t1 P1 h1 => ?_
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 723) dense.id.op (w := Cfrontend.Cop.cast_int_long .Signed (ir no)) hw ?_ h1
    fun t2 P2 h2 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [eval_stats he (L.numorbits bst) ofs_numorbits rfl hno.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 724) dense.id.op (w := Cfrontend.Cop.cast_int_long .Signed (ir ng)) hw ?_ h2
    fun t3 P3 h3 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [eval_stats he (L.numgenerators bst) ofs_numgenerators rfl hng.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 725) dense.id.op (w := lr nn) hw ?_ h3 fun t4 P4 h4 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [Exec.evalExpr, eval_stats he (L.numnodes bst) ofs_numnodes rfl hnn.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 726) dense.id.op (w := lr nb) hw ?_ h4 fun t5 P5 h5 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [Exec.evalExpr, eval_stats he (L.numbadleaves bst) ofs_numbadleaves rfl hnb.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 727) dense.id.op (w := Cfrontend.Cop.cast_int_long .Signed (ir ml)) hw ?_ h5
    fun t6 P6 h6 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [eval_stats he (L.maxlevel bst) ofs_maxlevel rfl hml.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 728) dense.id.op (w := lr tc) hw ?_ h6 fun t7 P7 h7 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [Exec.evalExpr, eval_stats he (L.tctotal bst) ofs_tctotal rfl htc.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 729) dense.id.op (w := lr cu) hw ?_ h7 fun t8 P8 h8 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [Exec.evalExpr, eval_stats he (L.canupdates bst) ofs_canupdates rfl hcu.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq
  refine wp_putopW io (idOf 730) dense.id.op (w := Cfrontend.Cop.cast_int_long .Signed (ir 0)) hw ?_ h8
    fun t9 P9 h9 => ?_
  · simp only [Exec.evalExprlist, hopE]
    rw [eval_stats he (L.errstatus bst) ofs_errstatus rfl her.load]
    rfl
  simp only [seqPost, Post.after]
  apply wp_seq; apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  refine wp_flushOutG io dense.id.op hf (hopv _ _ _) h9 fun t10 hap => ?_
  simp only [seqPost, Post.after]
  obtain ⟨m', hfm⟩ := hfl
  apply wp_seq; apply wp_skip
  simp only [seqPost, Post.after, E0_append]
  apply wp_return_some_eval
  simp only [Exec.evalExpr]
  rw [hret, show Cfrontend.Cop.sem_cast (.Vint (Lib.Integers.Int.repr (zOfInt 0))) (typeof (ci 0 tint))
    tint m = some (.Vint (ir 0)) from rfl]
  simp only [hfm]
  refine hQ _ _ ?_
  rw [show (ir 0 : Lib.Integers.int) = ir ((0 : Nat) : Int) from rfl] at hap
  have h5 : Statement.asInt 5 = 5 := by decide
  have h0 : Statement.asInt 0 = 0 := by decide
  simp only [write_ir, write_lr, h5, h0, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
    trace_append_assoc, List.append_nil, append_E0] at hap ⊢
  exact hap

set_option maxRecDepth 100000 in
open NautyVerified.Proofs.Search (FieldAt) in
/-- The statistics block, the flush and `return 0`. -/
theorem wp_stats {Q : Post} {le : temp_env} {m : mem} {bst : block}
    {no ng nn nb ml tc cu : Nat}
    (hno : FieldAt m .Mint32 bst 12 (.Vint (ir no))) (hng : FieldAt m .Mint32 bst 16 (.Vint (ir ng)))
    (her : FieldAt m .Mint32 bst 20 (.Vint (ir 0)))
    (hnn : FieldAt m .Mint64 bst 24 (.Vlong (lr nn))) (hnb : FieldAt m .Mint64 bst 32 (.Vlong (lr nb)))
    (hml : FieldAt m .Mint32 bst 40 (.Vint (ir ml)))
    (htc : FieldAt m .Mint64 bst 48 (.Vlong (lr tc))) (hcu : FieldAt m .Mint64 bst 56 (.Vlong (lr cu)))
    (hfree : Mem.range_perm m bst (zOfInt 0) (zOfInt 88) .Cur .Freeable)
    {t₀ : trace} {bs P : List Nat} (hop : PTree.get dense.id.op le = some (.Vint (ir P.length)))
    (hO : OutAt dense.id.nv_outbuf t₀ bs P)
    (hQ : ∀ t m', Appends dense.id.nv_outbuf (t₀ ++ t) [] (bs ++ [5, Statement.asInt no,
      Statement.asInt ng, Statement.asLong nn, Statement.asLong nb, Statement.asInt ml,
      Statement.asLong tc, Statement.asLong cu, 0].flatMap lineD) [] → Q.ret t (.Vint (ir 0)) m') :
    Wp Statement.xi ge dense.fn.main tStats Q
      (PTree.set dense.id.stats (bst, Tstruct dense.id.«_1024» noattr) empty_env) le m := by
  have hbl : blocks_of_env ge (PTree.set dense.id.stats (bst, Tstruct dense.id.«_1024» noattr)
      empty_env) = [(bst, zOfInt 0, zOfInt 88)] := rfl
  obtain ⟨m', hf⟩ := Mem.range_perm_free m bst (zOfInt 0) (zOfInt 88) hfree
  exact wp_statsG putDense statsLay_dense rfl (PTree.gss _ _ _) (by rw [PTree.gso _ _ (by decide)]; rfl)
    (by rw [PTree.gso _ _ (by decide)]; rfl)
    hno hng her hnn hnb hml htc hcu ⟨m', by simp only [hbl, Mem.free_list, hf]⟩ hop hO hQ

end NautyVerified.Proofs.Harness
