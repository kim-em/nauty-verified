import NautyVerified.Proofs.IO.ReadFast
import NautyVerified.Logic.Array

/-!
# `nv_read` and `nv_read_ints` meet their specifications

`nv_read` (`c/harness/nv_io.c`) over the shim's block read: from a cursor
`Cursor ib σ pos len rem` with `Consumes x rem rem'`, the execution in which
every byte load returns the byte the cursor knows and every `nv_sysread`
returns the length of the next chunk (0 once the text is exhausted) passes
`inRunS`, leaves the cursor at `rem'` and returns `x`'s low 32 bits
(`read_satisfies`, for `readSpecB`). `nv_read_ints` runs the same parse for
each number and stores it (`readInts_satisfies`, for `readIntsSpecB`).

Both are stated for any program whose functions have this Clight
(`readBody`, `readIntsBody`) over the identifiers of the shim's `nv_sysread`,
`nv_fail` and `nv_inbuf` and of the locals `st` and `u`, in an environment
giving the shim's blocks (`InEnv`); `nv_fail` is never called.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs
open NautyVerified.Statement (InState Cells offsetOf longOf nvCap inStep)

section
variable {ge : genv} {sr ib : ident}

/-- `sk (Sset _ _)` then the rest, keeping the postcondition folded. -/
macro "pset" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply wp_seq; apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
  apply wp_set_eval; simp only [Exec.evalExpr, typeof, $hs,*]; simp only [seqPost, Post.after_nil]))

theorem cast_iul {n : Lib.Integers.int} {a b : Cfrontend.Ctypes.attr} {m : mem} :
    Cfrontend.Cop.sem_cast (.Vint n) (.Tint .I32 .Signed a) (.Tlong .Unsigned b) m =
      some (.Vlong (Cfrontend.Cop.cast_int_long .Signed n)) := rfl

/-- `if (k) v = 0UL - v;` -/
theorem wp_neg {f : function} {Q : Post} {le : temp_env} {m : mem} {bk : Bool} {X : Int}
    (hk : PTree.get R.k le = some (Val.of_bool bk)) (hv : PTree.get R.v le = some (.Vlong (lr X)))
    (hQ : ∀ le', PTree.get R.v le' = some (.Vlong (lr (if bk then -X else X))) →
      (∀ y, y ≠ R.v → PTree.get y le' = PTree.get y le) → Q.normal E0 empty_env le' m) :
    Wp Statement.xi ge f negS Q empty_env le m := by
  unfold negS
  cases bk
  · rdx [hk, hv, Rd.bool_val_ofbool_int]
    exact hQ le (by simpa using hv) fun _ _ => rfl
  · rdx [hk, hv, Rd.bool_val_ofbool_int]
    exact hQ _ (by simp) fun y hy => temps_gso _ _ hy

/-- After the sign, at the first digit `d0`: the check, the digits `d0 :: ds`
then `after`, and the negation. -/
theorem wp_digits (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {fl : ident} {tl : statement} {σ0 : InState} {t0 : trace} {pos len : Nat} (bk : Bool)
    (d0 : Nat) (ds : List Nat) (hdig : ∀ d ∈ d0 :: ds, Statement.IsDigit d) (after rem' : List Nat)
    (hafter : (∃ c', after = c' :: rem' ∧ ¬ Statement.IsDigit c') ∨ (after = [] ∧ rem' = []))
    (hA : At ib σ0 t0 pos len (ds ++ after)) (hPL : PL le pos len)
    (hc : PTree.get R.c le = some (.Vint (ir d0))) (hk : PTree.get R.k le = some (Val.of_bool bk))
    (hv : PTree.get R.v le = some (.Vlong (lr 0)))
    (hT : ∀ tr le' pos' len', At ib σ0 (t0 ++ tr) pos' len' rem' → PL le' pos' len' →
      PTree.get R.v le' =
        some (.Vlong (lr (if bk then -(dval 0 (d0 :: ds)) else dval 0 (d0 :: ds)))) →
      (∀ x, x ≠ R.pos → x ≠ R.len → x ≠ R.c → x ≠ R.v → x ≠ R.t720 → x ≠ R.t721 →
        PTree.get x le' = PTree.get x le) →
      Wp Statement.xi ge f tl (Q.after tr) empty_env le' m) :
    Wp Statement.xi ge f (.Ssequence (chkS fl) (.Ssequence (dlLoop sr ib) (.Ssequence negS tl)))
      Q empty_env le m := by
  apply wp_seq
  refine wp_chk (hdig d0 (by simp)) hc ?_
  simp only [seqPost, Post.after_nil]
  apply wp_seq
  refine wp_dl E 0 d0 ds hdig after rem' hafter hA hPL hc hv ?_
  intro tr le1 p1 l1 hA1 hPL1 hv1 hfr1
  simp only [seqPost]
  apply wp_seq
  have hk1 : PTree.get R.k le1 = some (Val.of_bool bk) := by
    rw [hfr1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hk
  refine wp_neg hk1 hv1 ?_
  intro le2 hv2 hfr2
  simp only [seqPost, Post.after_after]
  refine hT _ le2 p1 l1 (hA1.congr (by treq)) ⟨?_, ?_⟩ hv2 ?_
  · rw [hfr2 _ (by decide)]; exact hPL1.1
  · rw [hfr2 _ (by decide)]; exact hPL1.2
  · intro x hx1 hx2 hx3 hx4 hx5 hx6
    rw [hfr2 x hx4, hfr1 x hx1 hx2 hx3 hx4 hx5 hx6]

/-- The temporaries the parse sets. -/
abbrev parseTemps : List ident :=
  [R.pos, R.len, R.c, R.k, R.v, R.t714, R.t715, R.t716, R.t717, R.t718, R.t719, R.t720, R.t721]

theorem value_of_token {sg ds : List Nat} (hds : ∀ d ∈ ds, Statement.IsDigit d) (bk : Bool)
    (hbk : bk = decide (sg = [45])) :
    (if bk then -(dval 0 ds) else dval 0 ds) =
      (if sg = [45] then -(Statement.digitsValue ds : Int) else Statement.digitsValue ds) := by
  rw [digitsValue_dval ds hds, hbk]
  by_cases h : sg = [45] <;> simp [h]

/-- The parse of one number `x` from `rem` to `rem'`, then `tl`. -/
theorem wp_parse (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {fl : ident} {tl : statement} {σ0 : InState} {t0 : trace} {pos len : Nat} {rem rem' : List Nat}
    {x : Int} (hA : At ib σ0 t0 pos len rem) (hPL : PL le pos len) (hx : Consumes x rem rem')
    (hT : ∀ tr le' pos' len', At ib σ0 (t0 ++ tr) pos' len' rem' → PL le' pos' len' →
      PTree.get R.v le' = some (.Vlong (lr x)) →
      (∀ y, y ∉ parseTemps → PTree.get y le' = PTree.get y le) →
      Wp Statement.xi ge f tl (Q.after tr) empty_env le' m) :
    Wp Statement.xi ge f (parse sr fl ib tl) Q empty_env le m := by
  obtain ⟨tok, ⟨sp, sg, ds, rfl, hsp, hsg, hds, hdig, rfl⟩, hafter⟩ := hx
  obtain ⟨after, hrem, hafter'⟩ : ∃ after, rem = sp ++ sg ++ ds ++ after ∧
      ((∃ c', after = c' :: rem' ∧ ¬ Statement.IsDigit c') ∨ (after = [] ∧ rem' = [])) := by
    rcases hafter with ⟨c', h, hc'⟩ | ⟨h, h'⟩
    · exact ⟨c' :: rem', h, .inl ⟨c', rfl, hc'⟩⟩
    · exact ⟨[], by simp [h], .inr ⟨rfl, h'⟩⟩
  obtain ⟨d0, ds', rfl⟩ : ∃ d0 ds', ds = d0 :: ds' := by
    cases ds with
    | nil => exact absurd rfl hds
    | cons d0 ds' => exact ⟨d0, ds', rfl⟩
  have hd0 : Statement.IsDigit d0 := hdig d0 (by simp)
  have h1 := hPL.1
  have h2 := hPL.2
  have hnot : ∀ b, (b = 43 ∨ b = 45 ∨ Statement.IsDigit b) → ¬ Statement.IsSpace b := by
    intro b hb hs; unfold Statement.IsSpace at hs; unfold Statement.IsDigit at hb; omega
  unfold parse
  pset []
  pset [cast_iul, Rd.cast_ir0]
  have hfr0 : ∀ y, y ≠ R.k → y ≠ R.v →
      PTree.get y (PTree.set R.v (.Vlong (lr ((0 : Nat) : Int))) (PTree.set R.k (.Vint (ir 0)) le)) =
        PTree.get y le := fun y h1 h2 => by rw [temps_gso _ _ h2, temps_gso _ _ h1]
  have hPL0 : PL (PTree.set R.v (.Vlong (lr ((0 : Nat) : Int))) (PTree.set R.k (.Vint (ir 0)) le)) pos len :=
    ⟨by rw [hfr0 _ (by decide) (by decide)]; exact h1, by rw [hfr0 _ (by decide) (by decide)]; exact h2⟩
  apply wp_seq
  rcases hsg with rfl | rfl | rfl
  · -- no sign
    have hrem' : rem = sp ++ d0 :: (ds' ++ after) := by rw [hrem]; simp
    refine wp_ws E sp d0 (ds' ++ after) hsp (hnot _ (.inr (.inr hd0))) (hrem' ▸ hA) hPL0 ?_
    intro tr1 le1 p1 l1 hA1 hPL1 hc1 _ hfr1
    simp only [seqPost]
    apply wp_seq
    refine wp_sign_digit hd0 hc1 ?_
    intro le2 hfr2
    simp only [seqPost, Post.after_after]
    have hfr12 : ∀ y, y ≠ R.pos → y ≠ R.len → y ≠ R.c → y ≠ R.t714 → y ≠ R.t715 → y ≠ R.t716 →
        y ≠ R.t719 → PTree.get y le2 = PTree.get y
          (PTree.set R.v (.Vlong (lr ((0 : Nat) : Int))) (PTree.set R.k (.Vint (ir 0)) le)) :=
      fun y a1 a2 a3 a4 a5 a6 a7 => by rw [hfr2 y a7, hfr1 y a1 a2 a3 a4 a5 a6]
    refine wp_digits E false d0 ds' hdig after rem' hafter' (hA1.congr (by treq))
      ⟨by rw [hfr2 _ (by decide)]; exact hPL1.1, by rw [hfr2 _ (by decide)]; exact hPL1.2⟩
      (by rw [hfr2 _ (by decide)]; exact hc1)
      (by rw [hfr12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), temps_gso _ _ (by decide), temps_gss]; rfl)
      (by rw [hfr12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), temps_gss]; rfl) ?_
    intro tr le3 p3 l3 hA3 hPL3 hv3 hfr3
    rw [Post.after_after]
    refine hT _ le3 p3 l3 (hA3.congr (by treq)) hPL3
      (hv3.trans (by rw [value_of_token (sg := []) hdig false rfl])) ?_
    intro y hy
    simp only [parseTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hy
    rw [hfr3 y a1 a2 a3 a5 a12 a13, hfr12 y a1 a2 a3 a6 a7 a8 a11, hfr0 y a4 a5]
  · -- the sign 43
    have hrem' : rem = sp ++ 43 :: d0 :: (ds' ++ after) := by rw [hrem]; simp
    refine wp_ws E sp 43 (d0 :: (ds' ++ after)) hsp (hnot _ (by omega)) (hrem' ▸ hA) hPL0 ?_
    intro tr1 le1 p1 l1 hA1 hPL1 hc1 _ hfr1
    simp only [seqPost]
    apply wp_seq
    refine wp_sign E (by decide) hc1 hA1 hPL1 ?_
    intro tr2 le2 p2 l2 hA2 hPL2 hc2 _ hk2 hfr2
    simp only [seqPost, Post.after_after]
    have hfr12 : ∀ y, y ≠ R.pos → y ≠ R.len → y ≠ R.c → y ≠ R.k → y ≠ R.t714 → y ≠ R.t715 →
        y ≠ R.t716 → y ≠ R.t717 → y ≠ R.t718 → y ≠ R.t719 → PTree.get y le2 = PTree.get y
          (PTree.set R.v (.Vlong (lr ((0 : Nat) : Int))) (PTree.set R.k (.Vint (ir 0)) le)) :=
      fun y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
        rw [hfr2 y a1 a2 a3 a4 a8 a9 a10, hfr1 y a1 a2 a3 a5 a6 a7]
    refine wp_digits E (decide (((43 : Nat) : Int) = 45)) d0 ds' hdig after rem' hafter'
      (hA2.congr (by treq)) hPL2 hc2 hk2
      (by rw [hfr12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), temps_gss]; rfl) ?_
    intro tr le3 p3 l3 hA3 hPL3 hv3 hfr3
    rw [Post.after_after]
    refine hT _ le3 p3 l3 (hA3.congr (by treq)) hPL3
      (hv3.trans (by rw [value_of_token (sg := [43]) hdig _ (by decide)])) ?_
    intro y hy
    simp only [parseTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hy
    rw [hfr3 y a1 a2 a3 a5 a12 a13, hfr12 y a1 a2 a3 a4 a6 a7 a8 a9 a10 a11, hfr0 y a4 a5]
  · -- the sign 45
    have hrem' : rem = sp ++ 45 :: d0 :: (ds' ++ after) := by rw [hrem]; simp
    refine wp_ws E sp 45 (d0 :: (ds' ++ after)) hsp (hnot _ (by omega)) (hrem' ▸ hA) hPL0 ?_
    intro tr1 le1 p1 l1 hA1 hPL1 hc1 _ hfr1
    simp only [seqPost]
    apply wp_seq
    refine wp_sign E (by decide) hc1 hA1 hPL1 ?_
    intro tr2 le2 p2 l2 hA2 hPL2 hc2 _ hk2 hfr2
    simp only [seqPost, Post.after_after]
    have hfr12 : ∀ y, y ≠ R.pos → y ≠ R.len → y ≠ R.c → y ≠ R.k → y ≠ R.t714 → y ≠ R.t715 →
        y ≠ R.t716 → y ≠ R.t717 → y ≠ R.t718 → y ≠ R.t719 → PTree.get y le2 = PTree.get y
          (PTree.set R.v (.Vlong (lr ((0 : Nat) : Int))) (PTree.set R.k (.Vint (ir 0)) le)) :=
      fun y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
        rw [hfr2 y a1 a2 a3 a4 a8 a9 a10, hfr1 y a1 a2 a3 a5 a6 a7]
    refine wp_digits E (decide (((45 : Nat) : Int) = 45)) d0 ds' hdig after rem' hafter'
      (hA2.congr (by treq)) hPL2 hc2 hk2
      (by rw [hfr12 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), temps_gss]; rfl) ?_
    intro tr le3 p3 l3 hA3 hPL3 hv3 hfr3
    rw [Post.after_after]
    refine hT _ le3 p3 l3 (hA3.congr (by treq)) hPL3
      (hv3.trans (by rw [value_of_token (sg := [45]) hdig _ (by decide)])) ?_
    intro y hy
    simp only [parseTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hy
    rw [hfr3 y a1 a2 a3 a5 a12 a13, hfr12 y a1 a2 a3 a4 a6 a7 a8 a9 a10 a11, hfr0 y a4 a5]

/-- The cursor out of `st`: `u = st`, `pos = (u >> 32) & 0xffff`, `len = u >> 48`. -/
theorem wp_unpack {f : function} {Q : Post} {le : temp_env} {m : mem} {st u : ident} {tl : statement}
    (hup : u ≠ R.pos) (hul : u ≠ R.len) {pos len lo : Nat} (hp : pos < 2 ^ 16) (hl : len < 2 ^ 16)
    (ho : lo < 2 ^ 32) (hst : PTree.get st le = some (.Vlong (packSt pos len lo)))
    (hT : ∀ le', PL le' pos len → (∀ y, y ≠ u → y ≠ R.pos → y ≠ R.len → PTree.get y le' = PTree.get y le) →
      Wp Statement.xi ge f tl Q empty_env le' m) :
    Wp Statement.xi ge f (unpack st u tl) Q empty_env le m := by
  unfold unpack
  pset [hst, Rd.cast_su]
  pset [temps_gss, Rd.shr_ui, Rd.ltu32, ite_true, Rd.and_uu, Rd.unpack_pos hp hl ho, Rd.cast_us]
  pset [temps_gso _ _ hup, temps_gss, Rd.shr_ui, Rd.ltu48, ite_true, Rd.unpack_len hp hl ho, Rd.cast_us]
  refine hT _ ⟨?_, by simp⟩ fun y h1 h2 h3 => ?_
  · rw [temps_gso _ _ (by decide), temps_gss]
  · rw [temps_gso _ _ h3, temps_gso _ _ h2, temps_gso _ _ h1]

/-- `return (long)(packE | (v & 0xffffffff))`. -/
theorem wp_readRet {f : function} {Q : Post} {le : temp_env} {m : mem} (hret : f.fn_return = tlong)
    {pos len : Nat} {x : Int} (hp : pos < 2 ^ 16) (hl : len < 2 ^ 16) (hPL : PL le pos len)
    (hv : PTree.get R.v le = some (.Vlong (lr x)))
    (hQ : Q.ret E0 (.Vlong (packSt pos len (lo32 x))) m) :
    Wp Statement.xi ge f readRet Q empty_env le m := by
  have ho : lo32 x < 2 ^ 32 := by unfold lo32; omega
  unfold readRet
  apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
  apply wp_return_some_eval
  simp only [Exec.evalExpr, typeof, hPL.1, hPL.2, hv, Rd.cast_su, Rd.shl_ui, Rd.ltu48, Rd.ltu32, ite_true,
    Rd.or_uu, Rd.and_uu, Rd.pack_eq hp hl ho _ (Rd.lo_word x), Rd.cast_us, hret]
  show match Mem.free_list m [] with | some m' => _ | none => False
  exact hQ

theorem PL.fast {le le' : temp_env} {p l : Nat} (h : PL le p l) (hf : FastFrame le le') : PL le' p l :=
  ⟨by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.1,
   by rw [hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.2⟩

/-- `return (long)((len << 48) | ((pos + i + 1) << 32) | (v & 0xffffffff))` at `i = j`. -/
theorem wp_readFastRet {f : function} {Q : Post} {le : temp_env} {m : mem} (hret : f.fn_return = tlong)
    {pos len j : Nat} {x : Int} (hp : pos + j + 1 < 2 ^ 16) (hl : len < 2 ^ 16) (hPL : PL le pos len)
    (hi : PTree.get R.i le = some (.Vlong (lr ((j : Nat) : Int))))
    (hv : PTree.get R.v le = some (.Vlong (lr x)))
    (hQ : Q.ret E0 (.Vlong (packSt (pos + j + 1) len (lo32 x))) m) :
    Wp Statement.xi ge f readFastRet Q empty_env le m := by
  have ho : lo32 x < 2 ^ 32 := by unfold lo32; omega
  have e : Lib.Integers.Int64.add (Lib.Integers.Int64.add (lr (pos : Int)) (lr (j : Int)))
      (Cfrontend.Cop.cast_int_long .Signed (ir 1)) = lr ((pos + j + 1 : Nat) : Int) := by
    rw [Rd.lrI_add, Rd.lr_incr]; push_cast; rfl
  unfold readFastRet
  apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
  apply wp_return_some_eval
  simp only [Exec.evalExpr, typeof, hPL.1, hPL.2, hi, hv, Rd.add_ss, Rd.add_si, e, Rd.cast_su, Rd.shl_ui,
    Rd.ltu48, Rd.ltu32, ite_true, Rd.or_uu, Rd.and_uu, Rd.pack_eq hp hl ho _ (Rd.lo_word x), Rd.cast_us, hret]
  show match Mem.free_list m [] with | some m' => _ | none => False
  exact hQ

/-- `nv_read` meets `readSpecB`, in a program where its Clight is `readBody`
over the shim's identifiers (`InEnv`) and the locals `st` and `u`: the fast path
(`wp_fastP`), taking the number (`consumes_fast`) or falling through to the original
parse from the entry cursor. -/
theorem read_satisfies (E : InEnv ge sr ib) {f : function} {st u fl : ident}
    (hbody : f.fn_body = readBody st u sr fl ib) (hparams : f.fn_params = [(st, tlong)])
    (hvars : f.fn_vars = []) (hret : f.fn_return = tlong)
    (hdis : CompCert4Lean.Lib.Coqlib.list_disjoint [st] (var_names f.fn_temps))
    (hne : f ≠ Source.dense.fn.nextelement) (hrec : Unrecorded f) (hup : u ≠ R.pos) (hul : u ≠ R.len)
    (σ : InState) (pos len : Nat) (rem : List Nat) (x : Int) (rem' : List Nat) :
    Satisfies Statement.xi ge (.Internal f) (readSpecB ib σ pos len rem x rem') := by
  refine satisfies_internal (Entry := fun args m₀ e le m => e = empty_env ∧
    le = PTree.set st (args.headD .Vundef) (create_undef_temps f.fn_temps) ∧ m = m₀) ?_ ?_
    (fun h => absurd h hne) (record := fun R mem eq => absurd eq (hrec R mem))
  · rintro args m ⟨⟨lo, -, rfl⟩, -⟩
    refine ⟨empty_env, _, m, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hvars]; exact .nil _
    · rw [hparams]; exact .cons _ (fun h => by cases h) (.nil _)
    · rw [hparams]; exact hdis
    · rw [hvars]; exact .nil _ _
    · rw [hparams]; rfl
  · rintro args m₀ ⟨⟨lo, hlo, rfl⟩, hC, hx⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    have hnv : nvCap = 32768 := rfl
    have hCl := hC.le
    rw [hbody, readBody]
    refine wp_unpack hup hul (lo := lo) (by omega) (by omega) hlo (temps_gss _ _ _) fun le1 hPL1 _ => ?_
    have hA0 : At ib σ E0 pos len rem := ⟨σ, rfl, SysIn.nil ib, hC⟩
    apply wp_seq
    refine wp_fastP E (by omega) (by omega) (fun h x hx => hA0.byte (by omega)) hPL1 ?_ ?_
    · -- taken: the number is the digits rem[0..j)
      intro j le' hj1 hj10 hjl hdig hnd hi hv hfr
      have hjr := (hA0.byte (x := j) hjl).2
      obtain ⟨rfl, rfl⟩ := consumes_fast hx hj1 hjr hdig hnd
      refine wp_readFastRet hret (by omega) (by omega) (hPL1.fast hfr) hi hv ?_
      obtain ⟨σ', hrun, hok, hC'⟩ := (hA0.pk (a := 0) (b := j + 1) (by omega) (by omega)).drop
        (j := j + 1) (by omega)
      simp only [seqPost, Post.after, append_E0, E0_append] at hrun hok ⊢
      exact ⟨rfl, σ', pos + (j + 1), len, hrun, hok.1, hok.2, hC', by rw [Nat.add_assoc]⟩
    · -- not taken: the original parse from the entry cursor
      intro k le' hk hkl hfr
      simp only [seqPost]
      refine wp_parse E (σ0 := σ) (t0 := E0 ++ pk ib pos rem 0 k) (hA0.pk (by omega) hkl) (hPL1.fast hfr) hx ?_
      intro tr le2 p2 l2 hA2 hPL2 hv2 _
      have hl2 := hA2.le
      refine wp_readRet hret (by omega) (by omega) hPL2 hv2 ?_
      obtain ⟨σ', hrun, hok, hC'⟩ := hA2
      simp only [Post.after, append_E0, E0_append] at hrun hok ⊢
      exact ⟨rfl, σ', p2, l2, hrun, hok.1, hok.2, hC', rfl⟩

/-! ## `nv_read_ints` -/

/-- C's `p + j`, for a `long` index `j` inside the array, is the address of
element `j`. -/
theorem addr_elem_lr (ofs : ptrofs) (sz : Z) (chunk : memory_chunk)
    (hsz : intOfZ sz = csize chunk) {base : Int} (hbase : intOfZ (Ptrofs.unsigned ofs) = base)
    {i : Nat} (hi : i < 2 ^ 63) (hfit : base + csize chunk * i < 2 ^ 64) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr sz) (Ptrofs.of_int64 (lr i)))) =
      elemOfs chunk base i := by
  apply intOfZ_injective
  rw [intOfZ_Ptrofs_unsigned, elemOfs, intOfZ_zOfInt]
  simp only [bvp_add, bvp_mul, bvp_repr, bvp_of_int64, hsz, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofInt, Rd.toNat_lr (show i < 2 ^ 64 by omega)]
  have hc := csize_pos chunk
  have hbase' : ((bvp ofs).toNat : Int) = base := by rw [← hbase, intOfZ_Ptrofs_unsigned]
  have hcs : csize chunk ≤ 8 := by cases chunk <;> decide
  have e1 : (csize chunk % ((2 ^ 64 : Nat) : Int)).toNat = (csize chunk).toNat := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rw [e1]
  have hprod : (((csize chunk).toNat * i : Nat) : Int) = csize chunk * i := by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]
  have hb0 : 0 ≤ base := by rw [← hbase']; exact Int.natCast_nonneg _
  have hlt : (csize chunk).toNat * i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have hlt2 : (bvp ofs).toNat + (csize chunk).toNat * i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt2]
  push_cast
  omega

/-- `a[j] = (int)v;` with `j < n` the length of the array at `a`. -/
theorem wp_storeS {f : function} {Q : Post} {le : temp_env} {m : mem} {bo : block} {ofs : ptrofs}
    {vals : Nat → Common.Values.val} {n : Nat} (harr : ArrayAt m .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) vals n)
    (hn : n < 2 ^ 62) (ha : PTree.get R.a le = some (.Vptr bo ofs)) {jj : Nat} (hjn : jj < n)
    (hj : PTree.get R.j le = some (.Vlong (lr jj))) {x : Int}
    (hv : PTree.get R.v le = some (.Vlong (lr x)))
    (hQ : ∀ m', ArrayAt m' .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) (upd vals jj (.Vint (ir (lo32 x)))) n →
      Unch m m' (· = bo) → (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) →
      (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p) → Q.normal E0 empty_env le m') :
    Wp Statement.xi ge f storeS Q empty_env le m := by
  have haddr : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof ge.genv_cenv tint)) (Ptrofs.of_int64 (lr jj)))) =
      elemOfs .Mint32 (intOfZ (Ptrofs.unsigned ofs)) jj := by
    apply addr_elem_lr ofs _ .Mint32 rfl rfl (by omega)
    have hf := harr.fits
    have h4 : csize .Mint32 = 4 := rfl
    rw [h4] at hf ⊢
    omega
  obtain ⟨m', hst, harr', -⟩ := store_array harr hjn (.Vint (ir (lo32 x))) rfl
  unfold storeS
  apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, ha, hj, hv, typeof, Rd.add_ps, Rd.cast_us_i, Rd.cast_lo32]
  simp only [cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode]
  show match Mem.store .Mint32 m bo (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 empty_env le m' | none => False
  rw [haddr, hst]
  exact hQ m' harr' (Unch.store hst rfl)
    (fun z => by unfold Mem.valid_block; rw [Mem.nextblock_store _ _ _ _ _ _ hst])
    (fun z o k p => ⟨Mem.perm_store_1 _ _ _ _ _ _ hst z o k p, Mem.perm_store_2 _ _ _ _ _ _ hst z o k p⟩)

theorem or_lr0 (w : Lib.Integers.int64) : Lib.Integers.Int64.or w (lr 0) = w := by
  apply bv64_inj.1
  rw [bv64_or, bv64_repr, intOfZ_zOfInt]
  simp

theorem pack0 {pos len : Nat} (hp : pos < 2 ^ 16) (hl : len < 2 ^ 16) :
    Lib.Integers.Int64.or
      (Lib.Integers.Int64.shl (lr len) (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 48))))
      (Lib.Integers.Int64.shl (lr pos) (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 32)))) =
      packSt pos len 0 := by
  rw [← Rd.pack_eq hp hl (by omega) (lr 0) Rd.lo_zero, or_lr0]

/-- `return (long)packE;` -/
theorem wp_intsRet {f : function} {Q : Post} {le : temp_env} {m : mem} (hret : f.fn_return = tlong)
    {pos len : Nat} (hp : pos < 2 ^ 16) (hl : len < 2 ^ 16) (hPL : PL le pos len)
    (hQ : Q.ret E0 (.Vlong (packSt pos len 0)) m) :
    Wp Statement.xi ge f (sk (.Sreturn (some (.Ecast packE tlong)))) Q empty_env le m := by
  apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
  apply wp_return_some_eval
  simp only [Exec.evalExpr, typeof, hPL.1, hPL.2, Rd.cast_su, Rd.shl_ui, Rd.ltu48, Rd.ltu32, ite_true,
    Rd.or_uu, pack0 hp hl, Rd.cast_us, hret]
  show match Mem.free_list m [] with | some m' => _ | none => False
  exact hQ

/-- The array after `jj` numbers of `xs` are stored over `vals`. -/
def filled (xs : List Int) (vals : Nat → Common.Values.val) (jj : Nat) : Nat → Common.Values.val :=
  fun i => if i < jj then .Vint (ir (lo32 xs[i]! : Int)) else vals i

theorem filled_succ (xs : List Int) (vals : Nat → Common.Values.val) {jj : Nat} (h : jj < xs.length) :
    upd (filled xs vals jj) jj (.Vint (ir (lo32 xs[jj] : Int))) = filled xs vals (jj + 1) := by
  funext i
  simp only [upd, filled]
  by_cases hi : i = jj
  · subst hi; simp [getElem!_pos xs i h]
  · by_cases h2 : i < jj
    · simp [hi, h2, show i < jj + 1 by omega]
    · simp [hi, h2, show ¬ i < jj + 1 by omega]

/-- `nv_read_ints`'s loop, over the numbers `xs` into the array at `a`. -/
theorem wp_intsLoop (E : InEnv ge sr ib) {f : function} {Q : Post} {le : temp_env} {m : mem}
    {fl : ident} {σ0 : InState} {t0 : trace} {pos len : Nat} {rem rem' : List Nat} (xs : List Int)
    (hxs : ConsumesL xs rem rem') (hlen : xs.length < 2 ^ 62)
    (hA : At ib σ0 t0 pos len rem) (hPL : PL le pos len)
    (hj : PTree.get R.j le = some (.Vlong (lr ((0 : Nat) : Int))))
    (hn : PTree.get R.n le = some (.Vlong (lr xs.length)))
    {bo : block} {ofs : ptrofs} (ha : PTree.get R.a le = some (.Vptr bo ofs))
    {vals : Nat → Common.Values.val}
    (harr : ArrayAt m .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) vals xs.length)
    (hQ : ∀ tr le' m' pos' len', At ib σ0 (t0 ++ tr) pos' len' rem' → PL le' pos' len' →
      ArrayAt m' .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) (fun i => .Vint (ir (lo32 xs[i]! : Int)))
        xs.length →
      Unch m m' (· = bo) → (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) →
      (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p) → Q.normal tr empty_env le' m') :
    Wp Statement.xi ge f (intsLoop sr fl ib) Q empty_env le m := by
  unfold intsLoop
  let I := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧
    ∃ jj p l r, jj ≤ xs.length ∧ k = xs.length - jj ∧ ConsumesL (xs.drop jj) r rem' ∧
      At ib σ0 (t0 ++ t) p l r ∧ PL le' p l ∧ PTree.get R.j le' = some (.Vlong (lr jj)) ∧
      PTree.get R.n le' = some (.Vlong (lr xs.length)) ∧ PTree.get R.a le' = some (.Vptr bo ofs) ∧
      ArrayAt m' .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) (filled xs vals jj) xs.length ∧
      Unch m m' (· = bo) ∧ (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) ∧
      (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p)
  let J := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧
    ∃ jj p l r, jj < xs.length ∧ k = xs.length - jj ∧ ConsumesL (xs.drop (jj + 1)) r rem' ∧
      At ib σ0 (t0 ++ t) p l r ∧ PL le' p l ∧ PTree.get R.j le' = some (.Vlong (lr ((jj + 1 : Nat) : Int))) ∧
      PTree.get R.n le' = some (.Vlong (lr xs.length)) ∧ PTree.get R.a le' = some (.Vptr bo ofs) ∧
      ArrayAt m' .Mint32 bo (intOfZ (Ptrofs.unsigned ofs)) (filled xs vals (jj + 1)) xs.length ∧
      Unch m m' (· = bo) ∧ (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) ∧
      (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p)
  refine wp_loop (I := I) (J := J) (n := xs.length) ?_ ?_
    ⟨rfl, 0, pos, len, rem, by omega, by simp, by simpa using hxs, hA.congr (by treq), hPL, hj, hn, ha,
      harr.congr fun i _ => by simp [filled], Unch.refl m _, fun _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  · rintro k t e' le' m' ⟨rfl, jj, p, l, r, hjj, rfl, hcons, hA', hPL', hj', hn', ha', harr', hun',
      hval', hperm'⟩
    apply wp_seq; apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
    apply wp_if_eval
    simp only [Exec.evalExpr, hj', hn', typeof, Rd.lt_ss,
      Rd.lr_lt_nat (show jj < 2 ^ 63 by omega) (show xs.length < 2 ^ 63 by omega), Rd.bool_val_ofbool_int]
    by_cases hlt : jj < xs.length
    · simp only [decide_eq_true hlt, ite_true]
      apply wp_skip
      simp only [seqPost, Post.after_nil]
      rw [List.drop_eq_getElem_cons hlt] at hcons
      obtain ⟨r1, hc1, hcons1⟩ := hcons
      have hl := hA'.le
      apply wp_seq
      refine wp_fastP E hl.1 hl.2 (fun h x hx => hA'.byte (by omega)) hPL' ?_ ?_
      · -- taken: store the number, j++, pos = pos + i + 1, continue
        intro i le2 hi1 hi10 hil hdig hnd hi hv hfr
        have hir := (hA'.byte (x := i) hil).2
        obtain ⟨hxv, rfl⟩ := consumes_fast hc1 hi1 hir hdig hnd
        have ha2 : PTree.get R.a le2 = some (.Vptr bo ofs) := by
          rw [hfr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ha'
        have hj2 : PTree.get R.j le2 = some (.Vlong (lr jj)) := by
          rw [hfr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hj'
        have hn2 : PTree.get R.n le2 = some (.Vlong (lr xs.length)) := by
          rw [hfr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hn'
        have hPL2 := hPL'.fast hfr
        apply wp_seq
        refine wp_storeS harr' (by omega) ha2 hlt hj2 (hxv ▸ hv) ?_
        intro m2 harr2 hun2 hval2 hperm2
        simp only [seqPost, Post.after_nil]
        apply wp_seq
        apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
        apply wp_set_eval
        simp only [Exec.evalExpr, hj2, typeof, Rd.add_si, Rd.lr_incr]
        simp only [seqPost, Post.after_nil]
        apply wp_seq
        apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
        apply wp_set_eval
        have e : Lib.Integers.Int64.add (Lib.Integers.Int64.add (lr (p : Int)) (lr (i : Int)))
            (Cfrontend.Cop.cast_int_long .Signed (ir 1)) = lr ((p + (i + 1) : Nat) : Int) := by
          rw [Rd.lrI_add, Rd.lr_incr]; push_cast; rw [Int.add_assoc]
        simp only [Exec.evalExpr, typeof, temps_gso _ _ (show R.pos ≠ R.j by decide), hPL2.1,
          temps_gso _ _ (show R.i ≠ R.j by decide), hi, Rd.add_ss, Rd.add_si, e]
        simp only [seqPost, Post.after_nil]
        apply wp_continue
        simp only [Post.after]
        refine ⟨rfl, jj, p + (i + 1), l, r.drop (i + 1), hlt, rfl, hcons1, ?_, ⟨temps_gss _ _ _, ?_⟩, ?_, ?_, ?_,
          ?_, hun'.trans hun2, fun z => (hval' z).trans (hval2 z),
          fun z o k p => (hperm' z o k p).trans (hperm2 z o k p)⟩
        · exact ((hA'.pk (a := 0) (b := i + 1) (by omega) (by omega)).drop (j := i + 1) (by omega)).congr
            (by treq)
        · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hPL2.2
        · rw [temps_gso _ _ (by decide), temps_gss]; push_cast; rfl
        · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hn2
        · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact ha2
        · rw [← filled_succ xs vals hlt]; exact harr2
      · -- not taken: the original parse from the entry cursor, store, j++
        intro k le2 hk hkl hfr
        simp only [seqPost]
        refine wp_parse E (t0 := t0 ++ t ++ pk ib p r 0 k) ((hA'.pk (a := 0) (by omega) hkl).congr (by treq))
          (hPL'.fast hfr) hc1 ?_
        intro tr le3 p3 l3 hA3 hPL3 hv3 hfr3
        have hfr23 : ∀ y, y ∉ parseTemps → y ≠ R.v → y ≠ R.d → y ≠ R.i → y ≠ R.q → (∀ k ≤ 10, y ≠ R.tq k) →
            PTree.get y le3 = PTree.get y le' := fun y h1 h2 h3 h4 h5 h6 => by
          rw [hfr3 y h1, hfr y h2 h3 h4 h5 h6]
        have ha3 : PTree.get R.a le3 = some (.Vptr bo ofs) := by
          rw [hfr23 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ha'
        have hj3 : PTree.get R.j le3 = some (.Vlong (lr jj)) := by
          rw [hfr23 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hj'
        have hn3 : PTree.get R.n le3 = some (.Vlong (lr xs.length)) := by
          rw [hfr23 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hn'
        apply wp_seq
        refine wp_storeS harr' (by omega) ha3 hlt hj3 hv3 ?_
        intro m2 harr2 hun2 hval2 hperm2
        simp only [seqPost, Post.after_nil]
        apply wp_seq; apply wp_skip; simp only [seqPost, Post.after_nil]
        apply wp_set_eval
        simp only [Exec.evalExpr, hj3, typeof, Rd.add_si, Rd.lr_incr]
        simp only [Post.after]
        refine ⟨rfl, jj, p3, l3, r1, hlt, rfl, hcons1, hA3.congr (by treq), ⟨?_, ?_⟩, ?_, ?_, ?_,
          ?_, hun'.trans hun2, fun z => (hval' z).trans (hval2 z),
          fun z o k p => (hperm' z o k p).trans (hperm2 z o k p)⟩
        · rw [temps_gso _ _ (by decide)]; exact hPL3.1
        · rw [temps_gso _ _ (by decide)]; exact hPL3.2
        · rw [temps_gss]; push_cast; rfl
        · rw [temps_gso _ _ (by decide)]; exact hn3
        · rw [temps_gso _ _ (by decide)]; exact ha3
        · rw [← filled_succ xs vals hlt]; exact harr2
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false]
      apply wp_break
      have hjl : jj = xs.length := by omega
      subst hjl
      rw [List.drop_length] at hcons
      have hr : rem' = r := hcons
      subst hr
      simp only [seqPost]
      refine hQ _ le' m' p l (hA'.congr (by treq)) hPL' (harr'.congr fun i hi => by simp [filled, hi])
        hun' hval' hperm'
  · rintro k t e' le' m' ⟨rfl, jj, p, l, r, hlt, rfl, hcons, hA', hPL', hj', hn', ha', harr', hun',
      hval', hperm'⟩
    apply wp_skip
    exact ⟨xs.length - (jj + 1), by omega, rfl, jj + 1, p, l, r, hlt, rfl, hcons, hA'.congr (by treq),
      hPL', hj', hn', ha', harr', hun', hval', hperm'⟩

/-- `nv_read_ints` meets `readIntsSpecB`, in a program where its Clight is
`readIntsBody` over the shim's identifiers (`InEnv`) and the locals `st` and `u`. -/
theorem readInts_satisfies (E : InEnv ge sr ib) {f : function} {st u fl : ident}
    (hbody : f.fn_body = readIntsBody st u sr fl ib)
    (hparams : f.fn_params = [(st, tlong), (R.a, tptr tint), (R.n, tlong)])
    (hvars : f.fn_vars = []) (hret : f.fn_return = tlong)
    (hdis : CompCert4Lean.Lib.Coqlib.list_disjoint [st, R.a, R.n] (var_names f.fn_temps))
    (hne : f ≠ Source.dense.fn.nextelement) (hrec : Unrecorded f) (hsa : st ≠ R.a) (hsn : st ≠ R.n)
    (hup : u ≠ R.pos) (hul : u ≠ R.len) (hua : u ≠ R.a) (hun : u ≠ R.n)
    (σ : InState) (pos len : Nat) (rem : List Nat) (xs : List Int) (rem' : List Nat) (b : block)
    (ofs : ptrofs) :
    Satisfies Statement.xi ge (.Internal f) (readIntsSpecB ib σ pos len rem xs rem' b ofs) := by
  refine satisfies_internal (Entry := fun args m₀ e le m => e = empty_env ∧
    le = PTree.set R.n (args.getD 2 .Vundef) (PTree.set R.a (args.getD 1 .Vundef)
      (PTree.set st (args.getD 0 .Vundef) (create_undef_temps f.fn_temps))) ∧ m = m₀) ?_ ?_
    (fun h => absurd h hne) (record := fun R mem eq => absurd eq (hrec R mem))
  · rintro args m ⟨⟨lo, -, rfl⟩, -⟩
    refine ⟨empty_env, _, m, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · rw [hvars]; exact .nil _
    · rw [hparams]
      exact .cons _ (fun h => by simp [var_names] at h; exact h.elim hsa hsn)
        (.cons _ (fun h => by simp [var_names] at h; exact absurd h (by decide))
          (.cons _ (fun h => by cases h) (.nil _)))
    · rw [hparams]; exact hdis
    · rw [hvars]; exact .nil _ _
    · rw [hparams]; rfl
  · rintro args m₀ ⟨⟨lo, hlo, rfl⟩, hC, hxs, hlen, vals, harr⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    have hnv : nvCap = 32768 := rfl
    have hCl := hC.le
    rw [hbody, readIntsBody]
    have hst : PTree.get st (PTree.set R.n (.Vlong (lr xs.length)) (PTree.set R.a (.Vptr b ofs)
        (PTree.set st (.Vlong (packSt pos len lo)) (create_undef_temps f.fn_temps)))) =
        some (.Vlong (packSt pos len lo)) := by
      rw [temps_gso _ _ hsn, temps_gso _ _ hsa, temps_gss]
    refine wp_unpack hup hul (lo := lo) (by omega) (by omega) hlo hst fun le1 hPL1 hfr1 => ?_
    pset [Rd.cast_is, Rd.cast_ir0]
    have hfr2 : ∀ y, y ≠ R.j → y ≠ u → y ≠ R.pos → y ≠ R.len →
        PTree.get y (PTree.set R.j (.Vlong (lr ((0 : Nat) : Int))) le1) =
          PTree.get y (PTree.set R.n (.Vlong (lr xs.length)) (PTree.set R.a (.Vptr b ofs)
            (PTree.set st (.Vlong (packSt pos len lo)) (create_undef_temps f.fn_temps)))) :=
      fun y h1 h2 h3 h4 => by rw [temps_gso _ _ h1, hfr1 y h2 h3 h4]; rfl
    apply wp_seq
    refine wp_intsLoop E (t0 := E0) xs hxs hlen ⟨σ, rfl, SysIn.nil ib, hC⟩
      ⟨by rw [temps_gso _ _ (by decide)]; exact hPL1.1, by rw [temps_gso _ _ (by decide)]; exact hPL1.2⟩
      (temps_gss _ _ _)
      (by rw [hfr2 _ (by decide) hun.symm (by decide) (by decide), temps_gss])
      (by rw [hfr2 _ (by decide) hua.symm (by decide) (by decide), temps_gso _ _ (by decide), temps_gss])
      harr ?_
    · intro tr le' m' p l hA hPL harr' hun' hval' hperm'
      have hl := hA.le
      simp only [seqPost]
      refine wp_intsRet hret (by omega) (by omega) hPL ?_
      obtain ⟨σ', hrun, hok, hC'⟩ := hA
      simp only [Post.after, append_E0, E0_append] at hrun hok ⊢
      exact ⟨σ', p, l, hrun, hok.1, hok.2, hC', rfl, harr', hun', hval', hperm'⟩

end

end NautyVerified.Proofs.IO
