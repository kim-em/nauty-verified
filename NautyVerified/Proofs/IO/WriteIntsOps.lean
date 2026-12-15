import NautyVerified.Proofs.PutCore.C.Call

/-!
# The pieces of the new `nv_put_ints`

The operator cases and machine arithmetic of `nv_put_ints`'s fast path (unpacking
`nv_put_core`'s result `(k << 32) | len`, `m & ~3`, the pointer test `p < e` inside `nv_pis`),
the byte load from `nv_pis`, and the volatile byte copy `o[c] = p[c]` into `nv_outbuf`.
-/

namespace NautyVerified.Proofs.IO.IntsAux

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Proofs.PutCore (Ids ln bytesOf addN andN)
open NautyVerified.Proofs.RefineCells (base)
open NautyVerified.RefineCells (natByte)
open NautyVerified.Proofs.IO.PutAux

set_option linter.unusedSimpArgs false

/-! ## Operator cases -/

section Cases
variable (ce : composite_env) (m : mem) (x y : Lib.Integers.int64) (n : Lib.Integers.int)

theorem and_ss : sem_binary_operation ce .Oand (.Vlong x) tlong (.Vlong y) tlong m =
    some (.Vlong (Lib.Integers.Int64.and x y)) := rfl
theorem shr_si : sem_binary_operation ce .Oshr (.Vlong x) tlong (.Vint n) tint m =
    if Lib.Integers.Int.ltu n Lib.Integers.Int64.iwordsize' then
      some (.Vlong (Lib.Integers.Int64.shr x (Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned n))))
    else none := rfl
theorem notint_s : sem_unary_operation .Onotint (.Vlong x) tlong m =
    some (.Vlong (Lib.Integers.Int64.not x)) := rfl
theorem add_al (b : block) (o : ptrofs) (t : type) (len : Z) (a : attr) :
    sem_binary_operation ce .Oadd (.Vptr b o) (Tarray t len a) (.Vlong y) tlong m =
      some (.Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (sizeof ce t)) (Ptrofs.of_int64 y)))) := rfl
theorem add_is : sem_binary_operation ce .Oadd (.Vint n) tint (.Vlong y) tlong m =
    some (.Vlong (Lib.Integers.Int64.add (cast_int_long .Signed n) y)) := rfl
theorem cast_si : sem_cast (.Vlong y) tlong tint m =
    some (.Vint (Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned y))) := rfl
theorem cast_ss : sem_cast (.Vlong y) tlong tlong m = some (.Vlong y) := rfl
theorem cast_au (b : block) (o : ptrofs) :
    sem_cast (.Vptr b o) (tarray tuchar 32768) (tptr tuchar) m = some (.Vptr b o) := rfl
theorem cast_pi (b : block) (o : ptrofs) :
    sem_cast (.Vptr b o) (tptr tint) (tptr tint) m = some (.Vptr b o) := rfl
theorem le_uu : sem_binary_operation ce .Ole (.Vlong x) tulong (.Vlong y) tulong m =
    some (Val.of_bool (!Lib.Integers.Int64.ltu y x)) := rfl
end Cases

/-! ## Machine arithmetic -/

theorem toInt_ln {a : Nat} (h : a < 2 ^ 63) : (bv64 (ln a)).toInt = a := by
  rw [bv64_repr, intOfZ_zOfInt, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

/-- `r & 0xffffffff` -/
theorem lo32N {K L : Nat} (hL : L < 2 ^ 32) (h : K * 2 ^ 32 + L < 2 ^ 64) :
    Lib.Integers.Int64.and (ln (K * 2 ^ 32 + L)) (Lib.Integers.Int64.repr (zOfInt 4294967295)) = ln L := by
  rw [show Lib.Integers.Int64.repr (zOfInt 4294967295) = ln (2 ^ 32 - 1) from rfl,
    andN h (by decide)]
  change ln ((K * 2 ^ 32 + L) &&& (2 ^ 32 - 1)) = ln L
  rw [Nat.and_two_pow_sub_one_eq_mod]
  congr 2; omega

theorem bv64_shr (x y : Lib.Integers.int64) :
    bv64 (Lib.Integers.Int64.shr x y) = BitVec.ofInt 64 ((bv64 x).toInt / 2 ^ (bv64 y).toNat) :=
  toBV_shr (by decide) x y

/-- `r >> 32`, signed, of a nonnegative `r`. -/
theorem shr32N {a : Nat} (h : a < 2 ^ 63) :
    Lib.Integers.Int64.shr (ln a) (ln 32) = ln (a / 2 ^ 32) := by
  apply bv64_inj.1
  rw [bv64_shr, toInt_ln h,
    PutCore.toNat_ln (by decide), bv64_repr, intOfZ_zOfInt]
  congr 1

theorem hi32 {K L : Nat} (hL : L < 2 ^ 32) : (K * 2 ^ 32 + L) / 2 ^ 32 = K := by omega

/-- The mask `~3L`. -/
def M3 : Nat := 2 ^ 64 - 4

theorem not3 : Lib.Integers.Int64.not (Lib.Integers.Int64.repr (zOfInt 3)) = ln M3 := by
  apply bv64_inj.1
  rw [bv64_not, bv64_repr, bv64_repr, intOfZ_zOfInt, intOfZ_zOfInt]
  decide

theorem andM3 {a : Nat} (h : a < 2 ^ 64) :
    Lib.Integers.Int64.and (ln a) (Lib.Integers.Int64.not (Lib.Integers.Int64.repr (zOfInt 3))) =
      ln (Nat.land a M3) := by
  rw [not3, andN h (by decide)]

theorem land_M3_le (a : Nat) : Nat.land a M3 ≤ a := Nat.and_le_left

theorem land_M3_mod (a : Nat) : Nat.land a M3 % 4 = 0 := by
  have h := Nat.and_two_pow_sub_one_eq_mod (Nat.land a M3) 2
  rw [← h]
  show (a &&& M3) &&& 3 = 0
  rw [Nat.and_assoc, show M3 &&& 3 = 0 by decide]
  exact Nat.and_zero a

/-! ## `nv_pis` -/

theorem unsigned_of_base {o : ptrofs} {c : Nat} (h : base o = c) : Ptrofs.unsigned o = zOfInt c := by
  rw [← zOfInt_intOfZ (Ptrofs.unsigned o)]; exact congrArg zOfInt h

theorem vp_pis {m : mem} {bp : block} (h : PisOk m bp) {c : Nat} (hc : c < 32768) :
    Mem.valid_pointer m bp (zOfInt c) = true := by
  have hp := h.2 (zOfInt c) ⟨by simp only [Z_le_iff, intOfZ_zOfInt]; omega,
    by simp only [Z_lt_iff, intOfZ_zOfInt]; omega⟩
  exact (Mem.valid_pointer_nonempty_perm m bp _).2 (Mem.perm_implies _ _ _ _ _ _ hp (.perm_any_N _))

/-- `p < e` for two pointers into `nv_pis`. -/
theorem lt_pis {m : mem} {bp : block} (h : PisOk m bp) {o1 o2 : ptrofs} {c1 c2 : Nat}
    (h1 : base o1 = c1) (h2 : base o2 = c2) (hc1 : c1 < 32768) (hc2 : c2 < 32768) :
    Val.cmplu_bool (Mem.valid_pointer m) .Clt (.Vptr bp o1) (.Vptr bp o2) = some (decide (c1 < c2)) := by
  rw [cmplu_same _ _ _ _ _ (by rw [unsigned_of_base h1, vp_pis h hc1, Bool.true_or])
    (by rw [unsigned_of_base h2, vp_pis h hc2, Bool.true_or])]
  congr 1
  show Ptrofs.ltu o1 o2 = _
  rw [bvp_ltu]
  simp only [base, intOfZ_Ptrofs_unsigned] at h1 h2
  simp only [decide_eq_decide]; omega

theorem decode_byte {v : Nat} (hv : v < 256) :
    decode_val .Mint8unsigned [.Byte (natByte v)] = .Vint (ir (v : Int)) := by
  have h := RefineCells.decode_int_le (l := [v]) (by simpa using hv)
  simp only [List.map_cons, List.map_nil] at h
  simp only [decode_val, proj_bytes, h]
  rw [show RefineCells.le [v] = v by simp [RefineCells.le]]
  exact congrArg Common.Values.val.Vint (zext8 hv)

theorem getElem!_mem' {T : List Nat} {i : Nat} (h : i < T.length) : T[i]! ∈ T := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem _

/-- A byte of `nv_pis`'s contents `T`. -/
theorem load_pis {m : mem} {bp : block} {T : List Nat}
    (hT : Mem.loadbytes m bp (zOfInt 0) (zOfInt T.length) = some (bytesOf T))
    (hb : ∀ v ∈ T, v < 256) {i : Nat} (hi : i < T.length) :
    Mem.load .Mint8unsigned m bp (zOfInt i) = some (.Vint (ir T[i]!)) := by
  have h1 := RefineCells.loadbytes_sub hT (s := i) (k := 1) (by omega)
  have hl : i < (bytesOf T).length := by rw [PutCore.length_bytesOf]; exact hi
  rw [List.drop_eq_getElem_cons hl, List.take_succ_cons, List.take_zero,
    show (0 : Int) + ((i : Nat) : Int) = (i : Int) by omega] at h1
  have h2 := Mem.loadbytes_load .Mint8unsigned m bp _ _ h1 (by
    show ZArith.BinInt.Z.divide _ _
    exact ⟨zOfInt i, by apply (Z_eq_iff _ _).2; simp [align_chunk]⟩)
  rw [h2]
  have e : (bytesOf T)[i] = .Byte (natByte T[i]!) := by
    simp only [bytesOf, List.getElem_map, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
  rw [e, decode_byte (hb _ (getElem!_mem' hi))]

/-! ## The volatile byte copy -/

/-- A volatile byte store of `v` into `nv_outbuf` at `oo`. -/
theorem wp_vcopy {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {ad va : expr} {oo : ptrofs} {v : Nat} (hv : v < 256)
    (had : Exec.evalExpr ge empty_env le m ad = some (.Vptr E.bOb oo)) (hta : typeof ad = tptr vuchar)
    (hva : Exec.evalExpr ge empty_env le m va = some (.Vint (ir (v : Int)))) (htv : typeof va = tuchar)
    (hQ : Q.normal [.Event_vstore .Mint8unsigned ob oo (.EVint (ir (v : Int)))] empty_env le m) :
    Wp Statement.xi ge f (.Sbuiltin none (.EF_vstore .Mint8unsigned) [tptr vuchar, vuchar] [ad, va])
      Q empty_env le m := by
  refine wp_builtin (vargs := [.Vptr E.bOb oo, .Vint (ir (v : Int))]) (vres := .Vundef) (m' := m) ?_ ?_ hQ
  · simp only [Exec.evalExprlist, had, hva, hta, htv, Exec.cast_pp, cast_uc_vuc, zext8 hv]
  · refine .volatile_store_sem_intro _ _ _ _ _ _ (.volatile_store_vol _ _ _ _ ob (.EVint (ir (v : Int))) _
      E.volatile_ob E.find_ob ?_)
    rw [load_result_byte hv]
    exact .ev_match_int _

/-- `p + c` for a byte pointer `p` at `b`. -/
theorem base_step {ce : composite_env} {t : type} (ht : intOfZ (sizeof ce t) = 1) {o : ptrofs} {b c : Nat}
    (ho : base o = b) (hc : c < 2 ^ 31) (h : b + c < 2 ^ 64) :
    base (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (sizeof ce t)) (Ptrofs.of_ints (ir (c : Int))))) = b + c := by
  unfold base
  rw [addr_elem o (sizeof ce t) .Mint8unsigned ht ho (by omega)
    (by rw [show csize .Mint8unsigned = 1 from rfl]; omega)]
  rw [elemOfs, intOfZ_zOfInt, show csize .Mint8unsigned = 1 from rfl]
  omega

/-- `o` and `p` in the copy: `o` at `nv_outbuf + |B| + c`, `p` at `nv_pis + c`. -/
def CopySt (I : Ids) (bOb bp : block) (B : List Nat) (c : Nat) (le : temp_env) : Prop :=
  (∃ oo, PTree.get I.o le = some (.Vptr bOb oo) ∧ base oo = B.length + c) ∧
  (∃ op, PTree.get PutCore.id.p le = some (.Vptr bp op) ∧ base op = c)

theorem byte_at {B T : List Nat} {i : Nat} (h : i < T.length) : (B ++ T)[B.length + i]! = T[i]! := by
  rw [getD_append_right (by omega), Nat.add_sub_cancel_left]

/-- `o[c] = p[c];` -/
theorem wp_cp {ge : genv} {I : Ids} (E : OutEnv ge I.sw I.ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {t0 : trace} {P F : List Nat} {bp : block} {B T : List Nat} {c0 : Nat}
    (hT : Mem.loadbytes m bp (zOfInt 0) (zOfInt T.length) = some (bytesOf T)) (hT256 : ∀ v ∈ T, v < 256)
    (hBT : B.length + T.length ≤ 32749) (c : Nat) (hc : c < 4) (hi : c0 + c < T.length)
    (hst : CopySt I E.bOb bp B c0 le)
    (hW : Wrote I.ob t0 P F (· < B.length + (c0 + c)) (fun q => (B ++ T)[q]!))
    (hQ : ∀ t, Wrote I.ob (t0 ++ t) P F (· < B.length + (c0 + c + 1)) (fun q => (B ++ T)[q]!) →
      Q.normal t empty_env le m) :
    Wp Statement.xi ge f (PutCore.cp I (c : Int)) Q empty_env le m := by
  obtain ⟨⟨oo, ho, hbo⟩, ⟨op, hp, hbp⟩⟩ := hst
  apply PutCore.wp_sk
  have hX := unsigned_of_base (base_step (ce := ge.genv_cenv) (t := tuchar) rfl hbp (c := c) (by omega)
    (by omega))
  have hO := base_step (ce := ge.genv_cenv) (t := vuchar) rfl (b := B.length + c0)
    (by rw [hbo]; push_cast; rfl) (c := c) (by omega) (by omega)
  have hv := hT256 _ (getElem!_mem' hi)
  have hoff : Statement.offsetOf (Ptrofs.add oo (Ptrofs.mul (Ptrofs.repr (sizeof ge.genv_cenv vuchar))
      (Ptrofs.of_ints (ir (c : Int))))) = ((B.length + (c0 + c) : Nat) : Int) := by
    rw [Statement.offsetOf]; exact hO.trans (by push_cast; omega)
  refine wp_vcopy E (oo := Ptrofs.add oo (Ptrofs.mul (Ptrofs.repr (sizeof ge.genv_cenv vuchar))
      (Ptrofs.of_ints (ir (c : Int))))) hv ?_ rfl ?_ rfl ?_
  · simp only [Exec.evalExpr, Exec.evalLvalue, ho, typeof, Exec.add_pi]
  · simp only [Exec.evalExpr, hp, typeof, Exec.add_pi, Exec.derefLoc, Cfrontend.Ctypes.access_mode,
      Mem.loadv, hX, load_pis hT hT256 hi]
  · refine hQ _ ((hW.store hoff (by unfold Statement.nvCap; omega) hv).mono fun q hq => ?_)
    by_cases hqe : q = B.length + (c0 + c)
    · subst hqe
      exact ⟨.inr rfl, by rw [ite_eq_left rfl, byte_at hi]⟩
    · exact ⟨.inl (by omega), by rw [ite_eq_right hqe]⟩

/-- `*o = *p;` -/
theorem wp_cp1 {ge : genv} {I : Ids} (E : OutEnv ge I.sw I.ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {t0 : trace} {P F : List Nat} {bp : block} {B T : List Nat} {c0 : Nat}
    (hT : Mem.loadbytes m bp (zOfInt 0) (zOfInt T.length) = some (bytesOf T)) (hT256 : ∀ v ∈ T, v < 256)
    (hBT : B.length + T.length ≤ 32749) (hi : c0 < T.length)
    (hst : CopySt I E.bOb bp B c0 le)
    (hW : Wrote I.ob t0 P F (· < B.length + c0) (fun q => (B ++ T)[q]!))
    (hQ : ∀ t, Wrote I.ob (t0 ++ t) P F (· < B.length + (c0 + 1)) (fun q => (B ++ T)[q]!) →
      Q.normal t empty_env le m) :
    Wp Statement.xi ge f (Set.sk (.Sbuiltin none (.EF_vstore .Mint8unsigned) [tptr vuchar, vuchar]
        [.Eaddrof (.Ederef (.Etempvar I.o (tptr vuchar)) vuchar) (tptr vuchar),
         .Ederef (.Etempvar PutCore.id.p (tptr tuchar)) tuchar])) Q empty_env le m := by
  obtain ⟨⟨oo, ho, hbo⟩, ⟨op, hp, hbp⟩⟩ := hst
  apply PutCore.wp_sk
  have hX := unsigned_of_base hbp
  have hv := hT256 _ (getElem!_mem' hi)
  have hoff : Statement.offsetOf oo = ((B.length + c0 : Nat) : Int) := by
    rw [Statement.offsetOf]; exact (show base oo = _ from hbo).trans (by push_cast; rfl)
  refine wp_vcopy E (oo := oo) hv ?_ rfl ?_ rfl ?_
  · simp only [Exec.evalExpr, Exec.evalLvalue, ho, typeof]
  · simp only [Exec.evalExpr, hp, typeof, Exec.derefLoc, Cfrontend.Ctypes.access_mode,
      Mem.loadv, hX, load_pis hT hT256 hi]
  · refine hQ _ ((hW.store hoff (by unfold Statement.nvCap; omega) hv).mono fun q hq => ?_)
    by_cases hqe : q = B.length + c0
    · subst hqe
      exact ⟨.inr rfl, by rw [ite_eq_left rfl, byte_at hi]⟩
    · exact ⟨.inl (by omega), by rw [ite_eq_right hqe]⟩

theorem ids_ne {I : Ids} (hI : I = PutCore.denseIds ∨ I = PutCore.sparseIds) :
    I.e ≠ I.o ∧ I.e ≠ PutCore.id.p ∧ I.o ≠ PutCore.id.p := by
  rcases hI with rfl | rfl <;> decide

/-- `while (p < e) { o[0..3] = p[0..3]; o += 4; p += 4; }`, from `0` to `L4`. -/
theorem wp_copy4 {ge : genv} {I : Ids} (hI : I = PutCore.denseIds ∨ I = PutCore.sparseIds)
    (E : OutEnv ge I.sw I.ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {t0 : trace} {P F : List Nat} {bp : block} {B T : List Nat}
    (hpis : PisOk m bp)
    (hT : Mem.loadbytes m bp (zOfInt 0) (zOfInt T.length) = some (bytesOf T)) (hT256 : ∀ v ∈ T, v < 256)
    (hBT : B.length + T.length ≤ 32749) {L4 : Nat} (hL4 : L4 ≤ T.length) (h4 : L4 % 4 = 0)
    (hst : CopySt I E.bOb bp B 0 le) {oe : ptrofs} (he : PTree.get I.e le = some (.Vptr bp oe))
    (hbe : base oe = L4)
    (hW : Wrote I.ob t0 P F (· < B.length) (fun q => (B ++ T)[q]!))
    (hQ : ∀ t le', CopySt I E.bOb bp B L4 le' →
      Wrote I.ob (t0 ++ t) P F (· < B.length + L4) (fun q => (B ++ T)[q]!) →
      (∀ k, k ≠ I.o → k ≠ PutCore.id.p → PTree.get k le' = PTree.get k le) → Q.normal t empty_env le' m) :
    Wp Statement.xi ge f (PutCore.copy4 I) Q empty_env le m := by
  have hne := ids_ne hI
  let Inv := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧ m' = m ∧
    ∃ c, c ≤ L4 ∧ c % 4 = 0 ∧ r = L4 - c ∧ CopySt I E.bOb bp B c le' ∧
      Wrote I.ob (t0 ++ t) P F (· < B.length + c) (fun q => (B ++ T)[q]!) ∧
      (∀ k, k ≠ I.o → k ≠ PutCore.id.p → PTree.get k le' = PTree.get k le)
  refine wp_loop (I := Inv) (J := fun r t e' le' m' => ∃ r', r' < r ∧ Inv r' t e' le' m') (n := L4) ?_ ?_
    ⟨rfl, rfl, 0, Nat.zero_le _, rfl, by omega, hst, by simpa using hW, fun _ _ _ => rfl⟩
  · rintro r t e' le' m' ⟨rfl, rfl, c, hc, hc4, rfl, ⟨⟨oo, ho, hbo⟩, ⟨op, hp, hbp⟩⟩, hW', hfr⟩
    have he' : PTree.get I.e le' = some (.Vptr bp oe) := by rw [hfr _ hne.1 hne.2.1, he]
    have hst' : CopySt I E.bOb bp B c le' := ⟨⟨oo, ho, hbo⟩, ⟨op, hp, hbp⟩⟩
    apply wp_seq; simp only [seqPost]
    apply PutCore.wp_sk
    apply wp_if_eval
    simp only [Exec.evalExpr, hp, he', typeof, Exec.lt_pp, lt_pis hpis hbp hbe (by omega) (by omega),
      Option.map, Exec.bool_of_bool]
    by_cases hlt : c < L4
    · simp only [decide_eq_true hlt, ↓reduceIte]
      apply wp_skip
      simp only [PutCore.after_E0']
      have h44 : c + 4 ≤ L4 := by omega
      apply wp_seq
      refine wp_cp E hT hT256 hBT 0 (by decide) (by omega) hst' (by simpa using hW') fun t1 hW1 => ?_
      simp only [seqPost]
      apply wp_seq
      refine wp_cp E hT hT256 hBT 1 (by decide) (by omega) hst' (by simpa using hW1) fun t2 hW2 => ?_
      simp only [seqPost, after_after]
      apply wp_seq
      refine wp_cp E hT hT256 hBT 2 (by decide) (by omega) hst' (by simpa using hW2) fun t3 hW3 => ?_
      simp only [seqPost, after_after]
      apply wp_seq
      refine wp_cp E hT hT256 hBT 3 (by decide) (by omega) hst' (by simpa using hW3) fun t4 hW4 => ?_
      simp only [seqPost, after_after]
      apply wp_seq
      apply PutCore.wp_sk
      apply wp_set_eval
      simp only [Exec.evalExpr, ho, typeof, Exec.add_pi]
      simp only [seqPost, PutCore.after_E0']
      apply PutCore.wp_sk
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gso _ _ hne.2.2.symm, hp, typeof, Exec.add_pi]
      simp only [Post.after, E0_append, append_E0]
      refine ⟨L4 - (c + 4), by omega, rfl, rfl, c + 4, h44, by omega, rfl, ⟨⟨Ptrofs.add oo (Ptrofs.mul (Ptrofs.repr (sizeof ge.genv_cenv vuchar)) (Ptrofs.of_ints (Lib.Integers.Int.repr (zOfInt 4)))), ?_, ?_⟩,
          ⟨Ptrofs.add op (Ptrofs.mul (Ptrofs.repr (sizeof ge.genv_cenv tuchar)) (Ptrofs.of_ints (Lib.Integers.Int.repr (zOfInt 4)))), temps_gss _ _ _, ?_⟩⟩,
        ?_, ?_⟩
      · rw [temps_gso _ _ hne.2.2, temps_gss]
      · exact (base_step (ce := ge.genv_cenv) (t := vuchar) rfl (b := B.length + c)
          (by rw [hbo]; push_cast; rfl) (c := 4) (by omega) (by omega)).trans (by push_cast; omega)
      · exact (base_step (ce := ge.genv_cenv) (t := tuchar) rfl hbp (c := 4) (by omega) (by omega)).trans
          (by push_cast; omega)
      · have := hW4
        simp only [trace_append_assoc] at this ⊢
        refine this.mono fun q hq => ⟨by omega, rfl⟩
      · intro k h1 h2
        rw [temps_gso _ _ h2, temps_gso _ _ h1]; exact hfr k h1 h2
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      apply wp_break
      have hcL : c = L4 := by omega
      subst hcL
      simp only [Post.after, append_E0]
      exact hQ _ le' hst' hW' hfr
  · rintro r t e' le' m' ⟨r', hr', hI'⟩
    apply wp_skip
    exact ⟨r', hr', by simpa using hI'⟩

/-- `while (p < e) { *o = *p; o++; p++; }`, from `c0` to `|T|`. -/
theorem wp_copy1 {ge : genv} {I : Ids} (hI : I = PutCore.denseIds ∨ I = PutCore.sparseIds)
    (E : OutEnv ge I.sw I.ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {t0 : trace} {P F : List Nat} {bp : block} {B T : List Nat}
    (hpis : PisOk m bp)
    (hT : Mem.loadbytes m bp (zOfInt 0) (zOfInt T.length) = some (bytesOf T)) (hT256 : ∀ v ∈ T, v < 256)
    (hBT : B.length + T.length ≤ 32749) {c0 : Nat} (hc0 : c0 ≤ T.length)
    (hst : CopySt I E.bOb bp B c0 le) {oe : ptrofs} (he : PTree.get I.e le = some (.Vptr bp oe))
    (hbe : base oe = T.length)
    (hW : Wrote I.ob t0 P F (· < B.length + c0) (fun q => (B ++ T)[q]!))
    (hQ : ∀ t le', Wrote I.ob (t0 ++ t) P F (· < B.length + T.length) (fun q => (B ++ T)[q]!) →
      (∀ k, k ≠ I.o → k ≠ PutCore.id.p → PTree.get k le' = PTree.get k le) → Q.normal t empty_env le' m) :
    Wp Statement.xi ge f (PutCore.copy1 I) Q empty_env le m := by
  have hne := ids_ne hI
  let Inv := fun (r : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => e' = empty_env ∧ m' = m ∧
    ∃ c, c ≤ T.length ∧ r = T.length - c ∧ CopySt I E.bOb bp B c le' ∧
      Wrote I.ob (t0 ++ t) P F (· < B.length + c) (fun q => (B ++ T)[q]!) ∧
      (∀ k, k ≠ I.o → k ≠ PutCore.id.p → PTree.get k le' = PTree.get k le)
  refine wp_loop (I := Inv) (J := fun r t e' le' m' => ∃ r', r' < r ∧ Inv r' t e' le' m')
    (n := T.length - c0) ?_ ?_
    ⟨rfl, rfl, c0, hc0, rfl, hst, by simpa using hW, fun _ _ _ => rfl⟩
  · rintro r t e' le' m' ⟨rfl, rfl, c, hc, rfl, ⟨⟨oo, ho, hbo⟩, ⟨op, hp, hbp⟩⟩, hW', hfr⟩
    have he' : PTree.get I.e le' = some (.Vptr bp oe) := by rw [hfr _ hne.1 hne.2.1, he]
    have hst' : CopySt I E.bOb bp B c le' := ⟨⟨oo, ho, hbo⟩, ⟨op, hp, hbp⟩⟩
    apply wp_seq; simp only [seqPost]
    apply PutCore.wp_sk
    apply wp_if_eval
    simp only [Exec.evalExpr, hp, he', typeof, Exec.lt_pp, lt_pis hpis hbp hbe (by omega) (by omega),
      Option.map, Exec.bool_of_bool]
    by_cases hlt : c < T.length
    · simp only [decide_eq_true hlt, ↓reduceIte]
      apply wp_skip
      simp only [PutCore.after_E0']
      apply wp_seq
      refine wp_cp1 E hT hT256 hBT hlt hst' hW' fun t1 hW1 => ?_
      simp only [seqPost]
      apply wp_seq
      apply PutCore.wp_sk
      apply wp_set_eval
      simp only [Exec.evalExpr, ho, typeof, Exec.add_pi]
      simp only [seqPost, PutCore.after_E0']
      apply PutCore.wp_sk
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gso _ _ hne.2.2.symm, hp, typeof, Exec.add_pi]
      simp only [Post.after, E0_append, append_E0]
      refine ⟨T.length - (c + 1), by omega, rfl, rfl, c + 1, hlt, rfl, ⟨⟨Ptrofs.add oo (Ptrofs.mul (Ptrofs.repr (sizeof ge.genv_cenv vuchar)) (Ptrofs.of_ints (Lib.Integers.Int.repr (zOfInt 1)))), ?_, ?_⟩,
          ⟨Ptrofs.add op (Ptrofs.mul (Ptrofs.repr (sizeof ge.genv_cenv tuchar)) (Ptrofs.of_ints (Lib.Integers.Int.repr (zOfInt 1)))), temps_gss _ _ _, ?_⟩⟩,
        ?_, ?_⟩
      · rw [temps_gso _ _ hne.2.2, temps_gss]
      · exact (base_step (ce := ge.genv_cenv) (t := vuchar) rfl (b := B.length + c)
          (by rw [hbo]; push_cast; rfl) (c := 1) (by omega) (by omega)).trans (by push_cast; omega)
      · exact (base_step (ce := ge.genv_cenv) (t := tuchar) rfl hbp (c := 1) (by omega) (by omega)).trans
          (by push_cast; omega)
      · have := hW1
        simp only [trace_append_assoc] at this ⊢
        exact this
      · intro k h1 h2
        rw [temps_gso _ _ h2, temps_gso _ _ h1]; exact hfr k h1 h2
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      apply wp_break
      have hcL : c = T.length := by omega
      rw [hcL] at hW'
      simp only [Post.after, append_E0]
      exact hQ _ le' hW' hfr
  · rintro r t e' le' m' ⟨r', hr', hI'⟩
    apply wp_skip
    exact ⟨r', hr', by simpa using hI'⟩

/-- `nv_put`'s body after the flush (with the slow path's count-loop temporary) up to `tail`:
with `Bf` pending after the flush trace `t1`, appends `lineD x`. -/
theorem wp_slowCore {ge : genv} {sw ob : ident} (E : OutEnv ge sw ob) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {tail : statement} {t1 : trace} {P F Bf : List Nat} (x : Int)
    (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hW1 : Wrote ob t1 P F (· < Bf.length) (fun i => Bf[i]!)) (hFB : F ++ Bf = P) (hBf : Bf.length ≤ 32744)
    (hpos1 : PTree.get PI.pos le = some (.Vint (ir Bf.length)))
    (hxv1 : PTree.get PI.x le = some (.Vlong (lr x)))
    (hQ : ∀ t le' (P' : List Nat), P'.length ≤ putMax → Appends ob (t1 ++ t) P (lineD x) P' →
      Exec.evalExpr ge empty_env le' m nextPos = some (.Vint (ir P'.length)) →
      (∀ k, k ≠ PI.pos → k ≠ PI.w → k ≠ PI.t → k ≠ PI.len → k ≠ PI.i → k ≠ PutCore.id.tmp →
        PTree.get k le' = PTree.get k le) →
      Wp Statement.xi ge f tail (Q.after t) empty_env le' m) :
    Wp Statement.xi ge f (.Ssequence (putSign ob) (.Ssequence putLen (.Ssequence putT
      (.Ssequence (putCountT PutCore.id.tmp) (.Ssequence putI (.Ssequence (putNl ob)
        (.Ssequence (putDigits ob) tail))))))) Q empty_env le m := by
  apply wp_seq
  refine wp_putSign E x hx1 hx2 Bf hBf hW1 hpos1 hxv1 fun t2 le2 hW2 hpos2 hw2 ho2 => ?_
  simp only [seqPost, after_after]
  -- `len = 1; t = 10;`
  apply wp_seq; simp only [seqPost]
  apply wp_seq; simp only [seqPost]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, after_after, after_E0, append_E0]
  apply wp_seq; simp only [seqPost]
  apply wp_seq; simp only [seqPost]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, typeof, cast_i_ul, c10, after_after, after_E0, append_E0]
  -- the count loop
  let B := Bf ++ sgn x
  let N := x.natAbs
  have hN : N ≤ 2 ^ 63 := by omega
  have hBl : B.length ≤ 32745 := by
    simp only [B, List.length_append, sgn]; split <;> simp <;> omega
  apply wp_seq
  refine wp_putCountT (Or.inr rfl) N hN (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), hw2])
    (by rw [temps_gso _ _ (by decide), temps_gss]) (by rw [temps_gss]; rfl) fun le3 hl3 ho3 => ?_
  simp only [seqPost, after_after, after_E0, append_E0]
  have hpos3 : PTree.get PI.pos le3 = some (.Vint (ir B.length)) := by
    rw [ho3 _ (by decide) (by decide) (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
      hpos2]
  have hw3 : PTree.get PI.w le3 = some (.Vlong (lr N)) := by
    rw [ho3 _ (by decide) (by decide) (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
      hw2]
  -- `i = pos + len;`
  apply wp_seq; simp only [seqPost]
  apply wp_seq; simp only [seqPost]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, hpos3, hl3, typeof, Exec.add_ii, ir_add, after_after, after_E0, append_E0]
  -- the newline
  have hL19 : (lsb N).length ≤ 19 := lsb_length_le hN
  apply wp_seq
  unfold putNl
  apply wp_seq; simp only [seqPost]
  apply wp_skip
  simp only [after_E0]
  refine wp_vst E PI.i (B.length + (lsb N).length) (by omega)
    (by rw [temps_gss]; push_cast; rfl) (ci 10 tint) 10 (by decide) _ rfl
    (by simp only [typeof, Exec.cast_i_uc]
        exact congrArg (fun z => some (Common.Values.val.Vint z)) (zext8 (b := 10) (by decide)))
    fun o ho => ?_
  simp only [seqPost, after_after]
  -- the digits
  have hW3 := (hW2.store ho (by unfold Statement.nvCap; omega) (show 10 < 256 by decide)).mono
    (K' := fun q => q < B.length ∨ q = B.length + (lsb N).length) (W' := fun q => (lineT B N)[q]!)
    fun q hq => by
      by_cases hqe : q = B.length + (lsb N).length
      · subst hqe
        exact ⟨.inr rfl, by rw [ite_eq_left rfl, lineT_nl]⟩
      · have hq' : q < B.length := hq.resolve_right hqe
        exact ⟨.inl hq', by rw [ite_eq_right hqe, lineT_lt hq']⟩
  apply wp_seq
  refine wp_putDigits E B N hN hBl hW3 (temps_gss _ _ _)
    (by rw [temps_gso _ _ (by decide), hpos3])
    (by rw [temps_gso _ _ (by decide), hw3]) fun t4 le4 hW4 ho4 => ?_
  simp only [seqPost, after_after]
  have hlen : (lineT B N).length ≤ putMax := by
    rw [length_lineT]; unfold putMax Statement.nvCap; omega
  rw [after_after_list, after_after]
  refine hQ _ le4 (lineT B N) hlen ?_ ?_ ?_
  · have := hW4.appends (fun q hq => ⟨hq, rfl⟩) (by unfold putMax at hlen; omega) (lineT_eq x hFB)
    rw [← trace_append_assoc, ← trace_append_assoc]; exact this
  · have hpos4 : PTree.get PI.pos le4 = some (.Vint (ir B.length)) := by
      rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide), hpos3]
    have hl4 : PTree.get PI.len le4 = some (.Vint (ir (lsb N).length)) := by
      rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide), hl3]
    simp only [nextPos, Exec.evalExpr, hpos4, hl4, typeof, Exec.add_ii, ir_add, length_lineT]
    push_cast; rfl
  · intro k h1 h2 h3 h4 h5 h6
    rw [ho4 _ h5 h2, temps_gso _ _ h5, ho3 _ h4 h3 h6, temps_gso _ _ h3, temps_gso _ _ h4,
      ho2 _ h1 h2]

end NautyVerified.Proofs.IO.IntsAux
