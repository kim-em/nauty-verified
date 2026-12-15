import NautyVerified.Proofs.PutCore.C.Steps
import NautyVerified.Proofs.Bestcell.Agree

/-!
# `nv_put_core` stores a word into `buf`

`BufAt m bb ob B`: `buf` (`NV_CAP` writable bytes at `bb`, `ob`) holds `B`. `wp_bytes`:
`for (b = 0; b < 8; b++) buf[len + b] = (unsigned char)(v >> (8 * b));` stores the 8 bytes of
`v` at `len`, each store inside `buf`.
-/

namespace NautyVerified.Proofs.PutCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Hybrid.Footprint (Agrees InWritten Loc)
open NautyVerified.PutCore (Par Dom Small cap)
open NautyVerified.Proofs.RefineCells (base)
open CompCert4Lean.Cfrontend.Cop (cast_int_long)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls} {ge : genv}

/-- `buf` holds `B`: `NV_CAP` writable bytes. -/
structure BufAt (m : mem) (bb : block) (ob : ptrofs) (B : List Nat) : Prop where
  load : Mem.loadbytes m bb (zOfInt (base ob)) (zOfInt (cap : Nat)) = some (bytesOf B)
  len : B.length = cap
  wr : ∀ z : Int, base ob ≤ z → z < base ob + cap → Mem.perm m bb (zOfInt z) .Cur .Writable
  fit : base ob + cap < 2 ^ 64

/-- What a store into `buf` keeps: the other blocks, and the agreement with the entry memory
`m₀` outside the written regions `ls`. -/
structure Stores (m₀ m : mem) (bb : block) (ls : List Loc) : Prop where
  unch : Unch m₀ m (· = bb)
  agrees : Agrees m₀ ls m

theorem Stores.refl (m : mem) (bb : block) (ls : List Loc) : Stores m m bb ls :=
  ⟨Unch.refl _ _, Agrees.refl _ _⟩

theorem zext_ir (q : Nat) : Lib.Integers.Int.zero_ext (zOfInt 8) (ir (q : Int)) = ir ((q % 256 : Nat) : Int) := by
  apply bv32_inj.1
  apply BitVec.eq_of_toNat_eq
  have h := Lib.Integers.Int.zero_ext_mod_proof_api (zOfInt 8) (ir q)
    ⟨by change (0 : Int) ≤ 8; omega, by change (8 : Int) < 32; omega⟩
  have h2 := congrArg intOfZ h
  have e1 : intOfZ (two_p (zOfInt 8)) = 256 := by decide
  rw [IO.PutAux.intOfZ_mod_pos _ _ (by rw [e1]; omega), e1] at h2
  simp only [intOfZ_Int_unsigned, bv32_ir, BitVec.toNat_ofInt] at h2 ⊢
  simp only [Nat.reducePow, Int.reducePow] at h2 ⊢
  rw [show ∀ x : Int, x.emod 256 = x % 256 from fun _ => rfl] at h2
  omega

/-- A byte store into `buf`. -/
theorem BufAt.store {m₀ m : mem} {bb : block} {ob : ptrofs} {B : List Nat} {ls : List Loc}
    (h : BufAt m bb ob B) (hs : Stores m₀ m bb ls)
    (hW : ∀ z : Z, base ob ≤ intOfZ z → intOfZ z < base ob + cap → InWritten ls bb z)
    {i v : Nat} (hi : i < cap) (hv : v < 256) :
    ∃ m', Mem.store .Mint8unsigned m bb (zOfInt (base ob + i)) (.Vint (ir (v : Int))) = some m' ∧
      BufAt m' bb ob (B.set i v) ∧ Stores m₀ m' bb ls := by
  have s1 : intOfZ (Common.Memdata.size_chunk .Mint8unsigned) = 1 := rfl
  have s2 : Common.Memdata.size_chunk_nat .Mint8unsigned = 1 := rfl
  have hva : Mem.valid_access m .Mint8unsigned bb (zOfInt (base ob + i)) .Writable := by
    refine ⟨fun z hz => ?_, ?_⟩
    · have := h.wr (intOfZ z) (by simp only [Z_le_iff, Z_lt_iff, intOfZ_add, intOfZ_zOfInt, s1] at hz ⊢; omega)
        (by simp only [Z_le_iff, Z_lt_iff, intOfZ_add, intOfZ_zOfInt, s1] at hz ⊢; omega)
      rwa [zOfInt_intOfZ] at this
    · exact ⟨zOfInt (base ob + i), by
        apply (Z_eq_iff _ _).2
        show _ = intOfZ (ZArith.BinInt.Z.mul (zOfInt 1) _)
        rw [intOfZ_mul, intOfZ_zOfInt, intOfZ_zOfInt]; omega⟩
  obtain ⟨m', hst⟩ := Mem.valid_access_store m .Mint8unsigned bb _ (.Vint (ir (v : Int))) hva
  refine ⟨m', hst, ⟨?_, by simp [h.len], fun z h1 h2 => ?_, h.fit⟩, ⟨hs.unch.trans (Unch.store hst rfl), ?_⟩⟩
  · have := store_byte (o := base ob) (L := B) (by rw [h.len]; exact h.load) (by rw [h.len]; exact hi) hv hst
    rwa [h.len] at this
  · exact Mem.perm_store_1 _ _ _ _ _ _ hst _ _ _ _ (h.wr z h1 h2)
  · refine hs.agrees.store hst fun z h1 h2 => hW z ?_ ?_
    · simp only [intOfZ_zOfInt] at h1; omega
    · simp only [intOfZ_zOfInt, s2] at h1 h2; omega

/-! ## `put` a byte at a time -/

theorem length_put {B c : List Nat} {o : Nat} (h : o + c.length ≤ B.length) : (PutCore.put B o c).length = B.length := by
  simp [PutCore.put]; omega

theorem put_set {B c : List Nat} {o k : Nat} (hk : k < c.length) (h : o + c.length ≤ B.length) :
    (PutCore.put B o (c.take k)).set (o + k) c[k] = PutCore.put B o (c.take (k + 1)) := by
  unfold PutCore.put
  have e1 : (c.take k).length = k := by simp; omega
  have e2 : (c.take (k+1)).length = k + 1 := by simp; omega
  rw [e1, e2, List.take_succ_eq_append_getElem hk]
  have hl : (List.take o B ++ List.take k c).length = o + k := by simp; omega
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self]
  have : B.drop (o + k) = B[o+k]'(by omega) :: B.drop (o + k + 1) := by
    rw [List.drop_eq_getElem_cons]
  rw [this]; simp only [List.set_cons_zero, List.append_assoc, List.singleton_append, Nat.add_assoc]

/-! ## The byte loop -/

/-- Loops whose traces are empty, in the empty environment. -/
theorem wp_loopE {f : function} {body iter : statement} {Q : Post} {I J : Nat → temp_env → mem → Prop}
    (hbody : ∀ n le m, I n le m → Wp xi ge f body
      { normal := fun t e le' m' => t = E0 ∧ e = empty_env ∧ J n le' m',
        cont := fun t e le' m' => t = E0 ∧ e = empty_env ∧ J n le' m',
        brk := fun t e le' m' => t = E0 ∧ e = empty_env ∧ Q.normal E0 empty_env le' m',
        ret := fun _ _ _ => False } empty_env le m)
    (hiter : ∀ n le m, J n le m → Wp xi ge f iter
      { normal := fun t e le' m' => t = E0 ∧ e = empty_env ∧ ∃ n' < n, I n' le' m',
        brk := fun t e le' m' => t = E0 ∧ e = empty_env ∧ Q.normal E0 empty_env le' m',
        ret := fun _ _ _ => False } empty_env le m)
    {n : Nat} {le : temp_env} {m : mem} (h : I n le m) : Wp xi ge f (.Sloop body iter) Q empty_env le m := by
  refine wp_loop (I := fun n t e le m => t = E0 ∧ e = empty_env ∧ I n le m)
    (J := fun n t e le m => t = E0 ∧ e = empty_env ∧ J n le m) ?_ ?_ (n := n) ⟨rfl, rfl, h⟩
  · rintro n t e le m ⟨rfl, rfl, hI⟩
    refine wp_conseq ?_ ?_ ?_ ?_ (hbody n le m hI)
    · rintro t e le m ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, h⟩
    · rintro t e le m ⟨rfl, rfl, h⟩; exact h
    · rintro t e le m ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, h⟩
    · intro t v m h; exact h.elim
  · rintro n t e le m ⟨rfl, rfl, hJ⟩
    refine wp_conseq ?_ ?_ ?_ ?_ (hiter n le m hJ)
    · rintro t e le m ⟨rfl, rfl, n', h1, h2⟩; exact ⟨n', h1, rfl, rfl, h2⟩
    · rintro t e le m ⟨rfl, rfl, h⟩; exact h
    · intro t e le m h; exact h
    · intro t v m h; exact h.elim

/-- The 8 bytes of `V`, low first. -/
def bytesW (V : Nat) : List Nat := (List.range 8).map fun b => V / 256 ^ b % 256

theorem length_bytesW (V : Nat) : (bytesW V).length = 8 := by simp [bytesW]

theorem getElem_bytesW (V c : Nat) (h : c < (bytesW V).length) :
    (bytesW V)[c] = V / 256 ^ c % 256 := by simp [bytesW]

theorem k0 : cast_int_long .Signed (ir 0) = ln 0 := rfl
theorem k1 : cast_int_long .Signed (ir 1) = ln 1 := rfl
theorem k8 : cast_int_long .Signed (ir 8) = ln 8 := rfl

theorem ir_ln (q : Nat) (h : q < 2 ^ 64) :
    Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned (ln q)) = ir (q : Int) := by
  rw [unsignedN h]

/-- `for (b = 0; b < 8; b++) buf[len + b] = (unsigned char)(v >> (8 * b));` then `rest`. -/
theorem wp_bytes (I : Ids) (hI : I = denseIds ∨ I = sparseIds) {f : function} {Q : Post}
    {le : temp_env} {m m₀ : mem} {bb : block} {ob : ptrofs} {B : List Nat} {ls : List Loc}
    {L V : Nat} (hB : BufAt m bb ob B) (hs : Stores m₀ m bb ls)
    (hW : ∀ z : Z, base ob ≤ intOfZ z → intOfZ z < base ob + cap → InWritten ls bb z)
    (hL : L + 8 ≤ cap) (hV : V < 2 ^ 64)
    (hbuf : PTree.get I.buf le = some (.Vptr bb ob)) (hlen : PTree.get id.len le = some (.Vlong (ln L)))
    (hv : PTree.get id.v le = some (.Vlong (ln V))) {rest : statement}
    (h : ∀ le' m', BufAt m' bb ob (PutCore.put B L (bytesW V)) → Stores m₀ m' bb ls →
      (∀ x, x ≠ id.b → PTree.get x le' = PTree.get x le) → Wp xi ge f rest Q empty_env le' m') :
    Wp xi ge f (.Ssequence (bytes I) rest) Q empty_env le m := by
  have hBl := hB.len
  have hfit := hB.fit
  have hc8 : (bytesW V).length = 8 := length_bytesW V
  apply wp_seq; apply wp_seq; apply wp_sk
  refine wp_set (v := .Vlong (ln 0)) (by simp only [Exec.evalExpr, typeof, cast_is, k0]) ?_
  simp only [seqPost, after_E0']
  refine wp_loopE (Q := seqPost xi ge f rest Q)
    (I := fun w le' m' => ∃ c, c ≤ 8 ∧ w = 8 - c ∧ PTree.get id.b le' = some (.Vlong (ln c)) ∧
      BufAt m' bb ob (PutCore.put B L ((bytesW V).take c)) ∧ Stores m₀ m' bb ls ∧
      ∀ x, x ≠ id.b → PTree.get x le' = PTree.get x le)
    (J := fun w le' m' => ∃ c, c < 8 ∧ w = 8 - c ∧ PTree.get id.b le' = some (.Vlong (ln c)) ∧
      BufAt m' bb ob (PutCore.put B L ((bytesW V).take (c + 1))) ∧ Stores m₀ m' bb ls ∧
      ∀ x, x ≠ id.b → PTree.get x le' = PTree.get x le) ?_ ?_ (n := 8)
    ⟨0, by omega, rfl, temps_gss _ _ _, by simpa [PutCore.put] using hB, hs,
      fun x hx => temps_gso _ _ hx⟩
  · rintro w le' m' ⟨c, hc, rfl, hb, hB', hs', ho⟩
    have hbuf' : PTree.get I.buf le' = some (.Vptr bb ob) := by
      rw [ho _ (by rcases hI with rfl | rfl <;> decide)]; exact hbuf
    have hlen' : PTree.get id.len le' = some (.Vlong (ln L)) := by rw [ho _ (by decide)]; exact hlen
    have hv' : PTree.get id.v le' = some (.Vlong (ln V)) := by rw [ho _ (by decide)]; exact hv
    apply wp_seq; apply wp_sk
    apply wp_if_eval
    simp only [Exec.evalExpr, hb, typeof, lt_si, k8, ltN (a := c) (b := 8) (by omega) (by decide),
      Exec.bool_of_bool]
    by_cases hc' : c < 8
    · simp only [hc', decide_true, ite_true]
      apply wp_skip
      simp only [seqPost, after_E0']
      have hlc : L + c < cap := by omega
      have hq : V / 2 ^ (8 * c) % 256 < 256 := Nat.mod_lt _ (by decide)
      obtain ⟨m'', hst, hB'', hs''⟩ := hB'.store hs' hW (i := L + c) hlc hq
      apply wp_sk
      have ha := addr_ln (o := ob) (sz := 1) (c := L + c) (by decide) (by omega)
      push_cast at ha
      have h8c : 8 * c < 64 := by omega
      refine wp_assign (loc := bb) (ofs := Ptrofs.add ob (Ptrofs.mul (Ptrofs.repr (zOfInt 1))
          (Ptrofs.of_int64 (ln (L + c))))) (bf := .Full)
        (v2 := .Vint (ir ((V / 2 ^ (8 * c) % 256 : Nat) : Int)))
        (v := .Vint (ir ((V / 2 ^ (8 * c) % 256 : Nat) : Int))) (m' := m'') ?_ ?_ ?_ ?_ ?_
      · simp only [Exec.evalLvalue, Exec.evalExpr, hbuf', hlen', hb, typeof, add_ss, addN, add_ps,
          sizeof_tuchar]
      · simp only [Exec.evalExpr, hv', hb, typeof, mul_is, k8, mulN, shr_us, iws,
          ltuN (a := 8 * c) (b := 64) (by omega) (by decide), h8c, decide_true, ite_true,
          shruN hV h8c, cast_ul_uc', ir_ln _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hV), zext_ir]
      · simp only [typeof, cast_uc_uc, zext_ir, Nat.mod_mod]
      · simp only [typeof, Exec.assignLoc, Cfrontend.Ctypes.access_mode, Mem.storev, ha]
        rw [show base ob + 1 * ((L : Int) + c) = base ob + ((L + c : Nat) : Int) by push_cast; omega]
        exact hst
      · refine ⟨rfl, rfl, c, hc', rfl, hb, ?_, hs'', ho⟩
        have e : V / 2 ^ (8 * c) % 256 = (bytesW V)[c]'(by omega) := by
          rw [getElem_bytesW, Nat.pow_mul]
        rw [e, put_set (by omega) (by omega)] at hB''
        exact hB''
    · simp only [hc', decide_false]
      apply wp_break
      have : c = 8 := by omega
      subst this
      refine ⟨rfl, rfl, ?_⟩
      simp only [seqPost, after_E0']
      rw [List.take_of_length_le (by omega)] at hB'
      exact h le' m' hB' hs' ho
  · rintro w le' m' ⟨c, hc, rfl, hb, hB', hs', ho⟩
    apply wp_sk
    refine wp_set (v := .Vlong (ln (c + 1))) (by simp only [Exec.evalExpr, hb, typeof, add_si, k1, addN]) ?_
    refine ⟨rfl, rfl, 8 - (c + 1), by omega, c + 1, by omega, rfl, temps_gss _ _ _, hB', hs',
      fun x hx => by rw [temps_gso _ _ hx, ho _ hx]⟩

end NautyVerified.Proofs.PutCore
