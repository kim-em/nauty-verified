import NautyVerified.Proofs.PutCore.C.Satisfies
import NautyVerified.Proofs.PutCore.Run
import NautyVerified.Proofs.Refine.CellsCall

/-!
# `nv_put_core` at its call site

`callSpec`: what `nv_put_ints` knows before `r = nv_put_core(a, n, j, (long)pos, nv_pis)`,
and what it needs after it. `a` holds the `int`s `xs` (`n = |xs|`), `nv_pis` (block `bp`) holds
plain bytes and is writable, `a[j]` is in `[0, 9999]`, `j < n` and `pos ≤ NV_CAP - 24`. After
the call, the result is `(k << 32) | len` with `0 < k`, `j + k ≤ n`, `pos + len ≤ NV_CAP - 19`,
and `nv_pis` starts with the lines of `xs[j], ..., xs[j+k-1]` (`len` bytes, plain); only
`nv_pis` has changed (its permissions and the valid blocks are the same), and it still holds
plain bytes. The call is certified (`PutCore.Cert`).

`pre_of_call`: the call's premises give `PutCore.Pre`. `callSpec_satisfies`: from `core_wp`'s
exit memory, and `loop_text` on `pre_start`'s inputs.
-/

namespace NautyVerified.Proofs.PutCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Hybrid.Footprint
open NautyVerified.PutCore (Par Dom Small cap limit St)
open NautyVerified.Proofs.RefineCells (base add_repr0 loadbytes_sub)
open NautyVerified.RefineCells (byteNat natByte intAt ints)
open NautyVerified.Proofs.IO (PisOk lineD)
open NautyVerified.Proofs.PermsetCore (norepet_of_nodup disjoint_of)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls} {ge : genv}

/-- What the call site knows before the call. -/
structure CallPre (m : mem) (ba : block) (oa : ptrofs) (xs : List Int) (bp : block) (j pos : Nat) :
    Prop where
  arr : ArrayAt m .Mint32 ba (intOfZ (Ptrofs.unsigned oa)) (fun i => .Vint (ir xs[i]!)) xs.length
  ints : ∀ x ∈ xs, -2 ^ 31 ≤ x ∧ x < 2 ^ 31
  pis : PisOk m bp
  apart : ba ≠ bp
  j_lt : j < xs.length
  n_lt : xs.length < 2 ^ 31
  first : Small xs[j]!
  pos_le : pos ≤ limit

/-- What the call site needs after the call. -/
def CallPost (m : mem) (bp : block) (xs : List Int) (j pos : Nat) (v : val) (m' : mem) : Prop :=
  ∃ k len, v = .Vlong (ln (k * 2 ^ 32 + len)) ∧ 0 < k ∧ j + k ≤ xs.length ∧ pos + len ≤ limit + 5 ∧
    (((xs.drop j).take k).flatMap lineD).length = len ∧
    Mem.loadbytes m' bp (zOfInt 0) (zOfInt len) = some (bytesOf (((xs.drop j).take k).flatMap lineD)) ∧
    Unch m m' (· = bp) ∧ m'.mem_access = m.mem_access ∧ m'.nextblock = m.nextblock ∧ PisOk m' bp

/-- `nv_put_core` as `nv_put_ints` calls it. -/
def callSpec (ge : genv) (ba : block) (oa : ptrofs) (xs : List Int) (bp : block) (j pos : Nat) :
    FunSpec where
  pre args m := args = [.Vptr ba oa, .Vlong (ln xs.length), .Vlong (ln j), .Vlong (ln pos),
    .Vptr bp Ptrofs.zero] ∧ CallPre m ba oa xs bp j pos
  post args m t v m' := t = E0 ∧ PutCore.Cert (Genv.to_senv ge.genv_genv) args m v m' ∧
    CallPost m bp xs j pos v m'

theorem signed_ln {k : Nat} (hk : k < 2 ^ 63) : intOfZ (Lib.Integers.Int64.signed (ln k)) = k := by
  rw [intOfZ_Int64_signed, bv64_repr, intOfZ_zOfInt, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem lenL_ln {k : Nat} (hk : k < 2 ^ 63) : PutCore.lenL (some (.Vlong (ln k))) = k := by
  simp only [PutCore.lenL]
  rw [signed_ln hk]; simp

theorem ofs_zero : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := rfl

theorem toInt_ir' {x : Int} (h : -2 ^ 31 ≤ x ∧ x < 2 ^ 31) : (bv32 (ir x)).toInt = x :=
  toInt_ir ⟨h.1, h.2⟩

theorem getElem!_mem {xs : List Int} {i : Nat} (h : i < xs.length) : xs[i]! ∈ xs := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem _

/-- The call's premises give the footprint semantics' premises. -/
theorem pre_of_call {m : mem} {ba : block} {oa : ptrofs} {xs : List Int} {bp : block} {j pos : Nat}
    (h : CallPre m ba oa xs bp j pos) :
    PutCore.Pre [.Vptr ba oa, .Vlong (ln xs.length), .Vlong (ln j), .Vlong (ln pos),
      .Vptr bp Ptrofs.zero] m := by
  have hj := h.j_lt
  have hn := h.n_lt
  have hp := h.pos_le
  have hlim : limit = 32744 := rfl
  obtain ⟨⟨bs, hbs⟩, hwr⟩ := h.pis
  have hrb : readAll m [⟨bp, Ptrofs.zero, cap, true, false⟩] = some [bs] :=
    Proofs.Refine.readAll_cons (l := ⟨bp, Ptrofs.zero, cap, true, false⟩) (ls := []) (by simp [cap]) (fun h => by cases h)
      (by rw [show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, zofNat']; exact hbs)
      (mapM_byteOf_bytes bs) rfl
  obtain ⟨xsa, hra, hxa⟩ := Proofs.Refine.readAll_cons32 (l := ⟨ba, oa, 4 * xs.length, false, false⟩)
    (ls := [_]) (x := fun i => ir xs[i]!) rfl rfl h.arr (by omega) hrb
  let P : Par := ⟨xs.length, j, pos, intAt (xsa.map byteNat), bs.map byteNat⟩
  have hPa : ∀ i < xs.length, P.a i = xs[i]! := fun i hi => by
    show intAt (xsa.map byteNat) i = _
    have hi' := h.ints _ (getElem!_mem hi)
    rw [hxa, Proofs.RefineCells.intAt_ints hi (by rw [toInt_ir' hi']; exact hi'), toInt_ir' hi']
  have hlen : (bs.map byteNat).length = cap := by
    have := Mem.loadbytes_length _ _ _ _ _ hbs
    simp only [List.length_map] at this ⊢
    rw [this]; rfl
  have hD : Dom P := ⟨hj, hn, by show Small (P.a j); rw [hPa j hj]; exact h.first, hp, hlen⟩
  have hlN := lenL_ln (k := xs.length) (by omega)
  refine ⟨ba, oa, ln xs.length, ln j, ln pos, bp, Ptrofs.zero, [], pcLocs ba oa bp Ptrofs.zero xs.length,
    [xsa, bs], .Vlong (lr (PutCore.result (PutCore.loop P (P.n - P.j) ⟨0, 0, P.buf⟩) : Nat)),
    [(xsa.map byteNat).map natByte, (PutCore.loop P (P.n - P.j) ⟨0, 0, P.buf⟩).buf.map natByte],
    rfl, rfl, ?_, ?_, hra, ?_, ?_⟩
  · simp [locate, PutCore.spec, PutCore.regions, view, hlN, add_repr0, pcLocs]
  · simp only [pcLocs, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨h.apart, fun _ h => h.elim⟩
  · simp only [PutCore.spec, PutCore.callRun, List.append_nil, List.map_cons, List.map_nil,
      view, List.getElem?_cons_succ, List.getElem?_cons_zero, PutCore.onBytes, PutCore.decode,
      signed_ln (show xs.length < 2 ^ 63 by omega), signed_ln (show j < 2 ^ 63 by omega),
      signed_ln (show pos < 2 ^ 63 by omega)]
    rw [if_pos ⟨by omega, by omega, by omega⟩]
    simp only [Int.toNat_natCast]
    have hrun : PutCore.run ⟨xs.length, j, pos, intAt (xsa.map byteNat), bs.map byteNat⟩ =
        some (PutCore.loop P (P.n - P.j) ⟨0, 0, P.buf⟩) := by
      show PutCore.run P = _
      simp only [PutCore.run, if_pos hD]
    rw [hrun]
    simp [PutCore.encode, List.map_map, Function.comp_def, Proofs.RefineCells.natByte_byteNat]
  · intro i l hl
    match i, hl with
    | 0, hl =>
      simp only [pcLocs, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
      have r := Proofs.Refine.region32 h.arr (by omega)
      exact ⟨r.1, r.2.1, fun h => by cases h⟩
    | 1, hl =>
      simp only [pcLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl
      subst hl
      have hcap : cap = 32768 := rfl
      refine ⟨by simp [PutCore.aligns], by rw [ofs_zero]; show (0:Int) + ((cap : Nat) : Int) < 2 ^ 64; omega, fun _ => ?_⟩
      have e : ZArith.BinInt.Z.add (zOfInt 0) (zOfInt (cap : Nat)) = zOfInt 32768 := by
        apply intOfZ_injective; simp only [intOfZ_add, intOfZ_zOfInt]; omega
      rw [show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, zofNat', e]
      exact hwr
    | k + 2, hl => simp [pcLocs] at hl

theorem texts_eq {P : Par} {xs : List Int} (hPa : ∀ i < xs.length, P.a i = xs[i]!) :
    ∀ (c s : Nat), P.j + s + c ≤ xs.length → (∀ i, s ≤ i → i < s + c → Small (P.a (P.j + i))) →
      PutCore.texts P s c = ((xs.drop (P.j + s)).take c).flatMap lineD
  | 0, s, _, _ => by simp [PutCore.texts_zero]
  | c + 1, s, h1, h2 => by
    rw [PutCore.texts_succ, texts_eq hPa c (s + 1) (by omega) (fun i a b => h2 i (by omega) (by omega))]
    have hlt : P.j + s < xs.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.flatMap_cons,
      PutCore.text_eq (h2 s (Nat.le_refl _) (by omega)), hPa _ hlt, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Nat.add_assoc]
    rfl

theorem ln_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : ln a = ln b) : a = b := by
  have := congrArg (fun x => intOfZ (Lib.Integers.Int64.signed x)) h
  simp only [signed_ln ha, signed_ln hb] at this
  omega

theorem PisOk.of_buf {m : mem} {bp : block} {B : List Nat} (h : BufAt m bp Ptrofs.zero B) : PisOk m bp := by
  refine ⟨⟨B.map natByte, ?_⟩, fun z hz => ?_⟩
  · have := h.load
    rw [show base Ptrofs.zero = 0 from rfl, show ((cap : Nat) : Int) = 32768 from rfl] at this
    rw [this]; simp [bytesOf, List.map_map, Function.comp_def]
  · rw [← zOfInt_intOfZ z]
    have hcap : cap = 32768 := rfl
    simp only [Z_le_iff, Z_lt_iff, intOfZ_zOfInt] at hz
    exact h.wr _ (by rw [show base Ptrofs.zero = 0 from rfl]; omega)
      (by rw [show base Ptrofs.zero = 0 from rfl]; omega)

/-- `callSpec`'s postcondition, on return. -/
def callPostQ (ge : genv) (ba : block) (oa : ptrofs) (xs : List Int) (bp : block) (j pos : Nat)
    (m : mem) : Post where
  normal _ _ _ _ := False
  ret t v m' := (callSpec ge ba oa xs bp j pos).post
    [.Vptr ba oa, .Vlong (ln xs.length), .Vlong (ln j), .Vlong (ln pos), .Vptr bp Ptrofs.zero] m t v m'

set_option maxHeartbeats 1000000 in
/-- The body meets `callSpec`'s postcondition. -/
theorem call_wp (I : Ids) (hI : I = denseIds ∨ I = sparseIds) {f : function}
    (hret : f.fn_return = tlong) {ba : block} {oa : ptrofs} {xs : List Int} {bp : block} {j pos : Nat}
    {m : mem} (hp : CallPre m ba oa xs bp j pos)
    (S : Start [.Vptr ba oa, .Vlong (ln xs.length), .Vlong (ln j), .Vlong (ln pos), .Vptr bp Ptrofs.zero] m)
    {le : temp_env} (T : Tmp I le S.P S.ba S.oa S.bb S.ob) :
    Wp xi ge f (coreBody I) (callPostQ ge ba oa xs bp j pos m) empty_env le m := by
  have e := S.args_eq
  simp only [List.cons.injEq, val.Vptr.injEq, val.Vlong.injEq, and_true] at e
  obtain ⟨⟨hba, hoa⟩, hnl, hjl, hpl, hbb, hob⟩ := e
  have hD := S.dom
  have hn := hp.n_lt
  have hjn := hp.j_lt
  have hposl := hp.pos_le
  have hlim : limit = 32744 := rfl
  have hcap : cap = 32768 := rfl
  have hPn : S.P.n = xs.length := by
    have := S.n_eq; rw [← hnl] at this
    exact (ln_inj (by omega) (by have := hD.n_lt; omega) this).symm
  have hPj : S.P.j = j := by
    have := S.j_eq; rw [← hjl] at this
    exact (ln_inj (by omega) (by have := hD.j_lt; have := hD.n_lt; omega) this).symm
  have hPp : S.P.pos = pos := by
    have := S.pos_eq; rw [← hpl] at this
    exact (ln_inj (by omega) (by have := hD.pos_le; omega) this).symm
  have hPa : ∀ i < xs.length, S.P.a i = xs[i]! := by
    intro i hi
    obtain ⟨h1, h2⟩ := S.load i (by omega)
    have h3 := hp.arr.load i hi
    rw [← hba, ← hoa] at h1
    simp only [elemOfs, show csize .Mint32 = 4 from rfl] at h3
    rw [show intOfZ (Ptrofs.unsigned oa) = base oa from rfl, h1] at h3
    simp only [Option.some.injEq, val.Vint.injEq] at h3
    exact (ir_eq_ir h2 (hp.ints _ (getElem!_mem hi))).1 h3
  have hr := S.run
  simp only [PutCore.run, if_pos hD, Option.some.injEq] at hr
  refine core_wp I hI hret S T fun m' hc hB hs => ⟨rfl, hc _, ?_⟩
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := PutCore.loop_text S.P (S.P.n - S.P.j) ⟨0, 0, S.P.buf⟩ hD.buf_len
    (by simp only; omega) (by simp only; omega)
  have hpr := PutCore.loop_progress S.P (F := S.P.n - S.P.j) (s := ⟨0, 0, S.P.buf⟩) (by omega)
    (by simpa only [Nat.add_zero] using hD.first)
  rw [hr] at t1 t2 t3 t4 t5 t6 hpr
  simp only [List.take_zero, List.nil_append, Nat.sub_zero] at t2 t5 t6 hpr
  have hT := texts_eq hPa S.sF.k 0 (by omega) (fun i a b => t5 i a (by omega))
  rw [Nat.add_zero, hPj] at hT
  rw [hT] at t6
  have hlen : S.sF.len ≤ cap := by omega
  have hl6 := congrArg List.length t6
  rw [List.length_take, t1, Nat.min_eq_left hlen] at hl6
  rw [← hbb, ← hob] at hB hs
  refine ⟨S.sF.k, S.sF.len, rfl, hpr, by omega, by omega, hl6.symm, ?_, hs.unch, hs.agrees.access,
    hs.agrees.next, PisOk.of_buf hB⟩
  have := loadbytes_sub hB.load (s := 0) (k := S.sF.len) (by omega)
  rw [show base Ptrofs.zero + ((0 : Nat) : Int) = 0 from rfl, List.drop_zero] at this
  rw [this, ← t6]
  simp [bytesOf, List.map_take]

/-- The dense link's `nv_put_core` satisfies `callSpec`. -/
theorem denseCall_satisfies (ba : block) (oa : ptrofs) (xs : List Int) (bp : block) (j pos : Nat) :
    Satisfies xi ge (.Internal dense.fn.nv_put_core) (callSpec ge ba oa xs bp j pos) := by
  refine satisfies_internal (Entry := fun args m₀ e le m =>
    ∃ S : Start args m₀, e = empty_env ∧ le = entryTemps denseIds dense.fn.nv_put_core S ∧ m = m₀)
    ?_ ?_ (record := ?_)
  · rintro args m ⟨rfl, hp⟩
    obtain ⟨S⟩ := pre_start (pre_of_call hp)
    refine ⟨empty_env, entryTemps denseIds dense.fn.nv_put_core S, m, ⟨?_, ?_, ?_, .nil _ _, ?_⟩, S,
      rfl, rfl, rfl⟩
    · exact .nil _
    · exact norepet_of_nodup (by decide)
    · exact disjoint_of (by decide)
    · exact bind_dense S
  · rintro args m₀ ⟨rfl, hp⟩
    rw [triple_iff_wp]
    rintro e le m ⟨S, rfl, rfl, rfl⟩
    rw [dense.fn.nv_put_core.fn_body_eq, dense_core_body]
    refine wp_conseq (Q := callPostQ ge ba oa xs bp j pos m) ?_ ?_ ?_ ?_
      (call_wp denseIds (.inl rfl) (f := dense.fn.nv_put_core) rfl hp S (entry_tmp denseIds (.inl rfl) dense.fn.nv_put_core S))
    · intro _ _ _ _ h; exact h.elim
    · intro _ _ _ _ h; exact h.elim
    · intro _ _ _ _ h; exact h.elim
    · intro _ _ _ h; exact h
  · intro R hR heq args m t v m' _ hpost
    simp only [recordedFunctions, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact ⟨hpost.1, hpost.2.1⟩
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

/-- The sparse link's `nv_put_core` satisfies `callSpec`. -/
theorem sparseCall_satisfies (ba : block) (oa : ptrofs) (xs : List Int) (bp : block) (j pos : Nat) :
    Satisfies xi ge (.Internal sparse.fn.nv_put_core) (callSpec ge ba oa xs bp j pos) := by
  refine satisfies_internal (Entry := fun args m₀ e le m =>
    ∃ S : Start args m₀, e = empty_env ∧ le = entryTemps sparseIds sparse.fn.nv_put_core S ∧ m = m₀)
    ?_ ?_ (record := ?_)
  · rintro args m ⟨rfl, hp⟩
    obtain ⟨S⟩ := pre_start (pre_of_call hp)
    refine ⟨empty_env, entryTemps sparseIds sparse.fn.nv_put_core S, m, ⟨?_, ?_, ?_, .nil _ _, ?_⟩, S,
      rfl, rfl, rfl⟩
    · exact .nil _
    · exact norepet_of_nodup (by decide)
    · exact disjoint_of (by decide)
    · exact bind_sparse S
  · rintro args m₀ ⟨rfl, hp⟩
    rw [triple_iff_wp]
    rintro e le m ⟨S, rfl, rfl, rfl⟩
    rw [sparse.fn.nv_put_core.fn_body_eq, sparse_core_body]
    refine wp_conseq (Q := callPostQ ge ba oa xs bp j pos m) ?_ ?_ ?_ ?_
      (call_wp sparseIds (.inr rfl) (f := sparse.fn.nv_put_core) rfl hp S (entry_tmp sparseIds (.inr rfl) sparse.fn.nv_put_core S))
    · intro _ _ _ _ h; exact h.elim
    · intro _ _ _ _ h; exact h.elim
    · intro _ _ _ _ h; exact h.elim
    · intro _ _ _ h; exact h
  · intro R hR heq args m t v m' _ hpost
    simp only [recordedFunctions, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact ⟨hpost.1, hpost.2.1⟩
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

end NautyVerified.Proofs.PutCore
