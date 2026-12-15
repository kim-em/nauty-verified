import NautyVerified.Proofs.PermsetCore.C.Satisfies
import NautyVerified.Proofs.PermsetCore.Hex
import NautyVerified.Proofs.Bestcell.Agree

/-!
# `permset_core` at its call sites

`callSpec`: what `testcanlab` and `updatecan` know before a call
`permset_core(set1, set2, M, n, perm)`, and what they need after it. `set1` holds the
`long`s `w1` representing `s : VSet n`, `set2` holds `long`s (whatever their values: so every
word loads as a `long`), `perm` holds the `int`s of `perm` (mapping `[0, n)` into itself), the
three blocks are distinct. After the call, `set2` holds `long`s representing
`s.permset perm` (HexGraphIso's `permset`), nothing outside `set2` has changed, and the call
is certified (`PermsetCore.Cert`).

`pre_of_call`: the call's premises give `PermsetCore.Pre` (each region's bytes as the
footprint semantics reads them; the model's run, by `run_hex`). `callSpec_satisfies`: from
`permsetCore_body`'s exit memory, and `run_hex` on `pre_start`'s inputs.
-/

namespace NautyVerified.Proofs.PermsetCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Hybrid.Footprint
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.RefineCells (RO base W64 w2l bv64_w2l add_repr0 signed_ir)
open NautyVerified.RefineCells (byteNat natByte wordAt intAt words ints)
open NautyVerified.PermsetCore (Par Dom Inputs run_hex)
open Hex.GraphIso.Nauty (VSet)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- What a call site knows before the call. -/
structure CallPre {n : Nat} (m : mem) (b1 : block) (o1 : ptrofs) (w1 : Nat → Lib.Integers.int64)
    (s : VSet n) (b2 : block) (o2 : ptrofs) (w2 : Nat → Lib.Integers.int64) (bp : block)
    (po : ptrofs) (perm : Array Nat) (M : Nat) : Prop where
  arr1 : ArrayAt m .Mint64 b1 (base o1) (longs w1) M
  rep1 : SetRep (fun w => bv64 (w1 w)) M s
  arr2 : ArrayAt m .Mint64 b2 (base o2) (longs w2) M
  parr : ArrayAt m .Mint32 bp (base po) (ints perm) n
  psmall : ∀ u < n, perm[u]! < n
  d12 : b1 ≠ b2
  d1p : b1 ≠ bp
  d2p : b2 ≠ bp
  n_pos : 0 < n
  M_pos : 0 < M
  M_lt : M < 33554432

/-- `permset_core` as its call sites use it. -/
def callSpec (ge : genv) {n : Nat} (b1 : block) (o1 : ptrofs) (w1 : Nat → Lib.Integers.int64)
    (s : VSet n) (b2 : block) (o2 : ptrofs) (w2 : Nat → Lib.Integers.int64) (bp : block)
    (po : ptrofs) (perm : Array Nat) (M : Nat) : FunSpec where
  pre args m := args = [.Vptr b1 o1, .Vptr b2 o2, .Vint (ir M), .Vint (ir n), .Vptr bp po] ∧
    CallPre m b1 o1 w1 s b2 o2 w2 bp po perm M
  post args m t v m' := t = E0 ∧ PermsetCore.Cert (Genv.to_senv ge.genv_genv) args m v m' ∧
    ∃ w2', ArrayAt m' .Mint64 b2 (base o2) (longs w2') M ∧
      SetRep (fun w => bv64 (w2' w)) M (s.permset perm) ∧ Unch m m' (· = b2) ∧
      Outside m m' b2 (base o2) (base o2 + 8 * M)

theorem setRep_congr {n M : Nat} {f g : Nat → BitVec 64} {s : VSet n} (h : SetRep f M s)
    (e : ∀ k < M, g k = f k) : SetRep g M s :=
  ⟨h.1, fun v hv => by
    rw [← h.2 v hv]
    simp only [SetwordsMem, e (v / 64) (by omega)]⟩

theorem len_ir {k : Nat} (hk : k < 2147483648) : RefineCells.len (some (.Vint (ir k))) = k := by
  simp [RefineCells.len, signed_ir hk]

/-- The call's premises give the footprint semantics' premises. -/
theorem pre_of_call {n : Nat} {m : mem} {b1 : block} {o1 : ptrofs} {w1 : Nat → Lib.Integers.int64}
    {s : VSet n} {b2 : block} {o2 : ptrofs} {w2 : Nat → Lib.Integers.int64} {bp : block}
    {po : ptrofs} {perm : Array Nat} {M : Nat} (h : CallPre m b1 o1 w1 s b2 o2 w2 bp po perm M) :
    PermsetCore.Pre [.Vptr b1 o1, .Vptr b2 o2, .Vint (ir M), .Vint (ir n), .Vptr bp po] m := by
  have hn := h.n_pos
  have hM := h.M_pos
  have hM2 := h.M_lt
  have hnM := h.rep1.1
  obtain ⟨xsp, hrp, hxp⟩ := Proofs.Refine.readAll_cons32 (l := ⟨bp, po, 4 * n, false, false⟩) (ls := [])
    (x := fun i => ir (perm[i]! : Int)) rfl rfl h.parr hn rfl
  obtain ⟨xs2, hr2, -⟩ := Proofs.Refine.readAll_cons64 (l := ⟨b2, o2, 8 * M, true, true⟩) rfl rfl
    h.arr2 hM hrp
  obtain ⟨xs1, hr1, hx1⟩ := Proofs.Refine.readAll_cons64 (l := ⟨b1, o1, 8 * M, false, true⟩) rfl rfl
    h.arr1 hM hr2
  let P : Par := ⟨n, M, wordAt (xs1.map byteNat), intAt (xsp.map byteNat)⟩
  have hI : Inputs P s perm :=
    { n_eq := rfl
      rep := setRep_congr h.rep1 fun k hk => by
        show wordAt (xs1.map byteNat) k = _
        rw [hx1, Proofs.RefineCells.wordAt_words hk]
      perm_eq := fun u hu => by
        show intAt (xsp.map byteNat) u = _
        have hpu := h.psmall u hu
        rw [hxp, Proofs.RefineCells.intAt_ints hu (by rw [toInt_ir ⟨by omega, by omega⟩]; constructor <;> omega),
          toInt_ir ⟨by omega, by omega⟩]
      perm_lt := h.psmall }
  obtain ⟨sF, hrun, -⟩ := run_hex hI hn (by show 64 * M < _; omega)
  have hlM := len_ir (k := M) (by omega)
  have hlN := len_ir (k := n) (by omega)
  refine ⟨b1, o1, b2, o2, ir M, ir n, bp, po, [], psLocs b1 o1 b2 o2 bp po M n, [xs1, xs2, xsp], .Vlong (lr 0),
    [(xs1.map byteNat).map natByte, (RefineCells.words sF M).map natByte, (xsp.map byteNat).map natByte],
    rfl, rfl, ?_, ?_, hr1, ?_, ?_⟩
  · simp [locate, PermsetCore.spec, PermsetCore.regions, view, hlM, hlN, add_repr0, psLocs]
  · simp only [psLocs, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨h.d12, h.d1p⟩, h.d2p, fun _ h => h.elim⟩
  · simp only [PermsetCore.spec, PermsetCore.callRun, List.append_nil, List.map_cons, List.map_nil,
      view, List.getElem?_cons_succ, List.getElem?_cons_zero, PermsetCore.onBytes, PermsetCore.decode,
      signed_ir (show M < 2147483648 by omega), signed_ir (show n < 2147483648 by omega)]
    rw [if_pos ⟨by omega, by omega⟩]
    simp only [Int.toNat_natCast]
    have hrun' : PermsetCore.run ⟨n, M, wordAt (xs1.map byteNat), intAt (xsp.map byteNat)⟩ = some sF := hrun
    rw [hrun']; rfl
  · intro i l hl
    match i, hl with
    | 0, hl =>
      simp only [psLocs, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
      exact Proofs.Refine.region64 h.arr1 hM
    | 1, hl =>
      simp only [psLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl
      subst hl
      exact Proofs.Refine.region64 h.arr2 hM
    | 2, hl =>
      simp only [psLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl
      subst hl
      have r := Proofs.Refine.region32 h.parr hn
      exact ⟨r.1, r.2.1, fun h => by cases h⟩
    | k + 3, hl => simp [psLocs] at hl

/-- Outside `set2`'s region, the exit memory is the entry memory. -/
theorem outside_of_agrees {m m' : mem} {b : block} {o : ptrofs} {M : Nat}
    (h : Agrees m [loc2 b o M] m') : Outside m m' b (base o) (base o + 8 * M) := by
  refine ⟨fun c z hz => h.load_eq fun y h1 h2 hw => ?_, fun c z p hv => ?_⟩
  · obtain ⟨l, hl, -, -, hy1, hy2⟩ := hw
    simp only [loc2, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    simp only [intOfZ_zOfInt] at h1 h2
    have : (size_chunk_nat c : Int) = csize c := by cases c <;> rfl
    unfold base at hz
    dsimp only at hy1 hy2
    omega
  · obtain ⟨hr, hal⟩ := hv
    refine ⟨fun z hz => ?_, hal⟩
    have := hr z hz
    unfold Mem.perm at this ⊢
    rw [h.access]
    exact this

/-- `permset_core` satisfies `callSpec`. -/
theorem callSpec_satisfies {n : Nat} (b1 : block) (o1 : ptrofs) (w1 : Nat → Lib.Integers.int64)
    (s : VSet n) (b2 : block) (o2 : ptrofs) (w2 : Nat → Lib.Integers.int64) (bp : block)
    (po : ptrofs) (perm : Array Nat) (M : Nat) :
    Satisfies xi ge (.Internal Source.dense.fn.permset_core)
      (callSpec ge b1 o1 w1 s b2 o2 w2 bp po perm M) := by
  refine satisfies_internal (Entry := fun args m₀ e le m =>
    ∃ S : Start args m₀, e = empty_env ∧ le = entryTemps S ∧ m = m₀) ?_ ?_ (record := ?_)
  · rintro args m ⟨rfl, hp⟩
    obtain ⟨S⟩ := pre_start (pre_of_call hp)
    refine ⟨empty_env, entryTemps S, m, ⟨?_, ?_, ?_, .nil _ _, ?_⟩, S, rfl, rfl, rfl⟩
    · exact .nil _
    · exact norepet_of_nodup (by decide)
    · exact disjoint_of (by decide)
    · exact bind_entry S
  · rintro args m₀ ⟨rfl, hp⟩
    rw [triple_iff_wp]
    rintro e le m ⟨S, rfl, rfl, rfl⟩
    rw [Source.dense.fn.permset_core.fn_body_eq, body_eq]
    have e := S.args_eq
    simp only [List.cons.injEq, val.Vptr.injEq, val.Vint.injEq, and_true] at e
    obtain ⟨⟨hb1, ho1⟩, ⟨hb2, ho2⟩, hmm, hnn, hbp, hop⟩ := e
    have hdom := S.dom
    have hM2 := hp.M_lt
    have hn := hp.n_pos
    have hPm : S.P.m = M := by
      have := S.mm_eq; rw [← hmm] at this
      have := (ir_eq_ir ⟨by omega, by omega⟩ ⟨by have := hdom.m_lt; omega, by have := hdom.m_lt; omega⟩).1 this
      omega
    have hPn : S.P.n = n := by
      have := S.nn_eq; rw [← hnn] at this
      have := (ir_eq_ir ⟨by omega, by have := hp.rep1.1; omega⟩
        ⟨by have := hdom.n_le; omega, by have := hdom.n_le; have := hdom.m_lt; omega⟩).1 this
      omega
    have hI : Inputs S.P s perm :=
      { n_eq := hPn
        rep := by
          rw [hPm]
          refine setRep_congr hp.rep1 fun k hk => ?_
          have h1 := S.s1.load k (by omega)
          rw [← hb1, ← ho1, hp.arr1.load k hk] at h1
          simp only [longs, Option.some.injEq, val.Vlong.injEq] at h1
          rw [h1, bv64_w2l]
        perm_eq := fun u hu => by
          have h1 := S.pl u (by omega)
          rw [← hbp, ← hop, hp.parr.load u hu] at h1
          simp only [Logic.ints, Option.some.injEq, val.Vint.injEq] at h1
          have hpu := hp.psmall u hu
          have hdp := hdom.perm u (by omega)
          have hnM := hp.rep1.1
          exact ((ir_eq_ir ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).1 h1).symm
        perm_lt := hp.psmall }
    obtain ⟨sF', hrun', hrep'⟩ := run_hex hI hn (by have := hdom.m_lt; omega)
    have hsF : S.sF = sF' := by have := S.run; rw [hrun'] at this; exact (Option.some.inj this).symm
    refine permsetCore_body S fun m' ws' hc hA hU hAg hws => ⟨rfl, hc _, ws', ?_, ?_, ?_, ?_⟩
    · rw [← hb2, ← ho2, hPm] at hA; exact hA
    · rw [hws, hsF, ← hPm]; exact hrep'
    · rw [hb2]; exact hU
    · have := outside_of_agrees hAg
      rw [← hb2, ← ho2, hPm] at this; exact this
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
    · exact ⟨hpost.1, hpost.2.1⟩
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

end NautyVerified.Proofs.PermsetCore
