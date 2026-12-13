import NautyVerified.Proofs.Bestcell.Frame
import NautyVerified.Logic.AgreesArr

/-!
# `bestcell_core` writes only inside its regions

The walk of `bestcell_core` carries `Footprint.AgreesB m₀ ls m` from its entry memory `m₀`,
where `ls` lists (at least) the parts of `workperm`, `workset` and `bucket` it writes: the
contents outside `ls` are `m₀`'s, and every byte that changed is a plain byte. A
store into element `c` of an `int` array lies in the array's first `c + 1` elements
(`agrees_store32`); `EMPTYSET` lies in the set's words (`Set.wp_emptySetA`). Outside the
written parts the loads are those of `m₀` (`Agrees.load_eq`).
-/

namespace NautyVerified.Proofs.Set

variable {ge : CompCert4Lean.Cfrontend.Clight.genv} [E : NautyVerified.Program.NautyEnv ge]
set_option linter.unusedSectionVars false

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word

variable {xi : ExternalCalls}

/-- `wp_emptySet'`, with the stores inside the set's words (`Footprint.AgreesB`). -/
theorem wp_emptySetA {s mv es tmp : Common.AST.ident} (hs1 : s ≠ es) (hs2 : s ≠ tmp)
    (het : es ≠ tmp) {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {ba : block}
    {ofs : ptrofs} {vals : Nat → val} {M : Nat}
    (harr : ArrayAt m .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) vals M) (hM : 0 < M)
    (hM2 : M < 2147483648) (hact : PTree.get s le = some (.Vptr ba ofs))
    (hm : PTree.get mv le = some (.Vint (ir M)))
    (hQ : ∀ le' m', ArrayAt m' .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs fun _ => lr 0) M →
      Unch m m' (· = ba) →
      Outside m m' ba (intOfZ (Ptrofs.unsigned ofs)) (intOfZ (Ptrofs.unsigned ofs) + 8 * M) →
      Hybrid.Footprint.AgreesB m [⟨ba, ofs, 8 * M, true, true⟩] m' →
      (∀ k, k ≠ es → k ≠ tmp → PTree.get k le' = PTree.get k le) → Q.normal E0 e le' m') :
    Wp xi ge f (emptySet s mv es tmp) Q e le m := by
  have hf := harr.fits
  have hb := harr.base_nonneg
  have h8 : csize .Mint64 = 8 := rfl
  rw [h8] at hf
  simp only [emptySet, sk]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, hact, hm, typeof, cop]
  rw [add_ptrTo ofs _ M (by omega), sizeof_tulong]
  simp only [E0_append]
  let base := intOfZ (Ptrofs.unsigned ofs)
  refine wp_loop (I := fun k t e' le' m' => t = E0 ∧ e = e' ∧ k ≤ M ∧
      PTree.get es le' = some (.Vptr ba (ptrTo base 8 k)) ∧
      ArrayAt m' .Mint64 ba base (clearedFromV vals k) M ∧ Unch m m' (· = ba) ∧
      Outside m m' ba base (base + 8 * M) ∧
      Hybrid.Footprint.AgreesB m [⟨ba, ofs, 8 * M, true, true⟩] m' ∧
      ∀ k', k' ≠ es → k' ≠ tmp → PTree.get k' le' = PTree.get k' le)
    (J := fun k t e' le' m' => ∃ k' < k, t = E0 ∧ e = e' ∧ k' ≤ M ∧
      PTree.get es le' = some (.Vptr ba (ptrTo base 8 k')) ∧
      ArrayAt m' .Mint64 ba base (clearedFromV vals k') M ∧ Unch m m' (· = ba) ∧
      Outside m m' ba base (base + 8 * M) ∧
      Hybrid.Footprint.AgreesB m [⟨ba, ofs, 8 * M, true, true⟩] m' ∧
      ∀ k'', k'' ≠ es → k'' ≠ tmp → PTree.get k'' le' = PTree.get k'' le) ?_ ?_ (n := M)
    ⟨rfl, rfl, Nat.le_refl _, temps_gss _ _ _, by
      refine ⟨hb, by rw [h8]; omega, fun i hi => ?_, fun i hi => harr.writable i hi⟩
      simp only [clearedFromV, ite_eq_left hi]; exact harr.load i hi,
      Unch.refl _ _, Outside.refl _ _ _ _, Hybrid.Footprint.AgreesB.refl _ _,
      fun k' hk _ => temps_gso _ _ hk⟩
  · rintro k t e' le' m' ⟨rfl, rfl, hk, hes, harr', hu, hout, hag, hother⟩
    have hact' : PTree.get s le' = some (.Vptr ba ofs) := by
      rw [hother _ hs1 hs2]; exact hact
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hes, hact', typeof, cop]
    rw [cmplu_ptrTo harr' hM hk rfl]
    simp only [Option.map, cop]
    rcases k with _ | j
    · rw [ite_eq_right (by decide)]
      apply wp_break
      have h0 : clearedFromV vals 0 = longs fun _ => lr 0 := by funext w; simp [clearedFromV, longs]
      rw [h0] at harr'
      exact hQ le' m' harr' hu hout hag hother
    · rw [ite_eq_left (by simp)]
      apply wp_skip
      simp only [E0_append]
      wp_step; wp_step; wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, hes, typeof, cop, sub_ptrTo8]
      simp only [E0_append]
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss, E0_append]
      have hj : j < M := by omega
      have hu8 : intOfZ (Ptrofs.unsigned (ptrTo base 8 j)) = base + 8 * j := by
        apply unsigned_ptrTo <;> omega
      obtain ⟨m'', hst, harr'', -⟩ := store_array harr' hj (.Vlong (lr 0)) rfl
      apply wp_assign_eval
      simp only [Exec.evalLvalue, Exec.evalExpr, temps_gss, temps_gso _ _ het.symm, typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode,
        cast_int_long_ir (a := 0) ⟨by decide, by decide⟩]
      show match Mem.store .Mint64 m' ba (Ptrofs.unsigned _) _ with
        | some m' => _ | none => False
      rw [show Ptrofs.unsigned (ptrTo base 8 j) = elemOfs .Mint64 base j by
        rw [← zOfInt_intOfZ (Ptrofs.unsigned _), hu8]; rfl, hst]
      refine ⟨j, by omega, trivial, trivial, by omega, ?_, ?_, hu.trans (Unch.store hst rfl),
        hout.trans (Outside.store harr' hj hst (Int.le_refl _) (by rw [h8]; exact Int.le_refl _)),
        hag.trans (Hybrid.Footprint.agreesB_storeArr harr' hj hst true (Hybrid.Footprint.plainV_long _)), ?_⟩
      · rfl
      · rw [← clearedFromV_succ]; exact harr''
      · intro k'' h1 h2
        rw [temps_gso _ _ h1, temps_gso _ _ h2, hother _ h1 h2]
  · rintro k t e' le' m' ⟨k', hk', h⟩
    apply wp_skip
    exact ⟨k', hk', by simpa using h⟩

end NautyVerified.Proofs.Set

namespace NautyVerified.Hybrid.Footprint

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps
open NautyVerified.Logic

/-- A load of bytes no written region covers reads as in the memory before. -/
theorem Agrees.load_eq {m m' : mem} {ls : List Loc} (h : Agrees m ls m') {chunk : memory_chunk}
    {b : block} {o : Z}
    (hout : ∀ z : Z, intOfZ o ≤ intOfZ z → intOfZ z < intOfZ o + size_chunk_nat chunk →
      ¬ InWritten ls b z) :
    Mem.load chunk m' b o = Mem.load chunk m b o := by
  have hva : ∀ p, Mem.valid_access m' chunk b o p ↔ Mem.valid_access m chunk b o p := by
    intro p
    unfold Mem.valid_access Mem.range_perm Mem.perm
    rw [h.access]
  have hg : Mem.getN (size_chunk_nat chunk) o (PMap.get b m'.mem_contents) =
      Mem.getN (size_chunk_nat chunk) o (PMap.get b m.mem_contents) :=
    Mem.getN_exten _ _ _ _ fun z hz => h.outside b z (hout z (by
      have := hz.1; simp only [ZArith.BinInt.Z.le] at this; exact this) (by
      have : intOfZ z < intOfZ (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat (size_chunk_nat chunk))) :=
        hz.2
      simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt] at this
      simpa using this))
  unfold Mem.load
  rw [hg]
  cases h1 : Mem.valid_access_dec m' chunk b o .Readable with
  | left a =>
    cases h2 : Mem.valid_access_dec m chunk b o .Readable with
    | left _ => rfl
    | right hn => exact absurd ((hva _).1 a) hn
  | right hn =>
    cases h2 : Mem.valid_access_dec m chunk b o .Readable with
    | left a => exact absurd ((hva _).2 a) hn
    | right _ => rfl

/-- A singleton region in `ls` covers what it covers. -/
theorem inWritten_mem {ls : List Loc} {l : Loc} (hl : l ∈ ls) :
    ∀ b z, InWritten [l] b z → InWritten ls b z := by
  rintro b z ⟨l', hm, h⟩
  rw [List.mem_singleton] at hm
  subst hm
  exact ⟨_, hl, h⟩

end NautyVerified.Hybrid.Footprint

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Logic NautyVerified.Hybrid.Footprint

theorem _root_.NautyVerified.Logic.ArrayAt.shrink {m : mem} {chunk : memory_chunk} {b : block} {base : Int} {vals : Nat → val}
    {n k : Nat} (h : ArrayAt m chunk b base vals n) (hk : k ≤ n) : ArrayAt m chunk b base vals k :=
  ⟨h.base_nonneg, by
    have := h.fits
    have : csize chunk * (k : Int) ≤ csize chunk * n :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by have := csize_pos chunk; omega)
    omega, fun i hi => h.load i (by omega), fun i hi => h.writable i (by omega)⟩

/-- A store into element `c` of an `int` array at offset 0 lies in the region of its first
`K` elements, for `c < K`. -/
theorem agrees_store32 {m m' : mem} {b : block} {vals : Nat → val} {N c : Nat} {v : val}
    (h : ArrayAt m .Mint32 b 0 vals N) (hc : c < N)
    (hst : Mem.store .Mint32 m b (elemOfs .Mint32 0 c) v = some m')
    {ls : List Loc} {K : Nat} (hl : (⟨b, Ptrofs.zero, 4 * K, true, false⟩ : Loc) ∈ ls)
    (hK : c < K) (hv : PlainV .Mint32 v) : AgreesB m ls m' := by
  have h1 : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned Ptrofs.zero)) vals (c + 1) :=
    h.shrink (by omega)
  have := agreesB_storeArr h1 (Nat.lt_succ_self c) hst false hv
  refine this.widen (inWritten_sub hl (Int.le_refl _) ?_)
  show (0 : Int) + ((4 * (c + 1) : Nat) : Int) ≤ 0 + ((4 * K : Nat) : Int)
  omega

end NautyVerified.Proofs.Bestcell

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Proofs.Alloc (Keep)

/-- `wp_tstore`, with the store inside the region of the array's first `K` elements. -/
theorem wp_tstoreA {xi : ExternalCalls} {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    {p : Common.AST.ident} {b : block} {vals : Nat → val} {n : Nat}
    (hp : PTree.get p le = some (.Vptr b Ptrofs.zero))
    (harr : ArrayAt m .Mint32 b 0 vals n) (hn : n < 2147483648)
    (a : expr) (c : Nat) (hc : c < n)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (x : Int) (hrhs : Exec.evalExpr ge e le m rhs = some (.Vint (ir x)))
    (hrty : typeof rhs = tint) {ls : List Hybrid.Footprint.Loc} {K : Nat}
    (hl : (⟨b, Ptrofs.zero, 4 * K, true, false⟩ : Hybrid.Footprint.Loc) ∈ ls) (hK : c < K)
    (hQ : ∀ m', ArrayAt m' .Mint32 b 0 (upd vals c (.Vint (ir x))) n → Unch m m' (· = b) →
      Keep m m' b → Hybrid.Footprint.AgreesB m ls m' → Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (tat p a) rhs) Q e le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint (ir x)) rfl
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hrhs, hrty]
  simp only [typeof, cop, Exec.assignLoc, Cfrontend.Ctypes.access_mode, Mem.storev]
  show match Mem.store .Mint32 m b (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 e le m' | none => False
  rw [Alloc.addr_int c (by omega), hst]
  exact hQ m' harr' (Unch.store hst rfl) (Keep.store hst (by
    simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl]; omega))
    (agrees_store32 harr hc hst hl hK (Hybrid.Footprint.plainV_int _))

end NautyVerified.Proofs.Bestcell
