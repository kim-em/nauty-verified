import NautyVerified.Proofs.PutCore.C.Bytes

/-!
# `nv_put_core`'s loop, in Clight

`wp_tail`: the end of a round (`len += |text x|; k++;` and the two exits). `wp_coreLoop`: the
loop follows the model's `loop` from a state `s` to its final state, keeping `a`, the other
blocks, and the agreement with the entry memory outside `buf`.
-/

namespace NautyVerified.Proofs.PutCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Hybrid.Footprint (Agrees InWritten Loc)
open NautyVerified.PutCore (Par Dom Small cap limit St)
open NautyVerified.Proofs.RefineCells (base)
open CompCert4Lean.Cfrontend.Cop (cast_int_long sem_binary_operation)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls} {ge : genv}

theorem k5 : cast_int_long .Signed (ir 5) = ln 5 := rfl
theorem k32744 : cast_int_long .Signed (Lib.Integers.Int.sub (ir 32768) (ir 24)) = ln 32744 := rfl

theorem div_z8 (ce : composite_env) (m : mem) {c : Nat} (hc : c ≤ 3) :
    sem_binary_operation ce .Odiv (.Vlong (ln (8 * c))) tlong (.Vint (ir 8)) tint m =
      some (.Vlong (ln c)) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- `len = len + 5 - z8 / 8; k++; if (pos + len > NV_CAP - 24) break; if (j + k >= n) break;` -/
theorem wp_tail (I : Ids) (hI : I = denseIds ∨ I = sparseIds) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {L Z K pos j n : Nat} (hZ : Z ≤ 3)
    (hlen : PTree.get id.len le = some (.Vlong (ln L)))
    (hz8 : PTree.get I.z8 le = some (.Vlong (ln (8 * Z))))
    (hk : PTree.get id.k le = some (.Vlong (ln K)))
    (hpos : PTree.get id.pos le = some (.Vlong (ln pos)))
    (hj : PTree.get id.j le = some (.Vlong (ln j)))
    (hn : PTree.get id.n le = some (.Vlong (ln n)))
    (hb : L + pos + j + K + n < 2 ^ 62)
    (h : ∀ le', PTree.get id.len le' = some (.Vlong (ln (L + 5 - Z))) →
      PTree.get id.k le' = some (.Vlong (ln (K + 1))) →
      (∀ x, x ≠ id.len → x ≠ id.k → PTree.get x le' = PTree.get x le) →
      if limit < pos + (L + 5 - Z) ∨ n ≤ j + (K + 1) then Q.brk E0 empty_env le' m
      else Q.normal E0 empty_env le' m) :
    Wp xi ge f (tailC I) Q empty_env le m := by
  rcases hI with rfl | rfl <;> (
  refine wp_sset (v := .Vlong (ln (L + 5 - Z))) ?_ ?_
  · simp only [Exec.evalExpr, hlen, hz8, typeof, add_si, k5, addN, div_z8 _ _ hZ, sub_ss]
    rw [subN (by omega)]
  refine wp_sset (v := .Vlong (ln (K + 1))) ?_ ?_
  · simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, hk, typeof, add_si,
      k1, addN]
  have hq := h (PTree.set id.k (.Vlong (ln (K + 1))) (PTree.set id.len (.Vlong (ln (L + 5 - Z))) le))
    (by simp (config := {decide := true}) only [temps_gso, temps_gss])
    (by simp only [temps_gss])
    (fun x h1 h2 => by simp only [temps_gso _ _ h1, temps_gso _ _ h2])
  apply wp_seq; apply wp_sk
  apply wp_if_eval
  simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, hpos, typeof, add_ss,
    addN, Exec.sub_ii, gt_si, k32744, ltN (a := 32744) (b := pos + (L + 5 - Z)) (by decide) (by omega),
    Exec.bool_of_bool]
  by_cases c1 : 32744 < pos + (L + 5 - Z)
  · simp only [c1, decide_true, ite_true]
    apply wp_break
    simp only [seqPost]
    have : limit < pos + (L + 5 - Z) := c1
    simpa only [this, true_or, ite_true] using hq
  · simp only [c1, decide_false]
    apply wp_skip
    simp only [seqPost, after_E0']
    apply wp_sk
    apply wp_if_eval
    simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, hj, hn, typeof,
      add_ss, addN, ge_ss, ltN (a := j + (K + 1)) (b := n) (by omega) (by omega), Exec.bool_of_bool]
    have c1' : ¬ limit < pos + (L + 5 - Z) := c1
    by_cases c2 : j + (K + 1) < n
    · simp only [c2, decide_true, Bool.not_true]
      apply wp_skip
      simpa only [c1', (show ¬ n ≤ j + (K + 1) by omega), or_self, ite_false] using hq
    · simp only [c2, decide_false, Bool.not_false, ite_true]
      apply wp_break
      simpa only [(show n ≤ j + (K + 1) by omega), or_true, ite_true] using hq)

/-- The word `v` holds: `word x`'s bytes. -/
theorem bytesW_cv {X : Nat} (hX : X < 10000) : bytesW (PutCore.cv X) = PutCore.word X := by
  obtain ⟨h1, -, h3, -⟩ := ok_facts hX
  apply List.ext_getElem (by rw [length_bytesW, h3])
  intro i hi hi'
  rw [getElem_bytesW, h1 i (by rw [length_bytesW] at hi; exact hi)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

/-- What the loop keeps fixed: `a`'s entries, the blocks, `buf`'s written region. -/
structure LoopCtx (P : Par) (m₀ : mem) (ba : block) (oa : ptrofs) (bb : block) (ob : ptrofs)
    (ls : List Loc) : Prop where
  dom : Dom P
  load : ∀ i < P.n, Mem.load .Mint32 m₀ ba (zOfInt (base oa + 4 * (i : Int))) =
    some (.Vint (ir (P.a i))) ∧ InInt (P.a i)
  afit : base oa + 4 * P.n < 2 ^ 64
  apart : ba ≠ bb
  written : ∀ z : Z, base ob ≤ intOfZ z → intOfZ z < base ob + cap → InWritten ls bb z

theorem Tmp.of {I : Ids} {le le' : temp_env} {P : Par} {ba : block} {oa : ptrofs} {bb : block}
    {ob : ptrofs} (T : Tmp I le P ba oa bb ob)
    (h : ∀ x, (x = id.a ∨ x = id.n ∨ x = id.j ∨ x = id.pos ∨ x = I.buf) → PTree.get x le' = PTree.get x le) :
    Tmp I le' P ba oa bb ob :=
  ⟨by rw [h _ (by simp)]; exact T.a, by rw [h _ (by simp)]; exact T.n, by rw [h _ (by simp)]; exact T.j,
    by rw [h _ (by simp)]; exact T.pos, by rw [h _ (by simp)]; exact T.buf⟩

/-- The loop state at `le`, `m`: the model's state `s`, from which `loop` reaches `R`. -/
def LoopInv (I : Ids) (P : Par) (m₀ : mem) (ba : block) (oa : ptrofs) (bb : block) (ob : ptrofs)
    (ls : List Loc) (R : St) (w : Nat) (le : temp_env) (m : mem) : Prop :=
  ∃ s : St, w = P.n - (P.j + s.k) ∧ P.j + s.k < P.n ∧ P.pos + s.len ≤ limit ∧
    PutCore.loop P (P.n - (P.j + s.k)) s = R ∧ Tmp I le P ba oa bb ob ∧
    PTree.get id.k le = some (.Vlong (ln s.k)) ∧ PTree.get id.len le = some (.Vlong (ln s.len)) ∧
    BufAt m bb ob s.buf ∧ Stores m₀ m bb ls

/-- The loop's exit: the final state `R`. -/
def LoopFin (I : Ids) (P : Par) (m₀ : mem) (ba : block) (oa : ptrofs) (bb : block) (ob : ptrofs)
    (ls : List Loc) (R : St) (le : temp_env) (m : mem) : Prop :=
  Tmp I le P ba oa bb ob ∧ PTree.get id.k le = some (.Vlong (ln R.k)) ∧
    PTree.get id.len le = some (.Vlong (ln R.len)) ∧ BufAt m bb ob R.buf ∧ Stores m₀ m bb ls

set_option maxHeartbeats 1000000 in
/-- One round of the loop. -/
theorem wp_round (I : Ids) (hI : I = denseIds ∨ I = sparseIds) {f : function} {Q : Post}
    {P : Par} {m₀ : mem} {ba : block} {oa : ptrofs} {bb : block} {ob : ptrofs} {ls : List Loc}
    {R : St} (C : LoopCtx P m₀ ba oa bb ob ls) {w : Nat} {le : temp_env} {m : mem}
    (hinv : LoopInv I P m₀ ba oa bb ob ls R w le m)
    (hfin : ∀ le' m', LoopFin I P m₀ ba oa bb ob ls R le' m' → Q.normal E0 empty_env le' m') :
    Wp xi ge f (round I)
      { normal := fun t e le' m' => t = E0 ∧ e = empty_env ∧
          ∃ w' < w, LoopInv I P m₀ ba oa bb ob ls R w' le' m',
        cont := fun t e le' m' => t = E0 ∧ e = empty_env ∧
          ∃ w' < w, LoopInv I P m₀ ba oa bb ob ls R w' le' m',
        brk := fun t e le' m' => t = E0 ∧ e = empty_env ∧ Q.normal E0 empty_env le' m',
        ret := fun _ _ _ => False } empty_env le m := by
  obtain ⟨s, rfl, hjk, hpl, hR, T, hk, hlen, hB, hs⟩ := hinv
  have hD := C.dom
  have hn31 := hD.n_lt
  have hposl := hD.pos_le
  have hl0 : limit = 32744 := rfl
  have hcap : cap = 32768 := rfl
  obtain ⟨F, hF⟩ : ∃ F, P.n - (P.j + s.k) = F + 1 := ⟨P.n - (P.j + s.k) - 1, by omega⟩
  rw [hF] at hR
  simp only [PutCore.loop] at hR
  obtain ⟨hld, hx⟩ := C.load (P.j + s.k) hjk
  have hld' : Mem.load .Mint32 m ba (zOfInt (base oa + 4 * ((P.j + s.k : Nat) : Int))) =
      some (.Vint (ir (P.a (P.j + s.k)))) := by
    rw [hs.unch.load _ _ _ C.apart]; exact hld
  have hfit : base oa + 4 * ((P.j + s.k : Nat) : Int) < 2 ^ 64 := by have := C.afit; omega
  -- `;`
  apply wp_seq; apply wp_sk; apply wp_skip; simp only [seqPost, after_E0']
  -- `w = a[j + k]`
  refine wp_sset (eval_w T hk hfit hld' hx) ?_
  have hwt : PTree.get id.w (PTree.set id.w (.Vlong (lr (P.a (P.j + s.k)))) le) =
      some (.Vlong (lr (P.a (P.j + s.k)))) := temps_gss _ _ _
  generalize hle1 : PTree.set id.w (.Vlong (lr (P.a (P.j + s.k)))) le = le1 at hwt
  have T1 : Tmp I le1 P ba oa bb ob := T.of fun x hx => by
    rw [← hle1]
    rcases hI with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact temps_gso _ _ (by decide)
  have hk1 : PTree.get id.k le1 = some (.Vlong (ln s.k)) := by rw [← hle1, temps_gso _ _ (by decide)]; exact hk
  have hlen1 : PTree.get id.len le1 = some (.Vlong (ln s.len)) := by
    rw [← hle1, temps_gso _ _ (by decide)]; exact hlen
  -- `if (w > 9999) break;`
  apply wp_seq; apply wp_sk
  apply wp_if_eval
  simp only [Exec.evalExpr, hwt, typeof, Exec.gt_ll,
    ltu_9999 hx.1 hx.2, Exec.bool_of_bool]
  by_cases hsm : Small (P.a (P.j + s.k))
  case neg =>
    simp only [hsm, decide_false, Bool.not_false, ite_true]
    apply wp_break
    simp only [seqPost]
    rw [if_pos hsm] at hR
    subst hR
    exact ⟨by trivial, by trivial, hfin le1 m ⟨T1, hk1, hlen1, hB, hs⟩⟩
  simp only [hsm, decide_true, Bool.not_true]
  apply wp_skip; simp only [seqPost, after_E0']
  rw [if_neg (fun h => h hsm)] at hR
  generalize hX : (P.a (P.j + s.k)).toNat = X at hR
  have hX' : X < 10000 := by have := hsm.2; omega
  rw [lr_small hsm, hX] at hwt
  -- the arithmetic
  refine wp_arith I hI hX' hwt fun le2 hv2 hz2 ho2 => ?_
  have T2 : Tmp I le2 P ba oa bb ob := T1.of fun x hx => by
    apply ho2 <;> rcases hI with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have hk2 : PTree.get id.k le2 = some (.Vlong (ln s.k)) := by
    rw [ho2 _ (by rcases hI with rfl | rfl <;> decide) (by decide) (by decide) (by decide)
      (by rcases hI with rfl | rfl <;> decide)]; exact hk1
  have hlen2 : PTree.get id.len le2 = some (.Vlong (ln s.len)) := by
    rw [ho2 _ (by rcases hI with rfl | rfl <;> decide) (by decide) (by decide) (by decide)
      (by rcases hI with rfl | rfl <;> decide)]; exact hlen1
  obtain ⟨-, htx, -, -, -, f6, -⟩ := ok_facts hX'
  have hcv : PutCore.cv X < 2 ^ 64 :=
    lt64 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) f6)
  have hzc := zc_le X
  -- the bytes
  refine wp_bytes I hI hB hs C.written (by omega) hcv T2.buf hlen2 hv2 fun le3 m3 hB3 hs3 ho3 => ?_
  rw [bytesW_cv hX'] at hB3
  have T3 : Tmp I le3 P ba oa bb ob := T2.of fun x hx => by
    apply ho3; rcases hI with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have hz3 : PTree.get I.z8 le3 = some (.Vlong (ln (8 * PutCore.zc X))) := by
    rw [ho3 _ (by rcases hI with rfl | rfl <;> decide)]; exact hz2
  have hk3 : PTree.get id.k le3 = some (.Vlong (ln s.k)) := by rw [ho3 _ (by decide)]; exact hk2
  have hlen3 : PTree.get id.len le3 = some (.Vlong (ln s.len)) := by rw [ho3 _ (by decide)]; exact hlen2
  -- the tail
  refine wp_tail I hI hzc hlen3 hz3 hk3 T3.pos T3.j T3.n (by omega) fun le4 hlen4 hk4 ho4 => ?_
  have T4 : Tmp I le4 P ba oa bb ob := T3.of fun x hx => by
    apply ho4 <;> rcases hI with rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  have hL : s.len + 5 - PutCore.zc X = s.len + (PutCore.text X).length := by omega
  rw [hL] at hlen4 ⊢
  by_cases hc : limit < P.pos + (s.len + (PutCore.text X).length) ∨ P.n ≤ P.j + (s.k + 1)
  · rw [if_pos hc]
    rw [if_pos (by simpa only [Nat.add_assoc] using hc)] at hR
    subst hR
    exact ⟨by trivial, by trivial, hfin le4 m3 ⟨T4, hk4, hlen4, hB3, hs3⟩⟩
  · rw [if_neg hc]
    rw [if_neg (by simpa only [Nat.add_assoc] using hc)] at hR
    refine ⟨rfl, rfl, F, by omega, ⟨s.k + 1, s.len + (PutCore.text X).length,
      PutCore.put s.buf s.len (PutCore.word X)⟩, by simp only; omega, by simp only; omega,
      by simp only; omega, ?_, T4, hk4, hlen4, hB3, hs3⟩
    simp only
    rw [show P.n - (P.j + (s.k + 1)) = F by omega]
    exact hR

/-- The loop, from a state `s` on, to its final state `R`. -/
theorem wp_coreLoop (I : Ids) (hI : I = denseIds ∨ I = sparseIds) {f : function} {Q : Post}
    {P : Par} {m₀ : mem} {ba : block} {oa : ptrofs} {bb : block} {ob : ptrofs} {ls : List Loc}
    {R : St} (C : LoopCtx P m₀ ba oa bb ob ls) {w : Nat} {le : temp_env} {m : mem}
    (hinv : LoopInv I P m₀ ba oa bb ob ls R w le m)
    (hfin : ∀ le' m', LoopFin I P m₀ ba oa bb ob ls R le' m' → Q.normal E0 empty_env le' m') :
    Wp xi ge f (.Sloop (round I) .Sskip) Q empty_env le m :=
  wp_loopE (I := LoopInv I P m₀ ba oa bb ob ls R)
    (J := fun w le m => ∃ w' < w, LoopInv I P m₀ ba oa bb ob ls R w' le m)
    (fun _ _ _ h => wp_round I hI C h hfin)
    (fun _ _ _ h => wp_skip ⟨rfl, rfl, h⟩) hinv

end NautyVerified.Proofs.PutCore
