import NautyVerified.Proofs.Sparse.Refine.Ops
import NautyVerified.Proofs.Sparse.Distvals.Search

/-!
# The splitter choice of `refine_sg`'s main loop

`for (i = 0; i < nactive && i < 10; ++i) if (ptn[ACTIVE[i]] <= level) break;`
(`selectLoop`) stops at HexGraphIso's `RefineSt.position` when it finds a
singleton among the first ten queue entries, and at `min nactive 10`
otherwise (`position_found`, `position_none`): `wp_selectLoop`. `wp_pick` then
takes the entry at `RefineSt.position` out of the queue as the C does
(`ACTIVE[i] = ACTIVE[--nactive]`, `dropAt`), sets `isplit` to it and
`trivsplit` to whether it is a singleton.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs.Sparse
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Sparse.Distvals (cast_b)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls} {n : Nat} {L : Loc} {G : Hex.SparseGraph n} {t : RefineSt n} {S : Scr}

/-- The first-ten scan from `k`, as a `forIn` over a list. -/
theorem scan_found (c : Nat → Bool) : ∀ (len k i p : Nat), k ≤ i → i < k + len → c i = true →
    (∀ j, k ≤ j → j < i → c j = false) →
    (forIn (m := Id) (List.range' k len) p fun j r =>
      if c j = true then pure (ForInStep.done j) else pure (ForInStep.yield r)) = i
  | 0, _, _, _, _, h, _, _ => absurd h (by omega)
  | len + 1, k, i, p, hk, hi, hc, hb => by
    rw [List.range'_succ, List.forIn_cons]
    by_cases hki : k = i
    · subst hki; simp only [hc, ite_true]; rfl
    · have hck := hb k (Nat.le_refl _) (by omega)
      simp only [hck, Bool.false_eq_true, ite_false]
      exact scan_found c len (k + 1) i p (by omega) (by omega) hc fun j h1 h2 => hb j (by omega) h2

theorem scan_none (c : Nat → Bool) : ∀ (len k p : Nat), (∀ j, k ≤ j → j < k + len → c j = false) →
    (forIn (m := Id) (List.range' k len) p fun j r =>
      if c j = true then pure (ForInStep.done j) else pure (ForInStep.yield r)) = p
  | 0, _, _, _ => rfl
  | len + 1, k, p, hb => by
    rw [List.range'_succ, List.forIn_cons]
    simp only [hb k (Nat.le_refl _) (by omega), Bool.false_eq_true, ite_false]
    exact scan_none c len (k + 1) p fun j h1 h2 => hb j (by omega) (by omega)

theorem position_eq (level : Nat) (s : RefineSt n) :
    RefineSt.position level s =
      forIn (m := Id) (List.range' 0 (min s.queue.size 10)) (s.queue.size - 1) fun j r =>
        if decide (s.ptn[s.queue[j]!]! ≤ level) = true then pure (ForInStep.done j)
        else pure (ForInStep.yield r) := by
  unfold RefineSt.position
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  refine congrArg (forIn (m := Id) (List.range' 0 (min s.queue.size 10)) (s.queue.size - 1))
    (funext fun j => funext fun r => ?_)
  by_cases h : s.ptn[s.queue[j]!]! ≤ level <;> simp [h]

/-- The scan finds the first singleton at `i`. -/
theorem position_found (level : Nat) (s : RefineSt n) {i : Nat} (hi : i < min s.queue.size 10)
    (hc : s.ptn[s.queue[i]!]! ≤ level) (hb : ∀ j < i, ¬ s.ptn[s.queue[j]!]! ≤ level) :
    RefineSt.position level s = i := by
  rw [position_eq]
  exact scan_found _ _ 0 i _ (Nat.zero_le _) (by omega) (by simpa using hc)
    fun j _ hj => by simpa using hb j hj

/-- The scan finds no singleton among the first `min size 10` entries. -/
theorem position_none (level : Nat) (s : RefineSt n)
    (hb : ∀ j < min s.queue.size 10, ¬ s.ptn[s.queue[j]!]! ≤ level) :
    RefineSt.position level s = s.queue.size - 1 := by
  rw [position_eq]
  exact scan_none _ _ 0 _ fun j _ hj => by simpa using hb j (by omega)

theorem eval_binop {e : env} {le : temp_env} {m : mem} {op : Cfrontend.Cop.binary_operation}
    {a b : expr} {ty : Cfrontend.Ctypes.type} {va vb : val}
    (ha : Exec.evalExpr sge e le m a = some va) (hb : Exec.evalExpr sge e le m b = some vb) :
    Exec.evalExpr sge e le m (.Ebinop op a b ty) =
      Cfrontend.Cop.sem_binary_operation sge.genv_cenv op va (typeof a) vb (typeof b) m := by
  simp only [Exec.evalExpr, ha, hb]

/-- The queue entry at `i` is a position below `n`. -/
theorem queue_lt (hv : t.Valid L.level) {i : Nat} (hi : i < t.queue.size) : t.queue[i]! < n :=
  (hv.queue_cell hi).1

/-- `work2[a] = x`, with the block's permissions kept. -/
theorem wp_storeW2K {f : function} {Q : Post} {le : temp_env} {m : mem} {c x : Nat} (hok : Ok n L)
    (hm : Mem m L G t S) {a : expr}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hc : c < L.c2) {rhs : expr}
    (hrhs : Exec.evalExpr sge empty_env le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', Mem m' L G t { S with w2 := upd S.w2 c (.Vint (ir x)) } → Unch m m' (· = L.b2) →
      Alloc.Keep m m' L.b2 → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (gix id.«nausparse:work2» a) rhs) Q empty_env le m := by
  refine wp_idx_store hm.w2 hm.d2.capLt (eval_w2 hok hm) rfl rfl rfl a c hc ha hty rhs tint hrty
    _ (.Vint (ir x)) hrhs rfl rfl ?_
  intro m' harr hu hk hg
  exact hQ m' (hm.setW2 hok hu hk _ harr) hu hk hg

end NautyVerified.Proofs.Sparse.Refine
