import NautyVerified.Proofs.SparseHarness.Spec
import NautyVerified.Proofs.Harness.Phases
import NautyVerified.Proofs.Sparse.Arr

/-!
# The `sparsegraph` locals of `sparse_main`

`sparse_main` keeps `sg` and `canong` as local `sparsegraph` structs. Their
ten members lie at bytes `8 * i` (`nv`, the third, is an `int`; the others
are 8 bytes), so a member is a slot `i < 10`. `SgAt m b vals`: slot `i` of
the struct at `b` is writable and, when `vals i = some v`, holds `v`
(`SlotAt`). `wp_sgStore`: an assignment to a member of a local struct sets
its slot. `sgAt_alloc`: a freshly allocated struct has every slot writable.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Search (FieldAt)
open NautyVerified.Proofs.Sparse (sgTy fofs)

/-- Normalise a sequence postcondition and step through sequences and skips
up to the first other statement. -/
macro "wp_seqs" : tactic => `(tactic| (try simp only [seqPost, Post.after, E0_append, append_E0]) <;>
  repeat (first | (apply wp_seq; try simp only [seqPost, Post.after]) |
    (apply wp_skip; try simp only [seqPost, Post.after, E0_append, append_E0])))

/-- The chunk of slot `i` of a `sparsegraph`. -/
def sgChunk (i : Nat) : memory_chunk := if i = 2 then .Mint32 else .Mint64

theorem csize_sgChunk (i : Nat) : csize (sgChunk i) = if i = 2 then 4 else 8 := by
  unfold sgChunk; split <;> rfl

/-- Slot `i` of the struct at `b`: writable, holding `v` when `ov = some v`. -/
def SlotAt (m : mem) (b : block) (i : Nat) : Option val → Prop
  | some v => FieldAt m (sgChunk i) b (8 * i) v
  | none => Mem.valid_access m (sgChunk i) b (zOfInt (8 * i)) .Writable

theorem SlotAt.writable {m : mem} {b : block} {i : Nat} {ov : Option val} (h : SlotAt m b i ov) :
    Mem.valid_access m (sgChunk i) b (zOfInt (8 * i)) .Writable := by
  cases ov with
  | none => exact h
  | some v => exact FieldAt.writable h

/-- The struct at `b`, slot by slot, its 80 bytes freeable. -/
def SgAt (m : mem) (b : block) (vals : Nat → Option val) : Prop :=
  (∀ i < 10, SlotAt m b i (vals i)) ∧ Mem.range_perm m b (zOfInt 0) (zOfInt 80) .Cur .Freeable

theorem SgAt.unch {m m' : mem} {S : block → Prop} {b : block} {vals : Nat → Option val}
    (h : SgAt m b vals) (hu : Unch m m' S) (hb : ¬ S b) : SgAt m' b vals := by
  refine ⟨fun i hi => ?_, Harness.Unch.range_perm hu hb h.2⟩
  have := h.1 i hi
  cases hv : vals i with
  | none => rw [hv] at this; exact hu.access _ _ _ _ hb this
  | some v => rw [hv] at this; exact this.unch hu hb

/-- Storing slot `j` sets it and keeps the others. -/
theorem SgAt.store {m m' : mem} {b : block} {vals : Nat → Option val} (h : SgAt m b vals) {j : Nat}
    (hj : j < 10) {w : val} (hst : Mem.store (sgChunk j) m b (zOfInt (8 * j)) w = some m') :
    SgAt m' b (upd vals j (some (Val.load_result (sgChunk j) w))) := by
  refine ⟨fun i hi => ?_, fun o ho => Mem.perm_store_1 _ _ _ _ _ _ hst _ _ _ _ (h.2 o ho)⟩
  simp only [upd]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    exact FieldAt.store_same hst (h.1 i hi).writable
  · rw [ite_eq_right hij]
    have hd : (8 * i : Nat) + csize (sgChunk i) ≤ (8 * j : Nat) ∨
        (8 * j : Nat) + csize (sgChunk j) ≤ (8 * i : Nat) := by
      rw [csize_sgChunk, csize_sgChunk]
      split <;> split <;> omega
    have := h.1 i hi
    cases hv : vals i with
    | none =>
      rw [hv] at this
      exact Mem.store_valid_access_1 _ _ _ _ _ _ hst _ _ _ _ this
    | some v =>
      rw [hv] at this
      exact this.store_other hst (by push_cast at hd ⊢; omega)

/-- A struct allocated with all 80 bytes freeable has every slot writable. -/
theorem sgAt_perm {m : mem} {b : block} (h : Mem.range_perm m b (zOfInt 0) (zOfInt 80) .Cur .Freeable) :
    SgAt m b (fun _ => none) := by
  refine ⟨fun i hi => ?_, h⟩
  show Mem.valid_access m (sgChunk i) b (zOfInt (8 * i)) .Writable
  refine ⟨fun o ho => Mem.perm_implies _ _ _ _ _ _ (h o ⟨?_, ?_⟩) (.perm_F_any _), ?_⟩
  · obtain ⟨h1, -⟩ := ho
    change intOfZ _ ≤ intOfZ _ at h1 ⊢
    simp only [intOfZ_zOfInt] at h1 ⊢; omega
  · obtain ⟨-, h2⟩ := ho
    change intOfZ _ < intOfZ (ZArith.BinInt.Z.add _ _) at h2
    change intOfZ _ < intOfZ _
    have := csize_sgChunk i
    simp only [intOfZ_add, intOfZ_zOfInt] at h2 ⊢
    change _ < _ + csize (sgChunk i) at h2
    rw [this] at h2; split at h2 <;> omega
  · unfold sgChunk
    split
    · subst_vars; exact ⟨zOfInt 4, rfl⟩
    · exact ⟨zOfInt (i : Int), by
        rw [Z_eq_iff]
        rw [show Common.Memdata.align_chunk .Mint64 = zOfInt 8 from rfl]
        simp only [intOfZ_mul, intOfZ_zOfInt]⟩

/-- Byte `8 * j` of a struct at offset 0. -/
theorem ofs_slot {j : Nat} (hj : j < 10) :
    Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt (8 * j : Nat)))) = zOfInt (8 * j : Nat) := by
  rw [Z_eq_iff]
  have := Proofs.Sparse.Updatecan.fofs_int (sofs := Ptrofs.zero) (k := (8 * j : Nat))
    (by rw [show intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 from rfl]; omega) (by omega)
  simp only [fofs] at this
  rw [this, intOfZ_zOfInt, show intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 from rfl, Int.zero_add]

set_option maxRecDepth 100000 in
theorem lval_wlen (b : block) (o : ptrofs) :
    Exec.lvalOfField sparseGe sgTy sparse.id.wlen (.Vptr b o) =
      some (b, Ptrofs.add o (Ptrofs.repr (zOfInt 72)), .Full) := rfl

/-- A member of a local struct. -/
abbrev mem_ (x f : ident) (ty : Cfrontend.Ctypes.type) : expr := .Efield (.Evar x sgTy) f ty

/-- Evaluating a member of a local struct `x`, held at block `b`. -/
theorem eval_mem {ge : genv} {e : env} {le : temp_env} {m : mem} {x f : ident}
    {ty : Cfrontend.Ctypes.type} {chunk : memory_chunk} {b : block} {k : Int} {v : val}
    (hx : PTree.get x e = some (b, sgTy))
    (hl : Exec.lvalOfField ge sgTy f (.Vptr b Ptrofs.zero) =
      some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt k)), .Full))
    (ho : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt k))) = zOfInt k)
    (hmode : access_mode ty = .By_value chunk)
    (hv : Mem.load chunk m b (zOfInt k) = some v) :
    Exec.evalExpr ge e le m (mem_ x f ty) = some v := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, hx, ite_true]
  simp only [Exec.derefLoc, typeof, show access_mode sgTy = .By_copy from rfl, hl]
  rw [hmode]
  show Mem.load _ _ _ _ = _
  rw [ho, hv]

/-- Reading slot `j` of a local struct. -/
theorem eval_slot {ge : genv} {e : env} {le : temp_env} {m : mem} {x f : ident}
    {ty : Cfrontend.Ctypes.type} {b : block} {vals : Nat → Option val} {j : Nat} {v : val}
    (hj : j < 10) (hx : PTree.get x e = some (b, sgTy))
    (hl : Exec.lvalOfField ge sgTy f (.Vptr b Ptrofs.zero) =
      some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt (8 * j : Nat))), .Full))
    (hmode : access_mode ty = .By_value (sgChunk j)) (h : SgAt m b vals) (hvj : vals j = some v) :
    Exec.evalExpr ge e le m (mem_ x f ty) = some v := by
  have := h.1 j hj
  rw [hvj] at this
  exact eval_mem hx hl (ofs_slot hj) hmode this.load

/-- `x.f = rhs` for a member at slot `j` of the local struct `x`. -/
theorem wp_sgStore {xi : ExternalCalls} {ge : genv} {f : function} {Q : Post} {e : env}
    {le : temp_env} {m : mem} {x fld : ident} {fty : Cfrontend.Ctypes.type} {rhs : expr}
    {b : block} {vals : Nat → Option val} {v w : val} (j : Nat) (hj : j < 10)
    (hx : PTree.get x e = some (b, sgTy))
    (hl : Exec.lvalOfField ge sgTy fld (.Vptr b Ptrofs.zero) =
      some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt (8 * j : Nat))), .Full))
    (hmode : access_mode fty = .By_value (sgChunk j))
    (hrhs : Exec.evalExpr ge e le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) fty m = some w)
    (h : SgAt m b vals)
    (hQ : ∀ m', SgAt m' b (upd vals j (some (Val.load_result (sgChunk j) w))) → Unch m m' (· = b) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Q.normal E0 e le m') :
    Wp xi ge f (.Sassign (mem_ x fld fty) rhs) Q e le m := by
  obtain ⟨m', hm'⟩ := Mem.valid_access_store m (sgChunk j) b (zOfInt (8 * j : Nat)) w (h.1 j hj).writable
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, Exec.lvalOfVar, hx, ite_true,
    show access_mode sgTy = .By_copy from rfl, Exec.derefLoc, hrhs]
  rw [show typeof (expr.Evar x sgTy : expr) = sgTy from rfl, hl, show typeof (mem_ x fld fty) = fty from rfl]
  simp only [hcast]
  simp only [Exec.assignLoc, hmode, Mem.storev, ofs_slot hj, hm']
  exact hQ m' (h.store hj hm') (Unch.store hm' rfl) fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hm' _ hz

end NautyVerified.Proofs.SparseHarness
