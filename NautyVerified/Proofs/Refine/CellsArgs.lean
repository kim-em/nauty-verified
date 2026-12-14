import NautyVerified.Proofs.Refine.Step
import NautyVerified.Proofs.Alloc.KeepV

/-!
# `refine`'s stores into `nv_cells_arg`

`wp_setField`: `nv_cells_arg.f = e;` (or `nv_triv_arg.f = e;`) stores `e`'s value at
`f`'s offset in the block `Block.nvCellsArg` of the union `nv_arg` whose members the two
structs are. `FieldsAt m fs`: each `(o, chunk, v)` of `fs`
loads from the struct at offset `o`. `wp_setFieldAcc` adds a store to `FieldsAt`,
keeping `CellsOk` and changing only the struct's block.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source
open Hex.GraphIso.Nauty
open NautyVerified.Proofs.Set (sk)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The type of `nv_cells_arg`. -/
abbrev cellsTy : Cfrontend.Ctypes.type := .Tstruct dense.id.«nv_cells» Cfrontend.Ctypes.noattr

/-- The type of `nv_triv_arg`. -/
abbrev trivTy : Cfrontend.Ctypes.type := .Tstruct dense.id.«nv_triv» Cfrontend.Ctypes.noattr

/-- The type of the union `nv_arg`. -/
abbrev argTy : Cfrontend.Ctypes.type := .Tunion dense.id.«nv_args» Cfrontend.Ctypes.noattr

local notation "N" => Block.nvCellsArg

/-! ## Field offsets -/

kernel_rfl field_g : Exec.lvalOfField ge cellsTy dense.id.«g» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 0), .Full)
kernel_rfl field_lab : Exec.lvalOfField ge cellsTy dense.id.«lab» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 8), .Full)
kernel_rfl field_ptn : Exec.lvalOfField ge cellsTy dense.id.«ptn» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 16), .Full)
kernel_rfl field_numcells : Exec.lvalOfField ge cellsTy dense.id.«numcells» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 24), .Full)
kernel_rfl field_count : Exec.lvalOfField ge cellsTy dense.id.«count» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 32), .Full)
kernel_rfl field_active : Exec.lvalOfField ge cellsTy dense.id.«active» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 40), .Full)
kernel_rfl field_workset : Exec.lvalOfField ge cellsTy dense.id.«workset» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 48), .Full)
kernel_rfl field_bucket : Exec.lvalOfField ge cellsTy dense.id.«bucket» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 56), .Full)
kernel_rfl field_workperm : Exec.lvalOfField ge cellsTy dense.id.«workperm» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 64), .Full)
kernel_rfl field_level : Exec.lvalOfField ge cellsTy dense.id.«level» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 72), .Full)
kernel_rfl field_m : Exec.lvalOfField ge cellsTy dense.id.«m» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 76), .Full)
kernel_rfl field_n : Exec.lvalOfField ge cellsTy dense.id.«n» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 80), .Full)
kernel_rfl field_wlo : Exec.lvalOfField ge cellsTy dense.id.«wlo» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 84), .Full)
kernel_rfl field_wn : Exec.lvalOfField ge cellsTy dense.id.«wn» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 88), .Full)
kernel_rfl field_hint : Exec.lvalOfField ge cellsTy dense.id.«hint» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 92), .Full)
kernel_rfl field_maxpos : Exec.lvalOfField ge cellsTy dense.id.«maxpos» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 96), .Full)
kernel_rfl field_longcode : Exec.lvalOfField ge cellsTy dense.id.«longcode» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 104), .Full)

kernel_rfl field_cells : Exec.lvalOfField ge argTy dense.id.«cells» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.zero, .Full)
kernel_rfl field_triv : Exec.lvalOfField ge argTy dense.id.«triv» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.zero, .Full)

kernel_rfl fieldT_g : Exec.lvalOfField ge trivTy dense.id.«g» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 0), .Full)
kernel_rfl fieldT_lab : Exec.lvalOfField ge trivTy dense.id.«lab» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 8), .Full)
kernel_rfl fieldT_ptn : Exec.lvalOfField ge trivTy dense.id.«ptn» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 16), .Full)
kernel_rfl fieldT_numcells : Exec.lvalOfField ge trivTy dense.id.«numcells» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 24), .Full)
kernel_rfl fieldT_count : Exec.lvalOfField ge trivTy dense.id.«count» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 32), .Full)
kernel_rfl fieldT_active : Exec.lvalOfField ge trivTy dense.id.«active» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 40), .Full)
kernel_rfl fieldT_bucket : Exec.lvalOfField ge trivTy dense.id.«bucket» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 48), .Full)
kernel_rfl fieldT_level : Exec.lvalOfField ge trivTy dense.id.«level» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 56), .Full)
kernel_rfl fieldT_m : Exec.lvalOfField ge trivTy dense.id.«m» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 60), .Full)
kernel_rfl fieldT_n : Exec.lvalOfField ge trivTy dense.id.«n» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 64), .Full)
kernel_rfl fieldT_split1 : Exec.lvalOfField ge trivTy dense.id.«split1» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 68), .Full)
kernel_rfl fieldT_hint : Exec.lvalOfField ge trivTy dense.id.«hint» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 72), .Full)
kernel_rfl fieldT_longcode : Exec.lvalOfField ge trivTy dense.id.«longcode» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 80), .Full)

theorem eval_argU {le : temp_env} {m : mem} :
    Exec.evalExpr ge empty_env le m argU = some (.Vptr N Ptrofs.zero) := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, show PTree.get dense.id.«naugraph:nv_arg»
    (empty_env : env) = none from rfl, find_nvCellsArg, Exec.derefLoc, Cfrontend.Ctypes.access_mode]

theorem lval_cellsArg {le : temp_env} {m : mem} :
    Exec.evalLvalue ge empty_env le m cellsArg = some (N, Ptrofs.zero, .Full) := by
  rw [Exec.evalLvalue, eval_argU]; exact field_cells

theorem lval_trivArg {le : temp_env} {m : mem} :
    Exec.evalLvalue ge empty_env le m trivArg = some (N, Ptrofs.zero, .Full) := by
  rw [Exec.evalLvalue, eval_argU]; exact field_triv

theorem eval_cellsArg {le : temp_env} {m : mem} :
    Exec.evalExpr ge empty_env le m cellsArg = some (.Vptr N Ptrofs.zero) := by
  rw [Exec.evalExpr, eval_argU]
  simp only [show typeof argU = argTy from rfl, field_cells, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode]

theorem eval_trivArg {le : temp_env} {m : mem} :
    Exec.evalExpr ge empty_env le m trivArg = some (.Vptr N Ptrofs.zero) := by
  rw [Exec.evalExpr, eval_argU]
  simp only [show typeof argU = argTy from rfl, field_triv, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode]

/-! ## Loads from the struct -/

/-- Each `(o, chunk, v)` of `fs` loads from `nv_cells_arg` at offset `o`. -/
def FieldsAt (m : mem) (fs : List (Nat × memory_chunk × val)) : Prop :=
  ∀ x ∈ fs, Mem.load x.2.1 m N (zOfInt x.1) = some x.2.2

/-- Each `(k, chunk, v)` of `fs` loads from the struct at `(b, o)` at offset `k`. -/
def FieldsAtB (b : block) (o : ptrofs) (m : mem) (fs : List (Nat × memory_chunk × val)) : Prop :=
  ∀ x ∈ fs, Mem.load x.2.1 m b (zOfInt (intOfZ (Ptrofs.unsigned o) + x.1)) = some x.2.2

theorem FieldsAt.toB {m : mem} {fs : List (Nat × memory_chunk × val)} (h : FieldsAt m fs) :
    FieldsAtB N Ptrofs.zero m fs := by
  intro x hx
  have e : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := by decide
  rw [e, Int.zero_add]; exact h x hx

/-- Two fields share no byte. -/
def FieldApart (o : Nat) (c : memory_chunk) (x : Nat × memory_chunk × val) : Bool :=
  x.1 + size_chunk_nat x.2.1 ≤ o || o + size_chunk_nat c ≤ x.1

theorem FieldsAt.store {m m' : mem} {fs : List (Nat × memory_chunk × val)} {o : Nat}
    {c : memory_chunk} {v : val} (h : FieldsAt m fs) (hst : Mem.store c m N (zOfInt o) v = some m')
    (hlr : Val.load_result c v = v) (hd : fs.all (FieldApart o c) = true) :
    FieldsAt m' ((o, c, v) :: fs) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · rw [Mem.load_store_same _ _ _ _ _ _ hst]; exact congrArg some hlr
  · rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inr ?_)]
    · exact h x hx
    have hx' := List.all_eq_true.1 hd x hx
    simp only [FieldApart, Bool.or_eq_true, decide_eq_true_eq] at hx'
    have e1 : ∀ k : memory_chunk, intOfZ (size_chunk k) = (size_chunk_nat k : Int) := by
      intro k; cases k <;> rfl
    rcases hx' with h1 | h1
    · left
      show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, e1]; omega
    · right
      show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, e1]; omega

theorem FieldsAtB.store {b : block} {o : ptrofs} {m m' : mem} {fs : List (Nat × memory_chunk × val)}
    {k : Nat} {c : memory_chunk} {v : val} (h : FieldsAtB b o m fs)
    (hst : Mem.store c m b (zOfInt (intOfZ (Ptrofs.unsigned o) + k)) v = some m')
    (hlr : Val.load_result c v = v) (hd : fs.all (FieldApart k c) = true) :
    FieldsAtB b o m' ((k, c, v) :: fs) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · rw [Mem.load_store_same _ _ _ _ _ _ hst]; exact congrArg some hlr
  · rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inr ?_)]
    · exact h x hx
    have hx' := List.all_eq_true.1 hd x hx
    simp only [FieldApart, Bool.or_eq_true, decide_eq_true_eq] at hx'
    have e1 : ∀ k : memory_chunk, intOfZ (size_chunk k) = (size_chunk_nat k : Int) := by
      intro k; cases k <;> rfl
    rcases hx' with h1 | h1
    · left
      show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, e1]; omega
    · right
      show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, e1]; omega

/-- A field inside word `i` of the struct at `(b, o)`, aligned for its chunk, is writable. -/
theorem StructOk.access {b : block} {o : ptrofs} {w : Nat} {m : mem} (h : StructOk b o w m)
    {i k : Nat} {c : memory_chunk} (hi : i < w)
    (hlo : 8 * i ≤ k) (hhi : k + size_chunk_nat c ≤ 8 * i + 8)
    (hal : (intOfZ (align_chunk c)) ∣ (k : Int)) :
    Mem.valid_access m c b (zOfInt (intOfZ (Ptrofs.unsigned o) + k)) .Writable := by
  have e1 : intOfZ (size_chunk c) = (size_chunk_nat c : Int) := by cases c <;> rfl
  have hw := h i hi
  refine ⟨fun z hz => hw.1 z ⟨?_, ?_⟩, ?_⟩
  · have := hz.1
    show intOfZ _ ≤ intOfZ _
    change intOfZ _ ≤ intOfZ _ at this
    simp only [intOfZ_zOfInt] at this ⊢; omega
  · have := hz.2
    show intOfZ _ < intOfZ _
    change intOfZ _ < intOfZ _ at this
    simp only [intOfZ_add, intOfZ_zOfInt, e1] at this ⊢
    have : intOfZ (size_chunk .Mint64) = 8 := rfl
    omega
  · obtain ⟨q, hq⟩ := hw.2
    have hq' := congrArg intOfZ hq
    have h8 : intOfZ (align_chunk .Mint64) = 8 := rfl
    simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul, h8] at hq'
    have d8 : (8 : Int) ∣ intOfZ (Ptrofs.unsigned o) + (8 * i : Nat) := ⟨intOfZ q, by rw [hq', Int.mul_comm]⟩
    have ha : intOfZ (align_chunk c) ∣ 8 := by cases c <;> decide
    have hd : intOfZ (align_chunk c) ∣ intOfZ (Ptrofs.unsigned o) + k := by
      have e : intOfZ (Ptrofs.unsigned o) + k =
          (intOfZ (Ptrofs.unsigned o) + (8 * i : Nat)) - 8 * (i : Int) + k := by push_cast; omega
      rw [e]
      exact Int.dvd_add (Int.dvd_sub (Int.dvd_trans ha d8) (Int.dvd_trans ha (Int.dvd_mul_right _ _))) hal
    obtain ⟨k', hk⟩ := hd
    exact ⟨zOfInt k', by
      apply intOfZ_injective
      simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul]
      rw [hk, Int.mul_comm]⟩

theorem StructOk.store {b b' : block} {o : ptrofs} {w : Nat} {m m' : mem} {c : memory_chunk} {z : Z}
    {v : val} (h : StructOk b o w m) (hst : Mem.store c m b' z v = some m') : StructOk b o w m' :=
  fun i hi => Mem.store_valid_access_1 _ _ _ _ _ _ hst _ _ _ _ (h i hi)

/-- A field inside word `i` of `nv_cells_arg`, aligned for its chunk, is writable. -/
theorem CellsOk.access {m : mem} (h : CellsOk m) {i o : Nat} {c : memory_chunk} (hi : i < 14)
    (hlo : 8 * i ≤ o) (hhi : o + size_chunk_nat c ≤ 8 * i + 8)
    (hal : (intOfZ (align_chunk c)) ∣ (o : Int)) :
    Mem.valid_access m c N (zOfInt o) .Writable := by
  have e1 : intOfZ (size_chunk c) = (size_chunk_nat c : Int) := by cases c <;> rfl
  refine ⟨fun z hz => (h i hi).1 z ⟨?_, ?_⟩, ?_⟩
  · have := hz.1
    show intOfZ _ ≤ intOfZ _
    change intOfZ _ ≤ intOfZ _ at this
    simp only [intOfZ_zOfInt] at this ⊢; omega
  · have := hz.2
    show intOfZ _ < intOfZ _
    change intOfZ _ < intOfZ _ at this
    simp only [intOfZ_add, intOfZ_zOfInt, e1] at this ⊢
    have : intOfZ (size_chunk .Mint64) = 8 := rfl
    omega
  · obtain ⟨k, hk⟩ := hal
    exact ⟨zOfInt k, by
      apply intOfZ_injective
      simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul]
      rw [hk, Int.mul_comm]⟩

theorem CellsOk.store {m m' : mem} {c : memory_chunk} {o : Z} {v : val} (h : CellsOk m)
    (hst : Mem.store c m N o v = some m') : CellsOk m' := fun i hi =>
  Mem.store_valid_access_1 _ _ _ _ _ _ hst _ _ _ _ (h i hi)

/-! ## A store -/

/-- `A.f = rhs;` for `A` one of the union's members (`nv_cells_arg`, `nv_triv_arg`), of
struct type `sTy`, and a field at offset `o` with chunk `c`. -/
theorem wp_setField {f : function} {Q : Post} {le : temp_env} {m : mem} {fld : ident}
    {A : expr} {sTy : Cfrontend.Ctypes.type}
    {ty : Cfrontend.Ctypes.type} {rhs : expr} {o : Nat} {c : memory_chunk} {v : val}
    (hl : Exec.lvalOfField ge sTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full))
    (ho : o < 2 ^ 63)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr ge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v)
    (hacc : Mem.valid_access m c N (zOfInt o) .Writable)
    (hQ : ∀ m', Mem.store c m N (zOfInt o) v = some m' → Q.normal E0 empty_env le m')
    (hA : Exec.evalExpr ge empty_env le m A = some (.Vptr N Ptrofs.zero) := by
      exact eval_cellsArg)
    (htA : typeof A = sTy := by rfl) :
    Wp xi ge f (sk (.Sassign (.Efield A fld ty) rhs)) Q empty_env le m := by
  obtain ⟨m', hst⟩ := Mem.valid_access_store m c N _ v hacc
  wp_step; wp_step
  apply wp_assign_eval
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalLvalue, hA]
  have e1 : typeof (expr.Efield A fld ty) = ty := rfl
  simp only [htA, hl, hv]
  rw [e1, hcast]
  simp only [Exec.assignLoc, hmode, Mem.storev, hu, hst]
  exact hQ m' hst

/-- A store into a member of the union, then `rest`, accumulating `FieldsAt`. -/
theorem wp_setFieldAcc {f : function} {Q : Post} {le : temp_env} {m₀ m : mem} {rest : statement}
    {fs : List (Nat × memory_chunk × val)} {fld : ident} {A : expr} {sTy : Cfrontend.Ctypes.type}
    {ty : Cfrontend.Ctypes.type} {rhs : expr}
    {o : Nat} {c : memory_chunk} {v : val} (i : Nat)
    (hf : FieldsAt m fs) (hc : CellsOk m) (hu : Unch m₀ m (· = N)) (hk : Alloc.KeepA m₀ m)
    (hl : Exec.lvalOfField ge sTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full))
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr ge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v)
    (hlr : Val.load_result c v = v)
    (hi : i < 14) (hlo : 8 * i ≤ o) (hhi : o + size_chunk_nat c ≤ 8 * i + 8)
    (hal : (intOfZ (align_chunk c)) ∣ (o : Int)) (hd : fs.all (FieldApart o c) = true)
    (hQ : ∀ m', FieldsAt m' ((o, c, v) :: fs) → CellsOk m' → Unch m₀ m' (· = N) →
      Alloc.KeepA m₀ m' → Wp xi ge f rest Q empty_env le m')
    (hA : ∀ m, Exec.evalExpr ge empty_env le m A = some (.Vptr N Ptrofs.zero) := by
      exact fun _ => eval_cellsArg)
    (htA : typeof A = sTy := by rfl) :
    Wp xi ge f (.Ssequence (sk (.Sassign (.Efield A fld ty) rhs)) rest) Q empty_env le m := by
  wp_step
  refine wp_setField hl (by omega) hmode hv hcast (hc.access hi hlo hhi hal) ?_ (hA m) htA
  intro m' hst
  simp only [seqPost, Post.after, E0_append]
  exact hQ m' (hf.store hst hlr hd) (hc.store hst) (hu.trans (Unch.store hst rfl))
    (hk.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega)))

/-- What the seventeen stores leave in `nv_cells_arg`, the last first. -/
def cellsFields {n : Nat} (L : Loc) (st : RefineSt n) (lo w : Nat) :
    List (Nat × memory_chunk × val) :=
  [(104, .Mint64, (.Vlong (lr st.longcode))),
   (96, .Mint32, (.Vint (ir st.maxpos))),
   (92, .Mint32, (.Vint (ir st.hint))),
   (88, .Mint32, (.Vint (ir w))),
   (84, .Mint32, (.Vint (ir lo))),
   (80, .Mint32, (.Vint (ir n))),
   (76, .Mint32, (.Vint (ir L.M))),
   (72, .Mint32, (.Vint (ir L.level))),
   (64, .Mint64, (.Vptr L.bW Ptrofs.zero)),
   (56, .Mint64, (.Vptr L.bB Ptrofs.zero)),
   (48, .Mint64, (.Vptr L.bS Ptrofs.zero)),
   (40, .Mint64, (.Vptr L.ba L.aofs)),
   (32, .Mint64, (.Vptr L.bc L.cofs)),
   (24, .Mint64, (.Vptr L.bn L.nofs)),
   (16, .Mint64, (.Vptr L.bp L.pofs)),
   (8, .Mint64, (.Vptr L.bl L.lofs)),
   (0, .Mint64, (.Vptr L.bg L.gofs))]

theorem evalG {le : temp_env} {m : mem} {g : ident} {bg b : block}
    (hg : Genv.find_symbol ge.genv_genv g = some bg)
    (hp : Mem.load .Mint64 m bg (zOfInt 0) = some (.Vptr b Ptrofs.zero)) (hge : PTree.get g (empty_env : env) = none := by rfl) :
    Exec.evalExpr ge empty_env le m (.Evar g (tptr tulong)) = some (.Vptr b Ptrofs.zero) := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, hge, hg, Exec.derefLoc, Cfrontend.Ctypes.access_mode,
    Mem.loadv, Alloc.Mptr_eq, show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp]

theorem evalGi {le : temp_env} {m : mem} {g : ident} {bg b : block}
    (hg : Genv.find_symbol ge.genv_genv g = some bg)
    (hp : Mem.load .Mint64 m bg (zOfInt 0) = some (.Vptr b Ptrofs.zero)) (hge : PTree.get g (empty_env : env) = none := by rfl) :
    Exec.evalExpr ge empty_env le m (.Evar g (tptr tint)) = some (.Vptr b Ptrofs.zero) := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, hge, hg, Exec.derefLoc, Cfrontend.Ctypes.access_mode,
    Mem.loadv, Alloc.Mptr_eq, show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp]

/-- The seventeen stores of `refine_cells`'s arguments into `nv_cells_arg`. -/
theorem wp_cellsArgs {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement}
    {n : Nat} {L : Loc} {st : RefineSt n} {lo w : Nat} (ht : Tmp le L st)
    (hlo : PTree.get dense.id.wlo le = some (.Vint (ir lo)))
    (hwn : PTree.get dense.id.wn le = some (.Vint (ir w)))
    (hpS : Mem.load .Mint64 m Block.naugraphWorkset (zOfInt 0) = some (.Vptr L.bS Ptrofs.zero))
    (hpB : Mem.load .Mint64 m Block.naugraphBucket (zOfInt 0) = some (.Vptr L.bB Ptrofs.zero))
    (hpW : Mem.load .Mint64 m Block.naugraphWorkperm (zOfInt 0) = some (.Vptr L.bW Ptrofs.zero))
    (hc : CellsOk m)
    (hQ : ∀ m', FieldsAt m' (cellsFields L st lo w) → CellsOk m' → Unch m m' (· = N) →
      Alloc.KeepA m m' → Wp xi ge f rest Q empty_env le m') :
    Wp xi ge f (cellsArgs rest) Q empty_env le m := by
  have hm0 : Unch m m (· = N) := Unch.refl _ _
  have hk0 : Alloc.KeepA m m := Alloc.KeepA.refl _
  have hf0 : FieldsAt m [] := fun _ h => absurd h (List.not_mem_nil)
  refine wp_setFieldAcc 0 hf0 hc hm0 hk0 field_g rfl (by simp only [Exec.evalExpr]; exact ht.g) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m1 hf1 hc1 hu1 hk1
  refine wp_setFieldAcc 1 hf1 hc1 hu1 hk1 field_lab rfl (by simp only [Exec.evalExpr, pi]; exact ht.lab) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m2 hf2 hc2 hu2 hk2
  refine wp_setFieldAcc 2 hf2 hc2 hu2 hk2 field_ptn rfl (by simp only [Exec.evalExpr, pi]; exact ht.ptn) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m3 hf3 hc3 hu3 hk3
  refine wp_setFieldAcc 3 hf3 hc3 hu3 hk3 field_numcells rfl (by simp only [Exec.evalExpr, pi]; exact ht.numcells) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m4 hf4 hc4 hu4 hk4
  refine wp_setFieldAcc 4 hf4 hc4 hu4 hk4 field_count rfl (by simp only [Exec.evalExpr, pi]; exact ht.count) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m5 hf5 hc5 hu5 hk5
  refine wp_setFieldAcc 5 hf5 hc5 hu5 hk5 field_active rfl (by simp only [Exec.evalExpr, Set.pv]; exact ht.active) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m6 hf6 hc6 hu6 hk6
  refine wp_setFieldAcc 6 hf6 hc6 hu6 hk6 field_workset rfl (evalG find_naugraphWorkset (by rw [hu6.load _ _ _ (by decide)]; exact hpS)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m7 hf7 hc7 hu7 hk7
  refine wp_setFieldAcc 7 hf7 hc7 hu7 hk7 field_bucket rfl (evalGi find_naugraphBucket (by rw [hu7.load _ _ _ (by decide)]; exact hpB)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m8 hf8 hc8 hu8 hk8
  refine wp_setFieldAcc 8 hf8 hc8 hu8 hk8 field_workperm rfl (evalGi find_naugraphWorkperm (by rw [hu8.load _ _ _ (by decide)]; exact hpW)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m9 hf9 hc9 hu9 hk9
  refine wp_setFieldAcc 9 hf9 hc9 hu9 hk9 field_level rfl (by simp only [Exec.evalExpr, tv]; exact ht.level) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m10 hf10 hc10 hu10 hk10
  refine wp_setFieldAcc 9 hf10 hc10 hu10 hk10 field_m rfl (by simp only [Exec.evalExpr, tv]; exact ht.m) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m11 hf11 hc11 hu11 hk11
  refine wp_setFieldAcc 10 hf11 hc11 hu11 hk11 field_n rfl (by simp only [Exec.evalExpr, tv]; exact ht.n) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m12 hf12 hc12 hu12 hk12
  refine wp_setFieldAcc 10 hf12 hc12 hu12 hk12 field_wlo rfl (by simp only [Exec.evalExpr, tv]; exact hlo) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m13 hf13 hc13 hu13 hk13
  refine wp_setFieldAcc 11 hf13 hc13 hu13 hk13 field_wn rfl (by simp only [Exec.evalExpr, tv]; exact hwn) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m14 hf14 hc14 hu14 hk14
  refine wp_setFieldAcc 11 hf14 hc14 hu14 hk14 field_hint rfl (by simp only [Exec.evalExpr, tv]; exact ht.hint) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m15 hf15 hc15 hu15 hk15
  refine wp_setFieldAcc 12 hf15 hc15 hu15 hk15 field_maxpos rfl (by simp only [Exec.evalExpr, tv]; exact ht.maxpos) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m16 hf16 hc16 hu16 hk16
  refine wp_setFieldAcc 13 hf16 hc16 hu16 hk16 field_longcode rfl (by simp only [Exec.evalExpr]; exact ht.longcode) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m17 hf17 hc17 hu17 hk17
  exact hQ m17 hf17 hc17 hu17 hk17

/-- What the thirteen stores leave in `nv_triv_arg`, the last first. -/
def trivFields {n : Nat} (L : Loc) (st : RefineSt n) (split1 : Nat) :
    List (Nat × memory_chunk × val) :=
  [(80, .Mint64, (.Vlong (lr st.longcode))),
   (72, .Mint32, (.Vint (ir st.hint))),
   (68, .Mint32, (.Vint (ir split1))),
   (64, .Mint32, (.Vint (ir n))),
   (60, .Mint32, (.Vint (ir L.M))),
   (56, .Mint32, (.Vint (ir L.level))),
   (48, .Mint64, (.Vptr L.bB Ptrofs.zero)),
   (40, .Mint64, (.Vptr L.ba L.aofs)),
   (32, .Mint64, (.Vptr L.bc L.cofs)),
   (24, .Mint64, (.Vptr L.bn L.nofs)),
   (16, .Mint64, (.Vptr L.bp L.pofs)),
   (8, .Mint64, (.Vptr L.bl L.lofs)),
   (0, .Mint64, (.Vptr L.bg L.gofs))]

/-- The thirteen stores of `refine_trivial`'s arguments into `nv_triv_arg`. -/
theorem wp_trivArgs {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement}
    {n : Nat} {L : Loc} {st : RefineSt n} {split1 : Nat} (ht : Tmp le L st)
    (hs1 : PTree.get dense.id.split1 le = some (.Vint (ir split1)))
    (hpB : Mem.load .Mint64 m Block.naugraphBucket (zOfInt 0) = some (.Vptr L.bB Ptrofs.zero))
    (hc : CellsOk m)
    (hQ : ∀ m', FieldsAt m' (trivFields L st split1) → CellsOk m' → Unch m m' (· = N) →
      Alloc.KeepA m m' → Wp xi ge f rest Q empty_env le m') :
    Wp xi ge f (trivArgs rest) Q empty_env le m := by
  have hm0 : Unch m m (· = N) := Unch.refl _ _
  have hk0 : Alloc.KeepA m m := Alloc.KeepA.refl _
  have hf0 : FieldsAt m [] := fun _ h => absurd h (List.not_mem_nil)
  refine wp_setFieldAcc 0 hf0 hc hm0 hk0 fieldT_g rfl (by simp only [Exec.evalExpr]; exact ht.g) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m1 hf1 hc1 hu1 hk1
  refine wp_setFieldAcc 1 hf1 hc1 hu1 hk1 fieldT_lab rfl (by simp only [Exec.evalExpr, pi]; exact ht.lab) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m2 hf2 hc2 hu2 hk2
  refine wp_setFieldAcc 2 hf2 hc2 hu2 hk2 fieldT_ptn rfl (by simp only [Exec.evalExpr, pi]; exact ht.ptn) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m3 hf3 hc3 hu3 hk3
  refine wp_setFieldAcc 3 hf3 hc3 hu3 hk3 fieldT_numcells rfl (by simp only [Exec.evalExpr, pi]; exact ht.numcells) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m4 hf4 hc4 hu4 hk4
  refine wp_setFieldAcc 4 hf4 hc4 hu4 hk4 fieldT_count rfl (by simp only [Exec.evalExpr, pi]; exact ht.count) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m5 hf5 hc5 hu5 hk5
  refine wp_setFieldAcc 5 hf5 hc5 hu5 hk5 fieldT_active rfl (by simp only [Exec.evalExpr, Set.pv]; exact ht.active) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m6 hf6 hc6 hu6 hk6
  refine wp_setFieldAcc 6 hf6 hc6 hu6 hk6 fieldT_bucket rfl (evalGi find_naugraphBucket (by rw [hu6.load _ _ _ (by decide)]; exact hpB)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m7 hf7 hc7 hu7 hk7
  refine wp_setFieldAcc 7 hf7 hc7 hu7 hk7 fieldT_level rfl (by simp only [Exec.evalExpr, tv]; exact ht.level) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m8 hf8 hc8 hu8 hk8
  refine wp_setFieldAcc 7 hf8 hc8 hu8 hk8 fieldT_m rfl (by simp only [Exec.evalExpr, tv]; exact ht.m) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m9 hf9 hc9 hu9 hk9
  refine wp_setFieldAcc 8 hf9 hc9 hu9 hk9 fieldT_n rfl (by simp only [Exec.evalExpr, tv]; exact ht.n) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m10 hf10 hc10 hu10 hk10
  refine wp_setFieldAcc 8 hf10 hc10 hu10 hk10 fieldT_split1 rfl (by simp only [Exec.evalExpr, tv]; exact hs1) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m11 hf11 hc11 hu11 hk11
  refine wp_setFieldAcc 9 hf11 hc11 hu11 hk11 fieldT_hint rfl (by simp only [Exec.evalExpr, tv]; exact ht.hint) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m12 hf12 hc12 hu12 hk12
  refine wp_setFieldAcc 10 hf12 hc12 hu12 hk12 fieldT_longcode rfl (by simp only [Exec.evalExpr]; exact ht.longcode) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_trivArg)
  intro m13 hf13 hc13 hu13 hk13
  exact hQ m13 hf13 hc13 hu13 hk13

end NautyVerified.Proofs.Refine
