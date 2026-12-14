import NautyVerified.Proofs.Sparse.Refine.Wide
import NautyVerified.Proofs.Alloc.KeepV
import NautyVerified.Proofs.IO.ReadArith

/-!
# `refine_sg`'s stores into `nv_sg_arg`

`wp_setFieldS`: `nv_sg_arg.f = e;` stores `e`'s value at `f`'s offset in the
struct's block `Block.nvSgArg`, which `SgArgOk` makes writable.
`SgFieldsAt m fs`: each `(o, chunk, v)` of `fs` loads from the struct at offset
`o`; `wp_setFieldSAcc` adds a store to it, changing only the struct's block.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)

attribute [local instance] NautyEnv.sparse

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The type of `nv_sg_arg`. -/
abbrev sgArgTy : Cfrontend.Ctypes.type := .Tstruct id.«nv_sg» Cfrontend.Ctypes.noattr

local notation "N" => Block.nvSgArg

/-- The field `f` of `nv_sg_arg` at offset `o`. -/
def FieldOfs (fld : ident) (o : Nat) : Prop :=
  Exec.lvalOfField sge sgArgTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full)

set_option maxRecDepth 100000 in
kernel_rfl field_init : Exec.lvalOfField sge sgArgTy id.«init» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 144), .Full)

theorem eval_sgArg {le : temp_env} {m : mem} :
    Exec.evalExpr sge empty_env le m (.Evar id.«nausparse:nv_sg_arg» sgArgTy) =
      some (.Vptr N Ptrofs.zero) := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, show PTree.get id.«nausparse:nv_sg_arg»
    (empty_env : env) = none from rfl, find_nvSgArg, Exec.derefLoc, Cfrontend.Ctypes.access_mode]

/-- Each `(o, chunk, v)` of `fs` loads from `nv_sg_arg` at offset `o`. -/
def SgFieldsAt (m : mem) (fs : List (Nat × memory_chunk × val)) : Prop :=
  ∀ x ∈ fs, Mem.load x.2.1 m N (zOfInt x.1) = some x.2.2

/-- Two fields share no byte. -/
def SgApart (o : Nat) (c : memory_chunk) (x : Nat × memory_chunk × val) : Bool :=
  x.1 + size_chunk_nat x.2.1 ≤ o || o + size_chunk_nat c ≤ x.1

theorem size_chunk_eq (k : memory_chunk) : intOfZ (size_chunk k) = (size_chunk_nat k : Int) := by
  cases k <;> rfl

theorem SgFieldsAt.store {m m' : mem} {fs : List (Nat × memory_chunk × val)} {o : Nat}
    {c : memory_chunk} {v : val} (h : SgFieldsAt m fs) (hst : Mem.store c m N (zOfInt o) v = some m')
    (hlr : Val.load_result c v = v) (hd : fs.all (SgApart o c) = true) :
    SgFieldsAt m' ((o, c, v) :: fs) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · rw [Mem.load_store_same _ _ _ _ _ _ hst]; exact congrArg some hlr
  · rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inr ?_)]
    · exact h x hx
    have hx' := List.all_eq_true.1 hd x hx
    simp only [SgApart, Bool.or_eq_true, decide_eq_true_eq] at hx'
    rcases hx' with h1 | h1
    · left
      show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq]; omega
    · right
      show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq]; omega

/-- A field inside `nv_sg_arg`, aligned for its chunk, is writable. -/
theorem SgArgOk.access {m : mem} (h : SgArgOk m) {o : Nat} {c : memory_chunk}
    (hhi : o + size_chunk_nat c ≤ 480) (hal : (intOfZ (align_chunk c)) ∣ (o : Int)) :
    Mem.valid_access m c N (zOfInt o) .Writable := by
  refine ⟨fun z hz => h.1 z ⟨?_, ?_⟩, ?_⟩
  · have := hz.1
    show intOfZ _ ≤ intOfZ _
    change intOfZ _ ≤ intOfZ _ at this
    simp only [intOfZ_zOfInt] at this ⊢; omega
  · have := hz.2
    show intOfZ _ < intOfZ _
    change intOfZ _ < intOfZ _ at this
    simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq] at this ⊢
    omega
  · obtain ⟨k, hk⟩ := hal
    exact ⟨zOfInt k, by
      apply intOfZ_injective
      simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul]
      rw [hk, Int.mul_comm]⟩

/-- A store into `nv_sg_arg` keeps `nv_sg_e0`. -/
theorem SgArgOk.e0store {m m' : mem} {c : memory_chunk} {o : Z} {v : val} (h : SgArgOk m)
    (hst : Mem.store c m N o v = some m') : SgE0 m' :=
  let ⟨x, hx⟩ := h.2.2.1; ⟨x, hx.unch (Unch.store hst rfl) (by decide)⟩

/-- A store below the tail keeps `SgArgOk`. -/
theorem SgArgOk.store {m m' : mem} {c : memory_chunk} {o : Nat} {v : val} (h : SgArgOk m)
    (hst : Mem.store c m N (zOfInt o) v = some m') (hlo : o + size_chunk_nat c ≤ 148) : SgArgOk m' :=
  ⟨fun z hz => Mem.perm_store_1 _ _ _ _ _ _ hst _ _ _ _ (h.1 z hz), fun p h1 h2 => by
    obtain ⟨x, hx⟩ := h.2.1 p h1 h2
    refine ⟨x, ?_⟩
    rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inr (.inr ?_))]
    · exact hx
    · show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq]; omega,
    h.e0store hst, fun p h1 h2 => by
    rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inr (.inr ?_))]
    · exact h.2.2.2 p h1 h2
    · show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq]; omega⟩

/-! ## Plain bytes

A byte that loads as an `int` with `Mint8unsigned` is a plain byte, so `SgPlain`'s
per-byte loads are the plain bytes the footprint call reads (`loadbytes_of_load8`),
and plain bytes load as `int`s byte by byte (`load8_of_loadbytes`). -/

theorem zle_of_nat (k : Nat) : ZArith.BinInt.Z.le Z0 (ZArith.BinInt.Z.of_nat k) := by
  show intOfZ _ ≤ intOfZ _
  rw [intOfZ_of_nat]; exact Int.natCast_nonneg _

/-- Bytes that load as `int`s one at a time are plain. -/
theorem loadbytes_of_load8 {m : mem} {b : block} : ∀ (k : Nat) (o : Int),
    (∀ j < k, ∃ x, Mem.load .Mint8unsigned m b (zOfInt (o + j)) = some (.Vint x)) →
    ∃ ys : List byte, Mem.loadbytes m b (zOfInt o) (ZArith.BinInt.Z.of_nat k) = some (ys.map .Byte)
  | 0, o, _ => ⟨[], Mem.loadbytes_empty _ _ _ _ (by
      simp [ZArith.BinInt.Z.of_nat, intOfZ_zOfInt])⟩
  | k + 1, o, h => by
    obtain ⟨x, hx⟩ := h 0 (by omega)
    rw [show o + ((0 : Nat) : Int) = o by simp] at hx
    obtain ⟨bs, l1, d1⟩ := Mem.load_loadbytes _ _ _ _ _ hx
    obtain ⟨ys, l2⟩ := loadbytes_of_load8 k (o + 1) fun j hj => by
      have := h (j + 1) (by omega)
      rw [show o + ((j + 1 : Nat) : Int) = o + 1 + j by omega] at this
      exact this
    have len1 : bs.length = 1 := by rw [Mem.loadbytes_length _ _ _ _ _ l1]; rfl
    obtain ⟨y, rfl⟩ : ∃ y, bs = [.Byte y] := by
      rcases bs with _ | ⟨mv, _ | ⟨_, _⟩⟩
      · simp at len1
      · cases mv with
        | Byte y => exact ⟨y, rfl⟩
        | Undef => simp [decode_val, proj_bytes] at d1
        | Fragment _ _ _ => simp [decode_val, proj_bytes] at d1
      · simp at len1
    have hs : intOfZ (size_chunk .Mint8unsigned) = 1 := rfl
    have e1 : ZArith.BinInt.Z.add (zOfInt o) (size_chunk .Mint8unsigned) = zOfInt (o + 1) := by
      apply intOfZ_injective; simp only [intOfZ_add, intOfZ_zOfInt, hs]
    have l2' : Mem.loadbytes m b (ZArith.BinInt.Z.add (zOfInt o) (size_chunk .Mint8unsigned))
        (ZArith.BinInt.Z.of_nat k) = some (ys.map .Byte) := by rw [e1]; exact l2
    have c := Mem.loadbytes_concat _ _ _ _ _ _ _ l1 l2'
      (by show intOfZ _ ≤ intOfZ _; rw [hs]; decide) (zle_of_nat k)
    refine ⟨y :: ys, ?_⟩
    rw [show ZArith.BinInt.Z.of_nat (k + 1) =
        ZArith.BinInt.Z.add (size_chunk .Mint8unsigned) (ZArith.BinInt.Z.of_nat k) from ?_]
    · exact c
    · apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat, hs]; omega

/-- Plain bytes load as `int`s one at a time. -/
theorem load8_of_loadbytes {m : mem} {b : block} {o : Int} {k : Nat} {ys : List byte}
    (h : Mem.loadbytes m b (zOfInt o) (ZArith.BinInt.Z.of_nat k) = some (ys.map .Byte)) :
    ∀ j < k, ∃ x, Mem.load .Mint8unsigned m b (zOfInt (o + j)) = some (.Vint x) := by
  intro j hj
  have e1 : ZArith.BinInt.Z.of_nat k = ZArith.BinInt.Z.add (ZArith.BinInt.Z.of_nat j)
      (ZArith.BinInt.Z.of_nat (k - j)) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat]; omega
  rw [e1] at h
  obtain ⟨b1, b2, -, h2, e2⟩ := Mem.loadbytes_split _ _ _ _ _ _ h (zle_of_nat _) (zle_of_nat _)
  have e3 : ZArith.BinInt.Z.of_nat (k - j) = ZArith.BinInt.Z.add (ZArith.BinInt.Z.of_nat 1)
      (ZArith.BinInt.Z.of_nat (k - j - 1)) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat]; omega
  rw [e3] at h2
  obtain ⟨c1, c2, h3, -, e4⟩ := Mem.loadbytes_split _ _ _ _ _ _ h2 (zle_of_nat _) (zle_of_nat _)
  have hl := Mem.loadbytes_length _ _ _ _ _ h3
  have hz : ZArith.BinInt.Z.add (zOfInt o) (ZArith.BinInt.Z.of_nat j) = zOfInt (o + j) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat, intOfZ_zOfInt]
  have h3' : Mem.loadbytes m b (zOfInt (o + j)) (ZArith.BinInt.Z.of_nat 1) = some c1 := by
    rw [← hz]; exact h3
  rcases c1 with _ | ⟨mv, _ | ⟨_, _⟩⟩
  · simp at hl
  · have hmem : mv ∈ ys.map memval.Byte := by rw [e2, e4]; simp
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hmem
    have hs1 : size_chunk .Mint8unsigned = ZArith.BinInt.Z.of_nat 1 := by
      apply intOfZ_injective; rw [intOfZ_of_nat]; rfl
    have hal : ZArith.BinInt.Z.divide (align_chunk .Mint8unsigned) (zOfInt (o + j)) :=
      ⟨zOfInt (o + j), by
        apply intOfZ_injective; simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul]
        rw [show intOfZ (align_chunk .Mint8unsigned) = 1 from rfl, Int.one_mul]⟩
    have hld := Mem.loadbytes_load .Mint8unsigned m b (zOfInt (o + j)) [.Byte y]
      (by rw [hs1]; exact h3') hal
    rw [hld]
    simp only [decode_val, proj_bytes]
    exact ⟨_, rfl⟩
  · simp at hl

/-- Zero bytes load as `0` one at a time. -/
theorem load8z_of_loadbytes {m : mem} {b : block} {o : Int} {k : Nat}
    (h : Mem.loadbytes m b (zOfInt o) (ZArith.BinInt.Z.of_nat k) =
      some (List.replicate k (.Byte (NautyVerified.RefineCells.natByte 0)))) :
    ∀ j < k, Mem.load .Mint8unsigned m b (zOfInt (o + j)) = some (.Vint Lib.Integers.Int.zero) := by
  intro j hj
  have e1 : ZArith.BinInt.Z.of_nat k = ZArith.BinInt.Z.add (ZArith.BinInt.Z.of_nat j)
      (ZArith.BinInt.Z.of_nat (k - j)) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat]; omega
  rw [e1] at h
  obtain ⟨b1, b2, -, h2, e2⟩ := Mem.loadbytes_split _ _ _ _ _ _ h (zle_of_nat _) (zle_of_nat _)
  have e3 : ZArith.BinInt.Z.of_nat (k - j) = ZArith.BinInt.Z.add (ZArith.BinInt.Z.of_nat 1)
      (ZArith.BinInt.Z.of_nat (k - j - 1)) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat]; omega
  rw [e3] at h2
  obtain ⟨c1, c2, h3, -, e4⟩ := Mem.loadbytes_split _ _ _ _ _ _ h2 (zle_of_nat _) (zle_of_nat _)
  have hl := Mem.loadbytes_length _ _ _ _ _ h3
  have hz : ZArith.BinInt.Z.add (zOfInt o) (ZArith.BinInt.Z.of_nat j) = zOfInt (o + j) := by
    apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat, intOfZ_zOfInt]
  have h3' : Mem.loadbytes m b (zOfInt (o + j)) (ZArith.BinInt.Z.of_nat 1) = some c1 := by
    rw [← hz]; exact h3
  rcases c1 with _ | ⟨mv, _ | ⟨_, _⟩⟩
  · simp at hl
  · have hmem : mv ∈ List.replicate k (memval.Byte (NautyVerified.RefineCells.natByte 0)) := by
      rw [e2, e4]; simp
    obtain rfl := List.eq_of_mem_replicate hmem
    have hs1 : size_chunk .Mint8unsigned = ZArith.BinInt.Z.of_nat 1 := by
      apply intOfZ_injective; rw [intOfZ_of_nat]; rfl
    have hal : ZArith.BinInt.Z.divide (align_chunk .Mint8unsigned) (zOfInt (o + j)) :=
      ⟨zOfInt (o + j), by
        apply intOfZ_injective; simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul]
        rw [show intOfZ (align_chunk .Mint8unsigned) = 1 from rfl, Int.one_mul]⟩
    have hld := Mem.loadbytes_load .Mint8unsigned m b (zOfInt (o + j)) _
      (by rw [hs1]; exact h3') hal
    rw [hld]
    rfl
  · simp at hl

/-- A byte that loads as `0` is the plain byte `0`. -/
theorem byteNat_of_zero {y : byte}
    (d : decode_val .Mint8unsigned [.Byte y] = .Vint Lib.Integers.Int.zero) :
    NautyVerified.RefineCells.byteNat y = 0 := by
  have e := NautyVerified.Proofs.RefineCells.natByte_byteNat y
  have hl := NautyVerified.Proofs.RefineCells.byteNat_lt y
  rw [← e] at d
  generalize NautyVerified.RefineCells.byteNat y = k at d hl ⊢
  have h1 := NautyVerified.Proofs.RefineCells.decode_int_le (l := [k]) (by simpa using hl)
  simp only [decode_val, proj_bytes, List.map] at d h1
  rw [h1] at d
  have hle : (NautyVerified.RefineCells.le [k] : Int) = (k : Int) := by
    simp [NautyVerified.RefineCells.le]
  rw [hle] at d
  have d' : Lib.Integers.Int.zero_ext (zOfInt 8) (ir (k : Int)) = Lib.Integers.Int.zero :=
    val.Vint.inj d
  rw [NautyVerified.Proofs.IO.Rd.zext8_ir hl] at d'
  have := congrArg (fun x => (bv32 x).toNat) d'
  rw [toNat_ir (by omega) (by omega)] at this
  have z : (bv32 Lib.Integers.Int.zero).toNat = 0 := by decide
  omega

/-- Bytes that load as `0` one at a time are plain zero bytes. -/
theorem loadbytes_of_load8z {m : mem} {b : block} : ∀ (k : Nat) (o : Int),
    (∀ j < k, Mem.load .Mint8unsigned m b (zOfInt (o + j)) = some (.Vint Lib.Integers.Int.zero)) →
    ∃ ys : List byte, Mem.loadbytes m b (zOfInt o) (ZArith.BinInt.Z.of_nat k) = some (ys.map .Byte) ∧
      ys.map NautyVerified.RefineCells.byteNat = List.replicate k 0
  | 0, o, _ => ⟨[], Mem.loadbytes_empty _ _ _ _ (by
      simp [ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]), rfl⟩
  | k + 1, o, h => by
    have hx := h 0 (by omega)
    rw [show o + ((0 : Nat) : Int) = o by simp] at hx
    obtain ⟨bs, l1, d1⟩ := Mem.load_loadbytes _ _ _ _ _ hx
    obtain ⟨ys, l2, z2⟩ := loadbytes_of_load8z k (o + 1) fun j hj => by
      have := h (j + 1) (by omega)
      rw [show o + ((j + 1 : Nat) : Int) = o + 1 + j by omega] at this
      exact this
    have len1 : bs.length = 1 := by rw [Mem.loadbytes_length _ _ _ _ _ l1]; rfl
    obtain ⟨y, rfl⟩ : ∃ y, bs = [.Byte y] := by
      rcases bs with _ | ⟨mv, _ | ⟨_, _⟩⟩
      · simp at len1
      · cases mv with
        | Byte y => exact ⟨y, rfl⟩
        | Undef => simp [decode_val, proj_bytes] at d1
        | Fragment _ _ _ => simp [decode_val, proj_bytes] at d1
      · simp at len1
    have hs : intOfZ (size_chunk .Mint8unsigned) = 1 := rfl
    have e1 : ZArith.BinInt.Z.add (zOfInt o) (size_chunk .Mint8unsigned) = zOfInt (o + 1) := by
      apply intOfZ_injective; simp only [intOfZ_add, intOfZ_zOfInt, hs]
    have l2' : Mem.loadbytes m b (ZArith.BinInt.Z.add (zOfInt o) (size_chunk .Mint8unsigned))
        (ZArith.BinInt.Z.of_nat k) = some (ys.map .Byte) := by rw [e1]; exact l2
    have c := Mem.loadbytes_concat _ _ _ _ _ _ _ l1 l2'
      (by show intOfZ _ ≤ intOfZ _; rw [hs]; decide) (zle_of_nat k)
    refine ⟨y :: ys, ?_, ?_⟩
    · rw [show ZArith.BinInt.Z.of_nat (k + 1) =
          ZArith.BinInt.Z.add (size_chunk .Mint8unsigned) (ZArith.BinInt.Z.of_nat k) from ?_]
      · exact c
      · apply intOfZ_injective; simp only [intOfZ_add, intOfZ_of_nat, hs]; omega
    · rw [List.map_cons, z2, byteNat_of_zero d1.symm, List.replicate_succ]

/-- A `Mint32` store of an `int` below `bm` keeps `SgArgOk`. -/
theorem SgArgOk.store32 {m m' : mem} {o : Nat} {x : Lib.Integers.int} (h : SgArgOk m)
    (hst : Mem.store .Mint32 m N (zOfInt o) (.Vint x) = some m') (hhi : o + 4 ≤ 480) : SgArgOk m' := by
  refine ⟨fun z hz => Mem.perm_store_1 _ _ _ _ _ _ hst _ _ _ _ (h.1 z hz), fun p h1 h2 => ?_,
    h.e0store hst, fun p h1 h2 => ?_⟩
  rotate_left
  · rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inr (.inr ?_))]
    · exact h.2.2.2 p h1 h2
    · show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq]
      show (o : Int) + 4 ≤ p; omega
  by_cases hin : o ≤ p ∧ p < o + 4
  · have hb : Mem.loadbytes m' N (zOfInt (o : Int)) (ZArith.BinInt.Z.of_nat 4) =
        some ((encode_int 4 (Lib.Integers.Int.unsigned x)).map .Byte) :=
      Mem.loadbytes_store_same _ _ _ _ _ _ hst
    have := load8_of_loadbytes hb (p - o) (by omega)
    rw [show (o : Int) + ((p - o : Nat) : Int) = (p : Int) by omega] at this
    exact this
  · obtain ⟨y, hy⟩ := h.2.1 p h1 h2
    refine ⟨y, ?_⟩
    rw [Mem.load_store_other _ _ _ _ _ _ hst _ _ _ (.inr ?_)]
    · exact hy
    rcases Nat.lt_or_ge p o with hp | hp
    · left
      show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq]
      show (p : Int) + 1 ≤ o; omega
    · right
      show intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ _
      simp only [intOfZ_add, intOfZ_zOfInt, size_chunk_eq]
      show (o : Int) + 4 ≤ p; omega

/-- `nv_sg_arg.f = rhs;` for a field at offset `o` with chunk `c`. -/
theorem wp_setFieldS {Q : Post} {le : temp_env} {m : mem} {fld : ident}
    {ty : Cfrontend.Ctypes.type} {rhs : expr} {o : Nat} {c : memory_chunk} {v : val}
    (hl : FieldOfs fld o) (ho : o < 2 ^ 63)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr sge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v)
    (hacc : Mem.valid_access m c N (zOfInt o) .Writable)
    (hQ : ∀ m', Mem.store c m N (zOfInt o) v = some m' → Q.normal E0 empty_env le m') :
    Wp xi sge sparse.fn.refine_sg
      (sk (.Sassign (.Efield (.Evar id.«nausparse:nv_sg_arg» sgArgTy) fld ty) rhs)) Q empty_env le m := by
  obtain ⟨m', hst⟩ := Mem.valid_access_store m c N _ v hacc
  wp_step; wp_step
  apply wp_assign_eval
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalLvalue, eval_sgArg]
  have e1 : typeof (expr.Efield (.Evar id.«nausparse:nv_sg_arg» sgArgTy) fld ty) = ty := rfl
  simp only [show typeof (.Evar id.«nausparse:nv_sg_arg» sgArgTy) = sgArgTy from rfl,
    show Exec.lvalOfField sge sgArgTy fld (.Vptr N Ptrofs.zero) = _ from hl, hv]
  rw [e1, hcast]
  simp only [Exec.assignLoc, hmode, Mem.storev, hu, hst]
  exact hQ m' hst

/-- A store into `nv_sg_arg`, then `rest`, accumulating `SgFieldsAt`. -/
theorem wp_setFieldSAcc {Q : Post} {le : temp_env} {m₀ m : mem} {rest : statement}
    {fs : List (Nat × memory_chunk × val)} {fld : ident} {ty : Cfrontend.Ctypes.type} {rhs : expr}
    {o : Nat} {c : memory_chunk} {v : val}
    (hf : SgFieldsAt m fs) (hc : SgArgOk m) (hu : Unch m₀ m (· = N)) (hk : Alloc.KeepA m₀ m)
    (hvd : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m z)
    (hl : FieldOfs fld o)
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr sge empty_env le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v)
    (hlr : Val.load_result c v = v)
    (hhi : o + size_chunk_nat c ≤ 148)
    (hal : (intOfZ (align_chunk c)) ∣ (o : Int)) (hd : fs.all (SgApart o c) = true)
    (hQ : ∀ m', SgFieldsAt m' ((o, c, v) :: fs) → SgArgOk m' → Unch m₀ m' (· = N) →
      Alloc.KeepA m₀ m' → (∀ z, Mem.valid_block m₀ z → Mem.valid_block m' z) →
      Wp xi sge sparse.fn.refine_sg rest Q empty_env le m') :
    Wp xi sge sparse.fn.refine_sg
      (.Ssequence (sk (.Sassign (.Efield (.Evar id.«nausparse:nv_sg_arg» sgArgTy) fld ty) rhs)) rest)
      Q empty_env le m := by
  wp_step
  refine wp_setFieldS hl (by omega) hmode hv hcast (hc.access (by omega) hal) ?_
  intro m' hst
  simp only [seqPost, Post.after, E0_append]
  exact hQ m' (hf.store hst hlr hd) (hc.store hst hhi) (hu.trans (Unch.store hst rfl))
    (hk.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega)))
    (fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ (hvd z h))

/-- A change of `nv_sg_arg` alone is a `WFrame`. -/
theorem WFrame.ofSgArg {n : Nat} {L : Loc} {m m' : mem} (hok : Ok n L) (hu : Unch m m' (· = N))
    (hv : ∀ z, Mem.valid_block m z → Mem.valid_block m' z) : WFrame L m m' :=
  ⟨hu.mono fun z hz => .inl (.inr (hz ▸ by decide)),
    fun z hz => Alloc.Keep.unch hu (hok.sgw z (by
      simp only [Loc.cblocks, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [Loc.wblocks])), hv⟩

/-- A store into `nv_sg_arg` is a `WFrame`. -/
theorem WFrame.sgStore {n : Nat} {L : Loc} {m m' : mem} {c : memory_chunk} {o : Z} {v : val}
    (hok : Ok n L) (hst : Mem.store c m N o v = some m') : WFrame L m m' :=
  WFrame.ofSgArg hok (Unch.store hst rfl) fun z h => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ h

end NautyVerified.Proofs.Sparse.Refine
