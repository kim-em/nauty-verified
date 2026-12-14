import NautyVerified.Proofs.Sparse.RefineSg.C.Base
import NautyVerified.Spec.Cycle

/-!
# The regions' bytes on entry and exit, and `CELLSTART`'s bounds

The sparse model's byte readers (`sAt`, `uAt`, `wordAt`, `arr`, `words`) against
`RefineCells`' (`intAt`, `wordAt`, `ints`, `words`), whose entry and exit lemmas
`pre_entry` reuses; the `short` arrays `vm1`, `vm2` (2-byte elements, sign-extended);
the struct's written tail; and `starts_cst`: with `lab` a permutation of `[0, n)`,
`CELLSTART` leaves every `cst[i]`, `i < n`, in `[0, n]`.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Hybrid.Footprint
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (toMem base_nonneg base)

/-! ## The two models' byte readers -/

theorem le_eq : ∀ l, Sparse.RefineSg.le l = RefineCells.le l
  | [] => rfl
  | b :: r => by simp only [Sparse.RefineSg.le, RefineCells.le, le_eq r]

theorem byteNat_eq : Sparse.RefineSg.byteNat = RefineCells.byteNat := rfl

theorem natByte_eq : Sparse.RefineSg.natByte = RefineCells.natByte := rfl

theorem sAt4_eq (bs : List Nat) : Sparse.RefineSg.sAt 4 bs = RefineCells.intAt bs := by
  funext i
  simp only [Sparse.RefineSg.sAt, Sparse.RefineSg.uAt, RefineCells.intAt, le_eq]

theorem wordAt_eq (bs : List Nat) : Sparse.RefineSg.wordAt bs = RefineCells.wordAt bs := by
  funext k
  simp only [Sparse.RefineSg.wordAt, Sparse.RefineSg.uAt, RefineCells.wordAt, le_eq]

theorem arr4_eq (f : Nat → Int) (n : Nat) : Sparse.RefineSg.arr 4 f n = RefineCells.ints f n := rfl

theorem words_eq (f : Nat → BitVec 64) (n : Nat) : Sparse.RefineSg.words f n = RefineCells.words f n := rfl

theorem sBytes4_eq (v : Int) : Sparse.RefineSg.sBytes 4 v = RefineCells.intBytes v := rfl

theorem leBytes_eq : Sparse.RefineSg.leBytes = RefineCells.leBytes := rfl

theorem uAt_lt {bs : List Nat} (hb : ∀ x ∈ bs, x < 256) (w i : Nat) :
    Sparse.RefineSg.uAt w bs i < 2 ^ (8 * w) := by
  unfold Sparse.RefineSg.uAt
  rw [le_eq]
  have h1 := RefineCells.le_lt ((bs.drop (w * i)).take w)
    (fun x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
  have h2 : ((bs.drop (w * i)).take w).length ≤ w := List.length_take_le _ _
  have h3 : (256 : Nat) ^ ((bs.drop (w * i)).take w).length ≤ 256 ^ w := Nat.pow_le_pow_right (by decide) h2
  rw [Nat.pow_mul]
  exact Nat.lt_of_lt_of_le h1 h3

theorem sAt4_inInt {bs : List Nat} (hb : ∀ x ∈ bs, x < 256) (i : Nat) :
    InInt (Sparse.RefineSg.sAt 4 bs i) := by
  rw [sAt4_eq]; exact RefineCells.intAt_inInt hb i

theorem sAt2_range {bs : List Nat} (hb : ∀ x ∈ bs, x < 256) (i : Nat) :
    -32768 ≤ Sparse.RefineSg.sAt 2 bs i ∧ Sparse.RefineSg.sAt 2 bs i ≤ 32767 := by
  have := uAt_lt hb 2 i
  unfold Sparse.RefineSg.sAt
  dsimp only
  generalize Sparse.RefineSg.uAt 2 bs i = u at this
  simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub] at this ⊢
  split <;> omega

/-! ## `short`s -/

theorem sext16 {u : Nat} (hu : u < 65536) :
    Lib.Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 16) (ir u) =
      ir (if u < 32768 then (u : Int) else (u : Int) - 65536) := by
  have h := CompCert4Lean.Lib.Integers.Int.sign_ext_shr_shl_proof (zOfInt 16) (ir u)
    ⟨show (0 : _root_.Int) < intOfZ (zOfInt 16) by decide,
     show intOfZ (zOfInt 16) ≤ 32 by decide⟩
  simp only at h
  rw [show ZArith.BinInt.Z.of_nat 16 = zOfInt 16 from rfl, h]
  change Lib.Integers.Int.shr (Lib.Integers.Int.shl (ir u) (ir 16)) (ir 16) = _
  have hs : Lib.Integers.Int.shl (ir u) (ir 16) =
      ir ((if u < 32768 then (u : Int) else (u : Int) - 65536) * 65536) := by
    apply bv32_inj.1
    rw [bv32_shl, toNat_ir (by omega) (by omega), bv32_ir, bv32_ir]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, Nat.shiftLeft_eq,
      show Int.toNat 16 = 16 from rfl, Nat.reducePow]
    split <;> omega
  rw [hs]
  have := ir_shr (a := (if u < 32768 then (u : Int) else (u : Int) - 65536) * 65536) 16
    (by split <;> constructor <;> omega) (by decide)
  exact this.trans (by congr 1; split <;> omega)

theorem load16_of_bytes {m : mem} {b : block} {o : Z} {l : List Nat} (hb : ∀ x ∈ l, x < 256)
    (hl : l.length = 2) (h : Mem.loadbytes m b o (size_chunk .Mint16signed) = some (toMem l))
    (ha : ZArith.BinInt.Z.divide (align_chunk .Mint16signed) o) :
    Mem.load .Mint16signed m b o = some (.Vint (ir (if RefineCells.le l < 32768 then
      (RefineCells.le l : Int) else (RefineCells.le l : Int) - 65536))) := by
  rw [Mem.loadbytes_load _ _ _ _ _ h ha]
  simp only [decode_val, RefineCells.proj_bytes_toMem]
  rw [RefineCells.decode_int_le hb]
  have := RefineCells.le_lt l hb
  rw [hl] at this
  rw [← sext16 (by simpa using this)]

theorem bytes_of_load16 {m : mem} {b : block} {o : Z} {x : Int}
    (h : Mem.load .Mint16signed m b o = some (.Vint (ir x))) :
    Mem.loadbytes m b o (size_chunk .Mint16signed) = some (toMem (Sparse.RefineSg.sBytes 2 x)) := by
  obtain ⟨bytes, hl, hv⟩ := Mem.load_loadbytes _ _ _ _ _ h
  have hlen := Mem.loadbytes_length _ _ _ _ _ hl
  rw [hl]
  unfold decode_val at hv
  split at hv
  · rename_i bl hp
    have he := RefineCells.proj_bytes_some hp
    subst he
    simp only [List.length_map] at hlen
    have h2 : bl.length = 2 := hlen
    simp only [val.Vint.injEq] at hv
    change ir x = Lib.Integers.Int.sign_ext (ZArith.BinInt.Z.of_nat 16)
      (Lib.Integers.Int.repr (decode_int bl)) at hv
    have hlt := RefineCells.le_lt (bl.map RefineCells.byteNat) (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact RefineCells.byteNat_lt y)
    rw [List.length_map, h2] at hlt
    have hd : Lib.Integers.Int.repr (decode_int bl) = ir (RefineCells.le (bl.map RefineCells.byteNat)) := by
      congr 1
      apply intOfZ_injective
      rw [intOfZ_zOfInt]
      show intOfZ (int_of_bytes (rev_if_be bl)) = _
      rw [show rev_if_be bl = bl from rfl, RefineCells.intOfZ_int_of_bytes]
    rw [hd, sext16 (by simpa using hlt)] at hv
    generalize hu : RefineCells.le (bl.map RefineCells.byteNat) = u at hv hlt
    have hxu := congrArg BitVec.toNat (congrArg bv32 hv)
    rw [bv32_ir, bv32_ir, BitVec.toNat_ofInt, BitVec.toNat_ofInt] at hxu
    congr 1
    rw [← RefineCells.toMem_map_byteNat]
    congr 1
    have hb := RefineCells.leBytes_le (bl.map RefineCells.byteNat) (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact RefineCells.byteNat_lt y)
    rw [List.length_map, h2, hu] at hb
    rw [← hb]
    show _ = RefineCells.leBytes 2 ((x % 2 ^ (8 * 2)).toNat)
    congr 1
    simp only [Nat.reduceMul, Nat.reducePow] at hxu ⊢
    split at hxu <;> omega
  · cases hv

theorem arr2_succ (f : Nat → Int) (n : Nat) :
    Sparse.RefineSg.arr 2 f (n + 1) = Sparse.RefineSg.arr 2 f n ++ Sparse.RefineSg.sBytes 2 (f n) := by
  simp [Sparse.RefineSg.arr, List.range_succ, List.flatMap_append]

/-- A `short` array's bytes are the model's `arr 2`. -/
theorem bytes_of_shorts {m : mem} {b : block} {bse : Int} {f : Nat → Int} {n : Nat}
    (h : ArrayAt m .Mint16signed b bse (RefineCells.I32 f) n) :
    Mem.loadbytes m b (zOfInt bse) (zOfInt (2 * n : Nat)) = some (toMem (Sparse.RefineSg.arr 2 f n)) := by
  suffices ∀ k ≤ n, Mem.loadbytes m b (zOfInt bse) (zOfInt (2 * k : Nat)) =
      some (toMem (Sparse.RefineSg.arr 2 f k)) from this n (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact Mem.loadbytes_empty _ _ _ _ (by simp [intOfZ_zOfInt])
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := bytes_of_load16 (h.load k (by omega))
    rw [arr2_succ, RefineCells.toMem_append, show 2 * (k + 1) = 2 * k + 2 by omega]
    refine RefineCells.loadbytes_join h1 ?_
    have : zOfInt (bse + ((2 * k : Nat) : Int)) = elemOfs .Mint16signed bse k := by
      simp only [elemOfs, csize]; congr 1
    rw [this]
    exact h2

theorem cont_short {m : mem} {b : block} {o : ptrofs} {f : Nat → Int} {n : Nat}
    (h : ArrayAt m .Mint16signed b (base o) (RefineCells.I32 f) n) :
    Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (2 * n)) =
      some (((Sparse.RefineSg.arr 2 f n).map Sparse.RefineSg.natByte).map .Byte) := by
  have := bytes_of_shorts h
  rw [show zOfInt (base o) = Ptrofs.unsigned o from zOfInt_intOfZ _, ← RefineCells.zofNat,
    RefineCells.toMem_eq] at this
  exact this

theorem arr16_entry {m : mem} {b : block} {o : ptrofs} {n : Nat} {bs : List memval} {xs : List byte}
    (hlb : Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (2 * n)) = some bs)
    (hrb : readBytes false bs = some xs) (hal : (2 : Int) ∣ base o) (hfit : base o + (2 * n : Nat) < 2 ^ 64)
    (hperm : Mem.range_perm m b (Ptrofs.unsigned o)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (2 * n))) Cur Writable) :
    ArrayAt m .Mint16signed b (base o) (RefineCells.I32 (Sparse.RefineSg.sAt 2 (xs.map Sparse.RefineSg.byteNat))) n := by
  have hbs := RefineCells.mapM_byteOf_some hrb
  subst hbs
  have hl' : Mem.loadbytes m b (zOfInt (base o)) (zOfInt (2 * n : Nat)) = some (xs.map .Byte) := by
    rw [show zOfInt (base o) = Ptrofs.unsigned o from zOfInt_intOfZ _, ← RefineCells.zofNat]; exact hlb
  have c2 : csize .Mint16signed = 2 := rfl
  refine ⟨base_nonneg o, by rw [c2]; push_cast at hfit; omega, fun i hi => ?_, fun i hi => ?_⟩
  · have hs := RefineCells.loadbytes_sub hl' (s := 2 * i) (k := 2) (by omega)
    rw [← RefineCells.toMem_map_byteNat, RefineCells.toMem_drop_take] at hs
    have hlt : ∀ x ∈ ((xs.map RefineCells.byteNat).drop (2 * i)).take 2, x < 256 := fun x hx =>
      RefineCells.bytes_lt_of xs x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hlen : (((xs.map RefineCells.byteNat).drop (2 * i)).take 2).length = 2 := by
      have hl0 : (xs.map memval.Byte).length = ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat (2 * n)) :=
        Mem.loadbytes_length _ _ _ _ _ hlb
      have e : ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat (2 * n)) = 2 * n := by
        simp [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]; omega
      rw [e, List.length_map] at hl0
      simp; omega
    have hs' : Mem.loadbytes m b (elemOfs .Mint16signed (base o) i) (size_chunk .Mint16signed) =
        some (toMem (((xs.map RefineCells.byteNat).drop (2 * i)).take 2)) := by
      simp only [elemOfs, c2]
      rw [show zOfInt (base o + 2 * (i : Int)) = zOfInt (base o + ((2 * i : Nat) : Int)) by push_cast; rfl]
      exact hs
    rw [load16_of_bytes hlt hlen hs' (RefineCells.zdivide_of (by
      rw [intOfZ_zOfInt]; show (2 : Int) ∣ _; rw [c2]; exact Int.dvd_add hal (Int.dvd_mul_right 2 _)))]
    simp only [RefineCells.I32, Sparse.RefineSg.sAt, Sparse.RefineSg.uAt, le_eq, byteNat_eq]
    rfl
  · have hr := hperm
    rw [show Ptrofs.unsigned o = zOfInt (base o) from (zOfInt_intOfZ _).symm] at hr
    refine RefineCells.va_of_range hr (by rw [intOfZ_zOfInt, c2]; omega) (by rw [intOfZ_zOfInt, c2]; omega) ?_
    show (2 : Int) ∣ _
    rw [c2]
    exact Int.dvd_add hal (Int.dvd_mul_right 2 _)

/-! ## Read-only `int` arrays -/

theorem roi_entry {m : mem} {b : block} {o : ptrofs} {n : Nat} {bs : List memval} {xs : List byte}
    (hlb : Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (4 * n)) = some bs)
    (hrb : readBytes false bs = some xs) (hal : (4 : Int) ∣ base o) (hfit : base o + (4 * n : Nat) < 2 ^ 64) :
    ROI m b (base o) (Sparse.RefineSg.sAt 4 (xs.map Sparse.RefineSg.byteNat)) n := by
  have hbs := RefineCells.mapM_byteOf_some hrb
  subst hbs
  have hl' : Mem.loadbytes m b (zOfInt (base o)) (zOfInt (4 * n : Nat)) = some (xs.map .Byte) := by
    rw [show zOfInt (base o) = Ptrofs.unsigned o from zOfInt_intOfZ _, ← RefineCells.zofNat]; exact hlb
  refine ⟨base_nonneg o, by push_cast at hfit; omega, fun i hi => ?_⟩
  have := RefineCells.int_loads hl' hal i hi
  rw [sAt4_eq, byteNat_eq]
  exact this


/-! ## The entry lemmas in the sparse model's terms -/

theorem arr32_entry' {m : mem} {b : block} {o : ptrofs} {n : Nat} {bs : List memval} {xs : List byte}
    (hlb : Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (4 * n)) = some bs)
    (hrb : readBytes false bs = some xs) (hal : (4 : Int) ∣ base o) (hfit : base o + (4 * n : Nat) < 2 ^ 64)
    (hperm : Mem.range_perm m b (Ptrofs.unsigned o)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (4 * n))) Cur Writable) :
    ArrayAt m .Mint32 b (base o) (RefineCells.I32 (Sparse.RefineSg.sAt 4 (xs.map Sparse.RefineSg.byteNat))) n := by
  rw [sAt4_eq, byteNat_eq]; exact RefineCells.arr32_entry hlb hrb hal hfit hperm

theorem ro_entry' {m : mem} {b : block} {o : ptrofs} {K : Nat} {bs : List memval} {xs : List byte}
    (hlb : Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (8 * K)) = some bs)
    (hrb : readBytes true bs = some xs) (hal : (8 : Int) ∣ base o) (hfit : base o + (8 * K : Nat) < 2 ^ 64) :
    RefineCells.RO m b (base o) (Sparse.RefineSg.wordAt (xs.map Sparse.RefineSg.byteNat)) K := by
  rw [wordAt_eq, byteNat_eq]; exact RefineCells.ro_entry hlb hrb hal hfit

theorem act_entry' {m : mem} {b : block} {o : ptrofs} {M : Nat} {bs : List memval} {xs ys : List byte}
    (hlb : Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (8 * M)) = some bs)
    (hrb : readBytes true bs = some xs)
    (hys : Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (8 * M)) = some (ys.map .Byte))
    (hal : (8 : Int) ∣ base o) (hfit : base o + (8 * M : Nat) < 2 ^ 64)
    (hperm : Mem.range_perm m b (Ptrofs.unsigned o)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (8 * M))) Cur Writable) :
    ArrayAt m .Mint64 b (base o) (RefineCells.W64 (Sparse.RefineSg.wordAt (xs.map Sparse.RefineSg.byteNat))) M ∧
    ∀ k < M, Mem.loadbytes m b (elemOfs .Mint64 (base o) k) (zOfInt 8) =
      some (toMem (RefineCells.leBytes 8 (Sparse.RefineSg.wordAt (xs.map Sparse.RefineSg.byteNat) k).toNat)) := by
  rw [wordAt_eq, byteNat_eq]; exact RefineCells.act_entry hlb hrb hys hal hfit hperm

theorem v_lt {xs : List byte} (k : Nat) :
    Sparse.RefineSg.uAt 8 (xs.map Sparse.RefineSg.byteNat) k < 2 ^ 64 := by
  have := uAt_lt (RefineCells.bytes_lt_of xs) 8 k
  rw [byteNat_eq]
  simpa using this

theorem init_flag (i : Lib.Integers.int) :
    decide (intOfZ (Lib.Integers.Int.signed i) ≠ 0) = !(Lib.Integers.Int.eq i Lib.Integers.Int.zero) := by
  rw [bv32_eq, intOfZ_Int_signed, bv32_zero]
  by_cases h : bv32 i = 0
  · simp [h]
  · have : (bv32 i).toInt ≠ 0 := fun h' => h (BitVec.eq_of_toInt_eq (by simpa using h'))
    simp [this]
    exact h

theorem length_arr2 (f : Nat → Int) (n : Nat) : (Sparse.RefineSg.arr 2 f n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [arr2_succ, List.length_append, ih]
    simp [Sparse.RefineSg.sBytes, Sparse.RefineSg.leBytes]; omega

/-! ## The struct's written tail -/

theorem tail_entry {m : mem} {b : block} {bs : List memval} {xs : List byte}
    (hlb : Mem.loadbytes m b (Ptrofs.unsigned (RefineCells.fofs 148)) (ZArith.BinInt.Z.of_nat (12 + 4 * 80 + 8 * 64)) = some bs)
    (hrb : readBytes false bs = some xs)
    (hperm : Mem.range_perm m b (Ptrofs.unsigned (RefineCells.fofs 148))
      (ZArith.BinInt.Z.add (Ptrofs.unsigned (RefineCells.fofs 148)) (ZArith.BinInt.Z.of_nat (12 + 4 * 80 + 8 * 64))) Cur Writable) :
    ArrayAt m .Mint32 b 160 (RefineCells.I32 fun i => Sparse.RefineSg.sAt 4 (xs.map Sparse.RefineSg.byteNat) (i + 3)) 80 ∧
    (∀ i < 3, Mem.loadv .Mint32 m (.Vptr b (RefineCells.fofs (148 + 4 * i))) =
      some (.Vint (ir (Sparse.RefineSg.sAt 4 (xs.map Sparse.RefineSg.byteNat) i)))) ∧
    ∀ o ∈ [148, 152, 156], Mem.valid_access m .Mint32 b (zOfInt o) .Writable := by
  have hbs := RefineCells.mapM_byteOf_some hrb
  subst hbs
  have hu : Ptrofs.unsigned (RefineCells.fofs 148) = zOfInt 148 := RefineCells.fofs_unsigned (by decide)
  rw [hu] at hlb hperm
  have hl' : Mem.loadbytes m b (zOfInt 148) (zOfInt (4 * 211 : Nat)) = some (xs.map .Byte) := by
    rw [← RefineCells.zofNat]; exact hlb
  have hi := RefineCells.int_loads hl' (by decide)
  have c4 : csize .Mint32 = 4 := rfl
  have hva : ∀ o : Int, 148 ≤ o → o + 4 ≤ 480 → (4 : Int) ∣ o →
      Mem.valid_access m .Mint32 b (zOfInt o) .Writable := fun o h1 h2 h3 =>
    RefineCells.va_of_range hperm (by rw [intOfZ_zOfInt]; omega)
      (by rw [intOfZ_zOfInt, c4]; omega) h3
  refine ⟨⟨by decide, by rw [c4]; decide, fun i hi' => ?_, fun i hi' => ?_⟩, fun i hi' => ?_, ?_⟩
  · simp only [elemOfs, c4, RefineCells.I32]
    rw [sAt4_eq, byteNat_eq, show (160 : Int) + 4 * (i : Int) = 148 + 4 * ((i + 3 : Nat) : Int) by push_cast; omega]
    exact hi (i + 3) (by omega)
  · simp only [elemOfs, c4]
    exact hva _ (by omega) (by omega) ⟨40 + i, by omega⟩
  · show Mem.load _ _ _ (Ptrofs.unsigned (RefineCells.fofs (148 + 4 * i))) = _
    rw [RefineCells.fofs_unsigned (by omega), sAt4_eq, byteNat_eq]
    have := hi i (by omega)
    rw [show ((148 + 4 * i : Nat) : Int) = 148 + 4 * (i : Int) by push_cast; rfl]
    exact this
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact hva _ (by decide) (by decide) (by decide)
    · exact hva _ (by decide) (by decide) (by decide)
    · exact hva _ (by decide) (by decide) (by decide)

/-- `bm`'s entry bytes: the tail region's bytes beyond `stk`. -/
theorem bm_entry {m : mem} {b : block} {bs : List memval} {xs : List byte}
    (hlb : Mem.loadbytes m b (Ptrofs.unsigned (RefineCells.fofs 148)) (ZArith.BinInt.Z.of_nat (12 + 4 * 80 + 8 * 64)) = some bs)
    (hrb : readBytes false bs = some xs) :
    Mem.loadbytes m b (zOfInt 480) (zOfInt 512) =
      some (toMem ((xs.map Sparse.RefineSg.byteNat).drop 332)) := by
  have hbs := RefineCells.mapM_byteOf_some hrb
  subst hbs
  rw [RefineCells.fofs_unsigned (by decide), RefineCells.zofNat] at hlb
  have hlen : xs.length = 844 := by
    have := Mem.loadbytes_length _ _ _ _ _ hlb
    rw [List.length_map] at this
    rw [this]; rfl
  have := RefineCells.loadbytes_sub (o := 148) hlb (s := 332) (k := 512) (by decide)
  rw [show ((148 : Int) + ((332 : Nat) : Int)) = 480 by decide,
    show ((512 : Nat) : Int) = (512 : Int) by rfl] at this
  rw [this, ← List.map_drop, ← List.map_drop, byteNat_eq, RefineCells.toMem_map_byteNat,
    List.take_of_length_le (by rw [List.length_map, List.length_drop, hlen]; decide)]

theorem tail_cont {m : mem} {b : block} {nc mv1 mv2 : Int} {stk : Nat → Int} {rest : List Nat}
    (hhm : Mem.loadbytes m b (zOfInt 148) (zOfInt 12) =
      some (toMem (Sparse.RefineSg.sBytes 4 nc ++ Sparse.RefineSg.sBytes 4 mv1 ++ Sparse.RefineSg.sBytes 4 mv2)))
    (hs : ArrayAt m .Mint32 b 160 (RefineCells.I32 stk) 80)
    (hbm : Mem.loadbytes m b (zOfInt 480) (zOfInt 512) = some (toMem rest)) :
    Mem.loadbytes m b (Ptrofs.unsigned (RefineCells.fofs 148)) (ZArith.BinInt.Z.of_nat (12 + 4 * 80 + 8 * 64)) =
      some (((Sparse.RefineSg.sBytes 4 nc ++ Sparse.RefineSg.sBytes 4 mv1 ++ Sparse.RefineSg.sBytes 4 mv2 ++
        Sparse.RefineSg.arr 4 stk 80 ++ rest).map Sparse.RefineSg.natByte).map .Byte) := by
  have h2 := RefineCells.bytes_of_ints hs
  rw [show (160 : Int) = 148 + ((12 : Nat) : Int) by decide] at h2
  have h3 := RefineCells.loadbytes_join (k := 12) hhm h2
  rw [show (480 : Int) = 148 + ((12 + 4 * 80 : Nat) : Int) by decide,
    show (512 : Int) = ((512 : Nat) : Int) by rfl] at hbm
  have h4 := RefineCells.loadbytes_join h3 hbm
  rw [RefineCells.fofs_unsigned (by decide), RefineCells.zofNat, natByte_eq, ← RefineCells.toMem_eq,
    RefineCells.toMem_append, RefineCells.toMem_append, arr4_eq]
  exact h4

/-! ## Lab is onto -/

theorem inj_surj {n : Nat} {f : Nat → Nat} (hsm : ∀ i < n, f i < n)
    (hi : ∀ i < n, ∀ j < n, f i = f j → i = j) : ∀ v < n, ∃ i < n, f i = v := by
  intro v hv
  refine Classical.byContradiction fun hne => ?_
  have hne' : ∀ i < n, f i ≠ v := fun i hi he => hne ⟨i, hi, he⟩
  let g := fun k => if f k < v then f k else f k - 1
  obtain ⟨a, b, hab, hb, he⟩ := Spec.pigeon (n - 1) g fun k hk => by
    have h1 := hsm k (by omega)
    have h3 := hne' k (by omega)
    simp only [g]; split <;> omega
  have ha1 := hne' a (by omega)
  have hb1 := hne' b (by omega)
  have : f a = f b := by simp only [g] at he; split at he <;> split at he <;> omega
  have := hi a (by omega) b (by omega) this
  omega

/-! ## `CELLSTART` -/

section
variable {P : Par} {lab ptn : Nat → Int}

theorem startRun_vals (s : Int) : ∀ (k i : Nat) (cst : Nat → Int) (v : Nat),
    (Sparse.RefineSg.startRun P lab ptn s k i cst).2 v = cst v ∨
      (Sparse.RefineSg.startRun P lab ptn s k i cst).2 v = s
  | 0, _, _, _ => .inl rfl
  | k + 1, i, cst, v => by
    simp only [Sparse.RefineSg.startRun]
    have hu : Sparse.RefineSg.upd cst (lab i).toNat s v = cst v ∨
        Sparse.RefineSg.upd cst (lab i).toNat s v = s := by
      simp only [Sparse.RefineSg.upd]; split
      · exact .inr rfl
      · exact .inl rfl
    split
    · rcases startRun_vals s k (i + 1) _ v with h | h
      · rw [h]; exact hu
      · exact .inr h
    · exact hu

theorem startRun_cover (s : Int) : ∀ (k i : Nat) (cst : Nat → Int), 0 < k →
    i < (Sparse.RefineSg.startRun P lab ptn s k i cst).1 ∧
      (Sparse.RefineSg.startRun P lab ptn s k i cst).1 ≤ i + k ∧
      ∀ j, i ≤ j → j < (Sparse.RefineSg.startRun P lab ptn s k i cst).1 →
        (Sparse.RefineSg.startRun P lab ptn s k i cst).2 (lab j).toNat = s
  | 0, _, _, h => absurd h (by omega)
  | k + 1, i, cst, _ => by
    simp only [Sparse.RefineSg.startRun]
    have hu : Sparse.RefineSg.upd cst (lab i).toNat s (lab i).toNat = s := by
      simp [Sparse.RefineSg.upd]
    split
    · cases k with
      | zero =>
        simp only [Sparse.RefineSg.startRun]
        exact ⟨by omega, by omega, fun j h1 h2 => by obtain rfl : j = i := by omega
                                                     exact hu⟩
      | succ k =>
        obtain ⟨h1, h2, h3⟩ := startRun_cover s (k + 1) (i + 1) (Sparse.RefineSg.upd cst (lab i).toNat s) (by omega)
        refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
        by_cases hji : j = i
        · subst hji
          rcases startRun_vals (P := P) (lab := lab) (ptn := ptn) s (k + 1) (j + 1)
            (Sparse.RefineSg.upd cst (lab j).toNat s) (lab j).toNat with h | h
          · rw [h]; exact hu
          · exact h
        · exact h3 j (by omega) hj2
    · exact ⟨by omega, by omega, fun j h1 h2 => by obtain rfl : j = i := by omega
                                                   exact hu⟩

theorem starts_vals : ∀ (k i : Nat) (cst : Nat → Int) (v : Nat),
    Sparse.RefineSg.starts P lab ptn k i cst v = cst v ∨
      (0 ≤ Sparse.RefineSg.starts P lab ptn k i cst v ∧ Sparse.RefineSg.starts P lab ptn k i cst v ≤ P.n)
  | 0, _, _, _ => .inl rfl
  | k + 1, i, cst, v => by
    simp only [Sparse.RefineSg.starts]
    split
    · rename_i hi
      split
      · rcases starts_vals k (i + 1) (Sparse.RefineSg.upd cst (lab i).toNat P.n) v with h | h
        · rw [h]; simp only [Sparse.RefineSg.upd]; split
          · exact .inr ⟨by omega, by omega⟩
          · exact .inl rfl
        · exact .inr h
      · skip
        rcases starts_vals k (Sparse.RefineSg.startRun P lab ptn i (P.n - i) i cst).1
          (Sparse.RefineSg.startRun P lab ptn i (P.n - i) i cst).2 v with h | h
        · rw [h]
          rcases startRun_vals (P := P) (lab := lab) (ptn := ptn) (i : Int) (P.n - i) i cst v with h' | h'
          · exact .inl h'
          · rw [h']; exact .inr ⟨by omega, by omega⟩
        · exact .inr h
    · exact .inl rfl

theorem starts_cover : ∀ (k i : Nat) (cst : Nat → Int), P.n - i ≤ k → ∀ j, i ≤ j → j < P.n →
    0 ≤ Sparse.RefineSg.starts P lab ptn k i cst (lab j).toNat ∧
      Sparse.RefineSg.starts P lab ptn k i cst (lab j).toNat ≤ P.n
  | 0, i, _, hk, j, h1, h2 => absurd h2 (by omega)
  | k + 1, i, cst, hk, j, h1, h2 => by
    simp only [Sparse.RefineSg.starts]
    split
    · rename_i hi
      split
      · by_cases hji : j = i
        · subst hji
          rcases starts_vals (P := P) (lab := lab) (ptn := ptn) k (j + 1)
            (Sparse.RefineSg.upd cst (lab j).toNat P.n) (lab j).toNat with h | h
          · rw [h]; simp [Sparse.RefineSg.upd]
          · exact h
        · exact starts_cover k (i + 1) _ (by omega) j (by omega) h2
      · skip
        obtain ⟨c1, c2, c3⟩ := startRun_cover (P := P) (lab := lab) (ptn := ptn) (i : Int) (P.n - i) i cst
          (by omega)
        by_cases hj : j < (Sparse.RefineSg.startRun P lab ptn i (P.n - i) i cst).1
        · rcases starts_vals (P := P) (lab := lab) (ptn := ptn) k
            (Sparse.RefineSg.startRun P lab ptn i (P.n - i) i cst).1
            (Sparse.RefineSg.startRun P lab ptn i (P.n - i) i cst).2 (lab j).toNat with h | h
          · rw [h, c3 j h1 hj]; exact ⟨by omega, by omega⟩
          · exact h
        · exact starts_cover k _ _ (by omega) j (by omega) h2
    · omega

/-- With `lab` a permutation of `[0, n)`, `CELLSTART` bounds every `cst[i]`, `i < n`; it
keeps `int`s. -/
theorem starts_cst {cst : Nat → Int} (hn : P.n < 2147483648) (hlab : ∀ i < P.n, 0 ≤ lab i ∧ lab i < P.n)
    (hinj : ∀ i < P.n, ∀ j < P.n, lab i = lab j → i = j) (hc : ∀ i, InInt (cst i)) :
    (∀ i < P.n, 0 ≤ Sparse.RefineSg.starts P lab ptn P.n 0 cst i ∧
      Sparse.RefineSg.starts P lab ptn P.n 0 cst i ≤ P.n) ∧
    ∀ i, InInt (Sparse.RefineSg.starts P lab ptn P.n 0 cst i) := by
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · obtain ⟨j, hj, hji⟩ := inj_surj (f := fun j => (lab j).toNat) (n := P.n)
      (fun j hj => by have := hlab j hj; omega)
      (fun a ha b hb he => hinj a ha b hb (by have := hlab a ha; have := hlab b hb; omega)) i hi
    rw [← hji]
    exact starts_cover P.n 0 cst (by omega) j (by omega) hj
  · rcases starts_vals (P := P) (lab := lab) (ptn := ptn) P.n 0 cst i with h | h
    · rw [h]; exact hc i
    · constructor <;> omega

end

end NautyVerified.Proofs.RefineSg
