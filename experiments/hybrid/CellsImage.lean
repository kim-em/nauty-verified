import CellsMem
import NautyVerified.Proofs.RefineCells.Spec
import NautyVerified.Word.Machine

/-!
# Native images of a footprint call's memory

The CompCert half of the bridge for `refine_cells`. A placement maps CompCert
blocks into the flat address space (`Abi.Placement.data`, here `place`). The
statements below use the bodies of `Abi.MemoryIn`, `Abi.BytesIn`,
`Abi.PointersIn`, `Abi.Separated` and `Abi.SlotApart` (unfolded, so that this
file does not import the hybrid pipeline).

* `region_holds`: the bytes `readAll` returns are the native bytes at the
  regions' placed addresses.
* `field_int`: an `int` field loads natively as its unsigned value.
* `native_apart`, `native_slot`: disjoint accessible locations have disjoint
  native images, apart from the return-address slot.
* `written_images`: after the native run writes the new contents of the regions
  and nothing else, the native memory realizes the result memory of
  `writeAll`.
-/

namespace NautyVerified.Hybrid.CellsImage

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Lib.Maps CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Hybrid.Footprint NautyVerified.Hybrid.CellsAsm

variable (place : block → BitVec 64)

/-- `Abi.byteAddress`. -/
def addr (b : block) (o : Z) : BitVec 64 := place b + BitVec.ofInt 64 (intOfZ o)

/-- `Abi.MemoryIn` (through `BlockImage`). -/
def WordsOk (m : mem) (flat : DataMem) : Prop :=
  ∀ b (ofs : ptrofs) (w : int64), Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (.Vlong w) →
    _root_.Mem.loadInt flat (place b + bvp ofs) 8 = some ((bv64 w).toNat : _root_.Int)

/-- `Abi.BytesIn`. -/
def BytesOk (m : mem) (flat : DataMem) : Prop :=
  ∀ b ofs (x : byte), Mem.perm m b ofs .Cur .Readable →
    ZMap.get ofs (PMap.get b m.mem_contents) = .Byte x →
    _root_.Mem.loadInt flat (addr place b ofs) 1 = some (intOfZ (Byte.unsigned x))

/-- `Abi.PointersIn`. -/
def PtrsOk (m : mem) (flat : DataMem) : Prop :=
  ∀ b (ofs : ptrofs) b' (o' : ptrofs),
    Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some (.Vptr b' o') →
    _root_.Mem.loadInt flat (place b + bvp ofs) 8 = some ((place b' + bvp o').toNat : _root_.Int)

/-- `Abi.Separated`. -/
def Sep (m : mem) : Prop :=
  ∀ b₁ o₁ b₂ o₂, (b₁, o₁) ≠ (b₂, o₂) →
    Mem.perm m b₁ o₁ .Cur .Nonempty → Mem.perm m b₂ o₂ .Cur .Nonempty →
    addr place b₁ o₁ ≠ addr place b₂ o₂

/-- `Abi.SlotApart`. -/
def SlotOk (m : mem) (sp : BitVec 64) : Prop :=
  ∀ b o, Mem.perm m b o .Cur .Nonempty → 8 ≤ (addr place b o - sp).toNat

/-- A CompCert byte as a native byte. -/
def u8 (x : byte) : UInt8 := UInt8.ofNat (RefineCells.byteNat x)

/-- The native start address of a location. -/
def base (l : Loc) : BitVec 64 := place l.b + bvp l.ofs

/-- A location holding the bytes `xs`, as a native region. -/
def nativeRegion (l : Loc) (xs : List byte) : CellsAsm.Region :=
  (base place l, l.len, fun j => u8 (xs.getD j (Byte.repr .Z0)))

/-- The locations with their contents, as native regions. -/
def nativeRegions (ls : List Loc) (xss : List (List byte)) : List CellsAsm.Region :=
  (ls.zip xss).map fun (l, xs) => nativeRegion place l xs

/-- Every location's bytes are accessible. -/
def Accessible (m : mem) (ls : List Loc) : Prop :=
  ∀ l ∈ ls, ∀ j < l.len, Mem.perm m l.b (zOfInt (intOfZ (Ptrofs.unsigned l.ofs) + j)) .Cur .Nonempty

/-! ## Helpers -/

private theorem addr_shift (b : block) (ofs : ptrofs) (j : Nat) :
    addr place b (zOfInt (intOfZ (Ptrofs.unsigned ofs) + j)) = place b + bvp ofs + BitVec.ofNat 64 j := by
  simp only [addr, intOfZ_zOfInt, intOfZ_Ptrofs_unsigned]
  rw [show ((bvp ofs).toNat : _root_.Int) + (j : _root_.Int) = (((bvp ofs).toNat + j : Nat) : _root_.Int) by push_cast; rfl,
    BitVec.ofInt_natCast, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]

private theorem u8_toNat (x : byte) : (u8 x).toNat = (toBV x).toNat := by
  have h : (toBV x).toNat < 256 := (toBV x).isLt
  simp only [u8, NautyVerified.RefineCells.byteNat, Byte.unsigned, intOfZ_unsigned, Int.toNat_natCast]
  rw [UInt8.toNat_ofNat']
  omega

private theorem intOfZ_byte (x : byte) : intOfZ (Byte.unsigned x) = ((u8 x).toNat : _root_.Int) := by
  rw [u8_toNat]; exact intOfZ_unsigned x

private theorem ofBytes_bytes : ∀ bs : List byte, Int.ofBytes (bs.map u8) = intOfZ (int_of_bytes bs)
  | [] => rfl
  | x :: bs => by
    simp only [List.map_cons, Int.ofBytes, List.foldr_cons] at *
    rw [show List.foldr (fun b acc => acc * 256 + (b.toNat : _root_.Int)) 0 (bs.map u8) = Int.ofBytes (bs.map u8) from rfl,
      ofBytes_bytes bs]
    show _ = intOfZ (ZArith.BinInt.Z.add (WordCore.unsigned x)
      (ZArith.BinInt.Z.mul (int_of_bytes bs) (ZArith.BinInt.Z.of_nat 256)))
    rw [intOfZ_add, intOfZ_mul, intOfZ_of_nat, show WordCore.unsigned x = Byte.unsigned x from rfl, intOfZ_byte]
    omega

private theorem ofBytes_range : ∀ l : List UInt8, 0 ≤ Int.ofBytes l ∧ Int.ofBytes l < 256 ^ l.length
  | [] => by simp [Int.ofBytes]
  | x :: l => by
    have ih := ofBytes_range l
    have hx := x.toNat_lt
    simp only [Int.ofBytes, List.foldr_cons, List.length_cons] at *
    change 0 ≤ Int.ofBytes l ∧ Int.ofBytes l < _ at ih
    change 0 ≤ Int.ofBytes l * 256 + _ ∧ Int.ofBytes l * 256 + _ < _
    rw [Int.pow_succ]
    constructor <;> omega

private theorem loadInt_one {flat : DataMem} {a : BitVec 64} {v : _root_.Int} :
    _root_.Mem.loadInt flat a 1 = some v ↔ ∃ y : UInt8, flat[a]? = some y ∧ v = y.toNat := by
  unfold _root_.Mem.loadInt _root_.Mem.loadBytes
  simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero]
  rw [show flat.get? a = flat[a]? from rfl]
  cases flat[a]? <;> simp [Int.ofBytes, eq_comm]

private theorem byte_at {m : mem} {flat : DataMem} (bytes : BytesOk place m flat) {b z} {x : byte}
    (perm : Mem.perm m b z .Cur .Readable) (get : ZMap.get z (PMap.get b m.mem_contents) = .Byte x) :
    flat[addr place b z]? = some (u8 x) := by
  obtain ⟨y, hy, e⟩ := loadInt_one.mp (bytes b z x perm get)
  rw [hy, intOfZ_byte] at *
  have : (u8 x).toNat = y.toNat := by exact_mod_cast e
  rw [UInt8.toNat_inj.mp this]

/-- Native bytes of a list of CompCert bytes. -/
private theorem native_bytes {flat : DataMem} {a : BitVec 64} {bs : List byte}
    (h : ∀ j (hj : j < bs.length), flat[a + BitVec.ofNat 64 j]? = some (u8 bs[j])) :
    _root_.Mem.loadInt flat a bs.length = some (intOfZ (int_of_bytes bs)) := by
  rw [loadInt_of_bytes flat a bs.length (fun j => u8 (bs.getD j (Byte.repr .Z0))) (fun j hj => by
    rw [h j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl), ← ofBytes_bytes]
  congr 2
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [List.getElem?_eq_getElem (show j < bs.length by simpa using h2)]

/-- A successful load reads its bytes from readable locations. -/
private theorem load_bytes {m : mem} {chunk : memory_chunk} {b : block} {o : Z} {v : val}
    (load : Mem.load chunk m b o = some v) :
    ∃ vl : List memval, vl.length = size_chunk_nat chunk ∧ v = decode_val chunk vl ∧
      ∀ j (hj : j < vl.length), Mem.perm m b (zOfInt (intOfZ o + j)) .Cur .Readable ∧
        ZMap.get (zOfInt (intOfZ o + j)) (PMap.get b m.mem_contents) = vl[j] := by
  obtain ⟨vl, lb, rfl⟩ := Mem.load_loadbytes _ _ _ _ _ load
  rw [size_chunk_conv] at lb
  have len := Mem.loadbytes_length _ _ _ _ _ lb
  have len' : vl.length = size_chunk_nat chunk := by
    rw [len]; simp [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
  refine ⟨vl, len', rfl, fun j hj => ⟨?_, ?_⟩⟩
  · apply Mem.loadbytes_range_perm _ _ _ _ _ lb
    simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.lt, ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat,
      intOfZ_zOfInt, Int.ofNat_eq_natCast]
    omega
  · rw [get_of_loadbytes lb j (by omega), List.getElem?_eq_getElem hj]; rfl

private theorem proj_bytes_some : ∀ {vl : List memval} {bs : List byte}, proj_bytes vl = some bs → vl = bs.map .Byte
  | [], bs, h => by simp [proj_bytes] at h; simp [← h]
  | .Byte x :: vl, bs, h => by
    simp only [proj_bytes] at h
    split at h
    · cases h
    · rename_i bl e
      cases h
      simp [proj_bytes_some e]
  | .Undef :: vl, _, h => by simp [proj_bytes] at h
  | .Fragment _ _ _ :: vl, _, h => by simp [proj_bytes] at h

private theorem decode_some {chunk : memory_chunk} {vl : List memval} {bs : List byte} (h : proj_bytes vl = some bs) :
    decode_val chunk vl = decode_val chunk (bs.map .Byte) := by rw [proj_bytes_some h]

private theorem rev_if_be_id (l : List byte) : rev_if_be l = l := by
  simp [rev_if_be, show CompCert4Lean.X86_64.Archi.big_endian = false from rfl]

private theorem bytes_value {bs : List byte} {w : Nat} (hw : 8 * bs.length ≤ w) :
    ((BitVec.ofInt w (intOfZ (int_of_bytes bs))).toNat : _root_.Int) = intOfZ (int_of_bytes bs) := by
  have r := ofBytes_range (bs.map u8)
  rw [ofBytes_bytes, List.length_map] at r
  have e : (256 : _root_.Int) ^ bs.length = ((2 ^ (8 * bs.length) : Nat) : _root_.Int) := by
    rw [Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl, Int.natCast_pow]; rfl
  have le : ((2 ^ (8 * bs.length) : Nat) : _root_.Int) ≤ ((2 ^ w : Nat) : _root_.Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hw)
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt r.1 (by omega), Int.toNat_of_nonneg r.1]

private theorem mapM_byteOf : ∀ {bs : List memval} {xs : List byte}, bs.mapM byteOf = some xs → bs = xs.map .Byte
  | [], xs, h => by simp at h; simp [← h]
  | .Byte x :: bs, xs, h => by
    simp only [List.mapM_cons, byteOf] at h
    cases e : bs.mapM byteOf with
    | none => simp [e] at h
    | some ys => simp [e] at h; subst h; simp [mapM_byteOf e]
  | .Undef :: bs, _, h => by simp [List.mapM_cons, byteOf] at h
  | .Fragment _ _ _ :: bs, _, h => by simp [List.mapM_cons, byteOf] at h

private theorem readAll_get {m : mem} : ∀ {ls : List Loc} {ins : List (List byte)}, readAll m ls = some ins →
    ins.length = ls.length ∧ ∀ k (hk : k < ls.length) (hk' : k < ins.length), ls[k].len ≠ 0 ∧ Aligned ls[k] ∧
      ∃ bs, Mem.loadbytes m ls[k].b (Ptrofs.unsigned ls[k].ofs) (ZArith.BinInt.Z.of_nat ls[k].len) = some bs ∧
        readBytes ls[k].wide bs = some ins[k]
  | [], ins, e => by simp [readAll] at e; subst e; simp
  | l :: ls, ins, e => by
    simp only [readAll] at e
    split at e
    · cases e
    rename_i nz
    split at e
    · cases e
    rename_i al
    split at e
    · cases e
    rename_i bs load
    split at e
    · rename_i xs rest hxs hrest
      cases e
      obtain ⟨len, get⟩ := readAll_get hrest
      refine ⟨by simp [len], fun k hk hk' => ?_⟩
      cases k with
      | zero => exact ⟨nz, Decidable.of_not_not al, bs, load, hxs⟩
      | succ k => simpa using get k (by simpa using hk) (by simpa using hk')
    · cases e

private theorem longBytes_length (w : int64) : (longBytes w).length = 8 :=
  encode_int_length_proof_api 8 _

private theorem readWord_some {vs : List memval} {x : List byte} (h : readWord vs = some x) :
    vs.length = 8 ∧ ∃ w, decode_val .Mint64 vs = .Vlong w ∧ x = longBytes w := by
  unfold readWord at h
  split at h
  · cases h
  rename_i len
  refine ⟨by simpa using len, ?_⟩
  split at h
  · rename_i w e
    refine ⟨w, e, ?_⟩
    have : (encode_val .Mint64 (.Vlong w)) = (longBytes w).map .Byte := rfl
    rw [this, mapM_byteOf_bytes] at h
    exact (Option.some.inj h).symm
  · cases h

private theorem readWords_get : ∀ {k : Nat} {bs : List memval} {xs : List byte}, readWords k bs = some xs →
    bs.length = 8 * k ∧ xs.length = 8 * k ∧ ∀ q < k, ∃ w,
      decode_val .Mint64 ((bs.drop (8 * q)).take 8) = .Vlong w ∧
        ∀ r < 8, xs[8 * q + r]? = (longBytes w)[r]?
  | 0, [], xs, e => by simp [readWords] at e; subst e; simp
  | 0, _ :: _, _, e => by simp [readWords] at e
  | k + 1, bs, xs, e => by
    simp only [readWords] at e
    split at e
    · rename_i x rest hx hr
      cases e
      obtain ⟨l8, w, dec, rfl⟩ := readWord_some hx
      obtain ⟨lb, lr, get⟩ := readWords_get hr
      simp only [List.length_take, List.length_drop] at l8 lb
      refine ⟨by omega, by simp [longBytes_length, lr]; omega, fun q hq => ?_⟩
      cases q with
      | zero => exact ⟨w, by simpa using dec, fun r hr => by simp [List.getElem?_append_left (by rw [longBytes_length]; omega : r < (longBytes w).length)]⟩
      | succ q =>
        obtain ⟨w', d', g'⟩ := get q (by omega)
        refine ⟨w', by rw [List.drop_drop] at d'; rwa [show 8 * (q + 1) = 8 + 8 * q by omega], fun r hr => ?_⟩
        rw [List.getElem?_append_right (by rw [longBytes_length]; omega), longBytes_length,
          show 8 * (q + 1) + r - 8 = 8 * q + r by omega]
        exact g' r hr
    · cases e

private theorem readBytes_length {wide : Bool} {bs : List memval} {xs : List byte}
    (h : readBytes wide bs = some xs) : xs.length = bs.length := by
  unfold readBytes at h
  split at h
  · obtain ⟨l1, l2, -⟩ := readWords_get h; omega
  · simp [mapM_byteOf h]

private theorem eq_add_sub (a b : BitVec 64) : a = b + BitVec.ofNat 64 (a - b).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

private theorem holds_of_regions {flat : DataMem} : ∀ rs : List CellsAsm.Region,
    (∀ r ∈ rs, ∀ j < r.2.1, flat[r.1 + BitVec.ofNat 64 j]? = some (r.2.2 j)) →
    Holds flat (view rs (flat[·]?))
  | [], _, a => rfl
  | (b, L, f) :: rs, h, a => by
    simp only [CellsAsm.view]
    split
    · rename_i hin
      have := h _ List.mem_cons_self _ hin
      rwa [← eq_add_sub] at this
    · exact holds_of_regions rs (fun r hr => h r (List.mem_cons_of_mem _ hr)) a

private theorem mem_nativeRegions {ls : List Loc} {xss : List (List byte)} {r : CellsAsm.Region}
    (hr : r ∈ nativeRegions place ls xss) :
    ∃ k, ∃ (hk : k < ls.length) (hk' : k < xss.length), r = nativeRegion place ls[k] xss[k] := by
  obtain ⟨⟨l, xs⟩, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_zip] at e
  simp only [Prod.mk.injEq] at e
  simp only [List.length_zip] at hk
  exact ⟨k, by omega, by omega, by rw [e.1, e.2]⟩

private theorem region_byte {m : mem} {flat : DataMem} (bytes : BytesOk place m flat) {l : Loc} {xs : List byte}
    (lb : Mem.loadbytes m l.b (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len) = some (xs.map .Byte))
    {j : Nat} (hj : j < l.len) (hx : j < xs.length) :
    flat[base place l + BitVec.ofNat 64 j]? = some (u8 xs[j]) := by
  rw [base, ← addr_shift]
  apply byte_at place bytes
  · apply Mem.loadbytes_range_perm _ _ _ _ _ lb
    simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.lt, ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat,
      intOfZ_zOfInt, Int.ofNat_eq_natCast]
    omega
  · rw [get_of_loadbytes lb j hj]; simp [hx]

private theorem inside_addr {l : Loc} {a : BitVec 64} (h : Inside (base place l) l.len a) :
    ∃ j < l.len, a = addr place l.b (zOfInt (intOfZ (Ptrofs.unsigned l.ofs) + j)) :=
  ⟨(a - base place l).toNat, h, by rw [addr_shift]; exact eq_add_sub _ _⟩

private theorem mapM_id_get {α : Type} : ∀ {xs : List (Option α)} {l : List α}, xs.mapM id = some l →
    l.length = xs.length ∧ ∀ r : Nat, xs[r]? = l[r]?.map some
  | [], l, h => by simp at h; subst h; simp
  | x :: xs, l, h => by
    cases x with
    | none => simp [List.mapM_cons] at h
    | some a =>
      cases e : xs.mapM id with
      | none => simp [List.mapM_cons, e] at h
      | some l' =>
        simp [List.mapM_cons, e] at h
        subst h
        obtain ⟨len, get⟩ := mapM_id_get e
        refine ⟨by simp [len], fun r => ?_⟩
        cases r with
        | zero => rfl
        | succ r => simpa using get r

private theorem loadInt_get {flat : DataMem} {a : BitVec 64} {n : Nat} {v : _root_.Int}
    (h : _root_.Mem.loadInt flat a n = some v) :
    ∃ l : List UInt8, l.length = n ∧ (∀ r < n, flat[a + BitVec.ofNat 64 r]? = l[r]?) ∧
      Int.ofBytes l = v := by
  unfold _root_.Mem.loadInt _root_.Mem.loadBytes at h
  cases e : ((List.range n).map fun i => flat.get? (a + BitVec.ofNat 64 i)).mapM id with
  | none => rw [e] at h; cases h
  | some l =>
    rw [e] at h
    obtain ⟨len, get⟩ := mapM_id_get e
    simp only [List.length_map, List.length_range] at len
    refine ⟨l, len, fun r hr => ?_, Option.some.inj h⟩
    have := get r
    rw [List.getElem?_map, List.getElem?_range hr, List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [List.getElem?_eq_getElem (by omega), ← this]
    rfl

private theorem ofBytes_inj : ∀ {l l' : List UInt8}, l.length = l'.length → Int.ofBytes l = Int.ofBytes l' → l = l'
  | [], [], _, _ => rfl
  | x :: l, y :: l', hl, h => by
    simp only [Int.ofBytes, List.foldr_cons] at h
    change Int.ofBytes l * 256 + _ = Int.ofBytes l' * 256 + _ at h
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have e1 : x.toNat = y.toNat := by omega
    have e2 : Int.ofBytes l = Int.ofBytes l' := by omega
    rw [UInt8.toNat_inj.mp e1, ofBytes_inj (by simpa using hl) e2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

private theorem longBytes_value (w : int64) : intOfZ (int_of_bytes (longBytes w)) = ((bv64 w).toNat : _root_.Int) := by
  have de := decode_encode_val_general (.Vlong w) .Mint64 .Mint64
  have enc : (encode_val .Mint64 (.Vlong w)) = (longBytes w).map .Byte := rfl
  rw [enc] at de
  have pb : proj_bytes ((longBytes w).map .Byte) = some (longBytes w) := by
    clear de enc
    generalize longBytes w = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [proj_bytes, ih]
  simp only [decode_encode_val, decode_val, pb, val.Vlong.injEq] at de
  have : bv64 w = bv64 (CompCert4Lean.Lib.Integers.Int64.repr (decode_int (longBytes w))) :=
    (congrArg bv64 de).symm
  rw [this, bv64_repr, decode_int, rev_if_be_id, bytes_value (by rw [longBytes_length]; decide)]

private theorem ptrofs_unsigned_repr {z : Z} (h0 : 0 ≤ intOfZ z) (h1 : intOfZ z < 2 ^ 64) :
    Ptrofs.unsigned (Ptrofs.repr z) = z := by
  apply intOfZ_injective
  rw [intOfZ_Ptrofs_unsigned, bvp_repr, BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
    Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

/-- A word of a wide region: its native bytes are those of the `long` it loads as. -/
private theorem wide_byte {m : mem} {flat : DataMem} (words : WordsOk place m flat) {l : Loc} {bs : List memval}
    (lb : Mem.loadbytes m l.b (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len) = some bs)
    (al : intOfZ (Ptrofs.unsigned l.ofs) % 8 = 0) (fit : intOfZ (Ptrofs.unsigned l.ofs) + l.len ≤ 2 ^ 64)
    {q : Nat} (hq : 8 * q + 8 ≤ l.len) {w : int64}
    (dec : decode_val .Mint64 ((bs.drop (8 * q)).take 8) = .Vlong w) {r : Nat} (hr : r < 8) :
    flat[base place l + BitVec.ofNat 64 (8 * q + r)]? = some (u8 ((longBytes w)[r]'(by rw [longBytes_length]; exact hr))) := by
  have blen : bs.length = l.len := by
    have := Mem.loadbytes_length _ _ _ _ _ lb
    simpa [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt] using this
  have u0 : 0 ≤ intOfZ (Ptrofs.unsigned l.ofs) := by rw [intOfZ_Ptrofs_unsigned]; omega
  let o := zOfInt (intOfZ (Ptrofs.unsigned l.ofs) + (8 * q : Nat))
  have valid : Mem.valid_access m .Mint64 l.b o .Readable := by
    refine ⟨fun z hz => ?_, ⟨zOfInt ((intOfZ (Ptrofs.unsigned l.ofs) + (8 * q : Nat)) / 8), ?_⟩⟩
    · apply Mem.loadbytes_range_perm _ _ _ _ _ lb
      have hz1 : intOfZ o ≤ intOfZ z := hz.1
      have hz2 := hz.2
      change intOfZ z < intOfZ (ZArith.BinInt.Z.add o (size_chunk .Mint64)) at hz2
      rw [intOfZ_add, show intOfZ (size_chunk .Mint64) = 8 from rfl] at hz2
      simp only [o, intOfZ_zOfInt] at hz1 hz2
      simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.lt, ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat,
        intOfZ_zOfInt, Int.ofNat_eq_natCast]
      omega
    · apply intOfZ_injective
      simp only [o, intOfZ_zOfInt, ZArith.BinInt.Z.mul]
      show _ = 8 * _
      omega
  obtain ⟨v0, lv⟩ := Mem.valid_access_load m .Mint64 l.b o valid
  obtain ⟨vl, len1, dec1, at1⟩ := load_bytes lv
  have ev : vl = (bs.drop (8 * q)).take 8 := by
    apply List.ext_getElem (by rw [len1, List.length_take, List.length_drop, blen,
      show size_chunk_nat .Mint64 = 8 from rfl]; omega)
    intro t h1 h2
    have g := get_of_loadbytes lb (8 * q + t) (by rw [len1] at h1; exact (show 8 * q + t < l.len by have : t < 8 := h1; omega))
    rw [← (at1 t h1).2]
    simp only [o, intOfZ_zOfInt] at g ⊢
    rw [show intOfZ (Ptrofs.unsigned l.ofs) + ((8 * q : Nat) : _root_.Int) + (t : _root_.Int) =
      intOfZ (Ptrofs.unsigned l.ofs) + ((8 * q + t : Nat) : _root_.Int) by push_cast; omega, g]
    simp [List.getElem?_eq_getElem (show 8 * q + t < bs.length by simp at h2; omega)]
  rw [ev, dec] at dec1
  subst dec1
  have uo : Ptrofs.unsigned (Ptrofs.repr o) = o :=
    ptrofs_unsigned_repr (by simp only [o, intOfZ_zOfInt]; omega) (by simp only [o, intOfZ_zOfInt]; omega)
  have native := words l.b (Ptrofs.repr o) w (by rw [uo]; exact lv)
  have ad : place l.b + bvp (Ptrofs.repr o) = base place l + BitVec.ofNat 64 (8 * q) := by
    rw [bvp_repr, base, ← addr_shift]; rfl
  rw [ad] at native
  obtain ⟨l8, l8len, at8, v8⟩ := loadInt_get native
  have e8 : l8 = (longBytes w).map u8 := by
    apply ofBytes_inj (by simp [l8len, longBytes_length])
    rw [v8, ofBytes_bytes, longBytes_value]
  have := at8 r hr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [this]
  subst e8
  simp [List.getElem?_eq_getElem (show r < (longBytes w).length by rw [longBytes_length]; exact hr)]

/-! ## Entry -/

/-- `readAll` succeeds with region lengths and accessible bytes. -/
theorem readAll_shape {m : mem} {ls : List Loc} {ins : List (List byte)}
    (read : readAll m ls = some ins) :
    ins.length = ls.length ∧ (∀ k (hk : k < ls.length) (hk' : k < ins.length), ins[k].length = ls[k].len) ∧
      (∀ l ∈ ls, 0 < l.len) ∧
      ∀ l ∈ ls, ∀ j < l.len, Mem.perm m l.b (zOfInt (intOfZ (Ptrofs.unsigned l.ofs) + j)) .Cur .Readable := by
  obtain ⟨len, get⟩ := readAll_get read
  refine ⟨len, fun k hk hk' => ?_, fun l hl => Nat.pos_of_ne_zero (readAll_nonzero read l hl), ?_⟩
  · obtain ⟨-, -, bs, lb, rb⟩ := get k hk hk'
    have := Mem.loadbytes_length _ _ _ _ _ lb
    rw [readBytes_length rb, this]
    simp [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
  · intro l hl j hj
    apply (readAll_held read l hl).2 <;> simp only [intOfZ_zOfInt] <;> omega


/-- The bytes `readAll` returns are at the placed addresses of the regions: plain
bytes through `BytesOk`, the words of a wide region through `WordsOk`. The lengths
are assumed below `2 ^ 63`, and a wide region below offset `2 ^ 64`. -/
theorem region_holds {m : mem} {flat : DataMem} {ls : List Loc} {ins : List (List byte)}
    (bytes : BytesOk place m flat) (words : WordsOk place m flat) (read : readAll m ls = some ins)
    (small : ∀ l ∈ ls, l.len < 2 ^ 63)
    (wideFits : ∀ l ∈ ls, l.wide = true → intOfZ (Ptrofs.unsigned l.ofs) + l.len ≤ 2 ^ 64) :
    Holds flat (view (nativeRegions place ls ins) (flat[·]?)) := by
  obtain ⟨len, get⟩ := readAll_get read
  apply holds_of_regions
  intro r hr j hj
  obtain ⟨k, hk, hk', rfl⟩ := mem_nativeRegions place hr
  obtain ⟨-, al, bs, lb, rb⟩ := get k hk hk'
  have blen : bs.length = ls[k].len := by
    have := Mem.loadbytes_length _ _ _ _ _ lb
    simpa [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt] using this
  have hj' : j < ls[k].len := hj
  have hx : j < ins[k].length := by rw [readBytes_length rb, blen]; exact hj
  simp only [nativeRegion, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
  unfold readBytes at rb
  split at rb
  · rename_i w
    obtain ⟨l1, -, words'⟩ := readWords_get rb
    have hq : j / 8 < bs.length / 8 := by omega
    obtain ⟨v, dec, at_⟩ := words' (j / 8) hq
    have e := at_ (j % 8) (Nat.mod_lt _ (by decide))
    rw [show 8 * (j / 8) + j % 8 = j by omega, List.getElem?_eq_getElem hx,
      List.getElem?_eq_getElem (by rw [longBytes_length]; exact Nat.mod_lt _ (by decide))] at e
    rw [Option.some.inj e]
    have := wide_byte place words lb (al w) (wideFits _ (List.getElem_mem hk) w) (q := j / 8) (by omega) dec
      (r := j % 8) (Nat.mod_lt _ (by decide))
    rwa [show 8 * (j / 8) + j % 8 = j by omega] at this
  · rw [mapM_byteOf rb] at lb
    exact region_byte place bytes lb hj hx

/-- An `int` field loads natively as its unsigned value. -/
theorem field_int {m : mem} {flat : DataMem} (bytes : BytesOk place m flat) {b : block} {ofs : ptrofs}
    {i : Lib.Integers.int} (load : Mem.load .Mint32 m b (Ptrofs.unsigned ofs) = some (.Vint i)) :
    _root_.Mem.loadInt flat (place b + bvp ofs) 4 = some ((bv32 i).toNat : _root_.Int) := by
  obtain ⟨vl, len, dec, at_⟩ := load_bytes load
  cases h : proj_bytes vl with
  | none =>
    simp [decode_val, h, show CompCert4Lean.X86_64.Archi.ptr64 = true from rfl] at dec
  | some bs =>
    have e := proj_bytes_some h
    subst e
    simp only [decode_val, h, val.Vint.injEq] at dec
    subst dec
    rw [List.length_map] at len
    have := native_bytes (flat := flat) (a := place b + bvp ofs) (bs := bs) fun j hj => by
      have := at_ j (by simpa using hj)
      rw [← addr_shift]
      exact byte_at place bytes this.1 (by rw [this.2]; simp)
    rw [len, show size_chunk_nat .Mint32 = 4 from rfl] at this
    show _ = some ((bv32 (CompCert4Lean.Lib.Integers.Int.repr (decode_int bs))).toNat : _root_.Int)
    rw [this, bv32_repr, decode_int, rev_if_be_id, bytes_value (by rw [len]; decide)]


/-- A successful `load` makes its bytes readable. -/
theorem load_accessible {m : mem} {chunk : memory_chunk} {b : block} {o : Z} {v : val}
    (load : Mem.load chunk m b o = some v) :
    ∀ j < size_chunk_nat chunk, Mem.perm m b (zOfInt (intOfZ o + j)) .Cur .Readable := by
  obtain ⟨vl, len, -, at_⟩ := load_bytes load
  intro j hj
  exact (at_ j (by omega)).1


/-- Disjoint accessible locations have disjoint native images. -/
theorem native_apart {m : mem} {ls : List Loc} (sep : Sep place m) (disjoint : Disjoint ls)
    (acc : Accessible m ls) (small : ∀ l ∈ ls, l.len < 2 ^ 63) :
    (ls.map fun l => (base place l, l.len)).Pairwise
      fun r r' => ∀ a, Inside r.1 r.2 a → ¬ Inside r'.1 r'.2 a := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {l l'} hl hl' ap a ina inb => ?_) disjoint
  obtain ⟨j, hj, rfl⟩ := inside_addr place ina
  obtain ⟨j', hj', e⟩ := inside_addr place inb
  refine sep _ _ _ _ ?_ (acc l hl j hj) (acc l' hl' j' hj') e
  intro eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨eb, ez⟩ := eq
  have ez' := congrArg intOfZ ez
  simp only [intOfZ_zOfInt] at ez'
  rcases ap with ap | ap | ap
  · exact ap eb
  · omega
  · omega

/-- Accessible locations are apart from the return-address slot. -/
theorem native_slot {m : mem} {sp : BitVec 64} {ls : List Loc} (slot : SlotOk place m sp)
    (acc : Accessible m ls) (small : ∀ l ∈ ls, l.len < 2 ^ 63) :
    ∀ l ∈ ls, ∀ a, Inside (base place l) l.len a → 8 ≤ (a - sp).toNat := by
  intro l hl a ina
  obtain ⟨j, hj, rfl⟩ := inside_addr place ina
  exact slot _ _ (acc l hl j hj)

/-! ## Exit -/

private theorem check_value_frag : ∀ {n : Nat} {v : val} {q : quantity} {vl : List memval},
    check_value n v q vl = true → ∀ x ∈ vl, ∀ y, x ≠ .Byte y
  | 0, _, _, [], _ => by simp
  | n + 1, v, q, .Fragment v' q' n' :: rest, h => by
    simp only [check_value, Bool.and_eq_true] at h
    intro x hx y
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact check_value_frag h.2 x hx y
  | 0, _, _, _ :: _, h => by simp [check_value] at h
  | n + 1, _, _, [], h => by simp [check_value] at h
  | n + 1, _, _, .Byte _ :: _, h => by simp [check_value] at h
  | n + 1, _, _, .Undef :: _, h => by simp [check_value] at h

/-- A defined `Mint64` value decodes from bytes or from fragments only. -/
private theorem decode_frag {vl : List memval} (h : proj_bytes vl = none)
    (hv : decode_val .Mint64 vl ≠ .Vundef) : ∀ x ∈ vl, ∀ y, x ≠ .Byte y := by
  simp only [decode_val, h, show CompCert4Lean.X86_64.Archi.ptr64 = true from rfl, ite_true] at hv
  unfold proj_value at hv
  split at hv
  · split at hv
    · rename_i hc; exact check_value_frag hc
    · simp [Val.load_result] at hv
  · simp [Val.load_result] at hv

/-- The bytes of a 64-bit word: from plain bytes, or from no byte at all. -/
private theorem word_cases {m : mem} {flat : DataMem} (bytes : BytesOk place m flat) {b : block}
    {ofs : ptrofs} {v : val} (load : Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some v)
    (hv : v ≠ .Vundef) :
    (∃ w, v = .Vlong w ∧ _root_.Mem.loadInt flat (place b + bvp ofs) 8 = some ((bv64 w).toNat : _root_.Int)) ∨
      ∀ j : Nat, j < 8 → ∀ y, ZMap.get (zOfInt (intOfZ (Ptrofs.unsigned ofs) + j)) (PMap.get b m.mem_contents) ≠ .Byte y := by
  obtain ⟨vl, len, dec, at_⟩ := load_bytes load
  cases h : proj_bytes vl with
  | none =>
    right
    intro j hj y
    rw [(at_ j (by rw [len]; exact hj)).2]
    subst dec
    exact decode_frag h hv _ (List.getElem_mem _) y
  | some bs =>
    left
    have e := proj_bytes_some h
    subst e
    simp only [decode_val, h] at dec
    subst dec
    rw [List.length_map] at len
    have := native_bytes (flat := flat) (a := place b + bvp ofs) (bs := bs) fun j hj => by
      have := at_ j (by simpa using hj)
      rw [← addr_shift]
      exact byte_at place bytes this.1 (by rw [this.2]; simp)
    rw [len, show size_chunk_nat .Mint64 = 8 from rfl] at this
    refine ⟨_, rfl, ?_⟩
    show _ = some ((bv64 (CompCert4Lean.Lib.Integers.Int64.repr (decode_int bs))).toNat : _root_.Int)
    rw [this, bv64_repr, decode_int, rev_if_be_id, bytes_value (by rw [len]; decide)]

private theorem writeAll_length : ∀ {m ls outs m'}, writeAll m ls outs = some m' → outs.length = ls.length
  | _, [], [], _, _ => rfl
  | m, l :: ls, out :: outs, m', e => by
    simp only [writeAll] at e
    split at e
    · split at e
      · split at e
        · simp [writeAll_length e]
        · cases e
      · cases e
    · simp [writeAll_length e]
  | _, [], _ :: _, _, e => by simp [writeAll] at e
  | _, _ :: _, [], _, e => by simp [writeAll] at e

private theorem nativeRegions_shape : ∀ {ls : List Loc} {xss : List (List byte)}, xss.length = ls.length →
    (nativeRegions place ls xss).map (fun r => (r.1, r.2.1)) = ls.map fun l => (base place l, l.len)
  | [], [], _ => rfl
  | l :: ls, xs :: xss, h => by
    have ih := nativeRegions_shape (ls := ls) (xss := xss) (by simpa using h)
    simp only [nativeRegions] at ih ⊢
    simp only [List.zip_cons_cons, List.map_cons, ih]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem nativeRegions_length {ls : List Loc} {xss : List (List byte)} (h : xss.length = ls.length) :
    (nativeRegions place ls xss).length = ls.length := by
  simp [nativeRegions, h]

private theorem nativeRegions_getElem {ls : List Loc} {xss : List (List byte)} {k : Nat}
    (hk : k < (nativeRegions place ls xss).length) :
    (nativeRegions place ls xss)[k] =
      nativeRegion place (ls[k]'(by simp [nativeRegions] at hk; omega)) (xss[k]'(by simp [nativeRegions] at hk; omega)) := by
  simp [nativeRegions]

private theorem regions_apart {m : mem} {ls : List Loc} {xss : List (List byte)} (sep : Sep place m)
    (disjoint : Disjoint ls) (acc : Accessible m ls) (small : ∀ l ∈ ls, l.len < 2 ^ 63)
    (h : xss.length = ls.length) :
    (nativeRegions place ls xss).Pairwise CellsAsm.Apart := by
  have := native_apart place sep disjoint acc small
  rw [← nativeRegions_shape place h, List.pairwise_map] at this
  exact this


private theorem off_j (x : BitVec 64) {j : Nat} (hj : j < 2 ^ 64) : (x + BitVec.ofNat 64 j - x).toNat = j := by
  rw [show x + BitVec.ofNat 64 j - x = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

/-- The native run writes the new contents `outs` of every region (a read-only
region keeps its bytes) and nothing else. Then the native memory realizes the
result memory of `writeAll`: its words, bytes and pointers. -/
theorem written_images {m m' : mem} {flat flat' : DataMem} {ls : List Loc} {ins outs : List (List byte)}
    (sep : Sep place m) (disjoint : Disjoint ls) (read : readAll m ls = some ins)
    (small : ∀ l ∈ ls, l.len < 2 ^ 63)
    (wideFits : ∀ l ∈ ls, l.wide = true → intOfZ (Ptrofs.unsigned l.ofs) + l.len ≤ 2 ^ 64)
    (written : writeAll m ls outs = some m')
    (readOnly : ∀ k (hk : k < ls.length), ls[k].writes = false → outs[k]? = ins[k]?)
    (lengths : ∀ k (hk : k < ls.length) (hk' : k < outs.length), outs[k].length = ls[k].len)
    (words : WordsOk place m flat) (bytes : BytesOk place m flat) (ptrs : PtrsOk place m flat)
    (final : Holds flat' (view (nativeRegions place ls outs) (flat[·]?))) :
    WordsOk place m' flat' ∧ BytesOk place m' flat' ∧ PtrsOk place m' flat' := by
  have len := writeAll_length written
  have agrees := writeAll_agrees written
  have perm := writeAll_perm written
  have shape := readAll_shape read
  have acc : Accessible m ls := fun l hl j hj =>
    Mem.perm_implies _ _ _ _ _ _ (shape.2.2.2 l hl j hj) (perm_any_N _)
  have apOut := regions_apart place sep disjoint acc small len
  have apIn := regions_apart place sep disjoint acc small shape.1
  have holdsIn := region_holds place bytes words read small wideFits
  -- Outside the written regions the native bytes are unchanged.
  have same : ∀ b z, Mem.perm m b z .Cur .Nonempty → ¬ InWritten ls b z →
      flat'[addr place b z]? = flat[addr place b z]? := by
    intro b z pz nw
    rw [final]
    by_cases hin : ∃ r ∈ nativeRegions place ls outs, Inside r.1 r.2.1 (addr place b z)
    · obtain ⟨r, hr, hin⟩ := hin
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
      have hkl : k < ls.length := by rwa [nativeRegions_length place len] at hk
      have hko : k < outs.length := by omega
      have hki : k < ins.length := by omega
      have hk2 : k < (nativeRegions place ls ins).length := by rw [nativeRegions_length place shape.1]; exact hkl
      have hin' := hin
      rw [nativeRegions_getElem] at hin'
      obtain ⟨j, hj, e⟩ := inside_addr place hin'
      by_cases ne : (b, z) = (ls[k].b, zOfInt (intOfZ (Ptrofs.unsigned ls[k].ofs) + j))
      · simp only [Prod.mk.injEq] at ne
        obtain ⟨rfl, rfl⟩ := ne
        cases w : ls[k].writes
        · have ro := readOnly k hkl w
          rw [List.getElem?_eq_getElem hko, List.getElem?_eq_getElem hki, Option.some.injEq] at ro
          have hin2 : Inside (nativeRegions place ls ins)[k].1 (nativeRegions place ls ins)[k].2.1
              (addr place ls[k].b (zOfInt (intOfZ (Ptrofs.unsigned ls[k].ofs) + j))) := by
            rw [nativeRegions_getElem]; exact hin'
          rw [holdsIn, view_inside apOut hk hin, view_inside apIn hk2 hin2, nativeRegions_getElem,
            nativeRegions_getElem]
          simp only [nativeRegion, ro]
        · exact absurd ⟨ls[k], List.getElem_mem _, w, rfl, by simp only [intOfZ_zOfInt]; omega,
            by simp only [intOfZ_zOfInt]; omega⟩ nw
      · exact absurd e.symm (sep _ _ _ _ (fun h => ne h.symm) (acc _ (List.getElem_mem _) j hj) pz)
    · rw [view_outside fun r hr h => hin ⟨r, hr, h⟩]
  -- Inside a written region the native bytes are the new ones.
  have wr : ∀ b z, InWritten ls b z →
      ∃ x, ZMap.get z (PMap.get b m'.mem_contents) = .Byte x ∧ flat'[addr place b z]? = some (u8 x) := by
    rintro b z ⟨l, hl, w, rfl, lo, hi⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
    have hk' : k < outs.length := by omega
    have lb := writeAll_loadbytes written disjoint (ls[k], outs[k])
      (List.mem_iff_getElem.mpr ⟨k, by simp [len, hk], by simp⟩) w
    obtain ⟨j, hj⟩ : ∃ j : Nat, intOfZ z = intOfZ (Ptrofs.unsigned ls[k].ofs) + j :=
      ⟨(intOfZ z - intOfZ (Ptrofs.unsigned ls[k].ofs)).toNat, by omega⟩
    have ez : z = zOfInt (intOfZ (Ptrofs.unsigned ls[k].ofs) + j) := by rw [← hj, zOfInt_intOfZ]
    subst ez
    have hjl : j < ls[k].len := by omega
    have hjo : j < outs[k].length := by rw [lengths k hk hk']; exact hjl
    have hsm := small _ (List.getElem_mem hk)
    refine ⟨outs[k][j], ?_, ?_⟩
    · rw [get_of_loadbytes lb j hjl]; simp [hjo]
    · have hr : k < (nativeRegions place ls outs).length := by rw [nativeRegions_length place len]; exact hk
      have hin : Inside (nativeRegions place ls outs)[k].1 (nativeRegions place ls outs)[k].2.1
          (addr place ls[k].b (zOfInt (intOfZ (Ptrofs.unsigned ls[k].ofs) + j))) := by
        rw [nativeRegions_getElem, addr_shift]
        simp only [nativeRegion, Inside, base]
        rw [off_j _ (by omega)]; exact hjl
      rw [final, view_inside apOut hr hin, nativeRegions_getElem]
      simp only [nativeRegion, base, addr_shift]
      rw [off_j _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjo, Option.getD_some]
  have bytes' : BytesOk place m' flat' := by
    intro b z x pr gz
    by_cases w : InWritten ls b z
    · obtain ⟨x', g', f'⟩ := wr b z w
      rw [gz] at g'
      cases g'
      exact loadInt_one.mpr ⟨_, f', intOfZ_byte x⟩
    · have pm := (perm _ _ _ _).mpr pr
      rw [agrees.outside b z w] at gz
      obtain ⟨y, hy, e⟩ := loadInt_one.mp (bytes b z x pm gz)
      exact loadInt_one.mpr ⟨y, by rw [same b z (Mem.perm_implies _ _ _ _ _ _ pm (perm_any_N _)) w, hy], e⟩
  -- A word that touches no written byte loads as in `m`, with unchanged native bytes.
  have unwritten : ∀ b (ofs : ptrofs) v, Mem.load .Mint64 m' b (Ptrofs.unsigned ofs) = some v →
      (∀ j : Nat, j < 8 → ¬ InWritten ls b (zOfInt (intOfZ (Ptrofs.unsigned ofs) + j))) →
      Mem.load .Mint64 m b (Ptrofs.unsigned ofs) = some v ∧
        _root_.Mem.loadInt flat' (place b + bvp ofs) 8 = _root_.Mem.loadInt flat (place b + bvp ofs) 8 := by
    intro b ofs v load' nw
    have valid := Mem.load_valid_access _ _ _ _ _ load'
    obtain ⟨w, lw⟩ := Mem.valid_access_load m .Mint64 b (Ptrofs.unsigned ofs)
      ⟨fun z hz => (perm _ _ _ _).mpr (valid.1 z hz), valid.2⟩
    obtain ⟨vl, len₁, dec₁, at₁⟩ := load_bytes lw
    obtain ⟨vl', len₂, dec₂, at₂⟩ := load_bytes load'
    have ev : vl = vl' := by
      apply List.ext_getElem (by rw [len₁, len₂])
      intro j h1 h2
      rw [← (at₁ j h1).2, ← (at₂ j h2).2, agrees.outside _ _ (nw j (by rw [len₁] at h1; exact h1))]
    refine ⟨by rw [lw, dec₁, dec₂, ev], ?_⟩
    apply loadInt_congr
    intro j hj
    rw [← addr_shift]
    exact same _ _ (Mem.perm_implies _ _ _ _ _ _ (load_accessible lw j hj) (perm_any_N _)) (nw j hj)
  -- A word that touches a written byte is made of plain bytes.
  have touched : ∀ b (ofs : ptrofs) v, Mem.load .Mint64 m' b (Ptrofs.unsigned ofs) = some v → v ≠ .Vundef →
      (∃ j : Nat, j < 8 ∧ InWritten ls b (zOfInt (intOfZ (Ptrofs.unsigned ofs) + j))) →
      ∃ w, v = .Vlong w ∧ _root_.Mem.loadInt flat' (place b + bvp ofs) 8 = some ((bv64 w).toNat : _root_.Int) := by
    intro b ofs v load' hv ⟨j, hj, w⟩
    rcases word_cases place bytes' load' hv with h | h
    · exact h
    · obtain ⟨x, gx, -⟩ := wr _ _ w
      exact absurd gx (h j hj x)
  refine ⟨fun b ofs w load' => ?_, bytes', fun b ofs b' o' load' => ?_⟩
  · by_cases t : ∃ j : Nat, j < 8 ∧ InWritten ls b (zOfInt (intOfZ (Ptrofs.unsigned ofs) + j))
    · obtain ⟨w', e, h⟩ := touched b ofs _ load' (by simp) t
      cases e; exact h
    · obtain ⟨l, e⟩ := unwritten b ofs _ load' fun j hj h => t ⟨j, hj, h⟩
      rw [e]; exact words b ofs w l
  · by_cases t : ∃ j : Nat, j < 8 ∧ InWritten ls b (zOfInt (intOfZ (Ptrofs.unsigned ofs) + j))
    · obtain ⟨w', e, -⟩ := touched b ofs _ load' (by simp) t
      cases e
    · obtain ⟨l, e⟩ := unwritten b ofs _ load' fun j hj h => t ⟨j, hj, h⟩
      rw [e]; exact ptrs b ofs b' o' l

end NautyVerified.Hybrid.CellsImage
