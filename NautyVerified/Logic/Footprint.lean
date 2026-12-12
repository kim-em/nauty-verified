import CompCert4Lean.Common.Events
import NautyVerified.Logic.SameContents
import NautyVerified.Word.Machine

/-!
# External calls that read and write argument regions

The semantics for a replaced C function that writes memory, with a proof of
CompCert's external-call laws (`extcall_properties`) for every such function.

A footprint call takes integer, long and pointer arguments. A `Spec` lists the
regions the call accesses: for each one, the argument holding its base pointer,
its length in bytes and whether the call writes it. Base pointers and scalars
(such as a length) may also be loaded from a struct that an argument points to
(`Spec.fields`). The regions must be pairwise disjoint and disjoint from the
struct fields. The call reads every region, which must hold plain bytes, except
that a word of a wide region (an 8-byte aligned array of 64-bit words) may also
hold the fragments of a `long`, read as that `long`'s bytes. It computes a result
and the new contents of the written regions from those bytes and from the non-pointer arguments. It then
stores the new contents. The result memory is a function of the arguments and
the entry memory, so the laws reduce to CompCert's `loadbytes` and `storebytes`
lemmas.

A replacement's Kraken contract is stated against `Sem S` (see
`ARCHITECTURE.md`, "Replacing a function that writes memory").
-/

namespace NautyVerified.Hybrid.Footprint

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Events CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Lib.Integers CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

/-- An argument with any pointer erased: what the computation may depend on. -/
def view : val → val
  | .Vptr _ _ => .Vundef
  | v => v

/-- The arguments a footprint call accepts: integers, longs and pointers. -/
def Concrete : val → Prop
  | .Vint _ | .Vlong _ | .Vptr _ _ => True
  | _ => False

/-- A region the call accesses. It starts `off` bytes after the pointer in argument
`arg`. A `wide` region is an array of 64-bit words: it is 8-byte aligned, and each
word may also hold the fragments of a `long` (as a `Many64` store leaves it), read
as that `long`'s bytes. Every other region holds plain bytes. -/
structure Region where
  arg : Nat
  len : Nat
  writes : Bool
  off : Nat := 0
  wide : Bool := false

/-- A footprint call: its signature, its regions and its computation, both of which
see the arguments through `view`. The computation yields a result and the new
contents of each region, in order. -/
structure Spec where
  sg : signature
  /-- Fields the call loads from memory before locating its regions, as a C function
  taking a struct does: each entry `(i, off, chunk)` loads an integer, long or pointer
  with `chunk` at byte offset `off` from the pointer in argument `i`. A region's `arg`
  indexes the arguments followed by these fields, and `regions` and `run` see both. -/
  fields : List (Nat × Nat × memory_chunk) := []
  regions : List val → List Region
  run : List val → List (List byte) → Option (val × List (List byte))
  /-- The result is an integer or a long, so injections and extensions preserve it. -/
  scalar : ∀ {vs ins res outs}, run vs ins = some (res, outs) → (∃ n, res = .Vint n) ∨ (∃ n, res = .Vlong n)
  typed : ∀ {vs ins res outs}, run vs ins = some (res, outs) → Val.has_rettype res sg.sig_res

/-- A region at its address. -/
structure Loc where
  b : block
  ofs : ptrofs
  len : Nat
  writes : Bool
  wide : Bool

/-- A concrete value, as an option. -/
def concreteVal : val → Option val
  | .Vint n => some (.Vint n)
  | .Vlong n => some (.Vlong n)
  | .Vptr b o => some (.Vptr b o)
  | _ => none

/-- The values loaded from struct fields. -/
def loadFields (m : mem) (args : List val) : List (Nat × Nat × memory_chunk) → Option (List val)
  | [] => some []
  | (i, off, chunk) :: fs =>
    match args[i]? with
    | some (.Vptr b o) =>
      match (Mem.loadv chunk m (.Vptr b (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat off))))).bind
          concreteVal with
      | some v => (loadFields m args fs).map (v :: ·)
      | none => none
    | _ => none

/-- The address of each region. -/
def locate (args : List val) : List Region → Option (List Loc)
  | [] => some []
  | r :: rs =>
    match args[r.arg]? with
    | some (.Vptr b o) =>
      (locate args rs).map
        (⟨b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat r.off)), r.len, r.writes, r.wide⟩ :: ·)
    | _ => none

def byteOf : memval → Option byte
  | .Byte x => some x
  | _ => none

/-- A 64-bit word as bytes: the bytes of the `long` it loads as. -/
def readWord (vs : List memval) : Option (List byte) :=
  if vs.length ≠ 8 then none else
  match decode_val .Mint64 vs with
  | .Vlong i => (encode_val .Mint64 (.Vlong i)).mapM byteOf
  | _ => none

/-- `k` words as bytes. -/
def readWords : Nat → List memval → Option (List byte)
  | 0, [] => some []
  | 0, _ :: _ => none
  | k + 1, vs =>
    match readWord (vs.take 8), readWords k (vs.drop 8) with
    | some x, some rest => some (x ++ rest)
    | _, _ => none

/-- The bytes of a region's contents. -/
def readBytes (wide : Bool) (bs : List memval) : Option (List byte) :=
  if wide then readWords (bs.length / 8) bs else bs.mapM byteOf

/-- The bytes a `long` reads as in a wide region. -/
def longBytes (i : Lib.Integers.int64) : List byte := encode_int 8 (Int64.unsigned i)

theorem mapM_byteOf_bytes : ∀ bs : List byte, (bs.map memval.Byte).mapM byteOf = some bs
  | [] => rfl
  | b :: bs => by simp [List.mapM_cons, byteOf, mapM_byteOf_bytes bs]

theorem readWord_long {vs : List memval} {i} (len : vs.length = 8)
    (h : decode_val .Mint64 vs = .Vlong i) : readWord vs = some (longBytes i) := by
  unfold readWord
  rw [ite_eq_right_iff.mpr (fun h => absurd (by simpa using len) h), h]
  exact mapM_byteOf_bytes _

/-- Words loaded as `long`s from consecutive 8-byte slots read as their bytes. -/
theorem readWords_of_loads {m : mem} {b : block} : ∀ (k : Nat) (o : Int) (w : Nat → Lib.Integers.int64),
    (∀ i < k, Mem.load .Mint64 m b (zOfInt (o + 8 * i)) = some (.Vlong (w i))) →
    ∃ bs, Mem.loadbytes m b (zOfInt o) (ZArith.BinInt.Z.of_nat (8 * k)) = some bs ∧
      readWords k bs = some ((List.range k).flatMap fun i => longBytes (w i))
  | 0, o, _, _ => ⟨[], Mem.loadbytes_empty _ _ _ _ (by
      simp [ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]), rfl⟩
  | k + 1, o, w, loads => by
    obtain ⟨b₁, l₁, d₁⟩ := Mem.load_loadbytes _ _ _ _ _ (by simpa using loads 0 (by omega))
    obtain ⟨rest, l₂, r⟩ := readWords_of_loads (m := m) (b := b) k (o + 8) (fun i => w (i + 1)) fun i hi => by
      have := loads (i + 1) (by omega)
      rw [show o + 8 * ((i + 1 : Nat) : Int) = o + 8 + 8 * (i : Int) by omega] at this
      exact this
    have len₁ : b₁.length = 8 := by
      have := Mem.loadbytes_length _ _ _ _ _ l₁
      rw [this]; rfl
    have hs : intOfZ (size_chunk .Mint64) = 8 := rfl
    have e₁ : ZArith.BinInt.Z.add (zOfInt o) (size_chunk .Mint64) = zOfInt (o + 8) := by
      simp only [ZArith.BinInt.Z.add, intOfZ_zOfInt, hs]
    have l₂' : Mem.loadbytes m b (ZArith.BinInt.Z.add (zOfInt o) (size_chunk .Mint64))
        (ZArith.BinInt.Z.of_nat (8 * k)) = some rest := by rw [e₁]; exact l₂
    refine ⟨b₁ ++ rest, ?_, ?_⟩
    · have c := Mem.loadbytes_concat _ _ _ _ _ _ _ l₁ l₂'
        (by simp only [ZArith.BinInt.Z.le, hs]; decide)
        (by
          simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
          refine Int.le_trans (Int.le_of_eq (show _ = (0 : Int) from rfl)) ?_
          simp only [Int.ofNat_eq_natCast]
          omega)
      rw [show ZArith.BinInt.Z.of_nat (8 * (k + 1)) =
          ZArith.BinInt.Z.add (size_chunk .Mint64) (ZArith.BinInt.Z.of_nat (8 * k)) from ?_]
      · exact c
      · simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt, hs, Int.ofNat_eq_natCast]
        congr 1
        omega
    · simp only [readWords]
      rw [List.take_left' len₁, List.drop_left' len₁, readWord_long len₁ d₁.symm, r]
      simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

/-- A wide region is 8-byte aligned and ends within the pointer range, so each of
its words is at a pointer offset. -/
def Aligned (l : Loc) : Prop :=
  l.wide = true → intOfZ (Ptrofs.unsigned l.ofs) % 8 = 0 ∧ intOfZ (Ptrofs.unsigned l.ofs) + l.len ≤ 2 ^ 64

instance (l : Loc) : Decidable (Aligned l) := inferInstanceAs (Decidable (_ → _))

/-- The bytes of each nonempty region. -/
def readAll (m : mem) : List Loc → Option (List (List byte))
  | [] => some []
  | l :: ls =>
    if l.len = 0 then none else
    if ¬ Aligned l then none else
    match Mem.loadbytes m l.b (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len) with
    | none => none
    | some bs =>
      match readBytes l.wide bs, readAll m ls with
      | some xs, some rest => some (xs :: rest)
      | _, _ => none

/-- Store the new contents of each written region, in order. -/
def writeAll (m : mem) : List Loc → List (List byte) → Option mem
  | [], [] => some m
  | l :: ls, out :: outs =>
    if l.writes then
      if out.length = l.len then
        match Mem.storebytes m l.b (Ptrofs.unsigned l.ofs) (out.map .Byte) with
        | some m₁ => writeAll m₁ ls outs
        | none => none
      else none
    else writeAll m ls outs
  | _, _ => none

/-- The bytes each struct field is loaded from, as read-only locations. -/
def fieldLocs (args : List val) : List (Nat × Nat × memory_chunk) → List Loc
  | [] => []
  | (i, off, chunk) :: fs =>
    match args[i]? with
    | some (.Vptr b o) =>
      ⟨b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat off)), size_chunk_nat chunk, false, false⟩ ::
        fieldLocs args fs
    | _ => fieldLocs args fs

/-- Two locations share no byte. -/
def Apart (l l' : Loc) : Prop :=
  l.b ≠ l'.b ∨
    intOfZ (Ptrofs.unsigned l.ofs) + l.len ≤ intOfZ (Ptrofs.unsigned l'.ofs) ∨
    intOfZ (Ptrofs.unsigned l'.ofs) + l'.len ≤ intOfZ (Ptrofs.unsigned l.ofs)

/-- Pairwise disjoint locations. -/
def Disjoint (ls : List Loc) : Prop := ls.Pairwise Apart

/-- Location `(b, z)` lies in a written region. -/
def InWritten (ls : List Loc) (b : block) (z : Z) : Prop :=
  ∃ l ∈ ls, l.writes = true ∧ l.b = b ∧ intOfZ (Ptrofs.unsigned l.ofs) ≤ intOfZ z ∧
    intOfZ z < intOfZ (Ptrofs.unsigned l.ofs) + l.len

/-! ## Memories that differ only inside the written regions

A C function replaced by a footprint call stores into its regions only. Its exit
memory then has the contents of the call's result memory everywhere
(`sem_of_agrees`), so the two are `SameContents.Same`. -/

open NautyVerified.Hybrid.SameContents (Same)
open CompCert4Lean.Lib.Maps

/-- `m₁` arises from `m` by writes inside the written regions of `ls`: the same
permissions and `nextblock`, and the same contents outside those regions. -/
structure Agrees (m : mem) (ls : List Loc) (m₁ : mem) : Prop where
  access : m₁.mem_access = m.mem_access
  next : m₁.nextblock = m.nextblock
  outside : ∀ b o, ¬ InWritten ls b o →
    ZMap.get o (PMap.get b m₁.mem_contents) = ZMap.get o (PMap.get b m.mem_contents)

theorem Agrees.refl (m : mem) (ls : List Loc) : Agrees m ls m := ⟨rfl, rfl, fun _ _ _ => rfl⟩

/-- A `storebytes` inside the written regions keeps `Agrees`. -/
theorem Agrees.storebytes {m ls m₁ m₂ b o bytes} (h : Agrees m ls m₁)
    (e : Mem.storebytes m₁ b o bytes = some m₂)
    (inside : ∀ z : Z, intOfZ o ≤ intOfZ z → intOfZ z < intOfZ o + bytes.length → InWritten ls b z) :
    Agrees m ls m₂ := by
  refine ⟨(Mem.storebytes_access _ _ _ _ _ e).trans h.access,
    (Mem.nextblock_storebytes _ _ _ _ _ e).trans h.next, fun b' o' out => ?_⟩
  rw [Mem.storebytes_mem_contents _ _ _ _ _ e, ← h.outside b' o' out]
  by_cases eb : b' = b
  · subst eb
    rw [PMap.gss]
    apply Mem.setN_other
    intro r hr eq
    subst eq
    apply out
    apply inside
    · simp only [ZArith.BinInt.Z.le] at hr; exact hr.1
    · have : intOfZ r < intOfZ (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat bytes.length)) := hr.2
      simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt] at this
      simpa using this
  · rw [PMap.gso _ _ eb]

/-- A `store` inside the written regions keeps `Agrees`. -/
theorem Agrees.store {m ls m₁ m₂ chunk b o v} (h : Agrees m ls m₁)
    (e : Mem.store chunk m₁ b o v = some m₂)
    (inside : ∀ z : Z, intOfZ o ≤ intOfZ z → intOfZ z < intOfZ o + size_chunk_nat chunk →
      InWritten ls b z) :
    Agrees m ls m₂ :=
  h.storebytes (Mem.store_storebytes _ _ _ _ _ _ e)
    (by rw [encode_val_length]; exact inside)

private theorem writeAll_agrees_aux {m ls} :
    ∀ {ks m₁ outs m'}, (∀ l ∈ ks, l ∈ ls) → Agrees m ls m₁ → writeAll m₁ ks outs = some m' →
      Agrees m ls m'
  | [], _, [], _, _, h, e => by
    simp only [writeAll, Option.some.injEq] at e; subst e; exact h
  | l :: ks, m₁, out :: outs, m', sub, h, e => by
    simp only [writeAll] at e
    split at e
    · rename_i w
      split at e
      · rename_i len
        split at e
        · rename_i m₂ hs
          refine writeAll_agrees_aux (fun k hk => sub k (by simp [hk])) (h.storebytes hs ?_) e
          intro z lo hi
          rw [List.length_map, len] at hi
          exact ⟨l, sub l (by simp), w, rfl, lo, hi⟩
        · cases e
      · cases e
    · exact writeAll_agrees_aux (fun k hk => sub k (by simp [hk])) h e
  | [], _, _ :: _, _, _, _, e => by simp [writeAll] at e
  | _ :: _, _, [], _, _, _, e => by simp [writeAll] at e

/-- The result memory of the footprint call agrees with its entry memory. -/
theorem writeAll_agrees {m ls outs m'} (e : writeAll m ls outs = some m') : Agrees m ls m' :=
  writeAll_agrees_aux (fun _ h => h) (Agrees.refl m ls) e

private theorem get_getN (c : ZMap.t memval) : ∀ (n : Nat) (o : Z),
    ∀ i < n, ZMap.get (zOfInt (intOfZ o + i)) c = (Mem.getN n o c)[i]?.getD .Undef
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, o, 0, _ => by simp [Mem.getN, zOfInt_intOfZ]
  | n + 1, o, i + 1, hi => by
    simp only [Mem.getN, List.getElem?_cons_succ]
    rw [← get_getN c n (ZArith.BinInt.Z.add o (.Zpos .xH)) i (by omega)]
    congr 2
    simp only [ZArith.BinInt.Z.add, intOfZ_zOfInt]
    simp [intOfZ, posToNat]
    omega

/-- The bytes `loadbytes` returns are the contents at each offset. -/
theorem get_of_loadbytes {m b} {n : Nat} {o : Z} {bs : List memval}
    (e : Mem.loadbytes m b o (ZArith.BinInt.Z.of_nat n) = some bs) :
    ∀ i < n, ZMap.get (zOfInt (intOfZ o + i)) (PMap.get b m.mem_contents) = bs[i]?.getD .Undef := by
  unfold Mem.loadbytes at e
  split at e
  · simp only [Option.some.injEq] at e
    subst e
    have hn : ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat n) = n := by
      simp [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
    intro i hi
    have := get_getN (PMap.get b m.mem_contents) (ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat n)) o i
      (by rw [hn]; exact hi)
    exact this
  · cases e

/-- Within the written regions, contents determine `Same`. -/
theorem same_of_agrees {m ls m₁ m₂} (h₁ : Agrees m ls m₁) (h₂ : Agrees m ls m₂)
    (inside : ∀ b o, InWritten ls b o →
      ZMap.get o (PMap.get b m₁.mem_contents) = ZMap.get o (PMap.get b m₂.mem_contents)) :
    Same m₁ m₂ := by
  refine ⟨h₁.access.trans h₂.access.symm, h₁.next.trans h₂.next.symm, fun b o => ?_⟩
  by_cases w : InWritten ls b o
  · exact inside b o w
  · rw [h₁.outside b o w, h₂.outside b o w]

/-- The footprint call's semantics. -/
inductive Sem (S : Spec) : extcall_sem where
  | exec (ge args m ptrs locs ins res outs m')
      (concrete : ∀ a ∈ args, Concrete a)
      (fetched : loadFields m args S.fields = some ptrs)
      (located : locate (args ++ ptrs) (S.regions ((args ++ ptrs).map view)) = some locs)
      (disjoint : Disjoint (fieldLocs args S.fields ++ locs))
      (read : readAll m locs = some ins)
      (ran : S.run ((args ++ ptrs).map view) ins = some (res, outs))
      (written : writeAll m locs outs = some m') :
      Sem S ge args m E0 res m'

/-- `writeAll` succeeds when every written region is writable and gets bytes of its
length. -/
theorem writeAll_exists : ∀ {m : mem} {ls : List Loc} {outs : List (List byte)},
    outs.length = ls.length →
    (∀ p ∈ ls.zip outs, p.1.writes = true → p.2.length = p.1.len ∧
      Mem.range_perm m p.1.b (Ptrofs.unsigned p.1.ofs)
        (ZArith.BinInt.Z.add (Ptrofs.unsigned p.1.ofs) (ZArith.BinInt.Z.of_nat p.1.len)) Cur Writable) →
    ∃ m', writeAll m ls outs = some m'
  | m, [], [], _, _ => ⟨m, rfl⟩
  | m, l :: ls, out :: outs, len, ok => by
    have tail : ∀ {m₁ : mem}, (∀ b z k p, Mem.perm m b z k p → Mem.perm m₁ b z k p) →
        ∃ m', writeAll m₁ ls outs = some m' := fun {m₁} perm =>
      writeAll_exists (by simpa using len) fun p hp w =>
        let h := ok p (by simp [hp]) w
        ⟨h.1, fun z hz => perm _ _ _ _ (h.2 z hz)⟩
    by_cases w : l.writes = true
    · obtain ⟨hl, range⟩ := ok (l, out) (by simp) w
      have range' : Mem.range_perm m l.b (Ptrofs.unsigned l.ofs)
          (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat (out.map memval.Byte).length))
          Cur Writable := by rw [List.length_map, hl]; exact range
      obtain ⟨m₁, hs⟩ := Mem.range_perm_storebytes _ _ _ _ range'
      obtain ⟨m', e⟩ := tail (Mem.perm_storebytes_1 _ _ _ _ _ hs)
      exact ⟨m', by simp [writeAll, w, hl, hs, e]⟩
    · obtain ⟨m', e⟩ := tail fun _ _ _ _ h => h
      exact ⟨m', by simp [writeAll, w, e]⟩
  | _, [], _ :: _, len, _ => by simp at len
  | _, _ :: _, [], len, _ => by simp at len

/-- Stores to locations apart from `l` leave its bytes alone. -/
theorem writeAll_loadbytes_other (l : Loc) : ∀ {m ls outs m'}, writeAll m ls outs = some m' →
    (∀ x ∈ ls, x.writes = true → Apart l x) →
    Mem.loadbytes m' l.b (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len) =
      Mem.loadbytes m l.b (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len)
  | _, [], [], _, e, _ => by simp only [writeAll, Option.some.injEq] at e; subst e; rfl
  | m, x :: ls, out :: outs, m', e, apart => by
    simp only [writeAll] at e
    split at e
    · rename_i w
      split at e
      · rename_i len
        split at e
        · rename_i m₁ hs
          rw [writeAll_loadbytes_other l e fun y hy => apart y (by simp [hy])]
          apply Mem.loadbytes_storebytes_other _ _ _ _ _ hs
          · show (0 : Int) ≤ intOfZ (ZArith.BinInt.Z.of_nat l.len)
            simp [ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
          · rcases apart x (by simp) w with h | h | h
            · exact .inl h
            · right; left
              simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
              simpa using h
            · right; right
              simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt,
                List.length_map, len]
              simpa using h
        · cases e
      · cases e
    · exact writeAll_loadbytes_other l e fun y hy => apart y (by simp [hy])
  | _, [], _ :: _, _, e, _ => by simp [writeAll] at e
  | _, _ :: _, [], _, e, _ => by simp [writeAll] at e

/-- After `writeAll` on disjoint locations, each written region holds its new bytes. -/
theorem writeAll_loadbytes : ∀ {m ls outs m'}, writeAll m ls outs = some m' → Disjoint ls →
    ∀ p ∈ ls.zip outs, p.1.writes = true →
      Mem.loadbytes m' p.1.b (Ptrofs.unsigned p.1.ofs) (ZArith.BinInt.Z.of_nat p.1.len) =
        some (p.2.map .Byte)
  | _, [], [], _, _, _, p, hp, _ => by simp at hp
  | m, l :: ls, out :: outs, m', e, d, p, hp, wp => by
    rw [Disjoint, List.pairwise_cons] at d
    simp only [writeAll] at e
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    split at e
    · rename_i w
      split at e
      · rename_i len
        split at e
        · rename_i m₁ hs
          rcases hp with rfl | hp
          · rw [writeAll_loadbytes_other _ e fun y hy _ => d.1 y hy]
            have same := Mem.loadbytes_storebytes_same _ _ _ _ _ hs
            rw [List.length_map, len] at same
            exact same
          · exact writeAll_loadbytes e d.2 p hp wp
        · cases e
      · cases e
    · rcases hp with rfl | hp
      · exact absurd wp ‹_›
      · exact writeAll_loadbytes e d.2 p hp wp
  | _, [], _ :: _, _, e, _, _, _, _ => by simp [writeAll] at e
  | _, _ :: _, [], _, e, _, _, _, _ => by simp [writeAll] at e

/-- The exit memory of a C function that stored the new bytes into the written
regions and nothing else has the contents of the footprint call's result. -/
theorem sem_of_agrees {S : Spec} {ge args m ptrs locs ins res outs m'}
    (concrete : ∀ a ∈ args, Concrete a)
    (fetched : loadFields m args S.fields = some ptrs)
    (located : locate (args ++ ptrs) (S.regions ((args ++ ptrs).map view)) = some locs)
    (disjoint : Disjoint (fieldLocs args S.fields ++ locs))
    (read : readAll m locs = some ins)
    (ran : S.run ((args ++ ptrs).map view) ins = some (res, outs))
    (len : outs.length = locs.length)
    (writable : ∀ p ∈ locs.zip outs, p.1.writes = true → p.2.length = p.1.len ∧
      Mem.range_perm m p.1.b (Ptrofs.unsigned p.1.ofs)
        (ZArith.BinInt.Z.add (Ptrofs.unsigned p.1.ofs) (ZArith.BinInt.Z.of_nat p.1.len)) Cur Writable)
    (agrees : Agrees m locs m')
    (contents : ∀ p ∈ locs.zip outs, p.1.writes = true →
      Mem.loadbytes m' p.1.b (Ptrofs.unsigned p.1.ofs) (ZArith.BinInt.Z.of_nat p.1.len) =
        some (p.2.map .Byte)) :
    ∃ m'', Sem S ge args m E0 res m'' ∧ Same m' m'' := by
  obtain ⟨m'', w⟩ := writeAll_exists len writable
  refine ⟨m'', .exec _ _ _ _ _ _ _ _ _ concrete fetched located disjoint read ran w, ?_⟩
  have d : Disjoint locs := (List.pairwise_append.mp disjoint).2.1
  refine same_of_agrees agrees (writeAll_agrees w) fun b o ⟨l, mem, wl, hb, lo, hi⟩ => ?_
  subst hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem mem
  have hk' : k < outs.length := len ▸ hk
  have pmem : (locs[k], outs[k]) ∈ locs.zip outs := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp only [List.length_zip]; omega, by simp⟩
  have e₁ := get_of_loadbytes (contents _ pmem wl) (intOfZ o - intOfZ (Ptrofs.unsigned locs[k].ofs)).toNat
    (by dsimp only; omega)
  have e₂ := get_of_loadbytes (writeAll_loadbytes w d _ pmem wl)
    (intOfZ o - intOfZ (Ptrofs.unsigned locs[k].ofs)).toNat (by dsimp only; omega)
  have ho : zOfInt (intOfZ (Ptrofs.unsigned locs[k].ofs) +
      ((intOfZ o - intOfZ (Ptrofs.unsigned locs[k].ofs)).toNat : Nat)) = o := by
    rw [show intOfZ (Ptrofs.unsigned locs[k].ofs) +
        ((intOfZ o - intOfZ (Ptrofs.unsigned locs[k].ofs)).toNat : Nat) = intOfZ o by omega]
    exact zOfInt_intOfZ o
  rw [ho] at e₁ e₂
  rw [e₁, e₂]

/-! ## Memories with the same contents -/

theorem loadFields_same {m m'} (h : Same m m') (args : List val) :
    ∀ fs, loadFields m args fs = loadFields m' args fs
  | [] => rfl
  | (i, off, chunk) :: fs => by
    simp only [loadFields, h.loadv, loadFields_same h args fs]

theorem readAll_same {m m'} (h : Same m m') : ∀ ls, readAll m ls = readAll m' ls
  | [] => rfl
  | l :: ls => by simp only [readAll, h.loadbytes, readAll_same h ls]

theorem writeAll_same : ∀ {m m' m₁} (_ : Same m m') {ls outs}, writeAll m ls outs = some m₁ →
    ∃ m₁', writeAll m' ls outs = some m₁' ∧ Same m₁ m₁'
  | _, _, _, h, [], [], e => by
    simp only [writeAll, Option.some.injEq] at e; subst e; exact ⟨_, rfl, h⟩
  | m, m', m₁, h, l :: ls, out :: outs, e => by
    simp only [writeAll] at e ⊢
    split at e
    · rename_i w
      split at e
      · rename_i len
        simp only [w, len, ite_true]
        split at e
        · rename_i k hs
          obtain ⟨k', hs', hk⟩ := h.storebytes hs
          rw [hs']
          exact writeAll_same hk e
        · cases e
      · cases e
    · rename_i w
      simp only [w]
      exact writeAll_same h e
  | _, _, _, _, [], _ :: _, e => by simp [writeAll] at e
  | _, _, _, _, _ :: _, [], e => by simp [writeAll] at e

/-- A footprint call transfers between memories with the same contents. -/
theorem Sem.same {S : Spec} {ge args m m' t v m₁} (h : Same m m') (e : Sem S ge args m t v m₁) :
    ∃ m₁', Sem S ge args m' t v m₁' ∧ Same m₁ m₁' := by
  cases e with
  | exec _ _ _ ptrs locs ins _ outs _ c fetched located disjoint read ran w =>
    obtain ⟨m₁', w', hs⟩ := writeAll_same h w
    exact ⟨m₁', .exec _ _ _ _ _ _ _ _ _ c (loadFields_same h args _ ▸ fetched) located disjoint
      (readAll_same h locs ▸ read) ran w', hs⟩

/-! ## Arguments -/

theorem lessdef_concrete {args args' : List val} (h : Val.lessdef_list args args')
    (c : ∀ a ∈ args, Concrete a) : args' = args := by
  induction h with
  | lessdef_list_nil => rfl
  | lessdef_list_cons v v' _ _ hv _ ih =>
    have cv := c v (by simp)
    rw [ih fun a h => c a (by simp [h])]
    cases hv with
    | lessdef_refl => rfl
    | lessdef_undef => exact absurd cv id

/-- A located region and its image under an injection. -/
def LocInject (f : Val.meminj) (l l' : Loc) : Prop :=
  ∃ delta, f l.b = some (l'.b, delta) ∧ l'.ofs = Ptrofs.add l.ofs (Ptrofs.repr delta) ∧
    l'.len = l.len ∧ l'.writes = l.writes ∧ l'.wide = l.wide

theorem inject_concrete {f} {args args' : List val} (h : Val.inject_list f args args')
    (c : ∀ a ∈ args, Concrete a) :
    args'.map view = args.map view ∧ (∀ a ∈ args', Concrete a) ∧
    ∀ (i : Nat) (b : block) (o : ptrofs), args[i]? = some (val.Vptr b o) → ∃ b' delta, f b = some (b', delta) ∧
      args'[i]? = some (val.Vptr b' (Ptrofs.add o (Ptrofs.repr delta))) := by
  induction h with
  | inject_list_nil => exact ⟨rfl, by simp, by simp⟩
  | inject_list_cons v v' vs vs' hv _ ih =>
    obtain ⟨views, conc, ptrs⟩ := ih fun a h => c a (by simp [h])
    have cv := c v (by simp)
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, views]
      cases hv <;> first | rfl | exact absurd cv id
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · cases hv <;> first | trivial | exact absurd cv id
      · exact conc a ha
    · intro i b o hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        cases hv with
        | inject_ptr _ _ b' _ delta map eq => exact ⟨b', delta, map, by simp [eq]⟩
      | succ i => simpa using ptrs i b o (by simpa using hi)

theorem locate_inject {f} {args args' : List val}
    (h : ∀ (i : Nat) (b : block) (o : ptrofs), args[i]? = some (val.Vptr b o) → ∃ b' delta,
      f b = some (b', delta) ∧ args'[i]? = some (val.Vptr b' (Ptrofs.add o (Ptrofs.repr delta)))) :
    ∀ {rs ls}, locate args rs = some ls → ∃ ls', locate args' rs = some ls' ∧ list_forall2 (LocInject f) ls ls'
  | [], ls, e => by
    simp only [locate, Option.some.injEq] at e
    subst e
    exact ⟨[], rfl, .nil _⟩
  | r :: rs, ls, e => by
    simp only [locate] at e
    split at e
    · rename_i b o hr
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨b', delta, map, hr'⟩ := h _ _ _ hr
      obtain ⟨rest', loc', all⟩ := locate_inject h hrest
      exact ⟨⟨b', Ptrofs.add (Ptrofs.add o (Ptrofs.repr delta)) (Ptrofs.repr (ZArith.BinInt.Z.of_nat r.off)),
          r.len, r.writes, r.wide⟩ :: rest', by simp [locate, hr', loc'],
        .cons _ _ ⟨delta, map, by
          simp only [Ptrofs.add_assoc_proof_api, Ptrofs.add_commut_proof_api (Ptrofs.repr delta)], rfl, rfl,
          rfl⟩ all⟩
    · cases e

theorem concreteVal_some {v w : val} (h : concreteVal v = some w) : w = v ∧ Concrete v := by
  cases v <;> simp only [concreteVal, Option.some.injEq, reduceCtorEq] at h <;> exact ⟨h.symm, trivial⟩

theorem loadFields_concrete {m args} : ∀ {fs ptrs}, loadFields m args fs = some ptrs → ∀ a ∈ ptrs, Concrete a
  | [], _, e => by simp only [loadFields, Option.some.injEq] at e; subst e; simp
  | (i, off, chunk) :: fs, ptrs, e => by
    simp only [loadFields] at e
    split at e
    · split at e
      · rename_i v hv
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨w, _, hw⟩ := Option.bind_eq_some_iff.mp hv
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · obtain ⟨rfl, c⟩ := concreteVal_some hw; exact c
        · exact loadFields_concrete hrest a ha
      · cases e
    · cases e

theorem loadFields_extends {m m' args} (ext : Mem.«extends» m m') :
    ∀ {fs ptrs}, loadFields m args fs = some ptrs → loadFields m' args fs = some ptrs
  | [], _, e => e
  | (i, off, chunk) :: fs, ptrs, e => by
    simp only [loadFields] at e ⊢
    split at e
    · rename_i b o hi
      split at e
      · rename_i v hv
        obtain ⟨w, load, hw⟩ := Option.bind_eq_some_iff.mp hv
        obtain ⟨rfl, c⟩ := concreteVal_some hw
        obtain ⟨v₂, load₂, less⟩ := Mem.loadv_extends _ _ _ _ _ _ ext load (.lessdef_refl _)
        cases less with
        | lessdef_undef => exact absurd c id
        | lessdef_refl =>
          rw [load₂]
          obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp e
          simp [hw, loadFields_extends ext hrest]
      · cases e
    · cases e

theorem inject_list_append {f} : ∀ {a a' b b' : List val}, Val.inject_list f a a' → Val.inject_list f b b' →
    Val.inject_list f (a ++ b) (a' ++ b')
  | _, _, _, _, .inject_list_nil, h => h
  | _, _, _, _, .inject_list_cons v v' _ _ hv rest, h => .inject_list_cons v v' _ _ hv (inject_list_append rest h)

theorem loadFields_inject {f m m' args args'} (inj : Mem.inject f m m')
    (h : ∀ (i : Nat) (b : block) (o : ptrofs), args[i]? = some (val.Vptr b o) → ∃ b' delta,
      f b = some (b', delta) ∧ args'[i]? = some (val.Vptr b' (Ptrofs.add o (Ptrofs.repr delta)))) :
    ∀ {fs ptrs}, loadFields m args fs = some ptrs →
      ∃ ptrs', loadFields m' args' fs = some ptrs' ∧ Val.inject_list f ptrs ptrs'
  | [], _, e => by
    simp only [loadFields, Option.some.injEq] at e; subst e; exact ⟨[], rfl, .inject_list_nil⟩
  | (i, off, chunk) :: fs, ptrs, e => by
    simp only [loadFields] at e
    split at e
    · rename_i b o hi
      obtain ⟨b₂, delta, map, hi'⟩ := h _ _ _ hi
      split at e
      · rename_i v hv
        obtain ⟨w, load, hw⟩ := Option.bind_eq_some_iff.mp hv
        obtain ⟨rfl, c⟩ := concreteVal_some hw
        obtain ⟨v₂, load₂, vinj⟩ := Mem.loadv_inject _ _ _ _ _
          (.Vptr b₂ (Ptrofs.add (Ptrofs.add o (Ptrofs.repr delta)) (Ptrofs.repr (ZArith.BinInt.Z.of_nat off))))
          _ inj load (.inject_ptr _ _ _ _ delta map (by
            rw [Ptrofs.add_assoc_proof_api, Ptrofs.add_assoc_proof_api,
              Ptrofs.add_commut_proof_api (Ptrofs.repr delta)]))
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨rest', hrest', all⟩ := loadFields_inject inj h hrest
        refine ⟨v₂ :: rest', ?_, .inject_list_cons _ _ _ _ vinj all⟩
        have c₂ : concreteVal v₂ = some v₂ := by
          cases vinj <;> first | rfl | exact absurd c id
        simp [loadFields, hi', load₂, c₂, hrest']
      · cases e
    · cases e

/-! ## Reads -/

private theorem byteOf_inject {f} {bs bs' : List memval} (h : list_forall2 (memval_inject f) bs bs') :
    ∀ {xs}, bs.mapM byteOf = some xs → bs'.mapM byteOf = some xs := by
  induction h with
  | nil => exact fun e => e
  | cons b b' hb _ ih =>
    intro xs e
    simp only [List.mapM_cons, bind, Option.bind] at e ⊢
    cases hb with
    | byte =>
      simp only [byteOf] at e ⊢
      split at e
      · cases e
      · rename_i ys hys
        rw [ih hys]
        exact e
    | fragment => simp [byteOf] at e
    | undef => simp [byteOf] at e

private theorem z_lt_len {len : Nat} (o : Z) (h : len ≠ 0) :
    ZArith.BinInt.Z.le o o ∧ ZArith.BinInt.Z.lt o (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat len)) := by
  simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.lt, ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat,
    intOfZ_zOfInt, Int.ofNat_eq_natCast]
  omega

private theorem forall2_length {P : memval → memval → Prop} {bs bs' : List memval}
    (h : list_forall2 P bs bs') : bs'.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem forall2_take {P : memval → memval → Prop} :
    ∀ (n : Nat) {bs bs' : List memval}, list_forall2 P bs bs' → list_forall2 P (bs.take n) (bs'.take n)
  | 0, _, _, _ => by simpa using list_forall2.nil _
  | _ + 1, _, _, .nil _ => by simpa using list_forall2.nil _
  | n + 1, _, _, .cons _ _ hb h => by simpa using list_forall2.cons _ _ hb (forall2_take n h)

private theorem forall2_drop {P : memval → memval → Prop} :
    ∀ (n : Nat) {bs bs' : List memval}, list_forall2 P bs bs' → list_forall2 P (bs.drop n) (bs'.drop n)
  | 0, _, _, h => by simpa using h
  | _ + 1, _, _, .nil _ => by simpa using list_forall2.nil _
  | n + 1, _, _, .cons _ _ _ h => by simpa using forall2_drop n h

private theorem readWord_inject {f} {vs vs' : List memval} (h : list_forall2 (memval_inject f) vs vs')
    {xs} (e : readWord vs = some xs) : readWord vs' = some xs := by
  have hv := decode_val_inject f vs vs' .Mint64 h
  unfold readWord at e ⊢
  rw [forall2_length h]
  generalize decode_val .Mint64 vs = d₁ at e hv
  generalize decode_val .Mint64 vs' = d₂ at hv ⊢
  cases d₁ <;> simp at e
  cases hv
  simpa using e

private theorem readWords_inject {f} : ∀ (k : Nat) {vs vs' : List memval},
    list_forall2 (memval_inject f) vs vs' → ∀ {xs}, readWords k vs = some xs → readWords k vs' = some xs
  | 0, _, _, .nil _, _, e => e
  | 0, _, _, .cons .., _, e => by simp [readWords] at e
  | k + 1, vs, vs', h, xs, e => by
    simp only [readWords] at e ⊢
    split at e
    · rename_i x rest hx hr
      rw [readWord_inject (forall2_take 8 h) hx, readWords_inject k (forall2_drop 8 h) hr]
      exact e
    · cases e

private theorem readBytes_inject {f} {wide} {bs bs' : List memval} (h : list_forall2 (memval_inject f) bs bs')
    {xs} (e : readBytes wide bs = some xs) : readBytes wide bs' = some xs := by
  unfold readBytes at e ⊢
  split at e
  · rename_i w
    simp only [w, ite_true, forall2_length h]
    exact readWords_inject _ h e
  · rename_i w
    simp only [w]
    exact byteOf_inject h e

private theorem readWords_long : ∀ {k : Nat} {vs : List memval} {xs}, readWords k vs = some xs →
    vs.length = 8 * k
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, e => by simp [readWords] at e
  | k + 1, vs, xs, e => by
    simp only [readWords] at e
    split at e
    · rename_i x rest hx hr
      have := readWords_long hr
      unfold readWord at hx
      split at hx
      · cases hx
      · rename_i len
        simp only [ne_eq, Decidable.not_not, List.length_take] at len
        simp only [List.length_drop] at this
        omega
    · cases e

theorem readAll_inject {f m m'} (inj : Mem.inject f m m') {ls ls'}
    (h : list_forall2 (LocInject f) ls ls') : ∀ {ins}, readAll m ls = some ins → readAll m' ls' = some ins := by
  induction h with
  | nil => exact fun e => e
  | cons l l' hl _ ih =>
    intro ins e
    obtain ⟨delta, map, hofs, hlen, _, hwide⟩ := hl
    simp only [readAll] at e ⊢
    rw [hlen]
    split at e
    · cases e
    rename_i nz
    simp only [nz, ite_false]
    split at e
    · cases e
    rename_i al0
    have al : Aligned l := Decidable.of_not_not al0
    split at e
    · cases e
    rename_i bs load
    have perm : Mem.perm m l.b (Ptrofs.unsigned l.ofs) Cur Readable :=
      Mem.loadbytes_range_perm _ _ _ _ _ load _ (z_lt_len _ nz)
    have shift := Mem.address_inject _ _ _ _ _ _ _ _ inj perm map
    have al' : Aligned l' := by
      intro w
      rw [hwide] at w
      obtain ⟨a8, afit⟩ := al w
      have len8 : 8 ≤ l.len := by
        split at e
        · rename_i xs rest hxs hr
          unfold readBytes at hxs
          rw [ite_eq_left_iff.mpr (fun h => absurd w h)] at hxs
          have len8 := readWords_long hxs
          have hl : bs.length = ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat l.len) :=
            Mem.loadbytes_length _ _ _ _ _ load
          have : ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat l.len) = l.len := by
            simp [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
          rw [this] at hl
          rw [hl] at len8
          omega
        · cases e
      have inRange : ∀ z : Z, intOfZ (Ptrofs.unsigned l.ofs) ≤ intOfZ z →
          intOfZ z < intOfZ (Ptrofs.unsigned l.ofs) + l.len → Mem.perm m l.b z Max Readable := by
        intro z h1 h2
        refine Mem.perm_cur_max _ _ _ _ (Mem.loadbytes_range_perm _ _ _ _ _ load z ⟨h1, ?_⟩)
        change intOfZ z < intOfZ (ZArith.BinInt.Z.add _ _)
        simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt, Int.ofNat_eq_natCast]
        omega
      obtain ⟨k, hk⟩ := inj.mi_inj.mi_align l.b l'.b delta .Mint64 (Ptrofs.unsigned l.ofs) Readable map
        (fun z hz => inRange z hz.1 (by
          have h2 := hz.2
          change intOfZ z < intOfZ (ZArith.BinInt.Z.add _ (ZArith.BinInt.Z.of_nat 8)) at h2
          simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt,
            Int.ofNat_eq_natCast] at h2
          omega))
      obtain ⟨x, hx⟩ : ∃ x : ptrofs, intOfZ (Ptrofs.unsigned x) = intOfZ (Ptrofs.unsigned l.ofs) + l.len - 1 :=
        ⟨Ptrofs.repr (zOfInt (intOfZ (Ptrofs.unsigned l.ofs) + l.len - 1)), by
          rw [NautyVerified.Word.intOfZ_Ptrofs_unsigned, NautyVerified.Word.bvp_repr, intOfZ_zOfInt,
            BitVec.toNat_ofInt]
          have h0 : 0 ≤ intOfZ (Ptrofs.unsigned l.ofs) := by
            rw [NautyVerified.Word.intOfZ_Ptrofs_unsigned]; omega
          omega⟩
      have repr := inj.mi_representable l.b l'.b delta x map
        (.inl (Mem.perm_implies _ _ _ _ _ _ (inRange _ (by omega) (by omega)) (by constructor)))
      have r3 := repr.2.2
      change intOfZ (ZArith.BinInt.Z.add _ _) ≤ intOfZ Ptrofs.max_unsigned at r3
      have mx : intOfZ Ptrofs.max_unsigned = 2 ^ 64 - 1 := by decide
      simp only [ZArith.BinInt.Z.add, intOfZ_zOfInt, hx, mx] at r3
      rw [hofs, shift, hlen]
      change intOfZ (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) delta) % 8 = 0 ∧
        intOfZ (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) delta) + l.len ≤ 2 ^ 64
      rw [hk]
      change intOfZ (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs)
          (ZArith.BinInt.Z.mul (ZArith.BinInt.Z.of_nat 8) k)) % 8 = 0 ∧ _
      rw [hk] at r3
      simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.mul, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt,
        Int.ofNat_eq_natCast] at r3 ⊢
      omega
    simp only [al', not_true_eq_false, ite_false]
    obtain ⟨bs', load', inj'⟩ := Mem.loadbytes_inject _ _ _ _ _ _ _ _ _ inj load map
    rw [hofs, shift, load']
    rw [hwide]
    split at e
    · rename_i xs rest' hxs hrest
      simp only [readBytes_inject inj' hxs, ih hrest]
      exact e
    · cases e

theorem readAll_extends {m m'} (ext : Mem.«extends» m m') :
    ∀ {ls ins}, readAll m ls = some ins → readAll m' ls = some ins
  | [], _, e => e
  | l :: ls, ins, e => by
    simp only [readAll] at e ⊢
    split at e
    · cases e
    rename_i nz
    simp only [nz, ite_false]
    split at e
    · cases e
    rename_i al0
    have al : Aligned l := Decidable.of_not_not al0
    simp only [al, not_true_eq_false, ite_false]
    split at e
    · cases e
    rename_i bs load
    obtain ⟨bs', load', less⟩ := Mem.loadbytes_extends _ _ _ _ _ _ ext load
    rw [load']
    split at e
    · rename_i xs rest' hxs hrest
      simp only [readBytes_inject (f := inject_id) less hxs, readAll_extends ext hrest]
      exact e
    · cases e

/-! ## Writes -/

private theorem lessdef_refl : ∀ bs : List memval, list_forall2 memval_lessdef bs bs
  | [] => .nil _
  | b :: bs => .cons _ _ (memval_lessdef_refl b) (lessdef_refl bs)

/-- Perms are unchanged by the writes. -/
theorem writeAll_perm : ∀ {m ls outs m'}, writeAll m ls outs = some m' →
    ∀ b ofs k p, Mem.perm m b ofs k p ↔ Mem.perm m' b ofs k p
  | _, [], [], _, e => by simp only [writeAll, Option.some.injEq] at e; subst e; exact fun _ _ _ _ => .rfl
  | m, l :: ls, out :: outs, m', e => by
    simp only [writeAll] at e
    split at e
    · split at e
      · split at e
        · rename_i m₁ hs
          intro b ofs k p
          exact ⟨fun h => (writeAll_perm e b ofs k p).mp (Mem.perm_storebytes_1 _ _ _ _ _ hs _ _ _ _ h),
            fun h => Mem.perm_storebytes_2 _ _ _ _ _ hs _ _ _ _ ((writeAll_perm e b ofs k p).mpr h)⟩
        · cases e
      · cases e
    · exact writeAll_perm e
  | _, [], _ :: _, _, e => by simp [writeAll] at e
  | _, _ :: _, [], _, e => by simp [writeAll] at e

theorem writeAll_valid : ∀ {m ls outs m'}, writeAll m ls outs = some m' →
    ∀ b, Mem.valid_block m b → Mem.valid_block m' b
  | _, [], [], _, e => by simp only [writeAll, Option.some.injEq] at e; subst e; exact fun _ h => h
  | m, l :: ls, out :: outs, m', e => by
    simp only [writeAll] at e
    split at e
    · split at e
      · split at e
        · rename_i m₁ hs
          exact fun b h => writeAll_valid e b (Mem.storebytes_valid_block_1 _ _ _ _ _ hs b h)
        · cases e
      · cases e
    · exact writeAll_valid e
  | _, [], _ :: _, _, e => by simp [writeAll] at e
  | _, _ :: _, [], _, e => by simp [writeAll] at e

/-- The writes change only locations the entry memory `m₀` makes writable, at
offsets inside the written regions. -/
theorem writeAll_unchanged (P : block → Z → Prop) (m₀ : mem) :
    ∀ {m ls outs m'}, (∀ b ofs k p, Mem.perm m₀ b ofs k p ↔ Mem.perm m b ofs k p) →
      writeAll m ls outs = some m' →
      (∀ l ∈ ls, l.writes = true → ∀ i, ZArith.BinInt.Z.le (Ptrofs.unsigned l.ofs) i →
        ZArith.BinInt.Z.lt i (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len)) →
        Mem.perm m₀ l.b i Cur Writable → ¬ P l.b i) →
      Mem.unchanged_on P m m'
  | _, [], [], _, _, e, _ => by
    simp only [writeAll, Option.some.injEq] at e; subst e; exact Mem.unchanged_on_refl _ _
  | m, l :: ls, out :: outs, m', same, e, outside => by
    simp only [writeAll] at e
    split at e
    · rename_i w
      split at e
      · rename_i len
        split at e
        · rename_i m₁ hs
          have same₁ : ∀ b ofs k p, Mem.perm m₀ b ofs k p ↔ Mem.perm m₁ b ofs k p := fun b ofs k p =>
            ⟨fun h => Mem.perm_storebytes_1 _ _ _ _ _ hs _ _ _ _ ((same b ofs k p).mp h),
              fun h => (same b ofs k p).mpr (Mem.perm_storebytes_2 _ _ _ _ _ hs _ _ _ _ h)⟩
          refine Mem.unchanged_on_trans _ _ _ _
            (Mem.storebytes_unchanged_on _ _ _ _ _ _ hs fun i hi => ?_)
            (writeAll_unchanged P m₀ same₁ e fun l' h => outside l' (by simp [h]))
          have hw := Mem.storebytes_range_perm _ _ _ _ _ hs i hi
          rw [List.length_map, len] at hi
          exact outside l (by simp) w i hi.1 hi.2 ((same _ _ _ _).mpr hw)
        · cases e
      · cases e
    · exact writeAll_unchanged P m₀ same e fun l' h => outside l' (by simp [h])
  | _, [], _ :: _, _, _, e, _ => by simp [writeAll] at e
  | _, _ :: _, [], _, _, e, _ => by simp [writeAll] at e

theorem writeAll_extends {m₁ m₂} (ext : Mem.«extends» m₁ m₂) :
    ∀ {ls outs n₁}, writeAll m₁ ls outs = some n₁ →
      ∃ n₂, writeAll m₂ ls outs = some n₂ ∧ Mem.«extends» n₁ n₂
  | [], [], _, e => by
    simp only [writeAll, Option.some.injEq] at e; subst e; exact ⟨m₂, rfl, ext⟩
  | l :: ls, out :: outs, n₁, e => by
    simp only [writeAll] at e ⊢
    split at e
    · rename_i w
      split at e
      · rename_i len
        simp only [w, len, ite_true]
        split at e
        · rename_i k₁ hs
          obtain ⟨k₂, hs₂, ext₂⟩ := Mem.storebytes_within_extends _ _ _ _ _ _ _ ext hs
            (lessdef_refl _)
          rw [hs₂]
          exact writeAll_extends ext₂ e
        · cases e
      · cases e
    · rename_i w
      simp only [w]
      exact writeAll_extends ext e
  | [], _ :: _, _, e => by simp [writeAll] at e
  | _ :: _, [], _, e => by simp [writeAll] at e

private theorem bytes_inject (f : Val.meminj) :
    ∀ out : List byte, list_forall2 (memval_inject f) (out.map .Byte) (out.map .Byte)
  | [] => .nil _
  | x :: xs => .cons _ _ (.byte f x) (bytes_inject f xs)

/-- Every written region is writable in the entry memory. -/
theorem writeAll_writable : ∀ {m ls outs m'}, writeAll m ls outs = some m' →
    ∀ l ∈ ls, l.writes = true → Mem.range_perm m l.b (Ptrofs.unsigned l.ofs)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len)) Cur Writable
  | _, [], [], _, _ => by simp
  | m, l :: ls, out :: outs, m', e => by
    simp only [writeAll] at e
    intro l' mem w'
    simp only [List.mem_cons] at mem
    split at e
    · split at e
      · rename_i len
        split at e
        · rename_i m₁ hs
          rcases mem with rfl | mem
          · have r := Mem.storebytes_range_perm _ _ _ _ _ hs
            rw [List.length_map, len] at r
            exact r
          · intro i hi
            exact Mem.perm_storebytes_2 _ _ _ _ _ hs _ _ _ _ (writeAll_writable e l' mem w' i hi)
        · cases e
      · cases e
    · rename_i w
      rcases mem with rfl | mem
      · exact absurd w' w
      · exact writeAll_writable e l' mem w'
  | _, [], _ :: _, _, e => by simp [writeAll] at e
  | _, _ :: _, [], _, e => by simp [writeAll] at e

theorem readAll_nonzero : ∀ {m ls ins}, readAll m ls = some ins → ∀ l ∈ ls, l.len ≠ 0
  | _, [], _, _ => by simp
  | m, l :: ls, ins, e => by
    simp only [readAll] at e
    split at e
    · cases e
    rename_i nz
    split at e
    · cases e
    split at e
    · cases e
    split at e
    · rename_i hrest
      intro l' mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact nz
      · exact readAll_nonzero hrest l' mem
    · cases e

theorem writeAll_inject {f} {ls ls'} (h : list_forall2 (LocInject f) ls ls') :
    ∀ {m₁ m₂ outs n₁}, Mem.inject f m₁ m₂ → (∀ l ∈ ls, l.len ≠ 0) → writeAll m₁ ls outs = some n₁ →
      ∃ n₂, writeAll m₂ ls' outs = some n₂ ∧ Mem.inject f n₁ n₂ := by
  induction h with
  | nil =>
    intro m₁ m₂ outs n₁ inj _ e
    cases outs with
    | nil => simp only [writeAll, Option.some.injEq] at e; subst e; exact ⟨m₂, rfl, inj⟩
    | cons => simp [writeAll] at e
  | cons l l' hl _ ih =>
    intro m₁ m₂ outs n₁ inj nz e
    obtain ⟨delta, map, hofs, hlen, hw, -⟩ := hl
    cases outs with
    | nil => simp [writeAll] at e
    | cons out outs =>
    simp only [writeAll] at e ⊢
    rw [hw, hlen]
    split at e
    · rename_i w
      split at e
      · rename_i len
        simp only [w, len, ite_true]
        split at e
        · rename_i k₁ hs
          have pos : l.len ≠ 0 := nz l (by simp)
          have perm : Mem.perm m₁ l.b (Ptrofs.unsigned l.ofs) Cur Writable := by
            apply Mem.storebytes_range_perm _ _ _ _ _ hs
            rw [List.length_map, len]
            exact z_lt_len _ pos
          obtain ⟨k₂, hs₂, inj₂⟩ := Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ inj hs map
            (bytes_inject f out)
          rw [hofs, Mem.address_inject _ _ _ _ _ _ _ _ inj perm map, hs₂]
          exact ih inj₂ (fun l h => nz l (by simp [h])) e
        · cases e
      · cases e
    · rename_i w
      simp only [w]
      exact ih inj (fun l h => nz l (by simp [h])) e

theorem forall2_right {P : Loc → Loc → Prop} {ls ls'} (h : list_forall2 P ls ls') :
    ∀ l' ∈ ls', ∃ l ∈ ls, P l l' := by
  induction h with
  | nil => simp
  | cons l l' hl _ ih =>
    intro x mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨l, by simp, hl⟩
    · obtain ⟨y, my, hy⟩ := ih x mem
      exact ⟨y, by simp [my], hy⟩

theorem forall2_left {P : Loc → Loc → Prop} {ls ls'} (h : list_forall2 P ls ls') :
    ∀ l ∈ ls, ∃ l' ∈ ls', P l l' := by
  induction h with
  | nil => simp
  | cons l l' hl _ ih =>
    intro x mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨l', by simp, hl⟩
    · obtain ⟨y, my, hy⟩ := ih x mem
      exact ⟨y, by simp [my], hy⟩

/-! ## Disjointness under injections -/

/-- Every byte of `l` is currently readable, and `l` is nonempty. -/
def Held (m : mem) (l : Loc) : Prop :=
  l.len ≠ 0 ∧ ∀ z : Z, intOfZ (Ptrofs.unsigned l.ofs) ≤ intOfZ z →
    intOfZ z < intOfZ (Ptrofs.unsigned l.ofs) + l.len → Mem.perm m l.b z Cur Readable

private theorem z_bounds {lo z : Z} {len : Nat} (h1 : intOfZ lo ≤ intOfZ z)
    (h2 : intOfZ z < intOfZ lo + len) :
    ZArith.BinInt.Z.le lo z ∧ ZArith.BinInt.Z.lt z (ZArith.BinInt.Z.add lo (ZArith.BinInt.Z.of_nat len)) := by
  simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.lt, ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat,
    intOfZ_zOfInt, Int.ofNat_eq_natCast]
  omega

theorem apart_inject {f m m'} (inj : Mem.inject f m m') {l x l' x' : Loc} (hl : Held m l)
    (hx : Held m x) (a : Apart l x) (il : LocInject f l l') (ix : LocInject f x x') : Apart l' x' := by
  obtain ⟨δ₁, map₁, ofs₁, len₁, _⟩ := il
  obtain ⟨δ₂, map₂, ofs₂, len₂, _⟩ := ix
  have base {k : Loc} {k' : Loc} {δ} (hk : Held m k) (map : f k.b = some (k'.b, δ))
      (ofs : k'.ofs = Ptrofs.add k.ofs (Ptrofs.repr δ)) :
      intOfZ (Ptrofs.unsigned k'.ofs) = intOfZ (Ptrofs.unsigned k.ofs) + intOfZ δ := by
    have perm := hk.2 (Ptrofs.unsigned k.ofs) (Int.le_refl _) (by have := hk.1; omega)
    rw [ofs, Mem.address_inject _ _ _ _ _ _ _ _ inj perm map]
    exact intOfZ_zOfInt _
  have b₁ := base hl map₁ ofs₁
  have b₂ := base hx map₂ ofs₂
  unfold Apart at a ⊢
  by_cases hb : l'.b = x'.b
  · right
    rw [len₁, len₂]
    by_cases hbx : l.b = x.b
    · rw [hbx, map₂] at map₁
      simp only [Option.some.injEq, Prod.mk.injEq] at map₁
      obtain ⟨-, rfl⟩ := map₁
      rcases a with a | a
      · exact absurd hbx a
      · omega
    · apply Classical.byContradiction
      intro ov
      have n₁ := hl.1
      have n₂ := hx.1
      have p₁ := hl.2 (zOfInt (max (intOfZ (Ptrofs.unsigned l'.ofs)) (intOfZ (Ptrofs.unsigned x'.ofs)) - intOfZ δ₁))
        (by rw [intOfZ_zOfInt]; omega) (by rw [intOfZ_zOfInt]; omega)
      have p₂ := hx.2 (zOfInt (max (intOfZ (Ptrofs.unsigned l'.ofs)) (intOfZ (Ptrofs.unsigned x'.ofs)) - intOfZ δ₂))
        (by rw [intOfZ_zOfInt]; omega) (by rw [intOfZ_zOfInt]; omega)
      rcases inj.mi_no_overlap _ _ _ _ _ _ _ _ hbx map₁ map₂
          (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ p₁ (perm_any_N _)))
          (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ p₂ (perm_any_N _))) with h | h
      · exact h hb
      · apply h
        apply intOfZ_injective
        simp only [ZArith.BinInt.Z.add, intOfZ_zOfInt]
        omega
  · exact .inl hb

theorem disjoint_inject {f m m'} (inj : Mem.inject f m m') {ls ls'}
    (h : list_forall2 (LocInject f) ls ls') (held : ∀ l ∈ ls, Held m l) (d : Disjoint ls) :
    Disjoint ls' := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons l l' hl rest ih =>
    rw [Disjoint, List.pairwise_cons] at d ⊢
    refine ⟨fun x' mem' => ?_, ih (fun k hk => held k (by simp [hk])) d.2⟩
    obtain ⟨x, mem, hx⟩ := forall2_right rest x' mem'
    exact apart_inject inj (held l (by simp)) (held x (by simp [mem])) (d.1 x mem) hl hx

theorem readAll_held {m} : ∀ {ls ins}, readAll m ls = some ins → ∀ l ∈ ls, Held m l
  | [], _, _ => by simp
  | l :: ls, ins, e => by
    simp only [readAll] at e
    split at e
    · cases e
    rename_i nz
    split at e
    · cases e
    split at e
    · cases e
    rename_i bs load
    split at e
    · rename_i _ rest _ hrest
      intro k mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨nz, fun z h1 h2 => Mem.loadbytes_range_perm _ _ _ _ _ load _ (z_bounds h1 h2)⟩
      · exact readAll_held hrest k mem
    · cases e

theorem loadFields_held {m args} : ∀ {fs ptrs}, loadFields m args fs = some ptrs →
    ∀ l ∈ fieldLocs args fs, Held m l
  | [], _, _ => by simp [fieldLocs]
  | (i, off, chunk) :: fs, ptrs, e => by
    simp only [loadFields] at e
    split at e
    · rename_i b o hi
      split at e
      · rename_i v hv
        obtain ⟨w, load, _⟩ := Option.bind_eq_some_iff.mp hv
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp e
        intro l mem
        simp only [fieldLocs, hi, List.mem_cons] at mem
        rcases mem with rfl | mem
        · have acc := (Mem.load_valid_access _ _ _ _ _ load).1
          refine ⟨?_, fun z h1 h2 => acc z ?_⟩
          · show size_chunk_nat chunk ≠ 0
            cases chunk <;> decide
          · have hs : size_chunk chunk = ZArith.BinInt.Z.of_nat (size_chunk_nat chunk) := by
              cases chunk <;> rfl
            rw [hs]
            exact z_bounds h1 h2
        · exact loadFields_held hrest l mem
      · cases e
    · cases e

theorem fieldLocs_inject {f m args args'}
    (h : ∀ (i : Nat) (b : block) (o : ptrofs), args[i]? = some (val.Vptr b o) → ∃ b' delta,
      f b = some (b', delta) ∧ args'[i]? = some (val.Vptr b' (Ptrofs.add o (Ptrofs.repr delta)))) :
    ∀ {fs ptrs}, loadFields m args fs = some ptrs →
      list_forall2 (LocInject f) (fieldLocs args fs) (fieldLocs args' fs)
  | [], _, _ => .nil _
  | (i, off, chunk) :: fs, ptrs, e => by
    simp only [loadFields] at e
    split at e
    · rename_i b o hi
      obtain ⟨b', delta, map, hi'⟩ := h _ _ _ hi
      split at e
      · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp e
        simp only [fieldLocs, hi, hi']
        refine .cons _ _ ⟨delta, map, ?_, rfl, rfl, rfl⟩ (fieldLocs_inject h hrest)
        simp only [Ptrofs.add_assoc_proof_api, Ptrofs.add_commut_proof_api (Ptrofs.repr delta)]
      · cases e
    · cases e

theorem forall2_append {P : Loc → Loc → Prop} : ∀ {a a' b b' : List Loc}, list_forall2 P a a' →
    list_forall2 P b b' → list_forall2 P (a ++ b) (a' ++ b')
  | _, _, _, _, .nil _, h => h
  | _, _, _, _, .cons x x' hx rest, h => .cons x x' hx (forall2_append rest h)

private theorem scalar_inject {S : Spec} {vs ins res outs} (f : Val.meminj)
    (h : S.run vs ins = some (res, outs)) : Val.inject f res res := by
  rcases S.scalar h with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact .inject_int n
  · exact .inject_long n

/-- CompCert's external-call laws hold for every footprint call. -/
theorem properties (S : Spec) : extcall_properties (Sem S) S.sg where
  ec_well_typed := by
    intro _ _ _ _ _ _ h
    cases h with | exec _ _ _ _ _ _ _ _ _ _ _ _ _ _ ran _ => exact S.typed ran
  ec_symbols_preserved := by
    intro _ _ _ _ _ _ _ _ h
    cases h with
    | exec _ _ _ _ _ _ _ _ _ c fe l d r ran w => exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w
  ec_valid_block := by
    intro _ _ _ _ _ _ b h hb
    cases h with | exec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w => exact writeAll_valid w b hb
  ec_max_perm := by
    intro _ _ _ _ _ _ b ofs p h _ hp
    cases h with | exec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w => exact (writeAll_perm w b ofs Max p).mpr hp
  ec_readonly := by
    intro _ _ m₁ _ _ m₂ b ofs n bytes h hb load ro
    cases h with
    | exec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w =>
      refine unchanged_on_readonly m₁ m₂ b ofs n bytes ?_ hb load ro
      exact writeAll_unchanged _ m₁ (fun _ _ _ _ => .rfl) w
        fun _ _ _ i _ _ perm nw => nw (Mem.perm_cur_max _ _ _ _ perm)
  ec_mem_extends := by
    intro _ args m₁ _ res m₂ m₁' args' h ext less
    cases h with
    | exec _ _ _ ptrs locs ins _ outs _ c fetched located d read ran w =>
      obtain rfl := lessdef_concrete less c
      obtain ⟨n₂, w₂, ext₂⟩ := writeAll_extends ext w
      refine ⟨res, n₂, .exec _ _ _ _ _ _ _ _ _ c (loadFields_extends ext fetched) located d
        (readAll_extends ext read) ran w₂,
        .lessdef_refl _, ext₂, ?_⟩
      refine writeAll_unchanged _ m₁' (fun _ _ _ _ => .rfl) w₂ fun l mem wr i lo hi _ out => out ?_
      exact Mem.perm_cur_max _ _ _ _
        (Mem.perm_implies _ _ _ _ _ _ (writeAll_writable w l mem wr i ⟨lo, hi⟩) (perm_any_N _))
  ec_mem_inject := by
    intro _ _ args m₁ _ res m₂ f m₁' args' _ h inj vals
    cases h with
    | exec _ _ _ fs locs ins _ outs _ c fetched located d read ran w =>
      obtain ⟨views, c', ptrs⟩ := inject_concrete vals c
      obtain ⟨fs', fetched', fsinj⟩ := loadFields_inject inj ptrs fetched
      have call : ∀ a ∈ args ++ fs, Concrete a := fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · exact c a ha
        · exact loadFields_concrete fetched a ha
      obtain ⟨views₂, _, ptrs₂⟩ := inject_concrete (inject_list_append vals fsinj) call
      obtain ⟨locs', located', all⟩ := locate_inject ptrs₂ located
      have nz := readAll_nonzero read
      obtain ⟨n₂, w₂, inj₂⟩ := writeAll_inject all inj nz w
      refine ⟨f, res, n₂, .exec _ _ _ _ _ _ _ _ _ c' fetched' (by rw [views₂]; exact located')
          (disjoint_inject inj (forall2_append (fieldLocs_inject ptrs fetched) all)
            (fun l hl => by
              rcases List.mem_append.mp hl with hl | hl
              · exact loadFields_held fetched l hl
              · exact readAll_held read l hl) d)
          (readAll_inject inj all read) (by rw [views₂]; exact ran) w₂,
        scalar_inject f ran, inj₂, ?_, ?_, fun _ _ _ h => h, fun _ _ _ h h' => by simp_all⟩
      · refine writeAll_unchanged _ m₁ (fun _ _ _ _ => .rfl) w fun l mem _ _ _ _ _ unmapped => ?_
        obtain ⟨l', _, delta, map, _⟩ := forall2_left all l mem
        change f l.b = none at unmapped
        rw [unmapped] at map
        cases map
      · refine writeAll_unchanged _ m₁' (fun _ _ _ _ => .rfl) w₂ fun l' mem' wr' i lo hi _ out => ?_
        obtain ⟨l, mem, delta, map, hofs, hlen, hw, -⟩ := forall2_right all l' mem'
        have wr : l.writes = true := hw ▸ wr'
        have range := writeAll_writable w l mem wr
        have base := Mem.address_inject _ _ _ _ _ _ _ _ inj (range _ (z_lt_len _ (nz l mem))) map
        have base' : intOfZ (Ptrofs.unsigned l'.ofs) = intOfZ (Ptrofs.unsigned l.ofs) + intOfZ delta := by
          rw [hofs, base]; exact intOfZ_zOfInt _
        have sub : intOfZ (ZArith.BinInt.Z.sub i delta) = intOfZ i - intOfZ delta := intOfZ_zOfInt _
        have bounds : ZArith.BinInt.Z.le (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.sub i delta) ∧
            ZArith.BinInt.Z.lt (ZArith.BinInt.Z.sub i delta)
              (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len)) := by
          simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.lt, ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat,
            intOfZ_zOfInt, Int.ofNat_eq_natCast, sub] at lo hi ⊢
          rw [hlen] at hi
          omega
        exact out l.b delta map
          (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (range _ bounds) (perm_any_N _)))
  ec_trace_length := by
    intro _ _ _ _ _ _ h
    cases h
    exact Nat.zero_le _
  ec_receptive := by
    intro _ _ _ _ _ _ _ h traces
    cases h with
    | exec _ _ _ _ _ _ _ _ _ c fe l d r ran w =>
      cases traces
      exact ⟨_, _, .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w⟩
  ec_determ := by
    intro _ _ _ _ _ _ _ _ _ h h'
    cases h with
    | exec _ _ _ _ _ _ _ _ _ _ fe l _ r ran w =>
      cases h' with
      | exec _ _ _ _ _ _ _ _ _ _ fe' l' _ r' ran' w' =>
        rw [fe] at fe'; cases fe'
        rw [l] at l'; cases l'
        rw [r] at r'; cases r'
        rw [ran] at ran'; cases ran'
        rw [w] at w'; cases w'
        exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

end NautyVerified.Hybrid.Footprint
