import NautyVerified.Proofs.RefineCells.Cells

/-!
# From the footprint premises to the model state

The footprint premises (`loadFields`, `locate`, `readAll`, `callRun`) taken apart
one entry at a time, and the scalar conversions the prologue needs.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Hybrid.Footprint
open NautyVerified.RefineCells (Par St)

theorem loadFields_cons {m : mem} {args : List val} {i off : Nat} {ch : memory_chunk}
    {fs : List (Nat × Nat × memory_chunk)} {ptrs : List val}
    (h : loadFields m args ((i, off, ch) :: fs) = some ptrs) :
    ∃ b o v rest, args[i]? = some (.Vptr b o) ∧
      (Mem.loadv ch m (.Vptr b (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat off))))).bind
        concreteVal = some v ∧ loadFields m args fs = some rest ∧ ptrs = v :: rest := by
  simp only [loadFields] at h
  split at h
  · rename_i b o hb
    split at h
    · rename_i v hv
      cases hr : loadFields m args fs with
      | none => rw [hr] at h; cases h
      | some rest => rw [hr] at h; exact ⟨b, o, v, rest, hb, hv, rfl, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem locate_cons {args : List val} {r : Region} {rs : List Region} {locs : List Loc}
    (h : locate args (r :: rs) = some locs) :
    ∃ b o rest, args[r.arg]? = some (.Vptr b o) ∧ locate args rs = some rest ∧
      locs = ⟨b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat r.off)), r.len, r.writes, r.wide⟩ :: rest := by
  simp only [locate] at h
  split at h
  · rename_i b o hb
    cases hr : locate args rs with
    | none => rw [hr] at h; cases h
    | some rest => rw [hr] at h; exact ⟨b, o, rest, hb, rfl, (Option.some.inj h).symm⟩
  · cases h

theorem readAll_cons {m : mem} {l : Loc} {ls : List Loc} {ins : List (List byte)}
    (h : readAll m (l :: ls) = some ins) :
    ∃ bs xs rest, l.len ≠ 0 ∧ Aligned l ∧
      Mem.loadbytes m l.b (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len) = some bs ∧
      readBytes l.wide bs = some xs ∧ readAll m ls = some rest ∧ ins = xs :: rest := by
  simp only [readAll] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h0 ha
  split at h
  · cases h
  rename_i bs hbs
  split at h
  · rename_i xs rest hx hr
    exact ⟨bs, xs, rest, h0, by simpa using ha, hbs, hx, hr, (Option.some.inj h).symm⟩
  · cases h

theorem ir_signed (x : Lib.Integers.int) : ir (intOfZ (Lib.Integers.Int.signed x)) = x := by
  apply bv32_inj.1
  rw [bv32_ir, intOfZ_Int_signed, BitVec.ofInt_toInt]

theorem lr_signed (x : Lib.Integers.int64) : lr (intOfZ (Lib.Integers.Int64.signed x)) = x := by
  apply bv64_inj.1
  rw [bv64_repr, intOfZ_zOfInt, intOfZ_Int64_signed, BitVec.ofInt_toInt]

theorem view_some {v w : val} (h : some (view v) = some w) (hw : ∀ b o, w ≠ .Vptr b o)
    (hu : w ≠ .Vundef) : v = w := by
  cases v <;> simp [view] at h <;> first | exact h | (subst h; exact absurd rfl hu)

theorem add_repr0 (o : ptrofs) : Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)) = o := by
  apply bvp_inj.1
  rw [bvp_add, bvp_repr]
  simp

theorem bind_concrete {o : Option val} {v : val} (h : o.bind concreteVal = some v) : o = some v := by
  cases o with
  | none => cases h
  | some u => cases u <;> simp [concreteVal] at h <;> simp [h]

theorem concreteVal_some {v w : val} (h : concreteVal v = some w) : w = v := by
  cases v <;> simp [concreteVal] at h <;> exact h.symm

theorem va_of_range {m : mem} {b : block} {lo : Z} {L : Nat}
    (hr : Mem.range_perm m b lo (ZArith.BinInt.Z.add lo (ZArith.BinInt.Z.of_nat L)) Cur Writable)
    {chunk : memory_chunk} {o : Int} (h1 : intOfZ lo ≤ o) (h2 : o + csize chunk ≤ intOfZ lo + L)
    (hal : intOfZ (align_chunk chunk) ∣ o) : Mem.valid_access m chunk b (zOfInt o) .Writable := by
  refine ⟨fun z hz => hr z ?_, zdivide_of (by rw [intOfZ_zOfInt]; exact hal)⟩
  simp only [Z_le_iff, Z_lt_iff, intOfZ_add, intOfZ_zOfInt, zofNat] at hz ⊢
  simp only [csize] at h2
  omega

theorem arr32_entry {m : mem} {b : block} {o : ptrofs} {n : Nat} {bs : List memval} {xs : List byte}
    (hlb : Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (4 * n)) = some bs)
    (hrb : readBytes false bs = some xs) (hal : (4 : Int) ∣ base o) (hfit : base o + (4 * n : Nat) < 2 ^ 64)
    (hperm : Mem.range_perm m b (Ptrofs.unsigned o)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (4 * n))) Cur Writable) :
    ArrayAt m .Mint32 b (base o) (I32 (RefineCells.intAt (xs.map RefineCells.byteNat))) n := by
  have hbs := mapM_byteOf_some hrb
  subst hbs
  have hl' : Mem.loadbytes m b (zOfInt (base o)) (zOfInt (4 * n : Nat)) = some (xs.map .Byte) := by
    rw [show zOfInt (base o) = Ptrofs.unsigned o from zOfInt_intOfZ _, ← zofNat]; exact hlb
  have c4 : csize .Mint32 = 4 := rfl
  refine ⟨base_nonneg o, by rw [c4]; push_cast at hfit; omega, fun i hi => ?_, fun i hi => ?_⟩
  · have := int_loads hl' hal i hi
    simp only [elemOfs, c4]
    exact this
  · have hr := hperm
    rw [show Ptrofs.unsigned o = zOfInt (base o) from (zOfInt_intOfZ _).symm] at hr
    refine va_of_range hr (by rw [intOfZ_zOfInt, c4]; omega) (by rw [intOfZ_zOfInt, c4]; omega) ?_
    show (4 : Int) ∣ _
    rw [c4]
    exact Int.dvd_add hal (Int.dvd_mul_right 4 _)

theorem ro_entry {m : mem} {b : block} {o : ptrofs} {K : Nat} {bs : List memval} {xs : List byte}
    (hlb : Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (8 * K)) = some bs)
    (hrb : readBytes true bs = some xs) (hal : (8 : Int) ∣ base o) (hfit : base o + (8 * K : Nat) < 2 ^ 64) :
    RO m b (base o) (RefineCells.wordAt (xs.map RefineCells.byteNat)) K := by
  have hl' : Mem.loadbytes m b (zOfInt (base o)) (zOfInt (8 * K : Nat)) = some bs := by
    rw [show zOfInt (base o) = Ptrofs.unsigned o from zOfInt_intOfZ _, ← zofNat]; exact hlb
  have hlen : bs.length = ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat (8 * K)) :=
    Mem.loadbytes_length _ _ _ _ _ hlb
  have hK : bs.length / 8 = K := by
    have : ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat (8 * K)) = 8 * K := by
      simp [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]; omega
    rw [hlen, this]; omega
  simp only [readBytes, ite_true, hK] at hrb
  refine ⟨base_nonneg o, by push_cast at hfit; omega, fun k hk => ?_⟩
  have := wide_loads hl' hrb hal k hk
  exact this

theorem act_entry {m : mem} {b : block} {o : ptrofs} {M : Nat} {bs : List memval} {xs ys : List byte}
    (hlb : Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (8 * M)) = some bs)
    (hrb : readBytes true bs = some xs)
    (hys : Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (8 * M)) = some (ys.map .Byte))
    (hal : (8 : Int) ∣ base o) (hfit : base o + (8 * M : Nat) < 2 ^ 64)
    (hperm : Mem.range_perm m b (Ptrofs.unsigned o)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (8 * M))) Cur Writable) :
    ArrayAt m .Mint64 b (base o) (W64 (RefineCells.wordAt (xs.map RefineCells.byteNat))) M ∧
    ∀ k < M, Mem.loadbytes m b (elemOfs .Mint64 (base o) k) (zOfInt 8) =
      some (toMem (RefineCells.leBytes 8 (RefineCells.wordAt (xs.map RefineCells.byteNat) k).toNat)) := by
  have hro := ro_entry hlb hrb hal hfit
  have c8 : csize .Mint64 = 8 := rfl
  have hr := hperm
  rw [show Ptrofs.unsigned o = zOfInt (base o) from (zOfInt_intOfZ _).symm] at hr
  have hl' : Mem.loadbytes m b (zOfInt (base o)) (zOfInt (8 * M : Nat)) = some (ys.map .Byte) := by
    rw [show zOfInt (base o) = Ptrofs.unsigned o from zOfInt_intOfZ _, ← zofNat]; exact hys
  have hlen : (ys.map memval.Byte).length = ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat (8 * M)) :=
    Mem.loadbytes_length _ _ _ _ _ hys
  have hlen' : ys.length = 8 * M := by
    have : ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat (8 * M)) = 8 * M := by
      simp [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]; omega
    rw [this, List.length_map] at hlen; exact hlen
  refine ⟨⟨hro.base_nonneg, by rw [c8]; exact hro.fits, hro.load, fun i hi => ?_⟩, fun k hk => ?_⟩
  · refine va_of_range hr (by rw [intOfZ_zOfInt, c8]; omega) (by rw [intOfZ_zOfInt, c8]; omega) ?_
    show (8 : Int) ∣ _
    rw [c8]
    exact Int.dvd_add hal (Int.dvd_mul_right 8 _)
  · have hs := loadbytes_sub hl' (s := 8 * k) (k := 8) (by omega)
    rw [← toMem_map_byteNat, toMem_drop_take] at hs
    generalize hl8 : ((ys.map RefineCells.byteNat).drop (8 * k)).take 8 = l8 at hs
    have hl8len : l8.length = 8 := by rw [← hl8]; simp; omega
    have hl8lt : ∀ x ∈ l8, x < 256 := fun x hx => by
      rw [← hl8] at hx
      exact bytes_lt_of ys x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hs' : Mem.loadbytes m b (elemOfs .Mint64 (base o) k) (size_chunk .Mint64) = some (toMem l8) := by
      simp only [elemOfs, c8]
      rw [show zOfInt (base o + 8 * (k : Int)) = zOfInt (base o + ((8 * k : Nat) : Int)) by push_cast; rfl]
      exact hs
    have hld := load64_of_bytes hl8lt hs' (zdivide_of (by
      rw [intOfZ_zOfInt]; show (8 : Int) ∣ _; rw [c8]; exact Int.dvd_add hal (Int.dvd_mul_right 8 _)))
    rw [hro.load k hk] at hld
    simp only [Option.some.injEq, val.Vlong.injEq] at hld
    have hb := congrArg bv64 hld
    simp only [bv64_repr, intOfZ_zOfInt, BitVec.ofInt_natCast, bv64_w2l] at hb
    have hlt := le_lt l8 hl8lt
    rw [hl8len] at hlt
    have e : (RefineCells.wordAt (xs.map RefineCells.byteNat) k).toNat = RefineCells.le l8 := by
      have := congrArg BitVec.toNat hb
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _),
        Nat.mod_eq_of_lt (by simpa using hlt)] at this
      exact this
    rw [e, ← hl8len, leBytes_le l8 hl8lt]
    rw [show zOfInt 8 = size_chunk .Mint64 from rfl]
    exact hs'
  
theorem intAt_inInt {bs : List Nat} (hb : ∀ x ∈ bs, x < 256) (i : Nat) : InInt (RefineCells.intAt bs i) := by
  unfold RefineCells.intAt
  dsimp only
  have h1 := le_lt ((bs.drop (4 * i)).take 4) (fun x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
  have h2 : ((bs.drop (4 * i)).take 4).length ≤ 4 := List.length_take_le _ _
  have h3 : (256 : Nat) ^ ((bs.drop (4 * i)).take 4).length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) h2
  generalize RefineCells.le ((bs.drop (4 * i)).take 4) = u at h1
  split <;> constructor <;> omega

/-- The field offset `k` of the struct. -/
abbrev fofs (k : Nat) : ptrofs := Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat k))

theorem fofs_unsigned {k : Nat} (hk : k < 2 ^ 64) : Ptrofs.unsigned (fofs k) = zOfInt k := by
  apply intOfZ_injective
  rw [intOfZ_Ptrofs_unsigned, bvp_add, bvp_zero, bvp_repr, intOfZ_zOfInt, zofNat, intOfZ_zOfInt]
  simp [Nat.mod_eq_of_lt hk]

/-- The field offset `k` of a struct at offset `o`; `fofs k` is `fo Ptrofs.zero k`. -/
abbrev fo (o : ptrofs) (k : Nat) : ptrofs := Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat k))

theorem fo_unsigned {o : ptrofs} {k : Nat} (hk : base o + k < 2 ^ 64) :
    Ptrofs.unsigned (fo o k) = zOfInt (base o + k) := by
  rw [← base_add_nat hk]; exact (zOfInt_intOfZ _).symm

theorem cont_int {m : mem} {b : block} {o : ptrofs} {f : Nat → Int} {n : Nat}
    (h : ArrayAt m .Mint32 b (base o) (I32 f) n) :
    Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (4 * n)) =
      some (((RefineCells.ints f n).map RefineCells.natByte).map .Byte) := by
  have := bytes_of_ints h
  rw [show zOfInt (base o) = Ptrofs.unsigned o from zOfInt_intOfZ _, ← zofNat, toMem_eq] at this
  exact this

theorem cont_words {m : mem} {b : block} {o : ptrofs} {f : Nat → BitVec 64} {M : Nat}
    (h : ∀ k < M, Mem.loadbytes m b (elemOfs .Mint64 (base o) k) (zOfInt 8) =
      some (toMem (RefineCells.leBytes 8 (f k).toNat))) :
    Mem.loadbytes m b (Ptrofs.unsigned o) (ZArith.BinInt.Z.of_nat (8 * M)) =
      some (((RefineCells.words f M).map RefineCells.natByte).map .Byte) := by
  have := bytes_of_words (b := b) (base := base o) (f := f) (M := M) h
  rw [show zOfInt (base o) = Ptrofs.unsigned o from zOfInt_intOfZ _, ← zofNat, toMem_eq] at this
  exact this

/-- What the footprint premises give the C proof. -/
structure Start (C : Ctx) (s sF : St) : Prop where
  memOk : MemOk C C.m0 s
  dims : Dims C.P
  inv : Inv C.P s
  lev : InInt C.P.level
  cells : RefineCells.cells C.P (C.P.n + 1) 0 0 s = some sF
  f0 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fo C.os 0)) = some (.Vptr C.bg C.og)
  f1 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fo C.os 8)) = some (.Vptr C.blab C.olab)
  f2 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fo C.os 16)) = some (.Vptr C.bptn C.optn)
  f3 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fo C.os 24)) = some (.Vptr C.bnc C.onc)
  f4 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fo C.os 32)) = some (.Vptr C.bcnt C.ocnt)
  f5 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fo C.os 40)) = some (.Vptr C.bact C.oact)
  f6 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fo C.os 48)) = some (.Vptr C.bws C.ows)
  f7 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fo C.os 56)) = some (.Vptr C.bbk C.obk)
  f8 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fo C.os 64)) = some (.Vptr C.bwp C.owp)
  f9 : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fo C.os 72)) = some (.Vint (ir C.P.level))
  f10 : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fo C.os 76)) = some (.Vint (ir C.P.m))
  f11 : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fo C.os 80)) = some (.Vint (ir C.P.n))
  f12 : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fo C.os 84)) = some (.Vint (ir C.P.wlo))
  f13 : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fo C.os 88)) = some (.Vint (ir C.P.wn))
  f14 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fo C.os 104)) = some (.Vlong (lr s.longcode))
  hint : Mem.load .Mint32 C.m0 C.bs (zOfInt (base C.os + 92)) = some (.Vint (ir s.hint))
  maxpos : Mem.load .Mint32 C.m0 C.bs (zOfInt (base C.os + 96)) = some (.Vint (ir s.maxpos))
  wr92 : Mem.valid_access C.m0 .Mint32 C.bs (zOfInt (base C.os + 92)) .Writable
  wr96 : Mem.valid_access C.m0 .Mint32 C.bs (zOfInt (base C.os + 96)) .Writable
  cert : ∀ (g : CompCert4Lean.Common.Globalenvs.Senv.t) (m' : mem), Agrees C.m0 C.locs m' → MemOk C m' sF →
    Mem.loadbytes m' C.bs (zOfInt (base C.os + 92)) (zOfInt 8) =
      some (toMem (RefineCells.intBytes sF.hint ++ RefineCells.intBytes sF.maxpos)) →
    RefineCells.Cert g [.Vptr C.bs C.os] C.m0 (.Vlong (lr sF.longcode)) m'

/-- Every written region holds plain bytes (no `long` fragments): the spec allows
fragments in the wide `active`, which the C leaves in the words it does not store
to, so its exit memory could not have the bytes `writeAll` stores. -/
def WrittenBytes (args : List val) (m : mem) : Prop :=
  ∀ ptrs locs, loadFields m args RefineCells.spec.fields = some ptrs →
    locate (args ++ ptrs) (RefineCells.spec.regions ((args ++ ptrs).map view)) = some locs →
    ∀ l ∈ locs, l.writes = true → ∃ ys : List byte,
      Mem.loadbytes m l.b (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len) = some (ys.map .Byte)

theorem pre_entryAt {args : List val} {m₀ : mem} (h : RefineCells.PreAt args m₀) (hB : WrittenBytes args m₀) :
    ∃ C s sF, args = [.Vptr C.bs C.os] ∧ C.m0 = m₀ ∧ Start C s sF := by
  obtain ⟨b, o, ptrs, locs, ins, res, outs, rfl, hfit, hfld, hloc, hdist, hread, hrun, hok⟩ := h
  have hfld0 := hfld
  have hloc0 := hloc
  have hread0 := hread
  have hrun0 := hrun
  have hB' := hB ptrs locs hfld hloc
  simp only [RefineCells.spec, RefineCells.fields] at hfld
  obtain ⟨b0, o0, v0, p0, hb0, hv0, hf0, rfl⟩ := loadFields_cons hfld
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb0
  obtain ⟨rfl, rfl⟩ := hb0
  obtain ⟨b1, o1, v1, p1, hb1, hv1, hf1, rfl⟩ := loadFields_cons hf0
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb1
  obtain ⟨rfl, rfl⟩ := hb1
  obtain ⟨b2, o2, v2, p2, hb2, hv2, hf2, rfl⟩ := loadFields_cons hf1
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, o3, v3, p3, hb3, hv3, hf3, rfl⟩ := loadFields_cons hf2
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb3
  obtain ⟨rfl, rfl⟩ := hb3
  obtain ⟨b4, o4, v4, p4, hb4, hv4, hf4, rfl⟩ := loadFields_cons hf3
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb4
  obtain ⟨rfl, rfl⟩ := hb4
  obtain ⟨b5, o5, v5, p5, hb5, hv5, hf5, rfl⟩ := loadFields_cons hf4
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb5
  obtain ⟨rfl, rfl⟩ := hb5
  obtain ⟨b6, o6, v6, p6, hb6, hv6, hf6, rfl⟩ := loadFields_cons hf5
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb6
  obtain ⟨rfl, rfl⟩ := hb6
  obtain ⟨b7, o7, v7, p7, hb7, hv7, hf7, rfl⟩ := loadFields_cons hf6
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb7
  obtain ⟨rfl, rfl⟩ := hb7
  obtain ⟨b8, o8, v8, p8, hb8, hv8, hf8, rfl⟩ := loadFields_cons hf7
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb8
  obtain ⟨rfl, rfl⟩ := hb8
  obtain ⟨b9, o9, v9, p9, hb9, hv9, hf9, rfl⟩ := loadFields_cons hf8
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb9
  obtain ⟨rfl, rfl⟩ := hb9
  obtain ⟨b10, o10, v10, p10, hb10, hv10, hf10, rfl⟩ := loadFields_cons hf9
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb10
  obtain ⟨rfl, rfl⟩ := hb10
  obtain ⟨b11, o11, v11, p11, hb11, hv11, hf11, rfl⟩ := loadFields_cons hf10
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb11
  obtain ⟨rfl, rfl⟩ := hb11
  obtain ⟨b12, o12, v12, p12, hb12, hv12, hf12, rfl⟩ := loadFields_cons hf11
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb12
  obtain ⟨rfl, rfl⟩ := hb12
  obtain ⟨b13, o13, v13, p13, hb13, hv13, hf13, rfl⟩ := loadFields_cons hf12
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb13
  obtain ⟨rfl, rfl⟩ := hb13
  obtain ⟨b14, o14, v14, p14, hb14, hv14, hf14, rfl⟩ := loadFields_cons hf13
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb14
  obtain ⟨rfl, rfl⟩ := hb14
  simp only [loadFields, Option.some.injEq] at hf14
  subst hf14
  simp only [RefineCells.spec, RefineCells.regions, List.cons_append, List.nil_append] at hloc
  obtain ⟨Bg, Og, L0, hx0, hl0, rfl⟩ := locate_cons hloc
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx0
  subst hx0
  obtain ⟨Blab, Olab, L1, hx1, hl1, rfl⟩ := locate_cons hl0
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx1
  subst hx1
  obtain ⟨Bptn, Optn, L2, hx2, hl2, rfl⟩ := locate_cons hl1
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx2
  subst hx2
  obtain ⟨Bnc, Onc, L3, hx3, hl3, rfl⟩ := locate_cons hl2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx3
  subst hx3
  obtain ⟨Bcnt, Ocnt, L4, hx4, hl4, rfl⟩ := locate_cons hl3
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx4
  subst hx4
  obtain ⟨Bact, Oact, L5, hx5, hl5, rfl⟩ := locate_cons hl4
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx5
  subst hx5
  obtain ⟨Bws, Ows, L6, hx6, hl6, rfl⟩ := locate_cons hl5
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx6
  subst hx6
  obtain ⟨Bbk, Obk, L7, hx7, hl7, rfl⟩ := locate_cons hl6
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx7
  subst hx7
  obtain ⟨Bwp, Owp, L8, hx8, hl8, rfl⟩ := locate_cons hl7
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx8
  subst hx8
  obtain ⟨B9, O9, L9, hx9, hl9, rfl⟩ := locate_cons hl8
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hx9
  obtain ⟨rfl, rfl⟩ := hx9
  obtain ⟨B10, O10, L10, hx10, hl10, rfl⟩ := locate_cons hl9
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hx10
  obtain ⟨rfl, rfl⟩ := hx10
  simp only [locate, Option.some.injEq] at hl10
  subst hl10
  simp only [List.map, List.getElem?_cons_succ, List.getElem?_cons_zero] at hloc hread hok hdist hB' ⊢
  simp only [RefineCells.spec, RefineCells.callRun, List.cons_append, List.nil_append, List.map,
    List.getElem?_cons_succ, List.getElem?_cons_zero] at hrun
  split at hrun
  rotate_left
  · cases hrun
  rename_i lvl mI nI wloI wnI lc e9 e10 e11 e12 e13 e14
  obtain rfl := view_some e9 (fun _ _ => by simp) (by simp)
  obtain rfl := view_some e10 (fun _ _ => by simp) (by simp)
  obtain rfl := view_some e11 (fun _ _ => by simp) (by simp)
  obtain rfl := view_some e12 (fun _ _ => by simp) (by simp)
  obtain rfl := view_some e13 (fun _ _ => by simp) (by simp)
  obtain rfl := view_some e14 (fun _ _ => by simp) (by simp)
  clear hloc
  simp only [view, RefineCells.len] at hB' hread hok hdist hrun ⊢
  obtain ⟨bs0, xs0, r0, hz0, ha0, hlb0, hrb0, hr0, rfl⟩ := readAll_cons hread
  obtain ⟨bs1, xs1, r1, hz1, ha1, hlb1, hrb1, hr1, rfl⟩ := readAll_cons hr0
  obtain ⟨bs2, xs2, r2, hz2, ha2, hlb2, hrb2, hr2, rfl⟩ := readAll_cons hr1
  obtain ⟨bs3, xs3, r3, hz3, ha3, hlb3, hrb3, hr3, rfl⟩ := readAll_cons hr2
  obtain ⟨bs4, xs4, r4, hz4, ha4, hlb4, hrb4, hr4, rfl⟩ := readAll_cons hr3
  obtain ⟨bs5, xs5, r5, hz5, ha5, hlb5, hrb5, hr5, rfl⟩ := readAll_cons hr4
  obtain ⟨bs6, xs6, r6, hz6, ha6, hlb6, hrb6, hr6, rfl⟩ := readAll_cons hr5
  obtain ⟨bs7, xs7, r7, hz7, ha7, hlb7, hrb7, hr7, rfl⟩ := readAll_cons hr6
  obtain ⟨bs8, xs8, r8, hz8, ha8, hlb8, hrb8, hr8, rfl⟩ := readAll_cons hr7
  obtain ⟨bs9, xs9, r9, hz9, ha9, hlb9, hrb9, hr9, rfl⟩ := readAll_cons hr8
  obtain ⟨bs10, xs10, r10, hz10, ha10, hlb10, hrb10, hr10, rfl⟩ := readAll_cons hr9
  simp only [readAll, Option.some.injEq] at hr10
  subst hr10
  simp only [add_repr0] at hB' hok hdist hlb0 hlb1 hlb2 hlb3 hlb4 hlb5 hlb6 hlb7 hlb8 hlb9 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9
  simp only [RefineCells.onBytes, RefineCells.decode, List.map] at hrun
  split at hrun
  rotate_left
  · cases hrun
  rename_i hnn
  simp only [Option.map_map, Option.map_eq_some_iff, Function.comp, Prod.mk.injEq] at hrun
  obtain ⟨sF, hrunP, rfl, rfl⟩ := hrun
  split at hnn
  rotate_left
  · cases hnn
  rename_i hpos
  simp only [Option.some.injEq, Prod.mk.injEq] at hnn
  obtain ⟨rfl, rfl⟩ := hnn
  unfold RefineCells.run at hrunP
  split at hrunP
  rotate_left
  · cases hrunP
  rename_i hdom
  have hdist' : [b, Bg, Blab, Bptn, Bnc, Bcnt, Bact, Bws, Bbk, Bwp].Pairwise (· ≠ ·) := by
    simpa using hdist
  generalize hPe : (Par.mk (intOfZ (Int.signed nI)).toNat (intOfZ (Int.signed mI)).toNat
      (intOfZ (Int.signed wloI)).toNat (intOfZ (Int.signed wnI)).toNat (intOfZ (Int.signed lvl))
      (RefineCells.wordAt (List.map RefineCells.byteNat xs0))
      (RefineCells.wordAt (List.map RefineCells.byteNat xs6))) = P at hrunP hdom
  generalize hse : (St.mk (RefineCells.intAt (List.map RefineCells.byteNat xs1))
      (RefineCells.intAt (List.map RefineCells.byteNat xs2))
      (RefineCells.intAt (List.map RefineCells.byteNat xs4))
      (RefineCells.intAt (List.map RefineCells.byteNat xs7))
      (RefineCells.intAt (List.map RefineCells.byteNat xs8))
      (RefineCells.wordAt (List.map RefineCells.byteNat xs5))
      (RefineCells.intAt (List.map RefineCells.byteNat xs3) 0)
      (RefineCells.intAt (List.map RefineCells.byteNat xs9) 0)
      (RefineCells.intAt (List.map RefineCells.byteNat xs9) 1)
      (intOfZ (Int64.signed lc)).toNat
      (RefineCells.intAt (List.map RefineCells.byteNat xs10))) = s at hrunP hdom
  have hD := hdom
  obtain ⟨hn0, hnm, hm31, hwn0, hwin, hlast, hlab, hnc, hcode⟩ := hD
  have k7' := hok 7 _ rfl
  simp only [RefineCells.aligns, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, forall_const] at k7'
  have hopp : base (Ptrofs.add Obk (Ptrofs.repr (ZArith.BinInt.Z.of_nat (4 * (P.n + 2))))) =
      base Obk + 4 * (P.n + 2) := by
    rw [base_add_nat] <;> subst hPe
    · push_cast; rfl
    · exact k7'.2.1
  refine ⟨⟨b, Bg, Blab, Bptn, Bnc, Bcnt, Bact, Bws, Bbk, Bwp, Og, Olab, Optn, Onc, Ocnt, Oact, Ows, Obk,
    Owp, Ptrofs.add Obk (Ptrofs.repr (ZArith.BinInt.Z.of_nat (4 * (P.n + 2)))), P, m₀, hopp, hdist', o,
    hfit⟩,
    s, sF, rfl, rfl, ?_⟩
  subst hPe hse
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hpos
  have hok' := fun i => hok i
  have k0 := hok 0 _ rfl
  have k1 := hok 1 _ rfl
  have k2 := hok 2 _ rfl
  have k3 := hok 3 _ rfl
  have k4 := hok 4 _ rfl
  have k5 := hok 5 _ rfl
  have k6 := hok 6 _ rfl
  have k7 := hok 7 _ rfl
  have k8 := hok 8 _ rfl
  have k9 := hok 9 _ rfl
  have k10 := hok 10 _ rfl
  simp only [RefineCells.aligns, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, forall_const] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
  push_cast at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
  have hfit' : base o + 112 < 2 ^ 64 := hfit
  have h92 : Ptrofs.unsigned (fo o 92) = zOfInt (base o + 92) := fo_unsigned (by omega)
  rw [h92] at k9 hlb9
  rw [intOfZ_zOfInt] at k9
  have hl9 : Mem.loadbytes m₀ b (zOfInt (base o + 92)) (zOfInt (4 * 2 : Nat)) = some (xs9.map .Byte) := by
    rw [← zofNat]; rw [mapM_byteOf_some hrb9] at hlb9; exact hlb9
  have hi9 := int_loads hl9 k9.1
  refine { cells := hrunP, memOk := ?memOk, dims := ?dims, inv := ?inv, lev := ?lev, f0 := ?f0, f1 := ?f1, f2 := ?f2, f3 := ?f3, f4 := ?f4, f5 := ?f5, f6 := ?f6, f7 := ?f7, f8 := ?f8, f9 := ?f9, f10 := ?f10, f11 := ?f11, f12 := ?f12, f13 := ?f13, f14 := ?f14, hint := ?hint, maxpos := ?maxpos, wr92 := ?wr92, wr96 := ?wr96, cert := ?cert }
  case memOk =>
    obtain ⟨ys, hys⟩ := hB' ⟨Bact, Oact, 8 * (intOfZ (Int.signed mI)).toNat, true, true⟩ (by simp) rfl
    obtain ⟨hA, hAB⟩ := act_entry hlb5 hrb5 hys k5.1 k5.2.1 k5.2.2
    have hnc := arr32_entry (n := 1) hlb3 hrb3 k3.1 k3.2.1 k3.2.2
    rw [show 8 * (intOfZ (Int.signed mI)).toNat * (intOfZ (Int.signed nI)).toNat =
      8 * ((intOfZ (Int.signed mI)).toNat * (intOfZ (Int.signed nI)).toNat) from Nat.mul_assoc _ _ _] at hlb0 k0
    exact ⟨Agrees.refl _ _, arr32_entry hlb1 hrb1 k1.1 k1.2.1 k1.2.2,
      arr32_entry hlb2 hrb2 k2.1 k2.2.1 k2.2.2,
      hnc.congr (fun i hi => by obtain rfl : i = 0 := by omega
                                rfl),
      arr32_entry hlb4 hrb4 k4.1 k4.2.1 k4.2.2, hA, hAB,
      arr32_entry hlb7 hrb7 k7.1 k7.2.1 k7.2.2, arr32_entry hlb8 hrb8 k8.1 k8.2.1 k8.2.2,
      ro_entry hlb0 hrb0 k0.1 (by have h := k0.2.1; push_cast; rw [← Int.mul_assoc]; exact h), ro_entry hlb6 hrb6 k6.1 k6.2.1,
      arr32_entry hlb10 hrb10 k10.1 k10.2.1 k10.2.2⟩
  case dims =>
    exact ⟨hn0, hnm, hm31, hwn0, hwin⟩
  case inv =>
    exact ⟨fun j => intAt_inInt (bytes_lt_of xs2) j, hlast, hlab, hcode,
      fun j => intAt_inInt (bytes_lt_of xs4) j⟩
  case lev =>
    show InInt (intOfZ (Int.signed lvl))
    rw [intOfZ_Int_signed]
    exact ⟨by have := BitVec.le_toInt (bv32 lvl); simpa using this, by have := @BitVec.toInt_lt 32 (bv32 lvl); simpa using this⟩
  case f0 =>
    exact bind_concrete hv0
  case f1 =>
    exact bind_concrete hv1
  case f2 =>
    exact bind_concrete hv2
  case f3 =>
    exact bind_concrete hv3
  case f4 =>
    exact bind_concrete hv4
  case f5 =>
    exact bind_concrete hv5
  case f6 =>
    exact bind_concrete hv6
  case f7 =>
    exact bind_concrete hv7
  case f8 =>
    exact bind_concrete hv8
  case f9 =>
    rw [ir_signed]; exact bind_concrete hv9
  case f10 =>
    rw [Int.toNat_of_nonneg hp1, ir_signed]; exact bind_concrete hv10
  case f11 =>
    rw [Int.toNat_of_nonneg hp2, ir_signed]; exact bind_concrete hv11
  case f12 =>
    rw [Int.toNat_of_nonneg hp3, ir_signed]; exact bind_concrete hv12
  case f13 =>
    rw [Int.toNat_of_nonneg hp4, ir_signed]; exact bind_concrete hv13
  case f14 =>
    rw [Int.toNat_of_nonneg hp5, lr_signed]; exact bind_concrete hv14
  case hint =>
    show Mem.load .Mint32 m₀ b (zOfInt (base o + 92)) = _
    simpa using hi9 0 (by decide)
  case maxpos =>
    show Mem.load .Mint32 m₀ b (zOfInt (base o + 96)) = _
    have := hi9 1 (by decide)
    rw [show base o + 92 + 4 * ((1 : Nat) : Int) = base o + 96 by omega] at this
    exact this
  case wr92 =>
    show Mem.valid_access m₀ .Mint32 b (zOfInt (base o + 92)) .Writable
    refine va_of_range (chunk := .Mint32) (o := base o + 92) k9.2.2 (by rw [intOfZ_zOfInt]; omega)
      (by rw [intOfZ_zOfInt]; have : csize .Mint32 = 4 := rfl; omega) k9.1
  case wr96 =>
    show Mem.valid_access m₀ .Mint32 b (zOfInt (base o + 96)) .Writable
    refine va_of_range (chunk := .Mint32) (o := base o + 96) k9.2.2 (by rw [intOfZ_zOfInt]; omega)
      (by rw [intOfZ_zOfInt]; have : csize .Mint32 = 4 := rfl; omega)
      (by have h4 := k9.1; show (4 : Int) ∣ _
          rw [show base o + 96 = (base o + 92) + 4 by omega]; exact Int.dvd_add h4 (by decide))
  case cert =>
    intro g m' hag hM' hhm
    simp only [add_repr0] at hloc0 hread0
    refine sem_of_agrees (S := RefineCells.spec) (fun a ha => by simp at ha; subst ha; trivial) hfld0 hloc0
      ?disj hread0 hrun0 ?len ?wr hag ?cont
    case disj =>
      have hd := hdist'
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, ne_eq] at hd
      obtain ⟨⟨d0_1, d0_2, d0_3, d0_4, d0_5, d0_6, d0_7, d0_8, d0_9⟩, ⟨d1_2, d1_3, d1_4, d1_5, d1_6, d1_7, d1_8, d1_9⟩, ⟨d2_3, d2_4, d2_5, d2_6, d2_7, d2_8, d2_9⟩, ⟨d3_4, d3_5, d3_6, d3_7, d3_8, d3_9⟩, ⟨d4_5, d4_6, d4_7, d4_8, d4_9⟩, ⟨d5_6, d5_7, d5_8, d5_9⟩, ⟨d6_7, d6_8, d6_9⟩, ⟨d7_8, d7_9⟩, d8_9, -⟩ := hd
      have s64 : size_chunk_nat .Mint64 = 8 := by decide
      have s32 : size_chunk_nat .Mint32 = 4 := by decide
      simp only [Disjoint, RefineCells.spec, RefineCells.fields, fieldLocs, List.getElem?_cons_zero,
        List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, s64, s32, view, RefineCells.len,
        List.map, List.getElem?_cons_succ]
      have hopp2 : intOfZ (Ptrofs.unsigned (Ptrofs.add Obk (Ptrofs.repr
          (ZArith.BinInt.Z.of_nat (4 * ((intOfZ (Int.signed nI)).toNat + 2)))))) =
          intOfZ (Ptrofs.unsigned Obk) + 4 * ((intOfZ (Int.signed nI)).toNat + 2) := hopp
      have hfo : ∀ k : Nat, k ≤ 112 → Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat k))) =
          zOfInt (base o + k) := fun k hk => fo_unsigned (by omega)
      have u0 := hfo 0 (by decide); have u8 := hfo 8 (by decide); have u16 := hfo 16 (by decide)
      have u24 := hfo 24 (by decide); have u32 := hfo 32 (by decide); have u40 := hfo 40 (by decide)
      have u48 := hfo 48 (by decide); have u56 := hfo 56 (by decide); have u64 := hfo 64 (by decide)
      have u72 := hfo 72 (by decide); have u76 := hfo 76 (by decide); have u80 := hfo 80 (by decide)
      have u84 := hfo 84 (by decide); have u88 := hfo 88 (by decide); have u104 := hfo 104 (by decide)
      have u92 := hfo 92 (by decide)
      repeat' apply And.intro
      all_goals first
        | (intro _ h; exact h.elim)
        | (left; dsimp only; intro h; first | exact absurd h ‹_› | exact absurd h.symm ‹_›)
        | (right; dsimp only
           try simp only [u0, u8, u16, u24, u32, u40, u48, u56, u64, u72, u76, u80, u84, u88, u104, u92,
             intOfZ_zOfInt]
           omega)
    case len => simp [RefineCells.encode]
    case wr =>
      intro p hp hw
      simp only [RefineCells.encode, List.map, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false, List.getD] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (try simp at hw)
      all_goals dsimp only
      all_goals refine ⟨by simp [length_ints, length_words, RefineCells.intBytes, length_leBytes, RefineCells.len, view], ?_⟩
      all_goals (try rw [h92])
      · exact k1.2.2
      · exact k2.2.2
      · exact k3.2.2
      · exact k4.2.2
      · exact k5.2.2
      · exact k7.2.2
      · exact k8.2.2
      · exact k9.2.2
      · exact k10.2.2
    case cont =>
      intro p hp hw
      simp only [RefineCells.encode, List.map, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false, List.getD] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (try simp at hw)
      · exact cont_int hM'.lab
      · exact cont_int hM'.ptn
      · have := cont_int hM'.nc
        rw [ints_one] at this
        exact this
      · exact cont_int hM'.count
      · exact cont_words hM'.actB
      · exact cont_int hM'.bucket
      · exact cont_int hM'.wp
      · dsimp only at hhm ⊢
        rw [h92]
        rw [toMem_eq] at hhm
        exact hhm
      · exact cont_int hM'.posp

theorem pre_entry {args : List val} {m₀ : mem} (h : RefineCells.Pre args m₀) (hB : WrittenBytes args m₀) :
    ∃ C s sF, args = [.Vptr C.bs Ptrofs.zero] ∧ C.m0 = m₀ ∧ Start C s sF := by
  obtain ⟨C, s, sF, he, hm, hS⟩ := pre_entryAt (RefineCells.pre_at h) hB
  obtain ⟨b, _, _, _, _, _, hb, -⟩ := h
  have e := he.symm.trans hb
  simp only [List.cons.injEq, val.Vptr.injEq, and_true] at e
  exact ⟨C, s, sF, by rw [he, e.2], hm, hS⟩

end NautyVerified.Proofs.RefineCells
