import Abi
import CellsImage
import RcNative
import NautyVerified.Proofs.RefineCore.Spec

/-!
# `refine_core`: the native contract realizes the footprint call

`RcAsm.RcNative exe` is the native contract `RcAsm.RcNativeOf` (`RcNative.lean`) for the
frozen byte-level model `RefineCore.onBytes`. `rc_realize` combines it with the CompCert-side
images of `CellsImage`: from a native entry state that realizes the entry memory of an event
of `Footprint.Sem RefineCore.spec`, the native run returns the event's result and realizes
its result memory. `Abi.rc_realizes` is the same as `Abi.Realizes`.

The struct `nv_ref`'s loaded fields are `[A, A + 84)`, its padding `[A + 84, A + 88)` and its
scratch region `[A + 88, A + 416)`. The contract's stack hypothesis covers `[A, A + 88)`: the
padding is not an accessible CompCert location in general, but an 8-byte return slot that
met it would meet the field at 80 or the scratch (`pad_slot`).
-/

namespace NautyVerified.Hybrid.RcAsm

/-- The native contract of the linked bytes of `refine_core`, for the frozen model. -/
def RcNative (exe : Executable) : Prop := RcNativeOf RefineCore.onBytes exe

end NautyVerified.Hybrid.RcAsm

namespace NautyVerified.Hybrid.RcRealize

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Lib.Maps CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Hybrid.Footprint NautyVerified.Hybrid.CellsAsm
open NautyVerified.Hybrid.CellsImage

/-! ## Inverting the footprint call -/

private theorem loadFields_cons {m : mem} {args : List val} {i off : Nat} {chunk : memory_chunk}
    {fs : List (Nat × Nat × memory_chunk)} {ptrs : List val}
    (h : loadFields m args ((i, off, chunk) :: fs) = some ptrs) :
    ∃ b o v rest, args[i]? = some (.Vptr b o) ∧
      Mem.load chunk m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat off)))) = some v ∧
      Concrete v ∧ loadFields m args fs = some rest ∧ ptrs = v :: rest := by
  simp only [loadFields] at h
  split at h
  · rename_i b o hb
    split at h
    · rename_i v hv
      cases e : loadFields m args fs with
      | none => rw [e] at h; cases h
      | some rest =>
        rw [e] at h
        cases h
        cases el : Mem.loadv chunk m (.Vptr b (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat off)))) with
        | none => rw [el] at hv; cases hv
        | some w =>
          rw [el] at hv
          obtain ⟨rfl, c⟩ := concreteVal_some hv
          exact ⟨b, o, _, rest, hb, el, c, rfl, rfl⟩
    · cases h
  · cases h

private theorem locate_cons {args : List val} {r : Footprint.Region} {rs : List Footprint.Region}
    {locs : List Loc} (h : locate args (r :: rs) = some locs) :
    ∃ b o rest, args[r.arg]? = some (.Vptr b o) ∧ locate args rs = some rest ∧
      locs = ⟨b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat r.off)), r.len, r.writes, r.wide⟩ :: rest := by
  simp only [locate] at h
  split at h
  · rename_i b o hb
    cases e : locate args rs with
    | none => rw [e] at h; cases h
    | some rest => rw [e] at h; cases h; exact ⟨b, o, rest, hb, rfl, rfl⟩
  · cases h

private theorem mem_fieldLocs {args : List val} {b : block} {o : ptrofs} (ha : args[0]? = some (.Vptr b o)) :
    ∀ {fs : List (Nat × Nat × memory_chunk)} {off : Nat} {chunk : memory_chunk}, (0, off, chunk) ∈ fs →
      (⟨b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat off)), size_chunk_nat chunk, false, false⟩ : Loc) ∈
        fieldLocs args fs
  | [], _, _, h => by simp at h
  | (i, off', chunk') :: fs, off, chunk, h => by
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · simp [fieldLocs, ha]
    · have := mem_fieldLocs ha h
      simp only [fieldLocs]
      split <;> simp [this]

/-- A view of a value is the value unless it is a pointer. -/
private theorem view_int {p : val} {i : Lib.Integers.int} (h : Footprint.view p = .Vint i) : p = .Vint i := by
  cases p <;> simp_all [Footprint.view]

private theorem view_long {p : val} {i : Lib.Integers.int64} (h : Footprint.view p = .Vlong i) : p = .Vlong i := by
  cases p <;> simp_all [Footprint.view]

/-! ## Bytes -/

private theorem byteNat_lt (x : byte) : RefineCells.byteNat x < 256 := by
  have := (toBV x).isLt
  simp only [RefineCells.byteNat, Byte.unsigned, intOfZ_unsigned, Int.toNat_natCast]
  exact this

private theorem u8_toNat' (x : byte) : (u8 x).toNat = RefineCells.byteNat x := by
  rw [u8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (byteNat_lt x)]

private theorem byteNat_natByte (v : Nat) : RefineCells.byteNat (RefineCells.natByte v) = v % 256 := by
  simp only [RefineCells.byteNat, RefineCells.natByte, Byte.unsigned, intOfZ_unsigned, Byte.repr,
    toBV_repr, intOfZ_zOfInt, Int.toNat_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  rfl

private theorem natByte_byteNat (x : byte) : RefineCells.natByte (RefineCells.byteNat x) = x := by
  apply toBV_inj.mp
  simp only [RefineCells.byteNat, RefineCells.natByte, Byte.unsigned, intOfZ_unsigned, Byte.repr,
    toBV_repr, intOfZ_zOfInt, Int.toNat_natCast]
  exact ofInt_toNat _

private theorem u8_natByte (v : Nat) : u8 (RefineCells.natByte v) = UInt8.ofNat v := by
  apply UInt8.toNat_inj.mp
  rw [u8_toNat', byteNat_natByte, UInt8.toNat_ofNat']

/-! ## The model -/

private theorem onBytes_some {level m n : _root_.Int} {ins : List (List Nat)} {c : _root_.Int}
    {outs : List (List Nat)} (h : RefineCore.onBytes level m n ins = some (c, outs)) :
    ∃ P st st', P.n = n.toNat ∧ P.m = m.toNat ∧ RefineCore.Dom P st ∧
      outs = RefineCore.encode P st' ins ∧ ins.length = 11 := by
  unfold RefineCore.onBytes at h
  split at h
  · rename_i P st hd
    obtain ⟨⟨c', st'⟩, hr, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    unfold RefineCore.run at hr
    split at hr
    · rename_i dom
      unfold RefineCore.decode at hd
      split at hd
      · split at hd
        · cases hd
          exact ⟨_, _, st', rfl, rfl, dom, e.2.symm, rfl⟩
        · cases hd
      · cases hd
    · cases hr
  · cases h

private theorem leBytes_length (w v : Nat) : (RefineCells.leBytes w v).length = w := by
  simp [RefineCells.leBytes]

private theorem intBytes_length (v : _root_.Int) : (RefineCells.intBytes v).length = 4 := by
  simp [RefineCells.intBytes, leBytes_length]

private theorem ints_length (f : Nat → _root_.Int) : ∀ len, (RefineCells.ints f len).length = 4 * len
  | 0 => rfl
  | len + 1 => by
    have := ints_length f len
    simp only [RefineCells.ints, List.range_succ, List.flatMap_append, List.length_append] at this ⊢
    simp [this, intBytes_length]
    omega

private theorem words_length (f : Nat → BitVec 64) : ∀ len, (RefineCells.words f len).length = 8 * len
  | 0 => rfl
  | len + 1 => by
    have := words_length f len
    simp only [RefineCells.words, List.range_succ, List.flatMap_append, List.length_append] at this ⊢
    simp [this, leBytes_length]
    omega

/-! ## Native regions -/

section
variable (place : block → BitVec 64)


private theorem regionBytes_native : ∀ {ls : List Loc} {xss : List (List byte)},
    (∀ k (h1 : k < ls.length) (h2 : k < xss.length), xss[k].length = ls[k].len) →
    (nativeRegions place ls xss).map regionBytes = (ls.zip xss).map fun p => p.2.map RefineCells.byteNat
  | [], _, _ => by simp [nativeRegions]
  | _ :: _, [], _ => by simp [nativeRegions]
  | l :: ls, xs :: xss, h => by
    have ih := regionBytes_native (ls := ls) (xss := xss) fun k h1 h2 => by
      exact h (k + 1) (by simp; omega) (by simp; omega)
    have h0 : xs.length = l.len := h 0 (by simp) (by simp)
    simp only [nativeRegions] at ih ⊢
    simp only [List.zip_cons_cons, List.map_cons, ih, List.cons.injEq, and_true]
    simp only [regionBytes, nativeRegion]
    apply List.ext_getElem (by simp [h0])
    intro j h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getElem?_eq_getElem (show j < xs.length by omega), u8_toNat']

private theorem nativeRegions_shape' : ∀ {ls : List Loc} {xss : List (List byte)}, xss.length = ls.length →
    (nativeRegions place ls xss).map (fun r => (r.1, r.2.1)) = ls.map fun l => (base place l, l.len)
  | [], [], _ => rfl
  | l :: ls, xs :: xss, h => by
    have ih := nativeRegions_shape' (ls := ls) (xss := xss) (by simpa using h)
    simp only [nativeRegions] at ih ⊢
    simp only [List.zip_cons_cons, List.map_cons, ih]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem mem_nativeRegions' {ls : List Loc} {xss : List (List byte)} {r : CellsAsm.Region}
    (hr : r ∈ nativeRegions place ls xss) : ∃ l ∈ ls, r.1 = base place l ∧ r.2.1 = l.len := by
  obtain ⟨⟨l, xs⟩, hp, rfl⟩ := List.mem_map.mp hr
  exact ⟨l, (List.of_mem_zip hp).1, rfl, rfl⟩

private theorem allSame_written : ∀ {ls : List Loc} {xss : List (List byte)} {os : List (List Nat)},
    xss.length = ls.length → os.length = ls.length →
    (∀ k (h1 : k < ls.length) (h2 : k < os.length), os[k].length = ls[k].len) →
    AllSame (written (nativeRegions place ls xss) os)
      (nativeRegions place ls (os.map (·.map RefineCells.natByte)))
  | [], [], [], _, _, _ => trivial
  | l :: ls, xs :: xss, o :: os, h1, h2, h => by
    have ih := allSame_written (ls := ls) (xss := xss) (os := os) (by simpa using h1) (by simpa using h2)
      fun k a b => h (k + 1) (by simp; omega) (by simp; omega)
    have h0 : o.length = l.len := h 0 (by simp) (by simp)
    simp only [written, nativeRegions] at ih ⊢
    simp only [List.zip_cons_cons, List.map_cons]
    refine ⟨⟨rfl, rfl, fun j hj => ?_⟩, ih⟩
    simp only [nativeRegion] at hj ⊢
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show j < o.length by omega)]
    simp [u8_natByte]
  | [], [], _ :: _, _, h, _ => by simp at h
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h

private theorem struct_addr (b : block) (o : ptrofs) (off : Nat) :
    place b + bvp (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat off))) = place b + bvp o + BitVec.ofNat 64 off := by
  simp only [bvp_add, bvp_repr, intOfZ_of_nat, BitVec.ofInt_natCast, BitVec.add_assoc]

private theorem fieldLocs_len {args : List val} : ∀ {fs : List (Nat × Nat × memory_chunk)},
    ∀ l ∈ fieldLocs args fs, l.len ≤ 8
  | [], _, h => by simp [fieldLocs] at h
  | (i, off, chunk) :: fs, l, h => by
    simp only [fieldLocs] at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · show size_chunk_nat chunk ≤ 8
        cases chunk <;> decide
      · exact fieldLocs_len l h
    · exact fieldLocs_len l h

private theorem fields_wide : ∀ q < 9, ((0, 8 * q, memory_chunk.Mint64) : Nat × Nat × memory_chunk) ∈ RefineCore.fields := by
  decide

private theorem fields_int : ∀ q < 3, ((0, 72 + 4 * q, memory_chunk.Mint32) : Nat × Nat × memory_chunk) ∈ RefineCore.fields := by
  decide

/-- An 8-byte slot that does not meet byte 83 or byte 88 of the struct does not meet its
    padding `[84, 88)`. -/
private theorem pad_slot (A sp a : BitVec 64) (h1 : 84 ≤ (a - A).toNat) (h2 : (a - A).toNat < 88)
    (s83 : 8 ≤ (A + 83#64 - sp).toNat) (s88 : 8 ≤ (A + 88#64 - sp).toNat) : 8 ≤ (a - sp).toNat := by
  bv_omega

/-- `int` results: the low 32 bits of `BitVec.ofInt 64 c`. -/
private theorem setWidth_ofInt (c : _root_.Int) : (BitVec.ofInt 64 c).setWidth 32 = bv32 (ir c) := by
  simp only [ir, bv32_repr, intOfZ_zOfInt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

end

theorem rc_realize {exe : Executable} (native : RcAsm.RcNative exe) (place : block → BitVec 64)
    {ge args m t v m'} (sem : Footprint.Sem RefineCore.spec ge args m t v m')
    (s : MachineState) (ra : _root_.Int64) (a : val) (args_eq : args = [a])
    (rdi : ∀ b o, a = .Vptr b o → s.data.regs.get64 .rdi = place b + bvp o)
    (entry : s.pc = exe.addrOf 0)
    (words : CellsImage.WordsOk place m s.data.dmem) (bytes : CellsImage.BytesOk place m s.data.dmem)
    (ptrs : CellsImage.PtrsOk place m s.data.dmem) (sep : CellsImage.Sep place m)
    (slot : CellsImage.SlotOk place m s.data.regs.rsp.toBitVec)
    (ret : _root_.Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int)) :
    t = E0 ∧ Eventually (step1 exe) (fun u => u.pc = ra ∧
      (∃ n, v = .Vint n ∧ u.data.regs.rax.toBitVec.setWidth 32 = bv32 n) ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧ u.data.regs.r12 = s.data.regs.r12 ∧
        u.data.regs.r13 = s.data.regs.r13 ∧ u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      CellsImage.WordsOk place m' u.data.dmem ∧ CellsImage.BytesOk place m' u.data.dmem ∧
      CellsImage.PtrsOk place m' u.data.dmem) s := by
  cases sem with
  | exec _ _ _ pv locs ins res outs _ concrete fetched located disjoint read ran written =>
  subst args_eq
  refine ⟨rfl, ?_⟩
  change loadFields m [a] RefineCore.fields = some pv at fetched
  unfold RefineCore.fields at fetched
  obtain ⟨b0, o0, v0, r0, a0, l0, c0, f0, rfl⟩ := loadFields_cons fetched
  obtain ⟨b1, o1, v1, r1, a1, l1, c1, f1, rfl⟩ := loadFields_cons f0
  obtain ⟨b2, o2, v2, r2, a2, l2, c2, f2, rfl⟩ := loadFields_cons f1
  obtain ⟨b3, o3, v3, r3, a3, l3, c3, f3, rfl⟩ := loadFields_cons f2
  obtain ⟨b4, o4, v4, r4, a4, l4, c4, f4, rfl⟩ := loadFields_cons f3
  obtain ⟨b5, o5, v5, r5, a5, l5, c5, f5, rfl⟩ := loadFields_cons f4
  obtain ⟨b6, o6, v6, r6, a6, l6, c6, f6, rfl⟩ := loadFields_cons f5
  obtain ⟨b7, o7, v7, r7, a7, l7, c7, f7, rfl⟩ := loadFields_cons f6
  obtain ⟨b8, o8, v8, r8, a8, l8, c8, f8, rfl⟩ := loadFields_cons f7
  obtain ⟨b9, o9, v9, r9, a9, l9, c9, f9, rfl⟩ := loadFields_cons f8
  obtain ⟨b10, o10, v10, r10, a10, l10, c10, f10, rfl⟩ := loadFields_cons f9
  obtain ⟨b11, o11, v11, r11, a11, l11, c11, f11, rfl⟩ := loadFields_cons f10
  simp only [loadFields, Option.some.injEq] at f11
  subst f11
  simp only [List.getElem?_cons_zero, Option.some.injEq] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  subst a0
  obtain ⟨rfl, rfl⟩ := a1
  obtain ⟨rfl, rfl⟩ := a2
  obtain ⟨rfl, rfl⟩ := a3
  obtain ⟨rfl, rfl⟩ := a4
  obtain ⟨rfl, rfl⟩ := a5
  obtain ⟨rfl, rfl⟩ := a6
  obtain ⟨rfl, rfl⟩ := a7
  obtain ⟨rfl, rfl⟩ := a8
  obtain ⟨rfl, rfl⟩ := a9
  obtain ⟨rfl, rfl⟩ := a10
  obtain ⟨rfl, rfl⟩ := a11
  change RefineCore.callRun _ ins = some (v, outs) at ran
  unfold RefineCore.callRun at ran
  split at ran
  rotate_left
  · cases ran
  rename_i _ _ _ level mI nI h10 h11 h12
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.some.injEq] at h10 h11 h12
  obtain rfl := view_int h10
  obtain rfl := view_int h11
  obtain rfl := view_int h12
  clear h10 h11 h12 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  obtain ⟨c, outsN, run, rfl, rfl⟩ : ∃ c outsN, RefineCore.onBytes _ _ _ _ = some (c, outsN) ∧
      v = .Vint (ir c) ∧ outs = outsN.map (·.map RefineCells.natByte) := by
    obtain ⟨⟨c, outsN⟩, h, e⟩ := Option.map_eq_some_iff.mp ran
    simp only [Prod.mk.injEq] at e
    exact ⟨c, outsN, h, e.1.symm, e.2.symm⟩
  clear ran
  change locate (Vptr b0 o0 :: [v0, v1, v2, v3, v4, v5, v6, v7, v8, .Vint level, .Vint mI, .Vint nI])
    (RefineCore.regions (List.map Footprint.view (Vptr b0 o0 :: [v0, v1, v2, v3, v4, v5, v6, v7, v8, .Vint level, .Vint mI, .Vint nI]))) = some locs at located
  simp only [RefineCore.regions, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Footprint.view, RefineCells.len, RefineCore.scratchLen, RefineCore.scratchOff] at located
  obtain ⟨pb0, po0, rest0, e0, loc0, rfl⟩ := locate_cons located
  obtain ⟨pb1, po1, rest1, e1, loc1, rfl⟩ := locate_cons loc0
  obtain ⟨pb2, po2, rest2, e2, loc2, rfl⟩ := locate_cons loc1
  obtain ⟨pb3, po3, rest3, e3, loc3, rfl⟩ := locate_cons loc2
  obtain ⟨pb4, po4, rest4, e4, loc4, rfl⟩ := locate_cons loc3
  obtain ⟨pb5, po5, rest5, e5, loc5, rfl⟩ := locate_cons loc4
  obtain ⟨pb6, po6, rest6, e6, loc6, rfl⟩ := locate_cons loc5
  obtain ⟨pb7, po7, rest7, e7, loc7, rfl⟩ := locate_cons loc6
  obtain ⟨pb8, po8, rest8, e8, loc8, rfl⟩ := locate_cons loc7
  obtain ⟨pb9, po9, rest9, e9, loc9, rfl⟩ := locate_cons loc8
  obtain ⟨pb10, po10, rest10, e10, loc10, rfl⟩ := locate_cons loc9
  simp only [locate, Option.some.injEq] at loc10
  subst loc10
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  clear loc0 loc1 loc2 loc3 loc4 loc5 loc6 loc7 loc8 loc9
  subst e0
  subst e1
  subst e2
  subst e3
  subst e4
  subst e5
  subst e6
  subst e7
  subst e8
  obtain ⟨rfl, rfl⟩ := e9
  obtain ⟨rfl, rfl⟩ := e10
  dsimp only at read written disjoint
  have shape := readAll_shape read
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, rfl⟩ : ∃ i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10, ins = [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10] := by
    match ins, shape.1 with
    | [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10], _ => exact ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, rfl⟩
  generalize hL : ([⟨pb0, Ptrofs.add po0 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 8 * (intOfZ (Int.signed mI)).toNat * (intOfZ (Int.signed nI)).toNat, false, true⟩,
      ⟨pb1, Ptrofs.add po1 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 4 * (intOfZ (Int.signed nI)).toNat, true, false⟩,
      ⟨pb2, Ptrofs.add po2 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 4 * (intOfZ (Int.signed nI)).toNat, true, false⟩,
      ⟨pb3, Ptrofs.add po3 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 4, true, false⟩,
      ⟨pb4, Ptrofs.add po4 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 4 * (intOfZ (Int.signed nI)).toNat, true, false⟩,
      ⟨pb5, Ptrofs.add po5 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 8 * (intOfZ (Int.signed mI)).toNat, true, true⟩,
      ⟨pb6, Ptrofs.add po6 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 8 * (intOfZ (Int.signed mI)).toNat, true, true⟩,
      ⟨pb7, Ptrofs.add po7 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 4 * ((intOfZ (Int.signed nI)).toNat + 2), true, false⟩,
      ⟨pb8, Ptrofs.add po8 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 4 * (intOfZ (Int.signed nI)).toNat, true, false⟩,
      ⟨pb7, Ptrofs.add po7 (Ptrofs.repr (ZArith.BinInt.Z.of_nat (4 * ((intOfZ (Int.signed nI)).toNat + 2)))),
        4 * (intOfZ (Int.signed nI)).toNat, true, false⟩,
      ⟨b0, Ptrofs.add o0 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)), 328, true, false⟩] : List Loc) = locs at read written disjoint shape
  obtain ⟨P, st, st', hPn, hPm, dom, hout, -⟩ := onBytes_some run
  have hN : 0 < (intOfZ (Int.signed nI)).toNat ∧ (intOfZ (Int.signed nI)).toNat ≤ 64 * (intOfZ (Int.signed mI)).toNat ∧ 64 * (intOfZ (Int.signed mI)).toNat < 2 ^ 31 := by
    rw [← hPn, ← hPm]; exact ⟨dom.n_pos, dom.n_le, dom.m_lt⟩
  have hMN : (intOfZ (Int.signed mI)).toNat * (intOfZ (Int.signed nI)).toNat < 2 ^ 56 := by
    have := Nat.mul_le_mul (Nat.le_refl (intOfZ (Int.signed mI)).toNat) (show (intOfZ (Int.signed nI)).toNat ≤ 2 ^ 31 by omega)
    have : (intOfZ (Int.signed mI)).toNat < 2 ^ 25 := by omega
    calc (intOfZ (Int.signed mI)).toNat * (intOfZ (Int.signed nI)).toNat ≤ (intOfZ (Int.signed mI)).toNat * 2 ^ 31 := Nat.mul_le_mul (Nat.le_refl _) (by omega)
      _ < 2 ^ 25 * 2 ^ 31 := Nat.mul_lt_mul_of_pos_right this (by decide)
      _ = 2 ^ 56 := by decide
  have small : ∀ l ∈ locs, l.len < 2 ^ 63 := by
    subst hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> dsimp only <;> (try rw [Nat.mul_assoc]) <;> omega
  have shape' := readAll_shape read
  have acc : Accessible m locs := fun l hl j hj =>
    Mem.perm_implies _ _ _ _ _ _ (shape'.2.2.2 l hl j hj) (perm_any_N _)
  have holds := region_holds place bytes words read small
  have held := loadFields_held fetched
  have accAll : Accessible m (fieldLocs [Vptr b0 o0] RefineCore.spec.fields ++ locs) := by
    intro l hl j hj
    rcases List.mem_append.mp hl with hl | hl
    · exact Mem.perm_implies _ _ _ _ _ _ ((held l hl).2 _ (by simp only [intOfZ_zOfInt]; omega)
        (by simp only [intOfZ_zOfInt]; omega)) (perm_any_N _)
    · exact acc l hl j hj
  have smallAll : ∀ l ∈ fieldLocs [Vptr b0 o0] RefineCore.spec.fields ++ locs, l.len < 2 ^ 63 := by
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · have := fieldLocs_len l hl; omega
    · exact small l hl
  have scrMem : (⟨b0, Ptrofs.add o0 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)), 328, true, false⟩ : Loc) ∈ locs := by
    subst hL; simp
  refine eventually_weaken _ _ _ _ ?post (native s ra (place b0 + bvp o0) (nativeRegions place locs [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10])
    (bv32 level) (bv32 mI) (bv32 nI) c outsN entry
    (rdi _ _ rfl) ret ?len ?ptr ?r9 ?r10 ?lv ?mm ?nn ?lens holds ?pair ?struct ?slot ?slotA ?small ?on)
  case len => subst hL; rfl
  case r9 =>
    subst hL
    simp only [nativeRegions, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, nativeRegion,
      base, List.getElem!_cons_succ, List.getElem!_cons_zero]
    rw [struct_addr, struct_addr, intOfZ_Int_signed]; simp
  case r10 =>
    subst hL
    simp only [nativeRegions, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, nativeRegion,
      base, List.getElem!_cons_succ, List.getElem!_cons_zero]
    rw [struct_addr]
  case lv => have h := field_int place bytes l9; rw [struct_addr] at h; exact h
  case mm => have h := field_int place bytes l10; rw [struct_addr] at h; exact h
  case nn => have h := field_int place bytes l11; rw [struct_addr] at h; exact h
  case ptr =>
    have pf : ∀ {off : Nat} {b' : block} {o' : ptrofs},
        Mem.load .Mint64 m b0 (Ptrofs.unsigned (Ptrofs.add o0 (Ptrofs.repr (ZArith.BinInt.Z.of_nat off)))) = some (.Vptr b' o') →
        _root_.Mem.loadInt s.data.dmem (place b0 + bvp o0 + BitVec.ofNat 64 off) 8 =
          some ((place b' + bvp (Ptrofs.add o' (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)))).toNat : _root_.Int) := by
      intro off b' o' h
      have := ptrs _ _ _ _ h
      rw [struct_addr] at this
      rw [struct_addr]
      simpa using this
    subst hL
    intro k hk
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 := by omega
    · exact pf l0
    · exact pf l1
    · exact pf l2
    · exact pf l3
    · exact pf l4
    · exact pf l5
    · exact pf l6
    · exact pf l7
    · exact pf l8
  case lens =>
    subst hL
    simp [nativeRegions, nativeRegion, RcAsm.rcLengths]
  case pair =>
    have := native_apart place sep (List.pairwise_append.mp disjoint).2.1 acc small
    rw [← nativeRegions_shape' place (xss := [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10]) (by rw [shape'.1]),
      List.pairwise_map] at this
    exact this
  case slot =>
    intro r hr a ha
    obtain ⟨l, hl, e1, e2⟩ := mem_nativeRegions' place hr
    rw [e1, e2] at ha
    exact native_slot place slot acc small l hl a ha
  case slotA =>
    have sl := native_slot place slot accAll smallAll
    have field : ∀ off chunk, (0, off, chunk) ∈ RefineCore.fields → ∀ a,
        Inside (place b0 + bvp o0 + BitVec.ofNat 64 off) (size_chunk_nat chunk) a →
        8 ≤ (a - s.data.regs.rsp.toBitVec).toNat := by
      intro off chunk hf a hin
      have hm := mem_fieldLocs (args := [Vptr b0 o0]) (b := b0) (o := o0) rfl hf
      have := sl _ (List.mem_append_left _ hm) a
      simp only [base] at this
      rw [struct_addr] at this
      exact this hin
    have scr : ∀ a, Inside (place b0 + bvp o0 + 88#64) 328 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat := by
      intro a hin
      have := sl _ (List.mem_append_right _ scrMem) a
      simp only [base] at this
      rw [struct_addr] at this
      exact this hin
    intro a hin
    have ho := (a - (place b0 + bvp o0)).isLt
    simp only [Inside] at hin
    by_cases hj : (a - (place b0 + bvp o0)).toNat < 72
    · apply field _ _ (fields_wide ((a - (place b0 + bvp o0)).toNat / 8) (by omega))
      simp only [Inside]
      rw [offset_shift _ _ _ (by omega)]
      show _ < 8
      omega
    by_cases hk : (a - (place b0 + bvp o0)).toNat < 84
    · apply field _ _ (fields_int (((a - (place b0 + bvp o0)).toNat - 72) / 4) (by omega))
      simp only [Inside]
      rw [offset_shift _ _ _ (by omega)]
      show _ < 4
      omega
    apply pad_slot _ _ a (by omega) hin
    · apply field 80 .Mint32 (by decide)
      simp only [Inside]
      show ((place b0 + bvp o0 + 83#64) - (place b0 + bvp o0 + 80#64)).toNat < 4
      bv_omega
    · apply scr
      simp [Inside]
  case small =>
    intro r hr
    obtain ⟨l, hl, -, e2⟩ := mem_nativeRegions' place hr
    rw [e2]; exact small l hl
  case on =>
    rw [regionBytes_native place shape'.2.1,
      show (fun p : Loc × List byte => p.2.map RefineCells.byteNat) = (fun x => x.map RefineCells.byteNat) ∘ Prod.snd
        from rfl, ← List.map_map, List.map_snd_zip (by rw [shape'.1]; exact Nat.le_refl _)]
    simpa using run
  case struct =>
    intro r hr a ha
    obtain ⟨l, hl, e1, e2⟩ := mem_nativeRegions' place hr
    rw [e1, e2] at ha
    have ap := native_apart place sep disjoint accAll smallAll
    rw [List.map_append, List.pairwise_append] at ap
    have cross := ap.2.2
    have field : ∀ off chunk, (0, off, chunk) ∈ RefineCore.fields →
        ¬ Inside (place b0 + bvp o0 + BitVec.ofNat 64 off) (size_chunk_nat chunk) a := by
      intro off chunk hf hin
      have hm := mem_fieldLocs (args := [Vptr b0 o0]) (b := b0) (o := o0) rfl hf
      have := cross _ (List.mem_map_of_mem hm) _ (List.mem_map_of_mem hl) a
      simp only [base] at this
      rw [struct_addr] at this
      exact this hin ha
    have ho := (a - (place b0 + bvp o0)).isLt
    intro hin
    simp only [Inside] at hin
    by_cases hj : (a - (place b0 + bvp o0)).toNat < 72
    · apply field _ _ (fields_wide ((a - (place b0 + bvp o0)).toNat / 8) (by omega))
      simp only [Inside]
      rw [offset_shift _ _ _ (by omega)]
      show _ < 8
      omega
    · apply field _ _ (fields_int (((a - (place b0 + bvp o0)).toNat - 72) / 4) (by omega))
      simp only [Inside]
      rw [offset_shift _ _ _ (by omega)]
      show _ < 4
      omega
  case post =>
    have olen : outsN.length = locs.length ∧
        ∀ k (h1 : k < locs.length) (h2 : k < outsN.length), outsN[k].length = locs[k].len := by
      have il := shape'.2.1
      subst hL hout
      refine ⟨rfl, fun k h1 h2 => ?_⟩
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨
        k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by simp at h1; omega
      · simpa [RefineCore.encode] using il 0 (by simp) (by simp)
      · simp [RefineCore.encode, ints_length, hPn]
      · simp [RefineCore.encode, ints_length, hPn]
      · simp [RefineCore.encode, intBytes_length]
      · simp [RefineCore.encode, ints_length, hPn]
      · simp [RefineCore.encode, words_length, hPm]
      · simp [RefineCore.encode, words_length, hPm]
      · simp [RefineCore.encode, ints_length, hPn]
      · simp [RefineCore.encode, ints_length, hPn]
      · simp [RefineCore.encode, ints_length, hPn]
      · simp only [RefineCore.encode, List.getElem_cons_succ, List.getElem_cons_zero, List.length_replicate]
        rfl
    have readOnly : ∀ k (hk : k < locs.length), locs[k].writes = false →
        (outsN.map (·.map RefineCells.natByte))[k]? = [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10][k]? := by
      subst hL hout
      intro k hk hw
      have id : ∀ xs : List byte, (xs.map RefineCells.byteNat).map RefineCells.natByte = xs := fun xs => by
        simp [List.map_map, Function.comp_def, natByte_byteNat]
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨
        k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by simp at hk; omega
      all_goals first
        | (simp at hw; done)
        | simp [RefineCore.encode, id]
    rintro u ⟨hpc, hrax, hrsp, hregs, hdf, hfin⟩
    refine ⟨hpc, ⟨ir c, rfl, ?_⟩, hrsp, hregs, hdf,
      written_images place sep (List.pairwise_append.mp disjoint).2.1 read small written readOnly ?_ words bytes
        ptrs ?_⟩
    · rw [hrax]; exact setWidth_ofInt c
    · intro k hk hk'
      simp only [List.getElem_map, List.length_map]
      exact olen.2 k hk (by simpa using hk')
    · intro x
      rw [hfin x]
      exact view_congr _ _ _ (allSame_written place shape'.1 olen.1 olen.2) x

end NautyVerified.Hybrid.RcRealize

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls

/-- Any executable meeting the native contract `RcAsm.RcNative` (the linked bytes of
    `refine_core`) realizes the footprint semantics of `refine_core`. -/
theorem rc_realizes {exe : Executable} (h : RcAsm.RcNative exe) :
    Realizes exe (Footprint.Sem RefineCore.spec) [.DI] (fun _ _ => True) := by
  intro ge rs m t v m' p s ra sem entry regs memory bytes pointers separated slot ret
  have rdi := regs .RDI (by decide)
  obtain ⟨rfl, run⟩ := RcRealize.rc_realize h p.data sem s ra (rs (.IR .RDI)) rfl
    (fun b o e => by rw [e] at rdi; exact rdi) entry (fun b ofs w e => memory b ofs w e) bytes pointers
    separated slot ret
  refine ⟨rfl, eventually_weaken _ _ _ _ ?_ run⟩
  rintro u ⟨pc, ⟨n, rfl, rax⟩, sp, saved, df, words', bytes', ptrs'⟩
  exact ⟨⟨pc, rax, sp, saved, fun b ofs w e => words' b ofs w e, bytes', ptrs', df⟩, trivial⟩

end NautyVerified.Hybrid.Abi
