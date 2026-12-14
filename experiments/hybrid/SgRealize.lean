import SgImage
import SgNative
import NautyVerified.Proofs.Sparse.RefineSg.Spec

/-!
# `refine_sg_pure`: the native contract realizes the footprint call

`sg_realize` combines the native contract `SgAsm.SgNative` with the CompCert-side images
of `CellsImage` (through `SgImage`, for regions up to `2 ^ 64` bytes): from a native entry
state that realizes the entry memory of an event of `Footprint.Sem RefineSg.spec`, the
native run returns the event's result and realizes its result memory. It is
`CellsRealize.cells_realize` for `refine_sg_pure`.
-/

namespace NautyVerified.Hybrid.SgRealize

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Lib.Maps CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Hybrid.Footprint NautyVerified.Hybrid.CellsAsm
open NautyVerified.Hybrid.CellsImage NautyVerified.Sparse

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

private theorem sg_byteNat : RefineSg.byteNat = RefineCells.byteNat := rfl

private theorem sg_natByte : RefineSg.natByte = RefineCells.natByte := rfl

private theorem onBytes_some {s1 s2 el lc level n m na init : _root_.Int} {ins : List (List Nat)} {lc' : Nat}
    {outs : List (List Nat)} (h : RefineSg.onBytes s1 s2 el lc level n m na init ins = some (lc', outs)) :
    ∃ P st st', P.n = n.toNat ∧ P.m = m.toNat ∧ P.vm1sz = s1.toNat ∧ P.vm2sz = s2.toNat ∧
      P.elen = el.toNat ∧ RefineSg.Dom P st ∧ outs = RefineSg.encode P st' ins ∧ ins.length = 13 := by
  unfold RefineSg.onBytes at h
  split at h
  · rename_i P st hd
    obtain ⟨st', hr, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    unfold RefineSg.run at hr
    split at hr
    · rename_i dom
      unfold RefineSg.decode at hd
      split at hd
      · split at hd
        · cases hd
          exact ⟨_, _, st', rfl, rfl, rfl, rfl, rfl, dom, e.2.symm, rfl⟩
        · cases hd
      · cases hd
    · cases hr
  · cases h

private theorem leBytes_length (w v : Nat) : (RefineSg.leBytes w v).length = w := by
  simp [RefineSg.leBytes]

private theorem sBytes_length (w : Nat) (v : _root_.Int) : (RefineSg.sBytes w v).length = w := by
  simp [RefineSg.sBytes, leBytes_length]

private theorem arr_length (w : Nat) (f : Nat → _root_.Int) : ∀ len, (RefineSg.arr w f len).length = w * len
  | 0 => rfl
  | len + 1 => by
    have := arr_length w f len
    simp only [RefineSg.arr, List.range_succ, List.flatMap_append, List.length_append] at this ⊢
    simp [this, sBytes_length]
    rw [Nat.mul_succ]

private theorem words_length (f : Nat → BitVec 64) : ∀ len, (RefineSg.words f len).length = 8 * len
  | 0 => rfl
  | len + 1 => by
    have := words_length f len
    simp only [RefineSg.words, List.range_succ, List.flatMap_append, List.length_append] at this ⊢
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

private theorem fields_wide : ∀ q < 16, ((0, 8 * q, memory_chunk.Mint64) : Nat × Nat × memory_chunk) ∈ RefineSg.fields := by
  decide

private theorem fields_int : ∀ q < 5, ((0, 128 + 4 * q, memory_chunk.Mint32) : Nat × Nat × memory_chunk) ∈ RefineSg.fields := by
  decide

end

theorem sg_realize {exe : Executable} (native : SgAsm.SgNative exe) (place : block → BitVec 64)
    {ge args m t v m'} (sem : Footprint.Sem RefineSg.spec ge args m t v m')
    (s : MachineState) (ra : _root_.Int64) (a : val) (args_eq : args = [a])
    (rdi : ∀ b o, a = .Vptr b o → s.data.regs.get64 .rdi = place b + bvp o)
    (entry : s.pc = exe.addrOf 0)
    (words : CellsImage.WordsOk place m s.data.dmem) (bytes : CellsImage.BytesOk place m s.data.dmem)
    (ptrs : CellsImage.PtrsOk place m s.data.dmem) (sep : CellsImage.Sep place m)
    (slot : CellsImage.SlotOk place m s.data.regs.rsp.toBitVec)
    (ret : _root_.Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int)) :
    t = E0 ∧ Eventually (step1 exe) (fun u => u.pc = ra ∧
      (∃ n, v = .Vlong n ∧ u.data.regs.rax.toBitVec = bv64 n) ∧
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
  change loadFields m [a] RefineSg.fields = some pv at fetched
  unfold RefineSg.fields at fetched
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
  obtain ⟨b12, o12, v12, r12, a12, l12, c12, f12, rfl⟩ := loadFields_cons f11
  obtain ⟨b13, o13, v13, r13, a13, l13, c13, f13, rfl⟩ := loadFields_cons f12
  obtain ⟨b14, o14, v14, r14, a14, l14, c14, f14, rfl⟩ := loadFields_cons f13
  obtain ⟨b15, o15, v15, r15, a15, l15, c15, f15, rfl⟩ := loadFields_cons f14
  obtain ⟨b16, o16, v16, r16, a16, l16, c16, f16, rfl⟩ := loadFields_cons f15
  obtain ⟨b17, o17, v17, r17, a17, l17, c17, f17, rfl⟩ := loadFields_cons f16
  obtain ⟨b18, o18, v18, r18, a18, l18, c18, f18, rfl⟩ := loadFields_cons f17
  obtain ⟨b19, o19, v19, r19, a19, l19, c19, f19, rfl⟩ := loadFields_cons f18
  obtain ⟨b20, o20, v20, r20, a20, l20, c20, f20, rfl⟩ := loadFields_cons f19
  simp only [loadFields, Option.some.injEq] at f20
  subst f20
  simp only [List.getElem?_cons_zero, Option.some.injEq] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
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
  obtain ⟨rfl, rfl⟩ := a12
  obtain ⟨rfl, rfl⟩ := a13
  obtain ⟨rfl, rfl⟩ := a14
  obtain ⟨rfl, rfl⟩ := a15
  obtain ⟨rfl, rfl⟩ := a16
  obtain ⟨rfl, rfl⟩ := a17
  obtain ⟨rfl, rfl⟩ := a18
  obtain ⟨rfl, rfl⟩ := a19
  obtain ⟨rfl, rfl⟩ := a20
  change RefineSg.callRun _ ins = some (v, outs) at ran
  unfold RefineSg.callRun at ran
  split at ran
  rotate_left
  · cases ran
  rename_i _ _ _ _ _ _ _ _ _ s1 s2 el lc level nI mI na init h13 h14 h15 h16 h17 h18 h19 h20 h21
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.some.injEq] at h13 h14 h15 h16 h17 h18 h19 h20 h21
  obtain rfl := view_long h13
  obtain rfl := view_long h14
  obtain rfl := view_long h15
  obtain rfl := view_long h16
  obtain rfl := view_int h17
  obtain rfl := view_int h18
  obtain rfl := view_int h19
  obtain rfl := view_int h20
  obtain rfl := view_int h21
  clear h13 h14 h15 h16 h17 h18 h19 h20 h21 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  obtain ⟨lc', outsN, run, rfl, rfl⟩ : ∃ lc' outsN, RefineSg.onBytes _ _ _ _ _ _ _ _ _ _ = some (lc', outsN) ∧
      v = .Vlong (lr lc') ∧ outs = outsN.map (·.map RefineSg.natByte) := by
    obtain ⟨⟨lc', outsN⟩, h, e⟩ := Option.map_eq_some_iff.mp ran
    simp only [Prod.mk.injEq] at e
    exact ⟨lc', outsN, h, e.1.symm, e.2.symm⟩
  clear ran
  change locate (Vptr b0 o0 :: [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, .Vlong s1, .Vlong s2, .Vlong el, .Vlong lc, .Vint level, .Vint nI, .Vint mI, .Vint na, .Vint init])
    (RefineSg.regions (List.map Footprint.view (Vptr b0 o0 :: [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, .Vlong s1, .Vlong s2, .Vlong el, .Vlong lc, .Vint level, .Vint nI, .Vint mI, .Vint na, .Vint init]))) = some locs at located
  simp only [RefineSg.regions, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Footprint.view, RefineSg.len] at located
  obtain ⟨pb0, po0, rest0, e0, loc0, hL⟩ := locate_cons located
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
  obtain ⟨pb11, po11, rest11, e11, loc11, rfl⟩ := locate_cons loc10
  obtain ⟨pb12, po12, rest12, e12, loc12, rfl⟩ := locate_cons loc11
  simp only [locate, Option.some.injEq] at loc12
  subst loc12
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  clear loc0 loc1 loc2 loc3 loc4 loc5 loc6 loc7 loc8 loc9 loc10 loc11
  subst e0
  subst e1
  subst e2
  subst e3
  subst e4
  subst e5
  subst e6
  subst e7
  subst e8
  subst e9
  subst e10
  subst e11
  obtain ⟨rfl, rfl⟩ := e12
  dsimp only at hL
  try dsimp only at read written disjoint
  have shape := readAll_shape read
  have hlen : ins.length = 13 := by rw [shape.1, hL]; rfl
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, rfl⟩ :
      ∃ i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12, ins = [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12] := by
    match ins, hlen with
    | [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12], _ =>
      exact ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, rfl⟩
  obtain ⟨P, st, st', hPn, hPm, hP1, hP2, hPe, dom, hout, -⟩ := onBytes_some run
  have hN : 0 < (intOfZ (Int.signed nI)).toNat ∧ (intOfZ (Int.signed nI)).toNat ≤ 64 * (intOfZ (Int.signed mI)).toNat ∧
      64 * (intOfZ (Int.signed mI)).toNat < 2 ^ 31 := by
    rw [← hPn, ← hPm]; exact ⟨dom.n_pos, dom.n_le, dom.m_lt⟩
  have acc : Accessible m locs := fun l hl j hj =>
    Mem.perm_implies _ _ _ _ _ _ (shape.2.2.2 l hl j hj) (perm_any_N _)
  have held := loadFields_held fetched
  have accAll : Accessible m (fieldLocs [Vptr b0 o0] RefineSg.spec.fields ++ locs) := by
    intro l hl j hj
    rcases List.mem_append.mp hl with hl | hl
    · exact Mem.perm_implies _ _ _ _ _ _ ((held l hl).2 _ (by simp only [intOfZ_zOfInt]; omega)
        (by simp only [intOfZ_zOfInt]; omega)) (perm_any_N _)
    · exact acc l hl j hj
  have hf0 := mem_fieldLocs (args := [Vptr b0 o0]) (b := b0) (o := o0) rfl (fields_wide 0 (by decide))
  have small : ∀ l ∈ locs, l.len < 2 ^ 64 := by
    intro l hl
    refine SgImage.len_lt place sep (fun j hj => accAll l (List.mem_append_right _ hl) j hj)
      (accAll _ (List.mem_append_left _ hf0) 0 (by show 0 < size_chunk_nat .Mint64; decide)) (by show 0 < size_chunk_nat .Mint64; decide) ?_
    exact (List.pairwise_append.mp disjoint).2.2 _ hf0 _ hl
  have holds := SgImage.region_holds place bytes words read small
  refine eventually_weaken _ _ _ _ ?post (native s ra (place b0 + bvp o0)
    (nativeRegions place locs [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12])
    (bv64 s1) (bv64 s2) (bv64 el) (bv64 lc) (bv32 level) (bv32 nI) (bv32 mI) (bv32 na) (bv32 init) lc' outsN entry
    (rdi _ _ rfl) ret ?len ?ptr ?r12 ?f96 ?f104 ?f112 ?f120 ?f128 ?f132 ?f136 ?f140 ?f144 ?lens holds ?pair ?struct
    ?slot ?small ?on)
  case len => subst hL; rfl
  case r12 =>
    subst hL
    simp only [nativeRegions, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, nativeRegion,
      base]
    show place b0 + bvp (Ptrofs.add o0 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 148))) = _
    rw [struct_addr]; rfl
  case f96 => have h := words _ _ _ l12; rw [struct_addr] at h; exact h
  case f104 => have h := words _ _ _ l13; rw [struct_addr] at h; exact h
  case f112 => have h := words _ _ _ l14; rw [struct_addr] at h; exact h
  case f120 => have h := words _ _ _ l15; rw [struct_addr] at h; exact h
  case f128 => have h := field_int place bytes l16; rw [struct_addr] at h; exact h
  case f132 => have h := field_int place bytes l17; rw [struct_addr] at h; exact h
  case f136 => have h := field_int place bytes l18; rw [struct_addr] at h; exact h
  case f140 => have h := field_int place bytes l19; rw [struct_addr] at h; exact h
  case f144 => have h := field_int place bytes l20; rw [struct_addr] at h; exact h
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
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨
      k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    · exact pf l0
    · exact pf l1
    · exact pf l2
    · exact pf l3
    · exact pf l4
    · exact pf l5
    · exact pf l6
    · exact pf l7
    · exact pf l8
    · exact pf l9
    · exact pf l10
    · exact pf l11
  case lens =>
    subst hL
    simp [nativeRegions, nativeRegion, SgAsm.lengths]
  case pair =>
    have := SgImage.native_apart place sep (List.pairwise_append.mp disjoint).2.1 acc small
    rw [← nativeRegions_shape' place (xss := [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12])
      (by rw [shape.1]), List.pairwise_map] at this
    exact this
  case slot =>
    intro r hr a ha
    obtain ⟨l, hl, e1, e2⟩ := mem_nativeRegions' place hr
    rw [e1, e2] at ha
    exact SgImage.native_slot place slot acc small l hl a ha
  case small =>
    intro r hr
    obtain ⟨l, hl, -, e2⟩ := mem_nativeRegions' place hr
    rw [e2]; exact small l hl
  case on =>
    rw [regionBytes_native place shape.2.1,
      show (fun p : Loc × List byte => p.2.map RefineCells.byteNat) = (fun x => x.map RefineCells.byteNat) ∘ Prod.snd
        from rfl, ← List.map_map, List.map_snd_zip (by rw [shape.1]; exact Nat.le_refl _)]
    simpa [sg_byteNat] using run
  case struct =>
    intro r hr a ha
    obtain ⟨l, hl, e1, e2⟩ := mem_nativeRegions' place hr
    rw [e1, e2] at ha
    have ap := SgImage.native_apart place sep disjoint accAll
      (fun l hl => by
        rcases List.mem_append.mp hl with hl | hl
        · have := fieldLocs_len l hl; omega
        · exact small l hl)
    rw [List.map_append, List.pairwise_append] at ap
    have cross := ap.2.2
    have field : ∀ off chunk, (0, off, chunk) ∈ RefineSg.fields →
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
    by_cases hj : (a - (place b0 + bvp o0)).toNat < 128
    · apply field _ _ (fields_wide ((a - (place b0 + bvp o0)).toNat / 8) (by omega))
      simp only [Inside]
      rw [offset_shift _ _ _ (by omega)]
      show _ < 8
      omega
    · apply field _ _ (fields_int (((a - (place b0 + bvp o0)).toNat - 128) / 4) (by omega))
      simp only [Inside]
      rw [offset_shift _ _ _ (by omega)]
      show _ < 4
      omega
  case post =>
    have olen : outsN.length = locs.length ∧
        ∀ k (h1 : k < locs.length) (h2 : k < outsN.length), outsN[k].length = locs[k].len := by
      have il := shape.2.1
      subst hL hout
      refine ⟨rfl, fun k h1 h2 => ?_⟩
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨
        k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by simp at h1; omega
      · simp [RefineSg.encode, arr_length, hPn]
      · simp [RefineSg.encode, arr_length, hPn]
      · simp [RefineSg.encode, words_length, hPm]
      · simpa [RefineSg.encode] using il 3 (by simp) (by simp)
      · simpa [RefineSg.encode] using il 4 (by simp) (by simp)
      · simpa [RefineSg.encode] using il 5 (by simp) (by simp)
      · simp [RefineSg.encode, arr_length, hPn]
      · simp [RefineSg.encode, arr_length, hPn]
      · simp [RefineSg.encode, arr_length, hPn]
      · simp [RefineSg.encode, arr_length, hPn]
      · simp [RefineSg.encode, arr_length, hP1]
      · simp [RefineSg.encode, arr_length, hP2]
      · have := il 12 (by simp) (by simp)
        simp at this
        simp [RefineSg.encode, arr_length, sBytes_length, this]
    have readOnly : ∀ k (hk : k < locs.length), locs[k].writes = false →
        (outsN.map (·.map RefineSg.natByte))[k]? = [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12][k]? := by
      subst hL hout
      intro k hk hw
      have id : ∀ xs : List byte, (xs.map RefineSg.byteNat).map RefineSg.natByte = xs := fun xs => by
        simp [List.map_map, Function.comp_def, sg_byteNat, sg_natByte, natByte_byteNat]
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨
        k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by simp at hk; omega
      all_goals first
        | (simp at hw; done)
        | simp [RefineSg.encode, id]
    rintro u ⟨hpc, hrax, hrsp, hregs, hdf, hfin⟩
    refine ⟨hpc, ⟨lr lc', rfl, ?_⟩, hrsp, hregs, hdf,
      SgImage.written_images place sep (List.pairwise_append.mp disjoint).2.1 read small written readOnly ?_ words bytes
        ptrs ?_⟩
    · rw [hrax]; simp [lr, bv64_repr, intOfZ_zOfInt]
    · intro k hk hk'
      simp only [List.getElem_map, List.length_map]
      exact olen.2 k hk (by simpa using hk')
    · intro x
      rw [hfin x]
      rw [sg_natByte]
      exact view_congr _ _ _ (allSame_written place shape.1 olen.1 olen.2) x

end NautyVerified.Hybrid.SgRealize
