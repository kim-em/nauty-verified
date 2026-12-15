import Abi
import CellsImage
import PsNative
import NautyVerified.Proofs.PermsetCore.Spec

/-!
# `permset_core`: the native contract realizes the footprint call

`ps_realize` combines the native contract `PsAsm.PsNative` with the CompCert-side images of
`CellsImage`: from a native entry state whose argument registers and memory realize an event of
`Footprint.Sem PermsetCore.spec`, the native run returns the event's result and realizes its
result memory. It follows `IaRealize.ia_realize` for the register arguments and
`TrivRealize.triv_realize` for the written region (`set2`); the helpers are copies of those
files' private ones.

`Abi.ps_realizes`: any executable satisfying `PsNative` realizes `Footprint.Sem PermsetCore.spec`
with the register arguments `rdi, rsi, rdx, rcx, r8` in the sense of `Abi.Realizes`.
-/

namespace NautyVerified.Hybrid.PsRealize

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Lib.Maps CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Hybrid.Footprint NautyVerified.Hybrid.CellsAsm
open NautyVerified.Hybrid.CellsImage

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

private theorem onBytes_some {m n : _root_.Int} {ins : List (List Nat)} {res : _root_.Int}
    {outs : List (List Nat)} (h : PermsetCore.onBytes m n ins = some (res, outs)) :
    ∃ P s, P.n = n.toNat ∧ P.m = m.toNat ∧ PermsetCore.Dom P ∧ res = 0 ∧
      outs = PermsetCore.encode P ins s := by
  unfold PermsetCore.onBytes at h
  split at h
  · rename_i P hd
    obtain ⟨s, hr, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    unfold PermsetCore.run at hr
    split at hr
    · rename_i dom
      unfold PermsetCore.decode at hd
      split at hd
      · split at hd
        · cases hd
          exact ⟨_, s, rfl, rfl, dom, e.1.symm, e.2.symm⟩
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

private theorem base_zero (b : block) (o : ptrofs) :
    place b + bvp (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0))) = place b + bvp o := by
  simp only [bvp_add, bvp_repr, intOfZ_of_nat, BitVec.ofInt_natCast]
  simp

end

theorem ps_realize {exe : Executable} (native : PsAsm.PsNative exe) (place : block → BitVec 64)
    {ge args m t v m'} (sem : Footprint.Sem PermsetCore.spec ge args m t v m')
    (s : MachineState) (ra : _root_.Int64) (a0 a1 a2 a3 a4 : val) (args_eq : args = [a0, a1, a2, a3, a4])
    (rdi : wordIn place a0 (s.data.regs.get64 .rdi)) (rsi : wordIn place a1 (s.data.regs.get64 .rsi))
    (rdx : wordIn place a2 (s.data.regs.get64 .rdx)) (rcx : wordIn place a3 (s.data.regs.get64 .rcx))
    (r8 : wordIn place a4 (s.data.regs.get64 .r8))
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
  change loadFields m [a0, a1, a2, a3, a4] [] = some pv at fetched
  simp only [loadFields, Option.some.injEq] at fetched
  subst fetched
  simp only [List.append_nil] at located ran disjoint
  change PermsetCore.callRun _ ins = some (v, outs) at ran
  unfold PermsetCore.callRun at ran
  split at ran
  rotate_left
  · cases ran
  rename_i mI nI h2 h3
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at h2 h3
  obtain rfl := view_int h2
  obtain rfl := view_int h3
  clear h2 h3
  obtain ⟨res', outsN, run, rfl, rfl⟩ : ∃ res' outsN, PermsetCore.onBytes _ _ _ = some (res', outsN) ∧
      v = .Vlong (lr res') ∧ outs = outsN.map (·.map RefineCells.natByte) := by
    obtain ⟨⟨res', outsN⟩, h, e⟩ := Option.map_eq_some_iff.mp ran
    simp only [Prod.mk.injEq] at e
    exact ⟨res', outsN, h, e.1.symm, e.2.symm⟩
  clear ran
  change locate [a0, a1, .Vint mI, .Vint nI, a4]
    (PermsetCore.regions (List.map Footprint.view [a0, a1, .Vint mI, .Vint nI, a4])) = some locs at located
  simp only [PermsetCore.regions, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Footprint.view, RefineCells.len] at located
  obtain ⟨pb0, po0, rest0, e0, loc0, rfl⟩ := locate_cons located
  obtain ⟨pb1, po1, rest1, e1, loc1, rfl⟩ := locate_cons loc0
  obtain ⟨pb2, po2, rest2, e2, loc2, rfl⟩ := locate_cons loc1
  simp only [locate, Option.some.injEq] at loc2
  subst loc2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e0 e1 e2
  clear loc0 loc1
  subst e0
  subst e1
  subst e2
  change Disjoint (fieldLocs _ [] ++ _) at disjoint
  simp only [fieldLocs, List.nil_append] at disjoint
  have shape := readAll_shape read
  obtain ⟨i0, i1, i2, rfl⟩ : ∃ i0 i1 i2, ins = [i0, i1, i2] := by
    match ins, shape.1 with
    | [i0, i1, i2], _ => exact ⟨i0, i1, i2, rfl⟩
  obtain ⟨P, st, hPn, hPm, dom, rfl, hout⟩ := onBytes_some run
  have hN : 0 < (intOfZ (Int.signed nI)).toNat ∧ (intOfZ (Int.signed nI)).toNat ≤ 64 * (intOfZ (Int.signed mI)).toNat ∧
      64 * (intOfZ (Int.signed mI)).toNat < 2 ^ 31 := by
    rw [← hPn, ← hPm]; exact ⟨dom.n_pos, dom.n_le, dom.m_lt⟩
  generalize hL : ([⟨pb0, Ptrofs.add po0 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)),
      8 * (intOfZ (Int.signed mI)).toNat, false, true⟩,
      ⟨pb1, Ptrofs.add po1 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 8 * (intOfZ (Int.signed mI)).toNat, true,
        true⟩,
      ⟨pb2, Ptrofs.add po2 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 4 * (intOfZ (Int.signed nI)).toNat, false,
        false⟩] : List Loc) = locs at read written disjoint shape
  have small : ∀ l ∈ locs, l.len < 2 ^ 63 := by
    subst hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl | rfl) <;> dsimp only <;> omega
  have shape' := readAll_shape read
  have acc : Accessible m locs := fun l hl j hj =>
    Mem.perm_implies _ _ _ _ _ _ (shape'.2.2.2 l hl j hj) (perm_any_N _)
  have holds := region_holds place bytes words read small
  refine eventually_weaken _ _ _ _ ?post (native s ra (nativeRegions place locs [i0, i1, i2])
    (bv32 mI) (bv32 nI) 0 outsN entry ret ?len ?rdi ?rsi rdx rcx ?r8 ?lens holds ?pair ?slot ?small ?on)
  case len => subst hL; rfl
  case rdi =>
    subst hL
    show _ = base place _
    simp only [base]
    rw [base_zero]; exact rdi
  case rsi =>
    subst hL
    show _ = base place _
    simp only [base]
    rw [base_zero]; exact rsi
  case r8 =>
    subst hL
    show _ = base place _
    simp only [base]
    rw [base_zero]; exact r8
  case lens =>
    subst hL
    simp [nativeRegions, nativeRegion, PsAsm.lengths]
  case pair =>
    have := native_apart place sep disjoint acc small
    rw [← nativeRegions_shape' place (xss := [i0, i1, i2]) (by rw [shape'.1]), List.pairwise_map] at this
    exact this
  case slot =>
    intro r hr a ha
    obtain ⟨l, hl, e1, e2⟩ := mem_nativeRegions' place hr
    rw [e1, e2] at ha
    exact native_slot place slot acc small l hl a ha
  case small =>
    intro r hr
    obtain ⟨l, hl, -, e2⟩ := mem_nativeRegions' place hr
    rw [e2]; exact small l hl
  case on =>
    rw [regionBytes_native place shape'.2.1,
      show (fun p : Loc × List byte => p.2.map RefineCells.byteNat) = (fun x => x.map RefineCells.byteNat) ∘ Prod.snd
        from rfl, ← List.map_map, List.map_snd_zip (by rw [shape'.1]; exact Nat.le_refl _)]
    simpa using run
  case post =>
    have olen : outsN.length = locs.length ∧
        ∀ k (h1 : k < locs.length) (h2 : k < outsN.length), outsN[k].length = locs[k].len := by
      have il := shape'.2.1
      subst hL hout
      refine ⟨rfl, fun k h1 h2 => ?_⟩
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by simp at h1; omega
      · simpa [PermsetCore.encode] using il 0 (by simp) (by simp)
      · simp [PermsetCore.encode, words_length, hPm]
      · simpa [PermsetCore.encode] using il 2 (by simp) (by simp)
    have readOnly : ∀ k (hk : k < locs.length), locs[k].writes = false →
        (outsN.map (·.map RefineCells.natByte))[k]? = [i0, i1, i2][k]? := by
      subst hL hout
      intro k hk hw
      have id : ∀ xs : List byte, (xs.map RefineCells.byteNat).map RefineCells.natByte = xs := fun xs => by
        simp [List.map_map, Function.comp_def, natByte_byteNat]
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
      all_goals first
        | (simp at hw; done)
        | simp [PermsetCore.encode, id]
    rintro u ⟨hpc, hrax, hrsp, hregs, hdf, hfin⟩
    refine ⟨hpc, ⟨lr 0, rfl, ?_⟩, hrsp, hregs, hdf,
      written_images place sep disjoint read small written readOnly ?_ words bytes ptrs ?_⟩
    · rw [hrax]; simp [lr, bv64_repr, intOfZ_zOfInt]
    · intro k hk hk'
      simp only [List.getElem_map, List.length_map]
      exact olen.2 k hk (by simpa using hk')
    · intro x
      rw [hfin x]
      exact view_congr _ _ _ (allSame_written place shape'.1 olen.1 olen.2) x

end NautyVerified.Hybrid.PsRealize

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls

/-- Any executable meeting the native contract `PsAsm.PsNative` (the linked bytes of
    `permset_core`) realizes the footprint semantics of `permset_core`, with its five register
    arguments. -/
theorem ps_realizes {exe : Executable} (native : PsAsm.PsNative exe) :
    Realizes exe (Footprint.Sem PermsetCore.spec) [.DI, .SI, .DX, .CX, .R8] (fun _ _ => True) := by
  intro ge rs m t v m' p s ra sem entry regs memory bytes pointers separated slot ret
  obtain ⟨rfl, run⟩ := PsRealize.ps_realize native p.data sem s ra _ _ _ _ _ rfl
    (regs .RDI (by decide)) (regs .RSI (by decide)) (regs .RDX (by decide)) (regs .RCX (by decide))
    (regs .R8 (by decide)) entry (fun b ofs w h => memory b ofs w h) bytes pointers separated slot ret
  refine ⟨rfl, eventually_weaken _ _ _ _ ?_ run⟩
  rintro u ⟨pc, ⟨n, rfl, rax⟩, sp, saved, df, words', bytes', ptrs'⟩
  exact ⟨⟨pc, rax, sp, saved, fun b ofs w h => words' b ofs w h, bytes', ptrs', df⟩, trivial⟩

end NautyVerified.Hybrid.Abi
