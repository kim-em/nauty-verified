import Abi
import CellsImage
import IaNative
import NautyVerified.Proofs.IsautomCore.Spec

/-!
# `isautom_core`: the native contract realizes the footprint call

`ia_realize` combines the native contract `IaAsm.IaNative` with the CompCert-side images of
`CellsImage`: from a native entry state whose argument registers and memory realize an event of
`Footprint.Sem IsautomCore.spec`, the native run returns the event's result and realizes its
result memory. The call writes no region, so its result memory is its entry memory. The helpers are
copies of `BcRealize`'s private ones.

`Abi.ia_realizes`: any executable satisfying `IaNative` realizes `Footprint.Sem IsautomCore.spec`
with the register arguments `rdi, rsi, rdx, rcx, r8` in the sense of `Abi.Realizes`.
-/

namespace NautyVerified.Hybrid.IaRealize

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

private theorem byteNat_lt (x : byte) : RefineCells.byteNat x < 256 := by
  have := (toBV x).isLt
  simp only [RefineCells.byteNat, Byte.unsigned, intOfZ_unsigned, Int.toNat_natCast]
  exact this

private theorem u8_toNat' (x : byte) : (u8 x).toNat = RefineCells.byteNat x := by
  rw [u8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (byteNat_lt x)]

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

private theorem base_zero (b : block) (o : ptrofs) :
    place b + bvp (Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0))) = place b + bvp o := by
  simp only [bvp_add, bvp_repr, intOfZ_of_nat, BitVec.ofInt_natCast]
  simp

end

/-- The model's result is a number and its regions are its inputs. -/
private theorem onBytes_some {dg m n : _root_.Int} {ins : List (List Nat)} {res : _root_.Int}
    {outs : List (List Nat)} (h : IsautomCore.onBytes dg m n ins = some (res, outs)) :
    IsautomCore.Dom ⟨n.toNat, m.toNat, dg, RefineCells.wordAt (ins.getD 0 []), RefineCells.intAt (ins.getD 1 [])⟩ ∧
      0 ≤ m ∧ 0 ≤ n := by
  unfold IsautomCore.onBytes at h
  split at h
  · rename_i P hd
    obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp h
    unfold IsautomCore.run at hr
    split at hr
    · rename_i dom
      unfold IsautomCore.decode at hd
      split at hd
      · split at hd
        · rename_i hc
          cases hd; exact ⟨dom, hc.1, hc.2⟩
        · cases hd
      · cases hd
    · cases hr
  · cases h

/-- With no written region, `writeAll` leaves the memory as it is. -/
private theorem writeAll_ro {m m' : mem} : ∀ {ls : List Loc} {outs : List (List byte)},
    (∀ l ∈ ls, l.writes = false) → writeAll m ls outs = some m' → m' = m
  | [], [], _, h => by simp [writeAll] at h; exact h.symm
  | l :: ls, out :: outs, hw, h => by
    simp only [writeAll, hw l (by simp), Bool.false_eq_true, ↓reduceIte] at h
    exact writeAll_ro (fun l' hl' => hw l' (by simp [hl'])) h
  | [], _ :: _, _, h => by simp [writeAll] at h
  | _ :: _, [], _, h => by simp [writeAll] at h

theorem ia_realize {exe : Executable} (native : IaAsm.IaNative exe) (place : block → BitVec 64)
    {ge args m t v m'} (sem : Footprint.Sem IsautomCore.spec ge args m t v m')
    (s : MachineState) (ra : _root_.Int64) (a0 a1 a2 a3 a4 : val) (args_eq : args = [a0, a1, a2, a3, a4])
    (rdi : wordIn place a0 (s.data.regs.get64 .rdi)) (rsi : wordIn place a1 (s.data.regs.get64 .rsi))
    (rdx : wordIn place a2 (s.data.regs.get64 .rdx)) (rcx : wordIn place a3 (s.data.regs.get64 .rcx))
    (r8 : wordIn place a4 (s.data.regs.get64 .r8))
    (entry : s.pc = exe.addrOf 0)
    (words : CellsImage.WordsOk place m s.data.dmem) (bytes : CellsImage.BytesOk place m s.data.dmem)
    (sep : CellsImage.Sep place m)
    (ret : _root_.Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int)) :
    t = E0 ∧ m' = m ∧ Eventually (step1 exe) (fun u => u.pc = ra ∧
      (∃ n, v = .Vlong n ∧ u.data.regs.rax.toBitVec = bv64 n) ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧ u.data.regs.r12 = s.data.regs.r12 ∧
        u.data.regs.r13 = s.data.regs.r13 ∧ u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧ u.data.dmem = s.data.dmem) s := by
  cases sem with
  | exec _ _ _ pv locs ins res outs _ concrete fetched located disjoint read ran written =>
  subst args_eq
  change loadFields m [a0, a1, a2, a3, a4] [] = some pv at fetched
  simp only [loadFields, Option.some.injEq] at fetched
  subst fetched
  simp only [List.append_nil] at located ran disjoint
  change IsautomCore.callRun _ ins = some (v, outs) at ran
  unfold IsautomCore.callRun at ran
  split at ran
  rotate_left
  · cases ran
  rename_i dI mI nI h2 h3 h4
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at h2 h3 h4
  obtain rfl := view_int h2
  obtain rfl := view_int h3
  obtain rfl := view_int h4
  clear h2 h3 h4
  obtain ⟨res', outsN, run, rfl, rfl⟩ : ∃ res' outsN, IsautomCore.onBytes _ _ _ _ = some (res', outsN) ∧
      v = .Vlong (lr res') ∧ outs = outsN.map (·.map RefineCells.natByte) := by
    obtain ⟨⟨res', outsN⟩, h, e⟩ := Option.map_eq_some_iff.mp ran
    simp only [Prod.mk.injEq] at e
    exact ⟨res', outsN, h, e.1.symm, e.2.symm⟩
  clear ran
  change locate [a0, a1, .Vint dI, .Vint mI, .Vint nI]
    (IsautomCore.regions (List.map Footprint.view [a0, a1, .Vint dI, .Vint mI, .Vint nI])) = some locs at located
  simp only [IsautomCore.regions, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Footprint.view, RefineCells.len] at located
  obtain ⟨pb0, po0, rest0, e0, loc0, rfl⟩ := locate_cons located
  obtain ⟨pb1, po1, rest1, e1, loc1, rfl⟩ := locate_cons loc0
  simp only [locate, Option.some.injEq] at loc1
  subst loc1
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e0 e1
  clear loc0
  subst e0
  subst e1
  have mm : m' = m := writeAll_ro (by simp) written
  subst m'
  change Disjoint (fieldLocs _ [] ++ _) at disjoint
  simp only [fieldLocs, List.nil_append] at disjoint
  refine ⟨rfl, rfl, ?_⟩
  have shape := readAll_shape read
  obtain ⟨i0, i1, rfl⟩ : ∃ i0 i1, ins = [i0, i1] := by
    match ins, shape.1 with
    | [i0, i1], _ => exact ⟨i0, i1, rfl⟩
  obtain ⟨dom, hm0, hn0⟩ := onBytes_some run
  have hN : 0 < (intOfZ (Int.signed nI)).toNat ∧ (intOfZ (Int.signed nI)).toNat ≤ 64 * (intOfZ (Int.signed mI)).toNat ∧
      64 * (intOfZ (Int.signed mI)).toNat < 2 ^ 31 := ⟨dom.n_pos, dom.n_le, dom.m_lt⟩
  have hMN : (intOfZ (Int.signed mI)).toNat * (intOfZ (Int.signed nI)).toNat < 2 ^ 56 := by
    have : (intOfZ (Int.signed mI)).toNat < 2 ^ 25 := by omega
    calc (intOfZ (Int.signed mI)).toNat * (intOfZ (Int.signed nI)).toNat ≤ (intOfZ (Int.signed mI)).toNat * 2 ^ 31 :=
          Nat.mul_le_mul (Nat.le_refl _) (by omega)
      _ < 2 ^ 25 * 2 ^ 31 := Nat.mul_lt_mul_of_pos_right this (by decide)
      _ = 2 ^ 56 := by decide
  generalize hL : ([⟨pb0, Ptrofs.add po0 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)),
      8 * (intOfZ (Int.signed mI)).toNat * (intOfZ (Int.signed nI)).toNat, false, true⟩,
      ⟨pb1, Ptrofs.add po1 (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 4 * (intOfZ (Int.signed nI)).toNat, false,
        false⟩] : List Loc) = locs at read disjoint shape
  have small : ∀ l ∈ locs, l.len < 2 ^ 63 := by
    subst hL
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl) <;> dsimp only <;> (try rw [Nat.mul_assoc]) <;> omega
  have shape' := readAll_shape read
  have acc : Accessible m locs := fun l hl j hj =>
    Mem.perm_implies _ _ _ _ _ _ (shape'.2.2.2 l hl j hj) (perm_any_N _)
  have holds := region_holds place bytes words read small
  refine eventually_weaken _ _ _ _ ?post (native s ra (nativeRegions place locs [i0, i1])
    (bv32 dI) (bv32 mI) (bv32 nI) res' outsN entry ret ?len ?rdi ?rsi ?rdx ?rcx ?r8 ?lens holds ?pair ?small ?on)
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
  case rdx => exact rdx
  case rcx => exact rcx
  case r8 => exact r8
  case lens =>
    subst hL
    simp [nativeRegions, nativeRegion, IaAsm.lengths]
  case pair =>
    have := native_apart place sep disjoint acc small
    rw [← nativeRegions_shape' place (xss := [i0, i1]) (by rw [shape'.1]), List.pairwise_map] at this
    exact this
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
    rintro u ⟨hpc, hrax, hrsp, hregs, hdf, hmem⟩
    refine ⟨hpc, ⟨lr res', rfl, ?_⟩, hrsp, hregs, hdf, hmem⟩
    rw [hrax]; simp [lr, bv64_repr, intOfZ_zOfInt]

end NautyVerified.Hybrid.IaRealize

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls

/-- Any executable meeting the native contract `IaAsm.IaNative` (the linked bytes of
    `isautom_core`) realizes the footprint semantics of `isautom_core`, with its five register
    arguments. -/
theorem ia_realizes {exe : Executable} (native : IaAsm.IaNative exe) :
    Realizes exe (Footprint.Sem IsautomCore.spec) [.DI, .SI, .DX, .CX, .R8] (fun _ _ => True) := by
  intro ge rs m t v m' p s ra sem entry regs memory bytes pointers separated slot ret
  obtain ⟨rfl, rfl, run⟩ := IaRealize.ia_realize native p.data sem s ra _ _ _ _ _ rfl
    (regs .RDI (by decide)) (regs .RSI (by decide)) (regs .RDX (by decide)) (regs .RCX (by decide))
    (regs .R8 (by decide)) entry (fun b ofs w h => memory b ofs w h) bytes separated ret
  refine ⟨rfl, eventually_weaken _ _ _ _ ?_ run⟩
  rintro u ⟨pc, ⟨n, rfl, rax⟩, sp, saved, df, hmem⟩
  exact ⟨⟨pc, rax, sp, saved, hmem ▸ memory, hmem ▸ bytes, hmem ▸ pointers, df⟩, trivial⟩

end NautyVerified.Hybrid.Abi
