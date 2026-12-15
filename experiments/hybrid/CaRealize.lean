import Abi
import CellsImage
import CaNative
import NautyVerified.Proofs.CheapautomLeaf.Spec

/-!
# `cheapautom`: the native contract realizes the footprint call

`ca_realize` combines the native contract `CaAsm.CaNative` with the CompCert-side images of
`CellsImage`: from a native entry state whose argument registers and memory realize an event of
`Footprint.Sem CheapautomLeaf.spec`, the native run returns the event's `int` result. The call
writes no region (it has one, `ptn`, when `n > 0`, and none otherwise), so its result memory is
its entry memory. The helpers are copies of `IaRealize`'s private ones.

`Abi.ca_realizes`: any executable satisfying `CaNative` realizes `Footprint.Sem
CheapautomLeaf.spec` with the register arguments `rdi, rsi, rdx, rcx` in the sense of
`Abi.Realizes`.
-/

namespace NautyVerified.Hybrid.CaRealize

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

/-- With no written region, `writeAll` leaves the memory as it is. -/
private theorem writeAll_ro {m m' : mem} : ∀ {ls : List Loc} {outs : List (List byte)},
    (∀ l ∈ ls, l.writes = false) → writeAll m ls outs = some m' → m' = m
  | [], [], _, h => by simp [writeAll] at h; exact h.symm
  | l :: ls, out :: outs, hw, h => by
    simp only [writeAll, hw l (by simp), Bool.false_eq_true, ↓reduceIte] at h
    exact writeAll_ro (fun l' hl' => hw l' (by simp [hl'])) h
  | [], _ :: _, _, h => by simp [writeAll] at h
  | _ :: _, [], _, h => by simp [writeAll] at h

private theorem setWidth_ofInt (c : _root_.Int) : (BitVec.ofInt 64 c).setWidth 32 = bv32 (ir c) := by
  rw [bv32_ir]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have h1 := Int.emod_nonneg c (show ((2 ^ 64 : Nat) : _root_.Int) ≠ 0 by decide)
  have h2 := Int.emod_nonneg c (show ((2 ^ 32 : Nat) : _root_.Int) ≠ 0 by decide)
  have : c % ((2 ^ 64 : Nat) : _root_.Int) % ((2 ^ 32 : Nat) : _root_.Int) = c % ((2 ^ 32 : Nat) : _root_.Int) :=
    Int.emod_emod_of_dvd c (by decide)
  omega

theorem ca_realize {exe : Executable} (native : CaAsm.CaNative exe) (place : block → BitVec 64)
    {ge args m t v m'} (sem : Footprint.Sem CheapautomLeaf.spec ge args m t v m')
    (s : MachineState) (ra : _root_.Int64) (a0 a1 a2 a3 : val) (args_eq : args = [a0, a1, a2, a3])
    (rdi : wordIn place a0 (s.data.regs.get64 .rdi)) (rsi : wordIn place a1 (s.data.regs.get64 .rsi))
    (rdx : wordIn place a2 (s.data.regs.get64 .rdx)) (rcx : wordIn place a3 (s.data.regs.get64 .rcx))
    (entry : s.pc = exe.addrOf 0)
    (words : CellsImage.WordsOk place m s.data.dmem) (bytes : CellsImage.BytesOk place m s.data.dmem)
    (sep : CellsImage.Sep place m)
    (ret : _root_.Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : _root_.Int)) :
    t = E0 ∧ m' = m ∧ Eventually (step1 exe) (fun u => u.pc = ra ∧
      (∃ n, v = .Vint n ∧ u.data.regs.rax.toBitVec.setWidth 32 = bv32 n) ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧ u.data.regs.r12 = s.data.regs.r12 ∧
        u.data.regs.r13 = s.data.regs.r13 ∧ u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧ u.data.dmem = s.data.dmem) s := by
  cases sem with
  | exec _ _ _ pv locs ins res outs _ concrete fetched located disjoint read ran written =>
  subst args_eq
  change loadFields m [a0, a1, a2, a3] [] = some pv at fetched
  simp only [loadFields, Option.some.injEq] at fetched
  subst fetched
  simp only [List.append_nil] at located ran disjoint
  change CheapautomLeaf.callRun _ ins = some (v, outs) at ran
  unfold CheapautomLeaf.callRun at ran
  split at ran
  rotate_left
  · cases ran
  rename_i lI dI nI h1 h2 h3
  simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at h1 h2 h3
  obtain rfl := view_int h1
  obtain rfl := view_int h2
  obtain rfl := view_int h3
  clear h1 h2 h3
  obtain ⟨res', outsN, run, rfl, rfl⟩ : ∃ res' outsN, CheapautomLeaf.onBytes _ _ _ _ = some (res', outsN) ∧
      v = .Vint (ir res') ∧ outs = outsN.map (·.map RefineCells.natByte) := by
    obtain ⟨⟨res', outsN⟩, h, e⟩ := Option.map_eq_some_iff.mp ran
    simp only [Prod.mk.injEq] at e
    exact ⟨res', outsN, h, e.1.symm, e.2.symm⟩
  clear ran
  change locate [a0, .Vint lI, .Vint dI, .Vint nI]
    (CheapautomLeaf.regions (List.map Footprint.view [a0, .Vint lI, .Vint dI, .Vint nI])) = some locs at located
  simp only [CheapautomLeaf.regions, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Footprint.view, RefineCells.len] at located
  simp only [intOfZ_Int_signed] at located
  have hN : (bv32 nI).toInt < 2 ^ 31 := BitVec.toInt_lt
  -- the region `ptn`, when `n > 0`
  have hlocs : ((bv32 nI).toInt.toNat = 0 ∧ locs = []) ∨ ((bv32 nI).toInt.toNat ≠ 0 ∧
      ∃ pb po, a0 = .Vptr pb po ∧
        locs = [⟨pb, Ptrofs.add po (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)), 4 * (bv32 nI).toInt.toNat,
          false, false⟩]) := by
    by_cases hn : (bv32 nI).toInt.toNat = 0
    · rw [if_pos hn] at located
      simp only [locate, Option.some.injEq] at located
      exact .inl ⟨hn, located.symm⟩
    · rw [if_neg hn] at located
      obtain ⟨pb0, po0, rest0, e0, loc0, rfl⟩ := locate_cons located
      simp only [locate, Option.some.injEq] at loc0
      subst loc0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e0
      exact .inr ⟨hn, pb0, po0, e0, rfl⟩
  clear located
  have mm : m' = m := writeAll_ro (by rcases hlocs with ⟨_, rfl⟩ | ⟨_, pb, po, _, rfl⟩ <;> simp) written
  subst m'
  change Disjoint (fieldLocs _ [] ++ _) at disjoint
  simp only [fieldLocs, List.nil_append] at disjoint
  refine ⟨rfl, rfl, ?_⟩
  have small : ∀ l ∈ locs, l.len < 2 ^ 63 := by
    rcases hlocs with ⟨_, rfl⟩ | ⟨_, pb, po, _, rfl⟩
    · simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro l rfl; dsimp only; omega
  have shape' := readAll_shape read
  have acc : Accessible m locs := fun l hl j hj =>
    Mem.perm_implies _ _ _ _ _ _ (shape'.2.2.2 l hl j hj) (perm_any_N _)
  have holds := region_holds place bytes words read small
  refine eventually_weaken _ _ _ _ ?post (native s ra (nativeRegions place locs ins)
    (bv32 lI) (bv32 dI) (bv32 nI) res' outsN entry ret ?rdi rsi rdx rcx ?lens holds ?pair ?small ?on)
  case rdi =>
    intro r hr
    obtain ⟨l, hl, e1, -⟩ := mem_nativeRegions' place hr
    rw [e1]
    rcases hlocs with ⟨_, rfl⟩ | ⟨_, pb, po, rfl, rfl⟩
    · simp at hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      show _ = base place _
      simp only [base]
      rw [base_zero]; exact rdi
  case lens =>
    rw [show (nativeRegions place locs ins).map (·.2.1) =
        ((nativeRegions place locs ins).map fun r => (r.1, r.2.1)).map Prod.snd by
          simp [List.map_map, Function.comp_def],
      nativeRegions_shape' place (by rw [shape'.1])]
    unfold CaAsm.lengths
    rcases hlocs with ⟨hn, rfl⟩ | ⟨hn, pb, po, _, rfl⟩
    · simp [hn]
    · simp [hn]
  case pair =>
    have := native_apart place sep disjoint acc small
    rw [← nativeRegions_shape' place (xss := ins) (by rw [shape'.1]), List.pairwise_map] at this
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
    refine ⟨hpc, ⟨ir res', rfl, ?_⟩, hrsp, hregs, hdf, hmem⟩
    rw [hrax]; exact setWidth_ofInt res'

end NautyVerified.Hybrid.CaRealize

namespace NautyVerified.Hybrid.Abi

open CompCert4Lean Common.Values Common.Events Common.Globalenvs Common.ExternalCalls

/-- Any executable meeting the native contract `CaAsm.CaNative` (the linked bytes of
    `cheapautom` or `cheapautom_sg`) realizes the footprint semantics of `cheapautom`, with its
    four register arguments. -/
theorem ca_realizes {exe : Executable} (native : CaAsm.CaNative exe) :
    Realizes exe (Footprint.Sem CheapautomLeaf.spec) [.DI, .SI, .DX, .CX] (fun _ _ => True) := by
  intro ge rs m t v m' p s ra sem entry regs memory bytes pointers separated slot ret
  obtain ⟨rfl, rfl, run⟩ := CaRealize.ca_realize native p.data sem s ra _ _ _ _ rfl
    (regs .RDI (by decide)) (regs .RSI (by decide)) (regs .RDX (by decide)) (regs .RCX (by decide))
    entry (fun b ofs w h => memory b ofs w h) bytes separated ret
  refine ⟨rfl, eventually_weaken _ _ _ _ ?_ run⟩
  rintro u ⟨pc, ⟨n, rfl, rax⟩, sp, saved, df, hmem⟩
  exact ⟨⟨pc, rax, sp, saved, hmem ▸ memory, hmem ▸ bytes, hmem ▸ pointers, df⟩, trivial⟩

end NautyVerified.Hybrid.Abi
