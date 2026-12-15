import NautyVerified.Proofs.PermsetCore.C.Zero
import NautyVerified.Proofs.PermsetCore.FunSpec
import NautyVerified.Proofs.RefineCells.Entry

/-!
# From `permset_core`'s precondition to the start of its body

`pre_start`: the premises of `Footprint.Sem PermsetCore.spec` on the five arguments
(`PermsetCore.Pre`) give the three regions at their arguments' addresses (`psLocs`), the model's
inputs `P` (`decode` of the region bytes) on its domain with its final contents `sF`, `set1`'s
words as `long` loads, `perm`'s entries below `n` as `int` loads, and `set2`'s words as a
writable `long` array (whatever they hold: a wide region's words load as `long`s).
-/

namespace NautyVerified.Proofs.PermsetCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Hybrid.Footprint
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.RefineCells (RO base W64 readAll_cons locate_cons add_repr0 ro_entry
  int_loads mapM_byteOf_some va_of_range zofNat ir_signed)
open NautyVerified.RefineCells (byteNat natByte wordAt intAt)
open NautyVerified.PermsetCore (Par Dom)

set_option linter.unusedSimpArgs false

/-- The three regions at their addresses. -/
def psLocs (b1 : block) (o1 : ptrofs) (b2 : block) (o2 : ptrofs) (bp : block) (op : ptrofs)
    (M N : Nat) : List Loc :=
  [⟨b1, o1, 8 * M, false, true⟩, ⟨b2, o2, 8 * M, true, true⟩, ⟨bp, op, 4 * N, false, false⟩]

/-- What the precondition gives the body. -/
structure Start (args : List val) (m : mem) where
  b1 : block
  o1 : ptrofs
  b2 : block
  o2 : ptrofs
  bp : block
  op : ptrofs
  mm : Lib.Integers.int
  nn : Lib.Integers.int
  P : Par
  sF : Nat → BitVec 64
  ins : List (List byte)
  args_eq : args = [.Vptr b1 o1, .Vptr b2 o2, .Vint mm, .Vint nn, .Vptr bp op]
  located : locate (args ++ []) (PermsetCore.spec.regions ((args ++ []).map view)) =
    some (psLocs b1 o1 b2 o2 bp op P.m P.n)
  distinct : b1 ≠ b2 ∧ b1 ≠ bp ∧ b2 ≠ bp
  read : readAll m (psLocs b1 o1 b2 o2 bp op P.m P.n) = some ins
  ran : PermsetCore.spec.run ((args ++ []).map view) ins =
    some (.Vlong (lr 0), [ins.getD 0 [], (RefineCells.words sF P.m).map natByte, ins.getD 2 []])
  run : PermsetCore.run P = some sF
  dom : Dom P
  mm_eq : mm = ir P.m
  nn_eq : nn = ir P.n
  s1 : RO m b1 (base o1) P.set1 P.m
  pfit : base op + 4 * P.n < 2 ^ 64
  pl : ∀ i < P.n, Mem.load .Mint32 m bp (elemOfs .Mint32 (base op) i) = some (.Vint (ir (P.perm i)))
  v2 : Nat → val
  a2 : ArrayAt m .Mint64 b2 (base o2) v2 P.m
  wr2 : Mem.range_perm m b2 (Ptrofs.unsigned o2)
    (ZArith.BinInt.Z.add (Ptrofs.unsigned o2) (ZArith.BinInt.Z.of_nat (8 * P.m))) Cur Writable

theorem readBytes_len {m : mem} {l : Loc} {bs : List memval}
    (h : Mem.loadbytes m l.b (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len) = some bs) :
    bs.length = l.len := by
  have := Mem.loadbytes_length _ _ _ _ _ h
  rw [this]; simp [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]

theorem pre_start {args : List val} {m : mem} (h : PermsetCore.Pre args m) : Nonempty (Start args m) := by
  obtain ⟨b1, o1, b2, o2, mm, nn, bp, op, ptrs, locs, ins, res, outs, rfl, hfld, hloc, hdist, hread,
    hrun, hok⟩ := h
  have hptrs : ptrs = [] := by
    simp only [PermsetCore.spec, loadFields, Option.some.injEq] at hfld; exact hfld.symm
  subst hptrs
  -- the regions
  have hloc0 := hloc
  simp only [PermsetCore.spec, PermsetCore.regions] at hloc
  obtain ⟨c1, q1, r1, h1, hl1, rfl⟩ := locate_cons hloc
  obtain ⟨c2, q2, r2, h2, hl2, rfl⟩ := locate_cons hl1
  obtain ⟨c3, q3, r3, h3, hl3, rfl⟩ := locate_cons hl2
  simp only [locate, Option.some.injEq] at hl3
  subst hl3
  simp only [List.append_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    val.Vptr.injEq] at h1 h2 h3
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨rfl, rfl⟩ := h3
  simp only [add_repr0] at hloc0 hdist hread hok
  -- the model's run
  simp only [PermsetCore.spec, PermsetCore.callRun, List.append_nil, List.map_cons, List.map_nil,
    view, List.getElem?_cons_succ, List.getElem?_cons_zero] at hrun
  simp only [PermsetCore.onBytes] at hrun
  -- the bytes
  obtain ⟨bs1, xs1, rest1, -, ha1, hb1, hr1, hrd1, rfl⟩ := readAll_cons hread
  obtain ⟨bs2, xs2, rest2, -, ha2, hb2, hr2, hrd2, rfl⟩ := readAll_cons hrd1
  obtain ⟨bsp, xsp, rest3, -, -, hbp, hrp, hrd3, rfl⟩ := readAll_cons hrd2
  simp only [readAll, Option.some.injEq] at hrd3
  subst hrd3
  simp only [List.map_cons, List.map_nil] at hrun
  by_cases hnn : 0 ≤ intOfZ (Int.signed mm) ∧ 0 ≤ intOfZ (Int.signed nn)
  case neg =>
    simp only [PermsetCore.decode, if_neg hnn] at hrun
    obtain ⟨_, _, h, -⟩ := hrun
  simp only [PermsetCore.decode, if_pos hnn, Option.map_some] at hrun
  generalize hP : (⟨(intOfZ (Int.signed nn)).toNat, (intOfZ (Int.signed mm)).toNat,
    wordAt (xs1.map byteNat), intAt (xsp.map byteNat)⟩ : Par) = P at hrun
  cases hs : PermsetCore.run P with
  | none => rw [hs] at hrun; cases hrun
  | some sF =>
  rw [hs] at hrun
  have hdom : Dom P := by
    simp only [PermsetCore.run] at hs; split at hs
    · assumption
    · cases hs
  have hPm : P.m = (intOfZ (Int.signed mm)).toNat := by rw [← hP]
  have hPn : P.n = (intOfZ (Int.signed nn)).toNat := by rw [← hP]
  have hmm : mm = ir P.m := by
    rw [hPm, Int.toNat_of_nonneg hnn.1, ir_signed]
  have hnn' : nn = ir P.n := by
    rw [hPn, Int.toNat_of_nonneg hnn.2, ir_signed]
  have hM := hdom.m_lt
  have hn := hdom.n_le
  have hRL : RefineCells.len (some (val.Vint mm)) = P.m := by simp [RefineCells.len, hPm]
  have hRN : RefineCells.len (some (val.Vint nn)) = P.n := by simp [RefineCells.len, hPn]
  simp only [List.append_nil, List.map_cons, List.map_nil, view, List.getElem?_cons_succ,
    List.getElem?_cons_zero] at hloc0 hdist hread hok hb1 hb2 hbp ha1 ha2 hr1 hr2
  simp only [hRL, hRN] at hloc0 hdist hread hok hb1 hb2 hbp ha1 ha2 hr1 hr2
  -- alignment and fit
  have ok1 := hok 0 _ rfl
  have ok2 := hok 1 _ rfl
  have ok3 := hok 2 _ rfl
  simp only [PermsetCore.aligns, List.getD_cons_zero, List.getD_cons_succ] at ok1 ok2 ok3
  have hs1 : RO m b1 (base o1) P.set1 P.m := by
    have := ro_entry hb1 hr1 ok1.1 (by have := ok1.2.1; unfold base; push_cast at this ⊢; omega)
    have e : P.set1 = wordAt (xs1.map byteNat) := by rw [← hP]
    rw [e]; exact this
  have hbsp := mapM_byteOf_some hrp
  subst hbsp
  have hpl : ∀ i < P.n, Mem.load .Mint32 m bp (elemOfs .Mint32 (base op) i) =
      some (.Vint (ir (P.perm i))) := by
    intro i hi
    have hl' : Mem.loadbytes m bp (zOfInt (base op)) (zOfInt (4 * P.n : Nat)) = some (xsp.map .Byte) := by
      rw [show zOfInt (base op) = Ptrofs.unsigned op from zOfInt_intOfZ _, ← zofNat]; exact hbp
    have := int_loads hl' ok3.1 i hi
    simp only [elemOfs, show csize .Mint32 = 4 from rfl]
    have e : P.perm = intAt (xsp.map byteNat) := by rw [← hP]
    rw [e]; exact this
  have hro2 := ro_entry hb2 hr2 ok2.1 (by have := ok2.2.1; unfold base; push_cast at this ⊢; omega)
  have hwr2 : Mem.range_perm m b2 (Ptrofs.unsigned o2)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned o2) (ZArith.BinInt.Z.of_nat (8 * P.m))) Cur Writable :=
    ok2.2.2 trivial
  have ha2 : ArrayAt m .Mint64 b2 (base o2) (W64 (wordAt (xs2.map byteNat))) P.m := by
    have c8 : csize .Mint64 = 8 := rfl
    have hr := hwr2
    rw [show Ptrofs.unsigned o2 = zOfInt (base o2) from (zOfInt_intOfZ _).symm] at hr
    refine ⟨hro2.base_nonneg, by rw [c8]; exact hro2.fits, hro2.load, fun i hi => ?_⟩
    refine va_of_range hr (by rw [intOfZ_zOfInt, c8]; omega) (by rw [intOfZ_zOfInt, c8]; omega) ?_
    show (8 : Int) ∣ _
    rw [c8]
    exact Int.dvd_add ok2.1 (Int.dvd_mul_right 8 _)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.Pairwise.nil, and_true] at hdist
  refine ⟨Start.mk b1 o1 b2 o2 bp op mm nn P sF [xs1, xs2, xsp] rfl ?_ ⟨hdist.1.1, hdist.1.2, hdist.2.1⟩
    hread ?_ hs hdom hmm hnn' hs1 (by have := ok3.2.1; push_cast at this; unfold base; omega) hpl _ ha2
    hwr2⟩
  · simpa [psLocs, hRL, hRN, view] using hloc0
  · simp only [PermsetCore.spec, PermsetCore.callRun, List.append_nil, List.map_cons, List.map_nil,
      view, List.getElem?_cons_succ, List.getElem?_cons_zero, PermsetCore.onBytes, PermsetCore.decode,
      if_pos hnn, hP, hs, Option.map_some, PermsetCore.encode, List.getD_cons_zero,
      List.getD_cons_succ]
    simp [List.map_map, Function.comp_def, Proofs.RefineCells.natByte_byteNat]

end NautyVerified.Proofs.PermsetCore
