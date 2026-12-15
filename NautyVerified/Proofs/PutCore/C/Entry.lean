import NautyVerified.Proofs.PutCore.C.Loop
import NautyVerified.Proofs.PutCore.FunSpec
import NautyVerified.Proofs.RefineCells.Entry

/-!
# From `nv_put_core`'s precondition to the start of its body

`pre_start`: the premises of `Footprint.Sem PutCore.spec` on the five arguments
(`PutCore.Pre`) give the two regions at their arguments' addresses (`pcLocs`), the model's
inputs `P` (`decode` of the region bytes) on its domain with its final state `sF`, `a`'s
entries as `int` loads, and `buf` as `NV_CAP` writable bytes holding `P.buf` (`BufAt`).
-/

namespace NautyVerified.Proofs.PutCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Hybrid.Footprint
open NautyVerified.Proofs.RefineCells (base readAll_cons locate_cons add_repr0 int_loads
  mapM_byteOf_some zofNat lr_signed intAt_inInt bytes_lt_of natByte_byteNat)
open NautyVerified.RefineCells (byteNat natByte intAt)
open NautyVerified.PutCore (Par Dom St cap)

set_option linter.unusedSimpArgs false

/-- The two regions at their addresses. -/
def pcLocs (ba : block) (oa : ptrofs) (bb : block) (ob : ptrofs) (N : Nat) : List Loc :=
  [⟨ba, oa, 4 * N, false, false⟩, ⟨bb, ob, cap, true, false⟩]

/-- What the precondition gives the body. -/
structure Start (args : List val) (m : mem) where
  ba : block
  oa : ptrofs
  bb : block
  ob : ptrofs
  nl : Lib.Integers.int64
  jl : Lib.Integers.int64
  pl : Lib.Integers.int64
  P : Par
  sF : St
  ins : List (List byte)
  args_eq : args = [.Vptr ba oa, .Vlong nl, .Vlong jl, .Vlong pl, .Vptr bb ob]
  located : locate (args ++ []) (PutCore.spec.regions ((args ++ []).map view)) =
    some (pcLocs ba oa bb ob P.n)
  distinct : ba ≠ bb
  read : readAll m (pcLocs ba oa bb ob P.n) = some ins
  ran : PutCore.spec.run ((args ++ []).map view) ins =
    some (.Vlong (lr (PutCore.result sF : Nat)), [ins.getD 0 [], sF.buf.map natByte])
  run : PutCore.run P = some sF
  dom : Dom P
  n_eq : nl = ln P.n
  j_eq : jl = ln P.j
  pos_eq : pl = ln P.pos
  load : ∀ i < P.n, Mem.load .Mint32 m ba (zOfInt (base oa + 4 * (i : Int))) =
    some (.Vint (ir (P.a i))) ∧ InInt (P.a i)
  afit : base oa + 4 * P.n < 2 ^ 64
  buf : BufAt m bb ob P.buf
  wrb : Mem.range_perm m bb (Ptrofs.unsigned ob)
    (ZArith.BinInt.Z.add (Ptrofs.unsigned ob) (ZArith.BinInt.Z.of_nat cap)) Cur Writable

theorem ln_signed {x : Lib.Integers.int64} (h : 0 ≤ intOfZ (Lib.Integers.Int64.signed x)) :
    ln (intOfZ (Lib.Integers.Int64.signed x)).toNat = x := by
  show lr (((intOfZ (Lib.Integers.Int64.signed x)).toNat : Nat) : Int) = x
  rw [Int.toNat_of_nonneg h, lr_signed]

theorem pre_start {args : List val} {m : mem} (h : PutCore.Pre args m) : Nonempty (Start args m) := by
  obtain ⟨ba, oa, nl, jl, pl, bb, ob, ptrs, locs, ins, res, outs, rfl, hfld, hloc, hdist, hread,
    hrun, hok⟩ := h
  have hptrs : ptrs = [] := by
    simp only [PutCore.spec, loadFields, Option.some.injEq] at hfld; exact hfld.symm
  subst hptrs
  have hloc0 := hloc
  simp only [PutCore.spec, PutCore.regions] at hloc
  obtain ⟨c1, q1, r1, h1, hl1, rfl⟩ := locate_cons hloc
  obtain ⟨c2, q2, r2, h2, hl2, rfl⟩ := locate_cons hl1
  simp only [locate, Option.some.injEq] at hl2
  subst hl2
  simp only [List.append_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
    val.Vptr.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  simp only [add_repr0] at hloc0 hdist hread hok
  simp only [PutCore.spec, PutCore.callRun, List.append_nil, List.map_cons, List.map_nil,
    view, List.getElem?_cons_succ, List.getElem?_cons_zero] at hrun
  simp only [PutCore.onBytes] at hrun
  obtain ⟨bsa, xsa, rest1, -, -, hba, hra, hrd1, rfl⟩ := readAll_cons hread
  obtain ⟨bsb, xsb, rest2, -, -, hbb, hrb, hrd2, rfl⟩ := readAll_cons hrd1
  simp only [readAll, Option.some.injEq] at hrd2
  subst hrd2
  simp only [List.map_cons, List.map_nil] at hrun
  by_cases hnn : 0 ≤ intOfZ (Lib.Integers.Int64.signed nl) ∧ 0 ≤ intOfZ (Lib.Integers.Int64.signed jl) ∧
      0 ≤ intOfZ (Lib.Integers.Int64.signed pl)
  case neg =>
    simp only [PutCore.decode, if_neg hnn] at hrun
    obtain ⟨_, _, h, -⟩ := hrun
  simp only [PutCore.decode, if_pos hnn, Option.map_some] at hrun
  generalize hP : (⟨(intOfZ (Lib.Integers.Int64.signed nl)).toNat,
    (intOfZ (Lib.Integers.Int64.signed jl)).toNat, (intOfZ (Lib.Integers.Int64.signed pl)).toNat,
    intAt (xsa.map byteNat), xsb.map byteNat⟩ : Par) = P at hrun
  cases hs : PutCore.run P with
  | none => rw [hs] at hrun; cases hrun
  | some sF =>
  rw [hs] at hrun
  have hdom : Dom P := by
    simp only [PutCore.run] at hs; split at hs
    · assumption
    · cases hs
  have hPn : P.n = (intOfZ (Lib.Integers.Int64.signed nl)).toNat := by rw [← hP]
  have hPj : P.j = (intOfZ (Lib.Integers.Int64.signed jl)).toNat := by rw [← hP]
  have hPp : P.pos = (intOfZ (Lib.Integers.Int64.signed pl)).toNat := by rw [← hP]
  have hPa : P.a = intAt (xsa.map byteNat) := by rw [← hP]
  have hPb : P.buf = xsb.map byteNat := by rw [← hP]
  have hRN : PutCore.lenL (some (val.Vlong nl)) = P.n := by simp [PutCore.lenL, hPn]
  simp only [List.append_nil, List.map_cons, List.map_nil, view, List.getElem?_cons_succ,
    List.getElem?_cons_zero] at hloc0 hdist hread hok hba hbb
  simp only [hRN] at hloc0 hdist hread hok hba hbb
  have ok1 := hok 0 _ rfl
  have ok2 := hok 1 _ rfl
  simp only [PutCore.aligns, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at ok1 ok2
  have hbsa := mapM_byteOf_some hra
  subst hbsa
  have hbsb := mapM_byteOf_some hrb
  subst hbsb
  have hla : ∀ i < P.n, Mem.load .Mint32 m ba (zOfInt (base oa + 4 * (i : Int))) =
      some (.Vint (ir (P.a i))) ∧ InInt (P.a i) := by
    intro i hi
    have hl' : Mem.loadbytes m ba (zOfInt (base oa)) (zOfInt (4 * P.n : Nat)) = some (xsa.map .Byte) := by
      rw [show zOfInt (base oa) = Ptrofs.unsigned oa from zOfInt_intOfZ _, ← zofNat]; exact hba
    rw [hPa]
    exact ⟨int_loads hl' ok1.1 i hi, intAt_inInt (bytes_lt_of xsa) i⟩
  have hblen : (xsb.map byteNat).length = cap := by
    have := Mem.loadbytes_length _ _ _ _ _ hbb
    simp only [List.length_map] at this ⊢
    rw [this]; simp [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
  have hwrb := ok2.2.2 trivial
  have hB : BufAt m bb ob P.buf := by
    refine ⟨?_, by rw [hPb]; exact hblen, fun z h1 h2 => ?_, ?_⟩
    · rw [show zOfInt (base ob) = Ptrofs.unsigned ob from zOfInt_intOfZ _, ← zofNat, hPb, hbb]
      simp [bytesOf, List.map_map, Function.comp_def, natByte_byteNat]
    · apply hwrb
      simp only [Z_le_iff, Z_lt_iff, intOfZ_add, intOfZ_zOfInt, intOfZ_of_nat]
      unfold base at h1 h2; omega
    · have := ok2.2.1; unfold base; push_cast at this ⊢; omega
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
    List.map_cons, List.map_nil, List.Pairwise.nil, and_true] at hdist
  refine ⟨Start.mk ba oa bb ob nl jl pl P sF [xsa, xsb] rfl ?_ hdist.1 hread ?_ hs hdom
    (by rw [hPn, ln_signed hnn.1]) (by rw [hPj, ln_signed hnn.2.1]) (by rw [hPp, ln_signed hnn.2.2])
    hla (by have := ok1.2.1; push_cast at this; unfold base; omega) hB hwrb⟩
  · simpa [pcLocs, hRN, view] using hloc0
  · simp only [PutCore.spec, PutCore.callRun, List.append_nil, List.map_cons, List.map_nil,
      view, List.getElem?_cons_succ, List.getElem?_cons_zero, PutCore.onBytes, PutCore.decode,
      if_pos hnn, hP, hs, Option.map_some, PutCore.encode, List.getD_cons_zero]
    simp [List.map_map, Function.comp_def, natByte_byteNat]

end NautyVerified.Proofs.PutCore
