import NautyVerified.Proofs.Sparse.IsautomSgCore.C.Row
import NautyVerified.Proofs.Sparse.RefineSg.C.EntryBytes

/-!
# From the footprint premises to the C state

`Start C s`: what the premises of `IsautomSgCore.Pre` give the C proof: the memory holds the
decoded marks and counter `s`, the field loads, and the certificate for any exit memory that
holds the final state of `loop C.P C.P.n 0 s`. `pre_entry` takes the premises apart (as
`RefineSg.pre_entry`).
-/

namespace NautyVerified.Proofs.IsautomSgCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Hybrid.Footprint
open NautyVerified.Sparse.IsautomSgCore (Par St)
open NautyVerified.Proofs.RefineCells (fofs fofs_unsigned toMem base)

/-- What the footprint premises give the C proof. -/
structure Start (C : Ctx) (s : St) : Prop where
  memOk : MemOk C C.m0 s.mark
  dims : Dims C.P
  val : InInt s.val
  f_v : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 0)) = some (.Vptr C.bv C.ov)
  f_d : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 8)) = some (.Vptr C.bd C.od)
  f_e : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 16)) = some (.Vptr C.be C.oe)
  f_p : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 24)) = some (.Vptr C.bp C.op)
  f_mark : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 32)) = some (.Vptr C.bm C.om)
  f_marksz : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 40)) = some (.Vlong (lr C.P.marksz))
  f_digraph : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 48)) = some (.Vint (ir C.P.digraph))
  f_n : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 52)) = some (.Vint (ir C.P.n))
  f_val : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 56)) = some (.Vint (ir s.val))
  cert : ∀ (g : CompCert4Lean.Common.Globalenvs.Senv.t) (m' : mem),
    MemOk C m' (Sparse.IsautomSgCore.loop C.P C.P.n 0 s).2.mark →
    Mem.loadbytes m' C.bs (zOfInt 56) (zOfInt 4) =
      some (toMem (Sparse.RefineSg.sBytes 4 (Sparse.IsautomSgCore.loop C.P C.P.n 0 s).2.val)) →
    Sparse.IsautomSgCore.Cert g [.Vptr C.bs Ptrofs.zero] C.m0
      (.Vlong (lr (if (Sparse.IsautomSgCore.loop C.P C.P.n 0 s).1 then 1 else 0))) m'

/-- The marks' bytes are the model's `arr 2` of their sign extensions. -/
theorem arr_sx {mk : Nat → Nat} (h : ∀ i, mk i < 65536) (n : Nat) :
    Sparse.RefineSg.arr 2 (fun i => sx (mk i)) n = Sparse.IsautomSgCore.markBytes mk n := by
  unfold Sparse.RefineSg.arr Sparse.IsautomSgCore.markBytes
  congr 1
  funext i
  unfold Sparse.RefineSg.sBytes
  congr 1
  have := h i
  unfold sx
  dsimp only
  split <;> omega

theorem length_markBytes (mk : Nat → Nat) (n : Nat) :
    (Sparse.IsautomSgCore.markBytes mk n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Sparse.IsautomSgCore.markBytes, List.range_succ, List.flatMap_append,
      List.length_append] at ih ⊢
    rw [ih]
    simp [Sparse.RefineSg.leBytes]
    omega

theorem sAt2_sx (bs : List Nat) (i : Nat) :
    Sparse.RefineSg.sAt 2 bs i = sx (Sparse.RefineSg.uAt 2 bs i) := by
  unfold Sparse.RefineSg.sAt sx
  rfl

set_option maxHeartbeats 20000000 in
/-- The footprint premises give a `Start`. -/
theorem pre_entry {args : List val} {m₀ : mem} (h : Sparse.IsautomSgCore.Pre args m₀) :
    ∃ C s, args = [.Vptr C.bs Ptrofs.zero] ∧ C.m0 = m₀ ∧ Start C s := by
  obtain ⟨b, ptrs, locs, ins, res, outs, rfl, hfld, hloc, hdist, hread, hrun, hok⟩ := h
  have hfld0 := hfld
  have hloc0 := hloc
  have hread0 := hread
  have hrun0 := hrun
  simp only [Sparse.IsautomSgCore.spec, Sparse.IsautomSgCore.fields] at hfld
  obtain ⟨b0, o0, v0, p0, hb0, hv0, hf0, rfl⟩ := RefineCells.loadFields_cons hfld
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb0
  obtain ⟨rfl, rfl⟩ := hb0
  obtain ⟨b1, o1, v1, p1, hb1, hv1, hf1, rfl⟩ := RefineCells.loadFields_cons hf0
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb1
  obtain ⟨rfl, rfl⟩ := hb1
  obtain ⟨b2, o2, v2, p2, hb2, hv2, hf2, rfl⟩ := RefineCells.loadFields_cons hf1
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, o3, v3, p3, hb3, hv3, hf3, rfl⟩ := RefineCells.loadFields_cons hf2
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb3
  obtain ⟨rfl, rfl⟩ := hb3
  obtain ⟨b4, o4, v4, p4, hb4, hv4, hf4, rfl⟩ := RefineCells.loadFields_cons hf3
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb4
  obtain ⟨rfl, rfl⟩ := hb4
  obtain ⟨b5, o5, v5, p5, hb5, hv5, hf5, rfl⟩ := RefineCells.loadFields_cons hf4
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb5
  obtain ⟨rfl, rfl⟩ := hb5
  obtain ⟨b6, o6, v6, p6, hb6, hv6, hf6, rfl⟩ := RefineCells.loadFields_cons hf5
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb6
  obtain ⟨rfl, rfl⟩ := hb6
  obtain ⟨b7, o7, v7, p7, hb7, hv7, hf7, rfl⟩ := RefineCells.loadFields_cons hf6
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb7
  obtain ⟨rfl, rfl⟩ := hb7
  obtain ⟨b8, o8, v8, p8, hb8, hv8, hf8, rfl⟩ := RefineCells.loadFields_cons hf7
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb8
  obtain ⟨rfl, rfl⟩ := hb8
  simp only [loadFields, Option.some.injEq] at hf8
  subst hf8
  simp only [Sparse.IsautomSgCore.spec, Sparse.IsautomSgCore.regions, List.cons_append,
    List.nil_append] at hloc
  obtain ⟨Bv, Ov, L0, hx0, hl0, rfl⟩ := RefineCells.locate_cons hloc
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx0
  subst hx0
  obtain ⟨Bd, Od, L1, hx1, hl1, rfl⟩ := RefineCells.locate_cons hl0
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx1
  subst hx1
  obtain ⟨Be, Oe, L2, hx2, hl2, rfl⟩ := RefineCells.locate_cons hl1
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx2
  subst hx2
  obtain ⟨Bp, Op, L3, hx3, hl3, rfl⟩ := RefineCells.locate_cons hl2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx3
  subst hx3
  obtain ⟨Bm, Om, L4, hx4, hl4, rfl⟩ := RefineCells.locate_cons hl3
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx4
  subst hx4
  obtain ⟨B5, O5, L5, hx5, hl5, rfl⟩ := RefineCells.locate_cons hl4
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hx5
  obtain ⟨rfl, rfl⟩ := hx5
  simp only [locate, Option.some.injEq] at hl5
  subst hl5
  simp only [List.map, List.getElem?_cons_succ, List.getElem?_cons_zero] at hloc hread hok hdist ⊢
  simp only [Sparse.IsautomSgCore.spec, Sparse.IsautomSgCore.callRun, List.cons_append, List.nil_append,
    List.map, List.getElem?_cons_succ, List.getElem?_cons_zero] at hrun
  split at hrun
  rotate_left
  · cases hrun
  rename_i ms dg nI el e5 e6 e7 e8
  obtain rfl := RefineCells.view_some e5 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e6 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e7 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e8 (fun _ _ => by simp) (by simp)
  clear hloc hl0 hl1 hl2 hl3 hl4 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7
  simp only [view, Sparse.RefineSg.len] at hread hok hdist hrun ⊢
  obtain ⟨bs0, xs0, r0, hz0, ha0, hlb0, hrb0, hr0, rfl⟩ := RefineCells.readAll_cons hread
  obtain ⟨bs1, xs1, r1, hz1, ha1, hlb1, hrb1, hr1, rfl⟩ := RefineCells.readAll_cons hr0
  obtain ⟨bs2, xs2, r2, hz2, ha2, hlb2, hrb2, hr2, rfl⟩ := RefineCells.readAll_cons hr1
  obtain ⟨bs3, xs3, r3, hz3, ha3, hlb3, hrb3, hr3, rfl⟩ := RefineCells.readAll_cons hr2
  obtain ⟨bs4, xs4, r4, hz4, ha4, hlb4, hrb4, hr4, rfl⟩ := RefineCells.readAll_cons hr3
  obtain ⟨bs5, xs5, r5, hz5, ha5, hlb5, hrb5, hr5, rfl⟩ := RefineCells.readAll_cons hr4
  simp only [readAll, Option.some.injEq] at hr5
  subst hr5
  simp only [RefineCells.add_repr0] at hok hdist hlb0 hlb1 hlb2 hlb3 hlb4 hlb5 ha0 ha1 ha2 ha3 ha4 ha5
  simp only [Sparse.IsautomSgCore.onBytes, Sparse.IsautomSgCore.decode, List.map] at hrun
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
  have hdist' : [b, Bv, Bd, Be, Bp, Bm].Pairwise (· ≠ ·) := by simpa using hdist
  generalize hPe : (Par.mk (intOfZ (Int.signed nI)).toNat (intOfZ (Int.signed dg))
      (intOfZ (Int64.signed ms)).toNat (intOfZ (Int64.signed el)).toNat
      (Sparse.RefineSg.uAt 8 (List.map Sparse.RefineSg.byteNat xs0))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs1))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs2))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs3))) = P at hrunP hrun0
  generalize hse : (St.mk (Sparse.RefineSg.uAt 2 (List.map Sparse.RefineSg.byteNat xs4))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs5) 0)) = s at hrunP
  unfold Sparse.IsautomSgCore.run at hrunP
  split at hrunP
  rotate_left
  · cases hrunP
  rename_i hdom
  simp only [Option.some.injEq] at hrunP
  subst hrunP
  refine ⟨⟨b, Bv, Bd, Be, Bp, Bm, Ov, Od, Oe, Op, Om, P, m₀, hdist'⟩, s, rfl, rfl, ?_⟩
  have k0 := hok 0 _ rfl
  have k1 := hok 1 _ rfl
  have k2 := hok 2 _ rfl
  have k3 := hok 3 _ rfl
  have k4 := hok 4 _ rfl
  have k5 := hok 5 _ rfl
  simp only [Sparse.IsautomSgCore.aligns, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, forall_const] at k0 k1 k2 k3 k4 k5
  have hb56 : base (fofs 56) = 56 := by
    unfold base; rw [fofs_unsigned (by decide), intOfZ_zOfInt]; rfl
  have he56 : elemOfs .Mint32 (base (fofs 56)) 0 = zOfInt ((56 : Nat) : Int) := by
    rw [hb56]; simp [elemOfs]
  have hA := RefineSg.arr32_entry' (n := 1) hlb5 hrb5 k5.1 k5.2.1 k5.2.2
  subst hPe hse
  refine { memOk := ?memOk, dims := ?dims, val := ?val, f_v := ?f_v, f_d := ?f_d, f_e := ?f_e,
           f_p := ?f_p, f_mark := ?f_mark, f_marksz := ?f_marksz, f_digraph := ?f_digraph, f_n := ?f_n,
           f_val := ?f_val, cert := ?cert }
  case memOk =>
    have hm := RefineSg.arr16_entry hlb4 hrb4 k4.1 k4.2.1 k4.2.2
    rw [show Sparse.RefineSg.sAt 2 (xs4.map Sparse.RefineSg.byteNat) =
      fun i => sx (Sparse.RefineSg.uAt 2 (xs4.map Sparse.RefineSg.byteNat) i) from funext (sAt2_sx _)] at hm
    refine ⟨Agrees.refl _ _, RefineSg.ro_entry' hlb0 hrb0 k0.1 k0.2.1, RefineSg.roi_entry hlb1 hrb1 k1.1 k1.2.1,
      RefineSg.roi_entry hlb2 hrb2 k2.1 k2.2.1, RefineSg.roi_entry hlb3 hrb3 k3.1 k3.2.1, hm, fun i => ?_, ?_⟩
    · have := RefineSg.uAt_lt (RefineCells.bytes_lt_of xs4) 2 i
      rw [← RefineSg.byteNat_eq] at this
      exact this
    · have := hA.writable 0 (by decide)
      rw [he56] at this
      exact this
  case dims =>
    exact ⟨hdom, RefineSg.v_lt, RefineSg.sAt4_inInt (RefineCells.bytes_lt_of xs1),
      RefineSg.sAt4_inInt (RefineCells.bytes_lt_of xs2), RefineSg.sAt4_inInt (RefineCells.bytes_lt_of xs3),
      by show InInt (intOfZ (Int.signed dg))
         rw [intOfZ_Int_signed]
         exact ⟨by have := BitVec.le_toInt (bv32 dg); simpa using this,
           by have := @BitVec.toInt_lt 32 (bv32 dg); simpa using this⟩⟩
  case val => exact RefineSg.sAt4_inInt (RefineCells.bytes_lt_of xs5) 0
  case f_v => exact RefineCells.bind_concrete hv0
  case f_d => exact RefineCells.bind_concrete hv1
  case f_e => exact RefineCells.bind_concrete hv2
  case f_p => exact RefineCells.bind_concrete hv3
  case f_mark => exact RefineCells.bind_concrete hv4
  case f_marksz =>
    show _ = some (val.Vlong (lr ((intOfZ (Int64.signed ms)).toNat : Int)))
    rw [Int.toNat_of_nonneg hpos.1, RefineCells.lr_signed]; exact RefineCells.bind_concrete hv5
  case f_digraph =>
    show _ = some (val.Vint (ir (intOfZ (Int.signed dg))))
    rw [RefineCells.ir_signed]; exact RefineCells.bind_concrete hv6
  case f_n =>
    show _ = some (val.Vint (ir ((intOfZ (Int.signed nI)).toNat : Int)))
    rw [Int.toNat_of_nonneg hpos.2.1, RefineCells.ir_signed]; exact RefineCells.bind_concrete hv7
  case f_val =>
    simp only [Mem.loadv]
    rw [fofs_unsigned (by decide), ← he56]
    exact hA.load 0 (by decide)
  case cert =>
    intro g m' hM' hb
    simp only [RefineCells.add_repr0] at hloc0 hread0
    refine sem_of_agrees (S := Sparse.IsautomSgCore.spec) (fun a ha => by simp at ha; subst ha; trivial)
      hfld0 hloc0 ?disj hread0 hrun0 ?len ?wr hM'.agrees ?cont
    case disj =>
      have hd := hdist'
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, ne_eq] at hd
      obtain ⟨⟨d0_1, d0_2, d0_3, d0_4, d0_5⟩, ⟨d1_2, d1_3, d1_4, d1_5⟩, ⟨d2_3, d2_4, d2_5⟩, ⟨d3_4, d3_5⟩,
        d4_5, -⟩ := hd
      have s64 : size_chunk_nat .Mint64 = 8 := by decide
      have s32 : size_chunk_nat .Mint32 = 4 := by decide
      simp only [Disjoint, Sparse.IsautomSgCore.spec, Sparse.IsautomSgCore.fields, fieldLocs,
        List.getElem?_cons_zero, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, s64, s32]
      repeat' apply And.intro
      all_goals first
        | (intro _ h; exact h.elim)
        | (left; dsimp only; intro h; first | exact absurd h ‹_› | exact absurd h.symm ‹_›)
        | (right; dsimp only
           try simp (disch := decide) only [RefineCells.fofs_unsigned, intOfZ_zOfInt]
           omega)
    case len => simp [Sparse.IsautomSgCore.encode]
    case wr =>
      intro p hp hw
      simp only [Sparse.IsautomSgCore.encode, List.map, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false, List.getD] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (try simp at hw)
      · exact ⟨by rw [List.length_map, length_markBytes]; rfl, k4.2.2⟩
      · exact ⟨by simp [Sparse.RefineSg.sBytes, Sparse.RefineSg.leBytes], k5.2.2⟩
    case cont =>
      intro p hp hw
      simp only [Sparse.IsautomSgCore.encode, List.map, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false, List.getD] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (try simp at hw)
      · have := RefineSg.cont_short hM'.mark
        rw [arr_sx hM'.small] at this
        exact this
      · dsimp only
        rw [fofs_unsigned (by decide), RefineCells.zofNat]
        have := hb
        rw [RefineCells.toMem_eq] at this
        exact this

end NautyVerified.Proofs.IsautomSgCore
