import NautyVerified.Proofs.RefineCore.C.BodyEntry
import NautyVerified.Proofs.RefineCore.C.GhostStep
import NautyVerified.Proofs.Refine.CellsCall

/-!
# `refine_core`'s footprint call at entry

From `refine_core`'s entry (`CorePre`, the struct at `bR`), the premises of
`Footprint.sem_of_agrees` on the entry side: the loaded fields (`loadFields_rc`), the regions
as `locate` finds them (`locate_rc`, `rcLocs`), their disjointness (`disjoint_rc`), their bytes
and the model's decoding of them (`decode_rc`: the read-only inputs `parOf n L` and an entry
state `sE` in the model's domain, with what `wp_corePrelude` needs of it), and the written
regions' permissions (`writable_rc`).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs
open NautyVerified.Proofs.Set (longs)
open Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

/-- The fields `refine_core` loads, in `RefineCore.fields`' order. -/
def rcPtrs (n : Nat) (L : Loc) : List val :=
  [.Vptr L.bg L.gofs, .Vptr L.bl L.lofs, .Vptr L.bp L.pofs, .Vptr L.bn L.nofs,
   .Vptr L.bc L.cofs, .Vptr L.ba L.aofs, .Vptr L.bS Ptrofs.zero, .Vptr L.bB Ptrofs.zero,
   .Vptr L.bW Ptrofs.zero, .Vint (ir L.level), .Vint (ir L.M), .Vint (ir n)]

theorem loadFields_rc {m : mem} {bR : block} {L : Loc} {n : Nat} (hF : FieldsR m bR L n) :
    Hybrid.Footprint.loadFields m [.Vptr bR Ptrofs.zero] RefineCore.fields = some (rcPtrs n L) := by
  have g : ∀ (o : Nat) c v, Mem.load c m bR (zOfInt o) = some v → o < 2 ^ 64 →
      Mem.loadv c m (.Vptr bR (Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat o)))) =
        some v := fun o c v h ho => by
    simp only [Mem.loadv, unsigned_off ho]; exact h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hF
  simp only [RefineCore.fields, Hybrid.Footprint.loadFields, List.getElem?_cons_zero]
  rw [g 0 _ _ h0 (by decide), g 8 _ _ h1 (by decide), g 16 _ _ h2 (by decide),
    g 24 _ _ h3 (by decide), g 32 _ _ h4 (by decide), g 40 _ _ h5 (by decide),
    g 48 _ _ h6 (by decide), g 56 _ _ h7 (by decide), g 64 _ _ h8 (by decide),
    g 72 _ _ h9 (by decide), g 76 _ _ h10 (by decide), g 80 _ _ h11 (by decide)]
  rfl

theorem padd88 : Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)) =
    Ptrofs.repr (ZArith.BinInt.Z.of_nat 88) := by decide

theorem locate_rc {n : Nat} {L : Loc} {bR : block} (hM : L.M < 2147483648) (hn : n < 2147483648) :
    Hybrid.Footprint.locate (([.Vptr bR Ptrofs.zero] : List val) ++ rcPtrs n L)
      (RefineCore.spec.regions ((([.Vptr bR Ptrofs.zero] : List val) ++ rcPtrs n L).map
        Hybrid.Footprint.view)) = some (rcLocs n L bR) := by
  simp only [RefineCore.spec, RefineCore.regions, rcPtrs, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, Hybrid.Footprint.view, RefineCells.len, List.getElem?_cons_succ,
    List.getElem?_cons_zero, signed_ir hM, signed_ir hn, Int.toNat_natCast]
  simp only [Hybrid.Footprint.locate, List.getElem?_cons_succ, List.getElem?_cons_zero, padd0,
    Option.map_some, rcLocs, ofsP_eq, RefineCore.scratchOff, RefineCore.scratchLen, padd88]

/-! ## Disjointness -/

theorem rc_blocks {n : Nat} {L : Loc} {bR : block} (hok : Ok n L) (hap : ∀ z ∈ L.blocks, z ≠ bR) :
    [bR, L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bW, L.bS, L.bB].Pairwise (· ≠ ·) := by
  have hs : [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bW, L.bS, L.bB].Sublist L.blocks := by
    simp only [Loc.blocks]
    exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _
      (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))))))
  refine List.pairwise_cons.2 ⟨fun z hz => (hap z (hs.subset hz)).symm, hok.distinct.sublist hs⟩

theorem disjoint_rc {m : mem} {n : Nat} {L : Loc} {bR : block} {ctx : Ctx n}
    {lab ptn : Array Nat} {active : VSet n} {numcells : Nat} {aw : Nat → Lib.Integers.int64}
    (hpre : CorePre m L bR ctx lab ptn active numcells aw) :
    Hybrid.Footprint.Disjoint (Hybrid.Footprint.fieldLocs [.Vptr bR Ptrofs.zero]
      RefineCore.spec.fields ++ rcLocs n L bR) := by
  have hd := rc_blocks hpre.ok hpre.apart
  have hnl := hpre.ok.nlt
  have hpb := pospOfs_base (n := n) hnl
  have u0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := unsigned_zero'
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, ne_eq] at hd
  have s64 : size_chunk_nat .Mint64 = 8 := by decide
  have s32 : size_chunk_nat .Mint32 = 4 := by decide
  simp only [Hybrid.Footprint.Disjoint, RefineCore.spec, RefineCore.fields,
    Hybrid.Footprint.fieldLocs, List.getElem?_cons_zero, rcLocs,
    List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, s64, s32]
  repeat' apply And.intro
  all_goals first
    | (intro _ h; exact h.elim)
    | (left; dsimp only; intro h; simp [h] at hd; done)
    | (right; dsimp only
       try simp (disch := decide) only [unsigned_off, intOfZ_zOfInt, unsigned_88, hpb, u0]
       omega)

/-! ## The scratch -/

theorem scr_bytes {m : mem} {b : block} : ∀ (k : Nat) (o : Int), 0 ≤ o →
    (∀ i < k, Mem.loadbytes m b (zOfInt (o + 8 * i)) (zOfInt 8) =
      some (encode_val .Mint64 (.Vlong Int64.zero))) →
    ∃ xs : List byte, Mem.loadbytes m b (zOfInt o) (ZArith.BinInt.Z.of_nat (8 * k)) =
      some (xs.map .Byte)
  | 0, o, _, _ => ⟨[], Mem.loadbytes_empty _ _ _ _ (by
      simp [ZArith.BinInt.Z.of_nat, intOfZ_zOfInt])⟩
  | k + 1, o, ho, hz => by
    have l₁ : Mem.loadbytes m b (zOfInt o) (size_chunk .Mint64) =
        some ((Hybrid.Footprint.longBytes Int64.zero).map .Byte) := by
      have := hz 0 (by omega)
      simp only [Int.ofNat_zero, Int.mul_zero, Int.add_zero] at this
      exact this
    obtain ⟨rest, l₂⟩ := scr_bytes (m := m) (b := b) k (o + 8) (by omega) fun i hi => by
      have := hz (i + 1) (by omega)
      rw [show o + 8 * ((i + 1 : Nat) : Int) = o + 8 + 8 * (i : Int) by omega] at this
      exact this
    have hs : intOfZ (size_chunk .Mint64) = 8 := rfl
    have e₁ : ZArith.BinInt.Z.add (zOfInt o) (size_chunk .Mint64) = zOfInt (o + 8) := by
      simp only [ZArith.BinInt.Z.add, intOfZ_zOfInt, hs]
    have l₂' : Mem.loadbytes m b (ZArith.BinInt.Z.add (zOfInt o) (size_chunk .Mint64))
        (ZArith.BinInt.Z.of_nat (8 * k)) = some (rest.map .Byte) := by rw [e₁]; exact l₂
    refine ⟨Hybrid.Footprint.longBytes Int64.zero ++ rest, ?_⟩
    have c := Mem.loadbytes_concat _ _ _ _ _ _ _ l₁ l₂'
      (by simp only [ZArith.BinInt.Z.le, hs]; decide)
      (by
        simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
        refine Int.le_trans (Int.le_of_eq (show _ = (0 : Int) from rfl)) ?_
        simp only [Int.ofNat_eq_natCast]
        omega)
    rw [List.map_append, show ZArith.BinInt.Z.of_nat (8 * (k + 1)) =
        ZArith.BinInt.Z.add (size_chunk .Mint64) (ZArith.BinInt.Z.of_nat (8 * k)) from ?_]
    · exact c
    · simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt, hs, Int.ofNat_eq_natCast]
      congr 1
      omega

theorem scr_read {m : mem} {bR : block} (h : ScratchZero m bR) :
    ∃ xs : List byte, Mem.loadbytes m bR (Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)))
      (ZArith.BinInt.Z.of_nat 328) = some (xs.map .Byte) := by
  have e : Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)) = zOfInt 88 := by
    apply intOfZ_injective; rw [unsigned_88, intOfZ_zOfInt]
  rw [e]
  exact scr_bytes 41 88 (by omega) fun i hi => by
    have := (h i hi).1
    rw [show ((88 + 8 * i : Nat) : Int) = 88 + 8 * (i : Int) by push_cast; rfl] at this
    exact this

theorem scr_perm {m : mem} {bR : block} (h : ScratchZero m bR) :
    Mem.range_perm m bR (Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)))
      (ZArith.BinInt.Z.add (Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)))
        (ZArith.BinInt.Z.of_nat 328)) .Cur .Writable := by
  intro z ⟨hz1, hz2⟩
  change intOfZ _ ≤ intOfZ _ at hz1
  change intOfZ _ < intOfZ _ at hz2
  rw [unsigned_88] at hz1
  rw [intOfZ_add, intOfZ_of_nat, unsigned_88] at hz2
  obtain ⟨i, hi, h3, h4⟩ := exists_elem (k := 41) (base := 88) 8 hz1 (by omega)
  refine (h i hi).2.1 z ⟨?_, ?_⟩
  · show intOfZ _ ≤ intOfZ _
    rw [intOfZ_zOfInt]; push_cast; omega
  · show intOfZ _ < intOfZ _
    rw [intOfZ_add, intOfZ_zOfInt]
    have hs : intOfZ (size_chunk .Mint64) = 8 := rfl
    rw [hs]; push_cast; omega

end NautyVerified.Proofs.Refine
