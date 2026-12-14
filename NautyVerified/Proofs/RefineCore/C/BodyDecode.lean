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

/-! ## The bytes and their decoding -/

theorem decode_rc {m : mem} {n : Nat} {L : Loc} {bR : block} {ctx : Ctx n}
    {lab ptn : Array Nat} {active : VSet n} {numcells : Nat} {aw : Nat → Lib.Integers.int64}
    (hpre : CorePre m L bR ctx lab ptn active numcells aw) :
    ∃ (ins : List (List byte)) (sE : RefineCore.St) (wsv : Nat → Lib.Integers.int64),
      Hybrid.Footprint.readAll m (rcLocs n L bR) = some ins ∧
      RefineCore.decode (L.level : Int) (L.M : Int) (n : Int) (ins.map (·.map RefineCells.byteNat)) =
        some (parOf n L, sE) ∧
      ArrayAt m .Mint64 L.bS 0 (fun i => .Vlong (wsv i)) L.capS ∧
      (∀ i < n, sE.lab i = (lab[i]! : Int)) ∧ (∀ i < n, sE.ptn i = (ptn[i]! : Int)) ∧
      sE.numcells = numcells ∧
      (∀ k < L.M, sE.active k = bv64 (aw k)) ∧ (∀ k < L.M, sE.workset k = bv64 (wsv k)) ∧
      RefineCore.Dom (parOf n L) sE := by
  have hok := hpre.ok
  have hm := hpre.mem
  have hn0 := hok.n0
  have hnl := hok.nlt
  have hM1 := hok.M1
  have hMl := hok.Mlt
  have hok0 := hpre.stOk
  have hncl := hpre.ncLe
  have u0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := unsigned_zero'
  obtain ⟨⟨cv, hcv⟩, ⟨wv, hwv⟩, ⟨sv, hsv⟩, ⟨bv, hbv⟩⟩ := hpre.words
  obtain ⟨xs, hxs⟩ := scr_read hpre.scratch
  have r10 : Hybrid.Footprint.readAll m
      [⟨bR, Ptrofs.repr (ZArith.BinInt.Z.of_nat 88), 328, true, false⟩] = some [xs] :=
    readAll_cons (by simp) (fun h => by cases h) hxs
      (by simp only [Hybrid.Footprint.readBytes, Bool.false_eq_true, ite_false]
          exact Hybrid.Footprint.mapM_byteOf_bytes _) rfl
  have hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n)))
      (fun j => .Vint (bv (n + 2 + j))) n := by
    rw [pospOfs_base hnl]; exact hbv.upper (k := n + 2) (n := n) (by have := hpre.capB; omega)
  obtain ⟨i9, r9, e9⟩ := readAll_cons32 (l := ⟨L.bB, pospOfs n, 4 * n, true, false⟩)
    (x := fun j => bv (n + 2 + j)) rfl rfl hP hn0 r10
  have hW : ArrayAt m .Mint32 L.bW (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (fun i => .Vint (wv i)) n := by
    rw [u0]; exact arr_prefix hwv hok.capW
  obtain ⟨i8, r8, e8⟩ := readAll_cons32 (l := ⟨L.bW, Ptrofs.zero, 4 * n, true, false⟩) rfl rfl hW hn0 r9
  have hB : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (fun i => .Vint (bv i))
      (n + 2) := by
    rw [u0]; exact arr_prefix hbv hok.capB
  obtain ⟨i7, r7, e7⟩ := readAll_cons32 (l := ⟨L.bB, Ptrofs.zero, 4 * (n + 2), true, false⟩)
    rfl rfl hB (by omega) r8
  have hS : ArrayAt m .Mint64 L.bS (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (longs sv) L.M := by
    rw [u0]; exact arr_prefix hsv hpre.capS
  obtain ⟨i6, r6, e6⟩ := readAll_cons64 (l := ⟨L.bS, Ptrofs.zero, 8 * L.M, true, true⟩) rfl rfl hS hM1 r7
  obtain ⟨i5, r5, e5⟩ := readAll_cons64 (l := ⟨L.ba, L.aofs, 8 * L.M, true, true⟩) rfl rfl hm.act hM1 r6
  obtain ⟨i4, r4, e4⟩ := readAll_cons32 (l := ⟨L.bc, L.cofs, 4 * n, true, false⟩) rfl rfl hcv hn0 r5
  obtain ⟨i3, r3, e3⟩ := readAll_cons32 (l := ⟨L.bn, L.nofs, 4, true, false⟩) (k := 1)
    rfl rfl hm.nc (by decide) r4
  obtain ⟨i2, r2, e2⟩ := readAll_cons32 (l := ⟨L.bp, L.pofs, 4 * n, true, false⟩) rfl rfl hm.ptn hn0 r3
  obtain ⟨i1, r1, e1⟩ := readAll_cons32 (l := ⟨L.bl, L.lofs, 4 * n, true, false⟩) rfl rfl hm.lab hn0 r2
  obtain ⟨i0, r0, e0⟩ := readAll_cons64 (l := ⟨L.bg, L.gofs, 8 * L.M * n, false, true⟩) (k := L.M * n)
    (Nat.mul_assoc _ _ _) rfl hm.graph.arr (Nat.mul_pos hM1 hn0) r1
  have hps := hok0.ptnSize
  have hls := hok0.labSize
  have hlo := hok0.labOk
  simp only [initSt] at hps hls hlo
  have hlab : ∀ i < n, RefineCells.intAt (RefineCells.ints
      (fun i => (bv32 (ir (lab[i]! : Int))).toInt) n) i = (lab[i]! : Int) := fun i hi => by
    have := hlo i (by omega)
    rw [Proofs.RefineCells.intAt_ints hi (by rw [toInt_ir ⟨by omega, by omega⟩]; omega),
      toInt_ir ⟨by omega, by omega⟩]
  have hptn : ∀ i < n, RefineCells.intAt (RefineCells.ints
      (fun i => (bv32 (ir (ptn[i]! : Int))).toInt) n) i = (ptn[i]! : Int) := fun i hi => by
    have := hpre.ptnSmall i hi
    rw [Proofs.RefineCells.intAt_ints hi (by rw [toInt_ir ⟨by omega, by omega⟩]; omega),
      toInt_ir ⟨by omega, by omega⟩]
  have hlast : ptn[n - 1]! ≤ L.level := by
    have := hok0.ptnEnd; simp only [initSt] at this; rwa [hps] at this
  let sE : RefineCore.St :=
    { lab := RefineCells.intAt (RefineCells.ints (fun i => (bv32 (ir (lab[i]! : Int))).toInt) n)
      ptn := RefineCells.intAt (RefineCells.ints (fun i => (bv32 (ir (ptn[i]! : Int))).toInt) n)
      count := RefineCells.intAt (RefineCells.ints (fun i => (bv32 (cv i)).toInt) n)
      active := RefineCells.wordAt (RefineCells.words (fun i => bv64 (aw i)) L.M)
      workset := RefineCells.wordAt (RefineCells.words (fun i => bv64 (sv i)) L.M)
      bucket := RefineCells.intAt (RefineCells.ints (fun i => (bv32 (bv i)).toInt) (n + 2))
      workperm := RefineCells.intAt (RefineCells.ints (fun i => (bv32 (wv i)).toInt) n)
      posp := RefineCells.intAt (RefineCells.ints (fun i => (bv32 (bv (n + 2 + i))).toInt) n)
      numcells := RefineCells.intAt
        (RefineCells.ints (fun _ => (bv32 (ir (numcells : Int))).toInt) 1) 0
      hint := 0, maxpos := 0, longcode := 0 }
  refine ⟨[i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, xs], sE, sv, r0, ?_, hsv, ?_⟩
  · simp only [List.map_cons, List.map_nil, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, RefineCore.decode]
    simp only [Int.natCast_nonneg, and_self, ↓reduceIte]
    rfl
  refine ⟨hlab, hptn, ?_, fun k hk => Proofs.RefineCells.wordAt_words hk,
    fun k hk => Proofs.RefineCells.wordAt_words hk, ?_⟩
  · show RefineCells.intAt (RefineCells.ints (fun _ => (bv32 (ir (numcells : Int))).toInt) 1) 0 = _
    rw [Proofs.RefineCells.intAt_ints (by decide) (by rw [toInt_ir ⟨by omega, by omega⟩]; omega),
      toInt_ir ⟨by omega, by omega⟩]
  · refine ⟨hn0, by show n < 1073741824; omega, hok.nM, by show 64 * L.M < 2147483648; omega,
      ?_, fun i hi => ?_, ?_⟩
    · show RefineCells.intAt _ (n - 1) ≤ (L.level : Int)
      rw [hptn (n - 1) (by omega)]; omega
    · show 0 ≤ RefineCells.intAt _ i ∧ RefineCells.intAt _ i < (n : Int)
      have hi' : i < n := hi
      have := hlo i (by show i < lab.size; omega)
      rw [hlab i hi']; omega
    · show 0 ≤ RefineCells.intAt (RefineCells.ints (fun _ => (bv32 (ir (numcells : Int))).toInt) 1) 0 ∧
        RefineCells.intAt (RefineCells.ints (fun _ => (bv32 (ir (numcells : Int))).toInt) 1) 0 + (n : Int)
          < 2 ^ 31
      rw [Proofs.RefineCells.intAt_ints (by decide) (by rw [toInt_ir ⟨by omega, by omega⟩]; omega),
        toInt_ir ⟨by omega, by omega⟩]
      omega

/-! ## The written regions' permissions -/

theorem writable_rc {m : mem} {n : Nat} {L : Loc} {bR : block} {ctx : Ctx n}
    {lab ptn : Array Nat} {active : VSet n} {numcells : Nat} {aw : Nat → Lib.Integers.int64}
    (hpre : CorePre m L bR ctx lab ptn active numcells aw) :
    ∀ l ∈ rcLocs n L bR, l.writes = true →
      Mem.range_perm m l.b (Ptrofs.unsigned l.ofs)
        (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len)) .Cur .Writable := by
  have hok := hpre.ok
  have hm := hpre.mem
  have hn0 := hok.n0
  have hnl := hok.nlt
  have hM1 := hok.M1
  have u0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := unsigned_zero'
  obtain ⟨⟨cv, hcv⟩, ⟨wv, hwv⟩, ⟨sv, hsv⟩, ⟨bv, hbv⟩⟩ := hpre.words
  have hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n)))
      (fun j => .Vint (bv (n + 2 + j))) n := by
    rw [pospOfs_base hnl]; exact hbv.upper (k := n + 2) (n := n) (by have := hpre.capB; omega)
  have hW : ArrayAt m .Mint32 L.bW (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (fun i => .Vint (wv i)) n := by
    rw [u0]; exact arr_prefix hwv hok.capW
  have hB : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (fun i => .Vint (bv i))
      (n + 2) := by
    rw [u0]; exact arr_prefix hbv hok.capB
  have hS : ArrayAt m .Mint64 L.bS (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (longs sv) L.M := by
    rw [u0]; exact arr_prefix hsv hpre.capS
  intro l hl hw
  simp only [rcLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hw
  · exact (region32 hm.lab hn0).2.2 rfl
  · exact (region32 hm.ptn hn0).2.2 rfl
  · exact (region32 (k := 1) hm.nc (by decide)).2.2 rfl
  · exact (region32 hcv hn0).2.2 rfl
  · exact (region64 (wr := true) hm.act hM1).2.2 rfl
  · exact (region64 (wr := true) hS hM1).2.2 rfl
  · exact (region32 hB (by omega)).2.2 rfl
  · exact (region32 hW hn0).2.2 rfl
  · exact (region32 hP hn0).2.2 rfl
  · exact scr_perm hpre.scratch

end NautyVerified.Proofs.Refine
