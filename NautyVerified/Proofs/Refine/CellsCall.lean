import NautyVerified.Proofs.Refine.NontrivialN
import NautyVerified.Proofs.Refine.CellsArgs
import NautyVerified.Proofs.Refine.CellsBytes
import NautyVerified.Proofs.Refine.CellsFoot
import NautyVerified.Proofs.RefineCells.FunSpec
import NautyVerified.Proofs.RefineCells.Corr
import NautyVerified.Proofs.RefineCells.Satisfies
import NautyVerified.Proofs.Refine.ActiveCopy
import NautyVerified.Proofs.Alloc.ByteW
import NautyVerified.Proofs.Alloc.WordsB

/-!
# `refine`'s call of `refine_cells`

The nontrivial-splitter pass builds the splitter's set in `workset`, its word
window and code, stores the arguments into `nv_cells_arg` (`wp_cellsArgs`) and
calls `refine_cells`. Against the function's specification
(`funSpecB`: `RefineCells.funSpec` with the written regions holding plain
bytes), `pre_cells` establishes the footprint call's premises
from `refine`'s state: the loaded fields (`loadFields_cells`), the regions
(`locate_cells`), their bytes (`readAll_cells`, decoded to the model's inputs
`cellsIns`) and the model's run (`run_cells`, by `RunHex`). `post_cells` reads
the certificate back: the written regions hold the model's outputs, which are
`refineNontrivial`'s state (`Corr`), and nothing else changed. The written
regions hold plain bytes (`written_cells`): the narrow ones because they read
as bytes, `active` because `refine` stores its words back to themselves just
before the call (`wp_activeLoop`, in `wp_activeCall`).
`wp_nontrivial_of` is the whole pass, `NontrivialPass`.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty

local notation "N" => Block.nvCellsArg

set_option linter.unusedSimpArgs false

/-- The fields `refine_cells` loads, after `refine`'s stores. -/
def cellsPtrs {n : Nat} (L : Loc) (st : RefineSt n) (lo w : Nat) : List val :=
  [.Vptr L.bg L.gofs, .Vptr L.bl L.lofs, .Vptr L.bp L.pofs, .Vptr L.bn L.nofs, .Vptr L.bc L.cofs,
   .Vptr L.ba L.aofs, .Vptr L.bS Ptrofs.zero, .Vptr L.bB Ptrofs.zero, .Vptr L.bW Ptrofs.zero,
   .Vint (ir L.level), .Vint (ir L.M), .Vint (ir n), .Vint (ir lo), .Vint (ir w),
   .Vlong (lr st.longcode)]

theorem loadFields_cells {n : Nat} {m : mem} {L : Loc} {st : RefineSt n} {lo w : Nat}
    {bN : block} {oN : ptrofs} (hfit : intOfZ (Ptrofs.unsigned oN) + 112 < 2 ^ 64)
    (hf : FieldsAtB bN oN m (cellsFields L st lo w)) :
    Hybrid.Footprint.loadFields m [.Vptr bN oN] RefineCells.fields =
      some (cellsPtrs L st lo w) := by
  have g : ∀ o c v, (o, c, v) ∈ cellsFields L st lo w → intOfZ (Ptrofs.unsigned oN) + o < 2 ^ 64 →
      Mem.loadv c m (.Vptr bN (Ptrofs.add oN (Ptrofs.repr (ZArith.BinInt.Z.of_nat o)))) =
        some v := fun o c v h ho => by
    simp only [Mem.loadv, unsigned_addK ho]; exact hf _ h
  simp only [RefineCells.fields, Hybrid.Footprint.loadFields, List.getElem?_cons_zero]
  rw [g _ _ _ (by simp [cellsFields]; rfl) (by omega), g _ _ _ (by simp [cellsFields]; rfl) (by omega),
    g _ _ _ (by simp [cellsFields]; rfl) (by omega), g _ _ _ (by simp [cellsFields]; rfl) (by omega),
    g _ _ _ (by simp [cellsFields]; rfl) (by omega), g _ _ _ (by simp [cellsFields]; rfl) (by omega),
    g _ _ _ (by simp [cellsFields]; rfl) (by omega), g _ _ _ (by simp [cellsFields]; rfl) (by omega),
    g _ _ _ (by simp [cellsFields]; rfl) (by omega), g _ _ _ (by simp [cellsFields]; rfl) (by omega),
    g _ _ _ (by simp [cellsFields]; rfl) (by omega), g _ _ _ (by simp [cellsFields]; rfl) (by omega),
    g _ _ _ (by simp [cellsFields]; rfl) (by omega), g _ _ _ (by simp [cellsFields]; rfl) (by omega),
    g _ _ _ (by simp [cellsFields]; rfl) (by omega)]
  rfl

/-- `nv_cells_arg.hint`'s offset, as `locate` computes it. -/
abbrev ofs92 : ptrofs := Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat 92))

/-- The struct's `hint` and `maxpos` region, for the struct at `(bN, oN)`. -/
abbrev hmLoc (bN : block) (oN : ptrofs) : Hybrid.Footprint.Loc :=
  ⟨bN, Ptrofs.add oN (Ptrofs.repr (ZArith.BinInt.Z.of_nat 92)), 8, true, false⟩

/-- `refine_cells`'s regions in `refine`'s memory. -/
def cellsLocs (L : Loc) (n : Nat) : List Hybrid.Footprint.Loc :=
  [⟨L.bg, L.gofs, 8 * L.M * n, false, true⟩, ⟨L.bl, L.lofs, 4 * n, true, false⟩,
   ⟨L.bp, L.pofs, 4 * n, true, false⟩, ⟨L.bn, L.nofs, 4, true, false⟩,
   ⟨L.bc, L.cofs, 4 * n, true, false⟩, ⟨L.ba, L.aofs, 8 * L.M, true, true⟩,
   ⟨L.bS, Ptrofs.zero, 8 * L.M, false, true⟩, ⟨L.bB, Ptrofs.zero, 4 * (n + 2), true, false⟩,
   ⟨L.bW, Ptrofs.zero, 4 * n, true, false⟩, ⟨N, ofs92, 8, true, false⟩,
   ⟨L.bB, pospOfs n, 4 * n, true, false⟩]

/-- `cellsLocs` with the struct's `hint`/`maxpos` region `lh` (`cellsLocs L n` is
`cellsLocsAt (hmLoc Block.nvCellsArg Ptrofs.zero) L n`). -/
def cellsLocsAt (lh : Hybrid.Footprint.Loc) (L : Loc) (n : Nat) : List Hybrid.Footprint.Loc :=
  [⟨L.bg, L.gofs, 8 * L.M * n, false, true⟩, ⟨L.bl, L.lofs, 4 * n, true, false⟩,
   ⟨L.bp, L.pofs, 4 * n, true, false⟩, ⟨L.bn, L.nofs, 4, true, false⟩,
   ⟨L.bc, L.cofs, 4 * n, true, false⟩, ⟨L.ba, L.aofs, 8 * L.M, true, true⟩,
   ⟨L.bS, Ptrofs.zero, 8 * L.M, false, true⟩, ⟨L.bB, Ptrofs.zero, 4 * (n + 2), true, false⟩,
   ⟨L.bW, Ptrofs.zero, 4 * n, true, false⟩, lh,
   ⟨L.bB, pospOfs n, 4 * n, true, false⟩]

theorem cellsLocs_eq (L : Loc) (n : Nat) : cellsLocs L n = cellsLocsAt (hmLoc N Ptrofs.zero) L n := rfl

/-- `posp`'s offset as `locate` computes it. -/
theorem ofsP_eq (n : Nat) :
    Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat (4 * (n + 2)))) = pospOfs n := by
  apply bvp_inj.1
  rw [bvp_add, bvp_zero, bvp_repr, bvp_repr, intOfZ_of_nat, intOfZ_zOfInt]
  simp

/-- The arguments as the computation sees them. -/
theorem view_cells {n : Nat} (bN : block) (oN : ptrofs) (L : Loc) (st : RefineSt n) (lo w : Nat) :
    (([.Vptr bN oN] : List val) ++ cellsPtrs L st lo w).map Hybrid.Footprint.view =
      [.Vundef, .Vundef, .Vundef, .Vundef, .Vundef, .Vundef, .Vundef, .Vundef, .Vundef, .Vundef,
       .Vint (ir L.level), .Vint (ir L.M), .Vint (ir n), .Vint (ir lo), .Vint (ir w),
       .Vlong (lr st.longcode)] := rfl

theorem locate_cells {n : Nat} (bN : block) (oN : ptrofs) (L : Loc) (st : RefineSt n) (lo w : Nat)
    (hM : L.M < 2147483648) (hn : n < 2147483648) :
    Hybrid.Footprint.locate (([.Vptr bN oN] : List val) ++ cellsPtrs L st lo w)
      (RefineCells.spec.regions ((([.Vptr bN oN] : List val) ++ cellsPtrs L st lo w).map Hybrid.Footprint.view)) =
      some (cellsLocsAt (hmLoc bN oN) L n) := by
  rw [view_cells]
  simp only [RefineCells.spec, RefineCells.regions, RefineCells.len, List.getElem?_cons_succ,
    List.getElem?_cons_zero, signed_ir hM, signed_ir hn, Int.toNat_natCast]
  simp only [Hybrid.Footprint.locate, cellsPtrs, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, padd0, ofsP_eq, Option.map_some, cellsLocsAt]

open NautyVerified.RefineCells (byteNat natByte ints words leBytes intBytes)
open NautyVerified.RefineCells.CB
open NautyVerified.Proofs.Set (longs)

theorem toNat_ofNat (k : Nat) : ZArith.BinInt.Z.to_nat (ZArith.BinInt.Z.of_nat k) = k := by
  simp [ZArith.BinInt.Z.to_nat, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]

theorem readBytes_toMem (l : List Nat) (h : ∀ x ∈ l, x < 256) :
    ∃ xs, Hybrid.Footprint.readBytes false (toMem l) = some xs ∧ xs.map byteNat = l :=
  ⟨l.map natByte, by
    simp only [Hybrid.Footprint.readBytes, Bool.false_eq_true, ite_false]
    rw [show toMem l = (l.map natByte).map memval.Byte by simp [toMem]]
    exact Hybrid.Footprint.mapM_byteOf_bytes _, map_byteNat_natByte h⟩

/-- An `int` array region. -/
theorem readAll_cons32 {m : mem} {l : Hybrid.Footprint.Loc} {ls : List Hybrid.Footprint.Loc}
    {rest : List (List byte)} {x : Nat → Lib.Integers.int} {k : Nat} (hl : l.len = 4 * k)
    (hw : l.wide = false)
    (h : ArrayAt m .Mint32 l.b (intOfZ (Ptrofs.unsigned l.ofs)) (fun i => .Vint (x i)) k)
    (hk : 0 < k) (hrest : Hybrid.Footprint.readAll m ls = some rest) :
    ∃ xs, Hybrid.Footprint.readAll m (l :: ls) = some (xs :: rest) ∧
      xs.map byteNat = ints (fun i => (bv32 (x i)).toInt) k := by
  have hb := bytes_of_array32 h
  rw [zOfInt_intOfZ] at hb
  obtain ⟨xs, hr, hx⟩ := readBytes_toMem _ (ints_lt _ k)
  refine ⟨xs, readAll_cons (by omega) (fun h' => by rw [hw] at h'; cases h') ?_
    (by rw [hw]; exact hr) hrest, hx⟩
  rw [hl, zofNat]; exact hb

/-- A wide region of words. -/
theorem readAll_cons64 {m : mem} {l : Hybrid.Footprint.Loc} {ls : List Hybrid.Footprint.Loc}
    {rest : List (List byte)} {x : Nat → Lib.Integers.int64} {k : Nat} (hl : l.len = 8 * k)
    (hw : l.wide = true)
    (h : ArrayAt m .Mint64 l.b (intOfZ (Ptrofs.unsigned l.ofs)) (longs x) k)
    (hk : 0 < k) (hrest : Hybrid.Footprint.readAll m ls = some rest) :
    ∃ xs, Hybrid.Footprint.readAll m (l :: ls) = some (xs :: rest) ∧
      xs.map byteNat = words (fun i => bv64 (x i)) k := by
  have c8 : csize .Mint64 = 8 := rfl
  obtain ⟨bs, hb, hr⟩ := Hybrid.Footprint.readWords_of_loads (m := m) (b := l.b) k
    (intOfZ (Ptrofs.unsigned l.ofs)) x fun i hi => by
      have := h.load i hi
      simp only [elemOfs, c8] at this
      exact this
  rw [zOfInt_intOfZ] at hb
  have hlen : bs.length = 8 * k := by
    rw [Mem.loadbytes_length _ _ _ _ _ hb]; exact toNat_ofNat _
  refine ⟨_, readAll_cons (by omega) (fun _ => ⟨?_, ?_⟩) (by rw [hl]; exact hb)
    (by rw [hw]; simp only [Hybrid.Footprint.readBytes, ite_true, hlen,
      Nat.mul_div_cancel_left _ (show 0 < 8 by decide)]; exact hr) hrest, longs_map k x⟩
  · obtain ⟨c, hc⟩ := (h.writable 0 hk).2
    have := congrArg intOfZ hc
    simp only [elemOfs, c8, Int.ofNat_zero, Int.mul_zero, Int.add_zero, intOfZ_zOfInt, intOfZ_mul] at this
    rw [this]
    have : intOfZ (align_chunk .Mint64) = 8 := rfl
    rw [this]; simp
  · have := h.fits; rw [c8] at this; rw [hl]; push_cast; omega

/-- The struct's `hint` and `maxpos`. -/
theorem readAll_consHM {m : mem} {ls : List Hybrid.Footprint.Loc} {rest : List (List byte)}
    {x y : Lib.Integers.int} {bN : block} {oN : ptrofs} (hfit : intOfZ (Ptrofs.unsigned oN) + 112 < 2 ^ 64)
    (hx : Mem.load .Mint32 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 92)) = some (.Vint x))
    (hy : Mem.load .Mint32 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 96)) = some (.Vint y))
    (hrest : Hybrid.Footprint.readAll m ls = some rest) :
    ∃ xs, Hybrid.Footprint.readAll m (hmLoc bN oN :: ls) = some (xs :: rest) ∧
      xs.map byteNat = leBytes 4 (bv32 x).toNat ++ leBytes 4 (bv32 y).toNat := by
  have h1 := bytes_of_load32 hx
  have h2 := bytes_of_load32 hy
  rw [show intOfZ (Ptrofs.unsigned oN) + 96 = intOfZ (Ptrofs.unsigned oN) + 92 + ((4 : Nat) : Int) by omega]
    at h2
  have hj := loadbytes_join (o := intOfZ (Ptrofs.unsigned oN) + 92) (k := 4) (l := 4) h1 h2
  rw [← toMem_append] at hj
  obtain ⟨xs, hr, hxs⟩ := readBytes_toMem (leBytes 4 (bv32 x).toNat ++ leBytes 4 (bv32 y).toNat)
    (fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · exact leBytes_lt _ _ z hz
      · exact leBytes_lt _ _ z hz)
  refine ⟨xs, readAll_cons (l := hmLoc bN oN) (by simp) (fun h' => by cases h') ?_ hr hrest, hxs⟩
  rw [unsigned_addK (by omega), zofNat]
  exact hj

/-- The bytes `refine_cells` reads, decoded. -/
def cellsIns {n : Nat} (L : Loc) (st : RefineSt n) (aw w2 : Nat → Lib.Integers.int64)
    (cv bv wv : Nat → Lib.Integers.int) (x y : Lib.Integers.int) (pv : Nat → Lib.Integers.int) :
    List (List Nat) :=
  [words (fun i => bv64 (L.gw i)) (L.M * n),
   ints (fun i => (bv32 (ir (st.lab[i]! : Int))).toInt) n,
   ints (fun i => (bv32 (ir (st.ptn[i]! : Int))).toInt) n,
   ints (fun _ => (bv32 (ir (st.numcells : Int))).toInt) 1,
   ints (fun i => (bv32 (cv i)).toInt) n,
   words (fun i => bv64 (aw i)) L.M,
   words (fun i => bv64 (w2 i)) L.M,
   ints (fun i => (bv32 (bv i)).toInt) (n + 2),
   ints (fun i => (bv32 (wv i)).toInt) n,
   leBytes 4 (bv32 x).toNat ++ leBytes 4 (bv32 y).toNat,
   ints (fun i => (bv32 (pv i)).toInt) n]

theorem unsigned_zero_int : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := by simp

theorem readAll_cellsAt {n : Nat} {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int} {x y : Lib.Integers.int}
    {bN : block} {oN : ptrofs} (hfit : intOfZ (Ptrofs.unsigned oN) + 112 < 2 ^ 64)
    (hok : Ok n L) (hm : Mem m L ctx st aw)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M)
    (hx : Mem.load .Mint32 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 92)) = some (.Vint x))
    (hy : Mem.load .Mint32 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 96)) = some (.Vint y))
    {pv : Nat → Lib.Integers.int}
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n) :
    ∃ ins, Hybrid.Footprint.readAll m (cellsLocsAt (hmLoc bN oN) L n) = some ins ∧
      ins.map (·.map byteNat) = cellsIns L st aw w2 cv bv wv x y pv := by
  have hn0 := hok.n0
  have hM1 := hok.M1
  rw [← unsigned_zero_int] at hW hB hS
  obtain ⟨i10, r10, e10⟩ := readAll_cons32 (l := ⟨L.bB, pospOfs n, 4 * n, true, false⟩) rfl rfl hP hn0
    (ls := []) rfl
  obtain ⟨i9, r9, e9⟩ := readAll_consHM hfit hx hy r10
  obtain ⟨i8, r8, e8⟩ := readAll_cons32 (l := ⟨L.bW, Ptrofs.zero, 4 * n, true, false⟩) rfl rfl hW hn0 r9
  obtain ⟨i7, r7, e7⟩ := readAll_cons32 (l := ⟨L.bB, Ptrofs.zero, 4 * (n + 2), true, false⟩) rfl rfl hB
    (by omega) r8
  obtain ⟨i6, r6, e6⟩ := readAll_cons64 (l := ⟨L.bS, Ptrofs.zero, 8 * L.M, false, true⟩) rfl rfl hS hM1 r7
  obtain ⟨i5, r5, e5⟩ := readAll_cons64 (l := ⟨L.ba, L.aofs, 8 * L.M, true, true⟩) rfl rfl hm.act hM1 r6
  obtain ⟨i4, r4, e4⟩ := readAll_cons32 (l := ⟨L.bc, L.cofs, 4 * n, true, false⟩) rfl rfl hc hn0 r5
  obtain ⟨i3, r3, e3⟩ := readAll_cons32 (l := ⟨L.bn, L.nofs, 4, true, false⟩) (k := 1) rfl rfl hm.nc
    (by decide) r4
  obtain ⟨i2, r2, e2⟩ := readAll_cons32 (l := ⟨L.bp, L.pofs, 4 * n, true, false⟩) rfl rfl hm.ptn hn0 r3
  obtain ⟨i1, r1, e1⟩ := readAll_cons32 (l := ⟨L.bl, L.lofs, 4 * n, true, false⟩) rfl rfl hm.lab hn0 r2
  obtain ⟨i0, r0, e0⟩ := readAll_cons64 (l := ⟨L.bg, L.gofs, 8 * L.M * n, false, true⟩) (k := L.M * n)
    (Nat.mul_assoc _ _ _) rfl hm.graph.arr (Nat.mul_pos hM1 hn0) r1
  exact ⟨_, r0, by
    simp only [List.map_cons, List.map_nil, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, cellsIns]⟩

theorem readAll_cells {n : Nat} {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int} {x y : Lib.Integers.int}
    (hok : Ok n L) (hm : Mem m L ctx st aw)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M)
    (hx : Mem.load .Mint32 m N (zOfInt 92) = some (.Vint x))
    (hy : Mem.load .Mint32 m N (zOfInt 96) = some (.Vint y))
    {pv : Nat → Lib.Integers.int}
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n) :
    ∃ ins, Hybrid.Footprint.readAll m (cellsLocs L n) = some ins ∧
      ins.map (·.map byteNat) = cellsIns L st aw w2 cv bv wv x y pv :=
  readAll_cellsAt (oN := Ptrofs.zero) (by decide) hok hm hc hW hB hS
    (by rw [unsigned_zero_int, Int.zero_add]; exact hx) (by rw [unsigned_zero_int, Int.zero_add]; exact hy) hP

open NautyVerified.RefineCells (Par St Corr RunHex BoundsHex intAt wordAt)

/-- The model's read-only inputs in `refine`'s state. -/
def cellsPar (n : Nat) (L : Loc) (lo w : Nat) (w2 : Nat → Lib.Integers.int64) : Par :=
  { n := n, m := L.M, wlo := lo, wn := w, level := L.level,
    g := wordAt (words (fun i => bv64 (L.gw i)) (L.M * n)), ws := wordAt (words (fun i => bv64 (w2 i)) L.M) }

theorem signed_lr' {a : Int} (h1 : -2 ^ 63 ≤ a) (h2 : a < 2 ^ 63) :
    intOfZ (Lib.Integers.Int64.signed (lr a)) = a := by
  rw [intOfZ_Int64_signed, bv64_repr, intOfZ_zOfInt, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem ints_two (f : Nat → Int) : intBytes (f 0) ++ intBytes (f 1) = ints f 2 := by
  simp [RefineCells.ints, List.range_succ]

theorem inInt_bv32 (c : Lib.Integers.int) : InInt (bv32 c).toInt := by
  have h1 := BitVec.le_toInt (bv32 c)
  have h2 := BitVec.toInt_lt (x := bv32 c)
  simp at h1 h2
  exact ⟨by omega, by omega⟩

/-- The list as the model reads it from `count`'s bytes. -/
abbrev cntOf (cv : Nat → Lib.Integers.int) : Nat → Nat := fun j => (bv32 (cv j)).toInt.toNat

/-- `posp`'s ends, decoded as the model reads them. -/
theorem pospI_of_ok {pv : Nat → Lib.Integers.int} {ptn : Array Nat} {level n : Nat}
    (hsz : ptn.size < 2147483648) (hP : PospOk (fun i => .Vint (pv i)) ptn level n) :
    RefineCells.PospI (intAt (ints (fun i => (bv32 (pv i)).toInt) n)) ptn level n := by
  intro c hc hs
  obtain ⟨e, he, hie⟩ := hP c hc hs
  have hes := hie.size
  refine ⟨e, ?_, hie⟩
  rw [intAt_ints hc (inInt_bv32 (pv c)), show pv c = ir (e : Int) from val.Vint.inj he,
    toInt_ir ⟨by omega, by omega⟩]

/-- The model's ends, stored as `int`s. -/
theorem pospOk_of_pospI {p : Nat → Int} {ptn : Array Nat} {level n : Nat}
    (h : RefineCells.PospI p ptn level n) : PospOk (fun i => .Vint (ir (p i))) ptn level n := by
  intro c hc hs
  obtain ⟨e, he, hie⟩ := h c hc hs
  exact ⟨e, by simp only [he], hie⟩

theorem run_cells (hR : RunHex) {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int} {lo w split1 split2 : Nat}
    {m : mem} {ins : List (List byte)} {bN : block} {oN : ptrofs}
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (hsym : GSymm ctx)
    (h12 : split1 < split2) (h2n : split2 < n)
    (hwsR : SetRep (fun k => bv64 (w2 k)) L.M (worksetOf n st.lab split1 split2))
    (hwin : lo + w ≤ L.M) (hw0 : 0 < w)
    (hz : ∀ j < L.M, (j < lo ∨ lo + w ≤ j) → bv64 (w2 j) = 0)
    {pv : Nat → Lib.Integers.int}
    (hins : ins.map (·.map byteNat) = cellsIns L st aw w2 cv bv wv (ir st.hint) (ir st.maxpos) pv)
    (hL : CellList.ListOk (cntOf cv) st.ptn L.level n)
    (hPo : PospOk (fun i => .Vint (pv i)) st.ptn L.level n) :
    let st1 : RefineSt n := { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) }
    ∃ s', Corr L.M s' (refineNontrivial ctx L.level split1 split2 st) ∧
      CellList.ListOk (fun j => (s'.count j).toNat) (refineNontrivial ctx L.level split1 split2 st).ptn
        L.level n ∧
      RefineCells.PospI s'.posp (refineNontrivial ctx L.level split1 split2 st).ptn L.level n ∧
      RefineCells.spec.run (([.Vptr bN oN] : List val) ++ cellsPtrs L st1 lo w |>.map
        Hybrid.Footprint.view) ins =
        some (.Vlong (lr s'.longcode),
          (RefineCells.encode (cellsPar n L lo w w2) s' (cellsIns L st aw w2 cv bv wv (ir st.hint)
            (ir st.maxpos) pv)).map (·.map natByte)) := by
  intro st1
  have hn := hok.nlt
  have hMl := hok.Mlt
  have hlev := hok.levlt
  have hso := hi.ok
  have hc1 : st1.longcode < 32768 := mash_lt _ _
  let s : St :=
    { lab := intAt (ints (fun i => (bv32 (ir (st.lab[i]! : Int))).toInt) n),
      ptn := intAt (ints (fun i => (bv32 (ir (st.ptn[i]! : Int))).toInt) n),
      count := intAt (ints (fun i => (bv32 (cv i)).toInt) n),
      bucket := intAt (ints (fun i => (bv32 (bv i)).toInt) (n + 2)),
      workperm := intAt (ints (fun i => (bv32 (wv i)).toInt) n),
      active := wordAt (words (fun i => bv64 (aw i)) L.M),
      numcells := intAt (ints (fun _ => (bv32 (ir (st.numcells : Int))).toInt) 1) 0,
      hint := intAt (leBytes 4 (bv32 (ir st.hint)).toNat ++ leBytes 4 (bv32 (ir st.maxpos)).toNat) 0,
      maxpos := intAt (leBytes 4 (bv32 (ir st.hint)).toNat ++ leBytes 4 (bv32 (ir st.maxpos)).toNat) 1,
      longcode := st1.longcode,
      posp := intAt (ints (fun i => (bv32 (pv i)).toInt) n) }
  have hmh : leBytes 4 (bv32 (ir st.hint)).toNat ++ leBytes 4 (bv32 (ir st.maxpos)).toNat =
      ints (fun i => if i = 0 then (st.hint : Int) else st.maxpos) 2 := by
    rw [← ints_two, ← intBytes_bv32, ← intBytes_bv32, toInt_ir ⟨by omega, by have := hi.hint; omega⟩,
      toInt_ir ⟨by omega, by have := hi.maxpos; omega⟩]
    simp
  have hcorr : Corr L.M s st1 :=
    { lab := fun i hi' => by
        have := hso.labOk i (by rw [hso.labSize]; exact hi')
        show intAt _ i = _
        rw [intAt_ints hi' (by rw [toInt_ir ⟨by omega, by omega⟩]; omega), toInt_ir ⟨by omega, by omega⟩]
      ptn := fun i hi' => by
        have := hi.ptnSmall i hi'
        show intAt _ i = _
        rw [intAt_ints hi' (by rw [toInt_ir ⟨by omega, by omega⟩]; omega), toInt_ir ⟨by omega, by omega⟩]
      active := Graph.setRep_congr hm.actRep fun k hk => (wordAt_words (f := fun i => bv64 (aw i)) hk).symm
      numcells := by
        show intAt _ 0 = _
        rw [intAt_ints (by decide) (by rw [toInt_ir ⟨by omega, by omega⟩]; omega),
          toInt_ir ⟨by omega, by omega⟩]
      hint := by
        show intAt _ 0 = _
        rw [hmh, intAt_ints (by decide) (by have := hi.hint; simp; omega)]; simp [st1]
      maxpos := by
        show intAt _ 1 = _
        rw [hmh, intAt_ints (by decide) (by have := hi.maxpos; simp; omega)]; simp [st1]
      longcode := rfl }
  obtain ⟨s', hrun, hc', hlist', hpos'⟩ := hR (ctx := ctx) (level := L.level) (P := cellsPar n L lo w w2) (s := s)
    rfl rfl hlev (show 64 * L.M < _ by omega) (by omega)
    (fun v hv => Graph.setRep_congr (hm.graph.rep v hv) fun k hk => by
      simp only [cellsPar] at hk ⊢
      have h1 := Nat.mul_le_mul_left L.M (show v + 1 ≤ n by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      rw [Nat.mul_comm v L.M, wordAt_words (by omega)])
    hsym
    (Graph.setRep_congr hwsR fun k hk => (wordAt_words (n := L.M) (f := fun i => bv64 (w2 i)) hk).symm)
    (fun k hk hk' => by
      show wordAt _ _ = _
      rw [wordAt_words (n := L.M) (f := fun i => bv64 (w2 i)) hk]; exact hz k hk hk')
    hw0 hwin hso hnc h12 h2n hcorr
    (CellList.Seg.congr hL (fun j _ hj => by
      show (intAt _ j).toNat = _
      rw [intAt_ints hj (inInt_bv32 (cv j))]) fun _ _ _ => rfl)
    (pospI_of_ok (by rw [hso.ptnSize]; omega) hPo)
  refine ⟨s', hc', hlist', hpos', ?_⟩
  simp only [RefineCells.spec, RefineCells.callRun, cellsPtrs, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, Hybrid.Footprint.view, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [hins, signed_ir hlev, signed_ir (show L.M < 2147483648 by omega), signed_ir (show n < 2147483648 by omega),
    signed_ir (show lo < 2147483648 by omega), signed_ir (show w < 2147483648 by omega),
    signed_lr' (by omega) (by omega)]
  simp only [RefineCells.onBytes, cellsIns, RefineCells.decode]
  rw [ite_eq_left_iff.2 fun h => absurd ⟨by omega, by omega, by omega, by omega, by omega⟩ h]
  change Option.map _ (Option.map (fun s' => (s'.longcode, RefineCells.encode (cellsPar n L lo w w2) s' _))
    (RefineCells.run (cellsPar n L lo w w2) s)) = _
  rw [hrun]
  rfl

/-! ## The precondition's side conditions -/

theorem pw_idx {l : List block} (h : l.Pairwise (· ≠ ·)) (idx : List Nat) (hn : idx.Pairwise (· ≠ ·))
    (hl : ∀ i ∈ idx, i < l.length) (d : block) : (idx.map (l.getD · d)).Pairwise (· ≠ ·) := by
  rw [List.pairwise_map]
  refine hn.imp_of_mem fun {a b} ha hb hab => ?_
  have h1 := hl a ha
  have h2 := hl b hb
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2]
  simp only [Option.getD_some]
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact pw_ne h a b hlt h2
  · exact (pw_ne h b a hlt h1).symm

theorem cells_distinct {n : Nat} {L : Loc} {bN : block} {lh : Hybrid.Footprint.Loc} (hok : Ok n L)
    (hA : L.Apart bN) :
    (bN :: ((cellsLocsAt lh L n).take 9).map Hybrid.Footprint.Loc.b).Pairwise (· ≠ ·) := by
  have := pw_idx hok.distinct [0, 1, 2, 3, 4, 5, 8, 9, 7] (by decide) (by simp [Loc.blocks]) bN
  refine List.pairwise_cons.2 ⟨?_, by simpa [Loc.blocks, cellsLocsAt] using this⟩
  intro z hz
  simp only [cellsLocsAt, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hA 0 (by decide)).symm
  · exact (hA 1 (by decide)).symm
  · exact (hA 2 (by decide)).symm
  · exact (hA 3 (by decide)).symm
  · exact (hA 4 (by decide)).symm
  · exact (hA 5 (by decide)).symm
  · exact (hA 8 (by decide)).symm
  · exact (hA 9 (by decide)).symm
  · exact (hA 7 (by decide)).symm

theorem exists_elem {k : Nat} {base z : Int} (s : Nat) (h1 : base ≤ z) (h2 : z < base + s * k) :
    ∃ i : Nat, i < k ∧ base + s * i ≤ z ∧ z < base + s * i + s := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : z < base + s * k
    · obtain ⟨i, hi, h3, h4⟩ := ih h
      exact ⟨i, by omega, h3, h4⟩
    · refine ⟨k, by omega, by omega, ?_⟩
      have : (s : Int) * ((k + 1 : Nat) : Int) = s * k + s := by push_cast; rw [Int.mul_add, Int.mul_one]
      omega

/-- An array's region is writable. -/
theorem _root_.NautyVerified.Logic.ArrayAt.rangePerm {m : mem} {c : memory_chunk} {b : block} {ofs : ptrofs} {vals : Nat → val}
    {k : Nat} (h : ArrayAt m c b (intOfZ (Ptrofs.unsigned ofs)) vals k) (len : Nat)
    (hlen : (len : Int) = csize c * k) :
    Mem.range_perm m b (Ptrofs.unsigned ofs)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned ofs) (ZArith.BinInt.Z.of_nat len)) .Cur .Writable := by
  intro z ⟨hz1, hz2⟩
  change intOfZ _ ≤ intOfZ _ at hz1
  change intOfZ _ < intOfZ _ at hz2
  rw [intOfZ_add, intOfZ_of_nat, hlen] at hz2
  have hs := csize_pos c
  obtain ⟨i, hi, h3, h4⟩ := exists_elem (k := k) (csize c).toNat hz1
    (by rw [Int.toNat_of_nonneg (by omega)]; exact hz2)
  rw [Int.toNat_of_nonneg (by omega)] at h3 h4
  refine (h.writable i hi).1 z ⟨?_, ?_⟩
  · show intOfZ _ ≤ intOfZ _
    rw [elemOfs, intOfZ_zOfInt]; exact h3
  · show intOfZ _ < intOfZ _
    rw [intOfZ_add, elemOfs, intOfZ_zOfInt]; exact h4

theorem _root_.NautyVerified.Logic.ArrayAt.aligned {m : mem} {c : memory_chunk} {b : block} {base : Int} {vals : Nat → val}
    {k : Nat} (h : ArrayAt m c b base vals k) (hk : 0 < k) : intOfZ (align_chunk c) ∣ base := by
  obtain ⟨q, hq⟩ := (h.writable 0 hk).2
  have := congrArg intOfZ hq
  simp only [elemOfs, Int.ofNat_zero, Int.mul_zero, Int.add_zero, intOfZ_zOfInt] at this
  rw [this]
  show _ ∣ intOfZ (ZArith.BinInt.Z.mul _ _)
  rw [intOfZ_mul]
  exact Int.dvd_mul_right _ _

theorem region32 {m : mem} {b : block} {ofs : ptrofs} {x : Nat → val} {k : Nat}
    (h : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) x k) (hk : 0 < k) :
    (4 : Int) ∣ intOfZ (Ptrofs.unsigned ofs) ∧ intOfZ (Ptrofs.unsigned ofs) + (4 * k : Nat) < 2 ^ 64 ∧
    (true = true → Mem.range_perm m b (Ptrofs.unsigned ofs)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned ofs) (ZArith.BinInt.Z.of_nat (4 * k))) .Cur .Writable) :=
  ⟨h.aligned hk, by have := h.fits; push_cast; exact this,
   fun _ => h.rangePerm _ (by push_cast; rfl)⟩

theorem region64 {m : mem} {b : block} {ofs : ptrofs} {x : Nat → val} {k : Nat} {wr : Bool}
    (h : ArrayAt m .Mint64 b (intOfZ (Ptrofs.unsigned ofs)) x k) (hk : 0 < k) :
    (8 : Int) ∣ intOfZ (Ptrofs.unsigned ofs) ∧ intOfZ (Ptrofs.unsigned ofs) + (8 * k : Nat) < 2 ^ 64 ∧
    (wr = true → Mem.range_perm m b (Ptrofs.unsigned ofs)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned ofs) (ZArith.BinInt.Z.of_nat (8 * k))) .Cur .Writable) :=
  ⟨h.aligned hk, by have := h.fits; push_cast; exact this,
   fun _ => h.rangePerm _ (by push_cast; rfl)⟩

/-- The struct's offset is aligned. -/
theorem StructOk.dvd8 {b : block} {o : ptrofs} {w : Nat} {m : mem} (h : StructOk b o w m) (hw : 0 < w) :
    (8 : Int) ∣ intOfZ (Ptrofs.unsigned o) := by
  obtain ⟨q, hq⟩ := (h 0 hw).2
  have hq' := congrArg intOfZ hq
  have h8 : intOfZ (align_chunk .Mint64) = 8 := rfl
  simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul, h8] at hq'
  exact ⟨intOfZ q, by push_cast at hq'; omega⟩

theorem regionsOk_cells {n : Nat} {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int}
    (hok : Ok n L) (hm : Mem m L ctx st aw)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M) {bN : block} {oN : ptrofs}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 112 < 2 ^ 64) (hC : StructOk bN oN 14 m)
    {pv : Nat → Lib.Integers.int}
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n) :
    RefineCells.RegionsOk m (cellsLocsAt (hmLoc bN oN) L n) := by
  have hn0 := hok.n0
  have hM1 := hok.M1
  rw [← unsigned_zero_int] at hW hB hS
  intro i l hl
  match i, hl with
  | 0, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    have r := region64 (wr := false) hm.graph.arr (Nat.mul_pos hM1 hn0)
    simpa [RefineCells.aligns, Nat.mul_assoc] using r
  | 1, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    simpa [RefineCells.aligns] using region32 hm.lab hn0
  | 2, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    simpa [RefineCells.aligns] using region32 hm.ptn hn0
  | 3, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    simpa [RefineCells.aligns] using region32 hm.nc (by decide)
  | 4, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    simpa [RefineCells.aligns] using region32 hc hn0
  | 5, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    simpa [RefineCells.aligns] using region64 (wr := true) hm.act hM1
  | 6, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    simpa [RefineCells.aligns] using region64 (wr := false) hS hM1
  | 7, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    simpa [RefineCells.aligns] using region32 hB (by omega)
  | 8, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    simpa [RefineCells.aligns] using region32 hW hn0
  | 9, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    have h8 := hC.dvd8 (by decide)
    have hu : intOfZ (Ptrofs.unsigned (Ptrofs.add oN (Ptrofs.repr (ZArith.BinInt.Z.of_nat 92)))) =
        intOfZ (Ptrofs.unsigned oN) + 92 := by
      rw [unsigned_addK (k := 92) (by omega), intOfZ_zOfInt]; rfl
    refine ⟨show ((4 : Nat) : Int) ∣ _ by rw [hu]; omega, by rw [hu]; push_cast; omega,
      fun _ z ⟨hz1, hz2⟩ => ?_⟩
    change intOfZ _ ≤ intOfZ _ at hz1
    change intOfZ _ < intOfZ _ at hz2
    rw [intOfZ_add, intOfZ_of_nat, hu] at hz2
    rw [hu] at hz1
    change intOfZ z < intOfZ (Ptrofs.unsigned oN) + 92 + ((8 : Nat) : Int) at hz2
    have h4 : intOfZ (size_chunk .Mint32) = 4 := rfl
    by_cases h : intOfZ z < intOfZ (Ptrofs.unsigned oN) + 96
    · refine (hC.access (i := 11) (k := 92) (c := .Mint32) (by decide) (by decide) (by decide)
        (by decide)).1 z ⟨show intOfZ _ ≤ intOfZ _ by rw [intOfZ_zOfInt]; push_cast; omega,
        show intOfZ _ < intOfZ _ by rw [intOfZ_add, intOfZ_zOfInt, h4]; push_cast; omega⟩
    · refine (hC.access (i := 12) (k := 96) (c := .Mint32) (by decide) (by decide) (by decide)
        (by decide)).1 z ⟨show intOfZ _ ≤ intOfZ _ by rw [intOfZ_zOfInt]; push_cast; omega,
        show intOfZ _ < intOfZ _ by rw [intOfZ_add, intOfZ_zOfInt, h4]; push_cast; omega⟩
  | 10, hl =>
    simp only [cellsLocsAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    simpa [RefineCells.aligns] using region32 hP hn0
  | _ + 11, hl => simp [cellsLocsAt] at hl

/-! ## After the call -/

open NautyVerified.Proofs.Alloc (Keep)
open NautyVerified.Proofs.Graph (GraphAt)

theorem arr32_after {m m' : mem} {b : block} {ofs : ptrofs} {k : Nat} {f : Nat → Int} {vals : Nat → val}
    (hold : ArrayAt m .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) vals k)
    (hacc : ∀ c o, Mem.valid_access m c b o .Writable → Mem.valid_access m' c b o .Writable)
    (hl : Mem.loadbytes m' b (Ptrofs.unsigned ofs) (ZArith.BinInt.Z.of_nat (4 * k)) =
      some (((ints f k).map natByte).map memval.Byte)) :
    ArrayAt m' .Mint32 b (intOfZ (Ptrofs.unsigned ofs)) (fun i => .Vint (ir (f i))) k := by
  have c4 : csize .Mint32 = 4 := rfl
  rw [List.map_map, ← zOfInt_intOfZ (Ptrofs.unsigned ofs), zofNat] at hl
  exact array32_of_bytes hl (fun i hi => hacc _ _ (hold.writable i hi)) hold.base_nonneg
    (by have := hold.fits; rw [c4] at this; exact this)

theorem arr64_after {m m' : mem} {b : block} {ofs : ptrofs} {k : Nat} {f : Nat → BitVec 64}
    {vals : Nat → val}
    (hold : ArrayAt m .Mint64 b (intOfZ (Ptrofs.unsigned ofs)) vals k)
    (hacc : ∀ c o, Mem.valid_access m c b o .Writable → Mem.valid_access m' c b o .Writable)
    (hl : Mem.loadbytes m' b (Ptrofs.unsigned ofs) (ZArith.BinInt.Z.of_nat (8 * k)) =
      some (((words f k).map natByte).map memval.Byte)) :
    ArrayAt m' .Mint64 b (intOfZ (Ptrofs.unsigned ofs))
      (fun i => .Vlong (Int64.repr (zOfInt (f i).toNat))) k := by
  have c8 : csize .Mint64 = 8 := rfl
  rw [List.map_map, ← zOfInt_intOfZ (Ptrofs.unsigned ofs), zofNat] at hl
  exact array64_of_bytes hl (fun i hi => hacc _ _ (hold.writable i hi)) hold.base_nonneg
    (by have := hold.fits; rw [c8] at this; exact this)

theorem load_after {m : mem} {h x : Int} {bN : block} {oN : ptrofs}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 112 < 2 ^ 64) (hal : (8 : Int) ∣ intOfZ (Ptrofs.unsigned oN))
    (hl : Mem.loadbytes m bN (Ptrofs.unsigned (hmLoc bN oN).ofs) (ZArith.BinInt.Z.of_nat 8) =
      some (((intBytes h ++ intBytes x).map natByte).map memval.Byte)) :
    Mem.load .Mint32 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 92)) = some (.Vint (ir h)) ∧
      Mem.load .Mint32 m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 96)) = some (.Vint (ir x)) := by
  rw [List.map_map, unsigned_addK (by omega), zofNat] at hl
  change Mem.loadbytes m bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 92)) (zOfInt (8 : Nat)) =
    some (toMem (intBytes h ++ intBytes x)) at hl
  have h1 := loadbytes_sub hl (s := 0) (k := 4) (by decide)
  have h2 := loadbytes_sub hl (s := 4) (k := 4) (by decide)
  rw [toMem_drop_take, List.drop_zero, List.take_left' (length_intBytes h)] at h1
  rw [toMem_drop_take, List.drop_left' (length_intBytes h),
    List.take_of_length_le (by rw [length_intBytes]; exact Nat.le_refl _)] at h2
  rw [show intOfZ (Ptrofs.unsigned oN) + 92 + ((0 : Nat) : Int) = intOfZ (Ptrofs.unsigned oN) + 92 by omega]
    at h1
  rw [show intOfZ (Ptrofs.unsigned oN) + 92 + ((4 : Nat) : Int) = intOfZ (Ptrofs.unsigned oN) + 96 by omega]
    at h2
  have e : ∀ v : Int, Lib.Integers.Int.repr (zOfInt ((RefineCells.le (intBytes v) : Nat) : Int)) = ir v := fun v => by
    rw [le_intBytes, ir_emod]
  have hd : ∀ k : Int, (4 : Int) ∣ k → ZArith.BinInt.Z.divide (align_chunk .Mint32) (zOfInt k) := by
    rintro k ⟨q, rfl⟩
    refine ⟨zOfInt q, ?_⟩
    apply intOfZ_injective
    have h4 : intOfZ (align_chunk .Mint32) = 4 := rfl
    simp only [intOfZ_zOfInt, ZArith.BinInt.Z.mul, intOfZ_mul, h4]
  refine ⟨?_, ?_⟩
  · rw [load32_of_bytes (intBytes_lt h) h1 (hd _ (by omega)), e]
  · rw [load32_of_bytes (intBytes_lt x) h2 (hd _ (by omega)), e]

/-- What the call of `refine_cells` leaves, for the struct at `(bN, oN)`: `refineNontrivial`'s
state. -/
theorem post_cellsAt (hR : RunHex) (hBd : BoundsHex) {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int} {lo w split1 split2 : Nat}
    {m m' : mem} {v : val} {sg : Senv.t} {bN : block} {oN : ptrofs}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 112 < 2 ^ 64) (hA : L.Apart bN)
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (hsym : GSymm ctx)
    (h12 : split1 < split2) (h2n : split2 < n)
    (hwsR : SetRep (fun k => bv64 (w2 k)) L.M (worksetOf n st.lab split1 split2))
    (hwin : lo + w ≤ L.M) (hw0 : 0 < w)
    (hz : ∀ j < L.M, (j < lo ∨ lo + w ≤ j) → bv64 (w2 j) = 0)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M) (hC : StructOk bN oN 14 m)
    (hf : FieldsAtB bN oN m (cellsFields L
      { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } lo w))
    (hcert : RefineCells.Cert sg [.Vptr bN oN] m v m')
    (hL : CellList.ListOk (cntOf cv) st.ptn L.level n) {pv : Nat → Lib.Integers.int}
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n)
    (hPo : PospOk (fun i => .Vint (pv i)) st.ptn L.level n) (hcap : 2 * n + 2 ≤ L.capB) :
    let st' := refineNontrivial ctx L.level split1 split2 st
    v = .Vlong (lr st'.longcode) ∧ (∃ aw', Mem m' L ctx st' aw') ∧ StInv n L st' ∧
      (CellsOk m → Plain n L m') ∧ CntList L m' st' ∧
      Mem.load .Mint32 m' bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 92)) = some (.Vint (ir st'.hint)) ∧
      Mem.load .Mint32 m' bN (zOfInt (intOfZ (Ptrofs.unsigned oN) + 96)) = some (.Vint (ir st'.maxpos)) ∧
      Unch m m' (L.writesAt bN) ∧ Alloc.KeepA m m' ∧
      -- frame (work arrays): only plain bytes, only in `refine_cells`'s written regions
      Hybrid.Footprint.AgreesB m (cellsLocsAt (hmLoc bN oN) L n) m' ∧
      -- (refine_core, A3c3) `workperm`, `bucket` and `posp` hold `int`s, without `CellsOk`
      (∃ v : Nat → Lib.Integers.int, ArrayAt m' .Mint32 L.bW 0 (fun i => .Vint (v i)) n) ∧
      (∃ v : Nat → Lib.Integers.int, ArrayAt m' .Mint32 L.bB 0 (fun i => .Vint (v i)) (n + 2)) ∧
      (∃ v : Nat → Lib.Integers.int, ArrayAt m' .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n)))
        (fun i => .Vint (v i)) n) := by
  intro st'
  have hn := hok.nlt
  have hMl := hok.Mlt
  have hlev := hok.levlt
  obtain ⟨ins, hread, hins⟩ := readAll_cellsAt (st := st) hfit hok hm hc hW hB hS
    (hf (92, .Mint32, .Vint (ir st.hint)) (by simp [cellsFields]))
    (hf (96, .Mint32, .Vint (ir st.maxpos)) (by simp [cellsFields])) hP
  obtain ⟨s', hcorr, hlist, hpos, hrun⟩ := run_cells (lo := lo) (w := w) (cv := cv) (bv := bv) (wv := wv)
    (bN := bN) (oN := oN) hR hok hm hi hnc hsym h12 h2n hwsR hwin hw0 hz hins hL hPo
  obtain ⟨m'', hsem, hsame⟩ := hcert
  cases hsem with
  | exec _ _ _ ptrs locs ins' res outs _ _ fetched located disjoint read ran written =>
  rw [show RefineCells.spec.fields = RefineCells.fields from rfl, loadFields_cells hfit hf] at fetched
  obtain rfl := Option.some.inj fetched
  rw [locate_cells _ _ _ _ _ _ (by omega) (by omega)] at located
  obtain rfl := Option.some.inj located
  rw [hread] at read
  obtain rfl := Option.some.inj read
  rw [hrun] at ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ran)
  have d : Hybrid.Footprint.Disjoint (cellsLocsAt (hmLoc bN oN) L n) := (List.pairwise_append.1 disjoint).2.1
  have hlb := fun p hp hw => (hsame.loadbytes _ _ _).trans
    (Hybrid.Footprint.writeAll_loadbytes written d p hp hw)
  have hacc : ∀ b c o, Mem.valid_access m c b o .Writable → Mem.valid_access m' c b o .Writable :=
    fun _ _ _ hv => hsame.valid_access.2
      ⟨fun z hz => (Hybrid.Footprint.writeAll_perm written _ _ _ _).1 (hv.1 z hz), hv.2⟩
  obtain ⟨bok, bsmall, bnc, bhint, bmax, bcode⟩ :=
    hBd (ctx := ctx) hi.ok hi.ptnSmall hlev hnc hi.hint hi.maxpos h12 h2n
  rw [← unsigned_zero_int] at hW hB hS
  have lab' := arr32_after hm.lab (hacc _) (hlb (⟨L.bl, L.lofs, 4 * n, true, false⟩,
    (ints s'.lab n).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have ptn' := arr32_after hm.ptn (hacc _) (hlb (⟨L.bp, L.pofs, 4 * n, true, false⟩,
    (ints s'.ptn n).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have nc' := arr32_after (k := 1) (f := fun _ => s'.numcells) hm.nc (hacc _)
    (by rw [ints_one]; exact hlb (⟨L.bn, L.nofs, 4, true, false⟩,
      (intBytes s'.numcells).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have cnt' := arr32_after hc (hacc _) (hlb (⟨L.bc, L.cofs, 4 * n, true, false⟩,
    (ints s'.count n).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have act' := arr64_after hm.act (hacc _) (hlb (⟨L.ba, L.aofs, 8 * L.M, true, true⟩,
    (words s'.active L.M).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have bkt' := arr32_after hB (hacc _) (hlb (⟨L.bB, Ptrofs.zero, 4 * (n + 2), true, false⟩,
    (ints s'.bucket (n + 2)).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have wp' := arr32_after hW (hacc _) (hlb (⟨L.bW, Ptrofs.zero, 4 * n, true, false⟩,
    (ints s'.workperm n).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  have posp' := arr32_after hP (hacc _) (hlb (⟨L.bB, pospOfs n, 4 * n, true, false⟩,
    (ints s'.posp n).map natByte) (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  obtain ⟨lh, lm⟩ := load_after hfit (hC.dvd8 (by decide)) (hlb (hmLoc bN oN,
    (intBytes s'.hint ++ intBytes s'.maxpos).map natByte)
    (by simp [cellsLocsAt, RefineCells.encode, cellsPar]) rfl)
  rw [unsigned_zero_int] at bkt' wp'
  have hu : Unch m m' (L.writesAt bN) := Unch.same (unch_writeAll written fun l hl hw => by
    simp only [cellsLocsAt, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases hw
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr (.inl rfl)))
    · exact .inl (.inr (.inr (.inr (.inl rfl))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl rfl)))))
    · cases hw
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact .inr rfl
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))) hsame
  have hk : Alloc.KeepA m m' := KeepA.same (keepA_writeAll written) hsame
  refine ⟨by rw [hcorr.longcode], ⟨fun i => Int64.repr (zOfInt (s'.active i).toNat), ?_⟩,
    ⟨bok, bsmall, bnc, bhint, bmax, Nat.lt_trans bcode (by decide)⟩,
    fun hCN => ⟨⟨_, cnt'⟩, ⟨_, wp'⟩, ⟨_, bkt'⟩, fun i hi => hacc _ _ _ (hCN i hi), ⟨_, posp'⟩⟩,
    ⟨⟨_, cnt', IntArr.ints _, hlist.congr_node fun j _ h1 h2 => ?_⟩, ⟨_, posp', pospOk_of_pospI hpos⟩,
      hcap⟩,
    by rw [lh, hcorr.hint], by rw [lm, hcorr.maxpos], hu, hk,
    Alloc.agreesB_of_writeAll written hsame, ⟨_, wp'⟩, ⟨_, bkt'⟩, ⟨_, posp'⟩⟩
  exact Mem.frameAt hok hA hm hu (hk _) (hk _) (hk _)
    (lab'.congr fun i hi => by rw [hcorr.lab i hi]; rfl)
    (ptn'.congr fun i hi => by rw [hcorr.ptn i hi]; rfl)
    (nc'.congr fun i hi => by rw [hcorr.numcells])
    act' (Graph.setRep_congr hcorr.active fun k _ => (bv64_toNat_repr _).symm) ⟨_, cnt'⟩
  · show dec (.Vint (ir (s'.count j))) = (s'.count j).toNat
    generalize s'.count j = x at h1 h2 ⊢
    obtain ⟨k, rfl⟩ : ∃ k : Nat, x = k := ⟨x.toNat, by omega⟩
    simp only [Int.toNat_natCast] at h2 ⊢
    exact dec_ir (by omega)

/-- What the call of `refine_cells` leaves: `refineNontrivial`'s state. -/
theorem post_cells (hR : RunHex) (hBd : BoundsHex) {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int} {lo w split1 split2 : Nat}
    {m m' : mem} {v : val} {sg : Senv.t}
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (hsym : GSymm ctx)
    (h12 : split1 < split2) (h2n : split2 < n)
    (hwsR : SetRep (fun k => bv64 (w2 k)) L.M (worksetOf n st.lab split1 split2))
    (hwin : lo + w ≤ L.M) (hw0 : 0 < w)
    (hz : ∀ j < L.M, (j < lo ∨ lo + w ≤ j) → bv64 (w2 j) = 0)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M) (hC : CellsOk m)
    (hf : FieldsAt m (cellsFields L
      { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } lo w))
    (hcert : RefineCells.Cert sg [.Vptr N Ptrofs.zero] m v m')
    (hL : CellList.ListOk (cntOf cv) st.ptn L.level n) {pv : Nat → Lib.Integers.int}
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n)
    (hPo : PospOk (fun i => .Vint (pv i)) st.ptn L.level n) (hcap : 2 * n + 2 ≤ L.capB) :
    let st' := refineNontrivial ctx L.level split1 split2 st
    v = .Vlong (lr st'.longcode) ∧ (∃ aw', Mem m' L ctx st' aw') ∧ StInv n L st' ∧ Plain n L m' ∧
      CntList L m' st' ∧
      Mem.load .Mint32 m' N (zOfInt 92) = some (.Vint (ir st'.hint)) ∧
      Mem.load .Mint32 m' N (zOfInt 96) = some (.Vint (ir st'.maxpos)) ∧
      Unch m m' L.writesN ∧ Alloc.KeepA m m' ∧
      -- frame (work arrays): only plain bytes, only in `refine_cells`'s written regions
      Hybrid.Footprint.AgreesB m (cellsLocs L n) m' := by
  obtain ⟨h1, h2, h3, h4, h5, lh, lm, hu, hk, hag, -, -, -⟩ := post_cellsAt (oN := Ptrofs.zero) hR hBd (by decide)
    hok.apartN hok hm hi hnc hsym h12 h2n hwsR hwin hw0 hz hc hW hB hS hC.structOk hf.toB hcert hL hP hPo hcap
  rw [unsigned_zero_int, Int.zero_add] at lh lm
  exact ⟨h1, h2, h3, h4 hC, h5, lh, lm, hu, hk, hag⟩

/-- The call's precondition, for the struct at `(bN, oN)`. -/
theorem pre_cellsAt (hR : RunHex) {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int} {lo w split1 split2 : Nat}
    {m : mem} {bN : block} {oN : ptrofs}
    (hfit : intOfZ (Ptrofs.unsigned oN) + 112 < 2 ^ 64) (hA : L.Apart bN)
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (hsym : GSymm ctx)
    (h12 : split1 < split2) (h2n : split2 < n)
    (hwsR : SetRep (fun k => bv64 (w2 k)) L.M (worksetOf n st.lab split1 split2))
    (hwin : lo + w ≤ L.M) (hw0 : 0 < w)
    (hz : ∀ j < L.M, (j < lo ∨ lo + w ≤ j) → bv64 (w2 j) = 0)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M) (hC : StructOk bN oN 14 m)
    (hf : FieldsAtB bN oN m (cellsFields L
      { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } lo w))
    (hL : CellList.ListOk (cntOf cv) st.ptn L.level n) {pv : Nat → Lib.Integers.int}
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n)
    (hPo : PospOk (fun i => .Vint (pv i)) st.ptn L.level n) :
    RefineCells.PreAt [.Vptr bN oN] m := by
  have hn := hok.nlt
  have hMl := hok.Mlt
  obtain ⟨ins, hread, hins⟩ := readAll_cellsAt (st := st) hfit hok hm hc hW hB hS
    (hf (92, .Mint32, .Vint (ir st.hint)) (by simp [cellsFields]))
    (hf (96, .Mint32, .Vint (ir st.maxpos)) (by simp [cellsFields])) hP
  obtain ⟨s', _, _, _, hrun⟩ := run_cells (lo := lo) (w := w) (cv := cv) (bv := bv) (wv := wv)
    (bN := bN) (oN := oN) hR hok hm hi hnc hsym h12 h2n hwsR hwin hw0 hz hins hL hPo
  exact ⟨bN, oN, _, _, ins, _, _, rfl, hfit, loadFields_cells hfit hf,
    locate_cells _ _ _ _ _ _ (by omega) (by omega), cells_distinct hok hA, hread, hrun,
    regionsOk_cells hok hm hc hW hB hS hfit hC hP⟩

/-- The call's precondition. -/
theorem pre_cells (hR : RunHex) {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int} {lo w split1 split2 : Nat}
    {m : mem}
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (hsym : GSymm ctx)
    (h12 : split1 < split2) (h2n : split2 < n)
    (hwsR : SetRep (fun k => bv64 (w2 k)) L.M (worksetOf n st.lab split1 split2))
    (hwin : lo + w ≤ L.M) (hw0 : 0 < w)
    (hz : ∀ j < L.M, (j < lo ∨ lo + w ≤ j) → bv64 (w2 j) = 0)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M) (hC : CellsOk m)
    (hf : FieldsAt m (cellsFields L
      { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } lo w))
    (hL : CellList.ListOk (cntOf cv) st.ptn L.level n) {pv : Nat → Lib.Integers.int}
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n)
    (hPo : PospOk (fun i => .Vint (pv i)) st.ptn L.level n) :
    RefineCells.Pre [.Vptr N Ptrofs.zero] m := by
  obtain ⟨b, o, ptrs, locs, ins, res, outs, he, -, h⟩ := pre_cellsAt (oN := Ptrofs.zero) hR (by decide)
    hok.apartN hok hm hi hnc hsym h12 h2n hwsR hwin hw0 hz hc hW hB hS hC.structOk hf.toB hL hP hPo
  simp only [List.cons.injEq, val.Vptr.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, ptrs, locs, ins, res, outs, rfl, h⟩

theorem mapM_byteOf_eq : ∀ {bs : List memval} {xs : List byte},
    bs.mapM Hybrid.Footprint.byteOf = some xs → bs = xs.map memval.Byte
  | [], xs, h => by simp at h; subst h; rfl
  | b :: bs, xs, h => by
    cases hr : bs.mapM Hybrid.Footprint.byteOf with
    | none => cases b <;> simp [List.mapM_cons, Hybrid.Footprint.byteOf, hr] at h
    | some r =>
      cases b <;> simp [List.mapM_cons, Hybrid.Footprint.byteOf, hr] at h
      subst h; simp [mapM_byteOf_eq hr]

/-- A narrow region that reads holds plain bytes. -/
theorem readAll_plain {m : mem} : ∀ {ls : List Hybrid.Footprint.Loc} {ins : List (List byte)},
    Hybrid.Footprint.readAll m ls = some ins → ∀ l ∈ ls, l.wide = false →
      PlainAt m l.b (Ptrofs.unsigned l.ofs) l.len
  | [], _, _, _, hl, _ => absurd hl List.not_mem_nil
  | l0 :: ls, ins, h, l, hl, hw => by
    simp only [Hybrid.Footprint.readAll] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i bs hbs
    split at h
    · rename_i xs rest hx hr
      rcases List.mem_cons.1 hl with rfl | hl
      · simp only [Hybrid.Footprint.readBytes, hw, Bool.false_eq_true, ite_false] at hx
        exact ⟨xs, by rw [hbs, mapM_byteOf_eq hx]⟩
      · exact readAll_plain hr l hl hw
    · cases h

/-- The regions `refine_cells` writes hold plain bytes, given that `active`'s do (struct at
`(bN, oN)`). -/
theorem written_cellsAt {n : Nat} {L : Loc} {st : RefineSt n} {lo w : Nat} {m : mem}
    {ins : List (List byte)} {bN : block} {oN : ptrofs} (hfit : intOfZ (Ptrofs.unsigned oN) + 112 < 2 ^ 64)
    (hM : L.M < 2147483648) (hn : n < 2147483648)
    (hf : FieldsAtB bN oN m (cellsFields L st lo w))
    (hread : Hybrid.Footprint.readAll m (cellsLocsAt (hmLoc bN oN) L n) = some ins)
    (ha : PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M)) :
    NautyVerified.Proofs.RefineCells.WrittenBytes [.Vptr bN oN] m := by
  intro ptrs locs hp hl l hlm hw
  rw [show RefineCells.spec.fields = RefineCells.fields from rfl, loadFields_cells hfit hf] at hp
  cases hp
  rw [locate_cells bN oN L st lo w hM hn] at hl
  cases hl
  have hP := readAll_plain hread
  simp only [cellsLocsAt, List.mem_cons, List.mem_nil_iff, or_false] at hlm
  rcases hlm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ha
    | exact hP _ (by simp [cellsLocsAt]) rfl
    | exact absurd hw Bool.false_ne_true

/-- The regions `refine_cells` writes hold plain bytes, given that `active`'s do. -/
theorem written_cells {n : Nat} {L : Loc} {st : RefineSt n} {lo w : Nat} {m : mem}
    {ins : List (List byte)} (hM : L.M < 2147483648) (hn : n < 2147483648)
    (hf : FieldsAt m (cellsFields L st lo w))
    (hread : Hybrid.Footprint.readAll m (cellsLocs L n) = some ins)
    (ha : PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M)) :
    NautyVerified.Proofs.RefineCells.WrittenBytes [.Vptr N Ptrofs.zero] m :=
  written_cellsAt (by decide) hM hn hf.toB hread ha

variable {xi : ExternalCalls}

theorem eval_field_int {le : temp_env} {m : mem} {fld : ident} {o : Nat} {v : Lib.Integers.int}
    (hl : Exec.lvalOfField ge cellsTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full))
    (ho : o < 2 ^ 63) (hv : Mem.load .Mint32 m N (zOfInt o) = some (.Vint v)) :
    Exec.evalExpr ge empty_env le m (.Efield cellsArg fld tint) = some (.Vint v) := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  rw [Exec.evalExpr, eval_cellsArg]
  simp only [show typeof cellsArg = cellsTy from rfl, hl, Exec.derefLoc, Cfrontend.Ctypes.access_mode,
    Mem.loadv, hu, hv]

/-- `longcode = refine_cells(&nv_cells_arg); hint = nv_cells_arg.hint; maxpos = nv_cells_arg.maxpos;` -/
theorem wp_cellsCall
    (hsat : Satisfies xi ge (.Internal dense.fn.refine_cells) (NautyVerified.Proofs.RefineCells.funSpecB ge))
    (hR : RunHex) (hBd : BoundsHex) {Q : Post} {le : temp_env}
    {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int} {lo w split1 split2 : Nat}
    {m : mem}
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (hsym : GSymm ctx)
    (h12 : split1 < split2) (h2n : split2 < n)
    (hwsR : SetRep (fun k => bv64 (w2 k)) L.M (worksetOf n st.lab split1 split2))
    (hwin : lo + w ≤ L.M) (hw0 : 0 < w)
    (hz : ∀ j < L.M, (j < lo ∨ lo + w ≤ j) → bv64 (w2 j) = 0)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M) (hC : CellsOk m)
    (hf : FieldsAt m (cellsFields L
      { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } lo w))
    (hpa : PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M))
    (hL : CellList.ListOk (cntOf cv) st.ptn L.level n) {pv : Nat → Lib.Integers.int}
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n)
    (hPo : PospOk (fun i => .Vint (pv i)) st.ptn L.level n) (hcap : 2 * n + 2 ≤ L.capB)
    {st0 : RefineSt n} (ht : Tmp le L st0)
    (hQ : ∀ le' m', Done le' m' L ctx (refineNontrivial ctx L.level split1 split2 st) → Plain n L m' →
      CntList L m' (refineNontrivial ctx L.level split1 split2 st) →
      Unch m m' L.writesN → Alloc.KeepA m m' →
      -- frame (work arrays)
      Hybrid.Footprint.AgreesB m (cellsLocs L n) m' → Q.normal E0 empty_env le' m') :
    Wp xi ge dense.fn.refine cellsCall Q empty_env le m := by
  have hpre := pre_cells hR hok hm hi hnc hsym h12 h2n hwsR hwin hw0 hz hc hW hB hS hC hf hL hP hPo
  obtain ⟨ins, hread, -⟩ := readAll_cells (st := st) hok hm hc hW hB hS
    (hf (92, .Mint32, .Vint (ir st.hint)) (by simp [cellsFields]))
    (hf (96, .Mint32, .Vint (ir st.maxpos)) (by simp [cellsFields])) hP
  have hwr := written_cells (by have := hok.Mlt; omega) (by have := hok.nlt; omega) hf hread hpa
  wp_step; wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.refineCells Ptrofs.zero) (targs := [tptr cellsTy])
    (tres := tlong) (cc := cc_default) _ (NautyVerified.Proofs.RefineCells.funSpecB ge) hsat rfl ?_ ?_ ?_ rfl
    ⟨hpre, hwr⟩ ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get dense.id.refine_cells (empty_env : env) = none from rfl,
      find_refineCells, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, lval_cellsArg, typeof]
    rfl
  · simp [Genv.find_funct, funct_refineCells]
  rintro t v m' ⟨rfl, hcert⟩
  obtain ⟨rfl, ⟨aw', hm'⟩, hi', hpl', hcl', lh, lm, hu, hk, hag⟩ :=
    post_cells hR hBd hok hm hi hnc hsym h12 h2n hwsR hwin hw0 hz hc hW hB hS hC hf hcert hL hP hPo hcap
  simp only [set_opttemp, seqPost, Post.after, E0_append]
  wp_step
  simp only [temps_gss]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_field_int field_hint (by decide) lh]
  simp only [seqPost, Post.after, E0_append]
  wp_step; wp_step
  apply wp_set_eval
  rw [eval_field_int field_maxpos (by decide) lm]
  refine hQ _ m' ⟨aw', hm', ?_, hi'⟩ hpl' hcl' hu hk hag
  refine ht.update (fun x hx => ?_) (by
      rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss])
    (by rw [temps_gso _ _ (by decide), temps_gss]) (temps_gss _ _ _)
  simp only [args, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [temps_gso]

/-- `refine_cells` writes nothing of `workset`. -/
theorem cellsLocs_notS {n : Nat} {L : Loc} (hok : Ok n L) (z : Z) :
    ¬ Hybrid.Footprint.InWritten (cellsLocs L n) L.bS z := by
  have D := hok.distinct
  have d := hok.wd
  rintro ⟨l, hl, hw, hb, -⟩
  simp only [cellsLocs, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only at hw hb
  all_goals first
    | exact absurd hw Bool.false_ne_true
    | exact d.bl_bS hb | exact d.bp_bS hb | exact d.bn_bS hb | exact d.bc_bS hb
    | exact d.ba_bS hb | exact d.bS_bB hb.symm | exact d.bW_bS hb
    | exact pw_ne D 8 19 (by decide) (by simp [Loc.blocks]) hb.symm

/-- `for (i = 0; i < m; ++i) active[i] = active[i];` and then the call of `refine_cells`. -/
theorem wp_activeCall
    (hsat : Satisfies xi ge (.Internal dense.fn.refine_cells) (NautyVerified.Proofs.RefineCells.funSpecB ge))
    (hR : RunHex) (hBd : BoundsHex) {Q : Post} {le : temp_env}
    {n : Nat} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw w2 : Nat → Lib.Integers.int64} {cv bv wv : Nat → Lib.Integers.int} {lo w split1 split2 : Nat}
    {m : mem}
    (hok : Ok n L) (hm : Mem m L ctx st aw) (hi : StInv n L st) (hnc : st.numcells < n)
    (hsym : GSymm ctx)
    (h12 : split1 < split2) (h2n : split2 < n)
    (hwsR : SetRep (fun k => bv64 (w2 k)) L.M (worksetOf n st.lab split1 split2))
    (hwin : lo + w ≤ L.M) (hw0 : 0 < w)
    (hz : ∀ j < L.M, (j < lo ∨ lo + w ≤ j) → bv64 (w2 j) = 0)
    (hc : ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (cv i)) n)
    (hW : ArrayAt m .Mint32 L.bW 0 (fun i => .Vint (wv i)) n)
    (hB : ArrayAt m .Mint32 L.bB 0 (fun i => .Vint (bv i)) (n + 2))
    (hS : ArrayAt m .Mint64 L.bS 0 (longs w2) L.M) (hC : CellsOk m)
    (hf : FieldsAt m (cellsFields L
      { st with longcode := Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1) } lo w))
    (hL : CellList.ListOk (cntOf cv) st.ptn L.level n) {pv : Nat → Lib.Integers.int}
    (hP : ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun i => .Vint (pv i)) n)
    (hPo : PospOk (fun i => .Vint (pv i)) st.ptn L.level n) (hcap : 2 * n + 2 ≤ L.capB)
    {st0 : RefineSt n} (ht : Tmp le L st0) (hwk : WorkT L m)
    (hQ : ∀ le' m', Done le' m' L ctx (refineNontrivial ctx L.level split1 split2 st) → Plain n L m' →
      CntList L m' (refineNontrivial ctx L.level split1 split2 st) →
      Unch m m' L.writesN → Alloc.KeepA m m' → WorkT L m' → Q.normal E0 empty_env le' m') :
    Wp xi ge dense.fn.refine (.Ssequence activeLoop cellsCall) Q empty_env le m := by
  have D := hok.distinct
  have aN : N ≠ L.ba := (pw_ne D 5 19 (by decide) (by simp [Loc.blocks])).symm
  have aW : L.bW ≠ L.ba := (pw_ne D 5 7 (by decide) (by simp [Loc.blocks])).symm
  have aS : L.bS ≠ L.ba := (pw_ne D 5 8 (by decide) (by simp [Loc.blocks])).symm
  have aB : L.bB ≠ L.ba := (pw_ne D 5 9 (by decide) (by simp [Loc.blocks])).symm
  wp_step
  refine wp_activeLoop hm.act (by have := hok.Mlt; omega) ht.active ht.m ?_
  intro le5 m5 ho5 ha5 hpa5 hu5 hk5
  simp only [seqPost, Post.after, E0_append]
  obtain ⟨cv0, hcv0⟩ := hm.cnt
  have hm5 : Mem m5 L ctx st aw :=
    hm.frame hok (hu5.mono fun z hz => .inr (.inr (.inr (.inr (.inl hz)))))
      (Keep.unch hu5 aW) (Keep.unch hu5 aS) (Keep.unch hu5 aB)
      (hm.lab.unch hu5 (pw_ne D 1 5 (by decide) (by simp [Loc.blocks])))
      (hm.ptn.unch hu5 (pw_ne D 2 5 (by decide) (by simp [Loc.blocks])))
      (hm.nc.unch hu5 (pw_ne D 3 5 (by decide) (by simp [Loc.blocks]))) ha5 hm.actRep
      ⟨cv0, hcv0.unch hu5 (pw_ne D 4 5 (by decide) (by simp [Loc.blocks]))⟩
  refine wp_cellsCall hsat hR hBd hok hm5 hi hnc hsym h12 h2n hwsR hwin hw0 hz
    (hc.unch hu5 (pw_ne D 4 5 (by decide) (by simp [Loc.blocks]))) (hW.unch hu5 aW) (hB.unch hu5 aB)
    (hS.unch hu5 aS) (hC.unch hu5 aN) (fun x hx => by rw [hu5.load _ _ _ aN]; exact hf x hx) hpa5 hL
    (hP.unch hu5 aB) hPo hcap (ht.away [dense.id.i] (by decide) fun z hz => ho5 z (by simpa using hz)) ?_
  intro le' m' hD hpl hcl hu hk hag
  refine hQ le' m' hD hpl hcl ((hu5.mono fun z hz => .inl (.inr (.inr (.inr (.inr (.inl hz)))))).trans hu)
    (hk5.trans hk) ?_
  -- frame (work arrays)
  have hw5 := hwk.unch hu5 aW aS aB
  exact ⟨hw5.1.agreesB' hag, hw5.2.1.agrees_out hag.1 (cellsLocs_notS hok), hw5.2.2.agreesB' hag⟩

open NautyVerified.Proofs.Alloc (malloced_array)

/-- `refine`'s pass for a nontrivial splitting cell is HexGraphIso's `refineNontrivial`,
given `refine_cells`'s specification and the model's two facts. -/
theorem wp_nontrivial_of
    (hsat : Satisfies xi ge (.Internal dense.fn.refine_cells) (NautyVerified.Proofs.RefineCells.funSpecB ge))
    (hR : RunHex) (hBd : BoundsHex) : NontrivialPass xi := by
  intro n Q le m L ctx st aw split1 split2 hok hcS hm hpl ht hi hnc hsym hs1 hs2 h12 hse h2n hx hwk hQ
  have d := hok.wd
  have D := hok.distinct
  have hn := hok.nlt
  have hnM := hok.nM
  have hMl := hok.Mlt
  have hM1 := hok.M1
  have hso := hi.ok
  have hlabs : ∀ i < n, st.lab[i]! < n := fun i hi' => hso.labOk i (by rw [hso.labSize]; exact hi')
  have nSN : L.bS ≠ N := pw_ne D 8 19 (by decide) (by simp [Loc.blocks])
  -- EMPTYSET(workset, m)
  obtain ⟨v0, hv0⟩ := malloced_array (hm.dS.mal (by omega)) .Mint64 8 rfl rfl L.M
    (Nat.mul_le_mul_left 8 hcS)
  have hwsp := hm.dS.ptr (by omega)
  simp only [nontrivial]
  wp_step
  refine NautyVerified.Proofs.Set.wp_emptySetG (g := dense.id.«naugraph:workset») (mv := dense.id.m) (es := dense.id.es_)
    (tmp := idOf 716) (by decide) rfl find_naugraphWorkset hwsp (Ne.symm d.bS_g2) hv0 hM1 (by omega)
    ht.m ?_
  intro le1 m1 hw1 hu1 hO1 hk1 _ g1
  have hm1 : Mem m1 L ctx st aw := by
    obtain ⟨cv, hcv⟩ := hm.cnt
    exact hm.frame hok (hu1.mono fun z hz => .inr (.inr (.inr (.inr (.inr (.inr (.inl hz)))))))
      (Keep.unch hu1 d.bW_bS) hk1 (Keep.unch hu1 (Ne.symm d.bS_bB)) (hm.lab.unch hu1 d.bl_bS)
      (hm.ptn.unch hu1 d.bp_bS) (hm.nc.unch hu1 d.bn_bS) (hm.act.unch hu1 d.ba_bS) hm.actRep
      ⟨cv, hcv.unch hu1 d.bc_bS⟩
  have ht1 : Tmp le1 L st := ht.away [dense.id.es_, idOf 716] (by decide) fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    exact g1 z hz.1 hz.2
  have hwsp1 : Mem.load .Mint64 m1 Block.naugraphWorkset (zOfInt 0) =
      some (.Vptr L.bS Ptrofs.zero) := by rw [hu1.load _ _ _ (Ne.symm d.bS_g2)]; exact hwsp
  wp_step
  refine wp_fillWS (lab := st.lab) hok (by rw [g1 _ (by decide) (by decide)]; exact hs1)
    (by rw [g1 _ (by decide) (by decide)]; exact hs2) ht1.lab hm1.lab hlabs (by omega) h2n hw1
    (NautyVerified.Proofs.Set.setRep_zero hnM) hwsp1 hm1.bit ?_
  intro le2 m2 w2 hw2 hr2 hu2 hk2 g2 hO2
  have hm2 : Mem m2 L ctx st aw := by
    obtain ⟨cv, hcv⟩ := hm1.cnt
    exact hm1.frame hok (hu2.mono fun z hz => .inr (.inr (.inr (.inr (.inr (.inr (.inl hz)))))))
      (Keep.unch hu2 d.bW_bS) (hk2 L.bS) (Keep.unch hu2 (Ne.symm d.bS_bB)) (hm1.lab.unch hu2 d.bl_bS)
      (hm1.ptn.unch hu2 d.bp_bS) (hm1.nc.unch hu2 d.bn_bS) (hm1.act.unch hu2 d.ba_bS) hm1.actRep
      ⟨cv, hcv.unch hu2 d.bc_bS⟩
  have ht2 : Tmp le2 L st := ht1.temps fun x hx => g2 x (by
    rcases hx with hx | rfl | rfl | rfl
    · intro h; subst h; revert hx; decide
    all_goals decide)
  have hwsp2 : Mem.load .Mint64 m2 Block.naugraphWorkset (zOfInt 0) =
      some (.Vptr L.bS Ptrofs.zero) := by rw [hu2.load _ _ _ (Ne.symm d.bS_g2)]; exact hwsp1
  have hu12 : Unch m m2 (· = L.bS) := hu1.trans hu2
  have hpl2 := hpl.unch hu12 d.bc_bS d.bW_bS (Ne.symm d.bS_bB) (Ne.symm nSN)
  have hBp : Mem.load .Mint64 m2 Block.naugraphBucket (zOfInt 0) = some (.Vptr L.bB Ptrofs.zero) :=
    hm2.dB.ptr (by have := hok.capB; omega)
  have hWp : Mem.load .Mint64 m2 Block.naugraphWorkperm (zOfInt 0) = some (.Vptr L.bW Ptrofs.zero) :=
    hm2.dW.ptr (by have := hok.capW; omega)
  -- the splitter's word window
  dsimp only
  refine wp_windowThen hwsp2 hw2 (by omega) ht2.m
    (worksetOf_words_ne (Nat.le_of_lt h12) (hlabs split1 (by omega)) hr2) ?_
  intro lo w hwin hw0 hz le2' hlo hwn gw
  have ht2' : Tmp le2' L st := ht2.temps fun x hx => gw x (by
    rcases hx with hx | rfl | rfl | rfl
    · intro h; subst h; revert hx; decide
    all_goals decide) (by
    rcases hx with hx | rfl | rfl | rfl
    · intro h; subst h; revert hx; decide
    all_goals decide)
  have gs : ∀ z, z ≠ dense.id.i → z ≠ dense.id.es_ → z ≠ idOf 716 → z ≠ dense.id.wlo →
      z ≠ dense.id.wn → PTree.get z le2' = PTree.get z le := fun z h1 h2 h3 h4 h5 => by
    rw [gw z h4 h5, g2 z h1, g1 z h2 h3]
  -- MASH(longcode, split2 - split1 + 1)
  wp_step; wp_step; wp_step
  refine wp_mash ht2'.longcode hi.code (i := split2 - split1 + 1) ?_ rfl (by omega) ?_
  · simp only [Exec.evalExpr, typeof, cop]
    rw [gs _ (by decide) (by decide) (by decide) (by decide) (by decide),
      gs _ (by decide) (by decide) (by decide) (by decide) (by decide), hs1, hs2]
    simp only [cop, ir_sub, ir_add]
    congr 3; omega
  have ht3 := ht2'.setCode (Hex.GraphIso.Nauty.mash st.longcode (split2 - split1 + 1))
  simp only [seqPost, Post.after, E0_append]
  obtain ⟨⟨cv, hcv⟩, ⟨wv, hwv⟩, ⟨bv, hbv⟩, hC2, ⟨pv, hpv⟩⟩ := hpl2
  obtain ⟨hx, ⟨pv0, hpv0, hpo0⟩, hcap⟩ := hx
  have hPo : PospOk (fun i => .Vint (pv i)) st.ptn L.level n := by
    have hpv2 := hpv0.unch hu12 (Ne.symm d.bS_bB)
    intro c hc hs
    show ∃ e : Nat, val.Vint (pv c) = _ ∧ _
    rw [show val.Vint (pv c) = pv0 c from
      Option.some.inj ((hpv.load c hc).symm.trans (hpv2.load c hc))]
    exact hpo0 c hc hs
  have hL : CellList.ListOk (cntOf cv) st.ptn L.level n := by
    obtain ⟨v, hv, -, hl⟩ := hx
    have hv2 := hv.unch hu12 d.bc_bS
    exact hl.congr (fun j _ hj => by
      rw [show v j = .Vint (cv j) from
        Option.some.inj ((hv2.load j hj).symm.trans (hcv.load j hj)), dec_vint]) fun _ _ _ => rfl
  refine wp_cellsArgs ht3 (by rw [temps_gso _ _ (by decide)]; exact hlo)
    (by rw [temps_gso _ _ (by decide)]; exact hwn) hwsp2 hBp hWp hC2 ?_
  intro m4 hf4 hc4 hu4 hk4
  refine wp_activeCall hsat hR hBd hok (hm2.unchN hok hu4) hi hnc hsym h12 h2n hr2 hwin hw0 hz
    (hcv.unch hu4 (pw_ne D 4 19 (by decide) (by simp [Loc.blocks])))
    (hwv.unch hu4 (pw_ne D 7 19 (by decide) (by simp [Loc.blocks])))
    (hbv.unch hu4 (pw_ne D 9 19 (by decide) (by simp [Loc.blocks])))
    (hw2.unch hu4 nSN) hc4 hf4 hL (hpv.unch hu4 (pw_ne D 9 19 (by decide) (by simp [Loc.blocks]))) hPo hcap
    ht3 ?_ ?_
  · -- frame (work arrays): `EMPTYSET` and the fill store `long`s into `workset`'s first `M` words
    have h0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := rfl
    rw [h0] at hO1
    have hO : Outside m m2 L.bS (8 * ((0 : Nat) : Int)) (8 * (((0 : Nat) + L.M : Nat) : Int)) := by
      have := hO1.trans (by simpa using hO2)
      simpa using this
    have hS2 : Alloc.LongsOk m2 L.capS L.bS :=
      hwk.2.1.after 0 L.M (w := longs w2) (by simpa using hw2) (fun i _ => ⟨w2 i, rfl⟩) hO
    exact ⟨(hwk.1.unch hu12 d.bW_bS).unch hu4 (pw_ne D 7 19 (by decide) (by simp [Loc.blocks])),
      hS2.unch hu4 nSN,
      (hwk.2.2.unch hu12 (Ne.symm d.bS_bB)).unch hu4 (pw_ne D 9 19 (by decide) (by simp [Loc.blocks]))⟩
  · intro le' m' hD hpl' hcl' hu' hk' hw'
    refine hQ le' m' hD hpl' hcl' ?_ (((((Alloc.KeepA.of_keep hu1 hk1).trans hk2).trans hk4).trans hk'))
      hw'
    exact ((hu12.mono fun z hz => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hz)))))))).trans
      (hu4.mono fun _ h => .inr h)).trans hu'

end NautyVerified.Proofs.Refine
