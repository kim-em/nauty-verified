import NautyVerified.Proofs.Sparse.Refine.TailStores
import NautyVerified.Proofs.Sparse.Refine.ActiveSg
import NautyVerified.Proofs.Sparse.Refine.SgBytes
import NautyVerified.Proofs.Sparse.Refine.DistPass
import NautyVerified.Proofs.Refine.CellsCall
import NautyVerified.Proofs.Sparse.RefineSg.FunSpec
import NautyVerified.Proofs.Sparse.RefineSg.Corr

/-!
# `refine_sg`'s call of `refine_sg_pure`: the footprint premises

As `Refine.CellsCall` does for `refine_cells`, from `refine_sg`'s state at the call:
the fields `refine_sg_pure` loads (`loadFields_sg`), its thirteen regions
(`locate_sg`), their bytes (`readAll_sg`), the model's run on them (`run_sg`, by
`RunHex`) and the regions' alignment and permissions (`regionsOk_sg`).

The `e` region is generic (`eb`, `eofs`, `el` entries `ev`): the graph's `e` array,
or a one-`int` dummy when the graph has no edge, since an empty region does not read.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Refine (unsigned_off padd0 signed_lr')
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Spec.SortC (iterF)

attribute [local instance] NautyEnv.sparse

set_option linter.unusedSimpArgs false

local notation "N" => Block.nvSgArg

/-- The `e` region `refine_sg_pure` reads: block, offset and length in `int`s. -/
structure ELoc where
  b : block
  ofs : ptrofs
  len : Nat

/-- The struct's fields at the call, in offset order. -/
def callFields {n : Nat} (L : Loc) (t : RefineSt n) (S : Scr) (E : ELoc) (d : Bool) :
    List (Nat × memory_chunk × val) :=
  [(0, .Mint64, .Vptr L.bl L.lofs), (8, .Mint64, .Vptr L.bp L.pofs),
   (16, .Mint64, .Vptr L.ba L.aofs), (24, .Mint64, .Vptr L.bv L.vo),
   (32, .Mint64, .Vptr L.bd L.dofs), (40, .Mint64, .Vptr E.b E.ofs),
   (48, .Mint64, .Vptr L.b1 Ptrofs.zero), (56, .Mint64, .Vptr L.b2 Ptrofs.zero),
   (64, .Mint64, .Vptr L.b3 Ptrofs.zero), (72, .Mint64, .Vptr L.b4 Ptrofs.zero),
   (80, .Mint64, .Vptr L.mb1 Ptrofs.zero), (88, .Mint64, .Vptr L.mb2 Ptrofs.zero),
   (96, .Mint64, .Vlong (lr L.mc1)), (104, .Mint64, .Vlong (lr L.mc2)),
   (112, .Mint64, .Vlong (lr E.len)), (120, .Mint64, .Vlong (lr t.longcode)),
   (128, .Mint32, .Vint (ir L.level)), (132, .Mint32, .Vint (ir n)), (136, .Mint32, .Vint (ir L.M)),
   (140, .Mint32, .Vint (ir t.queue.size)), (144, .Mint32, .Vint (ir (if d then 0 else 1))),
   (148, .Mint32, .Vint (ir t.numcells)), (152, .Mint32, .Vint (ir S.st1)),
   (156, .Mint32, .Vint (ir S.st2))]

/-- The values `refine_sg_pure` loads from the struct. -/
def sgPtrs {n : Nat} (L : Loc) (t : RefineSt n) (E : ELoc) (d : Bool) : List val :=
  [.Vptr L.bl L.lofs, .Vptr L.bp L.pofs, .Vptr L.ba L.aofs, .Vptr L.bv L.vo, .Vptr L.bd L.dofs,
   .Vptr E.b E.ofs, .Vptr L.b1 Ptrofs.zero, .Vptr L.b2 Ptrofs.zero, .Vptr L.b3 Ptrofs.zero,
   .Vptr L.b4 Ptrofs.zero, .Vptr L.mb1 Ptrofs.zero, .Vptr L.mb2 Ptrofs.zero,
   .Vlong (lr L.mc1), .Vlong (lr L.mc2), .Vlong (lr E.len), .Vlong (lr t.longcode),
   .Vint (ir L.level), .Vint (ir n), .Vint (ir L.M), .Vint (ir t.queue.size),
   .Vint (ir (if d then 0 else 1))]

theorem loadFields_sg {n : Nat} {m : mem} {L : Loc} {t : RefineSt n} {S : Scr} {E : ELoc} {d : Bool}
    (hf : SgFieldsAt m (callFields L t S E d)) :
    Hybrid.Footprint.loadFields m [.Vptr N Ptrofs.zero] Sparse.RefineSg.spec.fields =
      some (sgPtrs L t E d) := by
  have g : ∀ o c v, (o, c, v) ∈ callFields L t S E d → o < 2 ^ 64 →
      Mem.loadv c m (.Vptr N (Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat o)))) =
        some v := fun o c v h ho => by
    simp only [Mem.loadv, unsigned_off ho]; exact hf _ h
  simp only [Sparse.RefineSg.spec, Sparse.RefineSg.fields, Hybrid.Footprint.loadFields,
    List.getElem?_cons_zero]
  rw [g _ _ _ (by simp [callFields]; rfl) (by decide), g _ _ _ (by simp [callFields]; rfl) (by decide),
    g _ _ _ (by simp [callFields]; rfl) (by decide), g _ _ _ (by simp [callFields]; rfl) (by decide),
    g _ _ _ (by simp [callFields]; rfl) (by decide), g _ _ _ (by simp [callFields]; rfl) (by decide),
    g _ _ _ (by simp [callFields]; rfl) (by decide), g _ _ _ (by simp [callFields]; rfl) (by decide),
    g _ _ _ (by simp [callFields]; rfl) (by decide), g _ _ _ (by simp [callFields]; rfl) (by decide),
    g _ _ _ (by simp [callFields]; rfl) (by decide), g _ _ _ (by simp [callFields]; rfl) (by decide),
    g _ _ _ (by simp [callFields]; rfl) (by decide), g _ _ _ (by simp [callFields]; rfl) (by decide),
    g _ _ _ (by simp [callFields]; rfl) (by decide), g _ _ _ (by simp [callFields]; rfl) (by decide),
    g _ _ _ (by simp [callFields]; rfl) (by decide), g _ _ _ (by simp [callFields]; rfl) (by decide),
    g _ _ _ (by simp [callFields]; rfl) (by decide), g _ _ _ (by simp [callFields]; rfl) (by decide),
    g _ _ _ (by simp [callFields]; rfl) (by decide)]
  rfl

/-- `nv_sg_arg`'s tail, as `locate` computes its offset. -/
abbrev ofs148 : ptrofs := Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat 148))

/-- `refine_sg_pure`'s regions in `refine_sg`'s memory. -/
def sgLocs (n : Nat) (L : Loc) (E : ELoc) : List Hybrid.Footprint.Loc :=
  [⟨L.bl, L.lofs, 4 * n, true, false⟩, ⟨L.bp, L.pofs, 4 * n, true, false⟩,
   ⟨L.ba, L.aofs, 8 * L.M, true, true⟩, ⟨L.bv, L.vo, 8 * n, false, true⟩,
   ⟨L.bd, L.dofs, 4 * n, false, false⟩, ⟨E.b, E.ofs, 4 * E.len, false, false⟩,
   ⟨L.b1, Ptrofs.zero, 4 * n, true, false⟩, ⟨L.b2, Ptrofs.zero, 4 * n, true, false⟩,
   ⟨L.b3, Ptrofs.zero, 4 * n, true, false⟩, ⟨L.b4, Ptrofs.zero, 4 * n, true, false⟩,
   ⟨L.mb1, Ptrofs.zero, 2 * L.mc1, true, false⟩, ⟨L.mb2, Ptrofs.zero, 2 * L.mc2, true, false⟩,
   ⟨N, ofs148, 12 + 4 * 80 + 8 * 64, true, false⟩]

theorem signed_lr_nat {a : Nat} (h : a < 2 ^ 63) : intOfZ (Lib.Integers.Int64.signed (lr a)) = a :=
  signed_lr' (by omega) (by omega)

theorem locate_sg {n : Nat} (L : Loc) (t : RefineSt n) (E : ELoc) (d : Bool)
    (hM : L.M < 2147483648) (hn : n < 2147483648) (h1 : L.mc1 < 2 ^ 63) (h2 : L.mc2 < 2 ^ 63)
    (he : E.len < 2 ^ 63) :
    Hybrid.Footprint.locate (([.Vptr N Ptrofs.zero] : List val) ++ sgPtrs L t E d)
      (Sparse.RefineSg.spec.regions ((([.Vptr N Ptrofs.zero] : List val) ++ sgPtrs L t E d).map
        Hybrid.Footprint.view)) = some (sgLocs n L E) := by
  simp only [Sparse.RefineSg.spec, Sparse.RefineSg.regions, Sparse.RefineSg.len, sgPtrs,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, Hybrid.Footprint.view,
    List.getElem?_cons_succ, List.getElem?_cons_zero, NautyVerified.Proofs.Refine.signed_ir hM,
    NautyVerified.Proofs.Refine.signed_ir hn, signed_lr_nat h1, signed_lr_nat h2, signed_lr_nat he,
    Int.toNat_natCast]
  simp only [Hybrid.Footprint.locate, List.getElem?_cons_succ, List.getElem?_cons_zero, padd0,
    Option.map_some, sgLocs]

open NautyVerified.Proofs.Refine (readAll_cons readBytes_toMem readAll_cons32 readAll_cons64)
open NautyVerified.RefineCells.CB (toMem toMem_append toMem_map_byteNat bytes_of_load32 loadbytes_join
  zofNat byteNat_lt leBytes_lt)

/-- A `short` array region. -/
theorem readAll_cons16 {m : mem} {l : Hybrid.Footprint.Loc} {ls : List Hybrid.Footprint.Loc}
    {rest : List (List byte)} {f : Nat → Int} {k : Nat} (hl : l.len = 2 * k)
    (hw : l.wide = false)
    (h : ArrayAt m .Mint16signed l.b (intOfZ (Ptrofs.unsigned l.ofs)) (Sparse.markVals f) k)
    (hf : ∀ i < k, 0 ≤ f i ∧ f i < 32768)
    (hk : 0 < k) (hrest : Hybrid.Footprint.readAll m ls = some rest) :
    ∃ xs, Hybrid.Footprint.readAll m (l :: ls) = some (xs :: rest) ∧
      xs.map RefineCells.byteNat = Sparse.RefineSg.arr 2 f k := by
  have hb := Sparse.RefineSg.SB.bytes_of_array16 h hf
  rw [zOfInt_intOfZ] at hb
  obtain ⟨xs, hr, hx⟩ := readBytes_toMem _ (Sparse.RefineSg.SB.arr_lt 2 f k)
  refine ⟨xs, readAll_cons (by omega) (fun h' => by rw [hw] at h'; cases h') ?_
    (by rw [hw]; exact hr) hrest, hx⟩
  rw [hl, zofNat]; exact hb

/-- The struct's tail: `numcells`, the two stamps, the plain bytes of `stk` and `bm`'s zeros. -/
theorem tail_bytes {m : mem} {a b c : Lib.Integers.int}
    (ha : Mem.load .Mint32 m N (zOfInt 148) = some (.Vint a))
    (hb : Mem.load .Mint32 m N (zOfInt 152) = some (.Vint b))
    (hc : Mem.load .Mint32 m N (zOfInt 156) = some (.Vint c)) (hsg : SgArgOk m) :
    ∃ stk : List Nat, (∀ x ∈ stk, x < 256) ∧ stk.length = 320 ∧
      Mem.loadbytes m N (zOfInt 148) (zOfInt (12 + 4 * 80 + 8 * 64 : Nat)) =
        some (toMem (RefineCells.leBytes 4 (bv32 a).toNat ++ RefineCells.leBytes 4 (bv32 b).toNat ++
          RefineCells.leBytes 4 (bv32 c).toNat ++ stk ++ List.replicate 512 0)) := by
  obtain ⟨ys, hys⟩ := loadbytes_of_load8 (m := m) (b := N) 320 160 fun j hj =>
    hsg.2.1 (160 + j) (by omega) (by omega) |>.imp fun x hx => by
      rw [show ((160 + j : Nat) : Int) = 160 + (j : Int) by omega] at hx; exact hx
  obtain ⟨zs, hzs, hz0⟩ := loadbytes_of_load8z (m := m) (b := N) 512 480 fun j hj => by
    have := hsg.2.2.2 (480 + j) (by omega) (by omega)
    rw [show ((480 + j : Nat) : Int) = 480 + (j : Int) by omega] at this; exact this
  have hysl : ys.length = 320 := by
    have := Mem.loadbytes_length _ _ _ _ _ hys
    rw [List.length_map] at this
    rw [this]; rfl
  have h1 := bytes_of_load32 ha
  have h2 := bytes_of_load32 hb
  have h3 := bytes_of_load32 hc
  have e4 : size_chunk .Mint32 = zOfInt (4 : Nat) := rfl
  rw [e4] at h1 h2 h3
  have j1 := loadbytes_join (o := 148) h1 (by exact h2)
  have j2 := loadbytes_join (o := 148) j1 (by exact h3)
  have j3 := loadbytes_join (o := 148) j2 (l := 320) (L2 := ys.map memval.Byte)
    (by rw [zofNat] at hys; exact hys)
  have j4 := loadbytes_join (o := 148) j3 (l := 512) (L2 := zs.map memval.Byte)
    (by rw [zofNat] at hzs; exact hzs)
  refine ⟨ys.map RefineCells.byteNat, fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact byteNat_lt y, by rw [List.length_map, hysl], ?_⟩
  rw [← hz0, toMem_append, toMem_append, toMem_append, toMem_append, toMem_map_byteNat, toMem_map_byteNat]
  exact j4

/-- The struct tail's bytes: `numcells`, the two stamps, then `stk`, then `bm`'s zeros. -/
def tailB {n : Nat} (t : RefineSt n) (S : Scr) (stk : List Nat) : List Nat :=
  RefineCells.leBytes 4 (bv32 (ir t.numcells)).toNat ++ RefineCells.leBytes 4 (bv32 (ir S.st1)).toNat ++
    RefineCells.leBytes 4 (bv32 (ir S.st2)).toNat ++ stk ++ List.replicate 512 0

/-- Beyond `stk`, the tail is `bm`'s zeros. -/
theorem tailB_drop {n : Nat} (t : RefineSt n) (S : Scr) {stk : List Nat} (hl : stk.length = 320) :
    (tailB t S stk).drop 332 = List.replicate 512 0 := by
  unfold tailB
  rw [List.drop_left']
  simp [RefineCells.leBytes, hl]

/-- The bytes `refine_sg_pure` reads, decoded. -/
def sgIns {n : Nat} (L : Loc) (G : Hex.SparseGraph n) (t : RefineSt n) (S : Scr) (E : ELoc)
    (ev cv av kv : Nat → Lib.Integers.int) (stk : List Nat) : List (List Nat) :=
  [RefineCells.ints (fun i => (bv32 (ir (t.lab[i]! : Int))).toInt) n,
   RefineCells.ints (fun i => (bv32 (ir (t.ptn[i]! : Int))).toInt) n,
   RefineCells.words (fun i => bv64 (S.aw i)) L.M,
   RefineCells.words (fun i => bv64 (lr ((Graph.ofGraph G).offsets[i]! : Int))) n,
   RefineCells.ints (fun i => (bv32 (ir ((Graph.ofGraph G).degree i : Int))).toInt) n,
   RefineCells.ints (fun j => (bv32 (ev j)).toInt) E.len,
   RefineCells.ints (fun i => (bv32 (cv i)).toInt) n,
   RefineCells.ints (fun i => (bv32 (av i)).toInt) n,
   RefineCells.ints (fun i => (bv32 (ir (S.w3[i]! : Int))).toInt) n,
   RefineCells.ints (fun i => (bv32 (kv i)).toInt) n,
   Sparse.RefineSg.arr 2 S.mk1 L.mc1, Sparse.RefineSg.arr 2 S.mk2 L.mc2, tailB t S stk]

theorem marks_small {m : mem} {cap : Nat} {b : block} {st : Nat} {mk : Nat → Int}
    (h : Sparse.MarksAt m cap b st mk) : ∀ i < cap, 0 ≤ mk i ∧ mk i < 32768 :=
  fun i hi => ⟨(h.bounds i hi).1, by have := (h.bounds i hi).2; have := h.val32; omega⟩

theorem marks2_small {m : mem} {cap : Nat} {b : block} {st : Nat} {mk : Nat → Int}
    (h : Marks2.MarksAt m cap b st mk) : ∀ i < cap, 0 ≤ mk i ∧ mk i < 32768 :=
  fun i hi => ⟨(h.bounds i hi).1, by have := (h.bounds i hi).2; have := h.val32; omega⟩

theorem readAll_sg {n : Nat} {m : mem} {L : Loc} {G : Hex.SparseGraph n} {t : RefineSt n}
    {S : Scr} {E : ELoc} {d : Bool} {ev cv av kv : Nat → Lib.Integers.int}
    (hok : Ok n L) (hm : Mem m L G t S) (hf : SgFieldsAt m (callFields L t S E d))
    (hsg : SgArgOk m)
    (he : ArrayAt m .Mint32 E.b (intOfZ (Ptrofs.unsigned E.ofs)) (fun j => .Vint (ev j)) E.len)
    (he0 : 0 < E.len)
    (hcv : ArrayAt m .Mint32 L.b1 0 (fun i => .Vint (cv i)) n)
    (hav : ArrayAt m .Mint32 L.b2 0 (fun i => .Vint (av i)) n)
    (hkv : ArrayAt m .Mint32 L.b4 0 (fun i => .Vint (kv i)) n) :
    ∃ stk ins, Hybrid.Footprint.readAll m (sgLocs n L E) = some ins ∧
      ins.map (·.map RefineCells.byteNat) = sgIns L G t S E ev cv av kv stk ∧ stk.length = 320 := by
  have hn0 := hok.n0
  have hM1 := hok.M1
  have z : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := by simp
  rw [← z] at hcv hav hkv
  have hk1 := hm.k1
  have hk2 := hm.k2
  have a1 := hk1.arr
  have a2 := hk2.arr
  rw [← z] at a1 a2
  obtain ⟨stk, hstk, hstkl, htb⟩ := tail_bytes (hf (148, .Mint32, _) (by simp [callFields]; rfl))
    (hf (152, .Mint32, _) (by simp [callFields]; rfl)) (hf (156, .Mint32, _) (by simp [callFields]; rfl)) hsg
  obtain ⟨x12, r12, e12⟩ := readBytes_toMem (RefineCells.leBytes 4 (bv32 (ir t.numcells)).toNat ++
      RefineCells.leBytes 4 (bv32 (ir S.st1)).toNat ++ RefineCells.leBytes 4 (bv32 (ir S.st2)).toNat ++
      stk ++ List.replicate 512 0) (fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact leBytes_lt _ _ x hx
    · exact leBytes_lt _ _ x hx
    · exact leBytes_lt _ _ x hx
    · exact hstk x hx
    · rw [List.eq_of_mem_replicate hx]; decide)
  have R12 : Hybrid.Footprint.readAll m [⟨N, ofs148, 12 + 4 * 80 + 8 * 64, true, false⟩] = some [x12] :=
    readAll_cons (by decide) (fun h' => by cases h')
      (by rw [unsigned_off (by decide), zofNat]; exact htb) r12 rfl
  obtain ⟨x11, R11, e11⟩ := readAll_cons16 (l := ⟨L.mb2, Ptrofs.zero, 2 * L.mc2, true, false⟩) rfl rfl
    a2 (marks2_small hk2) (by have := hok.mc2; omega) R12
  obtain ⟨x10, R10, e10⟩ := readAll_cons16 (l := ⟨L.mb1, Ptrofs.zero, 2 * L.mc1, true, false⟩) rfl rfl
    a1 (marks_small hk1) (by have := hok.mc1; omega) R11
  obtain ⟨x9, R9, e9⟩ := readAll_cons32 (l := ⟨L.b4, Ptrofs.zero, 4 * n, true, false⟩) rfl rfl
    hkv hn0 R10
  have hw3 := hm.w3
  rw [← z] at hw3
  obtain ⟨x8, R8, e8⟩ := readAll_cons32 (l := ⟨L.b3, Ptrofs.zero, 4 * n, true, false⟩) rfl rfl
    hw3 hn0 R9
  obtain ⟨x7, R7, e7⟩ := readAll_cons32 (l := ⟨L.b2, Ptrofs.zero, 4 * n, true, false⟩) rfl rfl
    hav hn0 R8
  obtain ⟨x6, R6, e6⟩ := readAll_cons32 (l := ⟨L.b1, Ptrofs.zero, 4 * n, true, false⟩) rfl rfl
    hcv hn0 R7
  obtain ⟨x5, R5, e5⟩ := readAll_cons32 (l := ⟨E.b, E.ofs, 4 * E.len, false, false⟩) rfl rfl
    he he0 R6
  obtain ⟨x4, R4, e4⟩ := readAll_cons32 (l := ⟨L.bd, L.dofs, 4 * n, false, false⟩) rfl rfl
    hm.graph.darr hn0 R5
  obtain ⟨x3, R3, e3⟩ := readAll_cons64 (l := ⟨L.bv, L.vo, 8 * n, false, true⟩)
    (x := fun i => lr ((Graph.ofGraph G).offsets[i]! : Int)) rfl rfl hm.graph.varr hn0 R4
  obtain ⟨x2, R2, e2⟩ := readAll_cons64 (l := ⟨L.ba, L.aofs, 8 * L.M, true, true⟩) rfl rfl
    hm.act hM1 R3
  obtain ⟨x1, R1, e1⟩ := readAll_cons32 (l := ⟨L.bp, L.pofs, 4 * n, true, false⟩) rfl rfl
    hm.ptn hn0 R2
  obtain ⟨x0, R0, e0⟩ := readAll_cons32 (l := ⟨L.bl, L.lofs, 4 * n, true, false⟩) rfl rfl
    hm.lab hn0 R1
  refine ⟨stk, _, R0, ?_, hstkl⟩
  simp only [List.map_cons, List.map_nil, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, sgIns, tailB]

/-! ## The model's run -/

open NautyVerified.Sparse.RefineSg (Par St sAt uAt wordAt)

/-- The model's read-only inputs, as `decode` reads them. -/
def sgPar (n : Nat) (L : Loc) (E : ELoc) (d : Bool) (ins : List (List Nat)) : Par :=
  { n := n, m := L.M, level := (L.level : Int), init := !d, vm1sz := L.mc1, vm2sz := L.mc2,
    elen := E.len, v := uAt 8 (ins.getD 3 []), d := sAt 4 (ins.getD 4 []),
    e := sAt 4 (ins.getD 5 []) }

/-- The model's entry contents, as `decode` reads them. -/
def sgSt {n : Nat} (t : RefineSt n) (ins : List (List Nat)) : St :=
  { lab := sAt 4 (ins.getD 0 []), ptn := sAt 4 (ins.getD 1 []), active := wordAt (ins.getD 2 []),
    cst := sAt 4 (ins.getD 6 []), act := sAt 4 (ins.getD 7 []), hits := sAt 4 (ins.getD 8 []),
    hcl := sAt 4 (ins.getD 9 []), vm1 := sAt 2 (ins.getD 10 []), vm2 := sAt 2 (ins.getD 11 []),
    stk := fun i => sAt 4 (ins.getD 12 []) (i + 3), numcells := sAt 4 (ins.getD 12 []) 0,
    mv1 := sAt 4 (ins.getD 12 []) 1, mv2 := sAt 4 (ins.getD 12 []) 2,
    nactive := t.queue.size, longcode := t.longcode }

theorem sig_init (d : Bool) :
    intOfZ (Lib.Integers.Int.signed (ir (if d then 0 else 1))) = (if d then 0 else 1 : Int) := by
  cases d
  · exact NautyVerified.Proofs.Refine.signed_ir (i := 1) (by decide)
  · exact NautyVerified.Proofs.Refine.signed_ir (i := 0) (by decide)

theorem callRun_sg {n : Nat} (L : Loc) (t : RefineSt n) (E : ELoc) (d : Bool)
    (ins : List (List byte)) (h1 : L.mc1 < 2 ^ 63) (h2 : L.mc2 < 2 ^ 63) (he : E.len < 2 ^ 63)
    (hc : t.longcode < 2 ^ 63) (hl : L.level < 2147483648) (hn : n < 2147483648)
    (hM : L.M < 2147483648) (hq : t.queue.size < 2147483648) :
    Sparse.RefineSg.spec.run ((([.Vptr N Ptrofs.zero] : List val) ++ sgPtrs L t E d).map
        Hybrid.Footprint.view) ins =
      (Sparse.RefineSg.onBytes L.mc1 L.mc2 E.len t.longcode L.level n L.M t.queue.size
        (if d then 0 else 1) (ins.map (·.map Sparse.RefineSg.byteNat))).map
        fun (lc', outs) => (.Vlong (lr lc'), outs.map (·.map Sparse.RefineSg.natByte)) := by
  simp only [Sparse.RefineSg.spec, Sparse.RefineSg.callRun, sgPtrs, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, Hybrid.Footprint.view, List.getElem?_cons_succ,
    List.getElem?_cons_zero, signed_lr_nat h1, signed_lr_nat h2, signed_lr_nat he,
    signed_lr_nat hc, NautyVerified.Proofs.Refine.signed_ir hl,
    NautyVerified.Proofs.Refine.signed_ir hn, NautyVerified.Proofs.Refine.signed_ir hM,
    NautyVerified.Proofs.Refine.signed_ir hq, sig_init]

theorem decode_sg {n : Nat} (L : Loc) (t : RefineSt n) (E : ELoc) (d : Bool)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Nat) (h12 : a12.drop 332 = List.replicate 512 0) :
    Sparse.RefineSg.decode L.mc1 L.mc2 E.len t.longcode L.level n L.M t.queue.size
        (if d then 0 else 1) [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] =
      some (sgPar n L E d [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12],
        sgSt t [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]) := by
  simp only [Sparse.RefineSg.decode]
  rw [if_pos ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, h12⟩]
  cases d <;> rfl

open NautyVerified.RefineCells.CB (intAt_ints wordAt_words le_leBytes)
open NautyVerified.Sparse.RefineSg.SB (sAt4_eq wordAt_eq uAt8_words sAt2_arr2)

theorem intAt_head (x : Lib.Integers.int) (r : List Nat) :
    RefineCells.intAt (RefineCells.leBytes 4 (bv32 x).toNat ++ r) 0 = (bv32 x).toInt := by
  unfold RefineCells.intAt
  have hl : (RefineCells.leBytes 4 (bv32 x).toNat).length = 4 := by simp [RefineCells.leBytes]
  rw [show 4 * 0 = 0 from rfl, List.drop_zero, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega), le_leBytes _ _ (by have := (bv32 x).isLt; simpa using this)]
  have := BitVec.toInt_eq_toNat_cond (bv32 x)
  have := (bv32 x).isLt
  simp only
  split <;> split at * <;> omega

theorem intAt_tail4 {a : List Nat} (ha : a.length = 4) (r : List Nat) (i : Nat) :
    RefineCells.intAt (a ++ r) (i + 1) = RefineCells.intAt r i := by
  unfold RefineCells.intAt
  rw [show 4 * (i + 1) = a.length + 4 * i by omega, ← List.drop_drop, List.drop_left]

theorem toInt_nat {a : Nat} (h : a < 2147483648) : (bv32 (ir (a : Int))).toInt = a :=
  toInt_ir ⟨by omega, by omega⟩

theorem intAt_nat {f : Nat → Nat} {k i : Nat} (hi : i < k) (hf : f i < 2147483648) :
    RefineCells.intAt (RefineCells.ints (fun j => (bv32 (ir (f j : Int))).toInt) k) i = f i := by
  rw [intAt_ints hi (by rw [toInt_nat hf]; omega), toInt_nat hf]

theorem tail_vals {n : Nat} (t : RefineSt n) (S : Scr) (stk : List Nat) :
    sAt 4 (tailB t S stk) 0 = (bv32 (ir t.numcells)).toInt ∧
    sAt 4 (tailB t S stk) 1 = (bv32 (ir S.st1)).toInt ∧
    sAt 4 (tailB t S stk) 2 = (bv32 (ir S.st2)).toInt := by
  have h4 : ∀ v, (RefineCells.leBytes 4 v).length = 4 := fun v => by simp [RefineCells.leBytes]
  simp only [tailB, sAt4_eq, List.append_assoc]
  refine ⟨intAt_head _ _, ?_, ?_⟩
  · rw [intAt_tail4 (h4 _), intAt_head]
  · rw [intAt_tail4 (h4 _), intAt_tail4 (h4 _), intAt_head]

set_option maxHeartbeats 1600000 in
theorem run_sg (hR : NautyVerified.Sparse.RefineSg.RunHex) {n : Nat} {L : Loc}
    {G : Hex.SparseGraph n} {t : RefineSt n} {S : Scr} {E : ELoc} {d : Bool}
    {ev cv av kv : Nat → Lib.Integers.int} {m : mem} (stk : List Nat)
    (hok : Ok n L) (hm : Mem m L G t S) (hr : RepD d L t S) (hv : t.Valid L.level)
    (hb : Budget L.level t) (hc : t.longcode < 2 ^ 31)
    (hsat : (iterF (loopStep (.ofGraph G) L.level) n t).queue.isEmpty = true ∨
      n ≤ (iterF (loopStep (.ofGraph G) L.level) n t).numcells)
    (hcst : d = true → ∀ v < n, cv v = ir (t.cellstart[v]! : Int))
    (hq : ∀ i < t.queue.size, av i = ir (t.queue[i]! : Int))
    (hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int))
    (hel : G.neighbors.size ≤ E.len) :
    let fin := iterF (loopStep (.ofGraph G) L.level) n t
    let ins := sgIns L G t S E ev cv av kv stk
    ∃ s', Sparse.RefineSg.run (sgPar n L E d ins) (sgSt t ins) = some s' ∧
      Sparse.RefineSg.Corr (sgPar n L E d ins) s'
        { fin with longcode := Hex.GraphIso.Nauty.mash fin.longcode fin.numcells } ∧
      Sparse.RefineSg.ScrOk (sgPar n L E d ins) s' ∧ fin.Valid L.level ∧
      fin.numcells + n ≤ 2 * n + Hex.GraphIso.Nauty.bcount fin.ptn L.level n := by
  intro fin ins
  have hn := hok.nlt
  have hMl := hok.Mlt
  have hlev := hok.levlt
  have hfit := hm.graph.earr.fits
  have hb0 := hm.graph.earr.base_nonneg
  have c4 : csize .Mint32 = 4 := rfl
  rw [c4] at hfit
  have hq' := queue_size_le hv.queue.set
  have hbc := Hex.GraphIso.Nauty.bcount_le t.ptn L.level n
  have hnc : t.numcells ≤ 2 * n := by unfold Budget at hb; omega
  have hbits : ∀ i < n, t.lab[i]! < n := fun i hi => perm_bound' hv hi
  obtain ⟨s', hrun, hcorr, hscr, hval, hbud⟩ := hR (G := G) (level := L.level) (t := t)
    (P := sgPar n L E d ins) (s := sgSt t ins) hok.n0
    { size := rfl
      v := fun x hx => by
        show uAt 8 (RefineCells.words _ n) x = _
        rw [uAt8_words hx, bv64_repr, intOfZ_zOfInt]
        have := Sparse.offsets_last G (i := x) (by omega)
        rw [BitVec.toNat_ofInt]
        omega
      d := fun x hx => by
        show sAt 4 (RefineCells.ints _ n) x = _
        rw [sAt4_eq, intAt_nat hx (by have := Sparse.degree_lt G hx; omega)]
      e := fun p hp => by
        show sAt 4 (RefineCells.ints _ E.len) p = _
        rw [sAt4_eq, intAt_ints (by omega) (by
          rw [hev p hp, toInt_nat (by have := Sparse.neighbor_lt G hp; omega)]
          have := Sparse.neighbor_lt G hp; omega), hev p hp,
          toInt_nat (by have := Sparse.neighbor_lt G hp; omega)]
      elen := hel }
    rfl hlev (by omega) hok.nM (show 64 * L.M < 2 ^ 31 by omega) hok.mc1 hok.mc2 hv hb hc hsat
    { lab := fun i hi => by
        show sAt 4 (RefineCells.ints _ n) i = _
        rw [sAt4_eq, intAt_nat hi (by have := hbits i hi; omega)]
      ptn := fun i hi => by
        show sAt 4 (RefineCells.ints _ n) i = _
        rw [sAt4_eq, intAt_nat hi (by have := hr.ptnSmall i hi; omega)]
      active := NautyVerified.Proofs.Graph.setRep_congr hm.actRep fun k hk => by
        show _ = wordAt (RefineCells.words (fun i => bv64 (S.aw i)) L.M) k
        rw [wordAt_eq, wordAt_words (n := L.M) hk]
      nactive := rfl
      queue := fun i hi => by
        show sAt 4 (RefineCells.ints _ n) i = _
        have hqi := queue_lt hv hi
        rw [sAt4_eq, intAt_ints (by omega) (by rw [hq i hi, toInt_nat (by omega)]; omega),
          hq i hi, toInt_nat (by omega)]
      numcells := by
        show sAt 4 (tailB t S stk) 0 = _
        rw [(tail_vals t S stk).1, toInt_nat (by omega)]
      longcode := rfl }
    { mv1 := by
        show 1 ≤ sAt 4 (tailB t S stk) 1 ∧ sAt 4 (tailB t S stk) 1 ≤ 32000
        rw [(tail_vals t S stk).2.1, toInt_nat (by have := hm.k1.val32; omega)]
        exact ⟨by have := hm.k1.val1; omega, by have := hm.k1.val32; omega⟩
      mv2 := by
        show 1 ≤ sAt 4 (tailB t S stk) 2 ∧ sAt 4 (tailB t S stk) 2 ≤ 32000
        rw [(tail_vals t S stk).2.2, toInt_nat (by have := hm.k2.val32; omega)]
        exact ⟨by have := hm.k2.val1; omega, by have := hm.k2.val32; omega⟩
      vm1 := fun i hi => by
        show 0 ≤ sAt 2 (Sparse.RefineSg.arr 2 S.mk1 L.mc1) i ∧
          sAt 2 (Sparse.RefineSg.arr 2 S.mk1 L.mc1) i ≤ sAt 4 (tailB t S stk) 1
        have hb := hm.k1.bounds i hi
        rw [sAt2_arr2 (show i < L.mc1 from hi) hb.1 (by have := hm.k1.val32; omega), (tail_vals t S stk).2.1,
          toInt_nat (by have := hm.k1.val32; omega)]
        exact hb
      vm2 := fun i hi => by
        show 0 ≤ sAt 2 (Sparse.RefineSg.arr 2 S.mk2 L.mc2) i ∧
          sAt 2 (Sparse.RefineSg.arr 2 S.mk2 L.mc2) i ≤ sAt 4 (tailB t S stk) 2
        have hb := hm.k2.bounds i hi
        rw [sAt2_arr2 (show i < L.mc2 from hi) hb.1 (by have := hm.k2.val32; omega), (tail_vals t S stk).2.2,
          toInt_nat (by have := hm.k2.val32; omega)]
        exact hb
      hits := fun i hi => by
        show 0 ≤ sAt 4 (RefineCells.ints _ n) i ∧ sAt 4 (RefineCells.ints _ n) i < 2 ^ 31
        rw [sAt4_eq, intAt_nat (show i < n from hi) (hr.w3small i hi)]
        exact ⟨by omega, by have := hr.w3small i hi; omega⟩ }
    (fun hi v hv' => by
      have hd : d = true := by cases d <;> simp_all [sgPar]
      show sAt 4 (RefineCells.ints _ n) v = _
      obtain ⟨j, hj, hlj⟩ := perm_surj hv.lab hv'
      have hle : t.cellstart[v]! ≤ n := by
        rw [← hlj]
        exact Hex.GraphIso.Nauty.Sparse.Index.Valid.start_le hv.index hv.size hv.closed hj
      rw [sAt4_eq, intAt_ints hv' (by rw [hcst hd v hv', toInt_nat (by omega)]; omega),
        hcst hd v hv', toInt_nat (by omega)])
  exact ⟨s', hrun, hcorr, hscr, hval, hbud⟩

/-! ## The precondition -/

theorem regionA {m : mem} {c : memory_chunk} {b : block} {ofs : ptrofs} {x : Nat → val} {k : Nat}
    (wr : Bool) (h : ArrayAt m c b (intOfZ (Ptrofs.unsigned ofs)) x k) (hk : 0 < k) (len : Nat)
    (hlen : (len : Int) = csize c * k) :
    intOfZ (align_chunk c) ∣ intOfZ (Ptrofs.unsigned ofs) ∧
    intOfZ (Ptrofs.unsigned ofs) + len < 2 ^ 64 ∧
    (wr = true → Mem.range_perm m b (Ptrofs.unsigned ofs)
      (ZArith.BinInt.Z.add (Ptrofs.unsigned ofs) (ZArith.BinInt.Z.of_nat len)) .Cur .Writable) :=
  ⟨h.aligned hk, by have := h.fits; omega, fun _ => h.rangePerm len hlen⟩

theorem regionsOk_sg {n : Nat} {m : mem} {L : Loc} {G : Hex.SparseGraph n} {t : RefineSt n}
    {S : Scr} {E : ELoc} {ev cv av kv : Nat → Lib.Integers.int}
    (hok : Ok n L) (hm : Mem m L G t S) (hsg : SgArgOk m)
    (he : ArrayAt m .Mint32 E.b (intOfZ (Ptrofs.unsigned E.ofs)) (fun j => .Vint (ev j)) E.len)
    (he0 : 0 < E.len)
    (hcv : ArrayAt m .Mint32 L.b1 0 (fun i => .Vint (cv i)) n)
    (hav : ArrayAt m .Mint32 L.b2 0 (fun i => .Vint (av i)) n)
    (hkv : ArrayAt m .Mint32 L.b4 0 (fun i => .Vint (kv i)) n) :
    Sparse.RefineSg.RegionsOk m (sgLocs n L E) := by
  have hn0 := hok.n0
  have hM1 := hok.M1
  have z : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := by simp
  have hw3 := hm.w3
  have a1 := hm.k1.arr
  have a2 := hm.k2.arr
  rw [← z] at hcv hav hkv hw3 a1 a2
  have c1 : 0 < L.mc1 := by have := hok.mc1; omega
  have c2 : 0 < L.mc2 := by have := hok.mc2; omega
  intro i l hl
  match i, hl with
  | 0, hl =>
    simp only [sgLocs, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA true hm.lab hn0 _ (by push_cast; rfl)
  | 1, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA true hm.ptn hn0 _ (by push_cast; rfl)
  | 2, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA true hm.act hM1 _ (by push_cast; rfl)
  | 3, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA false hm.graph.varr hn0 _ (by push_cast; rfl)
  | 4, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA false hm.graph.darr hn0 _ (by push_cast; rfl)
  | 5, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA false he he0 _ (by push_cast; rfl)
  | 6, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA true hcv hn0 _ (by push_cast; rfl)
  | 7, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA true hav hn0 _ (by push_cast; rfl)
  | 8, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA true hw3 hn0 _ (by push_cast; rfl)
  | 9, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA true hkv hn0 _ (by push_cast; rfl)
  | 10, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA true a1 c1 _ (by push_cast; rfl)
  | 11, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    exact regionA true a2 c2 _ (by push_cast; rfl)
  | 12, hl =>
    simp only [sgLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
    have hu : intOfZ (Ptrofs.unsigned ofs148) = 148 := by rw [unsigned_off (by decide), intOfZ_zOfInt]; rfl
    refine ⟨by rw [hu]; decide, by rw [hu]; decide, fun _ z ⟨hz1, hz2⟩ => hsg.1 z ⟨?_, ?_⟩⟩
    · change intOfZ _ ≤ intOfZ _ at hz1 ⊢
      rw [hu] at hz1; rw [intOfZ_zOfInt]; omega
    · change intOfZ _ < intOfZ _ at hz2 ⊢
      dsimp only at hz2
      rw [intOfZ_add, intOfZ_of_nat, hu] at hz2; rw [intOfZ_zOfInt]; omega
  | _ + 13, hl => simp [sgLocs] at hl

/-- The call's precondition. -/
theorem pre_sg (hR : NautyVerified.Sparse.RefineSg.RunHex) {n : Nat} {L : Loc}
    {G : Hex.SparseGraph n} {t : RefineSt n} {S : Scr} {E : ELoc} {d : Bool}
    {ev cv av kv : Nat → Lib.Integers.int} {m : mem}
    (hok : Ok n L) (hm : Mem m L G t S) (hr : RepD d L t S) (hv : t.Valid L.level)
    (hb : Budget L.level t) (hc : t.longcode < 2 ^ 31)
    (hsat : (iterF (loopStep (.ofGraph G) L.level) n t).queue.isEmpty = true ∨
      n ≤ (iterF (loopStep (.ofGraph G) L.level) n t).numcells)
    (hf : SgFieldsAt m (callFields L t S E d)) (hsg : SgArgOk m)
    (he : ArrayAt m .Mint32 E.b (intOfZ (Ptrofs.unsigned E.ofs)) (fun j => .Vint (ev j)) E.len)
    (he0 : 0 < E.len) (hel : G.neighbors.size ≤ E.len) (helt : E.len < 2 ^ 62)
    (hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int))
    (hcv : ArrayAt m .Mint32 L.b1 0 (fun i => .Vint (cv i)) n)
    (hav : ArrayAt m .Mint32 L.b2 0 (fun i => .Vint (av i)) n)
    (hkv : ArrayAt m .Mint32 L.b4 0 (fun i => .Vint (kv i)) n)
    (hcst : d = true → ∀ v < n, cv v = ir (t.cellstart[v]! : Int))
    (hq : ∀ i < t.queue.size, av i = ir (t.queue[i]! : Int))
    (hdist : [N, L.bl, L.bp, L.ba, L.bv, L.bd, E.b, L.b1, L.b2, L.b3, L.b4, L.mb1, L.mb2].Pairwise (· ≠ ·)) :
    Sparse.RefineSg.Pre [.Vptr N Ptrofs.zero] m := by
  have hn := hok.nlt
  have hMl := hok.Mlt
  have hlev := hok.levlt
  have hq' := queue_size_le hv.queue.set
  obtain ⟨stk, ins, hread, hins, hstkl⟩ := readAll_sg (d := d) hok hm hf hsg he he0 hcv hav hkv
  obtain ⟨s', hrun, -⟩ := run_sg (d := d) (ev := ev) (cv := cv) (av := av) (kv := kv) hR stk hok hm hr
    hv hb hc hsat hcst hq hev hel
  have hlc : t.longcode < 2 ^ 63 := by omega
  have hrun' : ∃ res outs, Sparse.RefineSg.spec.run
      ((([.Vptr N Ptrofs.zero] : List val) ++ sgPtrs L t E d).map Hybrid.Footprint.view) ins =
        some (res, outs) := by
    rw [callRun_sg L t E d ins (by have := hm.k1.dyn.capLt; omega)
      (by have := hm.k2.dyn.capLt; omega) (by omega) hlc hlev (by omega) (by omega) (by omega), NautyVerified.Sparse.RefineSg.SB.byteNat_eq, hins]
    simp only [sgIns, Sparse.RefineSg.onBytes]
    rw [decode_sg (h12 := tailB_drop t S hstkl)]
    simp only [sgIns] at hrun
    simp only [hrun, Option.map_some]
    exact ⟨_, _, rfl⟩
  obtain ⟨res, outs, hrun'⟩ := hrun'
  exact ⟨N, _, _, ins, res, outs, rfl, loadFields_sg hf,
    locate_sg L t E d (by omega) (by omega) (by have := hm.k1.dyn.capLt; omega)
      (by have := hm.k2.dyn.capLt; omega) (by omega), by simpa [sgLocs] using hdist, hread, hrun',
    regionsOk_sg hok hm hsg he he0 hcv hav hkv⟩

/-- The regions `refine_sg_pure` writes hold plain bytes, given that `active`'s do. -/
theorem written_sg {n : Nat} {L : Loc} {t : RefineSt n} {S : Scr} {E : ELoc} {d : Bool} {m : mem}
    {ins : List (List byte)} (hM : L.M < 2147483648) (hn : n < 2147483648)
    (h1 : L.mc1 < 2 ^ 63) (h2 : L.mc2 < 2 ^ 63) (he : E.len < 2 ^ 63)
    (hf : SgFieldsAt m (callFields L t S E d))
    (hread : Hybrid.Footprint.readAll m (sgLocs n L E) = some ins)
    (ha : NautyVerified.Proofs.Refine.PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M)) :
    Sparse.RefineSg.WrittenBytes [.Vptr N Ptrofs.zero] m := by
  intro ptrs locs hp hl l hlm hw
  rw [loadFields_sg hf] at hp
  cases hp
  rw [locate_sg L t E d hM hn h1 h2 he] at hl
  cases hl
  have hP := NautyVerified.Proofs.Refine.readAll_plain hread
  simp only [sgLocs, List.mem_cons, List.mem_nil_iff, or_false] at hlm
  rcases hlm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ha
    | exact hP _ (by simp [sgLocs]) rfl
    | exact absurd hw Bool.false_ne_true

end NautyVerified.Proofs.Sparse.Refine
