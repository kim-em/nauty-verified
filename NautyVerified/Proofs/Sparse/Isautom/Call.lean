import NautyVerified.Proofs.Sparse.Isautom.Blocks
import NautyVerified.Proofs.Sparse.Bestcell.CoreFoot
import NautyVerified.Proofs.Sparse.IsautomSgCore.Hex
import NautyVerified.Proofs.Sparse.IsautomSgCore.FunSpec
import NautyVerified.Proofs.Sparse.Refine.SgBytes
import NautyVerified.Proofs.Sparse.Prep

/-!
# The call of `isautom_sg_core` from `isautom_sg`

From the struct `nv_iasg_arg` that `isautom_sg` fills (`iaFields`) and the arrays it points
to, the premises of `IsautomSgCore.funSpec` (`pre_core`): the loaded fields
(`loadFields_core`), the regions (`locate_core`), their bytes (`readAll_core`), the model's
inputs (`rep_core`, `fresh_core`: the decoded `v`, `d`, `e`, `p` are the graph's and `perm`'s,
the decoded marks and counter are fresh) and its run (`run_core`). From the call's certificate,
what the call leaves (`post_core`): the result `Sparse.isautom (ofGraph G) perm`, the model's
final marks in the marks array and its final counter in the struct's `val`, both fresh, and
nothing changed but the marks array and the struct.
-/

namespace NautyVerified.Proofs.Sparse.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Proofs.Refine NautyVerified.RefineCells.CB
open Hex.GraphIso.Nauty.Sparse (Graph)
open NautyVerified.Sparse.IsautomSgCore (Par St)

local notation "NI" => Block.nvIasgArg

set_option linter.unusedSimpArgs false

/-! ## The fields and the regions -/

/-- What `nv_iasg_arg` holds at the call (`e` and `elen` after the `nv_sg_e0` fix). -/
def iaFields (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs)
    (elen : Nat) (bp : block) (pofs : ptrofs) (bm : block) (cap n st : Nat) :
    List (Nat × memory_chunk × val) :=
  [(0, .Mint64, .Vptr bv vo), (8, .Mint64, .Vptr bd dofs), (16, .Mint64, .Vptr be eo),
   (24, .Mint64, .Vptr bp pofs), (32, .Mint64, .Vptr bm Ptrofs.zero), (40, .Mint64, .Vlong (lr cap)),
   (48, .Mint32, .Vint (ir 0)), (52, .Mint32, .Vint (ir n)), (56, .Mint32, .Vint (ir st)),
   (64, .Mint64, .Vlong (lr elen))]

/-- The fields `isautom_sg_core` loads, in `IsautomSgCore.fields`' order. -/
def corePtrs (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs)
    (elen : Nat) (bp : block) (pofs : ptrofs) (bm : block) (cap n : Nat) : List val :=
  [.Vptr bv vo, .Vptr bd dofs, .Vptr be eo, .Vptr bp pofs, .Vptr bm Ptrofs.zero, .Vlong (lr cap),
   .Vint (ir 0), .Vint (ir n), .Vlong (lr elen)]

theorem loadFields_core {m : mem} {bv : block} {vo : ptrofs} {bd : block} {dofs : ptrofs}
    {be : block} {eo : ptrofs} {elen : Nat} {bp : block} {pofs : ptrofs} {bm : block}
    {cap n st : Nat}
    (hf : IFieldsAt m (iaFields bv vo bd dofs be eo elen bp pofs bm cap n st)) :
    Hybrid.Footprint.loadFields m [.Vptr NI Ptrofs.zero] Sparse.IsautomSgCore.spec.fields =
      some (corePtrs bv vo bd dofs be eo elen bp pofs bm cap n) := by
  have g : ∀ o c v, (o, c, v) ∈ iaFields bv vo bd dofs be eo elen bp pofs bm cap n st →
      o < 2 ^ 64 →
      Mem.loadv c m (.Vptr NI (Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat o)))) =
        some v := fun o c v h ho => by
    simp only [Mem.loadv, unsigned_off ho]; exact hf _ h
  simp only [Sparse.IsautomSgCore.spec, Sparse.IsautomSgCore.fields, Hybrid.Footprint.loadFields,
    List.getElem?_cons_zero]
  rw [g _ _ _ (by simp [iaFields]; rfl) (by decide), g _ _ _ (by simp [iaFields]; rfl) (by decide),
    g _ _ _ (by simp [iaFields]; rfl) (by decide), g _ _ _ (by simp [iaFields]; rfl) (by decide),
    g _ _ _ (by simp [iaFields]; rfl) (by decide), g _ _ _ (by simp [iaFields]; rfl) (by decide),
    g _ _ _ (by simp [iaFields]; rfl) (by decide), g _ _ _ (by simp [iaFields]; rfl) (by decide),
    g _ _ _ (by simp [iaFields]; rfl) (by decide)]
  rfl

/-- The struct's `val`, as `locate` finds it. -/
def valOfs : ptrofs := Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat 56))

theorem valOfs_unsigned : Ptrofs.unsigned valOfs = zOfInt 56 := unsigned_off (by decide)

/-- The six regions, as `locate` finds them. -/
def coreLocs (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs)
    (elen : Nat) (bp : block) (pofs : ptrofs) (bm : block) (cap n : Nat) : List Hybrid.Footprint.Loc :=
  [⟨bv, vo, 8 * n, false, true⟩, ⟨bd, dofs, 4 * n, false, false⟩, ⟨be, eo, 4 * elen, false, false⟩,
   ⟨bp, pofs, 4 * n, false, false⟩, ⟨bm, Ptrofs.zero, 2 * cap, true, false⟩, ⟨NI, valOfs, 4, true, false⟩]

theorem locate_core {bv : block} {vo : ptrofs} {bd : block} {dofs : ptrofs} {be : block}
    {eo : ptrofs} {elen : Nat} {bp : block} {pofs : ptrofs} {bm : block} {cap n : Nat}
    (helen : elen < 2 ^ 63) (hcap : cap < 2 ^ 63) (hn : n < 2147483648) :
    Hybrid.Footprint.locate (([.Vptr NI Ptrofs.zero] : List val) ++
        corePtrs bv vo bd dofs be eo elen bp pofs bm cap n)
      (Sparse.IsautomSgCore.spec.regions ((([.Vptr NI Ptrofs.zero] : List val) ++
        corePtrs bv vo bd dofs be eo elen bp pofs bm cap n).map Hybrid.Footprint.view)) =
      some (coreLocs bv vo bd dofs be eo elen bp pofs bm cap n) := by
  have hl : (intOfZ (Int64.signed (lr (elen : Int)))).toNat = elen := by
    rw [signed_lr' (by omega) (by omega)]; rfl
  have hc : (intOfZ (Int64.signed (lr (cap : Int)))).toNat = cap := by
    rw [signed_lr' (by omega) (by omega)]; rfl
  simp only [Sparse.IsautomSgCore.spec, Sparse.IsautomSgCore.regions, corePtrs, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, Hybrid.Footprint.view, Sparse.RefineSg.len,
    List.getElem?_cons_succ, List.getElem?_cons_zero, RefineCells.signed_ir hn, Int.toNat_natCast, hl, hc]
  simp only [Hybrid.Footprint.locate, List.getElem?_cons_succ, List.getElem?_cons_zero, padd0,
    Option.map_some, coreLocs, valOfs]

/-! ## The bytes -/

/-- The bytes `isautom_sg_core` reads, decoded. -/
def coreIns {n : Nat} (G : Hex.SparseGraph n) (ev : Nat → Lib.Integers.int) (elen : Nat)
    (perm : Array Nat) (marks : Nat → Int) (cap st : Nat) : List (List Nat) :=
  [RefineCells.words (fun i => bv64 (lr ((Graph.ofGraph G).offsets[i]! : Int))) n,
   RefineCells.ints (fun i => (bv32 (ir ((Graph.ofGraph G).degree i : Int))).toInt) n,
   RefineCells.ints (fun i => (bv32 (ev i)).toInt) elen,
   RefineCells.ints (fun i => (bv32 (ir (perm[i]! : Int))).toInt) n,
   Sparse.RefineSg.arr 2 marks cap,
   RefineCells.ints (fun _ => (bv32 (ir (st : Int))).toInt) 1]

theorem readAll_core {m : mem} {n : Nat} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs}
    {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat}
    {ev : Nat → Lib.Integers.int} {bp : block} {pofs : ptrofs} {perm : Array Nat} {bm : block}
    {cap st : Nat} {marks : Nat → Int}
    (hn0 : 0 < n) (he0 : 0 < elen) (hc0 : 0 < cap)
    (hv : ArrayAt m .Mint64 bv (intOfZ (Ptrofs.unsigned vo)) (vVals G) n)
    (hd : ArrayAt m .Mint32 bd (intOfZ (Ptrofs.unsigned dofs)) (dVals G) n)
    (he : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (fun j => .Vint (ev j)) elen)
    (hp : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints perm) n)
    (hm : ArrayAt m .Mint16signed bm 0 (markVals marks) cap)
    (hval : ArrayAt m .Mint32 NI 56 (fun _ => .Vint (ir (st : Int))) 1) :
    ∃ ins, Hybrid.Footprint.readAll m (coreLocs bv vo bd dofs be eo elen bp pofs bm cap n) =
        some ins ∧ ins.map (·.map RefineCells.byteNat) = coreIns G ev elen perm marks cap st := by
  have hval' : ArrayAt m .Mint32 NI (intOfZ (Ptrofs.unsigned valOfs)) (fun _ => .Vint (ir (st : Int))) 1 := by
    rw [valOfs_unsigned, intOfZ_zOfInt]; exact hval
  obtain ⟨i5, r5, e5⟩ := readAll_cons32 (l := ⟨NI, valOfs, 4, true, false⟩) (ls := [])
    (x := fun _ => ir (st : Int)) (k := 1) rfl rfl hval' (by decide) rfl
  have hb := RefineSg.bytes_of_shorts (bse := 0) hm
  obtain ⟨i4, r4, e4⟩ := readBytes_toMem (Sparse.RefineSg.arr 2 marks cap) (NautyVerified.Sparse.RefineSg.SB.arr_lt 2 _ _)
  have r4' : Hybrid.Footprint.readAll m (⟨bm, Ptrofs.zero, 2 * cap, true, false⟩ :: _) = some (i4 :: _) :=
    readAll_cons (by simp; omega) (fun h => by cases h)
      (by rw [show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, RefineCells.zofNat]; exact hb) r4 r5
  obtain ⟨i3, r3, e3⟩ := readAll_cons32 (l := ⟨bp, pofs, 4 * n, false, false⟩)
    (x := fun i => ir (perm[i]! : Int)) rfl rfl hp hn0 r4'
  obtain ⟨i2, r2, e2⟩ := readAll_cons32 (l := ⟨be, eo, 4 * elen, false, false⟩) rfl rfl he he0 r3
  obtain ⟨i1, r1, e1⟩ := readAll_cons32 (l := ⟨bd, dofs, 4 * n, false, false⟩)
    (x := fun i => ir ((Graph.ofGraph G).degree i : Int)) rfl rfl hd hn0 r2
  obtain ⟨i0, r0, e0⟩ := readAll_cons64 (l := ⟨bv, vo, 8 * n, false, true⟩)
    (x := fun i => lr ((Graph.ofGraph G).offsets[i]! : Int)) rfl rfl hv hn0 r1
  exact ⟨_, r0, by simp only [List.map_cons, List.map_nil, e0, e1, e2, e3, e4, e5, coreIns]⟩

/-! ## The model's inputs -/

/-- The model's read-only inputs, as `decode` reads them. -/
def corePar {n : Nat} (G : Hex.SparseGraph n) (ev : Nat → Lib.Integers.int) (elen : Nat)
    (perm : Array Nat) (cap : Nat) : Par :=
  { n := (n : Int).toNat, digraph := ((0 : Nat) : Int), marksz := (cap : Int).toNat,
    elen := (elen : Int).toNat,
    v := Sparse.RefineSg.uAt 8
      (RefineCells.words (fun i => bv64 (lr ((Graph.ofGraph G).offsets[i]! : Int))) n),
    d := Sparse.RefineSg.sAt 4
      (RefineCells.ints (fun i => (bv32 (ir ((Graph.ofGraph G).degree i : Int))).toInt) n),
    e := Sparse.RefineSg.sAt 4 (RefineCells.ints (fun i => (bv32 (ev i)).toInt) elen),
    p := Sparse.RefineSg.sAt 4 (RefineCells.ints (fun i => (bv32 (ir (perm[i]! : Int))).toInt) n) }

/-- The model's entry state. -/
def coreSt (marks : Nat → Int) (cap st : Nat) : St :=
  { mark := Sparse.RefineSg.uAt 2 (Sparse.RefineSg.arr 2 marks cap),
    val := Sparse.RefineSg.sAt 4 (RefineCells.ints (fun _ => (bv32 (ir (st : Int))).toInt) 1) 0 }

theorem uAt2_arr2 {f : Nat → Int} {k i : Nat} (hi : i < k) (h0 : 0 ≤ f i) (h1 : f i < 32768) :
    Sparse.RefineSg.uAt 2 (Sparse.RefineSg.arr 2 f k) i = (f i).toNat := by
  unfold Sparse.RefineSg.uAt
  rw [NautyVerified.Sparse.RefineSg.SB.arr2_chunk hi, NautyVerified.Sparse.RefineSg.SB.sBytes2 h0 h1, RefineSg.le_eq, RefineSg.leBytes_eq,
    RefineCells.le_leBytes _ _ (by simp; omega)]

theorem uAt2_arr2_ge {f : Nat → Int} {k i : Nat} (hi : k ≤ i) :
    Sparse.RefineSg.uAt 2 (Sparse.RefineSg.arr 2 f k) i = 0 := by
  unfold Sparse.RefineSg.uAt
  rw [List.drop_eq_nil_of_le (by rw [RefineSg.length_arr2]; omega)]
  rfl

theorem dom_core {n : Nat} {G : Hex.SparseGraph n} {ev : Nat → Lib.Integers.int} {elen : Nat}
    {perm : Array Nat} {cap : Nat} (hn0 : 0 < n) (hnlt : n < 2147483648) (hnc : n ≤ cap)
    (hcap : cap < 2147483648) (hsz : G.neighbors.size ≤ elen) (hel : elen < 2 ^ 61)
    (hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int))
    (hps : ∀ x < n, perm[x]! < n) :
    Sparse.IsautomSgCore.Dom (corePar G ev elen perm cap) where
  n_pos := by simp [corePar]; omega
  n_lt := by simp [corePar]; omega
  n_le := by simp [corePar]; omega
  marksz_lt := by simp [corePar]; omega
  elen_lt := by simp [corePar]; omega
  p := fun i hi => by
    simp only [corePar, Int.toNat_natCast] at hi ⊢
    have := hps i hi
    rw [Bestcell.sAt_ints_nat (f := fun i => perm[i]!) hi (by omega)]
    omega
  deg := fun k hk => by
    simp only [corePar, Int.toNat_natCast] at hk ⊢
    have h1 := offsets_last G (show k + 1 ≤ n by omega)
    have h2 := offsets_le G (show k ≤ k + 1 by omega) (show k + 1 ≤ n by omega)
    have hdg := degree_lt G hk
    have hd : (Graph.ofGraph G).degree k =
        (Graph.ofGraph G).offsets[k + 1]! - (Graph.ofGraph G).offsets[k]! := rfl
    rw [Bestcell.uAt_words hk, Bestcell.sAt_ints_nat (f := fun i => (Graph.ofGraph G).degree i) hk (by omega)]
    rw [lr, bv64_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]
    refine ⟨by omega, ?_⟩
    simp only [Int.toNat_natCast]
    omega
  e := fun k hk j hj => by
    simp only [corePar, Int.toNat_natCast] at hk hj ⊢
    have h1 := offsets_last G (show k + 1 ≤ n by omega)
    have h2 := offsets_le G (show k ≤ k + 1 by omega) (show k + 1 ≤ n by omega)
    have hdg := degree_lt G hk
    have hd : (Graph.ofGraph G).degree k =
        (Graph.ofGraph G).offsets[k + 1]! - (Graph.ofGraph G).offsets[k]! := rfl
    rw [Bestcell.sAt_ints_nat (f := fun i => (Graph.ofGraph G).degree i) hk (by omega)] at hj
    simp only [Int.toNat_natCast] at hj
    rw [Bestcell.uAt_words hk, lr, bv64_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]
    have ho : ((((Graph.ofGraph G).offsets[k]! : Int) % ((2 ^ 64 : Nat) : Int)).toNat) =
        (Graph.ofGraph G).offsets[k]! := by
      omega
    rw [ho]
    have hq : (Graph.ofGraph G).offsets[k]! + j < G.neighbors.size := by omega
    have := neighbor_lt G hq
    rw [Bestcell.sAt_ints (show (Graph.ofGraph G).offsets[k]! + j < elen by omega) (inInt_bv32 _),
      hev _ hq, toInt_ir ⟨by omega, by omega⟩]
    omega

theorem rep_core {n : Nat} {G : Hex.SparseGraph n} {ev : Nat → Lib.Integers.int} {elen : Nat}
    {perm : Array Nat} {cap : Nat} (hnlt : n < 2147483648) (hsz : G.neighbors.size ≤ elen)
    (hel : elen < 2 ^ 61)
    (hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int))
    (hps : ∀ x < n, perm[x]! < n) :
    Sparse.IsautomSgCore.Rep (corePar G ev elen perm cap) G perm where
  hn := by simp [corePar]
  hdg := by simp [corePar]
  hv := fun k hk => by
    show Sparse.RefineSg.uAt 8 _ k = _
    rw [Bestcell.uAt_words hk]
    have h1 := offsets_last G (show k + 1 ≤ n by omega)
    have h2 := offsets_le G (show k ≤ k + 1 by omega) (show k + 1 ≤ n by omega)
    rw [lr, bv64_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]
    omega
  hd := fun k hk => by
    have := degree_lt G hk
    exact Bestcell.sAt_ints_nat (f := fun i => (Graph.ofGraph G).degree i) hk (by omega)
  he := fun k hk j hj => by
    show Sparse.RefineSg.sAt 4 _ _ = _
    have h1 := offsets_last G (show k + 1 ≤ n by omega)
    have h2 := offsets_le G (show k ≤ k + 1 by omega) (show k + 1 ≤ n by omega)
    have hd : (Graph.ofGraph G).degree k =
        (Graph.ofGraph G).offsets[k + 1]! - (Graph.ofGraph G).offsets[k]! := rfl
    have hq : (Graph.ofGraph G).offsets[k]! + j < G.neighbors.size := by omega
    have := neighbor_lt G hq
    rw [Bestcell.sAt_ints (show (Graph.ofGraph G).offsets[k]! + j < elen by omega) (inInt_bv32 _),
      hev _ hq, toInt_ir ⟨by omega, by omega⟩]
  hp := fun k hk => by
    have := hps k hk
    exact Bestcell.sAt_ints_nat (f := fun i => perm[i]!) hk (by omega)
  hperm := hps
  hoff := fun k hk => by
    have h2 := offsets_le G (show k ≤ k + 1 by omega) (show k + 1 ≤ n by omega)
    have hd : (Graph.ofGraph G).degree k =
        (Graph.ofGraph G).offsets[k + 1]! - (Graph.ofGraph G).offsets[k]! := rfl
    omega
  hnb := fun q hq => neighbor_lt G (Nat.lt_of_lt_of_le hq (offsets_last G (Nat.le_refl n)))

theorem fresh_core {marks : Nat → Int} {cap st : Nat} (hst : st ≤ 32000)
    (hb : ∀ i < cap, 0 ≤ marks i ∧ marks i ≤ st) :
    Sparse.IsautomSgCore.Fresh (coreSt marks cap st) := by
  have hv : (coreSt marks cap st).val = st := by
    show Sparse.RefineSg.sAt 4 _ 0 = _
    rw [Bestcell.sAt_ints (show 0 < 1 by omega) (inInt_bv32 _), toInt_ir ⟨by omega, by omega⟩]
  refine ⟨by omega, by omega, fun x => ?_⟩
  rw [hv]
  show ((Sparse.RefineSg.uAt 2 (Sparse.RefineSg.arr 2 marks cap) x : Nat) : Int) ≤ _
  by_cases hx : x < cap
  · have := hb x hx
    rw [uAt2_arr2 hx this.1 (by omega)]; omega
  · rw [uAt2_arr2_ge (by omega)]; omega

/-- The computation on the viewed arguments and the bytes: the model's run. -/
theorem run_core {n : Nat} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs} {bd : block}
    {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat} {ev : Nat → Lib.Integers.int}
    {bp : block} {pofs : ptrofs} {perm : Array Nat} {bm : block} {cap st : Nat}
    {marks : Nat → Int} {ins : List (List byte)} (hnlt : n < 2147483648) (helen : elen < 2 ^ 62)
    (hcap : cap < 2147483648)
    (hins : ins.map (·.map RefineCells.byteNat) = coreIns G ev elen perm marks cap st)
    (hdom : Sparse.IsautomSgCore.Dom (corePar G ev elen perm cap)) :
    Sparse.IsautomSgCore.spec.run (([.Vptr NI Ptrofs.zero] : List val) ++
        corePtrs bv vo bd dofs be eo elen bp pofs bm cap n |>.map Hybrid.Footprint.view) ins =
      some (.Vlong (lr (if (Sparse.IsautomSgCore.loop (corePar G ev elen perm cap)
          (corePar G ev elen perm cap).n 0 (coreSt marks cap st)).1 then 1 else 0)),
        (Sparse.IsautomSgCore.encode (corePar G ev elen perm cap)
          (Sparse.IsautomSgCore.loop (corePar G ev elen perm cap) (corePar G ev elen perm cap).n 0
            (coreSt marks cap st)).2
          (coreIns G ev elen perm marks cap st)).map (·.map RefineCells.natByte)) := by
  simp only [Sparse.IsautomSgCore.spec, Sparse.IsautomSgCore.callRun, corePtrs, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, Hybrid.Footprint.view, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  rw [show Sparse.RefineSg.byteNat = RefineCells.byteNat from rfl, hins,
    show (ir 0) = ir ((0 : Nat) : Int) from rfl,
    RefineCells.signed_ir (show (0 : Nat) < 2147483648 by omega), RefineCells.signed_ir hnlt,
    signed_lr' (a := (elen : Int)) (by omega) (by omega), signed_lr' (a := (cap : Int)) (by omega) (by omega)]
  simp only [Sparse.IsautomSgCore.onBytes, coreIns, Sparse.IsautomSgCore.decode]
  rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
  simp only [Sparse.IsautomSgCore.run]
  have hdom' := hdom
  simp only [corePar] at hdom'
  rw [if_pos hdom']
  rfl

/-! ## The precondition -/

/-- The struct's `val` as a one-`int` array. -/
theorem val_arr {m : mem} {st : Nat} (hl : Mem.load .Mint32 m NI (zOfInt 56) = some (.Vint (ir (st : Int))))
    (hia : IaPerm m) : ArrayAt m .Mint32 NI 56 (fun _ => .Vint (ir (st : Int))) 1 := by
  have e : elemOfs .Mint32 56 0 = zOfInt ((56 : Nat) : Int) := rfl
  refine ⟨by omega, by decide, fun i hi => ?_, fun i hi => ?_⟩
  · rw [show i = 0 by omega, e]; exact hl
  · rw [show i = 0 by omega, e]; exact hia.access (by decide) (by decide)

/-- The struct's fields and the arrays they point to give `IsautomSgCore.funSpec`'s
precondition, with the model's inputs `corePar` and `coreSt`. -/
theorem pre_core {m : mem} {n : Nat} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs}
    {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat}
    {ev : Nat → Lib.Integers.int} {bp : block} {pofs : ptrofs} {perm : Array Nat} {bm : block}
    {cap st : Nat} {marks : Nat → Int}
    (hf : IFieldsAt m (iaFields bv vo bd dofs be eo elen bp pofs bm cap n st)) (hia : IaPerm m)
    (hdist : [NI, bv, bd, be, bp, bm].Pairwise (· ≠ ·))
    (hn0 : 0 < n) (hnlt : n < 2147483648) (hnc : n ≤ cap) (hcap : cap < 2147483648)
    (hsz : G.neighbors.size ≤ elen) (he0 : 0 < elen) (hel : elen < 2 ^ 61)
    (hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int))
    (hps : ∀ x < n, perm[x]! < n)
    (hv : ArrayAt m .Mint64 bv (intOfZ (Ptrofs.unsigned vo)) (vVals G) n)
    (hd : ArrayAt m .Mint32 bd (intOfZ (Ptrofs.unsigned dofs)) (dVals G) n)
    (he : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (fun j => .Vint (ev j)) elen)
    (hp : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints perm) n)
    (hm : ArrayAt m .Mint16signed bm 0 (markVals marks) cap) :
    Sparse.IsautomSgCore.Pre [.Vptr NI Ptrofs.zero] m := by
  have hval := val_arr (hf (56, .Mint32, .Vint (ir (st : Int))) (by simp [iaFields])) hia
  obtain ⟨ins, hread, hins⟩ := readAll_core (G := G) (ev := ev) (perm := perm) hn0 he0
    (show 0 < cap by omega) hv hd he hp hm hval
  have hm' : ArrayAt m .Mint16signed bm (intOfZ (Ptrofs.unsigned Ptrofs.zero)) (markVals marks) cap := by
    rw [unsigned_zero_int]; exact hm
  have hval' : ArrayAt m .Mint32 NI (intOfZ (Ptrofs.unsigned valOfs)) (fun _ => .Vint (ir (st : Int))) 1 := by
    rw [valOfs_unsigned, intOfZ_zOfInt]; exact hval
  refine ⟨NI, _, _, ins, _, _, rfl, loadFields_core hf, locate_core (by omega) (by omega) hnlt, ?_, hread,
    run_core (bv := bv) (vo := vo) (bd := bd) (dofs := dofs) (be := be) (eo := eo) (bp := bp)
      (pofs := pofs) (bm := bm) hnlt (by omega) hcap hins
      (dom_core hn0 hnlt hnc hcap hsz hel hev hps), ?_⟩
  · simpa [coreLocs] using hdist
  · intro i l hl
    rcases i with _ | _ | _ | _ | _ | _ | i <;>
      simp only [coreLocs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        List.getElem?_nil, reduceCtorEq] at hl <;> subst hl
    · exact ⟨hv.aligned hn0, by have := hv.fits; push_cast; exact this, fun h => by cases h⟩
    · exact ⟨hd.aligned hn0, by have := hd.fits; push_cast; exact this, fun h => by cases h⟩
    · exact ⟨he.aligned he0, by have := he.fits; push_cast; exact this, fun h => by cases h⟩
    · exact ⟨hp.aligned hn0, by have := hp.fits; push_cast; exact this, fun h => by cases h⟩
    · exact ⟨hm'.aligned (by omega), by have := hm'.fits; push_cast; exact this,
        fun _ => hm'.rangePerm _ (by push_cast; rfl)⟩
    · exact ⟨hval'.aligned (by omega), by have := hval'.fits; push_cast; exact this,
        fun _ => hval'.rangePerm _ (by push_cast; rfl)⟩

/-! ## What the call leaves -/

theorem reset_val_pos (s : St) (h : 1 ≤ s.val) : 1 ≤ (Sparse.IsautomSgCore.reset s).val := by
  unfold Sparse.IsautomSgCore.reset; split <;> simp <;> omega

theorem loop_val_pos (P : Par) : ∀ (k i : Nat) (s : St), 1 ≤ s.val →
    1 ≤ (Sparse.IsautomSgCore.loop P k i s).2.val
  | 0, _, _, h => h
  | k + 1, i, s, h => by
    have hr : 1 ≤ (Sparse.IsautomSgCore.row P i s).2.val := by
      unfold Sparse.IsautomSgCore.row
      split
      · exact h
      · dsimp only
        split
        · exact h
        · exact reset_val_pos s h
    simp only [Sparse.IsautomSgCore.loop]
    split
    · rename_i s' e
      rw [e] at hr
      exact loop_val_pos P k (i + 1) s' hr
    · rename_i s' e
      rw [e] at hr
      exact hr

theorem markBytes_arr (mk : Nat → Nat) (hmk : ∀ i, mk i < 32768) (k : Nat) :
    Sparse.IsautomSgCore.markBytes mk k = Sparse.RefineSg.arr 2 (fun i => (mk i : Int)) k := by
  unfold Sparse.IsautomSgCore.markBytes Sparse.RefineSg.arr
  congr 1
  funext i
  dsimp only
  rw [NautyVerified.Sparse.RefineSg.SB.sBytes2 (v := (mk i : Int)) (by omega) (by have := hmk i; omega)]
  simp

/-- What the call of `isautom_sg_core` leaves: its result, the model's final marks in the marks
array and its final counter in the struct's `val` (a fresh state), and only the marks array and
the struct changed. -/
theorem post_core {m m' : mem} {v : val} {sg : Senv.t} {n : Nat} {G : Hex.SparseGraph n}
    {bv : block} {vo : ptrofs} {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat}
    {ev : Nat → Lib.Integers.int} {bp : block} {pofs : ptrofs} {perm : Array Nat} {bm : block}
    {cap st : Nat} {marks : Nat → Int}
    (hf : IFieldsAt m (iaFields bv vo bd dofs be eo elen bp pofs bm cap n st)) (hia : IaPerm m)
    (hn0 : 0 < n) (hnlt : n < 2147483648) (hnc : n ≤ cap) (hcap : cap < 2147483648)
    (hsz : G.neighbors.size ≤ elen) (he0 : 0 < elen) (hel : elen < 2 ^ 61)
    (hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int))
    (hps : ∀ x < n, perm[x]! < n)
    (hv : ArrayAt m .Mint64 bv (intOfZ (Ptrofs.unsigned vo)) (vVals G) n)
    (hd : ArrayAt m .Mint32 bd (intOfZ (Ptrofs.unsigned dofs)) (dVals G) n)
    (he : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (fun j => .Vint (ev j)) elen)
    (hp : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints perm) n)
    (hm : ArrayAt m .Mint16signed bm 0 (markVals marks) cap)
    (hst1 : 1 ≤ st) (hst : st ≤ 32000) (hb : ∀ i < cap, 0 ≤ marks i ∧ marks i ≤ st)
    (hcert : Sparse.IsautomSgCore.Cert sg [.Vptr NI Ptrofs.zero] m v m') :
    v = .Vlong (lr (if Hex.GraphIso.Nauty.Sparse.isautom (Graph.ofGraph G) perm then 1 else 0)) ∧
    ∃ s' : St, Sparse.IsautomSgCore.Fresh s' ∧ 1 ≤ s'.val ∧
      ArrayAt m' .Mint16signed bm 0 (markVals fun i => (s'.mark i : Int)) cap ∧
      Mem.load .Mint32 m' NI (zOfInt 56) = some (.Vint (ir s'.val)) ∧
      Unch m m' (fun z => z = bm ∨ z = NI) ∧ Alloc.KeepA m m' ∧
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) := by
  have hval := val_arr (hf (56, .Mint32, .Vint (ir (st : Int))) (by simp [iaFields])) hia
  obtain ⟨ins, hread, hins⟩ := readAll_core (G := G) (ev := ev) (perm := perm) hn0 he0
    (show 0 < cap by omega) hv hd he hp hm hval
  have hdom := dom_core (G := G) (ev := ev) (perm := perm) hn0 hnlt hnc hcap hsz hel hev hps
  have hrun := run_core (bv := bv) (vo := vo) (bd := bd) (dofs := dofs) (be := be) (eo := eo)
    (bp := bp) (pofs := pofs) (bm := bm) (st := st) hnlt (by omega) hcap hins hdom
  have hrep := rep_core (cap := cap) hnlt hsz hel hev hps
  have hfr := fresh_core hst hb
  have hrn : (corePar G ev elen perm cap).n = n := hrep.hn
  rw [hrn] at hrun
  obtain ⟨hres, hfr'⟩ := Sparse.IsautomSgCore.loop_isautom hrep _ hfr
  generalize hL : Sparse.IsautomSgCore.loop (corePar G ev elen perm cap) n 0 (coreSt marks cap st) = L at hrun hres hfr'
  have hv0 : (coreSt marks cap st).val = st := by
    show Sparse.RefineSg.sAt 4 _ 0 = _
    rw [Bestcell.sAt_ints (show 0 < 1 by omega) (inInt_bv32 _), toInt_ir ⟨by omega, by omega⟩]
  have hpos : 1 ≤ L.2.val := by
    rw [← hL]
    exact loop_val_pos _ _ _ _ (by rw [hv0]; omega)
  obtain ⟨m'', hsem, hsame⟩ := hcert
  cases hsem with
  | exec _ _ _ ptrs locs ins' res outs _ _ fetched located disjoint read ran written =>
  rw [loadFields_core hf] at fetched
  obtain rfl := Option.some.inj fetched
  rw [locate_core (by omega) (by omega) hnlt] at located
  obtain rfl := Option.some.inj located
  rw [hread] at read
  obtain rfl := Option.some.inj read
  rw [hrun] at ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ran)
  have d : Hybrid.Footprint.Disjoint (coreLocs bv vo bd dofs be eo elen bp pofs bm cap n) :=
    (List.pairwise_append.1 disjoint).2.1
  have hlb := fun p hp hw => (hsame.loadbytes _ _ _).trans
    (Hybrid.Footprint.writeAll_loadbytes written d p hp hw)
  have hacc : ∀ b c o, Mem.valid_access m c b o .Writable → Mem.valid_access m' c b o .Writable :=
    fun _ _ _ hv => hsame.valid_access.2
      ⟨fun z hz => (Hybrid.Footprint.writeAll_perm written _ _ _ _).1 (hv.1 z hz), hv.2⟩
  have hmk : ∀ i, L.2.mark i < 32768 := fun i => by have := hfr'.2.2 i; have := hfr'.2.1; omega
  -- the marks
  have hlm := hlb (⟨bm, Ptrofs.zero, 2 * cap, true, false⟩,
    (Sparse.IsautomSgCore.markBytes L.2.mark cap).map RefineCells.natByte)
    (by simp [coreLocs, Sparse.IsautomSgCore.encode, corePar]) rfl
  rw [show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, RefineCells.zofNat, List.map_map,
    markBytes_arr _ hmk] at hlm
  have hM' : ArrayAt m' .Mint16signed bm 0 (markVals fun i => (L.2.mark i : Int)) cap :=
    NautyVerified.Sparse.RefineSg.SB.array16_of_bytes (by
        rw [hlm]; congr 1)
      (fun i _ => ⟨by omega, by have := hmk i; omega⟩)
      (fun i hi => hacc _ _ _ (hm.writable i hi)) (by omega)
      (by have := hm.fits; have c2 : csize .Mint16signed = 2 := rfl; rw [c2] at this; simpa using this)
  -- the counter
  have hlv := hlb (⟨NI, valOfs, 4, true, false⟩,
    (Sparse.RefineSg.sBytes 4 L.2.val).map RefineCells.natByte)
    (by simp [coreLocs, Sparse.IsautomSgCore.encode, corePar]) rfl
  have hval' : ArrayAt m .Mint32 NI (intOfZ (Ptrofs.unsigned valOfs)) (fun _ => .Vint (ir (st : Int))) 1 := by
    rw [valOfs_unsigned, intOfZ_zOfInt]; exact hval
  have hV := arr32_after (f := fun _ => L.2.val) hval' (hacc _) (by
    rw [RefineCells.ints_one]; exact hlv)
  rw [valOfs_unsigned, intOfZ_zOfInt] at hV
  have hu : Unch m m'' (fun z => z = bm ∨ z = NI) := unch_writeAll written fun l hl hw => by
    simp only [coreLocs, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · cases hw
    · cases hw
    · cases hw
    · cases hw
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨by rw [hres], L.2, hfr', hpos, hM', hV.load 0 (by omega), Refine.Unch.same hu hsame,
    KeepA.same (keepA_writeAll written) hsame, fun z hz => ?_⟩
  have := Hybrid.Footprint.writeAll_valid written z hz
  unfold Mem.valid_block at this ⊢
  rw [hsame.next]; exact this

end NautyVerified.Proofs.Sparse.Isautom
