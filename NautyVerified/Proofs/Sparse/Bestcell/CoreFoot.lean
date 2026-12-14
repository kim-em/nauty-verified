import NautyVerified.Proofs.Sparse.Bestcell.Core
import NautyVerified.Proofs.Sparse.Bestcell.Agree
import NautyVerified.Proofs.Sparse.BestcellSgCore.Hex
import NautyVerified.Proofs.Sparse.RefineSg.C.EntryBytes
import NautyVerified.Proofs.Refine.CellsCall
import NautyVerified.Proofs.RefineCells.Entry

/-!
# The footprint premises of `bestcell_sg_core`

From the struct `nv_bcsg_arg` that `bestcell_sg` fills and the arrays it points to, the premises
of `Footprint.Sem BestcellSgCore.spec`: the loaded fields (`loadFields_core`), the regions
(`locate_core`), their bytes (`readAll_core`), the model's inputs (`inputs_core`: the decoded
`v`, `d`, `e`, `lab`, `ptn` are the graph's, `lab`'s and `ptn`'s), the computation
(`run_core`), and from an exit memory that agrees with the entry memory outside the four
written regions and holds a final state's arrays, the certificate (`cert_core`, by
`Footprint.sem_of_agrees`).
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Proofs.Refine NautyVerified.RefineCells.CB
open NautyVerified.Proofs.Set (longs)
open Hex.GraphIso.Nauty.Sparse (Graph)

local notation "NB" => Refine.Block.nvBcsgArg

set_option linter.unusedSimpArgs false

/-! ## The fields and the regions -/

/-- The fields `bestcell_sg_core` loads, in `BestcellSgCore.fields`' order. -/
def corePtrs (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs)
    (elen : Nat) (bl : block) (lofs : ptrofs) (bp : block) (pofs : ptrofs) (level n : Nat)
    (w : Fin 4 → block) : List val :=
  [.Vptr bv vo, .Vptr bd dofs, .Vptr be eo, .Vptr bl lofs, .Vptr bp pofs,
   .Vptr (w 0) Ptrofs.zero, .Vptr (w 1) Ptrofs.zero, .Vptr (w 2) Ptrofs.zero,
   .Vptr (w 3) Ptrofs.zero, .Vlong (lr elen), .Vint (ir level), .Vint (ir n)]

theorem loadFields_core {m : mem} {bv : block} {vo : ptrofs} {bd : block} {dofs : ptrofs}
    {be : block} {eo : ptrofs} {elen : Nat} {bl : block} {lofs : ptrofs} {bp : block}
    {pofs : ptrofs} {level n : Nat} {w : Fin 4 → block}
    (hf : BFieldsAt m (bcsgFields bv vo bd dofs be eo elen bl lofs bp pofs level n w)) :
    Hybrid.Footprint.loadFields m [.Vptr NB Ptrofs.zero] Sparse.BestcellSgCore.fields =
      some (corePtrs bv vo bd dofs be eo elen bl lofs bp pofs level n w) := by
  have g : ∀ o c v, (o, c, v) ∈ bcsgFields bv vo bd dofs be eo elen bl lofs bp pofs level n w →
      o < 2 ^ 64 →
      Mem.loadv c m (.Vptr NB (Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat o)))) =
        some v := fun o c v h ho => by
    simp only [Mem.loadv, unsigned_off ho]; exact hf _ h
  simp only [Sparse.BestcellSgCore.fields, Hybrid.Footprint.loadFields, List.getElem?_cons_zero]
  rw [g _ _ _ (by simp [bcsgFields]; rfl) (by decide), g _ _ _ (by simp [bcsgFields]; rfl) (by decide),
    g _ _ _ (by simp [bcsgFields]; rfl) (by decide), g _ _ _ (by simp [bcsgFields]; rfl) (by decide),
    g _ _ _ (by simp [bcsgFields]; rfl) (by decide), g _ _ _ (by simp [bcsgFields]; rfl) (by decide),
    g _ _ _ (by simp [bcsgFields]; rfl) (by decide), g _ _ _ (by simp [bcsgFields]; rfl) (by decide),
    g _ _ _ (by simp [bcsgFields]; rfl) (by decide), g _ _ _ (by simp [bcsgFields]; rfl) (by decide),
    g _ _ _ (by simp [bcsgFields]; rfl) (by decide), g _ _ _ (by simp [bcsgFields]; rfl) (by decide)]
  rfl

/-- The nine regions, as `locate` finds them. -/
def coreLocs (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs)
    (elen : Nat) (bl : block) (lofs : ptrofs) (bp : block) (pofs : ptrofs) (n : Nat)
    (w : Fin 4 → block) : List Hybrid.Footprint.Loc :=
  [⟨bv, vo, 8 * n, false, true⟩, ⟨bd, dofs, 4 * n, false, false⟩, ⟨be, eo, 4 * elen, false, false⟩,
   ⟨bl, lofs, 4 * n, false, false⟩, ⟨bp, pofs, 4 * n, false, false⟩] ++ wrs w n

theorem locate_core {bv : block} {vo : ptrofs} {bd : block} {dofs : ptrofs} {be : block}
    {eo : ptrofs} {elen : Nat} {bl : block} {lofs : ptrofs} {bp : block} {pofs : ptrofs}
    {level n : Nat} {w : Fin 4 → block} (helen : elen < 2 ^ 63) (hn : n < 2147483648) :
    Hybrid.Footprint.locate (([.Vptr NB Ptrofs.zero] : List val) ++
        corePtrs bv vo bd dofs be eo elen bl lofs bp pofs level n w)
      (Sparse.BestcellSgCore.spec.regions ((([.Vptr NB Ptrofs.zero] : List val) ++
        corePtrs bv vo bd dofs be eo elen bl lofs bp pofs level n w).map Hybrid.Footprint.view)) =
      some (coreLocs bv vo bd dofs be eo elen bl lofs bp pofs n w) := by
  have hl : (intOfZ (Int64.signed (lr (elen : Int)))).toNat = elen := by
    rw [signed_lr' (by omega) (by omega)]; rfl
  simp only [Sparse.BestcellSgCore.spec, Sparse.BestcellSgCore.regions, corePtrs, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, Hybrid.Footprint.view, Sparse.RefineSg.len,
    List.getElem?_cons_succ, List.getElem?_cons_zero, RefineCells.signed_ir hn, Int.toNat_natCast, hl]
  simp only [Hybrid.Footprint.locate, List.getElem?_cons_succ, List.getElem?_cons_zero, padd0,
    Option.map_some, coreLocs, wrs, List.cons_append, List.nil_append]

/-! ## The bytes -/

/-- The bytes `bestcell_sg_core` reads, decoded. -/
def coreIns {n : Nat} (G : Hex.SparseGraph n) (ev : Nat → Lib.Integers.int) (elen : Nat)
    (lab ptn : Array Nat) (W : Fin 4 → Nat → Lib.Integers.int) : List (List Nat) :=
  [RefineCells.words (fun i => bv64 (lr ((Graph.ofGraph G).offsets[i]! : Int))) n,
   RefineCells.ints (fun i => (bv32 (ir ((Graph.ofGraph G).degree i : Int))).toInt) n,
   RefineCells.ints (fun i => (bv32 (ev i)).toInt) elen,
   RefineCells.ints (fun i => (bv32 (ir (lab[i]! : Int))).toInt) n,
   RefineCells.ints (fun i => (bv32 (ir (ptn[i]! : Int))).toInt) n,
   RefineCells.ints (fun i => (bv32 (W 0 i)).toInt) n,
   RefineCells.ints (fun i => (bv32 (W 1 i)).toInt) n,
   RefineCells.ints (fun i => (bv32 (W 2 i)).toInt) n,
   RefineCells.ints (fun i => (bv32 (W 3 i)).toInt) n]

theorem readAll_core {m : mem} {n : Nat} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs}
    {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat}
    {ev : Nat → Lib.Integers.int} {bl : block} {lofs : ptrofs} {lab : Array Nat} {bp : block}
    {pofs : ptrofs} {ptn : Array Nat} {w : Fin 4 → block} {W : Fin 4 → Nat → Lib.Integers.int}
    (hn0 : 0 < n) (he0 : 0 < elen)
    (hv : ArrayAt m .Mint64 bv (intOfZ (Ptrofs.unsigned vo)) (vVals G) n)
    (hd : ArrayAt m .Mint32 bd (intOfZ (Ptrofs.unsigned dofs)) (dVals G) n)
    (he : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (fun j => .Vint (ev j)) elen)
    (hl : ArrayAt m .Mint32 bl (intOfZ (Ptrofs.unsigned lofs)) (ints lab) n)
    (hp : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n)
    (hw : ∀ k, ArrayAt m .Mint32 (w k) 0 (fun i => .Vint (W k i)) n) :
    ∃ ins, Hybrid.Footprint.readAll m (coreLocs bv vo bd dofs be eo elen bl lofs bp pofs n w) =
        some ins ∧ ins.map (·.map RefineCells.byteNat) = coreIns G ev elen lab ptn W := by
  obtain ⟨i8, r8, e8⟩ := readAll_cons32 (l := ⟨w 3, Ptrofs.zero, 4 * n, true, false⟩) (ls := [])
    rfl rfl (hw 3) hn0 rfl
  obtain ⟨i7, r7, e7⟩ := readAll_cons32 (l := ⟨w 2, Ptrofs.zero, 4 * n, true, false⟩) rfl rfl
    (hw 2) hn0 r8
  obtain ⟨i6, r6, e6⟩ := readAll_cons32 (l := ⟨w 1, Ptrofs.zero, 4 * n, true, false⟩) rfl rfl
    (hw 1) hn0 r7
  obtain ⟨i5, r5, e5⟩ := readAll_cons32 (l := ⟨w 0, Ptrofs.zero, 4 * n, true, false⟩) rfl rfl
    (hw 0) hn0 r6
  obtain ⟨i4, r4, e4⟩ := readAll_cons32 (l := ⟨bp, pofs, 4 * n, false, false⟩)
    (x := fun i => ir (ptn[i]! : Int)) rfl rfl hp hn0 r5
  obtain ⟨i3, r3, e3⟩ := readAll_cons32 (l := ⟨bl, lofs, 4 * n, false, false⟩)
    (x := fun i => ir (lab[i]! : Int)) rfl rfl hl hn0 r4
  obtain ⟨i2, r2, e2⟩ := readAll_cons32 (l := ⟨be, eo, 4 * elen, false, false⟩) rfl rfl he he0 r3
  obtain ⟨i1, r1, e1⟩ := readAll_cons32 (l := ⟨bd, dofs, 4 * n, false, false⟩)
    (x := fun i => ir ((Graph.ofGraph G).degree i : Int)) rfl rfl hd hn0 r2
  obtain ⟨i0, r0, e0⟩ := readAll_cons64 (l := ⟨bv, vo, 8 * n, false, true⟩)
    (x := fun i => lr ((Graph.ofGraph G).offsets[i]! : Int)) rfl rfl hv hn0 r1
  exact ⟨_, r0, by simp only [List.map_cons, List.map_nil, e0, e1, e2, e3, e4, e5, e6, e7, e8, coreIns]⟩

/-! ## The model's inputs -/

open NautyVerified.Sparse.BestcellSgCore (Par St Inputs)

/-- The model's read-only inputs, as `decode` reads them. -/
def corePar {n : Nat} (G : Hex.SparseGraph n) (ev : Nat → Lib.Integers.int) (elen level : Nat)
    (lab ptn : Array Nat) : Par :=
  { n := (n : Int).toNat, level := (level : Int), elen := (elen : Int).toNat,
    v := Sparse.RefineSg.uAt 8
      (RefineCells.words (fun i => bv64 (lr ((Graph.ofGraph G).offsets[i]! : Int))) n),
    d := Sparse.RefineSg.sAt 4
      (RefineCells.ints (fun i => (bv32 (ir ((Graph.ofGraph G).degree i : Int))).toInt) n),
    e := Sparse.RefineSg.sAt 4 (RefineCells.ints (fun i => (bv32 (ev i)).toInt) elen),
    lab := Sparse.RefineSg.sAt 4 (RefineCells.ints (fun i => (bv32 (ir (lab[i]! : Int))).toInt) n),
    ptn := Sparse.RefineSg.sAt 4 (RefineCells.ints (fun i => (bv32 (ir (ptn[i]! : Int))).toInt) n) }

/-- The model's entry state. -/
def coreSt (n : Nat) (W : Fin 4 → Nat → Lib.Integers.int) : St :=
  { w1 := Sparse.RefineSg.sAt 4 (RefineCells.ints (fun i => (bv32 (W 0 i)).toInt) n),
    w2 := Sparse.RefineSg.sAt 4 (RefineCells.ints (fun i => (bv32 (W 1 i)).toInt) n),
    w3 := Sparse.RefineSg.sAt 4 (RefineCells.ints (fun i => (bv32 (W 2 i)).toInt) n),
    w4 := Sparse.RefineSg.sAt 4 (RefineCells.ints (fun i => (bv32 (W 3 i)).toInt) n) }

theorem ir_toInt' (c : Lib.Integers.int) : ir (bv32 c).toInt = c := by
  rw [← intOfZ_Int_signed]; exact NautyVerified.Proofs.RefineCells.ir_signed c

theorem sAt_ints {f : Nat → Int} {n i : Nat} (hi : i < n) (h : InInt (f i)) :
    Sparse.RefineSg.sAt 4 (RefineCells.ints f n) i = f i := by
  rw [RefineSg.sAt4_eq]; exact intAt_ints hi h

theorem sAt_ints_nat {f : Nat → Nat} {n i : Nat} (hi : i < n) (h : f i < 2147483648) :
    Sparse.RefineSg.sAt 4 (RefineCells.ints (fun i => (bv32 (ir (f i : Int))).toInt) n) i =
      (f i : Int) := by
  rw [sAt_ints hi (inInt_bv32 _), toInt_ir ⟨by omega, by omega⟩]

theorem uAt_words {f : Nat → BitVec 64} {n i : Nat} (hi : i < n) :
    Sparse.RefineSg.uAt 8 (RefineCells.words f n) i = (f i).toNat := by
  unfold Sparse.RefineSg.uAt
  rw [RefineSg.le_eq, words_chunk hi, le_leBytes _ _ (by have := (f i).isLt; simpa using this)]

/-- The entry state holds the work arrays. -/
theorem rel_coreSt (n : Nat) (W : Fin 4 → Nat → Lib.Integers.int) :
    Rel n (fun i => .Vint (W 0 i)) (coreSt n W).w1 ∧ Rel n (fun i => .Vint (W 1 i)) (coreSt n W).w2 ∧
    Rel n (fun i => .Vint (W 2 i)) (coreSt n W).w3 ∧ Rel n (fun i => .Vint (W 3 i)) (coreSt n W).w4 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;>
    simp only [coreSt] <;> rw [sAt_ints hi (inInt_bv32 _), ir_toInt']

theorem inputs_core {n : Nat} {G : Hex.SparseGraph n} {ev : Nat → Lib.Integers.int} {elen : Nat}
    {lab ptn : Array Nat} {level : Nat} (hn0 : 0 < n) (hnlt : n < 1073741824)
    (hsz : G.neighbors.size ≤ elen) (hev : ∀ j < G.neighbors.size, ev j = ir ((Graph.ofGraph G).neighbor j : Int))
    (hfit : G.neighbors.size < 2 ^ 62)
    (hls : ∀ j < n, lab[j]! < n) (hlo : ∀ p < n, ∃ j < n, lab[j]! = p) (hps : ptn.size = n)
    (hpsm : ∀ x < n, ptn[x]! < 2147483648) (hlast : ptn[n - 1]! ≤ level) :
    Inputs G lab ptn level (corePar G ev elen level lab ptn) where
  n_eq := rfl
  level_eq := rfl
  n_pos := hn0
  n_lt := by omega
  vEq := fun k hk => by
    show Sparse.RefineSg.uAt 8 _ k = _
    rw [uAt_words hk]
    have h1 := offsets_last G (show k + 1 ≤ n by omega)
    have h2 := offsets_le G (show k ≤ k + 1 by omega) (show k + 1 ≤ n by omega)
    rw [lr, bv64_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]
    omega
  dEq := fun k hk => by
    have := degree_lt G hk
    exact sAt_ints_nat (f := fun i => (Graph.ofGraph G).degree i) hk (by omega)
  elen_ge := hsz
  eEq := fun j hj => by
    show Sparse.RefineSg.sAt 4 _ j = _
    have := neighbor_lt G hj
    rw [sAt_ints (show j < elen by omega) (inInt_bv32 _), hev j hj, toInt_ir ⟨by omega, by omega⟩]
  labEq := fun i hi => by
    have := hls i hi
    exact sAt_ints_nat (f := fun i => lab[i]!) hi (by omega)
  lab_lt := hls
  lab_onto := hlo
  ptn_size := hps
  ptnEq := fun i hi => sAt_ints_nat (f := fun i => ptn[i]!) hi (hpsm i hi)
  last := hlast

/-- The computation on the viewed arguments and the bytes: the model's run. -/
theorem run_core {n : Nat} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs} {bd : block}
    {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat} {ev : Nat → Lib.Integers.int}
    {bl : block} {lofs : ptrofs} {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat}
    {level : Nat} {w : Fin 4 → block} {W : Fin 4 → Nat → Lib.Integers.int}
    {ins : List (List byte)} (hnlt : n < 1073741824) (helen : elen < 2 ^ 62)
    (hlev : level < 2147483648)
    (hins : ins.map (·.map RefineCells.byteNat) = coreIns G ev elen lab ptn W) {r : Int} {sF : St}
    (hrun : Sparse.BestcellSgCore.run (corePar G ev elen level lab ptn) (coreSt n W) = some (r, sF)) :
    Sparse.BestcellSgCore.spec.run (([.Vptr NB Ptrofs.zero] : List val) ++
        corePtrs bv vo bd dofs be eo elen bl lofs bp pofs level n w |>.map Hybrid.Footprint.view) ins =
      some (.Vlong (lr r), (Sparse.BestcellSgCore.encode (corePar G ev elen level lab ptn) sF
        (coreIns G ev elen lab ptn W)).map (·.map RefineCells.natByte)) := by
  simp only [Sparse.BestcellSgCore.spec, Sparse.BestcellSgCore.callRun, corePtrs, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, Hybrid.Footprint.view, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  rw [show Sparse.RefineSg.byteNat = RefineCells.byteNat from rfl, hins,
    RefineCells.signed_ir hlev, RefineCells.signed_ir (show n < 2147483648 by omega),
    signed_lr' (by omega) (by omega)]
  simp only [Sparse.BestcellSgCore.onBytes, coreIns, Sparse.BestcellSgCore.decode]
  rw [ite_eq_left ⟨by omega, by omega⟩]
  change Option.map _ (Option.map (fun x : Int × St =>
      (x.1, Sparse.BestcellSgCore.encode (corePar G ev elen level lab ptn) x.2 _))
    (Sparse.BestcellSgCore.run (corePar G ev elen level lab ptn) (coreSt n W))) = _
  rw [hrun]
  rfl

/-! ## The certificate -/

theorem disjoint_core {bv : block} {vo : ptrofs} {bd : block} {dofs : ptrofs} {be : block}
    {eo : ptrofs} {elen : Nat} {bl : block} {lofs : ptrofs} {bp : block} {pofs : ptrofs} {n : Nat}
    {w : Fin 4 → block}
    (hd : [NB, bv, bd, be, bl, bp, w 0, w 1, w 2, w 3].Pairwise (· ≠ ·)) :
    Hybrid.Footprint.Disjoint (Hybrid.Footprint.fieldLocs [.Vptr NB Ptrofs.zero]
      Sparse.BestcellSgCore.spec.fields ++ coreLocs bv vo bd dofs be eo elen bl lofs bp pofs n w) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, ne_eq] at hd
  have s64 : size_chunk_nat .Mint64 = 8 := by decide
  have s32 : size_chunk_nat .Mint32 = 4 := by decide
  simp only [Hybrid.Footprint.Disjoint, Sparse.BestcellSgCore.spec, Sparse.BestcellSgCore.fields,
    Hybrid.Footprint.fieldLocs, List.getElem?_cons_zero, coreLocs, wrs,
    List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, s64, s32]
  repeat' apply And.intro
  all_goals first
    | (intro _ h; exact h.elim)
    | (left; dsimp only; intro h; simp [h] at hd; done)
    | (right; dsimp only
       try simp (disch := decide) only [unsigned_off, intOfZ_zOfInt]
       omega)

theorem cert_core {n : Nat} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs} {bd : block}
    {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat} {ev : Nat → Lib.Integers.int}
    {bl : block} {lofs : ptrofs} {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat}
    {level : Nat} {w : Fin 4 → block} {W : Fin 4 → Nat → Lib.Integers.int}
    {m m' : mem} {ins : List (List byte)} {r : Int} {sF : St} {sg : Senv.t}
    (hn0 : 0 < n) (hnlt : n < 1073741824) (helen : elen < 2 ^ 62)
    (hd : [NB, bv, bd, be, bl, bp, w 0, w 1, w 2, w 3].Pairwise (· ≠ ·))
    (hf : BFieldsAt m (bcsgFields bv vo bd dofs be eo elen bl lofs bp pofs level n w))
    (hw : ∀ k, ArrayAt m .Mint32 (w k) 0 (fun i => .Vint (W k i)) n)
    (hread : Hybrid.Footprint.readAll m (coreLocs bv vo bd dofs be eo elen bl lofs bp pofs n w) =
      some ins)
    (hran : Sparse.BestcellSgCore.spec.run (([.Vptr NB Ptrofs.zero] : List val) ++
        corePtrs bv vo bd dofs be eo elen bl lofs bp pofs level n w |>.map Hybrid.Footprint.view) ins =
      some (.Vlong (lr r), (Sparse.BestcellSgCore.encode (corePar G ev elen level lab ptn) sF
        (coreIns G ev elen lab ptn W)).map (·.map RefineCells.natByte)))
    (hag : Hybrid.Footprint.Agrees m (wrs w n) m')
    (h1 : ArrayAt m' .Mint32 (w 0) 0 (fun j => .Vint (ir (sF.w1 j))) n)
    (h2 : ArrayAt m' .Mint32 (w 1) 0 (fun j => .Vint (ir (sF.w2 j))) n)
    (h3 : ArrayAt m' .Mint32 (w 2) 0 (fun j => .Vint (ir (sF.w3 j))) n)
    (h4 : ArrayAt m' .Mint32 (w 3) 0 (fun j => .Vint (ir (sF.w4 j))) n) :
    NautyVerified.Sparse.BestcellSgCore.Cert sg [.Vptr NB Ptrofs.zero] m (.Vlong (lr r)) m' := by
  have hag' : Hybrid.Footprint.Agrees m (coreLocs bv vo bd dofs be eo elen bl lofs bp pofs n w) m' :=
    hag.widen fun b z ⟨l, hl, hw', hb, hz⟩ =>
      ⟨l, by simp only [coreLocs]; exact List.mem_append_right _ hl, hw', hb, hz⟩
  have ez : (0 : Int) = intOfZ (Ptrofs.unsigned Ptrofs.zero) := rfl
  rw [ez] at h1 h2 h3 h4 hw
  refine Hybrid.Footprint.sem_of_agrees (S := Sparse.BestcellSgCore.spec)
    (fun a ha => by simp at ha; subst ha; trivial) (loadFields_core hf)
    (locate_core (by omega) (by omega)) (disjoint_core hd) hread hran ?len ?wr hag' ?cont
  case len => simp [Sparse.BestcellSgCore.encode, coreLocs, wrs]
  case wr =>
    intro p hp hwr
    simp only [Sparse.BestcellSgCore.encode, coreLocs, wrs, corePar, List.map, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, List.getD, List.cons_append,
      List.nil_append] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (try simp at hwr)
    all_goals dsimp only
    all_goals refine ⟨by simp [RefineSg.arr4_eq, length_ints], ?_⟩
    · exact (region32 (hw 0) hn0).2.2 rfl
    · exact (region32 (hw 1) hn0).2.2 rfl
    · exact (region32 (hw 2) hn0).2.2 rfl
    · exact (region32 (hw 3) hn0).2.2 rfl
  case cont =>
    intro p hp hwr
    simp only [Sparse.BestcellSgCore.encode, coreLocs, wrs, corePar, List.map, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, List.getD, List.cons_append,
      List.nil_append] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (try simp at hwr)
    all_goals dsimp only
    · exact NautyVerified.Proofs.RefineCells.cont_int h1
    · exact NautyVerified.Proofs.RefineCells.cont_int h2
    · exact NautyVerified.Proofs.RefineCells.cont_int h3
    · exact NautyVerified.Proofs.RefineCells.cont_int h4

end NautyVerified.Proofs.Sparse.Bestcell
