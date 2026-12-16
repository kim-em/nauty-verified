import NautyVerified.Proofs.Bestcell.Agree
import NautyVerified.Proofs.Bestcell.CoreModel
import NautyVerified.Proofs.Bestcell.Core
import NautyVerified.Proofs.Refine.CellsCall
import NautyVerified.Proofs.RefineCells.Entry
import NautyVerified.Proofs.BestcellCore.FunSpec

/-!
# The footprint premises of `bestcell_core`

From the struct `nv_bc_arg` that `bestcell` fills and the arrays it points to, the premises of
`Footprint.Sem BestcellCore.spec`: the loaded fields (`loadFields_core`), the regions
(`locate_core`), their bytes (`readAll_core`), the model's run on the entry state with `workperm[0..n)` and `bucket[0..n)`
zeroed (`run_core`, by `BestcellCore.run_final`), and from an exit memory that agrees with the entry memory outside
the written regions and holds the model's final arrays, the certificate (`cert_core`, by
`Footprint.sem_of_agrees`).
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Refine NautyVerified.RefineCells.CB
open NautyVerified.RefineCells (byteNat natByte ints words leBytes intBytes intAt wordAt)
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Graph (GraphAt)
open Hex.GraphIso.Nauty (VSet Ctx)

local notation "N" => Block.nvCellsArg

set_option linter.unusedSimpArgs false

/-! ## The fields and the regions -/

/-- The fields `bestcell_core` loads, in `BestcellCore.fields`' order. -/
def corePtrs (n : Nat) (bg : block) (gofs : ptrofs) (bl : block) (lofs : ptrofs) (bp : block)
    (pofs : ptrofs) (level M : Nat) (bP bS bB : block) : List val :=
  [.Vptr bg gofs, .Vptr bl lofs, .Vptr bp pofs, .Vptr bP Ptrofs.zero, .Vptr bS Ptrofs.zero,
   .Vptr bB Ptrofs.zero, .Vint (ir level), .Vint (ir M), .Vint (ir n)]

theorem loadFields_core {m : mem} {n : Nat} {bg : block} {gofs : ptrofs} {bl : block}
    {lofs : ptrofs} {bp : block} {pofs : ptrofs} {level M : Nat} {bP bS bB : block}
    (hf : FieldsAt m (bcFields n bg gofs bl lofs bp pofs level M bP bS bB)) :
    Hybrid.Footprint.loadFields m [.Vptr N Ptrofs.zero] BestcellCore.fields =
      some (corePtrs n bg gofs bl lofs bp pofs level M bP bS bB) := by
  have g : ∀ o c v, (o, c, v) ∈ bcFields n bg gofs bl lofs bp pofs level M bP bS bB → o < 2 ^ 64 →
      Mem.loadv c m (.Vptr N (Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat o)))) =
        some v := fun o c v h ho => by
    simp only [Mem.loadv, unsigned_off ho]; exact hf _ h
  simp only [BestcellCore.fields, Hybrid.Footprint.loadFields, List.getElem?_cons_zero]
  rw [g _ _ _ (by simp [bcFields]; rfl) (by decide), g _ _ _ (by simp [bcFields]; rfl) (by decide),
    g _ _ _ (by simp [bcFields]; rfl) (by decide), g _ _ _ (by simp [bcFields]; rfl) (by decide),
    g _ _ _ (by simp [bcFields]; rfl) (by decide), g _ _ _ (by simp [bcFields]; rfl) (by decide),
    g _ _ _ (by simp [bcFields]; rfl) (by decide), g _ _ _ (by simp [bcFields]; rfl) (by decide),
    g _ _ _ (by simp [bcFields]; rfl) (by decide)]
  rfl

/-- The six regions, as `locate` finds them. -/
def coreLocs (n M : Nat) (bg : block) (gofs : ptrofs) (bl : block) (lofs : ptrofs) (bp : block)
    (pofs : ptrofs) (bP bS bB : block) : List Hybrid.Footprint.Loc :=
  [⟨bg, gofs, 8 * M * n, false, true⟩, ⟨bl, lofs, 4 * n, false, false⟩,
   ⟨bp, pofs, 4 * n, false, false⟩, ⟨bP, Ptrofs.zero, 4 * n, true, false⟩,
   ⟨bS, Ptrofs.zero, 8 * M, true, true⟩, ⟨bB, Ptrofs.zero, 4 * n, true, false⟩]

theorem locate_core {n : Nat} {bg : block} {gofs : ptrofs} {bl : block} {lofs : ptrofs}
    {bp : block} {pofs : ptrofs} {level M : Nat} {bP bS bB : block} (hM : M < 2147483648)
    (hn : n < 2147483648) :
    Hybrid.Footprint.locate (([.Vptr N Ptrofs.zero] : List val) ++
        corePtrs n bg gofs bl lofs bp pofs level M bP bS bB)
      (BestcellCore.spec.regions ((([.Vptr N Ptrofs.zero] : List val) ++
        corePtrs n bg gofs bl lofs bp pofs level M bP bS bB).map Hybrid.Footprint.view)) =
      some (coreLocs n M bg gofs bl lofs bp pofs bP bS bB) := by
  simp only [BestcellCore.spec, BestcellCore.regions, corePtrs, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, Hybrid.Footprint.view, RefineCells.len, List.getElem?_cons_succ,
    List.getElem?_cons_zero, signed_ir hM, signed_ir hn, Int.toNat_natCast]
  simp only [Hybrid.Footprint.locate, List.getElem?_cons_succ, List.getElem?_cons_zero, padd0,
    Option.map_some, coreLocs]

/-! ## The bytes -/

/-- The bytes `bestcell_core` reads, decoded. -/
def coreIns (n M : Nat) (gw : Nat → Lib.Integers.int64) (lab ptn : Array Nat)
    (wpi : Nat → Lib.Integers.int) (wsw : Nat → Lib.Integers.int64) (bi : Nat → Lib.Integers.int) :
    List (List Nat) :=
  [words (fun i => bv64 (gw i)) (M * n),
   ints (fun i => (bv32 (ir (lab[i]! : Int))).toInt) n,
   ints (fun i => (bv32 (ir (ptn[i]! : Int))).toInt) n,
   ints (fun i => (bv32 (wpi i)).toInt) n,
   words (fun i => bv64 (wsw i)) M,
   ints (fun i => (bv32 (bi i)).toInt) n]

theorem readAll_core {m : mem} {n : Nat} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {grows : Array (VSet n)} {bl : block} {lofs : ptrofs}
    {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {M : Nat} {bP bS bB : block}
    {wpi : Nat → Lib.Integers.int} {wsw : Nat → Lib.Integers.int64} {bi : Nat → Lib.Integers.int}
    (hn0 : 0 < n) (hM1 : 0 < M)
    (hg : GraphAt m bg gofs gw grows M)
    (hl : ArrayAt m .Mint32 bl (intOfZ (Ptrofs.unsigned lofs)) (ints lab) n)
    (hp : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n)
    (hw : ArrayAt m .Mint32 bP 0 (fun i => .Vint (wpi i)) n)
    (hs : ArrayAt m .Mint64 bS 0 (longs wsw) M)
    (hb : ArrayAt m .Mint32 bB 0 (fun i => .Vint (bi i)) n) :
    ∃ ins, Hybrid.Footprint.readAll m (coreLocs n M bg gofs bl lofs bp pofs bP bS bB) = some ins ∧
      ins.map (·.map byteNat) = coreIns n M gw lab ptn wpi wsw bi := by
  obtain ⟨i5, r5, e5⟩ := readAll_cons32 (l := ⟨bB, Ptrofs.zero, 4 * n, true, false⟩) (ls := [])
    rfl rfl hb hn0 rfl
  obtain ⟨i4, r4, e4⟩ := readAll_cons64 (l := ⟨bS, Ptrofs.zero, 8 * M, true, true⟩) rfl rfl hs hM1 r5
  obtain ⟨i3, r3, e3⟩ := readAll_cons32 (l := ⟨bP, Ptrofs.zero, 4 * n, true, false⟩) rfl rfl hw hn0 r4
  obtain ⟨i2, r2, e2⟩ := readAll_cons32 (l := ⟨bp, pofs, 4 * n, false, false⟩) rfl rfl hp hn0 r3
  obtain ⟨i1, r1, e1⟩ := readAll_cons32 (l := ⟨bl, lofs, 4 * n, false, false⟩) rfl rfl hl hn0 r2
  obtain ⟨i0, r0, e0⟩ := readAll_cons64 (l := ⟨bg, gofs, 8 * M * n, false, true⟩) (k := M * n)
    (Nat.mul_assoc _ _ _) rfl hg.arr (Nat.mul_pos hM1 hn0) r1
  exact ⟨_, r0, by simp only [List.map_cons, List.map_nil, e0, e1, e2, e3, e4, e5, coreIns]⟩

/-! ## The model's run -/

open NautyVerified.BestcellCore (Par St Inputs)

/-- The model's read-only inputs. -/
def corePar (n M level : Nat) (gw : Nat → Lib.Integers.int64) (lab ptn : Array Nat) : Par :=
  { n := n, m := M, level := level, g := wordAt (words (fun i => bv64 (gw i)) (M * n)),
    lab := intAt (ints (fun i => (bv32 (ir (lab[i]! : Int))).toInt) n),
    ptn := intAt (ints (fun i => (bv32 (ir (ptn[i]! : Int))).toInt) n) }

/-- The model's entry state. -/
def coreSt (n M : Nat) (wpi : Nat → Lib.Integers.int) (wsw : Nat → Lib.Integers.int64)
    (bi : Nat → Lib.Integers.int) : St :=
  { workperm := intAt (ints (fun i => (bv32 (wpi i)).toInt) n),
    workset := wordAt (words (fun i => bv64 (wsw i)) M),
    bucket := intAt (ints (fun i => (bv32 (bi i)).toInt) n) }

theorem ir_toInt' (c : Lib.Integers.int) : ir (bv32 c).toInt = c := by
  rw [← intOfZ_Int_signed]; exact NautyVerified.Proofs.RefineCells.ir_signed c

theorem inputs_core {m : mem} {n : Nat} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {grows : Array (VSet n)} {lab ptn : Array Nat} {level M : Nat}
    (hg : GraphAt m bg gofs gw grows M) (hn0 : 0 < n) (hnlt : n < 1073741824) (hMlt : M < 33554432)
    (hnM : n ≤ 64 * M) (hls : ∀ j < n, lab[j]! < n) (hps : ptn.size = n)
    (hpsm : ∀ x < n, ptn[x]! < 2147483648) (hlast : ptn[n - 1]! ≤ level) :
    Inputs (⟨grows⟩ : Ctx n) lab ptn level (corePar n M level gw lab ptn) where
  n_eq := rfl
  level_eq := rfl
  n_pos := hn0
  n_le := hnM
  m_lt := by show 64 * M < 2 ^ 31; omega
  rows := fun v hv => Graph.setRep_congr (hg.rep v hv) fun k hk => by
    simp only [BestcellCore.row, corePar] at hk ⊢
    have h1 := Nat.mul_le_mul_left M (show v + 1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1
    rw [Nat.mul_comm v M, wordAt_words (by omega)]
  labEq := fun i hi => by
    have := hls i hi
    show intAt _ i = _
    rw [intAt_ints hi (by rw [toInt_ir ⟨by omega, by omega⟩]; omega), toInt_ir ⟨by omega, by omega⟩]
  lab_lt := hls
  ptn_size := hps
  ptnEq := fun i hi => by
    have := hpsm i hi
    show intAt _ i = _
    rw [intAt_ints hi (by rw [toInt_ir ⟨by omega, by omega⟩]; omega), toInt_ir ⟨by omega, by omega⟩]
  last := hlast

/-- The computation on the viewed arguments and the bytes: the model's run. -/
theorem run_core {n : Nat} {bg : block} {gofs : ptrofs} {bl : block} {lofs : ptrofs}
    {bp : block} {pofs : ptrofs} {level M : Nat} {bP bS bB : block}
    {gw : Nat → Lib.Integers.int64} {lab ptn : Array Nat}
    {wpi : Nat → Lib.Integers.int} {wsw : Nat → Lib.Integers.int64} {bi : Nat → Lib.Integers.int}
    {ins : List (List byte)} (hnlt : n < 1073741824) (hMlt : M < 33554432) (hlev : level < 2147483648)
    (hins : ins.map (·.map byteNat) = coreIns n M gw lab ptn wpi wsw bi) {r : Int} {sF : St}
    (hrun : BestcellCore.run (corePar n M level gw lab ptn)
      (BestcellCore.zeroWB n (coreSt n M wpi wsw bi)) = some (r, sF)) :
    BestcellCore.spec.run (([.Vptr N Ptrofs.zero] : List val) ++
        corePtrs n bg gofs bl lofs bp pofs level M bP bS bB |>.map Hybrid.Footprint.view) ins =
      some (.Vlong (lr r), (BestcellCore.encode (corePar n M level gw lab ptn) sF
        (coreIns n M gw lab ptn wpi wsw bi)).map (·.map natByte)) := by
  simp only [BestcellCore.spec, BestcellCore.callRun, corePtrs, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, Hybrid.Footprint.view, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [hins, signed_ir hlev, signed_ir (show M < 2147483648 by omega),
    signed_ir (show n < 2147483648 by omega)]
  simp only [BestcellCore.onBytesZ, coreIns, BestcellCore.decode]
  rw [if_pos ⟨by omega, by omega⟩]
  change Option.map _ (Option.map (fun x : Int × St => (x.1, BestcellCore.encode (corePar n M level gw lab ptn) x.2 _))
    (BestcellCore.run (corePar n M level gw lab ptn)
      (BestcellCore.zeroWB n (coreSt n M wpi wsw bi)))) = _
  rw [hrun]
  rfl

/-! ## The certificate -/

theorem disjoint_core {n M : Nat} {bg : block} {gofs : ptrofs} {bl : block} {lofs : ptrofs}
    {bp : block} {pofs : ptrofs} {bP bS bB : block}
    (hd : [N, bg, bl, bp, bP, bS, bB].Pairwise (· ≠ ·)) :
    Hybrid.Footprint.Disjoint (Hybrid.Footprint.fieldLocs [.Vptr N Ptrofs.zero] BestcellCore.spec.fields ++
      coreLocs n M bg gofs bl lofs bp pofs bP bS bB) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, ne_eq] at hd
  have s64 : size_chunk_nat .Mint64 = 8 := by decide
  have s32 : size_chunk_nat .Mint32 = 4 := by decide
  simp only [Hybrid.Footprint.Disjoint, BestcellCore.spec, BestcellCore.fields,
    Hybrid.Footprint.fieldLocs, List.getElem?_cons_zero, coreLocs,
    List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, s64, s32]
  repeat' apply And.intro
  all_goals first
    | (intro _ h; exact h.elim)
    | (left; dsimp only; intro h; simp [h] at hd; done)
    | (right; dsimp only
       try simp (disch := decide) only [unsigned_off, intOfZ_zOfInt]
       omega)

theorem cert_core {n : Nat} {bg : block} {gofs : ptrofs} {bl : block} {lofs : ptrofs}
    {bp : block} {pofs : ptrofs} {level M : Nat} {bP bS bB : block}
    {gw : Nat → Lib.Integers.int64} {lab ptn : Array Nat}
    {wpi : Nat → Lib.Integers.int} {wsw : Nat → Lib.Integers.int64} {bi : Nat → Lib.Integers.int}
    {m m' : mem} {ins : List (List byte)} {r : Int} {sF : St} {sg : Senv.t}
    (hn0 : 0 < n) (hnlt : n < 1073741824) (hM1 : 0 < M) (hMlt : M < 33554432)
    (hd : [N, bg, bl, bp, bP, bS, bB].Pairwise (· ≠ ·))
    (hf : FieldsAt m (bcFields n bg gofs bl lofs bp pofs level M bP bS bB))
    (hw : ArrayAt m .Mint32 bP 0 (fun i => .Vint (wpi i)) n)
    (hs : ArrayAt m .Mint64 bS 0 (longs wsw) M)
    (hb : ArrayAt m .Mint32 bB 0 (fun i => .Vint (bi i)) n)
    (hread : Hybrid.Footprint.readAll m (coreLocs n M bg gofs bl lofs bp pofs bP bS bB) = some ins)
    (hran : BestcellCore.spec.run (([.Vptr N Ptrofs.zero] : List val) ++
        corePtrs n bg gofs bl lofs bp pofs level M bP bS bB |>.map Hybrid.Footprint.view) ins =
      some (.Vlong (lr r), (BestcellCore.encode (corePar n M level gw lab ptn) sF
        (coreIns n M gw lab ptn wpi wsw bi)).map (·.map natByte)))
    (hag : Hybrid.Footprint.Agrees m (coreLocs n M bg gofs bl lofs bp pofs bP bS bB) m')
    (hwF : ArrayAt m' .Mint32 bP (intOfZ (Ptrofs.unsigned Ptrofs.zero))
      (fun j => .Vint (ir (sF.workperm j))) n)
    (hsF : Mem.loadbytes m' bS (Ptrofs.unsigned Ptrofs.zero) (ZArith.BinInt.Z.of_nat (8 * M)) =
      some (((words sF.workset M).map natByte).map .Byte))
    (hbF : ArrayAt m' .Mint32 bB (intOfZ (Ptrofs.unsigned Ptrofs.zero))
      (fun j => .Vint (ir (sF.bucket j))) n) :
    BestcellCore.Cert sg [.Vptr N Ptrofs.zero] m (.Vlong (lr r)) m' := by
  refine Hybrid.Footprint.sem_of_agrees (S := BestcellCore.spec)
    (fun a ha => by simp at ha; subst ha; trivial) (loadFields_core hf)
    (locate_core (by omega) (by omega)) (disjoint_core hd) hread hran ?len ?wr hag ?cont
  case len => simp [BestcellCore.encode, coreLocs]
  case wr =>
    intro p hp hwr
    simp only [BestcellCore.encode, coreLocs, corePar, List.map, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, List.getD] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (try simp at hwr)
    all_goals dsimp only
    all_goals refine ⟨by simp [length_ints, length_words], ?_⟩
    · exact (region32 (ofs := Ptrofs.zero) hw hn0).2.2 rfl
    · exact (region64 (ofs := Ptrofs.zero) (wr := true) hs hM1).2.2 rfl
    · exact (region32 (ofs := Ptrofs.zero) hb hn0).2.2 rfl
  case cont =>
    intro p hp hwr
    simp only [BestcellCore.encode, coreLocs, corePar, List.map, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, List.getD] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (try simp at hwr)
    · exact NautyVerified.Proofs.RefineCells.cont_int hwF
    · exact hsF
    · exact NautyVerified.Proofs.RefineCells.cont_int hbF

end NautyVerified.Proofs.Bestcell
