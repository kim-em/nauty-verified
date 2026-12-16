import Track4.Sp.Fn.T3Targetcell.Plumb
import Track4.Sp.Fn.T3Targetcell.PureFacts
import Track4.Shared.Fn.T3Refine.Entry
import Track4.Shared.Fn.T3Refine.Plumb

/-!
# `t3s_targetcell`'s fast entry: the contract's memory as the body's (composition, agent SC)

From `TargetcellSgC`'s precondition and the guard's `GuardMemS n` (the four work blocks hold at
least `n` entries), the memory at H is `Body (sP …) ⟨w1, w2, w3, w4⟩ fr` (`State.lean`):

* the reservation's 152 bytes: the caller's 104 (into `Other`) and the six push slots;
* the three stack `int`s (`ArgCells`), `lab`/`ptn` (`PartAt`), the graph's fields and arrays
  (`SgAt`; `nde`, `nv`, `w` and the lengths into `Other`);
* nausparse.c's four work blocks, whole (`DynBlock`/`HitsAt`/`DynBlock16`, cut at their
  capacity, the empty tails into `Other`), the eight statics the routine reads (`SnPtrs`), the six
  others and the two mark arrays (`Other`), the heap and `R` (`Other`).

`sc_fx` gives the run's fixed facts `Fx`, `sc_inputs` the model's `Inputs`.
-/

namespace Track3.SpTargetcell

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt arrInt cell_of_owned owned_of_cell)
open Track4.NautyState (Region setF sepList DynBlock PartAt PartOk ArgInt TBounds)
open Track4.SparseDispatch
open Track3.Refine (pr_foc' dyn_cap cell8_nat)
open Hex.GraphIso.Nauty.Sparse (Graph)

/-! ## nausparse.c's statics -/

/-- The six statics the routine does not read. -/
def SnRest (b : NausparseF → Int) : Mem 64 → Prop :=
  cell 8 0x4343b0#64 (b .snworkSz) ⋆ (cell 8 0x4343b8#64 (b .snwork) ⋆
    (cell 8 0x434400#64 (b .vmark2Sz) ⋆ (cell 8 0x434408#64 (b .vmark2) ⋆
      (cell 8 0x434410#64 (b .vmark1Sz) ⋆ cell 8 0x434418#64 (b .vmark1)))))

theorem sn_At (b : NausparseF → Int) : nausparseR.At b =
    cell 8 0x4343b0#64 (b .snworkSz) ⋆ (cell 8 0x4343b8#64 (b .snwork) ⋆
    (cell 8 0x4343c0#64 (b .work4Sz) ⋆ (cell 8 0x4343c8#64 (b .work4) ⋆
    (cell 8 0x4343d0#64 (b .work3Sz) ⋆ (cell 8 0x4343d8#64 (b .work3) ⋆
    (cell 8 0x4343e0#64 (b .work2Sz) ⋆ (cell 8 0x4343e8#64 (b .work2) ⋆
    (cell 8 0x4343f0#64 (b .work1Sz) ⋆ (cell 8 0x4343f8#64 (b .work1) ⋆
    (cell 8 0x434400#64 (b .vmark2Sz) ⋆ (cell 8 0x434408#64 (b .vmark2) ⋆
    (cell 8 0x434410#64 (b .vmark1Sz) ⋆ (cell 8 0x434418#64 (b .vmark1) ⋆ emp))))))))))))) := by
  simp only [Region.At, Region.cells, nausparseR, NausparseF.all, List.map, sepList,
    NausparseF.width, NausparseF.off, nausparseBase, BitVec.reduceOfNat, BitVec.reduceAdd]

theorem sn_split (b : NausparseF → Int) : nausparseR.At b = SnRest b ⋆
    (cell 8 0x4343c0#64 (b .work4Sz) ⋆ cell 8 0x4343c8#64 (b .work4) ⋆
     cell 8 0x4343d0#64 (b .work3Sz) ⋆ cell 8 0x4343d8#64 (b .work3) ⋆
     cell 8 0x4343e0#64 (b .work2Sz) ⋆ cell 8 0x4343e8#64 (b .work2) ⋆
     cell 8 0x4343f0#64 (b .work1Sz) ⋆ cell 8 0x4343f8#64 (b .work1)) := by
  rw [sn_At, SnRest, sep_emp]; ac_rfl

/-- The four work blocks at the fast path: at least `n` entries each, nonempty, not wrapping. -/
structure SnOk (n : Nat) (b : NausparseF → Int) : Prop where
  c1 : (n : Int) ≤ b .work1Sz
  c2 : (n : Int) ≤ b .work2Sz
  c3 : (n : Int) ≤ b .work3Sz
  c4 : (n : Int) ≤ b .work4Sz
  p1 : 0 ≤ b .work1
  p2 : 0 ≤ b .work2
  p3 : 0 ≤ b .work3
  p4 : 0 ≤ b .work4
  e1 : b .work1 + 4 * (b .work1Sz).toNat ≤ 2 ^ 47
  e2 : b .work2 + 4 * (b .work2Sz).toNat ≤ 2 ^ 47
  e3 : b .work3 + 4 * (b .work3Sz).toNat ≤ 2 ^ 47
  e4 : b .work4 + 4 * (b .work4Sz).toNat ≤ 2 ^ 47

/-! ## The body's parameters at the entry -/

/-- The graph's fields the routine does not read. -/
def SgRest {n : Nat} (sg : BitVec 64) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  cell 8 sg (G.neighbors.size : Int) ⋆ (cell 4 (sg + 16) n ⋆ (Owned 4 (sg + 20) ⋆
    (cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48))))

/-- The empty tails of the three `DynBlock`s cut at their capacity. -/
def Tails3 (b : NausparseF → Int) : Mem 64 → Prop :=
  Owned (4 * ((b .work1Sz).toNat - (b .work1Sz).toNat))
      (cellAddr 4 (BitVec.ofInt 64 (b .work1)) (b .work1Sz).toNat) ⋆
    (Owned (4 * ((b .work2Sz).toNat - (b .work2Sz).toNat))
      (cellAddr 4 (BitVec.ofInt 64 (b .work2)) (b .work2Sz).toNat) ⋆
    Owned (4 * ((b .work4Sz).toNat - (b .work4Sz).toNat))
      (cellAddr 4 (BitVec.ofInt 64 (b .work4)) (b .work4Sz).toNat))

/-- `Other`: the caller's part of the reservation, the other statics and the mark arrays, the
graph's other fields, the tails, the heap and the contract's frame `R`. -/
def sOther {n : Nat} (r sg : BitVec 64) (G : Hex.SparseGraph n) (b : NausparseF → Int)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 104 (r - 152#64) ⋆ (SnRest b ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
    (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ (SgRest sg G ⋆ (Tails3 b ⋆ (HeapS ⋆ R))))))

/-- The body's parameters (a record literal). -/
def sP {n : Nat} (G : Hex.SparseGraph n) (M level tcLevel : Nat) (hint : Int) (r : BitVec 64)
    (ra : Int64) (sg : BitVec 64) (L : SgLoc) (pl pp : BitVec 64) (labv ptnv : Array Nat)
    (b : NausparseF → Int) (vH vM vN : BitVec 64) (R : Mem 64 → Prop) : TP :=
  { n := n, M := M, level := level, tcLevel := tcLevel, hint := hint, r := r, ra := ra, sg := sg,
    pv := L.v, pd := L.d, pe := L.e, nde := G.neighbors.size,
    vv := fun i => (Graph.ofGraph G).offsets[i]!,
    dv := fun i => ((Graph.ofGraph G).degree i : Int),
    ev := fun j => ((Graph.ofGraph G).neighbor j : Int),
    pl := pl, pp := pp, lab := arrInt labv, ptn := arrInt ptnv,
    w1 := BitVec.ofInt 64 (b .work1), w2 := BitVec.ofInt 64 (b .work2),
    w3 := BitVec.ofInt 64 (b .work3), w4 := BitVec.ofInt 64 (b .work4),
    c1 := (b .work1Sz).toNat, c2 := (b .work2Sz).toNat, c3 := (b .work3Sz).toNat,
    c4 := (b .work4Sz).toNat, vH := vH, vM := vM, vN := vN, Other := sOther r sg G b R }

/-- The contract's 152 bytes: the caller's 104 and the six push slots. -/
theorem sreserve_split (r : BitVec 64) :
    Reserve targetcellSgD r = Owned 104 (r - 152#64) ⋆ Owned 48 (r - 48#64) := by
  have h1 := Owned.split 104 48 (r - 152#64) (by omega)
  have e : r - 152#64 + BitVec.ofNat 64 104 = r - 48#64 := by bv_omega
  rw [show (104 + 48 : Nat) = 152 from rfl, e] at h1
  exact h1

/-- The guard's reading (`GuardMemS`) of the statics `nausparseR.At b` holds. -/
theorem sc_caps {n : Nat} {b : NausparseF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ nausparseR.At b ⋆ F) (h1 : 0 ≤ b .work1Sz ∧ b .work1Sz < 2 ^ 64)
    (h2 : 0 ≤ b .work2Sz ∧ b .work2Sz < 2 ^ 64) (h3 : 0 ≤ b .work3Sz ∧ b .work3Sz < 2 ^ 64)
    (h4 : 0 ≤ b .work4Sz ∧ b .work4Sz < 2 ^ 64) (hg : GuardMemS n m) :
    (n : Int) ≤ b .work1Sz ∧ (n : Int) ≤ b .work2Sz ∧ (n : Int) ≤ b .work3Sz ∧
      (n : Int) ≤ b .work4Sz := by
  obtain ⟨z1, z2, z3, z4, l1, l2, l3, l4, g1, g2, g3, g4⟩ := hg
  have e1 := nausparseR.loadInt h .work1Sz (by decide)
  have e2 := nausparseR.loadInt h .work2Sz (by decide)
  have e3 := nausparseR.loadInt h .work3Sz (by decide)
  have e4 := nausparseR.loadInt h .work4Sz (by decide)
  rw [show nausparseR.addr .work1Sz = work1SzA by decide,
    show nausparseR.width .work1Sz = 8 from rfl, l1, ofBytes_toBytes] at e1
  rw [show nausparseR.addr .work2Sz = work2SzA by decide,
    show nausparseR.width .work2Sz = 8 from rfl, l2, ofBytes_toBytes] at e2
  rw [show nausparseR.addr .work3Sz = work3SzA by decide,
    show nausparseR.width .work3Sz = 8 from rfl, l3, ofBytes_toBytes] at e3
  rw [show nausparseR.addr .work4Sz = work4SzA by decide,
    show nausparseR.width .work4Sz = 8 from rfl, l4, ofBytes_toBytes] at e4
  simp only [Option.some.injEq, Int.take] at e1 e2 e3 e4
  rw [Int.emod_eq_of_lt h1.1 (by simpa using h1.2)] at e1
  rw [Int.emod_eq_of_lt h2.1 (by simpa using h2.2)] at e2
  rw [Int.emod_eq_of_lt h3.1 (by simpa using h3.2)] at e3
  rw [Int.emod_eq_of_lt h4.1 (by simpa using h4.2)] at e4
  omega

set_option maxHeartbeats 1000000 in
/-- **The memory at the fast entry** is the body's. -/
theorem sc_mem {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (pl pp : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (snSz sn : Int)
    (R : Mem 64 → Prop) (ra : Int64) (r : BitVec 64) (m : Mem 64) (hn0 : 0 < n)
    (h : m =⋆ RetCell ra r ⋆ (Reserve targetcellSgD r ⋆
      TArgsS r G sg L pl pp labv ptnv level hint M snSz sn R))
    (hg : GuardMemS n m) :
    SgBounds sg L n G.neighbors.size ∧ PartOk n level labv ptnv ∧
      ∃ (b : NausparseF → Int) (vH vM vN : BitVec 64) (w1 w2 w3 w4 : Nat → Int)
        (fr : Nat → Int),
        b .snworkSz = snSz ∧ b .snwork = sn ∧ SnOk n b ∧
        (∀ i < (b .work3Sz).toNat, 0 ≤ w3 i ∧ w3 i < 2 ^ 31) ∧
        ((b .work4Sz).toNat = 0 ∨ 16 ≤ b .work4) ∧
        vH.setWidth 32 = BitVec.ofInt 32 hint ∧ vM.setWidth 32 = BitVec.ofInt 32 (M : Int) ∧
        vN.setWidth 32 = BitVec.ofInt 32 (n : Int) ∧
        m =⋆ Body (sP G M level tcLevel hint r ra sg L pl pp labv ptnv b vH vM vN R)
          ⟨w1, w2, w3, w4⟩ fr := by
  rw [sreserve_split r] at h
  unfold TArgsS at h
  -- nausparse.c's statics and blocks
  refine pr_foc' (C := NausparseAt snSz sn) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨b, hd1, hd2, h3⟩, h4⟩ := h1
  have h3' := h3
  obtain ⟨_, _, -, -, ⟨_, _, -, -, ⟨_, _, -, -, ⟨_, _, -, -, -, hb1⟩, hb2⟩, hh3⟩, hb4⟩ := h3'
  have h : m =⋆ (nausparseR.At b ⋆ MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆
      DynBlock 4 (b .work2Sz) (b .work2) ⋆ HitsAt (b .work3Sz) (b .work3) ⋆
      DynBlock16 4 (b .work4Sz) (b .work4)) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  have c3 : 0 ≤ b .work3Sz ∧ b .work3Sz < 2 ^ 64 := by
    obtain ⟨T, -, h0, h1, -⟩ := hh3
    exact ⟨h0, by rcases h1 with h1 | h1 <;> omega⟩
  obtain ⟨k1, k2, k3, k4⟩ := sc_caps (F := _) (by ecancel) (dyn_cap hb1 (by decide))
    (dyn_cap hb2 (by decide)) c3 (dyn_cap hb4.dyn (by decide)) hg
  have q1 := hb1.bound (by omega)
  have q2 := hb2.bound (by omega)
  have q4 := hb4.dyn.bound (by omega)
  have q3 : 0 ≤ b .work3 ∧ b .work3 + 4 * (b .work3Sz).toNat ≤ 2 ^ 47 := by
    obtain ⟨T, -, -, h1, -⟩ := hh3
    rcases h1 with h1 | h1
    · omega
    · exact h1
  have hok : SnOk n b := ⟨k1, k2, k3, k4, q1.1, q2.1, q3.1, q4.1, q1.2, q2.2, q3.2, q4.2⟩
  have h16 := hb4.1
  clear hb1 hb2 hb4 hh3
  refine pr_foc' (C := DynBlock 4 (b .work1Sz) (b .work1)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨w1, h⟩ := Track3.Refine.dyn_split (need := (b .work1Sz).toNat) h1 (by omega) (by omega)
  clear h1
  refine pr_foc' (C := DynBlock 4 (b .work2Sz) (b .work2)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨w2, h⟩ := Track3.Refine.dyn_split (need := (b .work2Sz).toNat) h1 (by omega) (by omega)
  clear h1
  refine pr_foc' (C := DynBlock16 4 (b .work4Sz) (b .work4)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, h3, h4⟩ := h1
  have h1 : m =⋆ DynBlock 4 (b .work4Sz) (b .work4) ⋆ _ := ⟨m1, m2, hu, hdj, h3.dyn, h4⟩
  clear h3 h4 hu hdj
  obtain ⟨w4, h⟩ := Track3.Refine.dyn_split (need := (b .work4Sz).toNat) h1 (by omega) (by omega)
  clear h1
  refine pr_foc' (C := HitsAt (b .work3Sz) (b .work3)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨w3, hw3, -, -, h3⟩, h4⟩ := h1
  have h : m =⋆ CellsAt 4 (BitVec.ofInt 64 (b .work3)) w3 (b .work3Sz).toNat ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  rw [sn_split] at h
  -- the graph
  refine pr_foc' (C := SgAt sg L G) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨hsb, h3⟩, h4⟩ := h1
  have h : m =⋆ (cell 8 sg (G.neighbors.size : Int) ⋆ cell 8 (sg + 8#64) (ptrI L.v) ⋆
      cell 4 (sg + 16) n ⋆ Owned 4 (sg + 20) ⋆ cell 8 (sg + 24#64) (ptrI L.d) ⋆
      cell 8 (sg + 32#64) (ptrI L.e) ⋆ cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48) ⋆
      CellsAt 8 L.v (fun i => ((Graph.ofGraph G).offsets[i]! : Int)) n ⋆
      CellsAt 4 L.d (fun i => ((Graph.ofGraph G).degree i : Int)) n ⋆
      CellsAt 4 L.e (fun j => ((Graph.ofGraph G).neighbor j : Int)) G.neighbors.size) ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  -- `lab`, `ptn`
  refine pr_foc' (C := PartAt pl pp n level labv ptnv) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨hpart, h3⟩, h4⟩ := h1
  have h : m =⋆ (CellsAt 4 pl (arrInt labv) n ⋆ CellsAt 4 pp (arrInt ptnv) n) ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  -- the push slots
  refine pr_foc' (C := Owned 48 (r - 48#64)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, h3, h4⟩ := h1
  obtain ⟨fr, h3⟩ := Track4.CellsAt.of_owned 8 (r - 48#64) 6 m1 (by decide) h3
  have h : m =⋆ CellsAt 8 (r - 48#64) fr 6 ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  -- `hint`, `m`, `n` on the stack
  refine pr_foc' (C := ArgInt (r + 8) hint) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨vH, hvH, h3⟩, h4⟩ := h1
  have h : m =⋆ cell 8 (r + 8#64) vH.toInt ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc' (C := ArgInt (r + 16) M) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨vM, hvM, h3⟩, h4⟩ := h1
  have h : m =⋆ cell 8 (r + 16#64) vM.toInt ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc' (C := ArgInt (r + 24) n) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨vN, hvN, h3⟩, h4⟩ := h1
  have h : m =⋆ cell 8 (r + 24#64) vN.toInt ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine ⟨hsb, hpart, b, vH, vM, vN, w1, w2, w3, w4, fr, hd1, hd2, hok, hw3, h16, hvH, hvM, hvN,
    ?_⟩
  simp only [Body, items, sepList, sP, sOther, SnPtrs, SgFields, ArgCells, SgRest, Tails3, sep_emp,
    ptrI, cell8_nat, Int.toNat_of_nonneg (show 0 ≤ b .work1Sz by omega),
    Int.toNat_of_nonneg (show 0 ≤ b .work2Sz by omega),
    Int.toNat_of_nonneg (show 0 ≤ b .work3Sz by omega),
    Int.toNat_of_nonneg (show 0 ≤ b .work4Sz by omega)]
  simp only [ptrI] at h
  ecancel

/-! ## The run's fixed facts and the model's inputs -/

section
variable {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (pl pp : BitVec 64)
  (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (R : Mem 64 → Prop)
  (ra : Int64) (r : BitVec 64) (b : NausparseF → Int) (vH vM vN : BitVec 64)

/-- The model's inputs at the entry. -/
theorem sc_inputs (hb : TBounds n M level tcLevel hint) (hpart : PartOk n level labv ptnv) :
    Inputs G labv ptnv level
      (sP G M level tcLevel hint r ra sg L pl pp labv ptnv b vH vM vN R).par :=
  ⟨rfl, rfl, hb.n0, by have := hb.nlt; omega, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, hpart.labSmall, hpart.labSurj, hpart.ptnSize, fun _ _ => rfl,
    hpart.ptnLast⟩

/-- The run's fixed facts at the entry. -/
theorem sc_fx (hb : TBounds n M level tcLevel hint) (hpart : PartOk n level labv ptnv)
    (hsb : SgBounds sg L n G.neighbors.size) (hok : SnOk n b) (hal : r.toNat % 16 = 8)
    (hvH : vH.setWidth 32 = BitVec.ofInt 32 hint)
    (hvM : vM.setWidth 32 = BitVec.ofInt 32 (M : Int))
    (hvN : vN.setWidth 32 = BitVec.ofInt 32 (n : Int)) :
    Fx (sP G M level tcLevel hint r ra sg L pl pp labv ptnv b vH vM vN R) := by
  have hI := sc_inputs G sg L pl pp labv ptnv level tcLevel hint M R ra r b vH vM vN hb hpart
  have hw : ∀ (p cap : Int), 0 ≤ p → p + 4 * cap.toNat ≤ 2 ^ 47 →
      (BitVec.ofInt 64 p).toNat + 4 * cap.toNat ≤ 2 ^ 47 := fun p cap h0 h1 => by
    have := Track3.Refine.ofInt_toNat_of p h0 (by omega); omega
  refine ⟨hb.n0, hb.nlt, hb.levlt, hb.tclt, hb.hintlt, hb.hintge, hvH, ?_, ?_, ?_, ?_, ?_, hal,
    ?_, ?_, ?_, ?_, hw _ _ hok.p1 hok.e1, hw _ _ hok.p2 hok.e2, hw _ _ hok.p3 hok.e3,
    hw _ _ hok.p4 hok.e4, hsb.sgLt, hsb.vLt, hsb.dLt, hsb.eLt, hsb.ndeLt, ?_, ?_, ?_⟩
  · show vM.setWidth 32 = BitVec.ofNat 32 M; rw [hvM, BitVec.ofInt_natCast]
  · show vN.setWidth 32 = BitVec.ofNat 32 n; rw [hvN, BitVec.ofInt_natCast]
  · intro i hi
    have := hpart.labSmall i hi
    show 0 ≤ (labv[i]! : Int) ∧ (labv[i]! : Int) < (n : Int)
    omega
  · intro i hi
    have := hpart.ptnSmall i hi
    show 0 ≤ (ptnv[i]! : Int) ∧ (ptnv[i]! : Int) < 2147483648
    omega
  · have := hpart.ptnLast
    show (ptnv[n - 1]! : Int) ≤ (level : Int)
    omega
  · show n ≤ (b .work1Sz).toNat; have := hok.c1; omega
  · show n ≤ (b .work2Sz).toNat; have := hok.c2; omega
  · show n ≤ (b .work3Sz).toNat; have := hok.c3; omega
  · show n ≤ (b .work4Sz).toNat; have := hok.c4; omega
  · intro i hi
    have := hI.row_le hi
    show (((Graph.ofGraph G).offsets[i]! : Nat) : Int) + ((Graph.ofGraph G).degree i : Int) ≤
      (G.neighbors.size : Int)
    omega
  · intro i hi
    have := hI.row_le hi
    have := Track4.Sp.Fn.TargetcellSg.JP.degLe G hi
    have := hb.nlt
    show 0 ≤ ((Graph.ofGraph G).degree i : Int) ∧
      ((Graph.ofGraph G).degree i : Int) ≤ (G.neighbors.size : Int) ∧
      ((Graph.ofGraph G).degree i : Int) < 2147483648
    omega
  · intro j hj
    have := Track4.Sp.Fn.TargetcellSg.JP.nbLt G hj
    show 0 ≤ ((Graph.ofGraph G).neighbor j : Int) ∧ ((Graph.ofGraph G).neighbor j : Int) < n
    omega

end

end Track3.SpTargetcell
