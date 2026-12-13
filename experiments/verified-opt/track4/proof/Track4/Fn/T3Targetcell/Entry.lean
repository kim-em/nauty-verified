import Track4.Fn.T3Targetcell.Plumb
import Track4.Fn.T3Targetcell.State
import Track4.Fn.T3Refine.Entry

/-!
# `t3_targetcell`'s fast entry: the contract's memory as the body's (Tier B)

From `targetcellContractAt`'s precondition and the guard's `GuardMem n M` (the three blocks are
big enough), the memory at the fast entry is `Body (tP …) (tS …) fr` (`State.lean`):

* the reservation's 200 bytes: the caller's 80 (into `Other`) and the 120-byte frame (`frameR`);
* the three stack `int`s (`ArgCells`), `lab`/`ptn` (`PartAt`), the graph (`GraphAt`);
* naugraph.c's three blocks cut at `n`, `n + 2`, `M` (`Track3.Refine.dyn_split`), the block
  pointers (`NgPtrs`), the other statics and the blocks' tails (`Other`).

`tc_entry` packages it with the run's fixed facts (`FxW`, `Fx` without the three address bounds
of the read-only arrays, which the contract does not give: see `FxW`).
-/

namespace Track3.Targetcell

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt arrInt words Heap cell_of_owned owned_of_cell)
open Track4.NautyState (Region setF sepList NaugraphF naugraphR NaugraphAt DynBlock GraphAt
  PartAt PartOk TArgs ArgInt TBounds)
open Track3.Refine (GuardMem GuardOk guardOk_of_mem pr_foc' dyn_cap EnDF NgRest ng_split Tails
  cells8_ofInt cell8_nat)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

/-! ## The frame as owned bytes (as `T3Refine/Entry.lean`, 120 bytes from `r - 120`) -/

/-- The slots `l` tile the offsets from `o`. -/
def tfrTiles : List SF → Nat → Bool
  | [], _ => true
  | f :: l, o => f.off == o && tfrTiles l (o + 8)

theorem tfr_cells_owned (r : BitVec 64) : ∀ (l : List SF) (o : Nat), l.Nodup →
    tfrTiles l o = true → 8 * l.length ≤ 2 ^ 64 →
    ∀ m, Owned (8 * l.length) (r - 120#64 + BitVec.ofNat 64 o) m →
      ∃ b, (frameR r).cells l b m
  | [], o, _, _, _, m, h => ⟨fun _ => 0, by
      obtain ⟨bs, hl, rfl⟩ := h
      simp only [List.length_nil, Nat.mul_zero, List.length_eq_zero_iff] at hl
      subst hl; rfl⟩
  | f :: l, o, hnd, ht, hs, m, h => by
    simp only [tfrTiles, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.length_cons, Nat.mul_succ] at h hs
    rw [Nat.add_comm, Owned.split _ _ _ (by omega)] at h
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    obtain ⟨v, hv⟩ := cell_of_owned h1
    rw [List.nodup_cons] at hnd
    obtain ⟨b, hb⟩ := tfr_cells_owned r l (o + 8) hnd.2 ht.2 (by omega) m2
      (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h2)
    refine ⟨setF b f v, m1, m2, hu, hd, ?_, ?_⟩
    · show cell 8 (r - 120#64 + BitVec.ofNat 64 f.off) (setF b f v f) m1
      rw [Track4.NautyState.setF_self, ht.1]; exact hv
    · have e := (frameR r).cells_congr (l := l) (b := setF b f v) (b' := b) fun f' hf' => by
        rw [Track4.NautyState.setF_ne]; rintro rfl; exact hnd.1 hf'
      show (frameR r).cells l (setF b f v) m2
      rw [e]; exact hb

theorem tfr_owned_cells (r : BitVec 64) : ∀ (l : List SF) (o : Nat), tfrTiles l o = true →
    8 * l.length ≤ 2 ^ 64 → ∀ b m, (frameR r).cells l b m →
      Owned (8 * l.length) (r - 120#64 + BitVec.ofNat 64 o) m
  | [], o, _, _, b, m, h => by
      show Owned 0 _ m
      rw [Owned.zero]; exact h
  | f :: l, o, ht, hs, b, m, h => by
    simp only [tfrTiles, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.length_cons, Nat.mul_succ] at hs ⊢
    rw [Nat.add_comm, Owned.split _ _ _ (by omega)]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    refine ⟨m1, m2, hu, hd, owned_of_cell (v := b f) ?_, ?_⟩
    · have : cell 8 (r - 120#64 + BitVec.ofNat 64 f.off) (b f) m1 := h1
      rw [ht.1] at this; exact this
    · have := tfr_owned_cells r l (o + 8) ht.2 (by omega) b m2 h2
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem tfr_tiles : tfrTiles SF.all 0 = true := by decide

theorem tframe_of_owned {r : BitVec 64} {m : Mem 64} (h : Owned 120 (r - 120#64) m) :
    ∃ b, (frameR r).At b m :=
  tfr_cells_owned r SF.all 0 SF.nodup_all tfr_tiles (by decide) m
    (by show Owned 120 (r - 120#64 + 0#64) m; rw [BitVec.add_zero]; exact h)

theorem towned_of_frame {r : BitVec 64} {b : SF → Int} {m : Mem 64} (h : (frameR r).At b m) :
    Owned 120 (r - 120#64) m := by
  have := tfr_owned_cells r SF.all 0 tfr_tiles (by decide) b m h
  exact (BitVec.add_zero (r - 120#64)) ▸ this

/-- The contract's 200 bytes: the caller's 80 and `t3_targetcell`'s 120-byte frame. -/
theorem treserve_split (r : BitVec 64) :
    Reserve 200 r = Owned 80 (r - 200#64) ⋆ Owned 120 (r - 120#64) := by
  have h1 := Owned.split 80 120 (r - 200#64) (by omega)
  have e : r - 200#64 + BitVec.ofNat 64 80 = r - 120#64 := by bv_omega
  rw [show (80 + 120 : Nat) = 200 from rfl, e] at h1
  exact h1

theorem tcells8_ofInt (a : BitVec 64) (vs : Nat → Int) (n : Nat) :
    CellsAt 8 a (wd fun i => BitVec.ofInt 64 (vs i)) n = CellsAt 8 a vs n :=
  cells8_ofInt a vs n

/-! ## The body's parameters and state at the entry -/

/-- `Other`: the caller's part of the reservation, naugraph.c's other statics, the blocks'
tails, the heap and the contract's frame `R`. -/
def tOther (n M : Nat) (r : BitVec 64) (nb : NaugraphF → Int) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Owned 80 (r - 200#64) ⋆ (NgRest nb ⋆ (Tails n M nb ⋆ (Heap ⋆ R)))

/-- The body's parameters (a record literal: `(tP …).n` is `n`). -/
def tP (n M level tcLevel : Nat) (hint : Int) (r : BitVec 64) (ra : Int64) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pl pp : BitVec 64) (labv ptnv : Array Nat) (nb : NaugraphF → Int)
    (vH vM vN : BitVec 64) (R : Mem 64 → Prop) : TP :=
  { n := n, M := M, level := level, tcLevel := tcLevel, hint := hint, r := r, ra := ra, g := g,
    gw := gw, pl := pl, pp := pp, lab := arrInt labv, ptn := arrInt ptnv,
    pW := BitVec.ofInt 64 (nb .workperm), pS := BitVec.ofInt 64 (nb .workset),
    pB := BitVec.ofInt 64 (nb .bucket), vH := vH, vM := vM, vN := vN,
    Other := tOther n M r nb R }

/-- The model's work arrays at the entry: the blocks' bytes. -/
def tS (wp bk ws : Nat → Int) : St :=
  { workperm := wp, bucket := bk, ws := fun i => BitVec.ofInt 64 (ws i) }

/-- **The memory at the fast entry** is the body's. -/
theorem tc_mem {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) (r : BitVec 64) (m : Mem 64)
    (hn0 : 0 < n) (hn : n < 2 ^ 30) (hM0 : 0 < M)
    (h : m =⋆ RetCell ra r ⋆ (Reserve 200 r ⋆
      TArgs r rows g gw pl pp labv ptnv level hint M dnSz dn R))
    (hg : GuardMem n M m) :
    (∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!) ∧ PartOk n level labv ptnv ∧
      ∃ (nb : NaugraphF → Int) (vH vM vN : BitVec 64) (wp bk ws : Nat → Int) (fr : SF → Int),
        nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧ GuardOk n M nb ∧ EnDF nb ∧
        vH.setWidth 32 = BitVec.ofInt 32 hint ∧
        vM.setWidth 32 = BitVec.ofInt 32 (M : Int) ∧ vN.setWidth 32 = BitVec.ofInt 32 (n : Int) ∧
        m =⋆ Body (tP n M level tcLevel hint r ra g gw pl pp labv ptnv nb vH vM vN R)
          (tS wp bk ws) fr := by
  rw [treserve_split r] at h
  unfold TArgs at h
  -- naugraph.c's statics and blocks
  refine pr_foc' (C := NaugraphAt dnSz dn) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨nb, hd1, hd2, h3⟩, h4⟩ := h1
  have h3' := h3
  obtain ⟨ma, md3, -, -, ⟨mb, md2, -, -, ⟨mc, md1, -, -, -, hb1⟩, hb2⟩, hb3⟩ := h3'
  have h : m =⋆ (naugraphR.At nb ⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset)) ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  have hok : GuardOk n M nb := guardOk_of_mem (F := _) (by ecancel) (dyn_cap hb2 (by decide))
    (dyn_cap hb1 (by decide)) (dyn_cap hb3 (by decide)) hg
  obtain ⟨okW, okB, okS⟩ := hok
  have hdf : EnDF nb := by
    have e1 := hb1.bound (by omega)
    have e2 := hb2.bound (by omega)
    have e3 := hb3.bound (by omega)
    exact ⟨e1.1, e1.2, e2.1, e2.2, e3.1, e3.2⟩
  clear hb1 hb2 hb3
  refine pr_foc' (C := DynBlock 4 (nb .workpermSz) (nb .workperm)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨wp, h⟩ := Track3.Refine.dyn_split h1 hn0 okW
  clear h1
  refine pr_foc' (C := DynBlock 4 (nb .bucketSz) (nb .bucket)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨bk, h⟩ := Track3.Refine.dyn_split (need := n + 2) h1 (by omega) (by omega)
  clear h1
  refine pr_foc' (C := DynBlock 8 (nb .worksetSz) (nb .workset)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨ws, h⟩ := Track3.Refine.dyn_split h1 hM0 okS
  clear h1
  rw [ng_split] at h
  -- the graph
  refine pr_foc' (C := GraphAt g M gw rows) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨hrows, h3⟩, h4⟩ := h1
  have h : m =⋆ CellsAt 8 g (words gw) (M * n) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  -- `lab`, `ptn`
  refine pr_foc' (C := PartAt pl pp n level labv ptnv) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨hpart, h3⟩, h4⟩ := h1
  have h : m =⋆ (CellsAt 4 pl (arrInt labv) n ⋆ CellsAt 4 pp (arrInt ptnv) n) ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  -- the frame
  refine pr_foc' (C := Owned 120 (r - 120#64)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, h3, h4⟩ := h1
  obtain ⟨fr, h3⟩ := tframe_of_owned h3
  have h : m =⋆ (frameR r).At fr ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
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
  refine ⟨hrows, hpart, nb, vH, vM, vN, wp, bk, ws, fr, hd1, hd2, ⟨okW, okB, okS⟩, hdf, hvH, hvM,
    hvN, ?_⟩
  simp only [Body, items, sepList, tP, tOther, tS, Tails, NgPtrs, ArgCells, sep_emp,
    cell8_nat, tcells8_ofInt]
  rw [show wd gw = words gw from rfl]
  ecancel

/-! ## The run's fixed facts -/

/-- `Fx` without `bG`, `bL`, `bP` (the graph and `lab`/`ptn` end below `2^47`): the contract
(`TArgs`: `GraphAt`, `PartAt` are bare `CellsAt`) does not give those three, and no segment proof
reads them (checked: the Seg files use `Fx.{Mlt, lab, levlt, nM, nlt, ptn, ptnLast}`). -/
structure FxW (P : TP) : Prop where
  n0 : 0 < P.n
  nlt : P.n < 1073741824
  nM : P.n ≤ 64 * P.M
  M0 : 0 < P.M
  Mlt : P.M < 33554432
  levlt : P.level < 2147483648
  tclt : P.tcLevel < 2147483648
  hintlt : P.hint < P.n
  hintge : -2147483648 ≤ P.hint
  vH : P.vH.setWidth 32 = BitVec.ofInt 32 P.hint
  vM : P.vM.setWidth 32 = BitVec.ofNat 32 P.M
  vN : P.vN.setWidth 32 = BitVec.ofNat 32 P.n
  lab : ∀ i < P.n, 0 ≤ P.lab i ∧ P.lab i < P.n
  ptn : ∀ i < P.n, 0 ≤ P.ptn i ∧ P.ptn i < 2147483648
  ptnLast : P.ptn (P.n - 1) ≤ P.level
  al : P.r.toNat % 16 = 8
  bW : P.pW.toNat + 4 * P.n ≤ 2 ^ 47
  bB : P.pB.toNat + 4 * (P.n + 2) ≤ 2 ^ 47
  bS : P.pS.toNat + 8 * P.M ≤ 2 ^ 47

/-- **The fast path's interface with `FxW`**: `SegFast` (`Segs.lean`) with `FxW P` for `Fx P`.
It is what the composition needs; it follows from `SegFast` once `Fx` loses `bG`, `bL`, `bP`
(see the handoff TK1-contract.md). -/
def SegFastW [Kraken.WellFormedLayout t3tcProg] : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (res : Nat) (s' : St),
    FxW P → AtE t P s fr d → MapE P d → run P.par s = some (res, s') →
    Eventually (step1 t3tcProg.toExecutable) (Done t P res) ⟨d, tA kFast⟩

theorem ofInt_toNat_of {p : Int} (h0 : 0 ≤ p) (h1 : p ≤ 2 ^ 47) :
    (BitVec.ofInt 64 p).toNat = p.toNat := by
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h0 (by omega)]

/-- The run's fixed facts at the entry. -/
theorem tc_fx {n : Nat} (g : BitVec 64) (gw : Nat → BitVec 64) (pl pp : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (R : Mem 64 → Prop)
    (ra : Int64) (r : BitVec 64) (nb : NaugraphF → Int) (vH vM vN : BitVec 64)
    (hb : TBounds n M level tcLevel hint) (hpart : PartOk n level labv ptnv)
    (hok : GuardOk n M nb) (hdf : EnDF nb) (hal : r.toNat % 16 = 8)
    (hvH : vH.setWidth 32 = BitVec.ofInt 32 hint)
    (hvM : vM.setWidth 32 = BitVec.ofInt 32 (M : Int))
    (hvN : vN.setWidth 32 = BitVec.ofInt 32 (n : Int)) :
    FxW (tP n M level tcLevel hint r ra g gw pl pp labv ptnv nb vH vM vN R) := by
  obtain ⟨okW, okB, okS⟩ := hok
  refine ⟨hb.n0, hb.nlt, hb.nM, hb.M0, hb.Mlt, hb.levlt, hb.tclt, hb.hintlt, hb.hintge, hvH,
    ?_, ?_, ?_, ?_, ?_, hal, ?_, ?_, ?_⟩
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
  · show (BitVec.ofInt 64 (nb .workperm)).toNat + 4 * n ≤ 2 ^ 47
    have := hdf.w1
    have := hdf.w0
    rw [ofInt_toNat_of hdf.w0 (by omega)]
    omega
  · show (BitVec.ofInt 64 (nb .bucket)).toNat + 4 * (n + 2) ≤ 2 ^ 47
    have := hdf.b1
    have := hdf.b0
    rw [ofInt_toNat_of hdf.b0 (by omega)]
    omega
  · show (BitVec.ofInt 64 (nb .workset)).toNat + 8 * M ≤ 2 ^ 47
    have := hdf.s1
    have := hdf.s0
    rw [ofInt_toNat_of hdf.s0 (by omega)]
    omega

end Track3.Targetcell
