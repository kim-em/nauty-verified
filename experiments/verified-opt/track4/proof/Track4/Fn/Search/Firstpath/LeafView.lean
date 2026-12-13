import Track4.Fn.Search.Firstpath.TailProc
import Track4.Fn.Refine1.PlaceQuad

/-!
# `firstpathnode0`'s leaf path: blocks of cells and the memory it writes

* `grpB k vs i g`: the bytes of cells `i, …, i + g - 1` (`k` bytes each); `cells_grp` splits
  them out of a `CellsAt` as one block, `store_grp` writes such a block (a `movups` of four
  `int`s or eight `short`s, or a `mov` of four `short`s).
* `lcp vs wd i`: the first `i` cells of `vs` copied over `wd`.
* `LV`: the memory the leaf path writes (nauty.c's statics `B`, the `statsblk` `T`, `lab` and the
  five arrays it stores into), beside `Y`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search VSet)

/-! ## Blocks of cells -/

/-- The bytes of cells `i, …, i + g - 1`. -/
def grpB (k : Nat) (vs : Nat → Int) (i : Nat) : Nat → List UInt8
  | 0 => []
  | g + 1 => grpB k vs i g ++ Int.toBytes k (vs (i + g))

theorem grpB_length (k : Nat) (vs : Nat → Int) (i : Nat) : ∀ g, (grpB k vs i g).length = k * g
  | 0 => by simp [grpB]
  | g + 1 => by
    rw [grpB, List.length_append, grpB_length k vs i g, Int.toBytes_length, Nat.mul_succ]

theorem grpB_congr {k : Nat} {vs ws : Nat → Int} {i : Nat} :
    ∀ {g}, (∀ q, i ≤ q → q < i + g → vs q = ws q) → grpB k vs i g = grpB k ws i g
  | 0, _ => rfl
  | g + 1, h => by
    rw [grpB, grpB, grpB_congr (fun q h1 h2 => h q h1 (by omega)), h (i + g) (by omega) (by omega)]

theorem cells_grp_eq (k : Nat) (c : BitVec 64) (vs : Nat → Int) (i : Nat) :
    ∀ g, k * g ≤ 2 ^ 64 →
      CellsAt k c (fun x => vs (i + x)) g = Eq ((grpB k vs i g).At c)
  | 0, _ => by
    funext m
    simp only [CellsAt, grpB]
    show (emp m) = (List.At [] c = m)
    simp [Std.ExtHashMap.emp, List.At, eq_comm]
  | g + 1, hg => by
    rw [CellsAt, cells_grp_eq k c vs i g (by rw [Nat.mul_succ] at hg; omega), grpB,
      Mem.At_append_sep _ _ _ (by rw [grpB_length, Int.toBytes_length, ← Nat.mul_succ]; exact hg),
      grpB_length]
    rfl

/-- The cells besides `i, …, i + g - 1`. -/
def grpF (k : Nat) (a : BitVec 64) (vs : Nat → Int) (N i g : Nat) : Mem 64 → Prop :=
  CellsAt k a vs i ⋆ CellsAt k (cellAddr k a (i + g)) (fun x => vs (i + g + x)) (N - (i + g))

theorem cells_grp (k : Nat) (a : BitVec 64) (vs : Nat → Int) {N i g : Nat} (h : i + g ≤ N)
    (hk : k * g ≤ 2 ^ 64) :
    CellsAt k a vs N = Eq ((grpB k vs i g).At (cellAddr k a i)) ⋆ grpF k a vs N i g := by
  obtain ⟨r, rfl⟩ : ∃ r, N = i + (g + r) := ⟨N - (i + g), by omega⟩
  rw [CellsAt.append k a vs i (g + r), CellsAt.append k (cellAddr k a i) _ g r,
    cells_grp_eq k _ vs i g hk, grpF, cellAddr_add, show i + (g + r) - (i + g) = r by omega,
    sep_comm_l]
  simp only [Nat.add_assoc]

theorem grpF_congr {k : Nat} {a : BitVec 64} {vs ws : Nat → Int} {N i g : Nat}
    (h : ∀ x, ¬(i ≤ x ∧ x < i + g) → vs x = ws x) : grpF k a vs N i g = grpF k a ws N i g := by
  rw [grpF, grpF, CellsAt.congr (fun x hx => h x (by omega)),
    CellsAt.congr (n := N - (i + g)) (fun x _ => h (i + g + x) (by omega))]

/-- A block of `g` cells written at once. -/
theorem store_grp {m : Mem 64} {k : Nat} {a : BitVec 64} {vs : Nat → Int} {N i g : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt k a vs N ⋆ R) (hi : i + g ≤ N) (hk : k * g ≤ 2 ^ 64)
    (wF : Nat → Int) {addr : BitVec 64} (e : addr = cellAddr k a i) {w : Nat} (hw : w = k * g)
    (v : Int) (hv : Int.toBytes w v = grpB k wF i g) :
    m.storeInt addr w v =⋆
      CellsAt k a (fun q => if i ≤ q ∧ q < i + g then wF q else vs q) N ⋆ R := by
  subst e hw
  rw [cells_grp k a vs hi hk, sep_assoc] at h
  have hs := Mem.storeInt_sep _ (k * g) _ _ m ⟨h, grpB_length k vs i g⟩ v
  rw [hv] at hs
  rw [cells_grp k a _ hi hk, sep_assoc, grpF_congr (ws := vs) (fun x hx => by simp only [if_neg hx])]
  have e : grpB k (fun q => if i ≤ q ∧ q < i + g then wF q else vs q) i g = grpB k wF i g :=
    grpB_congr fun q h1 h2 => by simp only [if_pos (And.intro h1 h2)]
  rw [e]; exact hs

/-! ## Copies -/

/-- The first `i` cells of `vs` copied over `wd`. -/
def lcp (vs wd : Nat → Int) (i : Nat) : Nat → Int := fun q => if q < i then vs q else wd q

theorem lcp_zero (vs wd : Nat → Int) : lcp vs wd 0 = wd := by
  funext q; simp [lcp]

theorem lcp_succ (vs wd : Nat → Int) (i : Nat) :
    lcp vs wd (i + 1) = upd (lcp vs wd i) i (vs i) := by
  funext q; simp only [lcp, upd]
  by_cases h : q = i
  · subst h; simp
  · by_cases h' : q < i
    · rw [if_pos (by omega), if_neg h, if_pos h']
    · rw [if_neg (by omega), if_neg h, if_neg h']

theorem lcp_grp (vs wd : Nat → Int) (i g : Nat) :
    (fun q => if i ≤ q ∧ q < i + g then vs q else lcp vs wd i q) = lcp vs wd (i + g) := by
  funext q; simp only [lcp]
  by_cases h1 : i ≤ q ∧ q < i + g
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : q < i
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem lcp_full (pD : BitVec 64) (k : Nat) (vs wd : Nat → Int) (n : Nat) :
    CellsAt k pD (lcp vs wd n) n = CellsAt k pD vs n :=
  CellsAt.congr fun i hi => by simp only [lcp, if_pos hi]

/-- Copying a block: the loaded bytes, stored back, give the copy of `g` more cells. -/
theorem copy_grp {m : Mem 64} {k : Nat} {a : BitVec 64} {vs wd : Nat → Int} {N i g : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt k a (lcp vs wd i) N ⋆ R) (hi : i + g ≤ N)
    (hk : k * g ≤ 2 ^ 64) {addr : BitVec 64} (e : addr = cellAddr k a i) {w : Nat}
    (hw : w = k * g) (v : Int) (hv : Int.toBytes w v = grpB k vs i g) :
    m.storeInt addr w v =⋆ CellsAt k a (lcp vs wd (i + g)) N ⋆ R := by
  rw [← lcp_grp]; exact store_grp h hi hk vs e hw v hv

/-! ## The memory the leaf path writes -/

/-- nauty.c's statics `B`, the `statsblk` `T`, `lab`, and the arrays `firstlab`, `canonlab`,
`firstcode`, `canoncode`, `firsttc` (their first `n` or `n + 2` cells), beside `Y`. -/
def LV (S : SLoc) (n : Nat) (B : NautyF → Int) (T : StatsF → Int)
    (lab fl cl fc cc tz : Nat → Int) (Y : Mem 64 → Prop) : Mem 64 → Prop :=
  nautyR.At B ⋆ ((statsR S.stats).At T ⋆ (CellsAt 4 S.lab lab n ⋆ (CellsAt 4 S.pFL fl n ⋆
    (CellsAt 4 S.pCL cl n ⋆ (CellsAt 2 S.pFC fc (n + 2) ⋆ (CellsAt 2 S.pCC cc (n + 2) ⋆
      (CellsAt 4 S.pTC tz (n + 2) ⋆ Y)))))))

/-- The rest of `NautyStatics` besides what `LV` holds. -/
def LOth {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (chain : List TcNode) : Mem 64 → Prop :=
  CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
  SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
  (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
  Owned (4 * (S.capFL - n)) (cellAddr 4 S.pFL n) ⋆ Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n) ⋆
  Owned (2 * (S.capFC - (n + 2))) (cellAddr 2 S.pFC (n + 2)) ⋆
  Owned (2 * (S.capCC - (n + 2))) (cellAddr 2 S.pCC (n + 2)) ⋆
  Owned (4 * (S.capTC - (n + 2))) (cellAddr 4 S.pTC (n + 2)) ⋆
  CanongAt S.canong S.M st.canong st.samerows ⋆ AutosAt S.ws S.M S.capD st.autos ⋆
  GraphAt S.g S.M S.gw ctx.g ⋆ WorkAt S ⋆ TcChainAt S.M chain

theorem nautyRest_lv {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre : Bool) (chain : List TcNode) (B : NautyF → Int) (T : StatsF → Int) (R : Mem 64 → Prop) :
    nautyR.At B ⋆ (((statsR S.stats).At T ⋆ (ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)))
      ⋆ R) =
    LV S n B T (arrInt st.lab) (arrInt st.firstlab) (arrInt st.canonlab) (arrInt st.firstcode)
      (arrInt st.canoncode) (intsZ st.firsttc) (LOth S ctx st chain ⋆ R) := by
  unfold LV LOth ArraysAt ArrCap
  ac_rfl

variable {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} {pre nsp : Bool}
  {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}

/-- Open the statics into `LV`. -/
theorem NautyStatics.openLV (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    SInv st ∧ S.Ok n ∧ ∃ fr frs,
      m =⋆ LV S n (bssOf S n st nsp (chainHead chain) fr) (statsOf st pre frs) (arrInt st.lab)
        (arrInt st.firstlab) (arrInt st.canonlab) (arrInt st.firstcode) (arrInt st.canoncode)
        (intsZ st.firsttc) (LOth S ctx st chain ⋆ R) := by
  obtain ⟨hi, hok, fr, h⟩ := NautyStatics.open h
  refine ⟨hi, hok, fr, ?_⟩
  unfold NautyRest at h
  have h' : m =⋆ StatsAt S.stats st pre ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      ((ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)) ⋆ R)) := fp_conv (by ac_rfl) h
  obtain ⟨frs, h''⟩ := StatsAt.sep_iff.1 h'
  refine ⟨frs, ?_⟩
  rw [← nautyRest_lv S ctx st pre chain]
  exact fp_conv (by ac_rfl) h''

/-- Close `LV` back into the statics. -/
theorem NautyStatics.closeLV (hi : SInv st) (hok : S.Ok n) {fr : NautyF → Int}
    {frs : StatsF → Int}
    (h : m =⋆ LV S n (bssOf S n st nsp (chainHead chain) fr) (statsOf st pre frs) (arrInt st.lab)
        (arrInt st.firstlab) (arrInt st.canonlab) (arrInt st.firstcode) (arrInt st.canoncode)
        (intsZ st.firsttc) (LOth S ctx st chain ⋆ R)) :
    m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R := by
  rw [← nautyRest_lv S ctx st pre chain] at h
  have h' : m =⋆ (statsR S.stats).At (statsOf st pre frs) ⋆
      (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      ((ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)) ⋆ R)) := fp_conv (by ac_rfl) h
  have h'' := StatsAt.sep_iff.2 ⟨frs, h'⟩
  refine NautyStatics.close hi hok (fr := fr) ?_
  unfold NautyRest
  exact fp_conv (by ac_rfl) h''

/-! ### Focusing on one part of `LV` -/

section focus
variable (S : SLoc) (n : Nat) (B : NautyF → Int) (T : StatsF → Int) (lab fl cl fc cc tz : Nat → Int)
  (Y : Mem 64 → Prop)

theorem lv_out (X : Mem 64 → Prop) :
    LV S n B T lab fl cl fc cc tz (X ⋆ Y) = X ⋆ LV S n B T lab fl cl fc cc tz Y := by
  unfold LV; ac_rfl

theorem lv_stats : LV S n B T lab fl cl fc cc tz Y = (statsR S.stats).At T ⋆ (nautyR.At B ⋆
    (CellsAt 4 S.lab lab n ⋆ (CellsAt 4 S.pFL fl n ⋆ (CellsAt 4 S.pCL cl n ⋆
    (CellsAt 2 S.pFC fc (n + 2) ⋆ (CellsAt 2 S.pCC cc (n + 2) ⋆ (CellsAt 4 S.pTC tz (n + 2) ⋆ Y))))))) := by
  unfold LV; ac_rfl

theorem lv_fc : LV S n B T lab fl cl fc cc tz Y = CellsAt 2 S.pFC fc (n + 2) ⋆ (nautyR.At B ⋆
    ((statsR S.stats).At T ⋆ (CellsAt 4 S.lab lab n ⋆ (CellsAt 4 S.pFL fl n ⋆ (CellsAt 4 S.pCL cl n ⋆
    (CellsAt 2 S.pCC cc (n + 2) ⋆ (CellsAt 4 S.pTC tz (n + 2) ⋆ Y))))))) := by
  unfold LV; ac_rfl

theorem lv_cc : LV S n B T lab fl cl fc cc tz Y = CellsAt 2 S.pCC cc (n + 2) ⋆ (nautyR.At B ⋆
    ((statsR S.stats).At T ⋆ (CellsAt 4 S.lab lab n ⋆ (CellsAt 4 S.pFL fl n ⋆ (CellsAt 4 S.pCL cl n ⋆
    (CellsAt 2 S.pFC fc (n + 2) ⋆ (CellsAt 4 S.pTC tz (n + 2) ⋆ Y))))))) := by
  unfold LV; ac_rfl

theorem lv_tz : LV S n B T lab fl cl fc cc tz Y = CellsAt 4 S.pTC tz (n + 2) ⋆ (nautyR.At B ⋆
    ((statsR S.stats).At T ⋆ (CellsAt 4 S.lab lab n ⋆ (CellsAt 4 S.pFL fl n ⋆ (CellsAt 4 S.pCL cl n ⋆
    (CellsAt 2 S.pFC fc (n + 2) ⋆ (CellsAt 2 S.pCC cc (n + 2) ⋆ Y))))))) := by
  unfold LV; ac_rfl

/-- `lab` and `firstlab` for the first copy. -/
theorem lv_cpFL : LV S n B T lab fl cl fc cc tz Y = CellsAt 4 S.lab lab n ⋆ (CellsAt 4 S.pFL fl n ⋆
    (nautyR.At B ⋆ ((statsR S.stats).At T ⋆ (CellsAt 4 S.pCL cl n ⋆
    (CellsAt 2 S.pFC fc (n + 2) ⋆ (CellsAt 2 S.pCC cc (n + 2) ⋆ (CellsAt 4 S.pTC tz (n + 2) ⋆ Y))))))) := by
  unfold LV; ac_rfl

/-- `lab` and `canonlab` for the second copy. -/
theorem lv_cpCL : LV S n B T lab fl cl fc cc tz Y = CellsAt 4 S.lab lab n ⋆ (CellsAt 4 S.pCL cl n ⋆
    (nautyR.At B ⋆ ((statsR S.stats).At T ⋆ (CellsAt 4 S.pFL fl n ⋆
    (CellsAt 2 S.pFC fc (n + 2) ⋆ (CellsAt 2 S.pCC cc (n + 2) ⋆ (CellsAt 4 S.pTC tz (n + 2) ⋆ Y))))))) := by
  unfold LV; ac_rfl

/-- `firstcode` and `canoncode` for the third copy. -/
theorem lv_cpCC : LV S n B T lab fl cl fc cc tz Y = CellsAt 2 S.pFC fc (n + 2) ⋆
    (CellsAt 2 S.pCC cc (n + 2) ⋆ (nautyR.At B ⋆ ((statsR S.stats).At T ⋆ (CellsAt 4 S.lab lab n ⋆
    (CellsAt 4 S.pFL fl n ⋆ (CellsAt 4 S.pCL cl n ⋆ (CellsAt 4 S.pTC tz (n + 2) ⋆ Y))))))) := by
  unfold LV; ac_rfl

end focus

end Track4.Search.Firstpath
