import NautyVerified.Spec.NtcPlace
import NautyVerified.Spec.CountWin
import NautyVerified.Spec.Setwords

/-!
# The rest of a nontrivial cell, purely

The facts about HexGraphIso's `nontrivialCell` that the machine-level proof of
`L408b6c`–`L408d7e` (`Place.lean`) uses, for the counts `cs` of a cell
`[cell1, cell2]` with least count `A` and greatest `B`:

* the window scan as a left fold that also returns the group start `c1` and
  `maxcell` (`scanS`, `scanAt`): after the values `A, …, A + j - 1`, `c1` is
  `cell1 + below cs (A + j)` (`scanAt_c1`);
* the placement into `workperm`: after `o` members, the writes of the fold
  `placeArr` (`dst`), which on the cell is `writeSegment … (segmentOf …)`
  (`placeArr_cell`); the bucket cursors `cur`;
* the active-set words (`setRep_or`, `setRep_fix`).
-/

namespace Track4.Fn.Refine1.Place

open Hex.GraphIso.Nauty
open NautyVerified.Spec NautyVerified.Spec.Ntc

/-! ## Counts -/

/-- The least and greatest count. -/
abbrev cmin (cs : List Nat) : Nat := cs.foldl Nat.min (cs.headD 0)
abbrev cmax (cs : List Nat) : Nat := cs.foldl Nat.max (cs.headD 0)

/-- The number of counts below `v`. -/
abbrev below (cs : List Nat) (v : Nat) : Nat := cs.countP fun c => decide (c < v)

theorem below_succ (cs : List Nat) (v : Nat) : below cs (v + 1) = below cs v + multOf cs v := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [below, multOf, List.countP_cons] at ih ⊢
    rw [ih]
    by_cases h : c < v
    · have h1 : c < v + 1 := by omega
      have h3 : ¬ c = v := by omega
      simp [h, h1, h3]; omega
    · by_cases h2 : c = v
      · subst h2; simp; omega
      · have h1 : ¬ c < v + 1 := by omega
        simp [h, h1, h2]

theorem below_le (cs : List Nat) (v : Nat) : below cs v ≤ cs.length := List.countP_le_length

theorem multOf_le (cs : List Nat) (v : Nat) : multOf cs v ≤ cs.length := List.countP_le_length

theorem cmin_le {cs : List Nat} {c : Nat} (h : c ∈ cs) : cmin cs ≤ c := by
  obtain ⟨o, ho, rfl⟩ := List.mem_iff_getElem.1 h
  have hk : cs.length - 1 + 1 = cs.length := by omega
  rw [cmin, ← pmin_last hk, ← getElem!_pos cs o ho]
  exact pmin_le (by omega) (by omega)

theorem le_cmax {cs : List Nat} {c : Nat} (h : c ∈ cs) : c ≤ cmax cs := by
  obtain ⟨o, ho, rfl⟩ := List.mem_iff_getElem.1 h
  have hk : cs.length - 1 + 1 = cs.length := by omega
  rw [cmax, ← pmax_last hk, ← getElem!_pos cs o ho]
  exact le_pmax (by omega) (by omega)

theorem cmin_le_cmax {cs : List Nat} (h : cs ≠ []) : cmin cs ≤ cmax cs := by
  have hk : cs.length - 1 + 1 = cs.length := by
    have := List.length_pos_iff.2 h; omega
  rw [cmin, cmax, ← pmin_last hk, ← pmax_last hk]
  exact pmin_le_pmax (by omega)

theorem below_cmin (cs : List Nat) : below cs (cmin cs) = 0 :=
  List.countP_eq_zero.2 fun c hc h => by simp at h; have := cmin_le hc; omega

theorem cs_length {n : Nat} (ctx : Ctx n) (lab : Array Nat) (ws : VSet n) (cell1 cell2 : Nat) :
    (countsOf ctx lab ws cell1 cell2).length = cell2 + 1 - cell1 := by
  simp [countsOf]

theorem cs_get {n : Nat} (ctx : Ctx n) (lab : Array Nat) (ws : VSet n) {cell1 cell2 o : Nat}
    (ho : o < cell2 + 1 - cell1) :
    (countsOf ctx lab ws cell1 cell2)[o]! = ws.cardInter ctx.g[lab[cell1 + o]!]! := by
  rw [getElem!_pos _ o (by rw [cs_length]; exact ho)]
  simp [countsOf]

theorem cs_le {n : Nat} (ctx : Ctx n) (lab : Array Nat) (ws : VSet n) (cell1 cell2 : Nat)
    (o : Nat) : (countsOf ctx lab ws cell1 cell2)[o]! ≤ n := by
  by_cases ho : o < cell2 + 1 - cell1
  · rw [cs_get ctx lab ws ho, VSet.cardInter_eq]; exact VSet.card_le _
  · rw [getElem!_neg _ _ (by rw [cs_length]; omega)]; exact Nat.zero_le _

theorem mem_le {cs : List Nat} {B : Nat} (h : ∀ o : Nat, cs[o]! ≤ B) {c : Nat} (hc : c ∈ cs) : c ≤ B := by
  obtain ⟨o, ho, rfl⟩ := List.mem_iff_getElem.1 hc
  have := h o; rwa [getElem!_pos cs o ho] at this

theorem cmax_le {cs : List Nat} {B : Nat} (hne : cs ≠ []) (h : ∀ o : Nat, cs[o]! ≤ B) : cmax cs ≤ B := by
  have hk : cs.length - 1 + 1 = cs.length := by
    have := List.length_pos_iff.2 hne; omega
  rw [cmax, ← pmax_last hk]
  exact pmax_le h (by omega)

theorem get_mem {cs : List Nat} {o : Nat} (ho : o < cs.length) : cs[o]! ∈ cs := by
  rw [getElem!_pos cs o ho]; exact List.getElem_mem _

theorem multOf_get_pos {cs : List Nat} {o : Nat} (ho : o < cs.length) : 0 < multOf cs cs[o]! := by
  rw [multOf]; apply List.countP_pos_iff.2
  exact ⟨_, get_mem ho, by simp⟩

theorem mash_lt32768 (l i : Nat) : mash l i < 32768 := by
  unfold mash
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-! ## The window scan as a fold -/

section Scan
variable {n : Nat} (level cell1 cell2 : Nat) (cs : List Nat)

/-- `windowScan`, also returning the group start and `maxcell`. -/
def scanS : List Nat → Nat → Int → RefineSt n → Nat × Int × RefineSt n
  | [], c1, mc, st => (c1, mc, st)
  | v :: vs, c1, mc, st =>
    if multOf cs v > 0 then
      scanS vs (c1 + multOf cs v)
        (if Int.ofNat (multOf cs v) > mc then Int.ofNat (multOf cs v) else mc)
        (windowStep level cell1 cell2 v c1 (c1 + multOf cs v) mc st)
    else
      scanS vs c1 mc st

theorem windowScan_scanS : ∀ (l : List Nat) (c1 : Nat) (mc : Int) (st : RefineSt n),
    windowScan level cell1 cell2 cs l c1 mc st = (scanS level cell1 cell2 cs l c1 mc st).2.2
  | [], _, _, _ => rfl
  | v :: vs, c1, mc, st => by
    rw [windowScan, scanS]
    split
    · exact windowScan_scanS vs _ _ _
    · exact windowScan_scanS vs _ _ _

/-- One value of the scan. -/
def grp (v : Nat) (r : Nat × Int × RefineSt n) : Nat × Int × RefineSt n :=
  if multOf cs v > 0 then
    (r.1 + multOf cs v,
      (if Int.ofNat (multOf cs v) > r.2.1 then Int.ofNat (multOf cs v) else r.2.1),
      windowStep level cell1 cell2 v r.1 (r.1 + multOf cs v) r.2.1 r.2.2)
  else r

theorem scanS_append (v : Nat) : ∀ (l : List Nat) (c1 : Nat) (mc : Int) (st : RefineSt n),
    scanS level cell1 cell2 cs (l ++ [v]) c1 mc st =
      grp level cell1 cell2 cs v (scanS level cell1 cell2 cs l c1 mc st)
  | [], c1, mc, st => by
    simp only [List.nil_append, scanS, grp]
    split <;> rfl
  | u :: l, c1, mc, st => by
    rw [List.cons_append, scanS, scanS]
    split
    · exact scanS_append v l _ _ _
    · exact scanS_append v l _ _ _

/-- The scan after the values `A, …, A + j - 1`. -/
def scanAt (st : RefineSt n) (A j : Nat) : Nat × Int × RefineSt n :=
  scanS level cell1 cell2 cs ((List.range j).map (A + ·)) cell1 (-1) st

theorem scanAt_zero (st : RefineSt n) (A : Nat) :
    scanAt level cell1 cell2 cs st A 0 = (cell1, -1, st) := rfl

theorem scanAt_succ (st : RefineSt n) (A j : Nat) :
    scanAt level cell1 cell2 cs st A (j + 1) =
      grp level cell1 cell2 cs (A + j) (scanAt level cell1 cell2 cs st A j) := by
  rw [scanAt, List.range_succ, List.map_append, List.map_singleton, scanS_append]; rfl

theorem windowScan_scanAt (st : RefineSt n) :
    windowScan level cell1 cell2 cs (countValues cs) cell1 (-1) st =
      (scanAt level cell1 cell2 cs st (cmin cs) (cmax cs + 1 - cmin cs)).2.2 := by
  rw [windowScan_scanS]; rfl

theorem scanAt_c1 (st : RefineSt n) {A : Nat} (hA : ∀ c ∈ cs, A ≤ c) :
    ∀ j, (scanAt level cell1 cell2 cs st A j).1 = cell1 + below cs (A + j)
  | 0 => by
    rw [scanAt_zero, Nat.add_zero]
    have : below cs A = 0 :=
      List.countP_eq_zero.2 fun c hc h => by simp at h; have := hA c hc; omega
    rw [this]; rfl
  | j + 1 => by
    rw [scanAt_succ, ← Nat.add_assoc, below_succ]
    have ih := scanAt_c1 st hA j
    unfold grp
    split
    · simp only; rw [ih]; omega
    · rw [ih]; omega

/-- `windowStep`, field by field. -/
theorem windowStep_eq (v c1 k : Nat) (mc : Int) (s : RefineSt n) :
    let w := windowStep level cell1 cell2 v c1 (c1 + k) mc s
    w.lab = s.lab ∧
    w.longcode = mash s.longcode (v + c1) ∧
    w.maxpos = (if Int.ofNat k > mc then c1 else s.maxpos) ∧
    w.active = (if (c1 != cell1) = true then s.active.insert c1 else s.active) ∧
    w.numcells = (if (c1 != cell1) = true then s.numcells + 1 else s.numcells) ∧
    w.hint = (if (c1 != cell1) = true ∧ (k == 1) = true then c1 else s.hint) ∧
    w.ptn = (if c1 + k ≤ cell2 then s.ptn.set! (c1 + k - 1) level else s.ptn) := by
  intro w
  have hk : c1 + k - c1 = k := by omega
  simp only [w, windowStep, hk]
  by_cases h1 : Int.ofNat k > mc <;> by_cases h2 : (c1 != cell1) = true <;>
    by_cases h3 : (k == 1) = true <;> by_cases h4 : c1 + k ≤ cell2 <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false, Bool.false_eq_true, and_self, and_true,
      and_false] <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The bounds the scan keeps. -/
structure SB (st S : RefineSt n) (c1 : Nat) (mc : Int) : Prop where
  lab : S.lab = st.lab
  psize : S.ptn.size = st.ptn.size
  code : S.longcode < 2 ^ 31
  maxpos : S.maxpos < n
  nc : S.numcells ≤ st.numcells + (c1 - cell1)
  c1 : cell1 ≤ c1
  mc1 : -1 ≤ mc
  mc2 : mc ≤ cs.length

theorem scanAt_sb (st : RefineSt n) {A : Nat} (h2n : cell2 < n) (hA : ∀ c ∈ cs, A ≤ c)
    (hlen : cs.length = cell2 + 1 - cell1) (hcode : st.longcode < 2 ^ 31)
    (hmax : st.maxpos < n) :
    ∀ j, SB cell1 cs st (scanAt level cell1 cell2 cs st A j).2.2
      (scanAt level cell1 cell2 cs st A j).1 (scanAt level cell1 cell2 cs st A j).2.1
  | 0 => ⟨rfl, rfl, hcode, hmax, by simp [scanAt_zero], by simp [scanAt_zero],
      by simp [scanAt_zero], by simp [scanAt_zero]⟩
  | j + 1 => by
    have ih := scanAt_sb st h2n hA hlen hcode hmax j
    have hc1 := scanAt_c1 level cell1 cell2 cs st hA j
    rw [scanAt_succ]
    generalize scanAt level cell1 cell2 cs st A j = r at ih hc1
    obtain ⟨c1, mc, S⟩ := r
    simp only at ih hc1
    unfold grp
    split
    · rename_i hm
      have hb := below_succ cs (A + j)
      have hbl := below_le cs (A + j + 1)
      have hml := multOf_le cs (A + j)
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := windowStep_eq level cell1 cell2 (A + j) c1
        (multOf cs (A + j)) mc S
      simp only
      refine ⟨by rw [e1, ih.lab], ?_, ?_, ?_, ?_, by omega, ?_, ?_⟩
      · rw [e7]; split
        · rw [Array.size_set!, ih.psize]
        · exact ih.psize
      · rw [e2]; have := mash_lt32768 S.longcode (A + j + c1); omega
      · rw [e3]; split
        · omega
        · exact ih.maxpos
      · rw [e5]; have := ih.nc; split <;> omega
      · have := ih.mc1; split <;> simp only [Int.ofNat_eq_coe] at * <;> omega
      · have := ih.mc2; split <;> simp only [Int.ofNat_eq_coe] at * <;> omega
    · exact ih

end Scan

/-! ## The placement -/

theorem toArray_get! (cs : List Nat) (q : Nat) : cs.toArray[q]! = cs[q]! := by
  by_cases h : q < cs.length
  · rw [getElem!_pos cs.toArray q (by simpa using h), getElem!_pos cs q h]; simp
  · rw [getElem!_neg cs.toArray q (by simpa using h), getElem!_neg cs q h]

/-- A cell's members, in cell order. -/
def members (lab : Array Nat) (cell1 len : Nat) : Array Nat :=
  ((List.range len).map fun o => lab[cell1 + o]!).toArray

theorem members_get (lab : Array Nat) (cell1 len o : Nat) (ho : o < len) :
    (members lab cell1 len)[o]! = lab[cell1 + o]! := by
  rw [getElem!_pos _ o (by simp [members]; exact ho)]
  simp [members]

/-- The destination of member `o`. -/
abbrev dst (cs : List Nat) (A cell1 o : Nat) : Nat :=
  dest cs.toArray A (fun w => cell1 + baseOff cs.toArray A w) o

/-- `workperm` after `o` placements, from zeros. -/
def placeArr (cs : List Nat) (A cell1 : Nat) (mem : Array Nat) (n o : Nat) : Array Nat :=
  (List.range o).foldl (fun a k => a.set! (dst cs A cell1 k) mem[k]!) (Array.replicate n 0)

theorem placeArr_succ (cs : List Nat) (A cell1 : Nat) (mem : Array Nat) (n o : Nat) :
    placeArr cs A cell1 mem n (o + 1) =
      (placeArr cs A cell1 mem n o).set! (dst cs A cell1 o) mem[o]! := by
  simp [placeArr, List.range_succ]

theorem placeArr_size (cs : List Nat) (A cell1 : Nat) (mem : Array Nat) (n : Nat) :
    ∀ o, (placeArr cs A cell1 mem n o).size = n
  | 0 => by simp [placeArr]
  | o + 1 => by rw [placeArr_succ, Array.size_set!, placeArr_size]

/-- `baseOff` counts the counts below a value. -/
theorem baseOff_below {cs : List Nat} {A v : Nat} (hA : ∀ c ∈ cs, A ≤ c) (hv : A ≤ v) :
    baseOff cs.toArray A (v - A) = below cs v := by
  rw [baseOff_eq_countP, List.toList_toArray]
  apply List.countP_congr
  intro c hc
  have := hA c hc
  simp only [decide_eq_true_eq]
  omega

/-- The bucket cursor of value `v` after `o` placements. -/
def cur (cs : List Nat) (A cell1 o v : Nat) : Int :=
  if multOf cs v = 0 then 0 else
    ((cell1 + baseOff cs.toArray A (v - A) + placed cs.toArray A o (v - A) : Nat) : Int)

theorem cur_zero {cs : List Nat} {A cell1 v : Nat} (hA : ∀ c ∈ cs, A ≤ c) (hv : A ≤ v) :
    cur cs A cell1 0 v = if multOf cs v = 0 then 0 else ((cell1 + below cs v : Nat) : Int) := by
  rw [cur, placed_zero, Nat.add_zero, baseOff_below hA hv]

theorem cur_get {cs : List Nat} {A cell1 o : Nat} (ho : o < cs.length) :
    cur cs A cell1 o cs[o]! = ((dst cs A cell1 o : Nat) : Int) := by
  have hm := multOf_get_pos (cs := cs) ho
  rw [cur, if_neg (by omega)]
  simp only [dst, dest, toArray_get!]

theorem cur_succ {cs : List Nat} {A cell1 o v : Nat} (hAo : A ≤ cs[o]!) (hAv : A ≤ v)
    (ho : o < cs.length) :
    cur cs A cell1 (o + 1) v =
      if v = cs[o]! then ((dst cs A cell1 o : Nat) : Int) + 1 else cur cs A cell1 o v := by
  by_cases hv : v = cs[o]!
  · subst hv
    rw [if_pos rfl, ← cur_get ho]
    have hm := multOf_get_pos (cs := cs) ho
    rw [cur, cur, if_neg (by omega), if_neg (by omega), placed_succ, toArray_get!,
      if_pos (by simp)]
    push_cast; omega
  · rw [if_neg hv, cur, cur, placed_succ, toArray_get!]
    have : (cs[o]! - A == v - A) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; omega
    rw [this]; rfl

/-- The `workperm` values after `o` placements, from `wv0`. -/
def wpv (cs : List Nat) (A cell1 : Nat) (mem : Array Nat) (n o : Nat) (wv0 : Nat → Int)
    (q : Nat) : Int :=
  if ∃ k, k < o ∧ dst cs A cell1 k = q then ((placeArr cs A cell1 mem n o)[q]! : Int) else wv0 q

theorem wpv_zero (cs : List Nat) (A cell1 : Nat) (mem : Array Nat) (n : Nat) (wv0 : Nat → Int) :
    wpv cs A cell1 mem n 0 wv0 = wv0 := by
  funext q; rw [wpv, if_neg (by omega)]

theorem wpv_succ (cs : List Nat) (A cell1 : Nat) (mem : Array Nat) (n o : Nat) (wv0 : Nat → Int)
    (hd : dst cs A cell1 o < n) (q : Nat) :
    wpv cs A cell1 mem n (o + 1) wv0 q =
      if q = dst cs A cell1 o then (mem[o]! : Int) else wpv cs A cell1 mem n o wv0 q := by
  have hsz := placeArr_size cs A cell1 mem n o
  by_cases hq : q = dst cs A cell1 o
  · subst hq
    rw [if_pos rfl, wpv, if_pos ⟨o, by omega, rfl⟩, placeArr_succ,
      Array.getElem!_set!_self _ _ _ (by omega)]
  · rw [if_neg hq, wpv, wpv, placeArr_succ, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hq)]
    have : (∃ k, k < o + 1 ∧ dst cs A cell1 k = q) ↔ (∃ k, k < o ∧ dst cs A cell1 k = q) := by
      constructor
      · rintro ⟨k, hk, e⟩
        refine ⟨k, ?_, e⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
        · exact h
        · subst h; exact absurd e.symm hq
      · rintro ⟨k, hk, e⟩; exact ⟨k, by omega, e⟩
    simp only [this]

/-- On the cell, the placement is HexGraphIso's segment. -/
theorem placeArr_cell {n : Nat} {cs : List Nat} {lab : Array Nat} {cell1 cell2 : Nat}
    (hlen : cs.length = cell2 + 1 - cell1) (h12 : cell1 < cell2) (h2n : cell2 < n)
    (hls : lab.size = n) (q : Nat) (hq1 : cell1 ≤ q) (hq2 : q ≤ cell2) :
    (placeArr cs (cmin cs) cell1 (members lab cell1 cs.length) n cs.length)[q]! =
      (writeSegment lab cell1 (segmentOf lab cell1 cs (countValues cs)))[q]! := by
  have hsz : cs.toArray.size = cs.length := List.size_toArray
  have hco := toArray_get! cs
  have hmem : ∀ q, q < cs.toArray.size → cmin cs ≤ cs.toArray[q]! := fun q hq => by
    rw [hco, getElem!_pos cs q (by omega)]; exact cmin_le (List.getElem_mem _)
  have hbd : ∀ q, q < cs.toArray.size → cs.toArray[q]! - cmin cs < cmax cs + 1 - cmin cs :=
    fun q hq => by
      have h1 := hmem q hq
      rw [hco, getElem!_pos cs q (by omega)] at h1 ⊢
      have := le_cmax (List.getElem_mem (l := cs) (by omega : q < cs.length))
      omega
  have hcv : countValues cs.toArray.toList =
      (List.range (cmax cs + 1 - cmin cs)).map (cmin cs + ·) := by
    rw [List.toList_toArray]; rfl
  have h := fold_getElem! lab cs.toArray (members lab cell1 cs.length)
    (Array.replicate n 0) cell1 (cmin cs) (cmax cs + 1 - cmin cs) hmem hbd hcv
    (fun o ho => members_get lab cell1 _ o (by omega)) (by simp; omega) (by omega) q hq1 (by omega)
  rw [List.toList_toArray] at h
  rw [placeArr, ← hsz]
  exact h

/-- Every position of the cell is some member's destination. -/
theorem dst_surj {cs : List Nat} {cell1 cell2 : Nat} (hlen : cs.length = cell2 + 1 - cell1)
    (q : Nat) (hq1 : cell1 ≤ q) (hq2 : q ≤ cell2) :
    ∃ k, k < cs.length ∧ dst cs (cmin cs) cell1 k = q := by
  have hsz : cs.toArray.size = cs.length := List.size_toArray
  have hbd : ∀ q, q < cs.toArray.size → cs.toArray[q]! - cmin cs < cmax cs + 1 - cmin cs :=
    fun q hq => by
      rw [toArray_get!, getElem!_pos cs q (by omega)]
      have := le_cmax (List.getElem_mem (l := cs) (by omega : q < cs.length))
      have := cmin_le (List.getElem_mem (l := cs) (by omega : q < cs.length))
      omega
  obtain ⟨o, ho, hoj⟩ := destOff_surj cs.toArray (cmin cs) _ hbd (q - cell1) (by omega)
  refine ⟨o, by omega, ?_⟩
  simp only [dst, dest]
  rw [destOff] at hoj
  omega

theorem dst_range {cs : List Nat} {cell1 : Nat} (o : Nat) (ho : o < cs.length) :
    cell1 ≤ dst cs (cmin cs) cell1 o ∧ dst cs (cmin cs) cell1 o < cell1 + cs.length := by
  have hsz : cs.toArray.size = cs.length := List.size_toArray
  have h := dest_range cs.toArray (cmin cs) (cmax cs + 1 - cmin cs) cell1 (fun q hq => by
      rw [toArray_get!, getElem!_pos cs q (by omega)]
      have := le_cmax (List.getElem_mem (l := cs) (by omega : q < cs.length))
      have := cmin_le (List.getElem_mem (l := cs) (by omega : q < cs.length))
      omega) o (by omega)
  rw [hsz] at h
  exact h

/-- The final `workperm` values on the cell. -/
theorem wpv_cell {n : Nat} {cs : List Nat} {lab : Array Nat} {cell1 cell2 : Nat}
    (hlen : cs.length = cell2 + 1 - cell1) (h12 : cell1 < cell2) (h2n : cell2 < n)
    (hls : lab.size = n) (wv0 : Nat → Int) (q : Nat) (hq1 : cell1 ≤ q) (hq2 : q ≤ cell2) :
    wpv cs (cmin cs) cell1 (members lab cell1 cs.length) n cs.length wv0 q =
      ((writeSegment lab cell1 (segmentOf lab cell1 cs (countValues cs)))[q]! : Int) := by
  rw [wpv, if_pos (dst_surj hlen q hq1 hq2), placeArr_cell hlen h12 h2n hls q hq1 hq2]

theorem seg_len {n : Nat} {cs : List Nat} (lab : Array Nat) (cell1 : Nat) (hne : cs ≠ []) :
    (segmentOf lab cell1 cs (countValues cs)).length = cs.length := by
  have h := seg_length lab cs.toArray cell1 (cmin cs) (cmax cs + 1 - cmin cs)
    (fun q hq => by
      rw [toArray_get!, getElem!_pos cs q (by simpa using hq)]; exact cmin_le (List.getElem_mem _))
    (fun q hq => by
      have hq' : q < cs.length := by simpa using hq
      rw [toArray_get!, getElem!_pos cs q hq']
      have := cmin_le (List.getElem_mem hq')
      have := le_cmax (List.getElem_mem hq')
      omega)
    (by rw [List.toList_toArray]; rfl)
  rw [List.toList_toArray] at h
  simpa using h

/-! ## `nontrivialCell` -/

theorem nontrivialCell_eqc {n : Nat} (ctx : Ctx n) (level : Nat) (ws : VSet n) {cell1 cell2 : Nat}
    (st : RefineSt n) (h12 : cell1 < cell2)
    (he : cmin (countsOf ctx st.lab ws cell1 cell2) = cmax (countsOf ctx st.lab ws cell1 cell2)) :
    nontrivialCell ctx level ws cell1 cell2 st =
      { st with longcode := mash st.longcode (cmin (countsOf ctx st.lab ws cell1 cell2) + cell1) } := by
  rw [nontrivialCell, if_neg (by simp; omega), if_pos (by simp only [beq_iff_eq]; exact he)]

theorem nontrivialCell_nec {n : Nat} (ctx : Ctx n) (level : Nat) (ws : VSet n) {cell1 cell2 : Nat}
    (st : RefineSt n) (h12 : cell1 < cell2)
    (he : cmin (countsOf ctx st.lab ws cell1 cell2) ≠ cmax (countsOf ctx st.lab ws cell1 cell2)) :
    nontrivialCell ctx level ws cell1 cell2 st =
      nontrivialFix cell1
        { windowScan level cell1 cell2 (countsOf ctx st.lab ws cell1 cell2)
            (countValues (countsOf ctx st.lab ws cell1 cell2)) cell1 (-1) st with
          lab := writeSegment st.lab cell1 (segmentOf st.lab cell1 (countsOf ctx st.lab ws cell1 cell2)
            (countValues (countsOf ctx st.lab ws cell1 cell2))) } := by
  rw [nontrivialCell, if_neg (by simp; omega), if_neg (by simp only [beq_iff_eq]; exact he)]
  simp only [windowScan_lab]

/-! ## Active-set words -/

theorem setRep_or {n : Nat} {w : BitVec 64} {s : VSet n} (h : SetRep (fun _ => w) 1 s) {v : Nat}
    (hv : v < n) : SetRep (fun _ => w ||| bitAt v) 1 (s.insert v) := by
  have h64 : v < 64 := by have := h.1; omega
  have := setRep_insert h hv
  refine ⟨this.1, fun u hu => ?_⟩
  rw [← this.2 u hu]
  simp only [SetwordsMem, Nat.mod_eq_of_lt h64, show v / 64 = 0 by omega, show u / 64 = 0 by omega,
    if_true]

theorem setRep_erase {n : Nat} {w : BitVec 64} {s : VSet n} (h : SetRep (fun _ => w) 1 s)
    {v : Nat} (hv : v < 64) : SetRep (fun _ => w &&& ~~~bitAt v) 1 (s.erase v) := by
  refine ⟨h.1, fun u hu => ?_⟩
  rw [VSet.mem_erase, ← h.2 u hu]
  simp only [SetwordsMem, show u / 64 = 0 by omega, Nat.mod_eq_of_lt hu, BitVec.getMsbD_and,
    BitVec.getMsbD_not, getMsbD_bitAt hv hu]
  by_cases e : u = v
  · subst e; simp [hu]
  · simp [e, Ne.symm e, hu]

theorem setRep_mem {n : Nat} {w : BitVec 64} {s : VSet n} (h : SetRep (fun _ => w) 1 s) {v : Nat}
    (hv : v < 64) : s.mem v = w.getMsbD v := by
  rw [← h.2 v (by omega)]
  simp [SetwordsMem, Nat.mod_eq_of_lt hv, show v / 64 = 0 by omega]

end Track4.Fn.Refine1.Place
