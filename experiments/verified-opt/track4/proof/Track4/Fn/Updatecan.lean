import Track4.Lib.Canon
import Track4.Fn.Permset
import Track4.Fn.Free
import NautyVerified.Spec.Updatecan
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics
import Track4.Fn.T3Permset.Contract

/-!
# Functional correctness of gcc's `updatecan`

`updatecan(g, canong, lab, samerows, m, n)` (naugraph.c): `DYNALLOC1` naugraph.c's `workperm`
(at least `n` ints: if the cached size is too small, `free` the old block and `nauty_zalloc` a new
one), fill it with the inverse of `lab`, then set rows `samerows .. n-1` of `canong` to the
images under it of rows `lab[i]` of `g` (`permset`). The result is HexGraphIso's
`updatecan ⟨rows⟩ canong lab samerows`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn

open Track4.Dense Track4.NautyState
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

namespace Updatecan

/-! ## Memory -/

/-- The caller's memory, opened: the graph's and `canong`'s words, `lab`, naugraph.c's statics `B`
with its `bucket` and `workset` blocks, the `workperm` part `W`, and `X` (the heap and the rest). -/
def Rest (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (W X : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
    (naugraphR.At B ⋆ (W ⋆ X))))

/-- The frame from the entry `rsp` `r` down: the six saved registers (`vs 0 = rbx` at `r - 48`,
…, `vs 5 = r15` at `r - 8`), the spills of `ecx` (`r - 64`) and `r9d` (`r - 60`), two unused
words, the return address, and above it `Rest`. -/
def Fr (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64) (Rest : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 8 (r - 48) vs 6 ⋆ (cell 4 (r - 64) c8 ⋆ (cell 4 (r - 60) c12 ⋆ (Owned 8 (r - 72) ⋆
    (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Rest)))))

theorem reserve128 (r : BitVec 64) :
    Reserve 128 r = Owned 48 (r - 128) ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 (r - 72) ⋆
      (Owned 4 (r - 64) ⋆ (Owned 4 (r - 60) ⋆ (Owned 8 (r - 56) ⋆ Owned 48 (r - 48)))))) := by
  rw [Reserve, show (128 : Nat) = 48 + (8 + (8 + (4 + (4 + (8 + 48))))) from rfl,
    Owned.split 48 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
    Owned.split 4 _ _ (by omega), Owned.split 4 _ _ (by omega), Owned.split 8 _ _ (by omega)]
  have e0 : r - BitVec.ofNat 64 (48 + (8 + (8 + (4 + (4 + (8 + 48)))))) = r - 128 := rfl
  rw [e0, show r - 128 + 48#64 = r - 80 by bv_omega, show r - 80 + 8#64 = r - 72 by bv_omega,
    show r - 72 + 8#64 = r - 64 by bv_omega, show r - 64 + 4#64 = r - 60 by bv_omega,
    show r - 60 + 4#64 = r - 56 by bv_omega, show r - 56 + 8#64 = r - 48 by bv_omega]

/-- The saved registers in the slots. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 0 = t.regs.rbx.toBitVec.toInt ∧ vs 1 = t.regs.rbp.toBitVec.toInt ∧
  vs 2 = t.regs.r12.toBitVec.toInt ∧ vs 3 = t.regs.r13.toBitVec.toInt ∧
  vs 4 = t.regs.r14.toBitVec.toInt ∧ vs 5 = t.regs.r15.toBitVec.toInt

/-- The caller's view at the entry, as the frame with unknown contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 128 r ⋆ X)) :
    ∃ vs c8 c12, m =⋆ Owned 48 (r - 128) ⋆ (Owned 8 (r - 80) ⋆ Fr r vs c8 c12 ra X) := by
  rw [reserve128] at h
  have h1 : m =⋆ Owned 48 (r - 128) ⋆ (Owned 8 (r - 80) ⋆ (Owned 48 (r - 48) ⋆
      (Owned 4 (r - 64) ⋆ (Owned 4 (r - 60) ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆
      (RetCell ra r ⋆ X))))))) := by ecancel
  obtain ⟨n1, n2, hv1, hd1, hn1, hn2⟩ := h1
  obtain ⟨n3, n4, hv2, hd2, hn3, hn4⟩ := hn2
  obtain ⟨m1, m2, hu, hd, h1a, h2⟩ := hn4
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 48) 6 m1 (by omega) h1a
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := h2
  obtain ⟨c8, hc8⟩ := cell_of_owned h3
  obtain ⟨m5, m6, hu'', hd'', h5, h6⟩ := h4
  obtain ⟨c12, hc12⟩ := cell_of_owned h5
  exact ⟨vs, c8, c12, n1, n2, hv1, hd1, hn1, n3, n4, hv2, hd2, hn3,
    m1, m2, hu, hd, hvs, m3, m4, hu', hd', hc8, m5, m6, hu'', hd'', hc12, h6⟩

/-- The memory in the body: `Owned 48 (r - 128)` (the callees' reservations), the word at
`r - 80` (`S`: free, or a callee's return address), and the frame. -/
abbrev BodyM (r : BitVec 64) (S : Mem 64 → Prop) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (W X : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 48 (r - 128) ⋆ (S ⋆ Fr r vs c8 c12 ra (Rest g c pl gw cw lab M n B W X))

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

theorem slot_load {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {Y : Mem 64 → Prop}
    (h : m =⋆ Owned 48 (r - 128) ⋆ (S ⋆ Fr r vs c8 c12 ra Y)) {i : Nat} (hi : i < 6) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 48) i)) ⋆ F := by
  unfold Fr at h
  exact CellsAt.load (show m =⋆ CellsAt 8 (r - 48) vs 6 ⋆ _ by ecancel) hi

theorem slot_store {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {Y : Mem 64 → Prop}
    (h : m =⋆ Owned 48 (r - 128) ⋆ (S ⋆ Fr r vs c8 c12 ra Y)) {i : Nat} (hi : i < 6)
    {a : BitVec 64} (ha : a = cellAddr 8 (r - 48) i) (v : Int) :
    m.storeInt a 8 v =⋆ Owned 48 (r - 128) ⋆ (S ⋆ Fr r (upd vs i v) c8 c12 ra Y) := by
  subst ha
  unfold Fr at h ⊢
  have e : ∀ V, (Owned 48 (r - 128) ⋆ (S ⋆ (CellsAt 8 (r - 48) V 6 ⋆ (cell 4 (r - 64) c8 ⋆
      (cell 4 (r - 60) c12 ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Y)))))))) =
      CellsAt 8 (r - 48) V 6 ⋆ (Owned 48 (r - 128) ⋆ (S ⋆ (cell 4 (r - 64) c8 ⋆
      (cell 4 (r - 60) c12 ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Y))))))) :=
    fun V => by ac_rfl
  rw [e] at h ⊢
  exact CellsAt.store h hi v

theorem c8_load {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {Y : Mem 64 → Prop}
    (h : m =⋆ Owned 48 (r - 128) ⋆ (S ⋆ Fr r vs c8 c12 ra Y)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 c8).At (r - 64)) ⋆ F := by
  unfold Fr at h
  exact ⟨_, show m =⋆ cell 4 (r - 64) c8 ⋆ _ by ecancel⟩

theorem c12_load {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {Y : Mem 64 → Prop}
    (h : m =⋆ Owned 48 (r - 128) ⋆ (S ⋆ Fr r vs c8 c12 ra Y)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 c12).At (r - 60)) ⋆ F := by
  unfold Fr at h
  exact ⟨_, show m =⋆ cell 4 (r - 60) c12 ⋆ _ by ecancel⟩

theorem c8_store {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {Y : Mem 64 → Prop}
    (h : m =⋆ Owned 48 (r - 128) ⋆ (S ⋆ Fr r vs c8 c12 ra Y)) {a : BitVec 64} (ha : a = r - 64)
    (v : Int) : m.storeInt a 4 v =⋆ Owned 48 (r - 128) ⋆ (S ⋆ Fr r vs v c12 ra Y) := by
  subst ha
  unfold Fr at h ⊢
  have e : ∀ V, (Owned 48 (r - 128) ⋆ (S ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (cell 4 (r - 64) V ⋆
      (cell 4 (r - 60) c12 ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Y)))))))) =
      cell 4 (r - 64) V ⋆ (Owned 48 (r - 128) ⋆ (S ⋆ (CellsAt 8 (r - 48) vs 6 ⋆
      (cell 4 (r - 60) c12 ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Y))))))) :=
    fun V => by ac_rfl
  rw [e] at h ⊢
  exact Mem.storeInt_sep _ 4 _ _ _ ⟨h, Int.toBytes_length _ _⟩ v

theorem c12_store {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {Y : Mem 64 → Prop}
    (h : m =⋆ Owned 48 (r - 128) ⋆ (S ⋆ Fr r vs c8 c12 ra Y)) {a : BitVec 64} (ha : a = r - 60)
    (v : Int) : m.storeInt a 4 v =⋆ Owned 48 (r - 128) ⋆ (S ⋆ Fr r vs c8 v ra Y) := by
  subst ha
  unfold Fr at h ⊢
  have e : ∀ V, (Owned 48 (r - 128) ⋆ (S ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (cell 4 (r - 64) c8 ⋆
      (cell 4 (r - 60) V ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Y)))))))) =
      cell 4 (r - 60) V ⋆ (Owned 48 (r - 128) ⋆ (S ⋆ (CellsAt 8 (r - 48) vs 6 ⋆
      (cell 4 (r - 64) c8 ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ Y))))))) :=
    fun V => by ac_rfl
  rw [e] at h ⊢
  exact Mem.storeInt_sep _ 4 _ _ _ ⟨h, Int.toBytes_length _ _⟩ v

/-- The width of each of naugraph.c's statics. -/
theorem ng_width (f : NaugraphF) : naugraphR.width f = 8 := by cases f <;> rfl

/-- `Rest` with naugraph.c's statics in front. -/
theorem body_ng (r : BitVec 64) (S : Mem 64 → Prop) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (W X : Mem 64 → Prop) :
    BodyM r S vs c8 c12 ra g c pl gw cw lab M n B W X = naugraphR.At B ⋆ (Owned 48 (r - 128) ⋆
      (S ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (cell 4 (r - 64) c8 ⋆ (cell 4 (r - 60) c12 ⋆
      (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
      (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (W ⋆ X)))))))))))) := by
  unfold BodyM Fr Rest; ac_rfl

theorem ng_load {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {g c pl : BitVec 64} {gw cw : Nat → BitVec 64} {lab : Array Nat}
    {M n : Nat} {B : NaugraphF → Int} {W X : Mem 64 → Prop}
    (h : m =⋆ BodyM r S vs c8 c12 ra g c pl gw cw lab M n B W X) (f : NaugraphF) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (B f)).At (naugraphR.addr f)) ⋆ F := by
  rw [body_ng] at h
  have := naugraphR.load h f
  rw [ng_width] at this
  exact ⟨_, this⟩

theorem ng_store {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {g c pl : BitVec 64} {gw cw : Nat → BitVec 64} {lab : Array Nat}
    {M n : Nat} {B : NaugraphF → Int} {W X : Mem 64 → Prop}
    (h : m =⋆ BodyM r S vs c8 c12 ra g c pl gw cw lab M n B W X) (f : NaugraphF)
    {a : BitVec 64} (ha : a = naugraphR.addr f) (v : Int) :
    m.storeInt a 8 v =⋆ BodyM r S vs c8 c12 ra g c pl gw cw lab M n (setF B f v) W X := by
  subst ha
  rw [body_ng] at h ⊢
  have := naugraphR.store h f v
  rwa [ng_width] at this

theorem ofNat_toNat_u64' (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The address of `disp(%reg)`. -/
theorem disp_addr (x : UInt64) (y : BitVec 64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 + y) =
      x.toBitVec + y := by
  rw [BitVec.setWidth_eq, ofNat_toNat_u64', BitVec.ofInt_toInt]
  simp

theorem disp8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide
theorem disp12 : BitVec.ofInt 64 (Int64.toInt 12) = 12#64 := by decide

theorem ofInt_i64 (x : Int64) : BitVec.ofInt 64 x.toInt = x.toBitVec := by
  rw [Int64.toInt, BitVec.ofInt_toInt]

/-- Normalise `kstep` addresses and values in the goal. -/
macro "unorm" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
  ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, ofInt_i64,
  Int64.toBitVec_ofNat])

/-- Normalise `kstep` values (unfolding the `let`s), with extra rewrites. -/
syntax "unormz" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| unormz [$ts,*]) => `(tactic| simp (config := { zetaDelta := true }) only [cellAddr,
    address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
    ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, ofInt_i64,
    Int64.toBitVec_ofNat, ofNat_toNat_shr0', Nat.shiftRight_zero, BitVec.ofNat_toNat, $ts,*])

/-- Normalise and prove a `kstep` address equation. -/
macro "uaddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
  ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, ofInt_i64,
  Int64.toBitVec_ofNat] <;> bv_omega))

def RowF (a : BitVec 64) (vs : Nat → Int) (M n v : Nat) : Mem 64 → Prop :=
  CellsAt 8 a vs (M * v) ⋆ CellsAt 8 (cellAddr 8 (cellAddr 8 a (M * v)) M)
    (fun x => vs (M * v + (M + x))) (M * (n - v - 1))

theorem row_eq (a : BitVec 64) (vs : Nat → Int) {M n v : Nat} (hv : v < n) :
    CellsAt 8 a vs (M * n) =
      CellsAt 8 (cellAddr 8 a (M * v)) (fun x => vs (M * v + x)) M ⋆ RowF a vs M n v := by
  have h : M * n = M * v + (M + M * (n - v - 1)) := by
    have e : n = v + (1 + (n - v - 1)) := by omega
    rw [congrArg (M * ·) e, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  unfold RowF
  rw [h, CellsAt.append, CellsAt.append 8 (cellAddr 8 a (M * v)) _ M]
  ac_rfl

theorem rowF_congr (a : BitVec 64) {vs ws : Nat → Int} {M n v : Nat}
    (h : ∀ j, (j < M * v ∨ M * v + M ≤ j) → vs j = ws j) : RowF a vs M n v = RowF a ws M n v := by
  unfold RowF
  rw [CellsAt.congr (n := M * v) (ws := ws) (fun j hj => h j (.inl hj)),
    CellsAt.congr (n := M * (n - v - 1)) (ws := fun x => ws (M * v + (M + x)))
      (fun j _ => h _ (.inr (by omega)))]

theorem setRep_congr {n : Nat} {ws ws' : Nat → BitVec 64} {M : Nat} {s : VSet n}
    (h : ∀ w < M, ws w = ws' w) (hs : SetRep ws M s) : SetRep ws' M s := by
  refine ⟨hs.1, fun v hv => ?_⟩
  rw [← hs.2 v hv]
  unfold NautyVerified.Spec.SetwordsMem
  rw [h (v / 64) (by omega)]

/-- Row `i` replaced. -/
def rowSet (cw w2 : Nat → BitVec 64) (M i : Nat) : Nat → BitVec 64 := fun j =>
  if M * i ≤ j ∧ j < M * i + M then w2 (j - M * i) else cw j

theorem rowSet_mem (c : BitVec 64) (cw w2 : Nat → BitVec 64) {M n i : Nat} (hi : i < n) :
    (CellsAt 8 (cellAddr 8 c (M * i)) (words w2) M ⋆ RowF c (words cw) M n i) =
      CellsAt 8 c (words (rowSet cw w2 M i)) (M * n) := by
  rw [row_eq c _ hi, rowF_congr c (vs := words (rowSet cw w2 M i)) (ws := words cw)]
  · congr 1
    exact CellsAt.congr fun j hj => by
      simp only [words, rowSet]; rw [if_pos (by omega)]; congr 2; omega
  · intro j hj; simp only [words, rowSet]; rw [if_neg (by omega)]

/-- `canong` after rows `samerows .. i-1`. -/
def cur {n : Nat} (rows : Array (VSet n)) (lab : Array Nat) (canong : Array (VSet n))
    (samerows i : Nat) : Array (VSet n) :=
  (List.range' samerows (i - samerows)).foldl (NautyVerified.Spec.canStep ⟨rows⟩ lab) canong

theorem cur_self {n : Nat} (rows : Array (VSet n)) (lab : Array Nat) (canong : Array (VSet n))
    (samerows : Nat) : cur rows lab canong samerows samerows = canong := by
  simp [cur]

theorem cur_succ {n : Nat} (rows : Array (VSet n)) (lab : Array Nat) (canong : Array (VSet n))
    {samerows i : Nat} (h : samerows ≤ i) :
    cur rows lab canong samerows (i + 1) =
      NautyVerified.Spec.canStep ⟨rows⟩ lab (cur rows lab canong samerows i) i := by
  unfold cur
  rw [show i + 1 - samerows = (i - samerows) + 1 by omega, List.range'_concat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul]
  congr 1; omega

theorem cur_size {n : Nat} (rows : Array (VSet n)) (lab : Array Nat) (canong : Array (VSet n))
    (samerows : Nat) : ∀ i, samerows ≤ i → (cur rows lab canong samerows i).size = canong.size
  | 0, h => by
    have : samerows = 0 := by omega
    subst this; simp [cur]
  | i + 1, h => by
    by_cases hs : samerows = i + 1
    · subst hs; rw [cur_self]
    · rw [cur_succ rows lab canong (by omega), NautyVerified.Spec.canStep, Array.set!_eq_setIfInBounds,
        Array.size_setIfInBounds, cur_size rows lab canong samerows i (by omega)]

theorem canStep_get {n : Nat} (rows : Array (VSet n)) (lab : Array Nat) (c : Array (VSet n))
    {i v : Nat} (hi : i < c.size) :
    (NautyVerified.Spec.canStep ⟨rows⟩ lab c i)[v]! =
      if v = i then rows[lab[i]!]!.permset (Hex.GraphIso.Nauty.invPerm lab) else c[v]! := by
  rw [NautyVerified.Spec.canStep, Array.set!_eq_setIfInBounds]
  by_cases h : v = i
  · subst h; simp [hi]
  · simp only [h, if_false]
    rw [getElem!_def, getElem!_def]
    simp [Ne.symm h]
    rw [getElem!_def]

section
attribute [local instance] chunk047_layout

noncomputable abbrev A (k : Nat) : Int64 := chunk047.toExecutable.addrOf k

theorem c47a22 : A 22 = 0x407c2a := by decide

theorem body_s80 (r : BitVec 64) (S : Mem 64 → Prop) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (W X : Mem 64 → Prop) :
    BodyM r S vs c8 c12 ra g c pl gw cw lab M n B W X =
      S ⋆ (Owned 48 (r - 128) ⋆ Fr r vs c8 c12 ra (Rest g c pl gw cw lab M n B W X)) := by
  unfold BodyM; rw [sep_comm_l]

theorem ofNat_u64_32 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

/-- The callee-saved registers before the loops. -/
structure Regs0 (g c pl : BitVec 64) (M n : Nat) (s : MachineData) : Prop where
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 M
  rbp : s.regs.rbp.toBitVec = g
  r12 : s.regs.r12.toBitVec = pl
  r13 : s.regs.r13.toBitVec = BitVec.ofNat 64 n
  r14 : s.regs.r14.toBitVec = c

theorem Regs0.of_saved {g c pl : BitVec 64} {M n : Nat} {s s' : MachineData}
    (h : Regs0 g c pl M n s) (hs : SysV.SavedRegs s s') : Regs0 g c pl M n s' := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hs
  exact ⟨h1 ▸ h.rbx, h2 ▸ h.rbp, h3 ▸ h.r12, h4 ▸ h.r13, h5 ▸ h.r14⟩

/-- At `nauty_zalloc`'s entry. -/
def AtZ (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (g c pl : BitVec 64) (gw cw : Nat → BitVec 64)
    (lab : Array Nat) (M n samerows : Nat) (B : NaugraphF → Int) (W X : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = r - 80 ∧ s.df = false ∧ s.regs.rdi.toNat = 4 * n ∧ Regs0 g c pl M n s ∧
  ∃ c8 c12, BitVec.ofInt 32 c8 = BitVec.ofNat 32 samerows ∧ BitVec.ofInt 32 c12 = BitVec.ofNat 32 n ∧
    s.dmem =⋆ BodyM r (RetCell (A 23) (r - 80)) vs c8 c12 ra g c pl gw cw lab M n
      (setF B .workpermSz n) W X

theorem toInt_ofNat64 {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = n := by
  unfold BitVec.toInt; simp only [BitVec.toNat_ofNat]; split <;> omega

theorem toInt_ofNat32 {n : Nat} (h : n < 2 ^ 31) : (BitVec.ofNat 32 n).toInt = n := by
  unfold BitVec.toInt; simp only [BitVec.toNat_ofNat]; split <;> omega

theorem ofInt_ofNat32 (x : UInt64) :
    BitVec.ofInt 32 (BitVec.ofNat 32 x.toNat).toInt = x.toBitVec.setWidth 32 := by
  rw [BitVec.ofInt_toInt, ofNat_u64_32]

open Track4.IO (rip_addr) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407c12`: `lea (,%r13,4), %rdi`, the spills, `workperm_sz = n`, `call nauty_zalloc`. -/
theorem alloc_seg (t s : MachineData) (vs : Nat → Int) (c8 c12 : Int)
    (ra : Int64) (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat)
    (M n samerows : Nat) (B : NaugraphF → Int) (W X : Mem 64 → Prop) (hn : n < 2 ^ 30)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72) (hdf : s.df = false)
    (hregs : Regs0 g c pl M n s)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 samerows)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hm : s.dmem =⋆ BodyM t.regs.rsp.toBitVec (Owned 8 (t.regs.rsp.toBitVec - 80)) vs c8 c12 ra
      g c pl gw cw lab M n B W X) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => st.pc = A 23 + -23567 ∧
        AtZ t.regs.rsp.toBitVec vs ra g c pl gw cw lab M n samerows B W X st.data) ⟨s, A 17⟩ := by
  obtain ⟨F1, hF1⟩ := c12_load hm
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  unorm
  have hm1 := c12_store hm (a := s.regs.rsp.toBitVec + 12) (by rw [hrsp]; bv_omega)
    (BitVec.ofNat 32 s.regs.r9.toNat).toInt
  generalize Mem.storeInt s.dmem _ 4 _ = dm1 at hm1 ⊢
  clear hF1 F1
  obtain ⟨F2, hF2⟩ := c8_load hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  unorm
  have hm2 := c8_store hm1 (a := s.regs.rsp.toBitVec + 8) (by rw [hrsp]; bv_omega)
    (BitVec.ofNat 32 s.regs.rcx.toNat).toInt
  generalize Mem.storeInt dm1 _ 4 _ = dm2 at hm2 ⊢
  clear hF2 F2
  obtain ⟨F3, hF3⟩ := ng_load hm2 .workpermSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF3 ?_
    simp only [address_size, rip_addr, c47a22]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr, c47a22]
  have hm3 := ng_store hm2 .workpermSz (a := ((0x407c2a : Int64) + 165766).toBitVec) (by decide)
    s.regs.r13.toBitVec.toInt
  generalize Mem.storeInt dm2 _ 8 _ = dm3 at hm3 ⊢
  clear hF3 F3
  rw [body_s80] at hm3
  obtain ⟨bs, hbs, hm4⟩ := Owned.elim hm3
  rw [← c47a22]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hm4 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact hbs
  kstep 0
  tactic =>
  unorm
  have h13 : s.regs.r13.toBitVec.toInt = (n : Int) := by
    rw [hregs.r13, toInt_ofNat64 (by omega)]
  rw [h13] at hm4
  refine .done _ ⟨rfl, ?_, hdf, ?_, ⟨hregs.rbx, hregs.rbp, hregs.r12, hregs.r13, hregs.r14⟩,
    _, _, by rw [ofInt_ofNat32, hrcx], by rw [ofInt_ofNat32, hr9], ?_⟩
  · show s.regs.rsp.toBitVec - 8#64 = _
    rw [hrsp]; bv_omega
  · show (0#64 + s.regs.r13.toBitVec * BitVec.ofInt 64 ↑4 + 0).toNat = _
    rw [hregs.r13, show BitVec.ofInt 64 4 = 4#64 from rfl]
    bv_omega
  · rw [body_s80, show s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 80 by rw [hrsp]; bv_omega]
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨sep_at_eq hm4 rfl, hbs⟩ _

theorem ofInt_toInt_bytes (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 0)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 1)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 2)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 3)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 4)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 5)))) = t.regs.r15 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  rw [h0, h1, h2, h3, h4, h5]
  exact ⟨ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _,
    ofInt_toInt_bytes _, ofInt_toInt_bytes _⟩

theorem ret_load {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {Y : Mem 64 → Prop}
    (h : m =⋆ Owned 48 (r - 128) ⋆ (S ⋆ Fr r vs c8 c12 ra Y)) :
    ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold Fr at h
  exact ⟨_, by ecancel⟩

/-- Back to the caller's view: the frame is the reservation again. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {c8 c12 : Int} {ra : Int64}
    {Y : Mem 64 → Prop} (h : m =⋆ Owned 48 (r - 128) ⋆ (Owned 8 (r - 80) ⋆ Fr r vs c8 c12 ra Y)) :
    m =⋆ Owned 8 r ⋆ (Reserve 128 r ⋆ Y) := by
  unfold Fr at h
  have h' : m =⋆ Owned 48 (r - 128) ⋆ (Owned 8 (r - 80) ⋆ (Owned 48 (r - 48) ⋆ (Owned 4 (r - 64) ⋆
      (Owned 4 (r - 60) ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (Owned 8 r ⋆ Y))))))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun m' h => CellsAt.owned 8 _ vs 6 m' (by omega) h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h)
      (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h) h)
      h) h) h) h
  rw [reserve128]
  have e : (Owned 8 r ⋆ ((Owned 48 (r - 128) ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 (r - 72) ⋆
      (Owned 4 (r - 64) ⋆ (Owned 4 (r - 60) ⋆ (Owned 8 (r - 56) ⋆ Owned 48 (r - 48))))))) ⋆ Y)) =
      (Owned 48 (r - 128) ⋆ (Owned 8 (r - 80) ⋆ (Owned 48 (r - 48) ⋆ (Owned 4 (r - 64) ⋆
      (Owned 4 (r - 60) ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (Owned 8 r ⋆ Y)))))))) := by
    ac_rfl
  rw [e]; exact h'

/-- The final state: returned to `ra`, with `Y` the caller's memory. -/
def Done (t : MachineData) (ra : Int64) (Y : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 128 Y ra t st.data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407cc8`: `add $24, %rsp`, the six `pop`s and `ret`. -/
theorem exit_seg (t s : MachineData) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (Y : Mem 64 → Prop) (hsl : SavedOk t vs)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72) (hdf : s.df = false)
    (hmem : s.dmem =⋆ Owned 48 (t.regs.rsp.toBitVec - 128) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 80) ⋆
      Fr t.regs.rsp.toBitVec vs c8 c12 ra Y)) :
    Eventually (step1 chunk047.toExecutable) (Done t ra Y) ⟨s, A 67⟩ := by
  obtain ⟨F0, h0⟩ := slot_load hmem (i := 0) (by omega)
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := slot_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 5) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := slots_regs hsl
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq h0 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h1 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, hdf, ⟨e0, e1, e2, e3, e4, e5⟩, ret_mem hmem⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega

theorem lab_load {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {g c pl : BitVec 64} {gw cw : Nat → BitVec 64} {lab : Array Nat}
    {M n : Nat} {B : NaugraphF → Int} {W X : Mem 64 → Prop}
    (h : m =⋆ BodyM r S vs c8 c12 ra g c pl gw cw lab M n B W X) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt lab i)).At (cellAddr 4 pl i)) ⋆ F := by
  unfold BodyM Fr Rest at h
  exact CellsAt.load (show m =⋆ CellsAt 4 pl (arrInt lab) n ⋆ _ by ecancel) hi

theorem lab_sx {lab : Array Nat} {i : Nat} (h : lab[i]! < 2 ^ 31) :
    (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt lab i)))).signExtend 64 =
      BitVec.ofNat 64 lab[i]! := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast,
    BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- The callee-saved registers in the second loop, at row `i`. -/
structure LoopRegs (g c pl : BitVec 64) (M n i : Nat) (s : MachineData) : Prop where
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 M
  rbp : s.regs.rbp.toBitVec = g
  r12 : s.regs.r12.toBitVec = cellAddr 4 pl n
  r13 : s.regs.r13.toBitVec = cellAddr 4 pl i
  r14 : s.regs.r14.toBitVec = cellAddr 8 c (M * i)
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (8 * M)

theorem LoopRegs.of_saved {g c pl : BitVec 64} {M n i : Nat} {s s' : MachineData}
    (h : LoopRegs g c pl M n i s) (hs : SysV.SavedRegs s s') : LoopRegs g c pl M n i s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  exact ⟨h1 ▸ h.rbx, h2 ▸ h.rbp, h3 ▸ h.r12, h4 ▸ h.r13, h5 ▸ h.r14, h6 ▸ h.r15⟩

/-- At `permset`'s entry, for row `i`. -/
def AtP (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64) (g c pl : BitVec 64)
    (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat) (B : NaugraphF → Int)
    (W X : Mem 64 → Prop) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = r - 80 ∧ s.df = false ∧
  s.regs.rdi.toBitVec = cellAddr 8 g (M * lab[i]!) ∧ s.regs.rsi.toBitVec = cellAddr 8 c (M * i) ∧
  s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
  s.regs.rcx.toBitVec = BitVec.ofInt 64 (B .workperm) ∧ LoopRegs g c pl M n (i + 1) s ∧
  s.dmem =⋆ BodyM r (RetCell (A 65) (r - 80)) vs c8 c12 ra g c pl gw cw lab M n B W X

theorem c47a58 : A 58 = 0x407cab := by decide

open Track4.IO (rip_addr) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407ca0`, the second loop's body: the arguments of `permset` for row `i`, and the call. -/
theorem body_seg (t s : MachineData) (vs : Nat → Int) (c8 c12 : Int)
    (ra : Int64) (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat)
    (M n : Nat) (B : NaugraphF → Int) (W X : Mem 64 → Prop) (i : Nat) (hi : i < n)
    (hlab : lab[i]! < 2 ^ 31) (hM : M < 2 ^ 25)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72) (hdf : s.df = false)
    (hregs : LoopRegs g c pl M n i s)
    (hm : s.dmem =⋆ BodyM t.regs.rsp.toBitVec (Owned 8 (t.regs.rsp.toBitVec - 80)) vs c8 c12 ra
      g c pl gw cw lab M n B W X) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => st.pc = A 65 + 11325 ∧
        AtP t.regs.rsp.toBitVec vs c8 c12 ra g c pl gw cw lab M n B W X i st.data) ⟨s, A 55⟩ := by
  obtain ⟨F1, hF1⟩ := lab_load hm hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    unorm; rw [hregs.r13]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  unorm
  rw [lab_sx hlab]
  clear hF1 F1
  obtain ⟨F2, hF2⟩ := ng_load hm .workperm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    simp only [address_size, rip_addr, c47a58]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [rip_addr, c47a58]
  rw [← c47a58]
  clear hF2 F2
  have hm' := hm
  rw [sep_comm_l] at hm'
  obtain ⟨bs, hbs, hm4⟩ := Owned.elim hm'
  sym =>
  kstep 7
  case h_mem => tactic =>
    refine sep_at_eq hm4 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r13v _ r14v _ v5 _ _ _ _ _ rdiv _ rspv
  have h15 := hregs.r15
  have hrspv : rspv = t.regs.rsp.toBitVec - 80 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  have hr13 : r13v = cellAddr 4 pl (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hregs.r13, cellAddr]
    bv_omega
  have hr14 : r14v = cellAddr 8 c (M * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hregs.r14, h15, cellAddr]
    rw [Nat.mul_succ]
    generalize M * i = k
    bv_omega
  have hrdi : rdiv = cellAddr 8 g (M * lab[i]!) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hregs.rbp, h15, cellAddr]
    rw [← BitVec.ofNat_mul, show lab[i]! * (8 * M) = 8 * (M * lab[i]!) by
      rw [Nat.mul_comm, Nat.mul_assoc]]
  clear_value r13v r14v rdiv rspv
  subst hrspv hr13 hr14 hrdi
  refine .done _ ⟨rfl, rfl, hdf, rfl, hregs.r14, ?_, ?_, ⟨hregs.rbx, hregs.rbp, hregs.r12, rfl, rfl, h15⟩, ?_⟩
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbx.toNat)) = _
    rw [ofNat_u64_32, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, hregs.rbx]
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (B NaugraphF.workperm))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl]
  · unfold BodyM; rw [sep_comm_l]
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm4, hbs⟩ _

/-- The same machine state but for the flags. -/
def SameF (s s' : MachineData) : Prop :=
  s'.regs = s.regs ∧ s'.dmem = s.dmem ∧ s'.df = s.df ∧ s'.rom = s.rom

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After `permset` for row `i`: `cmp %r12, %r13; jne L407ca0`, the next row or the exit. -/
theorem back_seg (s : MachineData) (g c pl : BitVec 64) (M n i : Nat) (hi : i < n) (hn : n < 2 ^ 30)
    (hregs : LoopRegs g c pl M n (i + 1) s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => SameF s st.data ∧ ((i + 1 = n ∧ st.pc = A 67) ∨ (i + 1 < n ∧ st.pc = A 55)))
      ⟨s, A 65⟩ := by
  sym => kstep 2; tactic =>
  rename_i v _
  have hv : v = cellAddr 4 pl (i + 1) - cellAddr 4 pl n := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_u64', hregs.r13,
      hregs.r12, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v; subst hv
  by_cases h : i + 1 = n
  · have e : (cellAddr 4 pl (i + 1) - cellAddr 4 pl n == BitVec.zero 64) = true := by
      subst h; simp [BitVec.zero]
    simp only [e, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨⟨rfl, rfl, rfl, rfl⟩, .inl ⟨h, rfl⟩⟩
  · have e : (cellAddr 4 pl (i + 1) - cellAddr 4 pl n == BitVec.zero 64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero, cellAddr]
      intro he; apply h
      have he2 : pl + BitVec.ofNat 64 (4 * (i + 1)) = pl + BitVec.ofNat 64 (4 * n) := by
        rw [← BitVec.sub_add_cancel (pl + BitVec.ofNat 64 (4 * (i + 1))) (pl + BitVec.ofNat 64 (4 * n)),
          he]
        exact BitVec.zero_add _
      have he' := congrArg BitVec.toNat he2
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at he'
      omega
    simp only [e, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨⟨rfl, rfl, rfl, rfl⟩, .inr ⟨by omega, rfl⟩⟩

theorem lea_dec (n samerows : Nat) (hn : n < 2 ^ 30) (hle : ¬ n ≤ samerows) : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
        (BitVec.ofNat 32 n - BitVec.ofNat 32 samerows) + (-1 : Int64).toBitVec)) =
        BitVec.ofNat 64 (n - samerows - 1) := by
  have e1 : BitVec.ofNat 32 n - BitVec.ofNat 32 samerows = BitVec.ofNat 32 (n - samerows) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 (n - samerows)) = BitVec.ofNat 64 (n - samerows) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have e3 : BitVec.ofNat 64 (n - samerows) + (-1 : Int64).toBitVec = BitVec.ofNat 64 (n - samerows - 1) := by
    rw [show (-1 : Int64).toBitVec = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  rw [e1, e2, e3, BitVec.setWidth_ofNat_of_le (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- Where the second loop's set-up leads: the exit (no row to set) or row `samerows`. -/
def MidQ (s : MachineData) (g c pl : BitVec 64) (M n samerows : Nat) (st : MachineState) : Prop :=
  st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.rom = s.rom ∧
  ((n ≤ samerows ∧ st.pc = A 67) ∨ (samerows < n ∧ st.pc = A 55 ∧ LoopRegs g c pl M n samerows st.data))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407c70`: the second loop's set-up. -/
theorem mid_seg (s : MachineData) (g c pl : BitVec 64) (M n samerows : Nat) (hn : n < 2 ^ 30)
    (hsr : samerows ≤ n) (hM : M < 2 ^ 25) (hregs : Regs0 g c pl M n s)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 samerows)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) :
    Eventually (step1 chunk047.toExecutable) (MidQ s g c pl M n samerows) ⟨s, A 40⟩ := by
  sym => kstep 4; tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  have hsx : ∀ x : UInt64, ∀ k : Nat, x.toBitVec.setWidth 32 = BitVec.ofNat 32 k → k < 2 ^ 31 →
      BitVec.signExtend 64 (BitVec.ofNat 32 x.toNat) = BitVec.ofNat 64 k := by
    intro x k hx hk
    rw [ofNat_u64_32, hx, BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega)]
    apply BitVec.eq_of_toNat_eq; simp; omega
  simp only [hsx _ _ hrcx (by omega), hsx _ _ hregs.rbx (by omega), BitVec.ofNat_toNat,
    BitVec.setWidth_eq, show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
    show (3 : Nat) < 64 from by decide, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 4; tactic =>
  rename_i _ _ v6 _ _ _ _ _ v1 _ v32 _
  have hv32 : v32 = BitVec.ofNat 32 n - BitVec.ofNat 32 samerows := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, hr9, hrcx]
  clear_value v32; subst hv32
  sym => kstep 1; tactic =>
  simp only [ofNat_u64_32, hr9, hrcx]
  rw [cond_le32, toInt_ofNat32 (show n < 2 ^ 31 by omega),
    toInt_ofNat32 (show samerows < 2 ^ 31 by omega)]
  simp only [Int.ofNat_le]
  by_cases hle : n ≤ samerows
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, .inl ⟨hle, rfl⟩⟩
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 4; tactic =>
    have hd2 : BitVec.ofNat 64 (n - samerows - 1) + BitVec.ofNat 64 samerows =
        BitVec.ofNat 64 (n - 1) := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    have hsh : BitVec.ofNat 64 M <<< 3 = BitVec.ofNat 64 (8 * M) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (a := M) (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    unormz [hr9, hrcx, lea_dec n samerows hn hle, hd2, hsh, hregs.r12, hregs.r14]
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, rfl, rfl, .inr ⟨by omega, rfl, ⟨hregs.rbx, hregs.rbp, ?_, ?_, ?_, rfl⟩⟩⟩
    · unormz [hregs.r12]
      rw [show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_mul]
      omega
    · unormz []
      rw [show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_mul]
      omega
    · unormz []
      rw [← BitVec.ofNat_mul, BitVec.add_comm, show samerows * (8 * M) = 8 * (M * samerows) by
        rw [Nat.mul_comm, Nat.mul_assoc]]

/-- `workperm`'s block: `n` cells holding `vals`, then the rest of the `cap` cells. -/
def WP (P : BitVec 64) (cap n : Nat) (vals : Nat → Int) : Mem 64 → Prop :=
  CellsAt 4 P vals n ⋆ Owned (4 * (cap - n)) (cellAddr 4 P n)

theorem body_wp (r : BitVec 64) (S : Mem 64 → Prop) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (P : BitVec 64) (cap : Nat) (V : Nat → Int) (X : Mem 64 → Prop) :
    BodyM r S vs c8 c12 ra g c pl gw cw lab M n B (WP P cap n V) X = CellsAt 4 P V n ⋆
      (Owned 48 (r - 128) ⋆ (S ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (cell 4 (r - 64) c8 ⋆
      (cell 4 (r - 60) c12 ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆
      (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 8 c (words cw) (M * n) ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (naugraphR.At B ⋆
      (Owned (4 * (cap - n)) (cellAddr 4 P n) ⋆ X))))))))))))) := by
  unfold BodyM Fr Rest WP; ac_rfl

theorem wp_store {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {g c pl : BitVec 64} {gw cw : Nat → BitVec 64} {lab : Array Nat}
    {M n : Nat} {B : NaugraphF → Int} {P : BitVec 64} {cap : Nat} {V : Nat → Int}
    {X : Mem 64 → Prop}
    (h : m =⋆ BodyM r S vs c8 c12 ra g c pl gw cw lab M n B (WP P cap n V) X) {j : Nat} (hj : j < n)
    {a : BitVec 64} (ha : a = cellAddr 4 P j) (v : Int) :
    m.storeInt a 4 v =⋆ BodyM r S vs c8 c12 ra g c pl gw cw lab M n B (WP P cap n (upd V j v)) X := by
  subst ha
  rw [body_wp] at h ⊢
  exact CellsAt.store h hj v

theorem wp_load {m : Mem 64} {r : BitVec 64} {S : Mem 64 → Prop} {vs : Nat → Int}
    {c8 c12 : Int} {ra : Int64} {g c pl : BitVec 64} {gw cw : Nat → BitVec 64} {lab : Array Nat}
    {M n : Nat} {B : NaugraphF → Int} {P : BitVec 64} {cap : Nat} {V : Nat → Int}
    {X : Mem 64 → Prop}
    (h : m =⋆ BodyM r S vs c8 c12 ra g c pl gw cw lab M n B (WP P cap n V) X) {j : Nat} (hj : j < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V j)).At (cellAddr 4 P j)) ⋆ F := by
  rw [body_wp] at h
  exact CellsAt.load h hj

/-- At `L407c70`, after the first loop. -/
def At40 (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64) (g c pl : BitVec 64)
    (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n samerows : Nat) (B : NaugraphF → Int)
    (W X : Mem 64 → Prop) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = r - 72 ∧ s.df = false ∧ Regs0 g c pl M n s ∧
  s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 samerows ∧
  s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
  s.dmem =⋆ BodyM r (Owned 8 (r - 80)) vs c8 c12 ra g c pl gw cw lab M n B W X

theorem idx4 (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 k * BitVec.ofInt 64 ((4 : Nat) : Int) + 0 = cellAddr 4 a k := by
  rw [show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, cellAddr]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul]
  omega

/-- In the first loop, at `k`. -/
def InvAt (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64) (g c pl : BitVec 64)
    (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n samerows : Nat) (B : NaugraphF → Int)
    (P : BitVec 64) (cap : Nat) (vals : Nat → Int) (X : Mem 64 → Prop) (k : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsi.toBitVec = P ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 k ∧
  At40 r vs c8 c12 ra g c pl gw cw lab M n samerows B
    (WP P cap n (Track4.Canon.written lab n vals k)) X s

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One step of `L407c60`: `workperm[lab[k]] = k; ++k`. -/
theorem inv_step (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n samerows : Nat)
    (B : NaugraphF → Int) (P : BitVec 64) (cap : Nat) (vals : Nat → Int) (X : Mem 64 → Prop)
    (hn : n < 2 ^ 30) (hlab : ∀ j < n, lab[j]! < n) (k : Nat) (hk : k < n) (s : MachineData)
    (hs : InvAt r vs c8 c12 ra g c pl gw cw lab M n samerows B P cap vals X k s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => (k + 1 = n ∧ st.pc = A 40 ∨ k + 1 < n ∧ st.pc = A 34) ∧
        InvAt r vs c8 c12 ra g c pl gw cw lab M n samerows B P cap vals X (k + 1) st.data)
      ⟨s, A 34⟩ := by
  obtain ⟨hrsi, hrax, hrsp, hdf, hregs, hrcx, hr9, hm⟩ := hs
  have hlk := hlab k hk
  obtain ⟨F1, hF1⟩ := lab_load hm hk
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    unormz [hregs.r12, hrax, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [lab_sx (by omega)]
  clear hF1 F1
  obtain ⟨F2, hF2⟩ := wp_load hm hlk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    unormz [hrsi, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  unormz [hrsi, idx4, hrax]
  have hv : (BitVec.ofNat 32 s.regs.rax.toNat).toInt = (k : Int) := by
    have : s.regs.rax.toNat = k := by
      rw [← UInt64.toNat_toBitVec, hrax, BitVec.toNat_ofNat]; omega
    rw [this, toInt_ofNat32 (by omega)]
  rw [hv]
  have hm2 := wp_store hm hlk (a := P + BitVec.ofNat 64 (4 * lab[k]!)) rfl (k : Int)
  rw [Track4.Canon.written_succ lab n vals k hlk] at hm2
  generalize Mem.storeInt s.dmem (P + BitVec.ofNat 64 (4 * lab[k]!)) 4 (k : Int) = m2 at hm2 ⊢
  clear hF2 F2 hm
  sym =>
  kstep 3
  tactic =>
  rename_i v1 _ v _
  have hv1 : v1 = BitVec.ofNat 64 (k + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_u64', hrax,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  clear_value v1; subst hv1
  have hv : v = BitVec.ofNat 64 n - BitVec.ofNat 64 (k + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_u64', hregs.r13,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v; subst hv
  by_cases h : k + 1 = n
  · have e : (BitVec.ofNat 64 n - BitVec.ofNat 64 (k + 1) == BitVec.zero 64) = true := by
      subst h; simp [BitVec.zero]
    simp only [e, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨.inl ⟨h, rfl⟩,
      ⟨hrsi, rfl, hrsp, hdf, ⟨hregs.1, hregs.2, hregs.3, hregs.4, hregs.5⟩, hrcx, hr9, hm2⟩⟩
  · have e : (BitVec.ofNat 64 n - BitVec.ofNat 64 (k + 1) == BitVec.zero 64) = false := by
      rw [cond_z64]; simp only [decide_eq_false_iff_not]
      intro he; apply h
      have he' := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at he'
      omega
    simp only [e, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨.inr ⟨by omega, rfl⟩,
      ⟨hrsi, rfl, hrsp, hdf, ⟨hregs.1, hregs.2, hregs.3, hregs.4, hregs.5⟩, hrcx, hr9, hm2⟩⟩

theorem inv_loop (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n samerows : Nat)
    (B : NaugraphF → Int) (P : BitVec 64) (cap : Nat) (vals : Nat → Int) (X : Mem 64 → Prop)
    (hn : n < 2 ^ 30) (hlab : ∀ j < n, lab[j]! < n) (d : Nat) :
    ∀ k s, n - k = d + 1 → InvAt r vs c8 c12 ra g c pl gw cw lab M n samerows B P cap vals X k s →
    Eventually (step1 chunk047.toExecutable)
      (fun st => st.pc = A 40 ∧
        InvAt r vs c8 c12 ra g c pl gw cw lab M n samerows B P cap vals X n st.data)
      ⟨s, A 34⟩ := by
  induction d with
  | zero =>
    intro k s hd hs
    refine eventually_weaken _ _ _ _ (fun st h => ?_)
      (inv_step r vs c8 c12 ra g c pl gw cw lab M n samerows B P cap vals X hn hlab k (by omega) s hs)
    obtain ⟨hc, hinv⟩ := h
    have : k + 1 = n := by omega
    rw [this] at hinv
    rcases hc with ⟨_, hpc⟩ | ⟨h1, _⟩
    · exact ⟨hpc, hinv⟩
    · omega
  | succ d ih =>
    intro k s hd hs
    refine eventually_trans _ _ _ _
      (inv_step r vs c8 c12 ra g c pl gw cw lab M n samerows B P cap vals X hn hlab k (by omega) s hs)
      (fun st h => ?_)
    obtain ⟨hc, hinv⟩ := h
    rcases hc with ⟨h1, _⟩ | ⟨_, hpc⟩
    · omega
    · obtain ⟨sd, pc⟩ := st
      simp only at hpc; subst hpc
      exact ih (k + 1) sd (by omega) hinv

theorem c47a30 : A 30 = 0x407c4f := by decide

open Track4.IO (rip_addr) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407c48`: load `workperm`, then the loop `workperm[lab[k]] = k`. -/
theorem ready_seg (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n samerows : Nat)
    (B : NaugraphF → Int) (cap : Nat) (vals : Nat → Int) (X : Mem 64 → Prop)
    (hn : n < 2 ^ 30) (hlab : ∀ j < n, lab[j]! < n) (s : MachineData)
    (hs : At40 r vs c8 c12 ra g c pl gw cw lab M n samerows B
      (WP (BitVec.ofInt 64 (B .workperm)) cap n vals) X s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => st.pc = A 40 ∧ At40 r vs c8 c12 ra g c pl gw cw lab M n samerows B
        (WP (BitVec.ofInt 64 (B .workperm)) cap n (Track4.Canon.written lab n vals n)) X st.data)
      ⟨s, A 28⟩ := by
  obtain ⟨hrsp, hdf, hregs, hrcx, hr9, hm⟩ := hs
  obtain ⟨F1, hF1⟩ := ng_load hm .workperm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, rip_addr, c47a30]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  clear hF1 F1
  sym =>
  kstep 1
  tactic =>
  rename_i vx _
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx; subst hvx
  sym =>
  kstep 1
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self, Nat.shiftRight_zero,
      BitVec.toNat_ofNat]
    rw [← hr9]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  clear_value va; subst hva
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = decide (n = 0) := by
    by_cases h : n = 0
    · subst h; rfl
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro he; have := congrArg BitVec.toNat he; simp at this; omega
  have hsf : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega
  rw [hz, hsf]
  generalize ((BitVec.ofNat 8 (BitVec.ofNat 32 n).toNat).cpop % 2 == BitVec.zero 8) = pf
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : n = 0
  · subst h0
    simp only [decide_true, Bool.or_true, ↓reduceIte]
    rw [Track4.Canon.written_zero]
    exact .done _ ⟨rfl, hrsp, hdf, ⟨hregs.1, hregs.2, hregs.3, hregs.4, hregs.5⟩, hrcx, hr9, hm⟩
  · simp only [h0, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    refine eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩)
      (inv_loop r vs c8 c12 ra g c pl gw cw lab M n samerows B _ cap vals X hn hlab (n - 1) 0 _
        (by omega) ⟨rfl, rfl, hrsp, hdf, ⟨hregs.1, hregs.2, hregs.3, hregs.4, hregs.5⟩, hrcx, hr9,
          by rw [Track4.Canon.written_zero]; exact hm⟩)

theorem c47a27 : A 27 = 0x407c42 := by decide

open Track4.IO (rip_addr) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After `nauty_zalloc`: reload the spills, `test %rax`, `workperm = rax`, `je L407d03`. The branch
to `L407d03` (`alloc_error`, the call at `0x407d08`) is not taken: `rax = p` with `0 < p` by
`nauty_zalloc`'s contract. -/
theorem zalloc_back (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n samerows : Nat)
    (B : NaugraphF → Int) (X : Mem 64 → Prop) (p : Nat) (hp0 : 0 < p) (hp : p + 4 * n ≤ 2 ^ 47)
    (s : MachineData)
    (hc8 : BitVec.ofInt 32 c8 = BitVec.ofNat 32 samerows)
    (hc12 : BitVec.ofInt 32 c12 = BitVec.ofNat 32 n)
    (hrsp : s.regs.rsp.toBitVec = r - 72) (hdf : s.df = false) (hregs : Regs0 g c pl M n s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hm : s.dmem =⋆ BodyM r (Owned 8 (r - 80)) vs c8 c12 ra g c pl gw cw lab M n B
      (WP (BitVec.ofNat 64 p) n n (fun _ => 0)) X) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => st.pc = A 28 ∧ At40 r vs c8 c12 ra g c pl gw cw lab M n samerows
        (setF B .workperm (BitVec.ofNat 64 p).toInt)
        (WP (BitVec.ofInt 64 (setF B .workperm (BitVec.ofNat 64 p).toInt .workperm)) n n
          (fun _ => 0)) X st.data) ⟨s, A 23⟩ := by
  obtain ⟨F1, hF1⟩ := c8_load hm
  obtain ⟨F2, hF2⟩ := c12_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 32 4 rfl, hc8]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 32 4 rfl, hc12]
  clear hF1 F1 hF2 F2
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrax, BitVec.and_self]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    intro he; have := congrArg BitVec.toNat he
    simp [Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega)] at this; omega
  rw [hz]
  obtain ⟨F3, hF3⟩ := ng_load hm .workperm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF3 ?_
    simp only [address_size, rip_addr, c47a27]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr, c47a27]
  have hm3 := ng_store hm .workperm (a := ((0x407c42 : Int64) + 165750).toBitVec) (by decide)
    s.regs.rax.toBitVec.toInt
  generalize Mem.storeInt s.dmem _ 8 _ = dm3 at hm3 ⊢
  clear hF3 F3
  rw [← c47a27]
  generalize ((BitVec.ofNat 8 (BitVec.ofNat 64 p).toNat).cpop % 2 == BitVec.zero 8) = pf
  rw [hrax] at hm3
  sym =>
  kstep 1
  tactic =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine .done _ ⟨rfl, hrsp, hdf, ⟨hregs.1, hregs.2, hregs.3, hregs.4, hregs.5⟩, ?_, ?_, ?_⟩
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 samerows)) = _
    simp
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 n)) = _
    simp
  · rw [setF_self, BitVec.ofInt_toInt]; exact hm3

theorem c47a13 : A 13 = 0x407c04 := by decide

open Track4.IO (rip_addr) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem entry_seg (t : MachineData) (ra : Int64) (g c pl : BitVec 64) (gw cw : Nat → BitVec 64)
    (lab : Array Nat) (M n samerows : Nat) (B : NaugraphF → Int) (W X : Mem 64 → Prop)
    (hn : n < 2 ^ 30) (hM : M < 2 ^ 25)
    (hcap : 0 ≤ B .workpermSz) (hcap' : B .workpermSz < 2 ^ 47)
    (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 128 t.regs.rsp.toBitVec ⋆
      Rest g c pl gw cw lab M n B W X))
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = c)
    (hrdx : t.regs.rdx.toBitVec = pl)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 samerows)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr9 : t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => ∃ vs c8 c12, SavedOk t vs ∧
        At40 t.regs.rsp.toBitVec vs c8 c12 ra g c pl gw cw lab M n samerows B W X st.data ∧
        ((n ≤ (B .workpermSz).toNat ∧ st.pc = A 28) ∨
         (B .workpermSz = 0 ∧ st.pc = A 17) ∨
         (B .workpermSz ≠ 0 ∧ (B .workpermSz).toNat < n ∧ st.pc = A 77)))
      ⟨t, A 0⟩ := by
  obtain ⟨vs, c8, c12, hm⟩ := entry_mem hmem
  obtain ⟨F1, hF1⟩ := slot_load hm (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    unorm; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i sp1
  have hsp1 : sp1 = t.regs.rsp.toBitVec - 8 := by unorm; bv_omega
  clear_value sp1; subst hsp1
  have hm1 := slot_store hm (i := 5) (by omega) (a := t.regs.rsp.toBitVec - 8)
    (by simp only [cellAddr]; bv_omega) t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt t.dmem _ 8 _ = dm1 at hm1 ⊢
  clear hF1 F1 hm
  obtain ⟨F2, hF2⟩ := slot_load hm1 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    unorm; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i sp2
  have hsp2 : sp2 = t.regs.rsp.toBitVec - 16 := by unorm; bv_omega
  clear_value sp2; subst hsp2
  have hm2 := slot_store hm1 (i := 4) (by omega) (a := t.regs.rsp.toBitVec - 16)
    (by simp only [cellAddr]; bv_omega) t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt dm1 _ 8 _ = dm2 at hm2 ⊢
  clear hF2 F2 hm1
  obtain ⟨F3, hF3⟩ := slot_load hm2 (i := 3) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF3 ?_
    unorm; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i sp3
  have hsp3 : sp3 = t.regs.rsp.toBitVec - 24 := by unorm; bv_omega
  clear_value sp3; subst hsp3
  have hm3 := slot_store hm2 (i := 3) (by omega) (a := t.regs.rsp.toBitVec - 24)
    (by simp only [cellAddr]; bv_omega) t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt dm2 _ 8 _ = dm3 at hm3 ⊢
  clear hF3 F3 hm2
  obtain ⟨F4, hF4⟩ := slot_load hm3 (i := 2) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF4 ?_
    unorm; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i sp4
  have hsp4 : sp4 = t.regs.rsp.toBitVec - 32 := by unorm; bv_omega
  clear_value sp4; subst hsp4
  have hm4 := slot_store hm3 (i := 2) (by omega) (a := t.regs.rsp.toBitVec - 32)
    (by simp only [cellAddr]; bv_omega) t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt dm3 _ 8 _ = dm4 at hm4 ⊢
  clear hF4 F4 hm3
  obtain ⟨F5, hF5⟩ := slot_load hm4 (i := 1) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF5 ?_
    unorm; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i sp5
  have hsp5 : sp5 = t.regs.rsp.toBitVec - 40 := by unorm; bv_omega
  clear_value sp5; subst hsp5
  have hm5 := slot_store hm4 (i := 1) (by omega) (a := t.regs.rsp.toBitVec - 40)
    (by simp only [cellAddr]; bv_omega) t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt dm4 _ 8 _ = dm5 at hm5 ⊢
  clear hF5 F5 hm4
  obtain ⟨F6, hF6⟩ := slot_load hm5 (i := 0) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF6 ?_
    unorm; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i sp6
  have hsp6 : sp6 = t.regs.rsp.toBitVec - 48 := by unorm; bv_omega
  clear_value sp6; subst hsp6
  have hm6 := slot_store hm5 (i := 0) (by omega) (a := t.regs.rsp.toBitVec - 48)
    (by simp only [cellAddr]; bv_omega) t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt dm5 _ 8 _ = dm6 at hm6 ⊢
  clear hF6 F6 hm5
  obtain ⟨F7, hF7⟩ := ng_load hm6 .workpermSz
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq hF7 ?_
    simp only [address_size, rip_addr, c47a13]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr, c47a13, ofInt_ofBytes_toBytes 64 8 rfl]
  rw [← c47a13]
  clear hF7 F7
  rename_i spv _
  have hspv : spv = t.regs.rsp.toBitVec - 72 := by unorm; bv_omega
  clear_value spv; subst hspv
  have h13 : BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.r9.toNat) = BitVec.ofNat 64 n := by
    rw [ofNat_u64_32, hr9, BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega)]
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h13]
  sym =>
  kstep 2
  tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 64 n - BitVec.ofInt 64 (B .workpermSz) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear_value vc; subst hvc
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [jbe_cond_reg]
  have hx : (BitVec.ofNat 64 n).toNat = n := by simp; omega
  have hy : (BitVec.ofInt 64 (B .workpermSz)).toNat = (B .workpermSz).toNat := by
    rw [BitVec.toNat_ofInt]; omega
  rw [hx, hy]
  have hrbx : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 t.regs.r8.toNat)) =
      BitVec.ofNat 32 M := by
    rw [ofNat_u64_32]; simp [hr8]
  have hsv : SavedOk t (upd (upd (upd (upd (upd (upd vs 5 t.regs.r15.toBitVec.toInt) 4
      t.regs.r14.toBitVec.toInt) 3 t.regs.r13.toBitVec.toInt) 2 t.regs.r12.toBitVec.toInt) 1
      t.regs.rbp.toBitVec.toInt) 0 t.regs.rbx.toBitVec.toInt) := by
    simp [SavedOk, upd]
  by_cases hle : n ≤ (B .workpermSz).toNat
  · rw [if_pos (decide_eq_true hle)]
    exact .done _ ⟨_, c8, c12, hsv, ⟨rfl, hdf, ⟨hrbx, hrdi, hrdx, rfl, hrsi⟩, hrcx, hr9, hm6⟩,
      .inl ⟨hle, rfl⟩⟩
  · rw [if_neg (by simp [hle])]
    sym =>
    kstep 2
    tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofInt 64 (B .workpermSz) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear_value vt; subst hvt
    have hz : (BitVec.ofInt 64 (B .workpermSz) == BitVec.zero 64) = decide (B .workpermSz = 0) := by
      by_cases h0 : B .workpermSz = 0
      · rw [h0]; rfl
      · simp only [h0, decide_false, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
        intro he; have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofInt] at this; simp at this; omega
    simp only [hz]
    by_cases h0 : B .workpermSz = 0
    · simp only [show decide (B .workpermSz = 0) = true from decide_eq_true h0, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨_, c8, c12, hsv, ⟨rfl, hdf, ⟨hrbx, hrdi, hrdx, rfl, hrsi⟩, hrcx, hr9, hm6⟩,
        .inr (.inl ⟨h0, rfl⟩)⟩
    · simp only [show decide (B .workpermSz = 0) = false from decide_eq_false h0, Bool.not_false,
        ↓reduceIte]
      exact .done _ ⟨_, c8, c12, hsv, ⟨rfl, hdf, ⟨hrbx, hrdi, hrdx, rfl, hrsi⟩, hrcx, hr9, hm6⟩,
        .inr (.inr ⟨h0, by omega, rfl⟩)⟩

theorem c47a79 : A 79 = 0x407ce7 := by decide

/-- At `free`'s entry. -/
def AtF (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (g c pl : BitVec 64) (gw cw : Nat → BitVec 64)
    (lab : Array Nat) (M n samerows : Nat) (B : NaugraphF → Int) (W X : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = r - 80 ∧ s.df = false ∧ Regs0 g c pl M n s ∧
  ∃ c8 c12, BitVec.ofInt 32 c8 = BitVec.ofNat 32 samerows ∧ BitVec.ofInt 32 c12 = BitVec.ofNat 32 n ∧
    s.dmem =⋆ BodyM r (RetCell (A 82) (r - 80)) vs c8 c12 ra g c pl gw cw lab M n B W X

open Track4.IO (rip_addr) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L407ce0` (a nonempty block too small): `free(workperm)`, with the spills. -/
theorem free_seg (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n samerows : Nat)
    (B : NaugraphF → Int) (W X : Mem 64 → Prop) (s : MachineData)
    (hs : At40 r vs c8 c12 ra g c pl gw cw lab M n samerows B W X s) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => st.pc = A 82 + -24277 ∧
        AtF r vs ra g c pl gw cw lab M n samerows B W X st.data) ⟨s, A 77⟩ := by
  obtain ⟨hrsp, hdf, hregs, hrcx, hr9, hm⟩ := hs
  obtain ⟨F0, hF0⟩ := ng_load hm .workperm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF0 ?_
    simp only [address_size, rip_addr, c47a79]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, rip_addr, c47a79]
  rw [← c47a79]
  clear hF0 F0
  obtain ⟨F1, hF1⟩ := c12_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  unorm
  have hm1 := c12_store hm (a := s.regs.rsp.toBitVec + 12) (by rw [hrsp]; bv_omega)
    (BitVec.ofNat 32 s.regs.r9.toNat).toInt
  generalize Mem.storeInt s.dmem _ 4 _ = dm1 at hm1 ⊢
  clear hF1 F1
  obtain ⟨F2, hF2⟩ := c8_load hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  unorm
  have hm2 := c8_store hm1 (a := s.regs.rsp.toBitVec + 8) (by rw [hrsp]; bv_omega)
    (BitVec.ofNat 32 s.regs.rcx.toNat).toInt
  generalize Mem.storeInt dm1 _ 4 _ = dm2 at hm2 ⊢
  clear hF2 F2
  have hm2b : dm2 =⋆ BodyM r (Owned 8 (r - 80)) vs (BitVec.ofNat 32 s.regs.rcx.toNat).toInt
      (BitVec.ofNat 32 s.regs.r9.toNat).toInt ra g c pl gw cw lab M n B W X := hm2
  rw [body_s80] at hm2b
  obtain ⟨bs, hbs, hm4⟩ := Owned.elim hm2b
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hm4 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact hbs
  kstep 0
  tactic =>
  unorm
  refine .done _ ⟨rfl, ?_, hdf, ⟨hregs.rbx, hregs.rbp, hregs.r12, hregs.r13, hregs.r14⟩,
    _, _, by rw [ofInt_ofNat32, hrcx], by rw [ofInt_ofNat32, hr9], ?_⟩
  · show s.regs.rsp.toBitVec - 8#64 = _
    rw [hrsp]; bv_omega
  · rw [body_s80, show s.regs.rsp.toBitVec - 8#64 = r - 80 by rw [hrsp]; bv_omega]
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨sep_at_eq hm4 rfl, hbs⟩ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After `free`: reload the spills, `jmp L407c12`. -/
theorem free_back (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n samerows : Nat)
    (B : NaugraphF → Int) (W X : Mem 64 → Prop) (s : MachineData)
    (hc8 : BitVec.ofInt 32 c8 = BitVec.ofNat 32 samerows)
    (hc12 : BitVec.ofInt 32 c12 = BitVec.ofNat 32 n)
    (hrsp : s.regs.rsp.toBitVec = r - 72) (hdf : s.df = false) (hregs : Regs0 g c pl M n s)
    (hm : s.dmem =⋆ BodyM r (Owned 8 (r - 80)) vs c8 c12 ra g c pl gw cw lab M n B W X) :
    Eventually (step1 chunk047.toExecutable)
      (fun st => st.pc = A 17 ∧ st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        st.data.dmem = s.dmem ∧ st.data.rom = s.rom ∧ Regs0 g c pl M n st.data ∧
        st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 samerows ∧
        st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) ⟨s, A 82⟩ := by
  obtain ⟨F1, hF1⟩ := c8_load hm
  obtain ⟨F2, hF2⟩ := c12_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 32 4 rfl, hc12]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    unorm; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 32 4 rfl, hc8]
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨hregs.1, hregs.2, hregs.3, hregs.4, hregs.5⟩,
    by show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 samerows)) = _; simp,
    by show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 n)) = _; simp⟩

/-- A segment of `chunk047`, run in the process, keeping `RomInv`. -/
theorem run47 {P : Proc → Prop} {os : OS} {m : MachineState} {Q : MachineState → Prop}
    (h : Eventually (step1 chunk047.toExecutable) Q m)
    (hs : RomInv denseImage.romMem nautilBit 512 m.data)
    (hQ : ∀ m', Q m' → RomInv denseImage.romMem nautilBit 512 m'.data →
      Eventually (Proc.step denseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨m, os, none⟩ := by
  have h1 : Eventually (step1 denseImage.exe) Q m := by
    rw [denseImage_exe]; exact chunk047_eventually' h
  have h2 := eventually_romInv dense_nautilBit_inRom
    (P := fun σ => σ.os = os ∧ σ.exit = none ∧ Q σ.m) (lift h1 fun m' hm' => .done _ ⟨rfl, rfl, hm'⟩) hs
  refine eventually_trans _ _ _ _ h2 ?_
  rintro ⟨m', os', ex⟩ ⟨⟨e1, e2, h3⟩, h4⟩
  simp only at e1 e2 h3 h4; subst e1 e2
  exact hQ m' h3 h4

set_option maxRecDepth 100000 in
theorem zalloc_target : A 23 + -23567 = denseNautyZalloc := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

set_option maxRecDepth 100000 in
theorem free_target : A 82 + -24277 = denseFree := by
  rw [denseFree, ← chunk008_addrOf' 0 (by decide)]; decide

set_option maxRecDepth 100000 in
/-- The `permset` call lands on `t3_permset` (track 3, dense iteration 10). -/
theorem permset_target : A 65 + 11325 = Track3.Permset.denseT3Permset := by
  rw [Track3.Permset.denseT3Permset, ← chunk068_addrOf' 0 (by decide)]; decide

/-- The frame of a `permset` call for row `i`. -/
def PF (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64) (g c pl : BitVec 64)
    (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat) (B : NaugraphF → Int) (P : BitVec 64)
    (cap : Nat) (X : Mem 64 → Prop) (i : Nat) : Mem 64 → Prop :=
  CellsAt 8 (r - 48) vs 6 ⋆ (cell 4 (r - 64) c8 ⋆ (cell 4 (r - 60) c12 ⋆ (Owned 8 (r - 72) ⋆
    (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ (RowF g (words gw) M n lab[i]! ⋆
    (RowF c (words cw) M n i ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (naugraphR.At B ⋆
    (Owned (4 * (cap - n)) (cellAddr 4 P n) ⋆ X))))))))))

theorem row_eq' (a : BitVec 64) (ws : Nat → BitVec 64) {M n v : Nat} (hv : v < n) :
    CellsAt 8 a (words ws) (M * n) =
      CellsAt 8 (cellAddr 8 a (M * v)) (words (fun x => ws (M * v + x))) M ⋆
        RowF a (words ws) M n v :=
  row_eq a (words ws) hv

theorem perm_eq1 (r : BitVec 64) (S : Mem 64 → Prop) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (P : BitVec 64) (cap : Nat) (V : Nat → Int) (X : Mem 64 → Prop)
    (i : Nat) (hi : i < n) (hv : lab[i]! < n) :
    BodyM r S vs c8 c12 ra g c pl gw cw lab M n B (WP P cap n V) X =
      (S ⋆ (Owned 48 (r - 128) ⋆
        (CellsAt 8 (cellAddr 8 g (M * lab[i]!)) (words (fun x => gw (M * lab[i]! + x))) M ⋆
        (CellsAt 8 (cellAddr 8 c (M * i)) (words (fun x => cw (M * i + x))) M ⋆
        (CellsAt 4 P V n ⋆ PF r vs c8 c12 ra g c pl gw cw lab M n B P cap X i))))) := by
  unfold BodyM Fr Rest WP PF
  rw [row_eq' g gw hv, row_eq' c cw hi]
  ac_rfl

theorem perm_eq2 (r : BitVec 64) (S : Mem 64 → Prop) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw w2 : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (P : BitVec 64) (cap : Nat) (V : Nat → Int) (X : Mem 64 → Prop)
    (i : Nat) (hi : i < n) (hv : lab[i]! < n) :
    (S ⋆ (Owned 48 (r - 128) ⋆
        (CellsAt 8 (cellAddr 8 g (M * lab[i]!)) (words (fun x => gw (M * lab[i]! + x))) M ⋆
        (CellsAt 8 (cellAddr 8 c (M * i)) (words w2) M ⋆
        (CellsAt 4 P V n ⋆ PF r vs c8 c12 ra g c pl gw cw lab M n B P cap X i))))) =
      BodyM r S vs c8 c12 ra g c pl gw (rowSet cw w2 M i) lab M n B (WP P cap n V) X := by
  unfold BodyM Fr Rest WP PF
  rw [row_eq' g gw hv, ← rowSet_mem c cw w2 hi]
  ac_rfl

theorem reserve48 (r : BitVec 64) : Reserve 48 (r - 80) = Owned 48 (r - 128) := by
  rw [Reserve]; congr 1; bv_omega

open Hex.GraphIso.Nauty (invPerm) in
set_option maxHeartbeats 4000000 in
/-- One row of the second loop, at `L407ca0` for row `i`: `permset`, then the next row
(`hnext`) or the exit (`hfin`). -/
theorem perm_step {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n))
    (g c pl : BitVec 64) (gw : Nat → BitVec 64) (lab : Array Nat) (M samerows : Nat)
    (canong : Array (VSet n)) (B : NaugraphF → Int) (cap : Nat) (X : Mem 64 → Prop)
    (vs : Nat → Int) (c8 c12 : Int) (os : OS) (Pf : Proc → Prop)
    (hsl : SavedOk t vs) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30)
    (hM0 : 0 < M) (hM : M < 2 ^ 25) (hc : c.toNat + 8 * (M * n) < 2 ^ 64)
    (hlab : ∀ j < n, lab[j]! < n) (hlsz : lab.size = n) (hcsz : canong.size = n)
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hfin : ∀ (cw : Nat → BitVec 64) (m : MachineState),
      (∀ v < n, SetRep (fun w => cw (M * v + w)) M (cur rows lab canong samerows n)[v]!) →
      Done t ra (Rest g c pl gw cw lab M n B (WP (BitVec.ofInt 64 (B .workperm)) cap n
        (arrInt (invPerm lab))) X) m →
      RomInv denseImage.romMem nautilBit 512 m.data →
      Eventually (Proc.step denseImage) Pf ⟨m, os, none⟩)
    (i : Nat) (hi : i < n) (hsr : samerows ≤ i)
    (hnext : ∀ (cw : Nat → BitVec 64) (s : MachineData), i + 1 < n →
      (∀ v < i + 1, SetRep (fun w => cw (M * v + w)) M (cur rows lab canong samerows (i + 1))[v]!) →
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72 → s.df = false →
      LoopRegs g c pl M n (i + 1) s →
      (s.dmem =⋆ BodyM t.regs.rsp.toBitVec (Owned 8 (t.regs.rsp.toBitVec - 80)) vs c8 c12 ra g c pl
        gw cw lab M n B (WP (BitVec.ofInt 64 (B .workperm)) cap n (arrInt (invPerm lab))) X) →
      RomInv denseImage.romMem nautilBit 512 s →
      Eventually (Proc.step denseImage) Pf ⟨⟨s, A 55⟩, os, none⟩)
    (cw : Nat → BitVec 64) (s : MachineData)
    (hinv : ∀ v < i, SetRep (fun w => cw (M * v + w)) M (cur rows lab canong samerows i)[v]!)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72) (hdf : s.df = false)
    (hregs : LoopRegs g c pl M n i s)
    (hm : s.dmem =⋆ BodyM t.regs.rsp.toBitVec (Owned 8 (t.regs.rsp.toBitVec - 80)) vs c8 c12 ra g c
      pl gw cw lab M n B (WP (BitVec.ofInt 64 (B .workperm)) cap n (arrInt (invPerm lab))) X)
    (hri : RomInv denseImage.romMem nautilBit 512 s) :
    Eventually (Proc.step denseImage) Pf ⟨⟨s, A 55⟩, os, none⟩ := by
  have hli := hlab i hi
  refine run47 (body_seg t s vs c8 c12 ra g c pl gw cw lab M n B _ X i hi (by omega) hM hrsp hdf
    hregs hm) hri ?_
  rintro ⟨d0, pc⟩ ⟨hpc, hat⟩ hri0
  simp only at hpc hri0; subst hpc
  rw [permset_target]
  obtain ⟨hrsp0, hdf0, hrdi, hrsi, hrdx, hrcx, hregs0, hm0⟩ := hat
  rw [perm_eq1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i hi hli, ← reserve48] at hm0
  have hci : (cellAddr 8 c (M * i)).toNat + 8 * M < 2 ^ 64 := by
    have h1 : M * i + M ≤ M * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    simp only [cellAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
    generalize M * i = k at h1 ⊢; generalize M * n = K at h1 hc
    rw [Nat.mod_eq_of_lt (a := 8 * k) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine ProcSpec.call (ProcSpec.romInv (Track3.Permset.dense_t3_permset_spec rows[lab[i]!]!
    (cellAddr 8 g (M * lab[i]!)) (cellAddr 8 c (M * i)) (BitVec.ofInt 64 (B .workperm))
    (fun x => gw (M * lab[i]! + x)) (fun x => cw (M * i + x)) (invPerm lab) M
    (PF t.regs.rsp.toBitVec vs c8 c12 ra g c pl gw cw lab M n B (BitVec.ofInt 64 (B .workperm)) cap
      X i) (A 65)) dense_nautilBit_inRom)
    ⟨⟨⟨by show d0.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp0]; bv_omega, hdf0,
      by rw [hrsp0]; exact hm0⟩, hrdi, hrsi, hrdx, hrcx, hrows _ hli, Track4.Canon.invPerm_small lab n hlsz,
      hM0, hM, hci, hri0.1, hri0.2⟩, hri0⟩ ?_
  rintro os' s' ⟨⟨rfl, w2, hw2, ⟨hrsp', hdf', hsv', hm'⟩, -⟩, hri'⟩
  rw [hrsp0, reserve48] at hm'
  rw [hrsp0] at hrsp'
  have hm'' : s'.dmem =⋆ BodyM t.regs.rsp.toBitVec (Owned 8 (t.regs.rsp.toBitVec - 80)) vs c8 c12 ra
      g c pl gw (rowSet cw w2 M i) lab M n B (WP (BitVec.ofInt 64 (B .workperm)) cap n
        (arrInt (invPerm lab))) X := by
    rw [← perm_eq2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i hi hli]; exact hm'
  have hregs' := LoopRegs.of_saved hregs0 hsv'
  have hinv' : ∀ v < i + 1, SetRep (fun w => rowSet cw w2 M i (M * v + w)) M
      (cur rows lab canong samerows (i + 1))[v]! := by
    intro v hv
    rw [cur_succ _ _ _ hsr, canStep_get _ _ _ (by rw [cur_size _ _ _ _ i hsr, hcsz]; exact hi)]
    by_cases hvi : v = i
    · subst hvi; rw [if_pos rfl]
      refine setRep_congr (fun w hw => ?_) hw2
      simp only [rowSet]; rw [if_pos (by omega)]; congr 1; omega
    · rw [if_neg hvi]
      have hv' : v < i := by omega
      have h1 : M * v + M ≤ M * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv'
      refine setRep_congr (fun w hw => ?_) (hinv v hv')
      simp only [rowSet]; rw [if_neg (by omega)]
  refine run47 (back_seg s' g c pl M n i hi hn hregs') hri' ?_
  rintro ⟨d1, pc1⟩ ⟨⟨hr1, hdm1, hdf1, -⟩, hcase⟩ hri1
  simp only at hr1 hdm1 hdf1 hcase hri1
  rcases hcase with ⟨hin, hpc1⟩ | ⟨hin, hpc1⟩
  · subst hpc1
    refine run47 (exit_seg t d1 vs c8 c12 ra _ hsl (by rw [hr1, hrsp']; bv_omega)
      (by rw [hdf1, hdf']) (by rw [hdm1]; exact hm'')) hri1 fun m hm hrim => hfin _ m ?_ hm hrim
    intro v hv
    have := hinv' v (by omega)
    rwa [show i + 1 = n from hin] at this
  · subst hpc1
    exact hnext _ d1 hin hinv' (by rw [hr1, hrsp']; bv_omega) (by rw [hdf1, hdf'])
      ⟨by rw [hr1]; exact hregs'.rbx, by rw [hr1]; exact hregs'.rbp, by rw [hr1]; exact hregs'.r12,
        by rw [hr1]; exact hregs'.r13, by rw [hr1]; exact hregs'.r14, by rw [hr1]; exact hregs'.r15⟩
      (by rw [hdm1]; exact hm'') hri1

open Hex.GraphIso.Nauty (invPerm) in
theorem perm_loop {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n))
    (g c pl : BitVec 64) (gw : Nat → BitVec 64) (lab : Array Nat) (M samerows : Nat)
    (canong : Array (VSet n)) (B : NaugraphF → Int) (cap : Nat) (X : Mem 64 → Prop)
    (vs : Nat → Int) (c8 c12 : Int) (os : OS) (Pf : Proc → Prop)
    (hsl : SavedOk t vs) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30)
    (hM0 : 0 < M) (hM : M < 2 ^ 25) (hc : c.toNat + 8 * (M * n) < 2 ^ 64)
    (hlab : ∀ j < n, lab[j]! < n) (hlsz : lab.size = n) (hcsz : canong.size = n)
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hfin : ∀ (cw : Nat → BitVec 64) (m : MachineState),
      (∀ v < n, SetRep (fun w => cw (M * v + w)) M (cur rows lab canong samerows n)[v]!) →
      Done t ra (Rest g c pl gw cw lab M n B (WP (BitVec.ofInt 64 (B .workperm)) cap n
        (arrInt (invPerm lab))) X) m →
      RomInv denseImage.romMem nautilBit 512 m.data →
      Eventually (Proc.step denseImage) Pf ⟨m, os, none⟩) (d : Nat) :
    ∀ i (cw : Nat → BitVec 64) (s : MachineData), n - i = d + 1 → samerows ≤ i →
      (∀ v < i, SetRep (fun w => cw (M * v + w)) M (cur rows lab canong samerows i)[v]!) →
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72 → s.df = false →
      LoopRegs g c pl M n i s →
      (s.dmem =⋆ BodyM t.regs.rsp.toBitVec (Owned 8 (t.regs.rsp.toBitVec - 80)) vs c8 c12 ra g c pl
        gw cw lab M n B (WP (BitVec.ofInt 64 (B .workperm)) cap n (arrInt (invPerm lab))) X) →
      RomInv denseImage.romMem nautilBit 512 s →
      Eventually (Proc.step denseImage) Pf ⟨⟨s, A 55⟩, os, none⟩ := by
  induction d with
  | zero =>
    intro i cw s hd hsr hinv hrsp hdf hregs hm hri
    exact perm_step t ra rows g c pl gw lab M samerows canong B cap X vs c8 c12 os Pf hsl hal hn hM0 hM hc hlab hlsz hcsz hrows hfin i (by omega) hsr
      (fun _ _ hlt => absurd hlt (by omega)) cw s hinv hrsp hdf hregs hm hri
  | succ d ih =>
    intro i cw s hd hsr hinv hrsp hdf hregs hm hri
    exact perm_step t ra rows g c pl gw lab M samerows canong B cap X vs c8 c12 os Pf hsl hal hn hM0 hM hc hlab hlsz hcsz hrows hfin i (by omega) hsr
      (fun cw' s' _ hinv' hrsp' hdf' hregs' hm' hri' =>
        ih (i + 1) cw' s' (by omega) (by omega) hinv' hrsp' hdf' hregs' hm' hri')
      cw s hinv hrsp hdf hregs hm hri

open Hex.GraphIso.Nauty (invPerm) in
set_option maxHeartbeats 4000000 in
/-- From `L407c70` (`workperm` holds `invPerm lab`): the second loop and the exit. -/
theorem after40 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n))
    (g c pl : BitVec 64) (gw : Nat → BitVec 64) (lab : Array Nat) (M samerows : Nat)
    (canong : Array (VSet n)) (B : NaugraphF → Int) (cap : Nat) (X : Mem 64 → Prop)
    (vs : Nat → Int) (c8 c12 : Int) (os : OS) (Pf : Proc → Prop)
    (hsl : SavedOk t vs) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30)
    (hM0 : 0 < M) (hM : M < 2 ^ 25) (hc : c.toNat + 8 * (M * n) < 2 ^ 64)
    (hlab : ∀ j < n, lab[j]! < n) (hlsz : lab.size = n) (hcsz : canong.size = n)
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hfin : ∀ (cw : Nat → BitVec 64) (m : MachineState),
      (∀ v < n, SetRep (fun w => cw (M * v + w)) M (cur rows lab canong samerows n)[v]!) →
      Done t ra (Rest g c pl gw cw lab M n B (WP (BitVec.ofInt 64 (B .workperm)) cap n
        (arrInt (invPerm lab))) X) m →
      RomInv denseImage.romMem nautilBit 512 m.data →
      Eventually (Proc.step denseImage) Pf ⟨m, os, none⟩)
    (hsurj : ∀ p < n, ∃ j < n, lab[j]! = p) (hsr : samerows ≤ n) (vals : Nat → Int)
    (cw : Nat → BitVec 64)
    (hinv0 : ∀ v < samerows, SetRep (fun w => cw (M * v + w)) M canong[v]!) (s : MachineData)
    (hs : At40 t.regs.rsp.toBitVec vs c8 c12 ra g c pl gw cw lab M n samerows B
      (WP (BitVec.ofInt 64 (B .workperm)) cap n (Track4.Canon.written lab n vals n)) X s)
    (hri : RomInv denseImage.romMem nautilBit 512 s) :
    Eventually (Proc.step denseImage) Pf ⟨⟨s, A 40⟩, os, none⟩ := by
  obtain ⟨hrsp, hdf, hregs, hrcx, hr9, hm⟩ := hs
  have ew : WP (BitVec.ofInt 64 (B .workperm)) cap n (Track4.Canon.written lab n vals n) =
      WP (BitVec.ofInt 64 (B .workperm)) cap n (arrInt (invPerm lab)) := by
    unfold WP; rw [Track4.Canon.written_cells lab n vals hlsz hsurj]
  rw [ew] at hm
  refine run47 (mid_seg s g c pl M n samerows hn hsr hM hregs hrcx hr9) hri ?_
  rintro ⟨d1, pc⟩ ⟨hrsp1, hdf1, hdm1, -, hcase⟩ hri1
  simp only at hrsp1 hdf1 hdm1 hcase hri1
  have hrsp1' : d1.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72 := by rw [hrsp1]; exact hrsp
  rcases hcase with ⟨hle, hpc⟩ | ⟨hlt, hpc, hregs1⟩
  · subst hpc
    refine run47 (exit_seg t d1 vs c8 c12 ra _ hsl hrsp1' (by rw [hdf1, hdf])
      (by rw [hdm1]; exact hm)) hri1 fun m hm' hrim => hfin _ m ?_ hm' hrim
    intro v hv
    have e : cur rows lab canong samerows n = canong := by
      simp [cur, Nat.sub_eq_zero_of_le hle]
    rw [e]; exact hinv0 v (by omega)
  · subst hpc
    exact perm_loop t ra rows g c pl gw lab M samerows canong B cap X vs c8 c12 os Pf hsl hal hn hM0 hM hc hlab hlsz hcsz hrows hfin (n - samerows - 1) samerows cw d1 (by omega) (Nat.le_refl _)
      (by rw [cur_self]; exact hinv0) hrsp1' (by rw [hdf1, hdf]) hregs1 (by rw [hdm1]; exact hm) hri1

open Hex.GraphIso.Nauty (invPerm) in
set_option maxHeartbeats 4000000 in
/-- From `L407c48` (a `workperm` block of `cap ≥ n` ints in place): fill it, then `after40`. -/
theorem ready_p {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n))
    (g c pl : BitVec 64) (gw : Nat → BitVec 64) (lab : Array Nat) (M samerows : Nat)
    (canong : Array (VSet n)) (B : NaugraphF → Int) (cap : Nat) (X : Mem 64 → Prop)
    (vs : Nat → Int) (c8 c12 : Int) (os : OS) (Pf : Proc → Prop)
    (hsl : SavedOk t vs) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30)
    (hM0 : 0 < M) (hM : M < 2 ^ 25) (hc : c.toNat + 8 * (M * n) < 2 ^ 64)
    (hlab : ∀ j < n, lab[j]! < n) (hlsz : lab.size = n) (hcsz : canong.size = n)
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hfin : ∀ (cw : Nat → BitVec 64) (m : MachineState),
      (∀ v < n, SetRep (fun w => cw (M * v + w)) M (cur rows lab canong samerows n)[v]!) →
      Done t ra (Rest g c pl gw cw lab M n B (WP (BitVec.ofInt 64 (B .workperm)) cap n
        (arrInt (invPerm lab))) X) m →
      RomInv denseImage.romMem nautilBit 512 m.data →
      Eventually (Proc.step denseImage) Pf ⟨m, os, none⟩)
    (hsurj : ∀ p < n, ∃ j < n, lab[j]! = p) (hsr : samerows ≤ n) (vals : Nat → Int)
    (cw : Nat → BitVec 64)
    (hinv0 : ∀ v < samerows, SetRep (fun w => cw (M * v + w)) M canong[v]!) (s : MachineData)
    (hs : At40 t.regs.rsp.toBitVec vs c8 c12 ra g c pl gw cw lab M n samerows B
      (WP (BitVec.ofInt 64 (B .workperm)) cap n vals) X s)
    (hri : RomInv denseImage.romMem nautilBit 512 s) :
    Eventually (Proc.step denseImage) Pf ⟨⟨s, A 28⟩, os, none⟩ := by
  refine run47 (ready_seg _ vs c8 c12 ra g c pl gw cw lab M n samerows B cap vals X hn hlab s hs) hri ?_
  rintro ⟨d1, pc⟩ ⟨hpc, hat⟩ hri1
  simp only at hpc hat hri1
  subst hpc
  exact after40 t ra rows g c pl gw lab M samerows canong B cap X vs c8 c12 os Pf hsl hal hn hM0 hM hc hlab hlsz hcsz hrows hfin hsurj hsr vals cw hinv0 d1 hat hri1

/-- The frame of the `nauty_zalloc` call. -/
def ZF (r : BitVec 64) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64) (g c pl : BitVec 64)
    (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat) (B : NaugraphF → Int)
    (Z : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 24 (r - 128) ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (cell 4 (r - 64) c8 ⋆ (cell 4 (r - 60) c12 ⋆
    (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
    (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (naugraphR.At B ⋆ Z))))))))))

theorem owned48 (r : BitVec 64) : Owned 48 (r - 128) = Owned 24 (r - 128) ⋆ Owned 24 (r - 104) := by
  rw [show (48 : Nat) = 24 + 24 from rfl, Owned.split 24 24 _ (by omega)]
  congr 2; bv_omega

theorem zalloc_eq1 (r : BitVec 64) (S : Mem 64 → Prop) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (W Z : Mem 64 → Prop) :
    BodyM r S vs c8 c12 ra g c pl gw cw lab M n B W (Heap ⋆ Z) =
      (S ⋆ (Owned 24 (r - 104) ⋆ (Heap ⋆ W ⋆ ZF r vs c8 c12 ra g c pl gw cw lab M n B Z))) := by
  unfold BodyM Fr Rest ZF; rw [owned48]; ac_rfl

theorem zalloc_eq2 (r : BitVec 64) (S : Mem 64 → Prop) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (P : BitVec 64) (Z : Mem 64 → Prop) :
    (S ⋆ (Owned 24 (r - 104) ⋆ (Heap ⋆ (CellsAt 4 P (fun _ => 0) n ⋆
      ZF r vs c8 c12 ra g c pl gw cw lab M n B Z)))) =
      BodyM r S vs c8 c12 ra g c pl gw cw lab M n B (WP P n n (fun _ => 0)) (Heap ⋆ Z) := by
  unfold BodyM Fr Rest ZF WP; rw [owned48, Nat.sub_self, Nat.mul_zero, Owned.zero, sep_emp]; ac_rfl

theorem reserve24 (r : BitVec 64) : Reserve 24 (r - 80) = Owned 24 (r - 104) := by
  rw [Reserve]; congr 1; bv_omega

/-- The statics after the reallocation. -/
def Bz (B : NaugraphF → Int) (n p : Nat) : NaugraphF → Int :=
  setF (setF B .workpermSz n) .workperm (BitVec.ofNat 64 p).toInt

open Hex.GraphIso.Nauty (invPerm) in
set_option maxHeartbeats 4000000 in
/-- From `L407c12`: `workperm_sz = n`, `workperm = nauty_zalloc(4 n)` (the old block, if any,
goes back to the heap), then `ready_p`. -/
theorem alloc_p {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n))
    (g c pl : BitVec 64) (gw : Nat → BitVec 64) (lab : Array Nat) (M samerows : Nat)
    (canong : Array (VSet n)) (B : NaugraphF → Int) (W Z : Mem 64 → Prop)
    (vs : Nat → Int) (c8 c12 : Int) (os : OS) (Pf : Proc → Prop)
    (hsl : SavedOk t vs) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30)
    (hM0 : 0 < M) (hM : M < 2 ^ 25) (hc : c.toNat + 8 * (M * n) < 2 ^ 64)
    (hlab : ∀ j < n, lab[j]! < n) (hlsz : lab.size = n) (hcsz : canong.size = n)
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hfin : ∀ p : Nat, 0 < p → p + 4 * n ≤ 2 ^ 47 → ∀ (cw : Nat → BitVec 64) (m : MachineState),
      (∀ v < n, SetRep (fun w => cw (M * v + w)) M (cur rows lab canong samerows n)[v]!) →
      Done t ra (Rest g c pl gw cw lab M n (Bz B n p) (WP (BitVec.ofInt 64 (Bz B n p .workperm)) n n
        (arrInt (invPerm lab))) (Heap ⋆ Z)) m →
      RomInv denseImage.romMem nautilBit 512 m.data →
      Eventually (Proc.step denseImage) Pf ⟨m, os, none⟩)
    (hsurj : ∀ p < n, ∃ j < n, lab[j]! = p) (hsr : samerows ≤ n)
    (cw : Nat → BitVec 64)
    (hinv0 : ∀ v < samerows, SetRep (fun w => cw (M * v + w)) M canong[v]!) (s : MachineData)
    (hs : At40 t.regs.rsp.toBitVec vs c8 c12 ra g c pl gw cw lab M n samerows B W (Heap ⋆ Z) s)
    (hri : RomInv denseImage.romMem nautilBit 512 s) :
    Eventually (Proc.step denseImage) Pf ⟨⟨s, A 17⟩, os, none⟩ := by
  obtain ⟨hrsp, hdf, hregs, hrcx, hr9, hm⟩ := hs
  refine run47 (alloc_seg t s vs c8 c12 ra g c pl gw cw lab M n samerows B W (Heap ⋆ Z) hn hrsp hdf
    hregs hrcx hr9 hm) hri ?_
  rintro ⟨d0, pc⟩ ⟨hpc, hat⟩ hri0
  simp only at hpc hat hri0; subst hpc
  rw [zalloc_target]
  obtain ⟨hrsp0, hdf0, hrdi0, hregs0, c8', c12', hc8, hc12, hm0⟩ := hat
  have hm0' : d0.dmem =⋆ RetCell (A 23) d0.regs.rsp.toBitVec ⋆ (Reserve 24 d0.regs.rsp.toBitVec ⋆
      (Heap ⋆ ZF t.regs.rsp.toBitVec vs c8' c12' ra g c pl gw cw lab M n (setF B .workpermSz n) Z)) := by
    rw [hrsp0, reserve24]
    have h1 := hm0
    rw [zalloc_eq1] at h1
    exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => Heap.absorb h) h) h1
  refine ProcSpec.call (dense_nauty_zalloc_cells_romInv nautilBit 512 dense_nautilBit_inRom 4 n
    (ZF t.regs.rsp.toBitVec vs c8' c12' ra g c pl gw cw lab M n (setF B .workpermSz n) Z) (A 23))
    ⟨⟨⟨by show d0.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp0]; bv_omega, hdf0, hm0'⟩, hrdi0,
      by omega⟩, hri0⟩ ?_
  rintro os' s' ⟨⟨rfl, p, hrax, -, hp0, hp, hrsp', hdf', hsv', hm'⟩, hri'⟩
  rw [hrsp0, reserve24] at hm'
  rw [hrsp0] at hrsp'
  have hm'' : s'.dmem =⋆ BodyM t.regs.rsp.toBitVec (Owned 8 (t.regs.rsp.toBitVec - 80)) vs c8' c12'
      ra g c pl gw cw lab M n (setF B .workpermSz n) (WP (BitVec.ofNat 64 p) n n (fun _ => 0))
      (Heap ⋆ Z) := by
    rw [← zalloc_eq2]
    exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m h => by
      have e : (Heap ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆
          ZF t.regs.rsp.toBitVec vs c8' c12' ra g c pl gw cw lab M n (setF B .workpermSz n) Z)) =
          (Heap ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆
          ZF t.regs.rsp.toBitVec vs c8' c12' ra g c pl gw cw lab M n (setF B .workpermSz n) Z)) := rfl
      exact h) h) hm'
  refine run47 (zalloc_back _ vs c8' c12' ra g c pl gw cw lab M n samerows (setF B .workpermSz n)
    (Heap ⋆ Z) p hp0 hp s' hc8 hc12 (by rw [hrsp']; bv_omega) hdf' (Regs0.of_saved hregs0 hsv') hrax
    hm'') hri' ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hat1⟩ hri1
  simp only at hpc1 hat1 hri1; subst hpc1
  exact ready_p t ra rows g c pl gw lab M samerows canong (Bz B n p) n (Heap ⋆ Z) vs c8' c12' _ Pf
    hsl hal hn hM0 hM hc hlab hlsz hcsz hrows (hfin p hp0 hp) hsurj hsr (fun _ => 0) cw hinv0 d1 hat1
    hri1

theorem res0 (x : BitVec 64) (P : Mem 64 → Prop) : (Reserve 0 x ⋆ P) = P := by
  rw [Reserve, Owned.zero, emp_sep]

theorem free_eq (r : BitVec 64) (S : Mem 64 → Prop) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (W X : Mem 64 → Prop) :
    BodyM r S vs c8 c12 ra g c pl gw cw lab M n B W X =
      (S ⋆ (Owned 48 (r - 128) ⋆ Fr r vs c8 c12 ra (Rest g c pl gw cw lab M n B W X))) := by
  unfold BodyM; ac_rfl

open Hex.GraphIso.Nauty (invPerm) in
set_option maxHeartbeats 4000000 in
/-- From `L407ce0` (a nonempty block too small): `free(workperm)`, then `alloc_p`. -/
theorem free_p {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n))
    (g c pl : BitVec 64) (gw : Nat → BitVec 64) (lab : Array Nat) (M samerows : Nat)
    (canong : Array (VSet n)) (B : NaugraphF → Int) (W Z : Mem 64 → Prop)
    (vs : Nat → Int) (c8 c12 : Int) (os : OS) (Pf : Proc → Prop)
    (hsl : SavedOk t vs) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30)
    (hM0 : 0 < M) (hM : M < 2 ^ 25) (hc : c.toNat + 8 * (M * n) < 2 ^ 64)
    (hlab : ∀ j < n, lab[j]! < n) (hlsz : lab.size = n) (hcsz : canong.size = n)
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hfin : ∀ p : Nat, 0 < p → p + 4 * n ≤ 2 ^ 47 → ∀ (cw : Nat → BitVec 64) (m : MachineState),
      (∀ v < n, SetRep (fun w => cw (M * v + w)) M (cur rows lab canong samerows n)[v]!) →
      Done t ra (Rest g c pl gw cw lab M n (Bz B n p) (WP (BitVec.ofInt 64 (Bz B n p .workperm)) n n
        (arrInt (invPerm lab))) (Heap ⋆ Z)) m →
      RomInv denseImage.romMem nautilBit 512 m.data →
      Eventually (Proc.step denseImage) Pf ⟨m, os, none⟩)
    (hsurj : ∀ p < n, ∃ j < n, lab[j]! = p) (hsr : samerows ≤ n)
    (cw : Nat → BitVec 64)
    (hinv0 : ∀ v < samerows, SetRep (fun w => cw (M * v + w)) M canong[v]!) (s : MachineData)
    (hs : At40 t.regs.rsp.toBitVec vs c8 c12 ra g c pl gw cw lab M n samerows B W (Heap ⋆ Z) s)
    (hri : RomInv denseImage.romMem nautilBit 512 s) :
    Eventually (Proc.step denseImage) Pf ⟨⟨s, A 77⟩, os, none⟩ := by
  refine run47 (free_seg _ vs c8 c12 ra g c pl gw cw lab M n samerows B W (Heap ⋆ Z) s hs) hri ?_
  rintro ⟨d0, pc⟩ ⟨hpc, hat⟩ hri0
  simp only at hpc hat hri0; subst hpc
  rw [free_target]
  obtain ⟨hrsp0, hdf0, hregs0, c8', c12', hc8, hc12, hm0⟩ := hat
  rw [free_eq] at hm0
  refine ProcSpec.call (dense_free_spec (Owned 48 (t.regs.rsp.toBitVec - 128) ⋆
    Fr t.regs.rsp.toBitVec vs c8' c12' ra (Rest g c pl gw cw lab M n B W (Heap ⋆ Z))) (A 82))
    ⟨by show d0.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp0]; bv_omega, hdf0,
      by rw [res0, hrsp0]; exact hm0⟩ ?_
  rintro os' s' ⟨rfl, ⟨hrsp', hdf', hsv', hm'⟩, hdm', hrom'⟩
  rw [res0, hrsp0] at hm'
  rw [hrsp0] at hrsp'
  have hri' : RomInv denseImage.romMem nautilBit 512 s' := by
    unfold RomInv; rw [hdm', hrom']; exact hri0
  have hm'' : s'.dmem =⋆ BodyM t.regs.rsp.toBitVec (Owned 8 (t.regs.rsp.toBitVec - 80)) vs c8' c12'
      ra g c pl gw cw lab M n B W (Heap ⋆ Z) := by
    rw [free_eq]; exact hm'
  have hregs' := Regs0.of_saved hregs0 hsv'
  refine run47 (free_back _ vs c8' c12' ra g c pl gw cw lab M n samerows B W (Heap ⋆ Z) s' hc8 hc12
    (by rw [hrsp']; bv_omega) hdf' hregs' hm'') hri' ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hr1, hdf1, hdm1, -, hregs1, hrcx1, hr91⟩ hri1
  simp only at hpc1 hr1 hdf1 hdm1 hregs1 hrcx1 hr91 hri1; subst hpc1
  exact alloc_p t ra rows g c pl gw lab M samerows canong B W Z vs c8' c12' _ Pf hsl hal hn hM0 hM hc
    hlab hlsz hcsz hrows hfin hsurj hsr cw hinv0 d1
    ⟨by rw [hr1, hrsp']; bv_omega, by rw [hdf1, hdf'], hregs1, hrcx1, hr91, by rw [hdm1]; exact hm''⟩
    hri1

/-! ## The caller's memory -/

/-- The caller's memory at the entry, opened. -/
theorem pre_unpack {n : Nat} {m : Mem 64} {ra : Int64} {r : BitVec 64} {g c pl : BitVec 64} {M : Nat}
    {gw : Nat → BitVec 64} {rows : Array (VSet n)} {canong : Array (VSet n)} {samerows : Nat}
    {lab : Array Nat} {dnSz dn : Int} {R : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 128 r ⋆ (GraphAt g M gw rows ⋆ (CanongAt c M canong samerows ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (NaugraphAt dnSz dn ⋆ (Heap ⋆ R))))))) :
    (∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!) ∧ ∃ (cw : Nat → BitVec 64)
      (b : NaugraphF → Int), (∀ v < samerows, SetRep (fun w => cw (M * v + w)) M canong[v]!) ∧
      b .dnworkSz = dnSz ∧ b .dnwork = dn ∧
      m =⋆ RetCell ra r ⋆ (Reserve 128 r ⋆ Rest g c pl gw cw lab M n b
        (DynBlock 4 (b .workpermSz) (b .workperm)) (Heap ⋆ (DynBlock 4 (b .bucketSz) (b .bucket) ⋆
          (DynBlock 8 (b .worksetSz) (b .workset) ⋆ R)))) := by
  obtain ⟨m1, m2, hu1, hd1, h1, m3, m4, hu3, hd3, h3, m5, m6, hu5, hd5, ⟨hrows, h5⟩, m7, m8, hu7, hd7,
    ⟨cw, hcw, h7⟩, m9, m10, hu9, hd9, h9, m11, m12, hu11, hd11, ⟨b, hb1, hb2, h11⟩, h12⟩ := h
  refine ⟨hrows, cw, b, hcw, hb1, hb2, ?_⟩
  have e : (RetCell ra r ⋆ (Reserve 128 r ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
      (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      ((naugraphR.At b ⋆ DynBlock 4 (b .bucketSz) (b .bucket) ⋆
        DynBlock 4 (b .workpermSz) (b .workperm) ⋆ DynBlock 8 (b .worksetSz) (b .workset)) ⋆
      (Heap ⋆ R))))))) = (RetCell ra r ⋆ (Reserve 128 r ⋆ Rest g c pl gw cw lab M n b
        (DynBlock 4 (b .workpermSz) (b .workperm)) (Heap ⋆ (DynBlock 4 (b .bucketSz) (b .bucket) ⋆
          (DynBlock 8 (b .worksetSz) (b .workset) ⋆ R))))) := by
    unfold Rest; ac_rfl
  rw [← e]
  exact ⟨m1, m2, hu1, hd1, h1, m3, m4, hu3, hd3, h3, m5, m6, hu5, hd5, h5, m7, m8, hu7, hd7, h7,
    m9, m10, hu9, hd9, h9, m11, m12, hu11, hd11, h11, h12⟩

/-- The caller's memory at the return, closed. -/
theorem post_pack {n : Nat} {m : Mem 64} {g c pl : BitVec 64} {M : Nat}
    {gw cw : Nat → BitVec 64} {rows cn : Array (VSet n)} {lab : Array Nat} {dnSz dn : Int}
    {R : Mem 64 → Prop} {B : NaugraphF → Int} {W : Mem 64 → Prop} {bs bp ws wq : Int}
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!)
    (hcw : ∀ v < n, SetRep (fun w => cw (M * v + w)) M cn[v]!)
    (hd1 : B .dnworkSz = dnSz) (hd2 : B .dnwork = dn) (hb1 : B .bucketSz = bs)
    (hb2 : B .bucket = bp) (hw1 : B .worksetSz = ws) (hw2 : B .workset = wq)
    (hW : ∀ m', W m' → DynBlock 4 (B .workpermSz) (B .workperm) m')
    (h : Rest g c pl gw cw lab M n B W (Heap ⋆ (DynBlock 4 bs bp ⋆ (DynBlock 8 ws wq ⋆ R))) m) :
    (GraphAt g M gw rows ⋆ (CanongAt c M cn n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (NaugraphAt dnSz dn ⋆ (Heap ⋆ R))))) m := by
  have e : Rest g c pl gw cw lab M n B W (Heap ⋆ (DynBlock 4 bs bp ⋆ (DynBlock 8 ws wq ⋆ R))) =
      (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 8 c (words cw) (M * n) ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ ((naugraphR.At B ⋆ DynBlock 4 bs bp ⋆ W ⋆
          DynBlock 8 ws wq) ⋆ (Heap ⋆ R))))) := by
    unfold Rest; ac_rfl
  rw [e] at h
  obtain ⟨m5, m6, hu5, hd5, h5, m7, m8, hu7, hd7, h7, m9, m10, hu9, hd9, h9, m11, m12, hu11, hd11,
    h11, h12⟩ := h
  refine ⟨m5, m6, hu5, hd5, ⟨hrows, h5⟩, m7, m8, hu7, hd7, ⟨cw, hcw, h7⟩, m9, m10, hu9, hd9, h9,
    m11, m12, hu11, hd11, ⟨B, hd1, hd2, ?_⟩, h12⟩
  rw [hb1, hb2, hw1, hw2]
  exact sep_mono (fun _ h => sep_mono (fun _ h => h) (fun _ h => hW _ h) h) (fun _ h => h) h11

/-- `workperm`'s cells and the rest of the block are the block again. -/
theorem wp_dyn {cap : Int} {p : Int} {n : Nat} {vals : Nat → Int} {m : Mem 64} (hc : 0 ≤ cap)
    (hb : cap.toNat = 0 ∨ (0 ≤ p ∧ p + 4 * cap.toNat ≤ 2 ^ 47)) (hn : n ≤ cap.toNat)
    (h : WP (BitVec.ofInt 64 p) cap.toNat n vals m) : DynBlock 4 cap p m := by
  have hle : 4 * cap.toNat ≤ 2 ^ 64 := by rcases hb with h0 | ⟨h1, h2⟩ <;> omega
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  have hO := CellsAt.owned 4 _ vals n m1 (by omega) h1
  refine DynBlock.intro hc hb ?_
  rw [show 4 * cap.toNat = 4 * n + 4 * (cap.toNat - n) by omega, Owned.split _ _ _ (by omega)]
  exact ⟨m1, m2, hu, hd, hO, h2⟩

/-- The kept block: its first `n` cells (some values), and the rest. -/
theorem dyn_wp {cap : Int} {p : Int} {n : Nat} {m : Mem 64} (hb : 4 * cap.toNat ≤ 2 ^ 64)
    (hn : n ≤ cap.toNat) (h : DynBlock 4 cap p m) :
    ∃ vals, WP (BitVec.ofInt 64 p) cap.toNat n vals m := by
  have ho := h.owned
  rw [show 4 * cap.toNat = 4 * n + 4 * (cap.toNat - n) by omega, Owned.split _ _ _ (by omega)] at ho
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := ho
  obtain ⟨vals, hv⟩ := CellsAt.of_owned 4 _ n m1 (by omega) h1
  exact ⟨vals, m1, m2, hu, hd, hv, h2⟩

theorem body_w (r : BitVec 64) (S : Mem 64 → Prop) (vs : Nat → Int) (c8 c12 : Int) (ra : Int64)
    (g c pl : BitVec 64) (gw cw : Nat → BitVec 64) (lab : Array Nat) (M n : Nat)
    (B : NaugraphF → Int) (W X : Mem 64 → Prop) :
    BodyM r S vs c8 c12 ra g c pl gw cw lab M n B W X =
      (W ⋆ (Owned 48 (r - 128) ⋆ (S ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (cell 4 (r - 64) c8 ⋆
      (cell 4 (r - 60) c12 ⋆ (Owned 8 (r - 72) ⋆ (Owned 8 (r - 56) ⋆ (RetCell ra r ⋆
      (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 8 c (words cw) (M * n) ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (naugraphR.At B ⋆ X))))))))))))) := by
  unfold BodyM Fr Rest; ac_rfl

/-- The kept block, in the body's memory. -/
theorem at40_wp {r : BitVec 64} {vs : Nat → Int} {c8 c12 : Int} {ra : Int64} {g c pl : BitVec 64}
    {gw cw : Nat → BitVec 64} {lab : Array Nat} {M n samerows : Nat} {B : NaugraphF → Int}
    {cap p : Int} {X : Mem 64 → Prop} {s : MachineData} (hb : 4 * cap.toNat ≤ 2 ^ 64)
    (hn : n ≤ cap.toNat)
    (h : At40 r vs c8 c12 ra g c pl gw cw lab M n samerows B (DynBlock 4 cap p) X s) :
    ∃ vals, At40 r vs c8 c12 ra g c pl gw cw lab M n samerows B
      (WP (BitVec.ofInt 64 p) cap.toNat n vals) X s := by
  obtain ⟨h1, h2, h3, h4, h5, hm⟩ := h
  have hm' : s.dmem =⋆ BodyM r (Owned 8 (r - 80)) vs c8 c12 ra g c pl gw cw lab M n B
    (DynBlock 4 cap p) X := hm
  rw [body_w] at hm'
  obtain ⟨m1, m2, hu, hd, hD, hR⟩ := hm'
  obtain ⟨vals, hv⟩ := dyn_wp hb hn hD
  refine ⟨vals, h1, h2, h3, h4, h5, ?_⟩
  show s.dmem =⋆ BodyM r (Owned 8 (r - 80)) vs c8 c12 ra g c pl gw cw lab M n B _ X
  rw [body_w]
  exact ⟨m1, m2, hu, hd, hv, hR⟩

theorem rest_dyn {m : Mem 64} {ra : Int64} {r : BitVec 64} {g c pl : BitVec 64}
    {gw cw : Nat → BitVec 64} {lab : Array Nat} {M n : Nat} {B : NaugraphF → Int} {cap p : Int}
    {X : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 128 r ⋆ Rest g c pl gw cw lab M n B (DynBlock 4 cap p) X)) :
    0 ≤ cap ∧ (cap.toNat = 0 ∨ (0 ≤ p ∧ p + 4 * cap.toNat ≤ 2 ^ 47)) := by
  have e : (RetCell ra r ⋆ (Reserve 128 r ⋆ Rest g c pl gw cw lab M n B (DynBlock 4 cap p) X)) =
      (DynBlock 4 cap p ⋆ (RetCell ra r ⋆ (Reserve 128 r ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
      (CellsAt 8 c (words cw) (M * n) ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (naugraphR.At B ⋆ X))))))) := by
    unfold Rest; ac_rfl
  rw [e] at h
  obtain ⟨_, _, _, _, h1, _⟩ := h
  exact ⟨h1.1, h1.2.1⟩

theorem bz_ne (B : NaugraphF → Int) (n p : Nat) (f : NaugraphF) (h1 : f ≠ .workpermSz)
    (h2 : f ≠ .workperm) : Bz B n p f = B f := by
  unfold Bz; rw [setF_ne _ _ h2, setF_ne _ _ h1]

theorem bz_sz (B : NaugraphF → Int) (n p : Nat) : Bz B n p .workpermSz = (n : Int) := by
  unfold Bz; rw [setF_ne _ _ (by decide), setF_self]

theorem bz_wp (B : NaugraphF → Int) (n p : Nat) (hp : p < 2 ^ 63) :
    Bz B n p .workperm = (p : Int) := by
  unfold Bz; rw [setF_self]; exact Track4.toInt_ofNat64 hp

end

end Updatecan

/-- `updatecan`'s entry in the dense image (`chunk047`, `0x407be0`). -/
noncomputable def denseUpdatecan : Int64 := denseProg.toExecutable.addrOf 7518

open Updatecan in
open Hex.GraphIso.Nauty (invPerm) in
set_option maxHeartbeats 4000000 in
/-- **`updatecan` in the dense image.** `g` holds `n` rows of `M` setwords representing `rows`,
`canong` `n` rows of which the first `samerows` represent `canong`'s, `lab` a permutation of
`0 .. n-1`. naugraph.c's `workperm` is reused if it has room for `n` entries, otherwise freed (if
any) and reallocated with `nauty_zalloc(4 n)`, whose result is nonzero by its contract, so the
`alloc_error` branch (`je L407d03`, the call at `0x407d08`) is not taken (`zalloc_back`). Then
`canong` represents all `n` rows of HexGraphIso's `updatecan ⟨rows⟩ canong lab samerows`. -/
theorem dense_updatecan_spec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (canong : Array (VSet n)) (c : BitVec 64) (lab : Array Nat) (pl : BitVec 64) (samerows M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage denseUpdatecan ra
      (fun _ t => SysV.Call 128 (GraphAt g M gw rows ⋆ (CanongAt c M canong samerows ⋆
          (CellsAt 4 pl (arrInt lab) n ⋆ (NaugraphAt dnSz dn ⋆ (Heap ⋆ R))))) ra t ∧
        t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = c ∧ t.regs.rdx.toBitVec = pl ∧
        t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 samerows ∧
        t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
        t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
        canong.size = n ∧ lab.size = n ∧ (∀ j < n, lab[j]! < n) ∧ (∀ p < n, ∃ j < n, lab[j]! = p) ∧
        samerows ≤ n ∧ n < 1073741824 ∧ 0 < M ∧ M < 33554432 ∧ n ≤ 64 * M ∧
        c.toNat + 8 * (M * n) < 2 ^ 64 ∧
        RomInv denseImage.romMem nautilBit 512 t)
      (fun os t os' s => os' = os ∧
        SysV.Ret 128 (GraphAt g M gw rows ⋆
          (CanongAt c M (Hex.GraphIso.Nauty.updatecan ⟨rows⟩ canong lab samerows) n ⋆
          (CellsAt 4 pl (arrInt lab) n ⋆ (NaugraphAt dnSz dn ⋆ (Heap ⋆ R))))) ra t s ∧
        RomInv denseImage.romMem nautilBit 512 s) := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hcsz, hlsz, hlab, hsurj, hsr, hn, hM0,
    hM, -, hc, hinv⟩
  obtain ⟨hrows, cw, b, hcw0, hb1, hb2, hm'⟩ := pre_unpack hm
  obtain ⟨hcap0, hcapb⟩ := rest_dyn hm'
  have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  have hn' : n < 2 ^ 30 := hn
  have hM' : M < 2 ^ 25 := hM
  have hcap' : b .workpermSz < 2 ^ 47 := by rcases hcapb with h | ⟨h1, h2⟩ <;> omega
  have hupd : ∀ cw' : Nat → BitVec 64,
      (∀ v < n, SetRep (fun w => cw' (M * v + w)) M (cur rows lab canong samerows n)[v]!) →
      ∀ v < n, SetRep (fun w => cw' (M * v + w)) M
        (Hex.GraphIso.Nauty.updatecan ⟨rows⟩ canong lab samerows)[v]! := by
    intro cw' h v hv
    rw [NautyVerified.Spec.updatecan_eq]; exact h v hv
  have hfin : ∀ p : Nat, 0 < p → p + 4 * n ≤ 2 ^ 47 → ∀ (cw' : Nat → BitVec 64) (m : MachineState),
      (∀ v < n, SetRep (fun w => cw' (M * v + w)) M (cur rows lab canong samerows n)[v]!) →
      Updatecan.Done t ra (Rest g c pl gw cw' lab M n (Bz b n p) (WP (BitVec.ofInt 64 (Bz b n p .workperm)) n n
        (arrInt (invPerm lab))) (Heap ⋆ (DynBlock 4 (b .bucketSz) (b .bucket) ⋆
          (DynBlock 8 (b .worksetSz) (b .workset) ⋆ R)))) m →
      RomInv denseImage.romMem nautilBit 512 m.data →
      Eventually (Proc.step denseImage) (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧
        (σ.os = os ∧ SysV.Ret 128 (GraphAt g M gw rows ⋆
          (CanongAt c M (Hex.GraphIso.Nauty.updatecan ⟨rows⟩ canong lab samerows) n ⋆
          (CellsAt 4 pl (arrInt lab) n ⋆ (NaugraphAt dnSz dn ⋆ (Heap ⋆ R))))) ra t σ.m.data ∧
          RomInv denseImage.romMem nautilBit 512 σ.m.data)) ⟨m, os, none⟩ := by
    intro p hp0 hp cw' m hinv' ⟨hpc, hrsp, hdf', hsv, hmem⟩ hrim
    have hwp : Bz b n p .workperm = (p : Int) := bz_wp b n p (by omega)
    have e : (Bz b n p .workpermSz).toNat = n := by rw [bz_sz]; rfl
    refine .done _ ⟨rfl, hpc, rfl, ⟨hrsp, hdf', hsv, sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun _ h => h) (fun _ h => post_pack hrows (hupd cw' hinv')
        (by rw [bz_ne _ _ _ _ (by decide) (by decide)]; exact hb1)
        (by rw [bz_ne _ _ _ _ (by decide) (by decide)]; exact hb2)
        (bz_ne _ _ _ _ (by decide) (by decide)) (bz_ne _ _ _ _ (by decide) (by decide))
        (bz_ne _ _ _ _ (by decide) (by decide)) (bz_ne _ _ _ _ (by decide) (by decide))
        (fun m' h' => wp_dyn (cap := Bz b n p .workpermSz) (p := Bz b n p .workperm)
          (by rw [bz_sz]; omega) (by rw [e, hwp]; right; omega) (by rw [e]; exact Nat.le_refl _)
          (by rw [e]; exact h')) h) h) hmem⟩, hrim⟩
  unfold denseUpdatecan
  rw [← chunk047_addrOf' 0 (by decide)]
  refine run47 (entry_seg t ra g c pl gw cw lab M n samerows b _ _ hn' hM' hcap0 hcap' hdf hm' hrdi
    hrsi hrdx hrcx hr8 hr9) hinv ?_
  rintro ⟨s, pc⟩ ⟨vs, c8, c12, hsl, hat, hcase⟩ hri
  simp only at hcase hat hri
  rcases hcase with ⟨hle, hpc⟩ | ⟨h0, hpc⟩ | ⟨h0, hlt, hpc⟩ <;> subst hpc
  · obtain ⟨vals, hat'⟩ := at40_wp (by rcases hcapb with h | ⟨h1, h2⟩ <;> omega) hle hat
    refine ready_p t ra rows g c pl gw lab M samerows canong b _ _ vs c8 c12 os _ hsl hal' hn' hM0 hM'
      hc hlab hlsz hcsz hrows ?_ hsurj hsr vals cw hcw0 s hat' hri
    rintro cw' m hinv' ⟨hpc, hrsp, hdf', hsv, hmem⟩ hrim
    exact .done _ ⟨rfl, hpc, rfl, ⟨hrsp, hdf', hsv, sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun _ h => h) (fun _ h => post_pack hrows (hupd cw' hinv') hb1 hb2 rfl rfl rfl rfl
        (fun _ h => wp_dyn hcap0 hcapb hle h) h) h) hmem⟩, hrim⟩
  · exact alloc_p t ra rows g c pl gw lab M samerows canong b _ _ vs c8 c12 os _ hsl hal' hn' hM0 hM' hc
      hlab hlsz hcsz hrows hfin hsurj hsr cw hcw0 s hat hri
  · exact free_p t ra rows g c pl gw lab M samerows canong b _ _ vs c8 c12 os _ hsl hal' hn' hM0 hM' hc
      hlab hlsz hcsz hrows hfin hsurj hsr cw hcw0 s hat hri

end Track4.Fn
