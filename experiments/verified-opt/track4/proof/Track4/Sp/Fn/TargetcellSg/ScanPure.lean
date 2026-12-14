import Track4.Sp.Fn.TargetcellSg.Overlap
import Track4.Sp.Fn.TargetcellSg.Top
import NautyVerified.Proofs.Sparse.Bestcell.Cells
import NautyVerified.Spec.Processnode

/-!
# `targetcell_sg`: the cell scan's memory and model steps

`SM b W1 W2`: the statics with `work1` (`START`/`SIZE`) and `work2` (`nntcell`) opened to `n`
cells with contents `W1`, `W2` (`open_sm`, `close_sm`). `MI`: what the scan keeps of
HexGraphIso's `cells` (Bestcell.Model's `cellRun`/`cellStep`): a `Good` state `c` whose run
reaches `cells`, at position `first = i` with `k` cells, `START`/`SIZE` holding its starts and
sizes and `nntcell` agreeing with `W2` at the scanned positions. `mi_single` and `mi_nontriv`
are the two kinds of step.
-/

open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (DynBlock16 SgLoc SgAt HeapS NausparseF nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)
open NautyVerified.Proofs.Sparse.Bestcell (Cells Good cellRun cellStep cells mark mark_get
  mark_size push_get cellStep_single cellStep_nontriv good_single good_nontriv cellRun_succ
  cellRun_fuel)
open Hex.GraphIso.Nauty (cellEnd)

theorem sep_acS {m : Mem 64} {P Q : Mem 64 → Prop} (e : P = Q) (h : m =⋆ P) : m =⋆ Q := e ▸ h

/-! ## The memory -/

/-- The statics with the first `n` cells of `work1` and `work2` taken out. -/
def SnR (b : NausparseF → Int) (n : Nat) : Mem 64 → Prop :=
  nausparseR.At b ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
    (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
      (Owned (4 * ((b .work1Sz).toNat - n)) (BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * n)) ⋆
      (Owned (4 * ((b .work2Sz).toNat - n)) (BitVec.ofInt 64 (b .work2) + BitVec.ofNat 64 (4 * n)) ⋆
        (HitsAt (b .work3Sz) (b .work3) ⋆ DynBlock16 4 (b .work4Sz) (b .work4))))))

/-- The statics with `work1` and `work2` open: `n` cells `W1` at `work1`, `W2` at `work2`. -/
def SM (b : NausparseF → Int) (n : Nat) (W1 W2 : Nat → Int) : Mem 64 → Prop :=
  CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆
    (CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆ SnR b n)

/-- The two blocks' bounds. -/
structure WB (b : NausparseF → Int) (n : Nat) : Prop where
  c1 : (n : Int) ≤ b .work1Sz
  c2 : (n : Int) ≤ b .work2Sz
  p1 : 0 ≤ b .work1
  p2 : 0 ≤ b .work2
  e1 : b .work1 + 4 * (b .work1Sz).toNat ≤ 2 ^ 47
  e2 : b .work2 + 4 * (b .work2Sz).toNat ≤ 2 ^ 47

theorem dyn_open {cap p : Int} {n : Nat} {m : Mem 64} (h : DynBlock 4 cap p m)
    (hc : (n : Int) ≤ cap) (hn : 0 < n) :
    (0 ≤ p ∧ p + 4 * cap.toNat ≤ 2 ^ 47) ∧ ∃ W, (CellsAt 4 (BitVec.ofInt 64 p) W n ⋆
      Owned (4 * (cap.toNat - n)) (BitVec.ofInt 64 p + BitVec.ofNat 64 (4 * n))) m := by
  have hb := h.bound (by omega)
  refine ⟨hb, ?_⟩
  have ho := h.owned
  rw [show 4 * cap.toNat = 4 * n + 4 * (cap.toNat - n) by omega,
    Owned.split _ _ _ (by omega)] at ho
  obtain ⟨x, y, hu, hd, hx, hy⟩ := ho
  obtain ⟨W, hW⟩ := CellsAt.of_owned 4 _ n x (by omega) hx
  exact ⟨W, x, y, hu, hd, hW, hy⟩

theorem dyn_close {cap p : Int} {n : Nat} {m : Mem 64} {W : Nat → Int}
    (h : (CellsAt 4 (BitVec.ofInt 64 p) W n ⋆
      Owned (4 * (cap.toNat - n)) (BitVec.ofInt 64 p + BitVec.ofNat 64 (4 * n))) m)
    (hc : (n : Int) ≤ cap) (hb : 0 ≤ p ∧ p + 4 * cap.toNat ≤ 2 ^ 47) : DynBlock 4 cap p m := by
  refine DynBlock.intro (by omega) (.inr hb) ?_
  rw [show 4 * cap.toNat = 4 * n + 4 * (cap.toNat - n) by omega,
    Owned.split _ _ _ (by omega)]
  obtain ⟨x, y, hu, hd, hx, hy⟩ := h
  exact ⟨x, y, hu, hd, CellsAt.owned 4 _ W n x (by omega) hx, hy⟩

theorem snopen_sm {b : NausparseF → Int} {n : Nat} {m : Mem 64} (h : SnOpen b m)
    (h1 : (n : Int) ≤ b .work1Sz) (h2 : (n : Int) ≤ b .work2Sz) (hn : 0 < n) :
    WB b n ∧ ∃ W1 W2, SM b n W1 W2 m := by
  unfold SnOpen at h
  obtain ⟨a0, r0, u0, d0, ha0, r0h⟩ := h
  obtain ⟨a1, r1, u1, d1, ha1, r1h⟩ := r0h
  obtain ⟨a2, r2, u2, d2, ha2, r2h⟩ := r1h
  obtain ⟨a3, r3, u3, d3, ha3, r3h⟩ := r2h
  obtain ⟨a4, r4, u4, d4, ha4, r4h⟩ := r3h
  obtain ⟨hb1, W1, hW1⟩ := dyn_open ha3 h1 hn
  obtain ⟨hb2, W2, hW2⟩ := dyn_open ha4 h2 hn
  refine ⟨⟨h1, h2, hb1.1, hb2.1, hb1.2, hb2.2⟩, W1, W2, ?_⟩
  have e : SM b n W1 W2 = (CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆
      Owned (4 * ((b .work1Sz).toNat - n)) (BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * n))) ⋆
      ((CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆
      Owned (4 * ((b .work2Sz).toNat - n)) (BitVec.ofInt 64 (b .work2) + BitVec.ofNat 64 (4 * n))) ⋆
      (nausparseR.At b ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
        (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
          (HitsAt (b .work3Sz) (b .work3) ⋆ DynBlock16 4 (b .work4Sz) (b .work4)))))) := by
    unfold SM SnR; ac_rfl
  rw [e]
  have hm : (nausparseR.At b ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
        ((CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆
      Owned (4 * ((b .work1Sz).toNat - n)) (BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * n))) ⋆
        ((CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆
      Owned (4 * ((b .work2Sz).toNat - n)) (BitVec.ofInt 64 (b .work2) + BitVec.ofNat 64 (4 * n))) ⋆
          (HitsAt (b .work3Sz) (b .work3) ⋆ DynBlock16 4 (b .work4Sz) (b .work4))))))) m :=
    ⟨a0, r0, u0, d0, ha0, a1, r1, u1, d1, ha1, a2, r2, u2, d2, ha2, a3, r3, u3, d3, hW1,
      a4, r4, u4, d4, hW2, r4h⟩
  exact sep_acS (by ac_rfl) hm

theorem sm_snopen {b : NausparseF → Int} {n : Nat} {m : Mem 64} {W1 W2 : Nat → Int}
    (hw : WB b n) (h : SM b n W1 W2 m) : SnOpen b m := by
  have e : SM b n W1 W2 = nausparseR.At b ⋆ (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆
      (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
        ((CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆
      Owned (4 * ((b .work1Sz).toNat - n)) (BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * n))) ⋆
        ((CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆
      Owned (4 * ((b .work2Sz).toNat - n)) (BitVec.ofInt 64 (b .work2) + BitVec.ofNat 64 (4 * n))) ⋆
          (HitsAt (b .work3Sz) (b .work3) ⋆ DynBlock16 4 (b .work4Sz) (b .work4)))))) := by
    unfold SM SnR; ac_rfl
  rw [e] at h
  unfold SnOpen
  obtain ⟨a0, r0, u0, d0, ha0, a1, r1, u1, d1, ha1, a2, r2, u2, d2, ha2, a3, r3, u3, d3, h3,
    a4, r4, u4, d4, h4, r4h⟩ := h
  exact ⟨a0, r0, u0, d0, ha0, a1, r1, u1, d1, ha1, a2, r2, u2, d2, ha2, a3, r3, u3, d3,
    dyn_close h3 hw.c1 ⟨hw.p1, hw.e1⟩, a4, r4, u4, d4, dyn_close h4 hw.c2 ⟨hw.p2, hw.e2⟩, r4h⟩

/-! ## The model state -/

section
variable {n : Nat} {labv ptnv : Array Nat} {level : Nat}

/-- The scan's model state at position `i` with `k` cells found. -/
structure MI (n : Nat) (labv ptnv : Array Nat) (level : Nat) (i k : Nat) (W1 W2 : Nat → Int)
    (c : Cells) : Prop where
  good : Good n labv c
  run : cellRun n labv ptnv level (n - i) c = cells n labv ptnv level
  first : c.first = i
  size : c.starts.size = k
  starts : ∀ j < k, W1 j = c.starts[j]!
  sizes : ∀ j < k, W1 (n / 2 + j) = c.sizes[j]!
  nnt : ∀ p < i, W2 labv[p]! = c.nntcell[labv[p]!]!

theorem mi_start (hok : PartOk n level labv ptnv) (W1 W2 : Nat → Int) :
    MI n labv ptnv level 0 0 W1 W2 ⟨#[], #[], Array.replicate n n, 0⟩ :=
  ⟨NautyVerified.Proofs.Sparse.Bestcell.good_start hok.labSmall, by simp [cells], rfl, rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem lab_inj (hok : PartOk n level labv ptnv) :
    ∀ a b, a < n → b < n → labv[a]! = labv[b]! → a = b :=
  NautyVerified.Spec.surj_inj (f := fun j => labv[j]!) hok.labSmall
    (fun v hv => hok.labSurj v hv)

/-- A trivial cell at `i` (`ptn[i] ≤ level`): `nntcell[lab[i]] = n`. -/
theorem mi_single (hok : PartOk n level labv ptnv) {i k : Nat} {W1 W2 : Nat → Int} {c : Cells}
    (h : MI n labv ptnv level i k W1 W2 c) (hi : i < n) (hp : ptnv[i]! ≤ level) :
    MI n labv ptnv level (i + 1) k W1 (upd W2 labv[i]! n) (cellStep labv ptnv level c) := by
  have hf : c.first < n := by rw [h.first]; exact hi
  have hc := cellStep_single (lab := labv) hok.ptnSize hf hok.ptnLast (by rw [h.first]; exact hp)
  have hinj := lab_inj hok
  rw [hc]
  refine ⟨?_, ?_, by simp [h.first], h.size, h.starts, h.sizes, ?_⟩
  · rw [← hc]; exact good_single h.good hok.ptnSize hf hok.ptnLast (by rw [h.first]; exact hp)
  · rw [← hc, ← h.run, show n - i = (n - (i + 1)) + 1 by omega, cellRun_succ _ hf]
  · intro p hp'
    simp only [upd]
    by_cases hpi : p = i
    · subst hpi
      rw [if_pos rfl, h.good.rest p (Nat.le_of_eq h.first) hi]
    · rw [if_neg (fun e => hpi (hinj p i (by omega) hi e))]
      exact h.nnt p (by omega)

/-- `cellEnd` is where the inner loop stops. -/
theorem cellEnd_at (hok : PartOk n level labv ptnv) {i j : Nat} (hi : i ≤ j) (hj : j < n)
    (hlt : ∀ l, i ≤ l → l < j → level < ptnv[l]!) (hle : ptnv[j]! ≤ level) :
    cellEnd ptnv level i = j := by
  have sp := NautyVerified.Spec.cellEnd_spec hok.ptnSize (show i < n by omega) hok.ptnLast
  rcases Nat.lt_trichotomy (cellEnd ptnv level i) j with h | h | h
  · have := hlt _ sp.1 h; omega
  · exact h
  · have := sp.2.2.2 j hi h; omega

/-- A nontrivial cell `[i, j]`: `START[k] = i`, `SIZE[k] = j + 1 - i`, `nntcell = k` on it. -/
theorem mi_nontriv (hok : PartOk n level labv ptnv) {i j k : Nat} {W1 W2 W2' : Nat → Int}
    {c : Cells} (h : MI n labv ptnv level i k W1 W2 c) (hij : i < j) (hj : j < n)
    (hlt : ∀ l, i ≤ l → l < j → level < ptnv[l]!) (hle : ptnv[j]! ≤ level)
    (hw1 : W1 k = i) (hw2 : ∀ p, i ≤ p → p ≤ j → W2' labv[p]! = k)
    (hw2' : ∀ p < i, W2' labv[p]! = W2 labv[p]!) :
    MI n labv ptnv level (j + 1) (k + 1) (upd W1 (n / 2 + k) ((j + 1 - i : Nat) : Int)) W2'
      (cellStep labv ptnv level c) := by
  have hf : c.first < n := by rw [h.first]; omega
  have he := cellEnd_at hok (Nat.le_of_lt hij) hj hlt hle
  have hp : level < ptnv[c.first]! := by rw [h.first]; exact hlt i (Nat.le_refl _) hij
  have hc := cellStep_nontriv (lab := labv) hok.ptnSize hf hok.ptnLast hp
  have hg := good_nontriv h.good hok.ptnSize hf hok.ptnLast hp hok.labSmall (lab_inj hok)
  have hhalf := h.good.half
  have hsz := h.good.sizes
  have hnsz := h.good.nsize
  have e1 : cellEnd ptnv level c.first = j := by rw [h.first]; exact he
  rw [h.first, he] at hc
  rw [hc] at hg ⊢
  have hk2 : 2 * k ≤ i := by rw [← h.size, ← h.first]; exact hhalf
  refine ⟨hg, ?_, rfl, by simp [h.size], ?_, ?_, ?_⟩
  · rw [← hc, ← h.run, show n - i = (n - i - 1) + 1 by omega, cellRun_succ _ hf]
    exact cellRun_fuel hok.ptnSize hok.ptnLast _ _ _
      (by rw [cellStep_first' hok hf, e1]; omega) (by rw [cellStep_first' hok hf, e1]; omega)
  · intro l hl
    simp only [upd]
    rw [if_neg (by omega), push_get]
    by_cases hlk : l < k
    · rw [if_pos (by rw [h.size]; exact hlk)]; exact h.starts l hlk
    · rw [if_neg (by rw [h.size]; exact hlk), if_pos (by rw [h.size]; omega),
        show l = k by omega, hw1]
  · intro l hl
    simp only [upd]
    rw [push_get, hsz]
    by_cases hlk : l < k
    · rw [if_neg (by omega), if_pos (by rw [h.size]; exact hlk)]; exact h.sizes l hlk
    · rw [if_pos (by omega), if_neg (by rw [h.size]; exact hlk), if_pos (by rw [h.size]; omega)]
      congr 1; omega
  · intro p hp'
    have hlp := hok.labSmall p (by omega)
    rw [mark_get _ _ _ _ _ (by rw [hnsz]; exact hlp)]
    by_cases hpi : i ≤ p
    · rw [hw2 p hpi (by omega), if_pos ⟨p, by rw [List.mem_range'_1]; omega, rfl⟩, h.size]
    · rw [hw2' p (by omega), h.nnt p (by omega), if_neg]
      rintro ⟨q, hq, e⟩
      rw [List.mem_range'_1] at hq
      have := lab_inj hok q p (by omega) (by omega) e
      omega
where
  cellStep_first' (hok : PartOk n level labv ptnv) {c : Cells} (hf : c.first < n) :
      (cellStep labv ptnv level c).first = cellEnd ptnv level c.first + 1 := by
    unfold cellStep; split <;> rfl

end

/-! ## Loads and stores under the frame -/

section
variable {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
  {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {lab ptn : BitVec 64}
  {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}

theorem xargs_part (Gs F : Mem 64 → Prop) :
    XArgsS r G sg L lab ptn labv ptnv level hint M Gs F =
      PartAt lab ptn n level labv ptnv ⋆ (ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆
        (ArgInt (r + 24) n ⋆ (SgAt sg L G ⋆ (Gs ⋆ F))))) := by
  unfold XArgsS; ac_rfl

theorem frame_gen (A Gs F : Mem 64 → Prop) :
    TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (A ⋆ Gs) F) =
      A ⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs F) := by
  rw [TFr.pull (xargs_pullS ..), TFr.pull (xargs_pullS r G sg L lab ptn labv ptnv level hint M Gs F),
    sep_assoc]

theorem xpart_ok {Gs F : Mem 64 → Prop}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs F)) :
    PartOk n level labv ptnv := by
  rw [TFr.pull (xargs_part ..)] at h
  exact (PartAt.elim h).1

theorem xlab_load {Gs F : Mem 64 → Prop}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs F)) {i : Nat}
    (hi : i < n) : ∃ F', m =⋆ Eq ((Int.toBytes 4 (arrInt labv i)).At (cellAddr 4 lab i)) ⋆ F' := by
  rw [TFr.pull (xargs_part ..)] at h
  obtain ⟨-, h⟩ := PartAt.elim h
  rw [sep_assoc] at h
  exact CellsAt.load h hi

theorem xptn_load {Gs F : Mem 64 → Prop}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M Gs F)) {i : Nat}
    (hi : i < n) : ∃ F', m =⋆ Eq ((Int.toBytes 4 (arrInt ptnv i)).At (cellAddr 4 ptn i)) ⋆ F' := by
  rw [TFr.pull (xargs_part ..)] at h
  obtain ⟨-, h⟩ := PartAt.elim h
  rw [sep_assoc, sep_comm_l (CellsAt 4 lab (arrInt labv) n)] at h
  exact CellsAt.load h hi

theorem sm_comm (b : NausparseF → Int) (W1 W2 : Nat → Int) :
    SM b n W1 W2 = CellsAt 4 (BitVec.ofInt 64 (b .work2)) W2 n ⋆
      (CellsAt 4 (BitVec.ofInt 64 (b .work1)) W1 n ⋆ SnR b n) := by
  unfold SM; ac_rfl

theorem sm_st1 {F : Mem 64 → Prop} {b : NausparseF → Int} {W1 W2 : Nat → Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F))
    {i : Nat} (hi : i < n) {a : BitVec 64} (ha : a = cellAddr 4 (BitVec.ofInt 64 (b .work1)) i)
    {v v' : Int} (hv : v = v') :
    m.storeInt a 4 v =⋆
      TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n (upd W1 i v') W2) F) := by
  subst ha hv; unfold SM at h ⊢; rw [frame_gen] at h ⊢; exact CellsAt.store h hi _

theorem sm_st2 {F : Mem 64 → Prop} {b : NausparseF → Int} {W1 W2 : Nat → Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F))
    {i : Nat} (hi : i < n) {a : BitVec 64} (ha : a = cellAddr 4 (BitVec.ofInt 64 (b .work2)) i)
    {v v' : Int} (hv : v = v') :
    m.storeInt a 4 v =⋆
      TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 (upd W2 i v')) F) := by
  subst ha hv; rw [sm_comm] at h ⊢; rw [frame_gen] at h ⊢; exact CellsAt.store h hi _

theorem sm_ld1 {F : Mem 64 → Prop} {b : NausparseF → Int} {W1 W2 : Nat → Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F))
    {i : Nat} (hi : i < n) :
    ∃ F', m =⋆ Eq ((Int.toBytes 4 (W1 i)).At (cellAddr 4 (BitVec.ofInt 64 (b .work1)) i)) ⋆ F' := by
  unfold SM at h; rw [frame_gen] at h; exact CellsAt.load h hi

theorem sm_ld2 {F : Mem 64 → Prop} {b : NausparseF → Int} {W1 W2 : Nat → Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F))
    {i : Nat} (hi : i < n) :
    ∃ F', m =⋆ Eq ((Int.toBytes 4 (W2 i)).At (cellAddr 4 (BitVec.ofInt 64 (b .work2)) i)) ⋆ F' := by
  rw [sm_comm] at h; rw [frame_gen] at h; exact CellsAt.load h hi

end

/-- A write of `nntcell` at a position not yet scanned keeps `MI`. -/
theorem mi_upd2 {n : Nat} {labv ptnv : Array Nat} {level : Nat}
    (hok : PartOk n level labv ptnv) {i k j : Nat} {W1 W2 : Nat → Int} {c : Cells}
    (h : MI n labv ptnv level i k W1 W2 c) (hij : i ≤ j) (hj : j < n) (v : Int) :
    MI n labv ptnv level i k W1 (upd W2 labv[j]! v) c := by
  refine ⟨h.good, h.run, h.first, h.size, h.starts, h.sizes, fun p hp => ?_⟩
  simp only [upd]
  rw [if_neg (fun e => by have := lab_inj hok p j (by omega) hj e; omega)]
  exact h.nnt p hp

end Track4.Sp.Fn.TargetcellSg
