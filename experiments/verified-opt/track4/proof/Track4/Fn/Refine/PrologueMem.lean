import Track4.Fn.Refine.Prologue0

/-!
# `refine`'s prologue: memory at the entry and at `L407df6`

`pr_entry` cuts the contract's memory into the prologue's (`pr_PM`, with naugraph.c's work
blocks `pr_WZ` and the untouched rest `Junk ⋆ pr_Y`); the `pr_g*` lemmas re-form the work blocks
after a reallocation; `pr_body` turns the memory at `L407df6` into the body's `Body P V`, and
`pr_closeOk` gives the contract's memory back from the body's at the end.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList DynBlock NaugraphAt GraphAt)
open Track4.RefineC (StackArgs SetAt)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-! ## Floating existentials and pure facts out of separating conjunctions -/

theorem pr_exl {α : Sort _} (P : α → Mem 64 → Prop) (Q : Mem 64 → Prop) :
    ((fun m => ∃ x, P x m) ⋆ Q) = fun m => ∃ x, (P x ⋆ Q) m := by
  funext m; apply propext; constructor
  · rintro ⟨a, b, hu, hd, ⟨x, hx⟩, hb⟩; exact ⟨x, a, b, hu, hd, hx, hb⟩
  · rintro ⟨x, a, b, hu, hd, hx, hb⟩; exact ⟨a, b, hu, hd, ⟨x, hx⟩, hb⟩

theorem pr_exr {α : Sort _} (P : α → Mem 64 → Prop) (Q : Mem 64 → Prop) :
    (Q ⋆ fun m => ∃ x, P x m) = fun m => ∃ x, (Q ⋆ P x) m := by
  funext m; apply propext; constructor
  · rintro ⟨a, b, hu, hd, ha, ⟨x, hx⟩⟩; exact ⟨x, a, b, hu, hd, ha, hx⟩
  · rintro ⟨x, a, b, hu, hd, ha, hx⟩; exact ⟨a, b, hu, hd, ha, ⟨x, hx⟩⟩

theorem pr_pl (p : Prop) (P Q : Mem 64 → Prop) :
    ((fun m => p ∧ P m) ⋆ Q) = fun m => p ∧ (P ⋆ Q) m := by
  funext m; apply propext; constructor
  · rintro ⟨a, b, hu, hd, ⟨hp, hx⟩, hb⟩; exact ⟨hp, a, b, hu, hd, hx, hb⟩
  · rintro ⟨hp, a, b, hu, hd, hx, hb⟩; exact ⟨a, b, hu, hd, ⟨hp, hx⟩, hb⟩

theorem pr_pr (p : Prop) (P Q : Mem 64 → Prop) :
    (Q ⋆ fun m => p ∧ P m) = fun m => p ∧ (Q ⋆ P) m := by
  funext m; apply propext; constructor
  · rintro ⟨a, b, hu, hd, ha, ⟨hp, hx⟩⟩; exact ⟨hp, a, b, hu, hd, ha, hx⟩
  · rintro ⟨hp, a, b, hu, hd, ha, hx⟩; exact ⟨a, b, hu, hd, ha, ⟨hp, hx⟩⟩

theorem pr_owned_cells (k : Nat) (a : BitVec 64) (n : Nat) (h : k * n ≤ 2 ^ 64) :
    Owned (k * n) a = fun m => ∃ vs, CellsAt k a vs n m := by
  funext m; apply propext
  exact ⟨CellsAt.of_owned k a n m h, fun ⟨vs, hv⟩ => CellsAt.owned k a vs n m h hv⟩

theorem pr_owned_frame (r : BitVec 64) :
    Owned 248 (r - 248#64) = fun m => ∃ b, (frameR r).At b m := by
  funext m; apply propext
  exact ⟨frame_of_owned, fun ⟨_, hb⟩ => owned_of_frame hb⟩

/-- Closing a goal by cancelling it against a hypothesis with an empty remainder. -/
theorem pr_fin {C F : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ C ⋆ F) (e : F = emp) : C m := by
  subst e; rwa [sep_emp] at h

/-- Focus `C` in `m`'s memory (the frame found by `ecancel`). -/
theorem pr_foc {C F : Mem 64 → Prop} {m : Mem 64} {G : Prop} (h : m =⋆ C ⋆ F)
    (k : (m =⋆ C ⋆ F) → G) : G := k h

theorem pr_junk_intro {Y : Mem 64 → Prop} {m : Mem 64} (h : Y m) : (Junk ⋆ Y) m := by
  rw [← emp_sep Y] at h
  exact sep_mono (fun _ _ => trivial) (fun _ h => h) h

theorem pr_cell8 (a : BitVec 64) (v : Int) : cell 8 a (BitVec.ofInt 64 v).toInt = cell 8 a v := by
  unfold cell
  rw [toBytes_toInt (n := 8) (BitVec.ofInt 64 v), ← Int.toBytes_emod 8 v,
    ← Int.toBytes_emod 8 ((BitVec.ofInt 64 v).toNat : Int)]
  congr 3
  simp only [Int.take, BitVec.toNat_ofInt]
  omega

theorem pr_cells8 (a : BitVec 64) (vs : Nat → Int) : ∀ n,
    CellsAt 8 a (words fun i => BitVec.ofInt 64 (vs i)) n = CellsAt 8 a vs n
  | 0 => rfl
  | n + 1 => by
    simp only [CellsAt]
    rw [pr_cells8 a vs n]
    simp only [words, pr_cell8]

/-! ## The memory -/

/-- naugraph.c's three work blocks for the statics `nb`. -/
abbrev pr_WZ (nb : NaugraphF → Int) : Mem 64 → Prop :=
  DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
    (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset))

/-- The memory the prologue leaves alone: the return address, the caller's part of the
reservation, the arrays (`count` with contents `cnt`, `active` with words `aw`), `*code`, and
the contract's frame. -/
def pr_Y (d : Nat) {n : Nat} (M : Nat) (r : BitVec 64) (ra : Int64) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pl pp pnc pcnt pact pcode : BitVec 64) (st : RefineSt n)
    (cnt : Nat → Int) (aw : Nat → BitVec 64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  RetCell ra r ⋆ (Owned (d - 280) (r - BitVec.ofNat 64 d) ⋆ (CellsAt 8 g (words gw) (M * n) ⋆
    (CellsAt 4 pl (arrInt st.lab) n ⋆ (CellsAt 4 pp (arrInt st.ptn) n ⋆
    (cell 4 pnc st.numcells ⋆ (CellsAt 4 pcnt cnt n ⋆ (CellsAt 8 pact (words aw) M ⋆
    (Owned 4 pcode ⋆ R))))))))

/-- **The entry's memory**, cut for the prologue. -/
theorem pr_entry (d : Nat) (hd : 280 ≤ d) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n)
    (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat) (pl pp pnc pcnt pact pcode : BitVec 64)
    (st : RefineSt n) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) (r : BitVec 64)
    (m : Mem 64) (hn : n < 2 ^ 30)
    (h : m =⋆ RetCell ra r ⋆ (Reserve d r ⋆ (StackArgs r pact pcode M n ⋆
      (RefineC.RefineMem ctx g gw M pl pp pnc pcnt pact st dnSz dn ⋆ Owned 4 pcode ⋆ Heap ⋆
        R)))) :
    d < 2 ^ 64 ∧ (∀ v < n, SetRep (fun w => gw (M * v + w)) M ctx.g[v]!) ∧
      ∃ (cnt : Nat → Int) (aw : Nat → BitVec 64) (b : RF → Int) (nb : NaugraphF → Int),
        SetRep aw M st.active ∧ nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧
        m =⋆ (frameR r).At b ⋆ (naugraphR.At nb ⋆ (Owned 32 (r - 280#64) ⋆
          (StackArgs r pact pcode M n ⋆ (Heap ⋆ (pr_WZ nb ⋆
            (Junk ⋆ pr_Y d M r ra g gw pl pp pnc pcnt pact pcode st cnt aw R)))))) := by
  have hlt : d < 2 ^ 64 := pr_owned_lt (bs := Int.toBytes 8 ra.toBitVec.toInt)
    (by rw [← List.length_pos_iff, Int.toBytes_length]; omega) h
  refine ⟨hlt, ?_⟩
  rw [pr_reserve r d hd hlt, reserve280] at h
  unfold RefineC.RefineMem at h
  refine pr_foc (C := NaugraphAt dnSz dn) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨nb, hd1, hd2, h3⟩, h4⟩ := h1
  have h : m =⋆ (naugraphR.At nb ⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset)) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc (C := GraphAt g M gw ctx.g) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨hrows, h3⟩, h4⟩ := h1
  have h : m =⋆ CellsAt 8 g (words gw) (M * n) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine ⟨hrows, ?_⟩
  refine pr_foc (C := SetAt pact M st.active) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨aw, haw, h3⟩, h4⟩ := h1
  have h : m =⋆ CellsAt 8 pact (words aw) M ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc (C := Owned (4 * n) pcnt) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, h3, h4⟩ := h1
  obtain ⟨cnt, h3⟩ := CellsAt.of_owned 4 pcnt n m1 (by omega) h3
  have h : m =⋆ CellsAt 4 pcnt cnt n ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc (C := Owned 248 (r - 248#64)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, h3, h4⟩ := h1
  obtain ⟨b, h3⟩ := frame_of_owned h3
  have h : m =⋆ (frameR r).At b ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  have hj := pr_junk_intro h
  clear h
  refine ⟨cnt, aw, b, nb, haw, hd1, hd2, ?_⟩
  simp only [pr_Y, pr_WZ]
  ecancel


/-! ## The work blocks -/

/-- A `DynBlock`'s pure facts. -/
def pr_DF (k : Nat) (cap p : Int) : Prop :=
  0 ≤ cap ∧ (cap.toNat = 0 ∨ (0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47))

theorem pr_cap_of {k : Nat} {cap p : Int} (hk : 0 < k) (h : pr_DF k cap p) : 0 ≤ cap ∧ cap < 2 ^ 62 := by
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := h
  · exact ⟨h1, by omega⟩
  · refine ⟨h1, ?_⟩
    have : cap.toNat ≤ k * cap.toNat := Nat.le_mul_of_pos_left _ hk
    omega

theorem pr_wz_facts {P : RP} {fr : RF → Int} {nb : NaugraphF → Int} {X : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ pr_PM P fr nb (pr_WZ nb ⋆ X)) :
    pr_DF 4 (nb .bucketSz) (nb .bucket) ∧ pr_DF 4 (nb .workpermSz) (nb .workperm) ∧
      pr_DF 8 (nb .worksetSz) (nb .workset) := by
  simp only [pr_PM, pr_WZ] at h
  refine ⟨?_, ?_, ?_⟩
  · refine pr_foc (C := DynBlock 4 (nb .bucketSz) (nb .bucket)) (by ecancel) fun h1 => ?_
    obtain ⟨m1, m2, -, -, hb, -⟩ := h1
    exact ⟨hb.1, hb.2.1⟩
  · refine pr_foc (C := DynBlock 4 (nb .workpermSz) (nb .workperm)) (by ecancel) fun h1 => ?_
    obtain ⟨m1, m2, -, -, hb, -⟩ := h1
    exact ⟨hb.1, hb.2.1⟩
  · refine pr_foc (C := DynBlock 8 (nb .worksetSz) (nb .workset)) (by ecancel) fun h1 => ?_
    obtain ⟨m1, m2, -, -, hb, -⟩ := h1
    exact ⟨hb.1, hb.2.1⟩

/-- A fresh block of `c` zero cells of `k` bytes at `p`, as a `DynBlock`. -/
theorem pr_dyn_zeros {k c p : Nat} {m : Mem 64} (hp : p + k * c ≤ 2 ^ 47)
    (h : Zeros (k * c) (BitVec.ofNat 64 p) m) : DynBlock k (c : Int) (p : Int) m := by
  refine DynBlock.intro (by omega) (Or.inr ⟨by omega, by simp only [Int.toNat_natCast]; omega⟩) ?_
  rw [Int.toNat_natCast, BitVec.ofInt_natCast]
  exact ⟨_, List.length_replicate .., h⟩

theorem pr_junk_abs {A Y : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (Junk ⋆ Y)) :
    m =⋆ Junk ⋆ Y := by
  rw [← sep_assoc] at h
  exact sep_mono (fun _ _ => trivial) (fun _ h => h) h

/-- `workperm` reallocated: the new block of `n` ints, the old one abandoned. -/
theorem pr_gW {nb : NaugraphF → Int} {n p : Nat} {X : Mem 64 → Prop} {m : Mem 64}
    (hp : p + 4 * n ≤ 2 ^ 47) (h : m =⋆ Zeros (4 * n) (BitVec.ofNat 64 p) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X))) :
    m =⋆ pr_WZ (setF (setF nb .workpermSz n) .workperm p) ⋆ (Junk ⋆ X) := by
  have h1 : m =⋆ DynBlock 4 (n : Int) (p : Int) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X)) :=
    sep_mono (fun _ h => pr_dyn_zeros hp h) (fun _ h => h) h
  have e : DynBlock 4 (n : Int) (p : Int) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X)) =
      DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ (Junk ⋆ (DynBlock 4 (n : Int) (p : Int) ⋆
        (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆
          X)))) := by
    simp only [pr_WZ]; ac_rfl
  rw [e] at h1
  have h3 := pr_junk_abs h1
  have e2 : pr_WZ (setF (setF nb .workpermSz n) .workperm p) ⋆ (Junk ⋆ X) =
      Junk ⋆ (DynBlock 4 (n : Int) (p : Int) ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
        (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X))) := by
    simp only [pr_WZ, setF, reduceCtorEq, ↓reduceIte]; ac_rfl
  rw [e2]; exact h3

/-- `workset` reallocated. -/
theorem pr_gS {nb : NaugraphF → Int} {M p : Nat} {X : Mem 64 → Prop} {m : Mem 64}
    (hp : p + 8 * M ≤ 2 ^ 47) (h : m =⋆ Zeros (8 * M) (BitVec.ofNat 64 p) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X))) :
    m =⋆ pr_WZ (setF (setF nb .worksetSz M) .workset p) ⋆ (Junk ⋆ X) := by
  have h1 : m =⋆ DynBlock 8 (M : Int) (p : Int) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X)) :=
    sep_mono (fun _ h => pr_dyn_zeros hp h) (fun _ h => h) h
  have e : DynBlock 8 (M : Int) (p : Int) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X)) =
      DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ (Junk ⋆ (DynBlock 8 (M : Int) (p : Int) ⋆
        (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
          X)))) := by
    simp only [pr_WZ]; ac_rfl
  rw [e] at h1
  have h3 := pr_junk_abs h1
  have e2 : pr_WZ (setF (setF nb .worksetSz M) .workset p) ⋆ (Junk ⋆ X) =
      Junk ⋆ (DynBlock 8 (M : Int) (p : Int) ⋆ (DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
        (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ X))) := by
    simp only [pr_WZ, setF, reduceCtorEq, ↓reduceIte]; ac_rfl
  rw [e2]; exact h3

/-- `bucket` reallocated. -/
theorem pr_gB {nb : NaugraphF → Int} {n p : Nat} {X : Mem 64 → Prop} {m : Mem 64}
    (hp : p + 4 * (n + 2) ≤ 2 ^ 47)
    (h : m =⋆ Zeros (4 * (n + 2)) (BitVec.ofNat 64 p) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X))) :
    m =⋆ pr_WZ (setF (setF nb .bucketSz ((n : Int) + 2)) .bucket p) ⋆ (Junk ⋆ X) := by
  have h1 : m =⋆ DynBlock 4 ((n : Int) + 2) (p : Int) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X)) := by
    have h0 : m =⋆ DynBlock 4 ((n + 2 : Nat) : Int) (p : Int) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X)) :=
      sep_mono (fun _ h => pr_dyn_zeros hp h) (fun _ h => h) h
    rw [show ((n + 2 : Nat) : Int) = (n : Int) + 2 by omega] at h0
    exact h0
  have e : DynBlock 4 ((n : Int) + 2) (p : Int) ⋆ (pr_WZ nb ⋆ (Junk ⋆ X)) =
      DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ (Junk ⋆ (DynBlock 4 ((n : Int) + 2) (p : Int) ⋆
        (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆
          X)))) := by
    simp only [pr_WZ]; ac_rfl
  rw [e] at h1
  have h3 := pr_junk_abs h1
  have e2 : pr_WZ (setF (setF nb .bucketSz ((n : Int) + 2)) .bucket p) ⋆ (Junk ⋆ X) =
      Junk ⋆ (DynBlock 4 ((n : Int) + 2) (p : Int) ⋆ (DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆
        (DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ X))) := by
    simp only [pr_WZ, setF, reduceCtorEq, ↓reduceIte]; ac_rfl
  rw [e2]; exact h3

/-- A block of at least `need` cells: the first `need` cells and the rest owned. -/
theorem pr_dyn_split {k need : Nat} {cap p : Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ DynBlock k cap p ⋆ F) (_hk : 0 < k) (hn0 : 0 < need) (hc : (need : Int) ≤ cap) :
    ∃ vs, m =⋆ CellsAt k (BitVec.ofInt 64 p) vs need ⋆
      (Owned (k * (cap.toNat - need)) (cellAddr k (BitVec.ofInt 64 p) need) ⋆ F) := by
  obtain ⟨m1, m2, hu, hd, hb, h2⟩ := h
  have hbd := hb.bound (by omega)
  have ho := hb.owned
  rw [show k * cap.toNat = k * need + k * (cap.toNat - need) by
    rw [← Nat.mul_add]; congr 1; omega, Owned.split _ _ _ (by
      rw [← Nat.mul_add]
      have : k * (need + (cap.toNat - need)) = k * cap.toNat := by congr 1; omega
      omega)] at ho
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := ho
  obtain ⟨vs, h3⟩ := CellsAt.of_owned k _ need m3 (by
    have : k * need ≤ k * cap.toNat := Nat.mul_le_mul_left _ (by omega)
    omega) h3
  refine ⟨vs, ?_⟩
  have h5 : m =⋆ (CellsAt k (BitVec.ofInt 64 p) vs need ⋆
      Owned (k * (cap.toNat - need)) (cellAddr k (BitVec.ofInt 64 p) need)) ⋆ F :=
    ⟨m1, m2, hu, hd, ⟨m3, m4, hu', hd', h3, h4⟩, h2⟩
  rw [sep_assoc] at h5
  exact h5

/-- The first `need` cells and the rest, back to the block. -/
theorem pr_dyn_join {k need : Nat} {cap p : Int} {vs : Nat → Int} {m : Mem 64}
    (_hk : 0 < k) (hc : (need : Int) ≤ cap) (h0 : 0 ≤ p) (hb : p + k * cap.toNat ≤ 2 ^ 47)
    (h : (CellsAt k (BitVec.ofInt 64 p) vs need ⋆
      Owned (k * (cap.toNat - need)) (cellAddr k (BitVec.ofInt 64 p) need)) m) :
    DynBlock k cap p m := by
  have hle : k * need ≤ k * cap.toNat := Nat.mul_le_mul_left _ (by omega)
  refine DynBlock.intro (by omega) (Or.inr ⟨h0, hb⟩) ?_
  rw [show k * cap.toNat = k * need + k * (cap.toNat - need) by
    rw [← Nat.mul_add]; congr 1; omega, Owned.split _ _ _ (by
      rw [← Nat.mul_add]
      have : k * (need + (cap.toNat - need)) = k * cap.toNat := by congr 1; omega
      omega)]
  exact sep_mono (fun m' h => CellsAt.owned k _ vs need m' (by omega) h) (fun _ h => h) h

/-! ## The body's memory -/

/-- The rest of memory in the body: the heap, the unused tails of the three work blocks, the
abandoned blocks, the caller's part of the reservation and the contract's frame. -/
def pr_Other (d n M : Nat) (r : BitVec 64) (nb : NaugraphF → Int) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Heap ⋆ (Owned (4 * ((nb .workpermSz).toNat - n)) (cellAddr 4 (BitVec.ofInt 64 (nb .workperm)) n) ⋆
    (Owned (8 * ((nb .worksetSz).toNat - M)) (cellAddr 8 (BitVec.ofInt 64 (nb .workset)) M) ⋆
    (Owned (4 * ((nb .bucketSz).toNat - (n + 2)))
      (cellAddr 4 (BitVec.ofInt 64 (nb .bucket)) (n + 2)) ⋆
    (Junk ⋆ (Owned (d - 280) (r - BitVec.ofNat 64 d) ⋆ R)))))

/-- The body's parameters chosen at `L407df6`. -/
abbrev pr_P (d n M level : Nat) (t : MachineData) (ra : Int64) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pl pp pnc pcnt pact pcode : BitVec 64) (nb : NaugraphF → Int)
    (R : Mem 64 → Prop) : RP :=
  mkP n M level t ra g gw pl pp pnc pcnt pact pcode (BitVec.ofInt 64 (nb .workperm))
    (BitVec.ofInt 64 (nb .workset)) (BitVec.ofInt 64 (nb .bucket)) nb
    (pr_Other d n M t.regs.rsp.toBitVec nb R)

/-- **The memory at `L407df6`** is the body's. -/
theorem pr_body (d n M level : Nat) (t : MachineData) (ra : Int64) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pl pp pnc pcnt pact pcode : BitVec 64) (st : RefineSt n)
    (cnt : Nat → Int) (aw : Nat → BitVec 64) (R : Mem 64 → Prop) (fr : RF → Int)
    (nb : NaugraphF → Int) (m : Mem 64) (hn0 : 0 < n) (hM0 : 0 < M)
    (hW : (n : Int) ≤ nb .workpermSz) (hS : (M : Int) ≤ nb .worksetSz)
    (hB : (n : Int) + 2 ≤ nb .bucketSz)
    (h : m =⋆ (frameR t.regs.rsp.toBitVec).At fr ⋆ (naugraphR.At nb ⋆
      (Owned 32 (t.regs.rsp.toBitVec - 280#64) ⋆ (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
      (Heap ⋆ (pr_WZ nb ⋆ (Junk ⋆
        pr_Y d M t.regs.rsp.toBitVec ra g gw pl pp pnc pcnt pact pcode st cnt aw R))))))) :
    ∃ (vs vw vb : Nat → Int),
      m =⋆ Body (pr_P d n M level t ra g gw pl pp pnc pcnt pact pcode nb R)
        ⟨fr, arrInt st.lab, arrInt st.ptn, st.numcells, cnt, aw,
          fun i => BitVec.ofInt 64 (vs i), vw, vb⟩ := by
  simp only [pr_WZ] at h
  refine pr_foc (C := DynBlock 4 (nb .workpermSz) (nb .workperm)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨vw, h⟩ := pr_dyn_split h1 (by decide) hn0 hW
  clear h1
  refine pr_foc (C := DynBlock 4 (nb .bucketSz) (nb .bucket)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨vb, h⟩ := pr_dyn_split (need := n + 2) h1 (by decide) (by omega) (by omega)
  clear h1
  refine pr_foc (C := DynBlock 8 (nb .worksetSz) (nb .workset)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨vs, h⟩ := pr_dyn_split h1 (by decide) hM0 hS
  clear h1
  refine ⟨vs, vw, vb, ?_⟩
  simp only [Body, items, sepList, mkP, sep_emp, pr_Other, pr_Y, pr_cells8] at h ⊢
  ecancel

/-- **`CloseOk`** for the body's parameters `pr_P`. -/
theorem pr_close (d : Nat) (hd : 280 ≤ d) (hlt : d < 2 ^ 64) {n : Nat}
    (ctx : Hex.GraphIso.Nauty.Ctx n) (M level : Nat) (t : MachineData) (ra : Int64)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pl pp pnc pcnt pact pcode : BitVec 64)
    (dnSz dn : Int) (R : Mem 64 → Prop) (nb : NaugraphF → Int)
    (hrows : ∀ v < n, SetRep (fun w => gw (M * v + w)) M ctx.g[v]!)
    (hd1 : nb .dnworkSz = dnSz) (hd2 : nb .dnwork = dn) (hn0 : 0 < n) (hM0 : 0 < M)
    (hW : (n : Int) ≤ nb .workpermSz) (hS : (M : Int) ≤ nb .worksetSz)
    (hB : (n : Int) + 2 ≤ nb .bucketSz)
    (fW : pr_DF 4 (nb .workpermSz) (nb .workperm)) (fS : pr_DF 8 (nb .worksetSz) (nb .workset))
    (fB : pr_DF 4 (nb .bucketSz) (nb .bucket)) :
    CloseOk d ctx (pr_P d n M level t ra g gw pl pp pnc pcnt pact pcode nb R) dnSz dn R := by
  intro st V code m hlab hptn hnc hact _ _ h
  obtain ⟨-, fW | fW⟩ := fW
  · omega
  obtain ⟨-, fS | fS⟩ := fS
  · omega
  obtain ⟨-, fB | fB⟩ := fB
  · omega
  simp only [Data, items, List.drop, sepList, mkP, sep_emp, pr_Other] at h
  rw [CellsAt.congr (ws := arrInt st.lab) fun i hi => hlab i hi,
    CellsAt.congr (ws := arrInt st.ptn) fun i hi => hptn i hi, hnc] at h
  refine pr_foc (C := CellsAt 4 pcnt V.cnt n) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ Owned (4 * n) pcnt ⋆ _ :=
    sep_mono (fun m' h => CellsAt.owned 4 pcnt V.cnt n m' (by omega) h) (fun _ h => h) h1
  clear h1
  refine pr_foc (C := CellsAt 8 pact (words V.aw) M) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ SetAt pact M st.active ⋆ _ :=
    sep_mono (fun _ h => ⟨V.aw, hact, h⟩) (fun _ h => h) h1
  clear h1
  refine pr_foc (C := CellsAt 8 g (words gw) (M * n)) (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ GraphAt g M gw ctx.g ⋆ _ := sep_mono (fun _ h => ⟨hrows, h⟩) (fun _ h => h) h1
  clear h1
  refine pr_foc (C := CellsAt 4 (BitVec.ofInt 64 (nb .workperm)) V.wp n ⋆
    Owned (4 * ((nb .workpermSz).toNat - n)) (cellAddr 4 (BitVec.ofInt 64 (nb .workperm)) n))
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ _ :=
    sep_mono (fun _ h => pr_dyn_join (by decide) hW fW.1 fW.2 h) (fun _ h => h) h1
  clear h1
  refine pr_foc (C := CellsAt 8 (BitVec.ofInt 64 (nb .workset)) (words V.ws) M ⋆
    Owned (8 * ((nb .worksetSz).toNat - M)) (cellAddr 8 (BitVec.ofInt 64 (nb .workset)) M))
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ DynBlock 8 (nb .worksetSz) (nb .workset) ⋆ _ :=
    sep_mono (fun _ h => pr_dyn_join (by decide) hS fS.1 fS.2 h) (fun _ h => h) h1
  clear h1
  refine pr_foc (C := CellsAt 4 (BitVec.ofInt 64 (nb .bucket)) V.bk (n + 2) ⋆
    Owned (4 * ((nb .bucketSz).toNat - (n + 2))) (cellAddr 4 (BitVec.ofInt 64 (nb .bucket)) (n + 2)))
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆ _ :=
    sep_mono (fun _ h => pr_dyn_join (need := n + 2) (by decide) (by omega) fB.1 fB.2 h)
      (fun _ h => h) h1
  clear h1
  refine pr_foc (C := naugraphR.At nb ⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
    DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset))
    (by ecancel) fun h1 => ?_
  clear h
  have h : m =⋆ NaugraphAt dnSz dn ⋆ _ := sep_mono (fun _ h => ⟨nb, hd1, hd2, h⟩) (fun _ h => h) h1
  clear h1
  simp only [RefineC.RefineMem, mkP]
  rw [pr_reserve _ d hd hlt]
  simp only [sep_emp, sep_assoc] at h ⊢
  refine pr_fin (F := ?F) ?hh ?he
  case hh => ecancel
  case he => rfl

end Track4.Fn.RefineP
