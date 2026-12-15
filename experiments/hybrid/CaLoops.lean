import CaState

/-!
# The loops of `cheapautom`

`loop_in`: the inner loop `.L15` from the start `j` of a nontrivial cell runs to its end `e`
(the first entry after `j` at most `level`, which exists because the last cell is closed).
`cell`: from `.L10` at the start `t` of a nontrivial cell, the routine closes the cell
(`blk_end`, `blk_4`), returns `0` on the early exit, and otherwise returns `1` at `n` or goes
on with the scan at `e + 1` (`blk_ok`). `loop_main`: from `.L14` (and from the tail `.L9`) at
a cell boundary `i`, by strong induction on `n - i`, the routine returns the model's verdict
`val`.
-/

namespace NautyVerified.Hybrid.CaAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.CheapautomLeaf

set_option linter.deprecated false
set_option maxHeartbeats 1000000

variable [Kraken.WellFormedLayout ca]

/-- The scan's registers after a block that wrote only `rdx`. -/
theorem Sg.of_rdx {E : Ctx} {i ex nnt : Nat} {d d' : MachineData} (hs : Sg E i ex nnt d) {x : UInt64}
    (hr : d'.regs = { d.regs with rdx := x }) (hz : d'.zmms = d.zmms) (hm : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) : Sg E i ex nnt d' :=
  ⟨hs.fx.of_regs (a := d.regs.rax) (c := d.regs.rcx) (e := d.regs.r8) (f := d.regs.r9) hr hz hm hdf,
    by rw [hr]; exact hs.rax, by rw [hr]; exact hs.rcx, by rw [hr]; exact hs.r8, by rw [hr]; exact hs.r9⟩

/-- The scan's registers with `rax` moved to `i'` (and `rdx` written). -/
theorem Sg.of_rax {E : Ctx} {i i' ex nnt : Nat} {d d' : MachineData} (hs : Sg E i ex nnt d) {x : UInt64}
    (hr : d'.regs = { d.regs with rax := .ofBitVec (BitVec.ofNat 64 i'), rdx := x }) (hz : d'.zmms = d.zmms)
    (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Sg E i' ex nnt d' :=
  ⟨hs.fx.of_regs (c := d.regs.rcx) (e := d.regs.r8) (f := d.regs.r9) hr hz hm hdf,
    by rw [hr], by rw [hr]; exact hs.rcx, by rw [hr]; exact hs.r8, by rw [hr]; exact hs.r9⟩

section
variable {E : Ctx} (h : E.Ok) (hdg : E.P.digraph = 0)
include h hdg

/-- An entry `ptn[j] > level` is not the last. -/
theorem Ctx.Ok.lt_of_gt {j : Nat} (hj : j < E.P.n) (hgt : E.P.level < E.P.ptn j) : j + 1 < E.P.n := by
  have := h.dom.last hdg (by omega)
  rcases Nat.lt_or_ge (j + 1) E.P.n with h1 | h1
  · exact h1
  · rw [show E.P.n - 1 = j by omega] at this; omega

/-- The comparison `ptn[k] > level` of the blocks is the model's. -/
theorem Ctx.Ok.gt_iff {k : Nat} (hk : k < E.P.n) :
    (BitVec.ofInt 32 E.P.level).toInt < (BitVec.ofInt 32 (E.P.ptn k)).toInt ↔ E.P.level < E.P.ptn k := by
  rw [h.lv_toInt, h.ptn_toInt k hk]

/-- The inner loop at `.L15`, `j` the last index known in the cell. -/
theorem loop_in {Q : MachineState → Prop} :
    ∀ k j (d : MachineData), E.P.n - j = k → j < E.P.n → E.P.level < E.P.ptn j → Fx E d →
      d.regs.rax.toBitVec = BitVec.ofNat 64 j →
      (∀ e (d' : MachineData), j < e → e < E.P.n → ¬ E.P.level < E.P.ptn e →
        (∀ t, j ≤ t → t < e → E.P.level < E.P.ptn t) → Fx E d' →
        d'.regs = { d.regs with rax := .ofBitVec (BitVec.ofNat 64 e) } → At 46 d' Q) →
      At 42 d Q := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro j d hk hj hgt hf hrax hQ
  have hj1 := h.lt_of_gt hdg hj hgt
  have hn := h.n_lt
  refine At.seq (blk_in d E.A _ _ j (by omega) hf.rdi hrax hf.rsi (h.load' hf (j + 1) hj1)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hf1 : Fx E d1 := hf.of_regs (c := d.regs.rcx) (x := d.regs.rdx) (e := d.regs.r8) (f := d.regs.r9)
    hr1 hz1 hm1 hdf1
  by_cases hc : (BitVec.ofInt 32 E.P.level).toInt < (BitVec.ofInt 32 (E.P.ptn (j + 1))).toInt
  · rw [if_pos hc]
    have hgt1 := (h.gt_iff hdg hj1).1 hc
    refine ih (E.P.n - (j + 1)) (by omega) (j + 1) d1 rfl hj1 hgt1 hf1 (by rw [hr1]) ?_
    intro e d' he1 he2 he3 he4 hf' hr'
    refine hQ e d' (by omega) he2 he3 (fun t ht1 ht2 => ?_) hf' (by rw [hr', hr1])
    rcases Nat.eq_or_lt_of_le ht1 with rfl | hlt
    · exact hgt
    · exact he4 t (by omega) ht2
  · rw [if_neg hc]
    have hle := fun hh => hc ((h.gt_iff hdg hj1).2 hh)
    refine hQ (j + 1) d1 (by omega) hj1 hle (fun t ht1 ht2 => ?_) hf1 hr1
    rw [show t = j by omega]; exact hgt

/-- The returns: `rax = r` and the fixed registers. -/
theorem ret_of {d : MachineData} (hf : Fx E d) {r : Int} {u : MachineState}
    (hu : u.pc = E.ra ∧ u.data.regs = { d.regs with rax := .ofBitVec (BitVec.ofInt 64 r), rsp := d.regs.rsp + 8 } ∧
      u.data.dmem = d.dmem ∧ u.data.df = d.df) : Fin E r u := by
  obtain ⟨hpc, hr, hm, hdf⟩ := hu
  exact Fin.of_ret hf hpc (by rw [hr]) (by rw [hr]) hm hdf

/-- From `.L10` at the start `t` of a nontrivial cell, given the scan from every later
boundary. -/
theorem cell {t ex nnt : Nat} {d : MachineData} (ht : t < E.P.n) (hgt : E.P.level < E.P.ptn t)
    (hnn : nnt ≤ ex) (hex : ex + nnt ≤ t) (hs : Sg E t ex nnt d)
    (ih : ∀ i' ex' nnt' (d' : MachineData), t < i' → i' < E.P.n → nnt' ≤ ex' → ex' + nnt' ≤ i' →
      Sg E i' ex' nnt' d' → At 9 d' (Fin E (val E.P i' ex' nnt'))) :
    At 40 d (Fin E (val E.P t ex nnt)) := by
  have hn := h.n_lt
  refine At.seq (blk_nt d) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hf1 : Fx E d1 := hs.fx.of_regs (a := d.regs.rax) (c := d.regs.rcx) (e := d.regs.r8) (f := d.regs.r9)
    hr1 hz1 hm1 hdf1
  have hrdx1 : d1.regs.rdx.toBitVec = BitVec.ofNat 64 t := by rw [hr1]; exact hs.rax
  refine loop_in h hdg (E.P.n - t) t d1 rfl ht hgt hf1 (by rw [hr1]; exact hs.rax) ?_
  intro e d2 he1 he2 he3 he4 hf2 hr2
  -- the model up to the cell's end
  have hval : val E.P t ex nnt =
      if nnt + 2 < ex + (e - t) ∧ 4 < ex + (e - t) then 0
      else val E.P (e + 1) (ex + (e - t)) (nnt + 1) := by
    unfold val
    rw [scan_start E.P E.P.n ex nnt t ht hgt,
      walk E.P E.P.n t e ex nnt he2 (e - (t + 1)) (t + 1) (by omega) (by omega)
        (fun i hi1 hi2 => he4 i (by omega) hi2),
      scan_end E.P E.P.n ex nnt t e he2 he1 he3]
    split <;> simp
  rw [hval]
  refine At.seq (blk_end d2 e t ex nnt (by omega) (by omega) (by omega) (by omega)
    (by rw [hr2]) (by rw [hr2, hr1]; exact hs.rax) (by rw [hr2, hr1]; exact hs.r8)
    (by rw [hr2, hr1]; exact hs.r9)) ?_
  intro d3 hr3 hz3 hm3 hdf3
  have hf3 : Fx E d3 := hf2.of_regs (a := d2.regs.rax) (c := d2.regs.rcx) hr3 hz3 hm3 hdf3
  have hr8 : d3.regs.r8.toBitVec = BitVec.ofNat 64 (ex + (e - t)) := by rw [hr3]
  -- the continuation at `.L16`
  have hok : ∀ d4 : MachineData, Fx E d4 → d4.regs.rax.toBitVec = BitVec.ofNat 64 e →
      d4.regs.rcx.toBitVec = BitVec.ofNat 64 E.P.n → d4.regs.r8.toBitVec = BitVec.ofNat 64 (ex + (e - t)) →
      d4.regs.r9.toBitVec = BitVec.ofNat 64 (nnt + 1) →
      At 55 d4 (Fin E (val E.P (e + 1) (ex + (e - t)) (nnt + 1))) := by
    intro d4 hf4 hrax4 hrcx4 hr84 hr94
    refine At.seq (blk_ok d4 e E.P.n (by omega) (by omega) hrax4 hrcx4) ?_
    intro d5 hr5 hz5 hm5 hdf5
    have hf5 : Fx E d5 := hf4.of_regs (c := d4.regs.rcx) (x := d4.regs.rdx) (e := d4.regs.r8)
      (f := d4.regs.r9) hr5 hz5 hm5 hdf5
    by_cases hend : e + 1 = E.P.n
    · rw [if_pos hend]
      have : val E.P (e + 1) (ex + (e - t)) (nnt + 1) = 1 := by
        unfold val; rw [hend, Nat.sub_self]; rfl
      rw [this]
      unfold At
      exact eventually_weaken _ _ _ _ (fun u hu => ret_of h hdg hf5 hu) (blk_ret1c d5 E.ra (h.ret' hf5))
    · rw [if_neg hend]
      exact ih (e + 1) (ex + (e - t)) (nnt + 1) d5 (by omega) (by omega) (by omega) (by omega)
        ⟨hf5, by rw [hr5], by rw [hr5]; exact hrcx4, by rw [hr5]; exact hr84, by rw [hr5]; exact hr94⟩
  have hc4 : d3.regs.rcx.toBitVec = BitVec.ofNat 64 E.P.n := by rw [hr3, hr2, hr1]; exact hs.rcx
  have hax3 : d3.regs.rax.toBitVec = BitVec.ofNat 64 e := by rw [hr3, hr2]
  have hr93 : d3.regs.r9.toBitVec = BitVec.ofNat 64 (nnt + 1) := by rw [hr3]
  by_cases h1 : ex + (e - t) - (nnt + 1) ≤ 1
  · rw [if_pos h1, if_neg (by omega)]
    exact hok d3 hf3 hax3 hc4 hr8 hr93
  · rw [if_neg h1]
    refine At.seq (blk_4 d3 (ex + (e - t)) (by omega) hr8) ?_
    intro d4 hr4 hz4 hm4 hdf4
    have hf4 : Fx E d4 := hf3.of_regs (a := d3.regs.rax) (c := d3.regs.rcx) (x := d3.regs.rdx)
      (e := d3.regs.r8) (f := d3.regs.r9) hr4 hz4 hm4 hdf4
    by_cases h4 : 4 < ex + (e - t)
    · rw [if_pos h4, if_pos ⟨by omega, h4⟩]
      unfold At
      exact eventually_weaken _ _ _ _ (fun u hu => ret_of h hdg hf4 hu) (blk_ret0 d4 E.ra (h.ret' hf4))
    · rw [if_neg h4, if_neg (by omega)]
      exact hok d4 hf4 (by rw [hr4]; exact hax3) (by rw [hr4]; exact hc4) (by rw [hr4]; exact hr8)
        (by rw [hr4]; exact hr93)

/-- The verdict across singletons. -/
theorem val_sing {i t ex nnt : Nat} (ht : t ≤ E.P.n) (hit : i ≤ t)
    (hle : ∀ j, i ≤ j → j < t → ¬ E.P.level < E.P.ptn j) : val E.P i ex nnt = val E.P t ex nnt := by
  unfold val
  rw [scan_sing E.P E.P.n ex nnt t ht (t - i) i (by omega) hle]

theorem val_n {ex nnt : Nat} : val E.P E.P.n ex nnt = 1 := by
  unfold val; rw [Nat.sub_self]; rfl

/-- **The scan.** From `.L14` and from `.L9` at a cell boundary `i < n`, the routine returns the
model's verdict. -/
theorem loop_main : ∀ k i ex nnt (d : MachineData), E.P.n - i = k → i < E.P.n → nnt ≤ ex → ex + nnt ≤ i →
    Sg E i ex nnt d → At 9 d (Fin E (val E.P i ex nnt)) ∧ At 26 d (Fin E (val E.P i ex nnt)) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro i ex nnt d hk hi hnn hex hs
  have hn := h.n_lt
  have IH9 : ∀ i' ex' nnt' (d' : MachineData), i < i' → i' < E.P.n → nnt' ≤ ex' → ex' + nnt' ≤ i' →
      Sg E i' ex' nnt' d' → At 9 d' (Fin E (val E.P i' ex' nnt')) :=
    fun i' ex' nnt' d' h1 h2 h3 h4 h5 => (ih (E.P.n - i') (by omega) i' ex' nnt' d' rfl h2 h3 h4 h5).1
  -- a nontrivial cell at `t = i + K`, the entries before it singletons
  have NT : ∀ t (d' : MachineData), i ≤ t → t < E.P.n → E.P.level < E.P.ptn t →
      (∀ j, i ≤ j → j < t → ¬ E.P.level < E.P.ptn j) → Sg E t ex nnt d' →
      At 40 d' (Fin E (val E.P i ex nnt)) := by
    intro t d' h1 h2 h3 h4 h5
    rw [val_sing h hdg (by omega) h1 h4]
    exact cell h hdg h2 h3 hnn (by omega) h5 fun i' ex' nnt' d'' g1 g2 g3 g4 g5 =>
      IH9 i' ex' nnt' d'' (by omega) g2 g3 g4 g5
  -- the tail `.L9`
  have T : ∀ d' : MachineData, Sg E i ex nnt d' → At 26 d' (Fin E (val E.P i ex nnt)) := by
    intro d' hs'
    refine At.seq (blk_tail d' E.A _ _ i (by omega) hs'.fx.rdi hs'.rax hs'.fx.rsi (h.load' hs'.fx i hi)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have hs1 : Sg E i ex nnt d1 := hs'.of_rdx (x := d'.regs.rdx) hr1 hz1 hm1 hdf1
    by_cases hc : (BitVec.ofInt 32 E.P.level).toInt < (BitVec.ofInt 32 (E.P.ptn i)).toInt
    · rw [if_pos hc]
      exact NT i d1 (Nat.le_refl _) hi ((h.gt_iff hdg hi).1 hc) (fun j h1 h2 => absurd h2 (by omega)) hs1
    · rw [if_neg hc]
      have hle : ¬ E.P.level < E.P.ptn i := fun hh => hc ((h.gt_iff hdg hi).2 hh)
      rw [val_sing h hdg (t := i + 1) (by omega) (by omega) (fun j h1 h2 => by rw [show j = i by omega]; exact hle)]
      refine At.seq (blk_tnext d1 i E.P.n (by omega) (by omega) hs1.rax hs1.rcx) ?_
      intro d2 hr2 hz2 hm2 hdf2
      have hs2 : Sg E (i + 1) ex nnt d2 := hs1.of_rax (x := d1.regs.rdx) (by rw [hr2]) hz2 hm2 hdf2
      by_cases hend : i + 1 = E.P.n
      · rw [if_pos hend, hend, val_n h hdg]
        unfold At
        exact eventually_weaken _ _ _ _ (fun u hu => ret_of h hdg hs2.fx hu) (blk_ret1b d2 E.ra (h.ret' hs2.fx))
      · rw [if_neg hend]
        exact (ih (E.P.n - (i + 1)) (by omega) (i + 1) ex nnt d2 rfl (by omega) hnn (by omega) hs2).2
  refine ⟨?_, T d hs⟩
  -- `.L14`
  refine At.seq (blk_sing d i E.P.n (by omega) (by omega) hs.rax hs.rcx) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hs1 : Sg E i ex nnt d1 := hs.of_rdx hr1 hz1 hm1 hdf1
  have hrdx1 : d1.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 4) := by rw [hr1]
  by_cases h4 : E.P.n < i + 4
  · rw [if_pos h4]; exact T d1 hs1
  rw [if_neg h4]
  have hf := hs1.fx
  -- `ptn[i]`
  refine At.seq (blk_c0 d1 E.A _ _ i (by omega) hf.rdi hs1.rax hf.rsi
    (by rw [Nat.add_zero]; exact h.load' hf i hi)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have hs2 : Sg E i ex nnt d2 := hs1.of_rdx (x := d1.regs.rdx) (by rw [hr2]) hz2 hm2 hdf2
  by_cases c0 : (BitVec.ofInt 32 E.P.level).toInt < (BitVec.ofInt 32 (E.P.ptn i)).toInt
  · rw [if_pos c0]
    exact NT i d2 (Nat.le_refl _) hi ((h.gt_iff hdg hi).1 c0) (fun j h1 h2 => absurd h2 (by omega)) hs2
  rw [if_neg c0]
  have l0 : ¬ E.P.level < E.P.ptn i := fun hh => c0 ((h.gt_iff hdg hi).2 hh)
  -- `ptn[i + 1]`
  refine At.seq (blk_c1 d2 E.A _ _ i (by omega) hs2.fx.rdi hs2.rax hs2.fx.rsi
    (h.load' hs2.fx (i + 1) (by omega))) ?_
  intro d3 hr3 hz3 hm3 hdf3
  have hs3 : Sg E i ex nnt d3 := hs2.of_rdx (x := d2.regs.rdx) (by rw [hr3]) hz3 hm3 hdf3
  by_cases c1 : (BitVec.ofInt 32 E.P.level).toInt < (BitVec.ofInt 32 (E.P.ptn (i + 1))).toInt
  · rw [if_pos c1]
    refine At.seq (blk_inc38 d3 i hs3.rax) ?_
    intro d4 hr4 hz4 hm4 hdf4
    exact NT (i + 1) d4 (by omega) (by omega) ((h.gt_iff hdg (by omega)).1 c1)
      (fun j h1 h2 => by rw [show j = i by omega]; exact l0)
      (hs3.of_rax (x := d3.regs.rdx) (by rw [hr4]) hz4 hm4 hdf4)
  rw [if_neg c1]
  have l1 : ¬ E.P.level < E.P.ptn (i + 1) := fun hh => c1 ((h.gt_iff hdg (by omega)).2 hh)
  -- `ptn[i + 2]`
  refine At.seq (blk_c2 d3 E.A _ _ i (by omega) hs3.fx.rdi hs3.rax hs3.fx.rsi
    (h.load' hs3.fx (i + 2) (by omega))) ?_
  intro d4 hr4 hz4 hm4 hdf4
  have hs4 : Sg E i ex nnt d4 := hs3.of_rdx (x := d3.regs.rdx) (by rw [hr4]) hz4 hm4 hdf4
  by_cases c2 : (BitVec.ofInt 32 E.P.level).toInt < (BitVec.ofInt 32 (E.P.ptn (i + 2))).toInt
  · rw [if_pos c2]
    refine At.seq (blk_inc36 d4 i hs4.rax) ?_
    intro d5 hr5 hz5 hm5 hdf5
    have hs5 : Sg E (i + 1) ex nnt d5 := hs4.of_rax (x := d4.regs.rdx) (by rw [hr5]) hz5 hm5 hdf5
    refine At.seq (blk_inc38 d5 (i + 1) hs5.rax) ?_
    intro d6 hr6 hz6 hm6 hdf6
    exact NT (i + 2) d6 (by omega) (by omega) ((h.gt_iff hdg (by omega)).1 c2)
      (fun j h1 h2 => by
        rcases (show j = i ∨ j = i + 1 by omega) with rfl | rfl
        · exact l0
        · exact l1)
      (hs5.of_rax (x := d5.regs.rdx) (by rw [hr6]) hz6 hm6 hdf6)
  rw [if_neg c2]
  have l2 : ¬ E.P.level < E.P.ptn (i + 2) := fun hh => c2 ((h.gt_iff hdg (by omega)).2 hh)
  -- `ptn[i + 3]`
  refine At.seq (blk_c3 d4 E.A _ _ i (by omega) hs4.fx.rdi hs4.rax hs4.fx.rsi
    (h.load' hs4.fx (i + 3) (by omega))) ?_
  intro d5 hr5 hz5 hm5 hdf5
  have hs5 : Sg E i ex nnt d5 := hs4.of_rdx (x := d4.regs.rdx) (by rw [hr5]) hz5 hm5 hdf5
  by_cases c3 : (BitVec.ofInt 32 E.P.level).toInt < (BitVec.ofInt 32 (E.P.ptn (i + 3))).toInt
  · rw [if_pos c3]
    refine At.seq (blk_inc34 d5 i hs5.rax) ?_
    intro d6 hr6 hz6 hm6 hdf6
    have hs6 : Sg E (i + 1) ex nnt d6 := hs5.of_rax (x := d5.regs.rdx) (by rw [hr6]) hz6 hm6 hdf6
    refine At.seq (blk_inc36 d6 (i + 1) hs6.rax) ?_
    intro d7 hr7 hz7 hm7 hdf7
    have hs7 : Sg E (i + 1 + 1) ex nnt d7 := hs6.of_rax (x := d6.regs.rdx) (by rw [hr7]) hz7 hm7 hdf7
    refine At.seq (blk_inc38 d7 (i + 1 + 1) hs7.rax) ?_
    intro d8 hr8 hz8 hm8 hdf8
    exact NT (i + 3) d8 (by omega) (by omega) ((h.gt_iff hdg (by omega)).1 c3)
      (fun j h1 h2 => by
        rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 by omega) with rfl | rfl | rfl
        · exact l0
        · exact l1
        · exact l2)
      (hs7.of_rax (x := d7.regs.rdx) (by rw [hr8]) hz8 hm8 hdf8)
  rw [if_neg c3]
  have l3 : ¬ E.P.level < E.P.ptn (i + 3) := fun hh => c3 ((h.gt_iff hdg (by omega)).2 hh)
  rw [val_sing h hdg (t := i + 4) (by omega) (by omega) (fun j h1 h2 => by
    rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl
    · exact l0
    · exact l1
    · exact l2
    · exact l3)]
  -- `i += 4`
  refine At.seq (blk_adv d5 i E.P.n (by omega) (by omega) (by rw [hr5, hr4, hr3, hr2]; exact hrdx1) hs5.rcx) ?_
  intro d6 hr6 hz6 hm6 hdf6
  have hs6 : Sg E (i + 4) ex nnt d6 := hs5.of_rax (x := d5.regs.rdx) (by rw [hr6]) hz6 hm6 hdf6
  by_cases hend : i + 4 = E.P.n
  · rw [if_pos hend, hend, val_n h hdg]
    unfold At
    exact eventually_weaken _ _ _ _ (fun u hu => ret_of h hdg hs6.fx hu) (blk_ret1a d6 E.ra (h.ret' hs6.fx))
  · rw [if_neg hend]
    exact IH9 (i + 4) ex nnt d6 (by omega) (by omega) hnn (by omega) hs6

end

end NautyVerified.Hybrid.CaAsm
