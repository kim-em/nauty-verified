import TrivSplit

/-!
# The walk over the cell list

`outer` follows the model's list walk `RefineTrivial.cells` from the loop head
(`.Louter`, instruction 24) to the return: the cell end is read from `posp` (`blk_posp`),
a singleton cell is unlinked, a nonsingleton cell is partitioned (`loop_part`) and, if it
splits, split and relinked (`split_path`).
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineTrivial
open NautyVerified.RefineCells (upd bit isElt addElt mash)

set_option linter.deprecated false

/-! ## Model facts -/

/-- The partition ends with `c1 = c2 + 1` inside `[c1₀, c2₀ + 1]` and keeps the labels in range. -/
theorem part_spec (gr : Nat → BitVec 64) (n : Nat) :
    ∀ (k : Nat) (lab : Nat → Int) (c1 c2 : Int), (k : Int) = c2 - c1 + 2 → 0 ≤ c1 → c1 ≤ c2 + 1 →
      c2 < n → (∀ i < n, 0 ≤ lab i ∧ lab i < n) →
      (part gr k lab c1 c2).2.1 = (part gr k lab c1 c2).2.2 + 1 ∧ c1 ≤ (part gr k lab c1 c2).2.1 ∧
        (part gr k lab c1 c2).2.2 ≤ c2 ∧
        (∀ i < n, 0 ≤ (part gr k lab c1 c2).1 i ∧ (part gr k lab c1 c2).1 i < n) := by
  intro k
  induction k with
  | zero => intro lab c1 c2 hk; omega
  | succ k ih =>
    intro lab c1 c2 hk h0 h1 h2 hl
    simp only [part]
    by_cases hc : c1 ≤ c2
    · rw [if_pos hc]
      split
      · have := ih lab (c1 + 1) c2 (by omega) (by omega) (by omega) h2 hl
        exact ⟨this.1, by omega, this.2.2.1, this.2.2.2⟩
      · have hl' : ∀ i < n, 0 ≤ upd (upd lab c1.toNat (lab c2.toNat)) c2.toNat (lab c1.toNat) i ∧
            upd (upd lab c1.toNat (lab c2.toNat)) c2.toNat (lab c1.toNat) i < n := by
          intro i hi
          simp only [upd]
          split
          · exact hl _ (by omega)
          · split
            · exact hl _ (by omega)
            · exact hl i hi
        have := ih _ c1 (c2 - 1) (by omega) h0 (by omega) (by omega) hl'
        exact ⟨this.1, this.2.1, by omega, this.2.2.2⟩
    · rw [if_neg hc]
      exact ⟨show c1 = c2 + 1 by omega, Int.le_refl _, Int.le_refl _, hl⟩

theorem split_count (level : Int) (cell1 cell2 : Nat) (c1 c2 : Int) (s : St) :
    (split level cell1 cell2 c1 c2 s).count = s.count := by
  unfold split
  split
  · dsimp only; split <;> rfl
  · rfl

theorem split_lab (level : Int) (cell1 cell2 : Nat) (c1 c2 : Int) (s : St) :
    (split level cell1 cell2 c1 c2 s).lab = s.lab := by
  unfold split
  split
  · dsimp only; split <;> rfl
  · rfl

theorem split_posp (level : Int) (cell1 cell2 : Nat) (c1 c2 : Int) (s : St) :
    (split level cell1 cell2 c1 c2 s).posp =
      if Splits cell1 cell2 c1 c2 then upd (upd s.posp cell1 c2) c1.toNat cell2 else s.posp := by
  unfold split
  split
  · dsimp only; split <;> rfl
  · rfl

theorem split_ptn (level : Int) (cell1 cell2 : Nat) (c1 c2 : Int) (s : St) :
    (split level cell1 cell2 c1 c2 s).ptn = if Splits cell1 cell2 c1 c2 then upd s.ptn c2.toNat level else s.ptn := by
  unfold split
  split
  · dsimp only; split <;> rfl
  · rfl

theorem split_code (level : Int) (cell1 cell2 : Nat) (c1 c2 : Int) (s : St) (h : s.longcode < 32768) :
    (split level cell1 cell2 c1 c2 s).longcode < 32768 := by
  unfold split
  split
  · dsimp only; split <;> exact mash_lt _ _
  · exact h

theorem wf_split (P : Par) (cell1 cell2 : Nat) (c1 c2 : Int) (s : St) (hw : Wf P s) :
    Wf P (split P.level cell1 cell2 c1 c2 s) := by
  refine ⟨?_, ?_, split_code _ _ _ _ _ _ hw.code⟩
  · rw [split_lab]; exact hw.lab
  · rw [split_count]; exact hw.count

theorem wf_count {P : Par} {s : St} (hw : Wf P s) (cnt : Nat → Int)
    (hc : ∀ j < P.n, -2 ^ 31 ≤ cnt j ∧ cnt j < 2 ^ 31) : Wf P { s with count := cnt } :=
  ⟨hw.lab, hc, hw.code⟩

theorem cnt_upd (cnt : Nat → Int) (n : Nat) (hc : ∀ j < n, -2 ^ 31 ≤ cnt j ∧ cnt j < 2 ^ 31) (i : Nat) (v : Int)
    (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) : ∀ j < n, -2 ^ 31 ≤ upd cnt i v j ∧ upd cnt i v j < 2 ^ 31 := by
  intro j hj
  simp only [upd]
  split
  · exact ⟨h1, h2⟩
  · exact hc j hj

/-- The routine's postcondition. -/
def Final (E : Ctx) (ra : _root_.Int64) (st' : St) (u : MachineState) : Prop :=
  u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofNat 64 st'.longcode ∧
    u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
    (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
      u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
      u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
    u.data.df = E.s0.df ∧ E.Img st' u.data.dmem

theorem toNat_ofNat32' (v : Nat) (h : v < 2 ^ 32) : ((BitVec.ofNat 32 v).toNat : Int) = v := by
  simp [Nat.mod_eq_of_lt h]

variable [Kraken.WellFormedLayout triv]

/-! ## Leaving the walk -/

omit [Kraken.WellFormedLayout triv] in
theorem load_n {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m) :
    Mem.loadInt m (E.A + 64#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
  have := h.n_lt
  rw [toNat_ofNat32' _ (by omega)]; exact (h.load_struct hm 64 4 (by omega)).trans h.f_n

/-- Leaving when `cell1 ≥ n`: instructions 25-26 and 121-128. -/
theorem finish {E : Ctx} {lc : Nat} (h : E.Ok lc) {v0 : Nat} {st : St} {c pv : Nat} {d : MachineData}
    (O : Outer E v0 st c pv d) (hc : E.P.n ≤ c) (hc' : c < 2 ^ 31) (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 24 d (Final E ra st) := by
  have hn := h.n_lt
  refine At.seq (blk_test d E.A E.P.n c hn hc' O.rdi O.r8 (load_n h O.img)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  rw [if_pos hc]
  have z0 : d.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec := congrArg (fun p => p.1) O.z
  have z1 : d.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec := congrArg (fun p => p.2.1) O.z
  have z2 : d.zmms.zmm2 = vx E.s0.regs.r12.toBitVec := congrArg (fun p => p.2.2.1) O.z
  have z3 : d.zmms.zmm3 = vx E.s0.regs.r13.toBitVec := congrArg (fun p => p.2.2.2.1) O.z
  have z4 : d.zmms.zmm4 = vx E.s0.regs.r14.toBitVec := congrArg (fun p => p.2.2.2.2.1) O.z
  have z5 : d.zmms.zmm5 = vx E.s0.regs.r15.toBitVec := congrArg (fun p => p.2.2.2.2.2) O.z
  unfold At
  refine eventually_weaken _ _ _ _ ?_ (blk_done d1 (BitVec.ofNat 64 st.longcode) _ _ _ _ _ _ ra
    (by rw [hz1]; exact O.z12) (by rw [hz1]; exact z0) (by rw [hz1]; exact z1) (by rw [hz1]; exact z2)
    (by rw [hz1]; exact z3) (by rw [hz1]; exact z4) (by rw [hz1]; exact z5)
    (by rw [hm1, hr1, O.rsp, h.load_ret O.img]; exact hret))
  rintro u ⟨hpc, hr, hm, hdf⟩
  refine ⟨hpc, by rw [hr], by rw [hr, hr1, O.rsp], ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr],
    by rw [hr], by rw [hr]⟩, by rw [hdf, hdf1, O.df], by rw [hm, hm1]; exact O.img⟩

/-! ## One nonsingleton cell -/

theorem ofInt_toNat_eq (x : Int) (h : 0 ≤ x) : BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h]

/-- Instructions 38-119 for a nonsingleton cell `[c, cell2]` (`cell2 = posp[c]` in `r14`):
    the partition and the split or the step to the next cell. -/
theorem cell_path {E : Ctx} {lc : Nat} (h : E.Ok lc) {v0 : Nat} (hv0 : v0 < E.P.n) {st : St} {c pv : Nat}
    {d : MachineData} (O : Outer E v0 st c pv d) (hw : Wf E.P st) (hc : c < E.P.n) (cell2 : Nat)
    (hcc : c < cell2) (hcell2 : cell2 < E.P.n) (h14 : d.regs.r14.toBitVec = BitVec.ofNat 64 cell2)
    (hn1 : (c : Int) < st.count c) (hn2 : st.count c < 2 ^ 31)
    (Q : MachineState → Prop)
    (kS : let r := part (row E.P v0) (cell2 - c + 2) st.lab c cell2
      Splits c cell2 r.2.1 r.2.2 → ∀ d', Outer E v0
        (linked (split E.P.level c cell2 r.2.1.toNat r.2.2.toNat { st with lab := r.1 }) c r.2.1.toNat)
        (st.count c).toNat r.2.1.toNat d' → At 24 d' Q)
    (kN : let r := part (row E.P v0) (cell2 - c + 2) st.lab c cell2
      ¬ Splits c cell2 r.2.1 r.2.2 → ∀ d', Outer E v0 { st with lab := r.1 } (st.count c).toNat c d' → At 24 d' Q) :
    At 37 d Q := by
  have hn := h.n_lt
  have e8 : d.regs.r8 = .ofBitVec (BitVec.ofNat 64 c) := uint64_ext (by rw [UInt64.toBitVec_ofBitVec]; exact O.r8)
  have e14 : d.regs.r14 = .ofBitVec (BitVec.ofNat 64 cell2) :=
    uint64_ext (by rw [UInt64.toBitVec_ofBitVec]; exact h14)
  refine At.seq (blk_cset d) ?_
  intro d5 hr5 hz5 hm5 hdf5
  have hl := load_lab h O.img c hc
  obtain ⟨hl0, hl1⟩ := hw.lab c hc
  refine At.seq (blk_lload d5 E.lab c (BitVec.ofInt 32 (st.lab c)) (by rw [hr5]; exact O.r10)
    (by rw [hr5]; exact O.r8) (by rw [hm5]; exact hl)) ?_
  intro d6 hr6 hz6 hm6 hdf6
  dsimp only at kS kN
  generalize hres : part (row E.P v0) (cell2 - c + 2) st.lab c cell2 = res at kS kN
  have hps := part_spec (row E.P v0) E.P.n (cell2 - c + 2) st.lab c cell2 (by omega) (by omega) (by omega)
    (by omega) hw.lab
  rw [hres] at hps
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hps
  have himg : E.Img { st with lab := st.lab } d6.dmem := by rw [hm6, hm5]; exact O.img
  refine loop_part h st v0 c cell2 d.regs d.zmms d.df Q
    O.r10 O.r12 O.r13 hv0 hcell2 res ?_ (cell2 - c + 2) st.lab
    c cell2 d6 d.regs.rax d.regs.r15 (by omega) (Nat.le_refl _) (by omega) (Int.le_refl _) hw.lab hres
    (by rw [hr6, hr5]; simp only [e8, e14, sw_ofInt32 _ hl0 (by omega), ofInt_natCast64])
    (by rw [hz6, hz5]) (by rw [hdf6, hdf5]) himg
  intro d7 b1 b2 b3 hr7 hz7 hdf7 himg7
  have F7 : Fix E v0 d7 := O.fix.of_eq (by rw [hr7]; rfl) (by rw [hz7]) (by rw [hdf7])
  have h8 : d7.regs.r8.toBitVec = BitVec.ofNat 64 c := by rw [hr7]; exact O.r8
  have h14 : d7.regs.r14.toBitVec = BitVec.ofNat 64 cell2 := by rw [hr7]; exact h14
  have h9 : d7.regs.r9.toBitVec = BitVec.ofInt 64 res.2.2 := by rw [hr7]
  have hbp : d7.regs.rbp.toBitVec = BitVec.ofNat 64 res.2.1.toNat := by rw [hr7]
  have h12 : d7.zmms.zmm12 = vx (BitVec.ofNat 64 st.longcode) := by rw [hz7]; exact O.z12
  -- no split: step to the next cell
  have nos : ∀ d8 : MachineData, Fix E v0 d8 → d8.regs.r8.toBitVec = BitVec.ofNat 64 c →
      d8.zmms.zmm12 = vx (BitVec.ofNat 64 st.longcode) → E.Img { st with lab := res.1 } d8.dmem →
      ¬ Splits c cell2 res.2.1 res.2.2 → At 116 d8 Q := by
    intro d8 F8 e88 e12 hi8 hns
    refine At.seq (blk_nosplit d8 E.count c _ F8.rbx e88 (load_count h hi8 c hc)) ?_
    intro d9 hr9 hz9 hm9 hdf9
    refine kN hns d9 ((F8.of_eq (by rw [hr9]; rfl) (by rw [hz9]) (by rw [hdf9])).outer _ _ _ ?_ ?_ ?_ ?_)
    · rw [hr9]; exact sext_ofInt32 _ (by dsimp only; omega) hn2
    · rw [hr9]
    · rw [hz9]; exact e12
    · rw [hm9]; exact hi8
  refine At.seq (blk_parted d7 c res.2.2 (by omega) (by omega) (by omega) h8 h9) ?_
  intro d8 hr8 hz8 hm8 hdf8
  have F8 : Fix E v0 d8 := F7.of_eq (by rw [hr8]) (by rw [hz8]) (by rw [hdf8])
  by_cases hq : res.2.2 < (c : Int)
  · rw [if_pos hq]
    exact nos d8 F8 (by rw [hr8]; exact h8) (by rw [hz8]; exact h12) (by rw [hm8]; exact himg7)
      (fun hs => by obtain ⟨_, _⟩ := hs; omega)
  rw [if_neg hq]
  refine At.seq (blk_parted2 d8 res.2.1.toNat cell2 (by omega) (by omega) (by rw [hr8]; exact hbp)
    (by rw [hr8]; exact h14)) ?_
  intro d9 hr9 hz9 hm9 hdf9
  have F9 : Fix E v0 d9 := F8.of_eq (by rw [hr9]) (by rw [hz9]) (by rw [hdf9])
  by_cases hq2 : cell2 < res.2.1.toNat
  · rw [if_pos hq2]
    exact nos d9 F9 (by rw [hr9, hr8]; exact h8) (by rw [hz9, hz8]; exact h12)
      (by rw [hm9, hm8]; exact himg7) (fun hs => by obtain ⟨_, _⟩ := hs; omega)
  rw [if_neg hq2]
  have hs : Splits c cell2 res.2.1 res.2.2 := ⟨by omega, by omega⟩
  have e1 : ((res.2.1.toNat : Nat) : Int) = res.2.1 := by omega
  have e2 : ((res.2.2.toNat : Nat) : Int) = res.2.2 := by omega
  refine split_path h { st with lab := res.1 } c cell2 res.2.1.toNat res.2.2.toNat d9 F9 (by omega) (by omega)
    (by omega) hcell2 hn1 hn2 hw.code (by rw [hr9, hr8]; exact h8) (by rw [hr9, hr8]; exact hbp)
    (by rw [hr9, hr8, h9, ofInt_toNat_eq _ (by omega)]) (by rw [hr9, hr8]; exact h14)
    (by rw [hz9, hz8]; exact h12) (by rw [hm9, hm8]; exact himg7) Q ?_
  intro d' hd'
  exact kS hs d' hd'

/-! ## The walk -/

/-- From the loop head with the model's walk `cells` from `c` (previous listed start `pv`)
    ending in `st'`, the routine returns with `st'`. -/
theorem outer {E : Ctx} {lc : Nat} (h : E.Ok lc) {v0 : Nat} (hv0 : v0 < E.P.n) (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    ∀ (k : Nat) (st : St) (c pv : Nat) (d : MachineData) (st' : St), Outer E v0 st c pv d → Wf E.P st →
      c < 2 ^ 31 → pv < E.P.n → RefineTrivial.cells E.P (row E.P v0) k c pv st = some st' → At 24 d (Final E ra st') := by
  have hn := h.n_lt
  have hlv := toInt_ofInt32 E.P.level h.level.1 h.level.2
  intro k
  induction k with
  | zero =>
    intro st c pv d st' O hw hc hpv hrun
    simp only [RefineTrivial.cells] at hrun
    split at hrun
    · cases hrun
    · cases hrun
      exact finish h O (by omega) hc ra hret
  | succ k ih =>
    intro st c pv d st' O hw hc hpv hrun
    simp only [RefineTrivial.cells] at hrun
    by_cases hcn : ¬ c < E.P.n
    · rw [if_neg hcn] at hrun
      cases hrun
      exact finish h O (by omega) hc ra hret
    rw [if_pos (by omega)] at hrun
    by_cases hnx : st.count c ≤ (c : Int)
    · rw [if_pos hnx] at hrun; cases hrun
    rw [if_neg hnx] at hrun
    have hcn' : c < E.P.n := by omega
    have hcnt := hw.count c hcn'
    by_cases hpg : ¬ ((c : Int) ≤ st.posp c ∧ st.posp c < E.P.n)
    · rw [if_pos hpg] at hrun; cases hrun
    rw [if_neg hpg] at hrun
    obtain ⟨e, he⟩ : ∃ e : Nat, st.posp c = e := ⟨(st.posp c).toNat, by omega⟩
    have hce : c ≤ e := by omega
    have hen : e < E.P.n := by omega
    rw [he, Int.toNat_natCast] at hrun
    refine At.seq (blk_test d E.A E.P.n c hn hc O.rdi O.r8 (load_n h O.img)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    have O1 : Outer E v0 st c pv d1 := O.next st c pv d1 (by rw [hr1]) (by rw [hz1]) (by rw [hr1]; exact O.r8)
      (by rw [hr1]; exact O.rsi) (by rw [hz1]; exact O.z12) (by rw [hdf1]) (by rw [hm1]; exact O.img)
    have hld := load_posp h O1.img c hcn'
    rw [he, ← ofNat32_ofInt] at hld
    refine At.seq (blk_posp d1 E.posp c e (by omega) (by omega) O1.r11 O1.r8 hld) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have O2 : Outer E v0 st c pv d2 := O1.next st c pv d2 (by rw [hr2]; rfl) (by rw [hz2]) (by rw [hr2]; exact O1.r8)
      (by rw [hr2]; exact O1.rsi) (by rw [hz2]; exact O1.z12) (by rw [hdf2]) (by rw [hm2]; exact O1.img)
    by_cases hec : e = c
    · rw [if_pos hec]
      rw [if_pos hec.symm] at hrun
      have hx := load_count h O2.img c hcn'
      refine At.seq (blk_single d2 E.count c _ (by omega) O2.rbx O2.r8 hx) ?_
      intro d3 hr3 hz3 hm3 hdf3
      have hsx : (BitVec.ofInt 32 (st.count c)).signExtend 64 = BitVec.ofNat 64 (st.count c).toNat :=
        sext_ofInt32 _ (by omega) hcnt.2
      by_cases hc0 : c = 0
      · rw [if_pos hc0] at hrun ⊢
        refine At.seq (blk_head d3) ?_
        intro d4 hr4 hz4 hm4 hdf4
        refine ih st _ pv d4 st' (O2.next st _ pv d4 (by rw [hr4, hr3] <;> rfl) (by rw [hz4, hz3])
          (by rw [hr4, hr3]; exact hsx) (by rw [hr4, hr3]; exact O2.rsi) (by rw [hz4, hz3]; exact O2.z12)
          (by rw [hdf4, hdf3]) (by rw [hm4, hm3]; exact O2.img)) hw (by omega) hpv hrun
      · rw [if_neg hc0] at hrun ⊢
        have hm := load_count h O2.img pv hpv
        refine At.seq (blk_unlink d3 E.count pv _ (by rw [hr3]; exact O2.rbx) (by rw [hr3]; exact O2.rsi)
          (by rw [hr3]) (by rw [hm3, hm]; rfl)) ?_
        intro d4 hr4 hz4 hm4 hdf4
        have himg4 := img_count h O2.img pv hpv (st.count c)
        rw [← hm3] at himg4
        refine At.seq (blk_head d4) ?_
        intro d5 hr5 hz5 hm5 hdf5
        refine ih _ _ pv d5 st' (O2.next _ _ pv d5 (by rw [hr5, hr4, hr3] <;> rfl) (by rw [hz5, hz4, hz3])
          (by rw [hr5, hr4, hr3]; exact hsx) (by rw [hr5, hr4, hr3]; exact O2.rsi)
          (by rw [hz5, hz4, hz3]; exact O2.z12) (by rw [hdf5, hdf4, hdf3]) (by rw [hm5, hm4]; exact himg4))
          (wf_count hw _ (cnt_upd _ _ hw.count _ _ hcnt.1 hcnt.2)) (by omega) hpv hrun
    · rw [if_neg hec]
      rw [if_neg (Ne.symm hec)] at hrun
      refine cell_path h hv0 O2 hw hcn' e (by omega) hen (by rw [hr2]) (by omega) hcnt.2 _ ?_ ?_
      · dsimp only
        intro hs d' O'
        generalize hres : part (row E.P v0) (e - c + 2) st.lab c e = r at hs O' hrun
        rw [if_pos hs] at hrun
        have hps := part_spec (row E.P v0) E.P.n (e - c + 2) st.lab c e (by omega) (by omega)
          (by omega) (by omega) hw.lab
        rw [hres] at hps
        obtain ⟨hp1, hp2, hp3, hp4⟩ := hps
        obtain ⟨hs1, hs2⟩ := hs
        have e1 : ((r.2.1.toNat : Nat) : Int) = r.2.1 := by omega
        have e2 : ((r.2.2.toNat : Nat) : Int) = r.2.2 := by omega
        unfold linked at O'
        rw [e1, e2] at O'
        have e3 : (split E.P.level c e r.2.1 r.2.2 { st with lab := r.1 }).count c = st.count c := by
          rw [split_count]
        rw [e3] at O'
        have hwl : Wf E.P { st with lab := r.1 } := ⟨hp4, hw.count, hw.code⟩
        have hws := wf_split E.P c e r.2.1 r.2.2 _ hwl
        refine ih _ _ _ d' st' O' ?_ (by omega) (by omega) hrun
        refine wf_count hws _ (cnt_upd _ _ (cnt_upd _ _ hws.count _ _ hcnt.1 hcnt.2) _ _ (by omega) (by omega))
      · dsimp only
        intro hs d' O'
        generalize hres : part (row E.P v0) (e - c + 2) st.lab c e = r at hs O' hrun
        rw [if_neg hs, split, if_neg hs] at hrun
        have hps := part_spec (row E.P v0) E.P.n (e - c + 2) st.lab c e (by omega) (by omega)
          (by omega) (by omega) hw.lab
        rw [hres] at hps
        exact ih _ _ _ d' st' O' ⟨hps.2.2.2, hw.count, hw.code⟩ (by omega) hcn' hrun

end NautyVerified.Hybrid.TrivAsm
