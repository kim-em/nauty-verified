import Track4.Fn.T3Isautom.ExRow2

/-!
# `t3_iaex`: phase 2's loops, by induction on the model's fuel (Tier A, any layout)

* `bitsA_loop` / `bitsB_loop`: `.Lex_bA` (143) / `.Lex_bB` (164) with Map X, following `bits2`;
  the loads are in bounds since the pending bits are moved points `< n` (`xw_lt`);
* `rowsB_loop` (121) and `rowsA_loop` (111), following `rows2` (`.Lex_iA` hands over to
  `.Lex_iB` at `i = 64 w`);
* `words2_loop` (81), following `words2`, to `Done`.
-/

namespace Track3.Isautom.Ex

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (CellsAt cell cellAddr)

set_option maxRecDepth 100000

/-- The pending bits of phase 2 are below `n` when the mask's are. -/
theorem xw_lt (P : Par) (w : Nat) (Mw : BitVec 64) (i : Nat)
    (hMw : ∀ j < 64, Mw.getMsbD j = true → 64 * w + j < P.n) :
    ∀ j < 64, (xw P w Mw i).getMsbD j = true → 64 * w + j < P.n := by
  intro j hj h
  rw [xw_bits P w Mw i hj] at h
  simp only [Bool.and_eq_true] at h
  exact hMw j hj h.1.2

theorem clear_lt {n w : Nat} {x : BitVec 64} (hx : x ≠ 0#64)
    (hxb : ∀ j < 64, x.getMsbD j = true → 64 * w + j < n) :
    ∀ j < 64, (x &&& (x - 1#64)).getMsbD j = true → 64 * w + j < n := by
  intro j hj h
  rw [getMsbD_clear_lo hx hj] at h
  simp only [Bool.and_eq_true] at h
  exact hxb j hj h.1

theorem bits2_zero {P : Par} {i w f : Nat} (h : bits2 P i w 0#64 f ≠ none) :
    bits2 P i w 0#64 f = some true := by
  cases f with
  | zero => exact absurd (by rw [bits2]) h
  | succ f => rw [bits2, ite_eq_left rfl]

section
variable [WellFormedLayout iaexProg]

theorem bitsA_loop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (w lim : Nat) (Mw : BitVec 64)
    (i : Nat) (hin : i < n) (Q : MachineState → Prop) :
    ∀ fuel x s, x ≠ 0#64 → (∀ j < 64, x.getMsbD j = true → 64 * w + j < n) →
      MapX t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i perm[i]! x s →
      bits2 (par n M gw perm) i w x fuel ≠ none →
      Hid (bits2 (par n M gw perm) i w x fuel = some true →
        ∀ s', MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
          Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 117⟩) →
      Hid (bits2 (par n M gw perm) i w x fuel = some false →
        ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 143⟩ := by
  intro fuel
  induction fuel with
  | zero => intro x s _ _ _ hne; exact absurd (by rw [bits2]) hne
  | succ fuel ih =>
  intro x s hx hxb hs hne hT hF
  have hpi : perm[i]! < n := hperm i hin
  rw [bits2, ite_eq_right hx] at hne hT hF
  have hq : 64 * w + lo x < n := hxb _ (lo_lt hx) (getMsbD_lo hx)
  refine pcA_spec t ra R n M g gw pp perm hb hperm w lim Mw i perm[i]! x hpi hq Q s hs
    ⟨fun hc hx' s'' hs'' => ?_⟩ ⟨fun hc hx' s'' hs'' => ?_⟩ ⟨fun hc st hst => ?_⟩
  · rw [← maps_par n M gw perm] at hc
    rw [ite_eq_left hc] at hne hT
    rw [hx'] at hne hT
    exact hT.out (bits2_zero hne) s'' hs''
  · rw [← maps_par n M gw perm] at hc
    rw [ite_eq_left hc] at hne hT hF
    exact ih _ s'' hx' (clear_lt hx hxb) hs'' hne hT hF
  · rw [← maps_par n M gw perm] at hc
    rw [ite_eq_right (by rw [hc]; decide)] at hF
    exact hF.out rfl st hst

theorem bitsB_loop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (w lim : Nat) (Mw : BitVec 64)
    (i : Nat) (hin : i < n) (Q : MachineState → Prop) :
    ∀ fuel x s, x ≠ 0#64 → (∀ j < 64, x.getMsbD j = true → 64 * w + j < n) →
      MapX t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i perm[i]! x s →
      bits2 (par n M gw perm) i w x fuel ≠ none →
      Hid (bits2 (par n M gw perm) i w x fuel = some true →
        ∀ s', MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s' →
          Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 131⟩) →
      Hid (bits2 (par n M gw perm) i w x fuel = some false →
        ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 164⟩ := by
  intro fuel
  induction fuel with
  | zero => intro x s _ _ _ hne; exact absurd (by rw [bits2]) hne
  | succ fuel ih =>
  intro x s hx hxb hs hne hT hF
  have hpi : perm[i]! < n := hperm i hin
  rw [bits2, ite_eq_right hx] at hne hT hF
  have hq : 64 * w + lo x < n := hxb _ (lo_lt hx) (getMsbD_lo hx)
  refine pcB_spec t ra R n M g gw pp perm hb hperm w lim Mw i perm[i]! x hpi hq Q s hs
    ⟨fun hc hx' s'' hs'' => ?_⟩ ⟨fun hc hx' s'' hs'' => ?_⟩ ⟨fun hc st hst => ?_⟩
  · rw [← maps_par n M gw perm] at hc
    rw [ite_eq_left hc] at hne hT
    rw [hx'] at hne hT
    exact hT.out (bits2_zero hne) s'' hs''
  · rw [← maps_par n M gw perm] at hc
    rw [ite_eq_left hc] at hne hT hF
    exact ih _ s'' hx' (clear_lt hx hxb) hs'' hne hT hF
  · rw [← maps_par n M gw perm] at hc
    rw [ite_eq_right (by rw [hc]; decide)] at hF
    exact hF.out rfl st hst

/-- `.Lex_iB`'s loop (121), `64 w ≤ i ≤ lim`. -/
theorem rowsB_loop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (w lim : Nat) (Mw : BitVec 64)
    (hwM : w < M) (hlim : lim ≤ n) (hMw : ∀ j < 64, Mw.getMsbD j = true → 64 * w + j < n)
    (Q : MachineState → Prop) :
    ∀ fuel i s, 64 * w ≤ i → i ≤ lim →
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s →
      rows2 (par n M gw perm) w Mw lim i fuel ≠ none →
      Hid (rows2 (par n M gw perm) w Mw lim i fuel = some true →
        ∀ s', MapW t ra (IRest R n M g gw pp perm) (Sl t w) n M g pp w s' →
          Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 135⟩) →
      Hid (rows2 (par n M gw perm) w Mw lim i fuel = some false →
        ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 121⟩ := by
  intro fuel
  induction fuel with
  | zero => intro i s _ _ _ hne; exact absurd (by rw [rows2]) hne
  | succ fuel ih =>
  intro i s hwi hil hs hne hT hF
  rw [rows2] at hne hT hF
  have hxw : xw (par n M gw perm) w Mw i = (after i &&& gw (M * i + w)) &&& Mw := by
    unfold xw; exact ite_eq_right (by omega)
  refine iB_spec t ra R n M g gw pp perm hb w lim Mw i hwM hlim hil Q s hs
    ⟨fun hl s' hs' => ?_⟩ ⟨fun hl hx s' hs' => ?_⟩ ⟨fun hl hx s' hs' hrax => ?_⟩
  · rw [ite_eq_left ⟨hwi, hl⟩] at hT
    exact hT.out rfl s' hs'
  · have hnc : ¬ (64 * w ≤ i ∧ lim ≤ i) := by omega
    rw [ite_eq_right hnc, ite_eq_left (hxw.trans hx)] at hne hT hF
    exact nB_spec t ra _ n M g pp w lim Mw i Q s' hs'
      ⟨fun s'' hs'' => ih (i + 1) s'' (by omega) (by omega) hs'' hne hT hF⟩
  · have hnc : ¬ (64 * w ≤ i ∧ lim ≤ i) := by omega
    have hx' : xw (par n M gw perm) w Mw i ≠ 0#64 := fun h => hx (hxw.symm.trans h)
    rw [ite_eq_right hnc, ite_eq_right hx'] at hne hT hF
    have hin : i < n := by omega
    have hxb := xw_lt (par n M gw perm) w Mw i hMw
    refine hB_spec t ra R n M g gw pp perm hb hperm w lim Mw i hin _ Q s' hs'
      (hrax.trans hxw.symm) ⟨fun s'' hs'' => ?_⟩
    split at hne
    · simp at hne
    · rename_i hbv
      rw [hbv] at hF
      exact bitsB_loop t ra R M g gw pp perm hb hperm w lim Mw i hin Q _ _ s'' hx' hxb hs''
        (by rw [hbv]; simp) ⟨fun h => by rw [hbv] at h; simp at h⟩
        ⟨fun _ st hst => hF.out rfl st hst⟩
    · rename_i hbv
      rw [hbv] at hT hF
      exact bitsB_loop t ra R M g gw pp perm hb hperm w lim Mw i hin Q _ _ s'' hx' hxb hs''
        (by rw [hbv]; simp)
        ⟨fun _ s3 hs3 => nB_spec t ra _ n M g pp w lim Mw i Q s3 hs3
          ⟨fun s4 hs4 => ih (i + 1) s4 (by omega) (by omega) hs4 hne hT hF⟩⟩
        ⟨fun h => by rw [hbv] at h; simp at h⟩

/-- `.Lex_iA`'s loop (111), `i ≤ 64 w`, then `.Lex_iB`'s. -/
theorem rowsA_loop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (w lim : Nat) (Mw : BitVec 64)
    (hwM : w < M) (hwn : 64 * w < n) (hlim1 : 64 * w ≤ lim) (hlim : lim ≤ n)
    (hMw : ∀ j < 64, Mw.getMsbD j = true → 64 * w + j < n)
    (Q : MachineState → Prop) :
    ∀ fuel i s, i ≤ 64 * w →
      MapI t ra (IRest R n M g gw pp perm) n M g pp w lim Mw i s →
      rows2 (par n M gw perm) w Mw lim i fuel ≠ none →
      Hid (rows2 (par n M gw perm) w Mw lim i fuel = some true →
        ∀ s', MapW t ra (IRest R n M g gw pp perm) (Sl t w) n M g pp w s' →
          Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 135⟩) →
      Hid (rows2 (par n M gw perm) w Mw lim i fuel = some false →
        ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 111⟩ := by
  intro fuel
  induction fuel with
  | zero => intro i s _ _ hne; exact absurd (by rw [rows2]) hne
  | succ fuel ih =>
  intro i s hiw hs hne hT hF
  refine iA_spec t ra R n M g gw pp perm hb w lim Mw i hwM hwn Q s hs hiw
    ⟨fun hB s' hs' => ?_⟩ ⟨fun hl hx s' hs' => ?_⟩ ⟨fun hl hx s' hs' hrax => ?_⟩
  · exact rowsB_loop t ra R M g gw pp perm hb hperm w lim Mw hwM hlim hMw Q (fuel + 1) i s' hB
      (by omega) hs' hne hT hF
  · rw [rows2] at hne hT hF
    have hxw : xw (par n M gw perm) w Mw i = gw (M * i + w) &&& Mw := by
      unfold xw; exact ite_eq_left hl
    have hnc : ¬ (64 * w ≤ i ∧ lim ≤ i) := by omega
    rw [ite_eq_right hnc, ite_eq_left (hxw.trans hx)] at hne hT hF
    exact nA_spec t ra _ n M g pp w lim Mw i Q s' hs'
      ⟨fun s'' hs'' => ih (i + 1) s'' (by omega) hs'' hne hT hF⟩
  · rw [rows2] at hne hT hF
    have hxw : xw (par n M gw perm) w Mw i = gw (M * i + w) &&& Mw := by
      unfold xw; exact ite_eq_left hl
    have hnc : ¬ (64 * w ≤ i ∧ lim ≤ i) := by omega
    have hx' : xw (par n M gw perm) w Mw i ≠ 0#64 := fun h => hx (hxw.symm.trans h)
    rw [ite_eq_right hnc, ite_eq_right hx'] at hne hT hF
    have hin : i < n := by omega
    have hxb := xw_lt (par n M gw perm) w Mw i hMw
    refine hA_spec t ra R n M g gw pp perm hb hperm w lim Mw i hin _ Q s' hs'
      (hrax.trans hxw.symm) ⟨fun s'' hs'' => ?_⟩
    split at hne
    · simp at hne
    · rename_i hbv
      rw [hbv] at hF
      exact bitsA_loop t ra R M g gw pp perm hb hperm w lim Mw i hin Q _ _ s'' hx' hxb hs''
        (by rw [hbv]; simp) ⟨fun h => by rw [hbv] at h; simp at h⟩
        ⟨fun _ st hst => hF.out rfl st hst⟩
    · rename_i hbv
      rw [hbv] at hT hF
      exact bitsA_loop t ra R M g gw pp perm hb hperm w lim Mw i hin Q _ _ s'' hx' hxb hs''
        (by rw [hbv]; simp)
        ⟨fun _ s3 hs3 => nA_spec t ra _ n M g pp w lim Mw i Q s3 hs3
          ⟨fun s4 hs4 => ih (i + 1) s4 (by omega) hs4 hne hT hF⟩⟩
        ⟨fun h => by rw [hbv] at h; simp at h⟩

/-- Phase 2's word loop (81), by induction on `words2`'s fuel, to `Done`. -/
theorem words2_loop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) {n : Nat} (M : Nat)
    (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n) (Q : MachineState → Prop) :
    ∀ fuel w S s, w ≤ M →
      MapW t ra (IRest R n M g gw pp perm) S n M g pp w s →
      words2 (par n M gw perm) w fuel ≠ none →
      Hid (words2 (par n M gw perm) w fuel = some true →
        ∀ st, Done t (IRest R n M g gw pp perm) ra true st → Q st) →
      Hid (words2 (par n M gw perm) w fuel = some false →
        ∀ st, Done t (IRest R n M g gw pp perm) ra false st → Q st) →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 81⟩ := by
  intro fuel
  induction fuel with
  | zero => intro w S s _ _ hne; exact absurd (by rw [words2]) hne
  | succ fuel ih =>
  intro w S s hwM hs hne hT hF
  rw [words2] at hne hT hF
  refine w_spec t ra _ S n M g pp hb w hwM Q s hs ⟨fun hMw st hst => ?_⟩ ⟨fun hw s' hs' => ?_⟩
  · rw [ite_eq_left (show (par n M gw perm).m ≤ w from hMw)] at hT
    exact hT.out rfl st hst
  have hnw : ¬ (par n M gw perm).m ≤ w := by show ¬ M ≤ w; omega
  rw [ite_eq_right hnw] at hne hT hF
  refine m_loop t ra R S n M g gw pp perm hb hperm w (min n (64 * w + 64)) (by omega) Q 64
    (64 * w) 0#64 s' (by omega) (by unfold Bnd at hb; omega) hs' ⟨fun s2 hs2 h13 h15 => ?_⟩
  have hmask : mloop (par n M gw perm) (min n (64 * w + 64)) (64 * w) 0#64 64 =
      mask (par n M gw perm) w := rfl
  rw [hmask] at h13
  refine md_spec t ra _ S n M g pp hb w (min n (64 * w + 64)) hw (mask (par n M gw perm) w) Q s2
    hs2 h13 h15 ⟨fun hz s3 hs3 => ?_⟩ ⟨fun hz s3 hs3 => ?_⟩
  · rw [ite_eq_left hz] at hne hT hF
    exact wnext_spec t ra _ S n M g pp w Q s3 hs3
      ⟨fun s4 hs4 => ih (w + 1) S s4 (by omega) hs4 hne hT hF⟩
  · rw [ite_eq_right hz] at hne hT hF
    have hwn : 64 * w < n := mask_ne_lt _ w hz
    have hMw : ∀ j < 64, (mask (par n M gw perm) w).getMsbD j = true → 64 * w + j < n := by
      intro j hj h
      rw [mask_bits _ w hj] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    have e : lim2 (par n M gw perm) w = min n (64 * w + 64) := rfl
    rw [e] at hne hT hF
    split at hne
    · simp at hne
    · rename_i hbv
      rw [hbv] at hF
      exact rowsA_loop t ra R M g gw pp perm hb hperm w _ _ hw hwn (by omega) (by omega) hMw Q _ 0
        s3 (Nat.zero_le _) hs3 (by rw [hbv]; simp) ⟨fun h => by rw [hbv] at h; simp at h⟩
        ⟨fun _ st hst => hF.out rfl st hst⟩
    · rename_i hbv
      rw [hbv] at hT hF
      exact rowsA_loop t ra R M g gw pp perm hb hperm w _ _ hw hwn (by omega) (by omega) hMw Q _ 0
        s3 (Nat.zero_le _) hs3 (by rw [hbv]; simp)
        ⟨fun _ s4 hs4 => wnext_spec t ra _ (Sl t w) n M g pp w Q s4 hs4
          ⟨fun s5 hs5 => ih (w + 1) (Sl t w) s5 (by omega) hs5 hne hT hF⟩⟩
        ⟨fun h => by rw [hbv] at h; simp at h⟩

end

end Track3.Isautom.Ex
