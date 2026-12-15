import SgSortP

/-!
# `sortindirect`'s main loop (instruction 572): `sortLoop`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem pushIf_le {st : Option ((Nat → Int) × Nat)} (hst : ∀ s t, st = some (s, t) → t ≤ 40) (o l : Int) :
    ∀ s t, pushIf st o l = some (s, t) → t ≤ 40 := by
  intro s t he
  rcases st with _ | ⟨s0, t0⟩
  · simp [pushIf] at he
  · have := hst s0 t0 rfl
    simp only [pushIf, push] at he
    split at he
    · split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he; omega
      · simp at he
    · simp only [Option.some.injEq, Prod.mk.injEq] at he; omega

theorem partStep_le {y : Nat → Int} {x0 nn : Nat} {lab stk : Nat → Int} {top : Nat}
    {r : (Nat → Int) × (Nat → Int) × Nat} (he : partStep y x0 nn lab stk top = some r) (ht : top ≤ 40) :
    r.2.2 ≤ 40 := by
  unfold partStep at he
  dsimp only at he
  have h0 : ∀ s t, some (stk, top) = some (s, t) → t ≤ 40 := fun s t e => by
    simp only [Option.some.injEq, Prod.mk.injEq] at e; omega
  have key : ∀ (st : Option ((Nat → Int) × Nat)) (f : (Nat → Int) × Nat → (Nat → Int) × (Nat → Int) × Nat),
      (∀ x, (f x).2.2 = x.2) → (∀ s t, st = some (s, t) → t ≤ 40) → Option.map f st = some r → r.2.2 ≤ 40 := by
    intro st f hf hst he
    rcases st with _ | ⟨s, t⟩
    · simp at he
    · simp only [Option.map_some, Option.some.injEq] at he
      subst he; rw [hf]; exact hst s t rfl
  refine key _ _ (fun x => rfl) ?_ he
  intro s t
  split
  · exact pushIf_le (pushIf_le h0 _ _) _ _ s t
  · exact pushIf_le (pushIf_le h0 _ _) _ _ s t

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `sortLoop` from the pop (instruction 572) to the fragments (instruction 850). -/
theorem loop_sort (S : St) (r0 : Reg64s) (z0 : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (hA : r0.rdi.toBitVec = E.A) (hr8 : r0.r8.toBitVec = E.lab) (hr11 : r0.r11.toBitVec = E.hits)
    (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i)) (R : (Nat → Int) × (Nat → Int))
    (cont : ∀ d : MachineData, d.regs.rdi = r0.rdi → d.regs.rsp = r0.rsp → d.regs.r8 = r0.r8 →
      d.regs.r11 = r0.r11 → (∃ a b, d.zmms = { z0 with zmm6 := a, zmm7 := b }) → d.df = df →
      E.Img { S with lab := R.1, stk := R.2 } d.dmem → At 850 d Q) :
    ∀ f (lab stk : Nat → Int) (top : Nat) (d : MachineData), Proofs.RefineSg.LabOK E.P.n lab →
      Proofs.RefineSg.StkOK E.P.n stk top → top ≤ 40 → sortLoop S.hits f (lab, stk, top) = some R →
      d.regs.rdi = r0.rdi → d.regs.rsp = r0.rsp → d.regs.r8 = r0.r8 → d.regs.r11 = r0.r11 →
      d.regs.r13.toBitVec = BitVec.ofNat 64 top → (∃ a b, d.zmms = { z0 with zmm6 := a, zmm7 := b }) →
      d.df = df → E.Img { S with lab, stk } d.dmem → At 572 d Q := by
  have hn := h.n_lt
  intro f
  induction f with
  | zero =>
    intro lab stk top d hL hS htop he hrdi hrsp hr8' hr11' hr13 hz hdf himg
    cases top with
    | zero =>
      simp only [sortLoop, Option.some.injEq] at he
      subst he
      refine At.seq (blk_pop0 d (by rw [hr13])) fun d1 r1 z1 m1 df1 => ?_
      exact cont d1 (by rw [r1, hrdi]) (by rw [r1, hrsp]) (by rw [r1, hr8']) (by rw [r1, hr11']) (by rw [z1]; exact hz)
        (by rw [df1, hdf]) (by rw [m1]; exact himg)
    | succ t => simp [sortLoop] at he
  | succ f ih =>
    intro lab stk top d hL hS htop he hrdi hrsp hr8' hr11' hr13 hz hdf himg
    cases top with
    | zero =>
      simp only [sortLoop, Option.some.injEq] at he
      subst he
      refine At.seq (blk_pop0 d (by rw [hr13])) fun d1 r1 z1 m1 df1 => ?_
      exact cont d1 (by rw [r1, hrdi]) (by rw [r1, hrsp]) (by rw [r1, hr8']) (by rw [r1, hr11']) (by rw [z1]; exact hz)
        (by rw [df1, hdf]) (by rw [m1]; exact himg)
    | succ t =>
      simp only [sortLoop] at he
      have hst := hS.1 t (by omega)
      have hS' : Proofs.RefineSg.StkOK E.P.n stk t := ⟨fun t' h' => hS.1 t' (by omega), hS.2⟩
      generalize hx0 : (stk (2 * t)).toNat = x0 at he
      generalize hnn : (stk (2 * t + 1)).toNat = nn at he
      have hs : x0 + nn ≤ E.P.n := by omega
      have h1 := h.ld_stk0 himg t (by omega) x0 (by show stk (2 * t) = _; omega) (by omega)
      have h2 := h.ld_stk1 himg t (by omega) nn (by show stk (2 * t + 1) = _; omega) (by omega)
      refine At.seq (blk_pop d E.A E.lab t x0 nn (by omega) (by omega) (by omega) (by rw [hrdi]; exact hA)
        (by rw [hr8']; exact hr8) hr13 h1 h2) fun d1 r1 z1 m1 df1 => ?_
      by_cases h11 : nn < 11
      · rw [if_pos h11]
        rw [if_pos h11] at he
        have hL1 := Proofs.RefineSg.insSort_ok hn S.hits hs nn 1 lab hL
        refine At.seq (blk_is0 d1) fun d2 r2 z2 m2 df2 => ?_
        by_cases h0 : nn = 0
        · subst h0
          refine At.seq (blk_isc d2 1 0 (by omega) (by omega) (by rw [r2]) (by rw [r2, r1])) fun d3 r3 z3 m3 df3 => ?_
          rw [if_pos (by omega)]
          simp only [insSort] at he
          exact ih lab stk t d3 hL hS' (by omega) he (by rw [r3, r2, r1, hrdi]) (by rw [r3, r2, r1, hrsp])
            (by rw [r3, r2, r1, hr8']) (by rw [r3, r2, r1, hr11']) (by rw [r3, r2, r1]) (by rw [z3, z2, z1]; exact hz)
            (by rw [df3, df2, df1, hdf]) (by rw [m3, m2, m1]; exact himg)
        refine loop_iss h { S with stk := stk } d1.regs d.zmms d.df Q x0 nn hs
          (by rw [r1]) (by rw [r1, hr11']; exact hr11) (by rw [r1]) hhits _ (fun d3 hd3 z3 df3 m3 => ?_)
          nn 1 lab d2 (by omega) (by omega) (by omega) hL rfl
          ⟨d1.regs.rax, d1.regs.rbx, d1.regs.rdx, d1.regs.rsi, by rw [r2]⟩ (by rw [z2, z1]) (by rw [df2, df1])
          (by rw [m2, m1]; exact himg)
        obtain ⟨a3, b3, c3, e3, g3, hd3⟩ := hd3
        exact ih _ stk t d3 hL1 hS' (by omega) he (by rw [hd3, r1, hrdi]) (by rw [hd3, r1, hrsp])
          (by rw [hd3, r1, hr8']) (by rw [hd3, r1, hr11']) (by rw [hd3, r1]) (by rw [z3]; exact hz)
          (by rw [df3, hdf]) m3
      · rw [if_neg h11]
        rw [if_neg h11] at he
        split at he
        · cases he
        rename_i st hst'
        obtain ⟨l', s', t'⟩ := st
        obtain ⟨g1, g2⟩ := Proofs.RefineSg.partStep_ok hn S.hits hs (by omega) hL hS' hst'
        have g3 := partStep_le hst' (by omega)
        obtain ⟨za, zb, hz⟩ := hz
        refine part_step h { S with lab, stk } d1.regs Q x0 nn t (by omega) hs (by rw [r1, hrdi]; exact hA)
          (by rw [r1]) (by rw [r1, hr11']; exact hr11) (by rw [r1]) (by rw [r1]) (by rw [r1]) hhits hL _ hst' d1 rfl
          (by rw [m1]; exact himg) fun d4 e1 e2 e3 e4 e5 e6 e7 e8 => ?_
        obtain ⟨a4, b4, hz4⟩ := e6
        exact ih l' s' t' d4 g1 g2 g3 he (by rw [e1, r1, hrdi]) (by rw [e2, r1, hrsp]) (by rw [e3, r1, hr8'])
          (by rw [e4, r1, hr11']) e5 ⟨a4, b4, by rw [hz4, z1, hz]⟩ (by rw [e7, df1, hdf]) e8

end

end NautyVerified.Hybrid.SgAsm
