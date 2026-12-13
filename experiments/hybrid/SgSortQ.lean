import SgPart

/-!
# `sortindirect`'s pivot (instructions 550-674)
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem med3_cases (a b c : Int) : med3 a b c = a ∨ med3 a b c = b ∨ med3 a b c = c := by
  unfold med3; by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : c ≤ a <;> by_cases h4 : a ≤ c <;>
    by_cases h5 : c ≤ b <;> simp [h1, h2, h3, h4, h5]

theorem med3_inInt {a b c : Int} (ha : NautyVerified.Word.InInt a) (hb : NautyVerified.Word.InInt b)
    (hc : NautyVerified.Word.InInt c) : NautyVerified.Word.InInt (med3 a b c) := by
  rcases med3_cases a b c with e | e | e <;> rw [e] <;> assumption

theorem m3_ofInt {a b c : Int} (ha : NautyVerified.Word.InInt a) (hb : NautyVerified.Word.InInt b)
    (hc : NautyVerified.Word.InInt c) :
    m3 (BitVec.ofInt 32 a) (BitVec.ofInt 32 b) (BitVec.ofInt 32 c) = BitVec.ofInt 32 (med3 a b c) := by
  unfold m3 med3; rw [i32_toInt ha, i32_toInt hb, i32_toInt hc]; by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : c ≤ a <;> by_cases h4 : a ≤ c <;>
    by_cases h5 : c ≤ b <;> simp [h1, h2, h3, h4, h5]

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- The pivot (instruction 550) to the partition's setup (instruction 675), `v` in `esi`. -/
theorem blk_piv (S : St) (r0 : Reg64s) (Q : MachineState → Prop) (x0 nn : Nat) (hnn : 11 ≤ nn)
    (hs : x0 + nn ≤ E.P.n)
    (hr9 : r0.r9.toBitVec = E.lab + BitVec.ofNat 64 (4 * x0)) (hr11 : r0.r11.toBitVec = E.hits)
    (hr12 : r0.r12.toBitVec = BitVec.ofNat 64 nn)
    (hhits : ∀ i, NautyVerified.Word.InInt (S.hits i)) (hL : Proofs.RefineSg.LabOK E.P.n S.lab)
    (d : MachineData) (hd : d.regs = r0) (himg : E.Img S d.dmem)
    (cont : ∀ d' : MachineData, (∃ a b c e g, d'.regs =
        { r0 with rax := a, rbx := b, rcx := c, rdx := e, rbp := g,
                  rsi := .ofBitVec ((BitVec.ofInt 32 (pivot S.hits S.lab x0 nn)).setWidth 64) }) →
      d'.zmms = d.zmms → d'.df = d.df → d'.dmem = d.dmem → At 675 d' Q) :
    At 550 d Q := by
  have hn := h.n_lt
  have hy : ∀ i, i < nn → (S.lab (x0 + i)).toNat < 2 ^ 31 := fun i hi => by
    have := hL.1 (x0 + i) (by omega); omega
  have hl : ∀ i, i < nn → Mem.loadInt d.dmem (r0.r9.toBitVec + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofNat 32 (S.lab (x0 + i)).toNat).toNat : Int) := fun i hi => by
    have := hL.1 (x0 + i) (by omega)
    rw [hr9]; exact h.ld_labN himg x0 i (by omega) _ (by omega) (by omega)
  have hw : ∀ i, i < nn → Mem.loadInt d.dmem (E.hits + BitVec.ofNat 64 (4 * (S.lab (x0 + i)).toNat)) 4 =
      some ((BitVec.ofInt 32 (S.hits (S.lab (x0 + i)).toNat)).toNat : Int) := fun i hi => by
    have := hL.1 (x0 + i) (by omega)
    exact h.ld_hitsW himg _ (by omega)
  refine At.seq (blk_pv d nn (by omega) (by rw [hd]; exact hr12)) fun d1 r1 z1 m1 df1 => ?_
  by_cases hlt : nn < 320
  · rw [if_pos hlt]
    refine At.seq (blk_ld3a d1 r0.r9.toBitVec E.hits nn _ _ _ _ _ _ (by omega) (by omega) (hy 0 (by omega)) (hy (nn / 2) (by omega))
      (hy (nn - 1) (by omega)) (by rw [r1, hd]) (by rw [r1, hd]; exact hr11) (by rw [r1, hd]; exact hr12)
      (by rw [m1]; exact hl 0 (by omega)) (by rw [m1]; exact hw 0 (by omega))
      (by rw [m1]; exact hl (nn / 2) (by omega)) (by rw [m1]; exact hw (nn / 2) (by omega))
      (by rw [m1]; exact hl (nn - 1) (by omega)) (by rw [m1]; exact hw (nn - 1) (by omega)))
      fun d2 r2 z2 m2 df2 => ?_
    refine At.seq (blk_m3a d2 _ _ _ (by rw [r2]) (by rw [r2]) (by rw [r2])) fun d3 r3 z3 m3' df3 => ?_
    refine cont d3 ⟨_, _, _, r0.rdx, r0.rbp, by
      rw [r3, r2, r1, hd, m3_ofInt (hhits _) (hhits _) (hhits _)]
      simp only [pivot, if_pos hlt, Nat.add_zero]; rfl⟩ (by rw [z3, z2, z1]) (by rw [df3, df2, df1])
      (by rw [m3', m2, m1])
  · rw [if_neg hlt]
    refine At.seq (blk_ld3b d1 r0.r9.toBitVec E.hits _ _ _ _ _ _ (hy 0 (by omega)) (hy 1 (by omega))
      (hy 2 (by omega)) (by rw [r1, hd]) (by rw [r1, hd]; exact hr11)
      (by rw [m1]; exact hl 0 (by omega)) (by rw [m1]; exact hw 0 (by omega))
      (by rw [m1]; exact hl 1 (by omega)) (by rw [m1]; exact hw 1 (by omega))
      (by rw [m1]; exact hl 2 (by omega)) (by rw [m1]; exact hw 2 (by omega)))
      fun d2 r2 z2 m2 df2 => ?_
    refine At.seq (blk_m3b d2 _ _ _ (by rw [r2]) (by rw [r2]) (by rw [r2])) fun d3 r3 z3 m3' df3 => ?_
    refine At.seq (blk_ld3c d3 r0.r9.toBitVec E.hits nn _ _ _ _ _ _ _ (by omega) (by omega) (hy (nn / 2 - 1) (by omega))
      (hy (nn / 2) (by omega)) (hy (nn / 2 + 1) (by omega)) (by rw [r3, r2, r1, hd])
      (by rw [r3, r2, r1, hd]; exact hr11) (by rw [r3, r2, r1, hd]; exact hr12) (by rw [r3])
      (by rw [m3', m2, m1]; exact hl (nn / 2 - 1) (by omega)) (by rw [m3', m2, m1]; exact hw (nn / 2 - 1) (by omega))
      (by rw [m3', m2, m1]; exact hl (nn / 2) (by omega)) (by rw [m3', m2, m1]; exact hw (nn / 2) (by omega))
      (by rw [m3', m2, m1]; exact hl (nn / 2 + 1) (by omega)) (by rw [m3', m2, m1]; exact hw (nn / 2 + 1) (by omega)))
      fun d4 r4 z4 m4 df4 => ?_
    refine At.seq (blk_m3c d4 _ _ _ (by rw [r4]) (by rw [r4]) (by rw [r4])) fun d5 r5 z5 m5 df5 => ?_
    refine At.seq (blk_ld3d d5 r0.r9.toBitVec E.hits nn _ _ _ _ _ _ _ (by omega) (by omega) (hy (nn - 3) (by omega))
      (hy (nn - 2) (by omega)) (hy (nn - 1) (by omega)) (by rw [r5, r4, r3, r2, r1, hd])
      (by rw [r5, r4, r3, r2, r1, hd]; exact hr11) (by rw [r5, r4, r3, r2, r1, hd]; exact hr12) (by rw [r5])
      (by rw [m5, m4, m3', m2, m1]; exact hl (nn - 3) (by omega))
      (by rw [m5, m4, m3', m2, m1]; exact hw (nn - 3) (by omega))
      (by rw [m5, m4, m3', m2, m1]; exact hl (nn - 2) (by omega))
      (by rw [m5, m4, m3', m2, m1]; exact hw (nn - 2) (by omega))
      (by rw [m5, m4, m3', m2, m1]; exact hl (nn - 1) (by omega))
      (by rw [m5, m4, m3', m2, m1]; exact hw (nn - 1) (by omega)))
      fun d6 r6 z6 m6 df6 => ?_
    refine At.seq (blk_m3d d6 _ _ _ (by rw [r6]) (by rw [r6]) (by rw [r6])) fun d7 r7 z7 m7 df7 => ?_
    refine At.seq (blk_m3e d7 _ _ _ (by rw [r7, r6, r5, r4]) (by rw [r7, r6]) (by rw [r7])) fun d8 r8 z8 m8 df8 => ?_
    refine cont d8 ⟨_, _, _, _, _, by
      rw [r8, r7, r6, r5, r4, r3, r2, r1, hd]
      simp only [m3_ofInt (hhits _) (hhits _) (hhits _)]
      rw [m3_ofInt (med3_inInt (hhits _) (hhits _) (hhits _)) (med3_inInt (hhits _) (hhits _) (hhits _))
        (med3_inInt (hhits _) (hhits _) (hhits _))]
      simp only [pivot, if_neg hlt, Nat.add_zero]
      rfl⟩ (by rw [z8, z7, z6, z5, z4, z3, z2, z1])
      (by rw [df8, df7, df6, df5, df4, df3, df2, df1]) (by rw [m8, m7, m6, m5, m4, m3', m2, m1])

end

end NautyVerified.Hybrid.SgAsm
