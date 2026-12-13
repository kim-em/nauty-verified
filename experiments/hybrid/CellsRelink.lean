import CellsLoopB
import CellsBlocksD

/-!
# Relinking the fragments of a cell that split

`loop_relink` runs instructions 202-219: the scan over the fragments of the
cell `[cell1, cell2]` after it split, which links each nonsingleton fragment
other than the first into the cell list after `prev`, as the model's `relink`.
`loop_subend` is its inner search for the end of a fragment.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

/-- Once the scan has passed `cell2`, `relink` leaves `count` and `prev`. -/
theorem relink_past (P : Par) (ptn : Nat → Int) (cell1 cell2 : Nat) (next : Int) (k c1 pv : Nat)
    (cnt : Nat → Int) (h : cell2 < c1) : relink P ptn cell1 cell2 next k c1 pv cnt = (cnt, pv) := by
  cases k with
  | zero => rfl
  | succ k => simp only [relink]; rw [if_neg (by omega)]

theorem cellEnd_bounds (ptn : Nat → Int) (lv : Int) (n : Nat) (hlast : ptn (n - 1) ≤ lv) :
    ∀ (k j : Nat), j < n → n ≤ j + k + 1 → j ≤ cellEnd ptn lv k j ∧ cellEnd ptn lv k j < n := by
  intro k
  induction k with
  | zero => intro j hj _; simp [cellEnd]; exact hj
  | succ k ih =>
    intro j hj hk
    simp only [cellEnd]
    split
    · rename_i hp
      have : j ≠ n - 1 := fun e => by rw [← e] at hlast; omega
      have := ih (j + 1) (by omega) (by omega)
      omega
    · exact ⟨Nat.le_refl _, hj⟩

variable [Kraken.WellFormedLayout cells]

theorem loop_subend (PT : BitVec 64) (lv : BitVec 32) (ptn : Nat → Int) (n : Nat) (r0 : Reg64s)
    (z : RegZmms) (m : DataMem) (df : Bool) (Q : MachineState → Prop) (res : Nat) (hn : n < 2 ^ 31)
    (hrsi : r0.rsi.toBitVec = PT) (hrdx : r0.rdx.toBitVec = lv.setWidth 64)
    (hld : ∀ q < n, Mem.loadInt m (PT + BitVec.ofNat 64 (4 * q)) 4 =
      some ((BitVec.ofInt 32 (ptn q)).toNat : Int))
    (hrange : ∀ q < n, -2 ^ 31 ≤ ptn q ∧ ptn q < 2 ^ 31) (hlast : ptn (n - 1) ≤ lv.toInt)
    (cont : ∀ d : MachineData, d.regs = { r0 with rcx := .ofBitVec (BitVec.ofNat 64 res) } →
      d.zmms = z → d.dmem = m → d.df = df → At 209 d Q) :
    ∀ (k j : Nat) (d : MachineData) (y : UInt64), j + k = n → j < n → cellEnd ptn lv.toInt k j = res →
      y.toBitVec + 1#64 = BitVec.ofNat 64 j →
      d.regs = { r0 with rcx := y } → d.zmms = z → d.dmem = m → d.df = df →
      At 205 d Q := by
  intro k
  induction k with
  | zero => intro j d y hk hj; omega
  | succ k ih =>
    intro j d y hk hj hres hy hd hz hm hdf
    obtain ⟨hr1, hr2⟩ := hrange j hj
    have hp := toInt_ofInt32 (ptn j) hr1 hr2
    refine At.seq (blk_subend d PT j lv (BitVec.ofInt 32 (ptn j)) (by rw [hd]; exact hrsi)
      (by rw [hd]; exact hy) (by rw [hd]; exact hrdx) (by rw [hm]; exact hld j hj)) ?_
    intro d' hr' hz' hm' hdf'
    rw [hp]
    simp only [cellEnd] at hres
    by_cases hc : lv.toInt < ptn j
    · rw [if_pos hc]
      rw [if_pos hc] at hres
      have hj2 : j + 1 < n := by
        have : j ≠ n - 1 := fun e => by rw [← e] at hlast; omega
        omega
      exact ih (j + 1) d' (.ofBitVec (BitVec.ofNat 64 j)) (by omega) hj2 hres
        (by rw [UInt64.toBitVec_ofBitVec, BitVec.ofNat_add]) (by rw [hr', hd])
        (by rw [hz', hz]) (by rw [hm', hm]) (by rw [hdf', hdf])
    · rw [if_neg hc]
      rw [if_neg hc] at hres
      subst hres
      exact cont d' (by rw [hr', hd]) (by rw [hz', hz]) (by rw [hm', hm]) (by rw [hdf', hdf])

theorem load_ptn {E : Ctx} {lc : Nat} (h : E.Ok lc) {st : St} {m : DataMem} (hm : E.Img st m) (q : Nat)
    (hq : q < E.P.n) :
    Mem.loadInt m (E.ptn + BitVec.ofNat 64 (4 * q)) 4 = some ((BitVec.ofInt 32 (st.ptn q)).toNat : Int) := by
  rw [toNat_ofInt32]
  exact h.load_int hm 1 (by simp [Ctx.regions]) st.ptn rfl q (by show 4 * q + 4 ≤ 4 * E.P.n; omega)

section relink

variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool)
  (Q : MachineState → Prop) (cell1 cell2 : Nat) (X : BitVec 64) (next : Int)
  (hc2 : cell2 < E.P.n) (hcl : cell1 < E.P.n) (hptn : ∀ j < E.P.n, -2 ^ 31 ≤ S.ptn j ∧ S.ptn j < 2 ^ 31)
  (hlast : S.ptn (E.P.n - 1) ≤ E.P.level)
  (hX : X.setWidth 32 = BitVec.ofInt 32 next)
  (hrax : r0.rax.toBitVec = X) (hrsi : r0.rsi.toBitVec = E.ptn)
  (hrdx : r0.rdx.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
  (hr9 : r0.r9.toBitVec = BitVec.ofNat 64 cell2) (hr14 : r0.r14.toBitVec = BitVec.ofNat 64 cell1)
  (hrbx : r0.rbx.toBitVec = E.count)
include h hc2 hcl hptn hlast hX hrax hrsi hrdx hr9 hr14 hrbx

/-- Instructions 202-219, with at most `k` fragments left. -/
theorem loop_relink (res : (Nat → Int) × Nat)
    (cont : ∀ (d : MachineData) (y w : UInt64),
      d.regs = { r0 with rcx := y, r8 := w, r12 := .ofBitVec (BitVec.ofNat 64 res.2) } →
      d.zmms = z → d.df = df → E.Img { S with count := res.1 } d.dmem → At 220 d Q) :
    ∀ (k c1 pv : Nat) (cnt : Nat → Int) (d : MachineData) (y : UInt64),
      c1 ≤ cell2 → cell2 + 1 - c1 ≤ k → pv < E.P.n →
      relink E.P S.ptn cell1 cell2 next k c1 pv cnt = res →
      d.regs = { r0 with
        rcx := y, r8 := .ofBitVec (BitVec.ofNat 64 c1), r12 := .ofBitVec (BitVec.ofNat 64 pv) } →
      d.zmms = z → d.df = df → E.Img { S with count := cnt } d.dmem → At 202 d Q := by
  have hn31 := h.n_lt
  have hlv := toInt_ofInt32 E.P.level h.level.1 h.level.2
  intro k
  induction k with
  | zero => intro c1 pv cnt d y hc1 hk; omega
  | succ k ih =>
    intro c1 pv cnt d y hc1 hk hpv hres hd hz hdf himg
    have hb := cellEnd_bounds S.ptn E.P.level E.P.n hlast (E.P.n - c1) c1 (by omega) (by omega)
    generalize hc2e : cellEnd S.ptn E.P.level (E.P.n - c1) c1 = c2 at hb
    have hres' := hres
    simp only [relink] at hres'
    rw [if_pos hc1, hc2e] at hres'
    have e8d : d.regs.r8.toBitVec = BitVec.ofNat 64 c1 := by rw [hd]
    refine At.seq (blk_sub d) ?_
    intro d1 hr1 hz1 hm1 hdf1
    refine loop_subend E.ptn (BitVec.ofInt 32 E.P.level) S.ptn E.P.n
      { r0 with r8 := .ofBitVec (BitVec.ofNat 64 c1), r12 := .ofBitVec (BitVec.ofNat 64 pv) }
      d.zmms d.dmem d.df Q c2 hn31 hrsi hrdx (fun q hq => load_ptn h himg q hq) hptn (by rw [hlv]; exact hlast)
      ?_ (E.P.n - c1) c1 d1 (.ofBitVec (d.regs.r8.toBitVec - 1#64)) (by omega) (by omega)
      (by rw [hlv]; exact hc2e) (by rw [UInt64.toBitVec_ofBitVec, e8d]; exact BitVec.sub_add_cancel _ _) (by rw [hr1, hd]) hz1 hm1 hdf1
    intro d2 hr2 hz2 hm2 hdf2
    have e8 : d2.regs.r8.toBitVec = BitVec.ofNat 64 c1 := by rw [hr2]
    have ecx : d2.regs.rcx.toBitVec = BitVec.ofNat 64 c2 := by rw [hr2]
    -- after the link step (or none), at 215
    have tail : ∀ (d3 : MachineData) (pv' : Nat) (cnt' : Nat → Int), pv' < E.P.n →
        relink E.P S.ptn cell1 cell2 next k (c2 + 1) pv' cnt' = res →
        d3.regs = { r0 with
          rcx := .ofBitVec (BitVec.ofNat 64 c2), r8 := .ofBitVec (BitVec.ofNat 64 c1),
          r12 := .ofBitVec (BitVec.ofNat 64 pv') } →
        d3.zmms = z → d3.df = df → E.Img { S with count := cnt' } d3.dmem → At 216 d3 Q := by
      intro d3 pv' cnt' hpv' hr3 e3 hz3 hdf3 himg3
      refine At.seq (blk_subnext d3 c2 cell2 (by omega) (by omega) (by rw [e3]) (by rw [e3]; exact hr9)) ?_
      intro d4 hr4 hz4 hm4 hdf4
      by_cases hn : c2 + 1 ≤ cell2
      · rw [if_pos hn]
        exact ih (c2 + 1) pv' cnt' d4 (.ofBitVec (BitVec.ofNat 64 c2)) hn (by omega) hpv' hr3
          (by rw [hr4, e3]) (by rw [hz4, hz3]) (by rw [hdf4, hdf3]) (by rw [hm4]; exact himg3)
      · rw [if_neg hn]
        rw [relink_past _ _ _ _ _ _ _ _ _ (by omega)] at hr3
        subst hr3
        exact cont d4 _ _ (by rw [hr4, e3]) (by rw [hz4, hz3]) (by rw [hdf4, hdf3]) (by rw [hm4]; exact himg3)
    refine At.seq (blk_subt1 d2 c1 c2 (by omega) (by omega) e8 ecx) ?_
    intro d3 hr3 hz3 hm3 hdf3
    by_cases h12 : c1 = c2
    · rw [if_pos h12]
      rw [if_neg (by omega)] at hres'
      exact tail d3 pv cnt hpv hres' (by rw [hr3, hr2]) (by rw [hz3, hz2, hz]) (by rw [hdf3, hdf2, hdf])
        (by rw [hm3, hm2]; exact himg)
    rw [if_neg h12]
    refine At.seq (blk_subt2 d3 c1 cell1 (by omega) (by omega) (by rw [hr3]; exact e8)
      (by rw [hr3, hr2]; exact hr14)) ?_
    intro d4 hr4 hz4 hm4 hdf4
    by_cases h11 : c1 = cell1
    · rw [if_pos h11]
      rw [if_neg (by omega)] at hres'
      exact tail d4 pv cnt hpv hres' (by rw [hr4, hr3, hr2]) (by rw [hz4, hz3, hz2, hz])
        (by rw [hdf4, hdf3, hdf2, hdf]) (by rw [hm4, hm3, hm2]; exact himg)
    rw [if_neg h11]
    rw [if_pos ⟨h12, h11⟩] at hres'
    have hl1 : Mem.loadInt d4.dmem (E.count + BitVec.ofNat 64 (4 * c1)) 4 = some (cnt c1 % 2 ^ 32) := by
      rw [hm4, hm3, hm2]
      exact h.load_int himg 3 (by simp [Ctx.regions]) cnt rfl c1 (by simp [Ctx.regions]; omega)
    have himg1 : E.Img { S with count := upd cnt c1 next }
        (Mem.storeInt d4.dmem (E.count + BitVec.ofNat 64 (4 * c1)) 4 (BitVec.ofInt 32 next).toInt) := by
      rw [hm4, hm3, hm2]
      exact h.store_int himg 3 (by simp [Ctx.regions]) cnt rfl c1 (by simp [Ctx.regions]; omega) next _ rfl
    have hl2 : Mem.loadInt (Mem.storeInt d4.dmem (E.count + BitVec.ofNat 64 (4 * c1)) 4
        (BitVec.ofInt 32 next).toInt) (E.count + BitVec.ofNat 64 (4 * pv)) 4 =
        some (upd cnt c1 next pv % 2 ^ 32) :=
      h.load_int himg1 3 (by simp [Ctx.regions]) _ rfl pv (by simp [Ctx.regions]; omega)
    refine At.seq (blk_link1 d4 E.count X c1 (by rw [hr4, hr3, hr2]; exact hrbx)
      (by rw [hr4, hr3]; exact e8) (by rw [hr4, hr3, hr2]; exact hrax) (by rw [hl1]; rfl)) ?_
    intro d5 hr5 hz5 hm5 hdf5
    refine At.seq (blk_link2 d5 E.count c1 pv (by omega) (by rw [hr5, hr4, hr3, hr2]; exact hrbx)
      (by rw [hr5, hr4, hr3]; exact e8) (by rw [hr5, hr4, hr3, hr2]) (by rw [hm5, hX, hl2]; rfl)) ?_
    intro d6 hr6 hz6 hm6 hdf6
    have himg2 := h.store_int himg1 3 (by simp [Ctx.regions]) _ rfl pv (by simp [Ctx.regions]; omega) (c1 : Int)
      { S with count := upd (upd cnt c1 next) pv c1 } rfl
    rw [BitVec.ofInt_natCast] at himg2
    exact tail d6 c1 _ (by omega) hres' (by rw [hr6, hr5, hr4, hr3, hr2]) (by rw [hz6, hz5, hz4, hz3, hz2, hz])
      (by rw [hdf6, hdf5, hdf4, hdf3, hdf2, hdf]) (by rw [hm6, hm5, hX]; exact himg2)

end relink

end NautyVerified.Hybrid.CellsAsm
