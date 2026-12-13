import SgHitsN
import SgBlocksG

/-!
# The trivial division: `.Lsorted` (the `MASH` of `hitcells`) through `.Ltd` back to `.Lmain`

`loop_tdl` is `trivScan`, `loop_tdr` is `trivBack`, `cell_td` one hit cell (`trivCell`),
`loop_td` the loop over `hcl` (`divide`), and `part_tdiv` the part lemma of `SgParts`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

/-- A small `lab` value as the loaded word. -/
theorem nat_word (y : Nat) (hy : y < 2 ^ 31) : ((y : Int) % 2 ^ 32) = ((BitVec.ofNat 32 y).toNat : Int) := by
  rw [toNat_ofNat32 _ (by omega)]; omega

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

theorem Ctx.Ok.store_lab {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with lab := upd s.lab i x }
      (Mem.storeInt m (E.lab + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 0 (by simp [Ctx.regions]) s.lab rfl i (by simp [Ctx.regions]; omega) x _ rfl

theorem Ctx.Ok.store_ptn {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with ptn := upd s.ptn i x }
      (Mem.storeInt m (E.ptn + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 1 (by simp [Ctx.regions]) s.ptn rfl i (by simp [Ctx.regions]; omega) x _ rfl

theorem Ctx.Ok.store_cst {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with cst := upd s.cst i x }
      (Mem.storeInt m (E.cst + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 3 (by simp [Ctx.regions]) s.cst rfl i (by simp [Ctx.regions]; omega) x _ rfl

theorem Ctx.Ok.load_act {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.act + BitVec.ofNat 64 (4 * i)) 4 = some (s.act i % 2 ^ 32) :=
  h.load_int hm 4 (by simp [Ctx.regions]) s.act rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.store_act {s : St} {m : DataMem} (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with act := upd s.act i x }
      (Mem.storeInt m (E.act + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 4 (by simp [Ctx.regions]) s.act rfl i (by simp [Ctx.regions]; omega) x _ rfl

/-- `.Ltdl`: `trivScan` from `j`, with `lab` and `hits` the scan's state. -/
theorem loop_tdl (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
    (hr8 : r0.r8.toBitVec = E.lab) (hr9 : r0.r9.toBitVec = E.ptn) (hr11 : r0.r11.toBitVec = E.hits)
    (hr13 : r0.r13.toBitVec = E.vm2) (hr14 : r0.r14.toBitVec = (BitVec.ofInt 32 S.mv2).setWidth 64)
    (hr15 : r0.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
    (hmv2 : 1 ≤ S.mv2 ∧ S.mv2 ≤ 32000) (hvm2 : ∀ i, I16 (S.vm2 i)) (hptn : ∀ i < E.P.n, I32 (S.ptn i))
    (hlast : S.ptn (E.P.n - 1) ≤ E.P.level)
    (R : ((Nat → Int) × (Nat → Int) × Nat × Nat) × Nat)
    (cont : ∀ d : MachineData, (∃ a : UInt64, d.regs = { r0 with
        rax := a, rcx := .ofBitVec (BitVec.ofNat 64 R.2), rdx := .ofBitVec (BitVec.ofNat 64 R.1.2.2.1),
        rsi := .ofBitVec (BitVec.ofNat 64 R.1.2.2.2) }) → d.zmms = z → d.df = df →
      E.Img { S with lab := R.1.1, hits := R.1.2.1 } d.dmem → At 281 d Q) :
    ∀ f j (lab hits : Nat → Int) (v2 k : Nat) (d : MachineData), j < E.P.n → E.P.n - j ≤ f → v2 + k = j →
      (∀ i < E.P.n, 0 ≤ lab i ∧ lab i < E.P.n) →
      trivScan E.P S.ptn S.vm2 S.mv2 f j (lab, hits, v2, k) = R →
      (∃ a : UInt64, d.regs = { r0 with
        rax := a, rcx := .ofBitVec (BitVec.ofNat 64 j), rdx := .ofBitVec (BitVec.ofNat 64 v2),
        rsi := .ofBitVec (BitVec.ofNat 64 k) }) → d.zmms = z →
      d.df = df → E.Img { S with lab, hits } d.dmem → At 265 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  have hv2sz := h.vm2_le
  intro f
  induction f with
  | zero => intro j _ _ _ _ _ hj hf; omega
  | succ f ih =>
    intro j lab hits v2 k d hj hf hvk hlab hR ⟨a, hd⟩ hz hdf himg
    obtain ⟨l0, l1⟩ := hlab j hj
    generalize hx : (lab j).toNat = x
    have hxn : x < E.P.n := by omega
    have hxe : lab j = (x : Int) := by omega
    have hl := h.load_lab himg j hj
    simp only [] at hl
    rw [hxe, nat_word x (by omega)] at hl
    have hu := h.load_vm2 himg x (by omega)
    simp only [] at hu
    rw [← toNat_ofInt16] at hu
    refine At.seq (blk_tdl d E.lab E.vm2 j x (BitVec.ofInt 32 S.mv2) (BitVec.ofInt 16 (S.vm2 x)) (by omega)
      (by omega) (by rw [hd]; exact hr8) (by rw [hd]) (by rw [hd]; exact hr13) (by rw [hd]; exact hr14) hl hu)
      fun d1 r1 z1 m1 df1 => ?_
    rw [sw16_ofInt]
    have hiff := ofInt16_inj (S.vm2 x) S.mv2 (hvm2 x) ⟨by omega, by omega⟩
    simp only [trivScan] at hR
    obtain ⟨p0, p1⟩ := hptn j hj
    have hxe' : (lab j).toNat = x := hx
    by_cases hm : S.vm2 x = S.mv2
    · rw [if_pos (hiff.mpr hm)]
      rw [hxe', if_pos hm] at hR
      have hk : k < E.P.n := by omega
      have himg1 := h.store_hits himg k hk (lab j)
      have hp := h.load_ptn himg1 j hj
      simp only [] at hp
      rw [← toNat_ofInt32] at hp
      rw [hxe, BitVec.ofInt_natCast] at himg1 hp
      have hmk := h.load_hits himg k hk
      rw [← m1] at hmk himg1 hp
      refine At.seq (blk_tdhit d1 E.hits E.ptn x k j (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (S.ptn j))
        (by omega) (by omega) (by omega) (by rw [r1]) (by rw [r1, hd]; exact hr11) (by rw [r1, hd])
        (by rw [r1, hd]) (by rw [r1, hd]; exact hr9) (by rw [r1, hd]; exact hr15) (by rw [hmk]; rfl) hp)
        fun d2 r2 z2 m2 df2 => ?_
      rw [toInt_ofInt32 _ hlv.1 hlv.2, toInt_ofInt32 _ p0 p1]
      have himg2 : E.Img { S with lab, hits := upd hits k (lab j) } d2.dmem := by
        rw [m2, hxe, ← BitVec.ofInt_natCast]; exact himg1
      by_cases hlt : E.P.level < S.ptn j
      · rw [if_pos hlt]
        rw [if_pos hlt] at hR
        have hj1 : j + 1 < E.P.n := by
          by_cases e : j = E.P.n - 1
          · rw [e] at hlt; omega
          · omega
        exact ih (j + 1) lab _ v2 (k + 1) d2 hj1 (by omega) (by omega) hlab hR
          ⟨_, by rw [r2, r1, hd]⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) himg2
      · rw [if_neg hlt]
        rw [if_neg hlt] at hR
        subst hR
        exact cont d2 ⟨_, by rw [r2, r1, hd]⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) himg2
    · rw [if_neg (fun e => hm (hiff.mp e))]
      rw [hxe', if_neg hm] at hR
      have hv2n : v2 < E.P.n := by omega
      have himg1 := h.store_lab himg v2 hv2n (lab j)
      have hp := h.load_ptn himg1 j hj
      simp only [] at hp
      rw [← toNat_ofInt32] at hp
      rw [hxe, BitVec.ofInt_natCast] at himg1 hp
      have hmv := h.load_lab himg v2 hv2n
      rw [← m1] at hmv himg1 hp
      refine At.seq (blk_tdmiss d1 E.lab E.ptn x v2 j (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (S.ptn j))
        (by omega) (by omega) (by omega) (by rw [r1]) (by rw [r1, hd]; exact hr8) (by rw [r1, hd])
        (by rw [r1, hd]) (by rw [r1, hd]; exact hr9) (by rw [r1, hd]; exact hr15) (by rw [hmv]; rfl) hp)
        fun d2 r2 z2 m2 df2 => ?_
      rw [toInt_ofInt32 _ hlv.1 hlv.2, toInt_ofInt32 _ p0 p1]
      have himg2 : E.Img { S with lab := upd lab v2 (lab j), hits } d2.dmem := by
        rw [m2, hxe, ← BitVec.ofInt_natCast]; exact himg1
      have hlab2 : ∀ i < E.P.n, 0 ≤ upd lab v2 (lab j) i ∧ upd lab v2 (lab j) i < E.P.n := by
        intro i hi; simp only [upd]; split
        · exact ⟨l0, l1⟩
        · exact hlab i hi
      by_cases hlt : E.P.level < S.ptn j
      · rw [if_pos hlt]
        rw [if_pos hlt] at hR
        have hj1 : j + 1 < E.P.n := by
          by_cases e : j = E.P.n - 1
          · rw [e] at hlt; omega
          · omega
        exact ih (j + 1) _ hits (v2 + 1) k d2 hj1 (by omega) (by omega) hlab2 hR
          ⟨_, by rw [r2, r1, hd]⟩ (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) himg2
      · rw [if_neg hlt]
        rw [if_neg hlt] at hR
        subst hR
        refine At.seq (blk_tdj d2) fun d3 r3 z3 m3 df3 => ?_
        exact cont d3 ⟨_, by rw [r3, r2, r1, hd]⟩ (by rw [z3, z2, z1, hz]) (by rw [df3, df2, df1, hdf])
          (by rw [m3]; exact himg2)

/-- `.Ltdr`: `trivBack`, the hit members back after the others, `cst` set to `v2`. -/
theorem loop_tdr (S : St) (r0 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop) (v2 : Nat)
    (hr8 : r0.r8.toBitVec = E.lab) (hr10 : r0.r10.toBitVec = E.cst) (hr11 : r0.r11.toBitVec = E.hits)
    (hrdx : r0.rdx.toBitVec = BitVec.ofNat 64 v2) (hv2 : v2 ≤ E.P.n)
    (R : (Nat → Int) × (Nat → Int)) (V3 : Nat) (hV3 : V3 ≤ E.P.n)
    (cont : ∀ d : MachineData, (∃ a b : UInt64, d.regs = { r0 with
        rax := a, rsi := b, rcx := .ofBitVec (BitVec.ofNat 64 V3) }) → d.zmms = z → d.df = df →
      E.Img { S with lab := R.1, cst := R.2 } d.dmem → At 295 d Q) :
    ∀ k v3 (lab cst : Nat → Int) (d : MachineData), v3 + k = V3 →
      (∀ i < k, 0 ≤ S.hits i ∧ S.hits i < E.P.n) → trivBack S.hits v2 k v3 (lab, cst) = R →
      (∃ a : UInt64, d.regs = { r0 with
        rax := a, rsi := .ofBitVec (BitVec.ofNat 64 k), rcx := .ofBitVec (BitVec.ofNat 64 v3) }) → d.zmms = z → d.df = df →
      E.Img { S with lab, cst } d.dmem → At 292 d Q := by
  have hn := h.n_lt
  intro k
  induction k with
  | zero =>
    intro v3 lab cst d hv3 _ hR ⟨a, hd⟩ hz hdf himg
    simp only [trivBack] at hR
    subst hR
    obtain rfl : v3 = V3 := by omega
    refine At.seq (blk_tdrt0 d (by rw [hd])) fun d1 r1 z1 m1 df1 => ?_
    exact cont d1 ⟨_, _, by rw [r1, hd]⟩ (by rw [z1, hz]) (by rw [df1, hdf])
      (by rw [m1]; exact himg)
  | succ k ih =>
    intro v3 lab cst d hv3 hh hR ⟨a, hd⟩ hz hdf himg
    refine At.seq (blk_tdrt d (k + 1) (by omega) (by omega) (by rw [hd])) fun d1 r1 z1 m1 df1 => ?_
    simp only [Nat.add_sub_cancel] at r1
    obtain ⟨x0, x1⟩ := hh k (by omega)
    generalize hx : (S.hits k).toNat = x
    have hxn : x < E.P.n := by omega
    have hxe : S.hits k = (x : Int) := by omega
    have hk : k < E.P.n := by omega
    have hl := h.load_hits himg k hk
    simp only [] at hl
    rw [hxe, nat_word x (by omega)] at hl
    have himg1 := h.store_cst himg x hxn (v2 : Int)
    have hv3n : v3 < E.P.n := by omega
    have hm2 := h.load_lab himg1 v3 hv3n
    have himg2 := h.store_lab himg1 v3 hv3n (x : Int)
    rw [BitVec.ofInt_natCast] at himg1 himg2 hm2
    rw [← m1] at hl himg2 hm2
    have hm1 := h.load_cst himg x hxn
    rw [← m1] at hm1
    refine At.seq (blk_tdr d1 E.hits E.cst E.lab k x v2 v3 (by omega) (by omega) (by omega) (by omega)
      (by rw [r1, hd]; exact hr11) (by rw [r1, hd]) (by rw [r1, hd]; exact hr10) (by rw [r1, hd]; exact hrdx)
      (by rw [r1, hd]; exact hr8) (by rw [r1, hd]) hl (by rw [hm1]; rfl) (by rw [hm2]; rfl))
      fun d2 r2 z2 m2 df2 => ?_
    simp only [trivBack, hxe] at hR
    rw [Int.toNat_natCast] at hR
    refine ih (v3 + 1) _ _ d2 (by omega) (fun i hi => hh i (by omega)) hR ⟨_, by rw [r2, r1, hd]⟩
      (by rw [z2, z1, hz]) (by rw [df2, df1, hdf]) ?_
    rw [m2]
    exact himg2

end

end NautyVerified.Hybrid.SgAsm
