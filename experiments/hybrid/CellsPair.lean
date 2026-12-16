import CellsEnds

/-!
# The pair and one-word member loops

In the pair mode (`Pair`, mode 2) the window holds two vertices `v1 < v2`, and `r11`, `r13`
point at their rows. With the graph symmetric (`Sym`), member `u` meets the window in bit `u`
of those rows (`rowCount_pair_sym`): `.Lpair` (instructions 324-343) adds the sign bits of
`row[u >> 6] << (u & 63)`. In the one-word mode (`wn = 1`, mode 3) `r13` holds the window word
and `.Lone1` (instructions 344-358) counts `row[wlo] & word` (`rowCount_one`).
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

variable [Kraken.WellFormedLayout cells]

/-! ## Blocks of the pair loop -/

omit [Kraken.WellFormedLayout cells] in
theorem ushr6_32 (u : Nat) (hu : u < 2 ^ 32) :
    (BitVec.ofNat 32 u).ushiftRight 6 = BitVec.ofNat 32 (u / 64) := by
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 32 u) >>> 6).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

omit [Kraken.WellFormedLayout cells] in
theorem cntcl (c : Nat) : (BitVec.setWidth 8 (BitVec.ofNat 64 c)).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64)]

omit [Kraken.WellFormedLayout cells] in
theorem add_msb (x y : Bool) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat) + BitVec.setWidth 32 (BitVec.ofNat 64 y.toNat)) =
      BitVec.ofNat 64 (x.toNat + y.toNat) := by
  cases x <;> cases y <;> decide

omit [Kraken.WellFormedLayout cells] in
theorem addr_add8 (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 (8 * y) = b + BitVec.ofNat 64 (8 * (x + y)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

omit [Kraken.WellFormedLayout cells] in
theorem addr_one (b : BitVec 64) (wlo K : Nat) :
    b + BitVec.ofNat 64 (8 * (wlo + 1)) + BitVec.ofNat 64 (8 * K) - 8#64 = b + BitVec.ofNat 64 (8 * (K + wlo)) := by
  rw [show 8 * (wlo + 1) = 8 * wlo + 8 by omega, BitVec.ofNat_add, show 8 * (K + wlo) = 8 * K + 8 * wlo by omega,
    BitVec.ofNat_add]
  bv_omega

set_option maxRecDepth 20000 in
/-- (copy `F`) `u = lab[i]`, `w = u >> 6`, the words `row1[w]` and `row2[w]`. -/
theorem blk_pwords_F (s : MachineData) (lab R1 R2 y1 y2 : BitVec 64) (i u : Nat) (hu : u < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr11 : s.regs.r11.toBitVec = R1) (hr13 : s.regs.r13.toBitVec = R2)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 u).toNat : Int))
    (hl1 : Mem.loadInt s.dmem (R1 + BitVec.ofNat 64 (8 * (u / 64))) 8 = some (y1.toNat : Int))
    (hl2 : Mem.loadInt s.dmem (R2 + BitVec.ofNat 64 (8 * (u / 64))) 8 = some (y2.toNat : Int)) :
    At 115 s (Post 121
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 u), rdx := .ofBitVec y2, rax := .ofBitVec y1 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      have e : BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.setWidth 64 (BitVec.ofNat 32 u))))).ushiftRight 6) = BitVec.ofNat 64 (u / 64) := by
        rw [setWidth_ofNat' u (by omega), setWidth_ofNat u (by omega), setWidth_ofNat' u (by omega),
          setWidth_ofNat u (by omega), ushr6_32 u (by omega), setWidth_ofNat' _ (by omega)]
      have e2 : BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.ofNat 64 u)))).ushiftRight 6) = BitVec.ofNat 64 (u / 64) := by
        rw [setWidth_ofNat u (by omega), setWidth_ofNat' u (by omega),
          setWidth_ofNat u (by omega), ushr6_32 u (by omega), setWidth_ofNat' _ (by omega)]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr11, e]; exact kread hl1
        kstep 1
        case hread => tactic => knorm [hr13, e]; exact kread hl2
        kstep 0
        tactic =>
          knorm [e, e2, setWidth_ofNat' u (by omega), ofInt_toNat]
          kfin

/-- (copy `F`) `row1[w] << (u & 63)` by `shl %cl`. -/
theorem blk_shla_F (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrax : s.regs.rax.toBitVec = y) :
    At 121 s (Post 122 { s.regs with rax := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrax, cntcl]
      have hlt : p % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize p % 64 = c at *
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
        kfin
      · simp only [show (c == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c = 1
            · simp only [show (c == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (c == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

/-- (copy `F`) `row2[w] << (u & 63)` by `shl %cl`. -/
theorem blk_shld_F (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrdx : s.regs.rdx.toBitVec = y) :
    At 122 s (Post 123 { s.regs with rdx := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrdx, cntcl]
      have hlt : p % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize p % 64 = c at *
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
        kfin
      · simp only [show (c == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c = 1
            · simp only [show (c == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (c == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

set_option maxRecDepth 20000 in
/-- (copy `F`) the two sign bits, added. -/
theorem blk_pmsb_F (s : MachineData) (a b : BitVec 64) (hrax : s.regs.rax.toBitVec = a)
    (hrdx : s.regs.rdx.toBitVec = b) :
    At 123 s (Post 126
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (a.msb.toNat + b.msb.toNat)), rdx := .ofBitVec (BitVec.ofNat 64 b.msb.toNat) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 1
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
            Kraken.Effects.All]
          intro f3 f4
          sym =>
            kstep 1
            tactic =>
              knorm [hrax, hrdx, shr63, add_msb]
              kfin

section countpair_F
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hcell2 hlab

/-- The count of a member in the pair mode (copy `F`). -/
theorem count_pair_F (hp : Pair E.P) (hs : Sym E.P)
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (pv1 E.P * E.P.m)))
    (hr13 : r1.r13.toBitVec = E.g + BitVec.ofNat 64 (8 * (pv2 E.P * E.P.m))) :
    CountBlk E st cell2 r1 z df (fun _ di => di = r1.rdi) 115 126 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hnle := h.n_le
  have hmlt := h.m_lt
  have h12 := pv1_lt_pv2 E.P hp
  have h2n := hp.2.2.2
  intro i cnt d Q a1 a2 a3 a4 X Y hi hK hd hz hdf himg cont
  have hi : i < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hi
  have hv : (st.lab i).toNat < E.P.n := by omega
  have hl : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofNat 32 (st.lab i).toNat).toNat : Int) := by
    have := h.load_int himg 0 (by simp [Ctx.regions]) st.lab rfl i (by simp [Ctx.regions]; omega)
    rw [toNat_ofNat32 _ (by omega)]
    refine this.trans ?_
    congr 1; omega
  generalize hu : (st.lab i).toNat = u at hv hl
  have hw : u / 64 < E.P.m := by omega
  have hrow : ∀ v < E.P.n, v * E.P.m + u / 64 < E.P.m * E.P.n := by
    intro v hv'
    have : v * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
      rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv'
    omega
  have hl1' : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (pv1 E.P * E.P.m)) + BitVec.ofNat 64 (8 * (u / 64))) 8 =
      some ((E.P.g (pv1 E.P * E.P.m + u / 64)).toNat : Int) := by
    rw [addr_add8]; exact h.load_g himg _ (hrow _ (by omega))
  have hl2' : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (pv2 E.P * E.P.m)) + BitVec.ofNat 64 (8 * (u / 64))) 8 =
      some ((E.P.g (pv2 E.P * E.P.m + u / 64)).toNat : Int) := by
    rw [addr_add8]; exact h.load_g himg _ (hrow _ h2n)
  refine At.seq (blk_pwords_F d E.lab _ _ _ _ i u (by omega) (by rw [hd]; exact hr10) (by rw [hd])
    (by rw [hd]; exact hr11) (by rw [hd]; exact hr13) hl hl1' hl2') ?_
  intro d1 hr1' hz1 hm1 hdf1
  refine At.seq (blk_shla_F d1 _ u (by rw [hr1']) (by rw [hr1'])) ?_
  intro d2 hr2 hz2 hm2 hdf2
  refine At.seq (blk_shld_F d2 _ u (by rw [hr2, hr1']) (by rw [hr2, hr1'])) ?_
  intro d2' hr2' hz2' hm2' hdf2'
  refine At.seq (blk_pmsb_F d2' _ _ (by rw [hr2', hr2]) (by rw [hr2'])) ?_
  intro d2'' hr2'' hz2'' hm2'' hdf2''
  have hce : rowCount E.P u = _ := rowCount_pair_sym E.P hp hs u hv
  refine cont d2'' d2''.regs.rdx d2''.regs.rcx a4 hK ?_ (by rw [hz2'', hz2', hz2, hz1, hz])
    (by rw [hdf2'', hdf2', hdf2, hdf1, hdf]) (by rw [hm2'', hm2', hm2, hm1])
  rw [hr2'', hr2', hr2, hr1', hd, hu, hce]

end countpair_F

set_option maxRecDepth 20000 in
/-- (copy `E`) `u = lab[i]`, `w = u >> 6`, the words `row1[w]` and `row2[w]`. -/
theorem blk_pwords_E (s : MachineData) (lab R1 R2 y1 y2 : BitVec 64) (i u : Nat) (hu : u < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr11 : s.regs.r11.toBitVec = R1) (hr13 : s.regs.r13.toBitVec = R2)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 u).toNat : Int))
    (hl1 : Mem.loadInt s.dmem (R1 + BitVec.ofNat 64 (8 * (u / 64))) 8 = some (y1.toNat : Int))
    (hl2 : Mem.loadInt s.dmem (R2 + BitVec.ofNat 64 (8 * (u / 64))) 8 = some (y2.toNat : Int)) :
    At 129 s (Post 135
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 u), rdx := .ofBitVec y2, rax := .ofBitVec y1 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      have e : BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.setWidth 64 (BitVec.ofNat 32 u))))).ushiftRight 6) = BitVec.ofNat 64 (u / 64) := by
        rw [setWidth_ofNat' u (by omega), setWidth_ofNat u (by omega), setWidth_ofNat' u (by omega),
          setWidth_ofNat u (by omega), ushr6_32 u (by omega), setWidth_ofNat' _ (by omega)]
      have e2 : BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.ofNat 64 u)))).ushiftRight 6) = BitVec.ofNat 64 (u / 64) := by
        rw [setWidth_ofNat u (by omega), setWidth_ofNat' u (by omega),
          setWidth_ofNat u (by omega), ushr6_32 u (by omega), setWidth_ofNat' _ (by omega)]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr11, e]; exact kread hl1
        kstep 1
        case hread => tactic => knorm [hr13, e]; exact kread hl2
        kstep 0
        tactic =>
          knorm [e, e2, setWidth_ofNat' u (by omega), ofInt_toNat]
          kfin

/-- (copy `E`) `row1[w] << (u & 63)` by `shl %cl`. -/
theorem blk_shla_E (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrax : s.regs.rax.toBitVec = y) :
    At 135 s (Post 136 { s.regs with rax := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrax, cntcl]
      have hlt : p % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize p % 64 = c at *
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
        kfin
      · simp only [show (c == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c = 1
            · simp only [show (c == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (c == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

/-- (copy `E`) `row2[w] << (u & 63)` by `shl %cl`. -/
theorem blk_shld_E (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrdx : s.regs.rdx.toBitVec = y) :
    At 136 s (Post 137 { s.regs with rdx := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrdx, cntcl]
      have hlt : p % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize p % 64 = c at *
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
        kfin
      · simp only [show (c == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c = 1
            · simp only [show (c == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (c == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

set_option maxRecDepth 20000 in
/-- (copy `E`) the two sign bits, added. -/
theorem blk_pmsb_E (s : MachineData) (a b : BitVec 64) (hrax : s.regs.rax.toBitVec = a)
    (hrdx : s.regs.rdx.toBitVec = b) :
    At 137 s (Post 140
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (a.msb.toNat + b.msb.toNat)), rdx := .ofBitVec (BitVec.ofNat 64 b.msb.toNat) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 1
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
            Kraken.Effects.All]
          intro f3 f4
          sym =>
            kstep 1
            tactic =>
              knorm [hrax, hrdx, shr63, add_msb]
              kfin

section countpair_E
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hcell2 hlab

/-- The count of a member in the pair mode (copy `E`). -/
theorem count_pair_E (hp : Pair E.P) (hs : Sym E.P)
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (pv1 E.P * E.P.m)))
    (hr13 : r1.r13.toBitVec = E.g + BitVec.ofNat 64 (8 * (pv2 E.P * E.P.m))) :
    CountBlk E st cell2 r1 z df (fun _ di => di = r1.rdi) 129 140 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hnle := h.n_le
  have hmlt := h.m_lt
  have h12 := pv1_lt_pv2 E.P hp
  have h2n := hp.2.2.2
  intro i cnt d Q a1 a2 a3 a4 X Y hi hK hd hz hdf himg cont
  have hi : i < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hi
  have hv : (st.lab i).toNat < E.P.n := by omega
  have hl : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofNat 32 (st.lab i).toNat).toNat : Int) := by
    have := h.load_int himg 0 (by simp [Ctx.regions]) st.lab rfl i (by simp [Ctx.regions]; omega)
    rw [toNat_ofNat32 _ (by omega)]
    refine this.trans ?_
    congr 1; omega
  generalize hu : (st.lab i).toNat = u at hv hl
  have hw : u / 64 < E.P.m := by omega
  have hrow : ∀ v < E.P.n, v * E.P.m + u / 64 < E.P.m * E.P.n := by
    intro v hv'
    have : v * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
      rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv'
    omega
  have hl1' : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (pv1 E.P * E.P.m)) + BitVec.ofNat 64 (8 * (u / 64))) 8 =
      some ((E.P.g (pv1 E.P * E.P.m + u / 64)).toNat : Int) := by
    rw [addr_add8]; exact h.load_g himg _ (hrow _ (by omega))
  have hl2' : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (pv2 E.P * E.P.m)) + BitVec.ofNat 64 (8 * (u / 64))) 8 =
      some ((E.P.g (pv2 E.P * E.P.m + u / 64)).toNat : Int) := by
    rw [addr_add8]; exact h.load_g himg _ (hrow _ h2n)
  refine At.seq (blk_pwords_E d E.lab _ _ _ _ i u (by omega) (by rw [hd]; exact hr10) (by rw [hd])
    (by rw [hd]; exact hr11) (by rw [hd]; exact hr13) hl hl1' hl2') ?_
  intro d1 hr1' hz1 hm1 hdf1
  refine At.seq (blk_shla_E d1 _ u (by rw [hr1']) (by rw [hr1'])) ?_
  intro d2 hr2 hz2 hm2 hdf2
  refine At.seq (blk_shld_E d2 _ u (by rw [hr2, hr1']) (by rw [hr2, hr1'])) ?_
  intro d2' hr2' hz2' hm2' hdf2'
  refine At.seq (blk_pmsb_E d2' _ _ (by rw [hr2', hr2]) (by rw [hr2'])) ?_
  intro d2'' hr2'' hz2'' hm2'' hdf2''
  have hce : rowCount E.P u = _ := rowCount_pair_sym E.P hp hs u hv
  refine cont d2'' d2''.regs.rdx d2''.regs.rcx a4 hK ?_ (by rw [hz2'', hz2', hz2, hz1, hz])
    (by rw [hdf2'', hdf2', hdf2, hdf1, hdf]) (by rw [hm2'', hm2', hm2, hm1])
  rw [hr2'', hr2', hr2, hr1', hd, hu, hce]

end countpair_E

set_option maxRecDepth 20000 in
/-- (copy `C`) `u = lab[i]`, `w = u >> 6`, the words `row1[w]` and `row2[w]`. -/
theorem blk_pwords_C (s : MachineData) (lab R1 R2 y1 y2 : BitVec 64) (i u : Nat) (hu : u < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr11 : s.regs.r11.toBitVec = R1) (hr13 : s.regs.r13.toBitVec = R2)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 u).toNat : Int))
    (hl1 : Mem.loadInt s.dmem (R1 + BitVec.ofNat 64 (8 * (u / 64))) 8 = some (y1.toNat : Int))
    (hl2 : Mem.loadInt s.dmem (R2 + BitVec.ofNat 64 (8 * (u / 64))) 8 = some (y2.toNat : Int)) :
    At 162 s (Post 168
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 u), rdx := .ofBitVec y2, rax := .ofBitVec y1 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      have e : BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.setWidth 64 (BitVec.ofNat 32 u))))).ushiftRight 6) = BitVec.ofNat 64 (u / 64) := by
        rw [setWidth_ofNat' u (by omega), setWidth_ofNat u (by omega), setWidth_ofNat' u (by omega),
          setWidth_ofNat u (by omega), ushr6_32 u (by omega), setWidth_ofNat' _ (by omega)]
      have e2 : BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.ofNat 64 u)))).ushiftRight 6) = BitVec.ofNat 64 (u / 64) := by
        rw [setWidth_ofNat u (by omega), setWidth_ofNat' u (by omega),
          setWidth_ofNat u (by omega), ushr6_32 u (by omega), setWidth_ofNat' _ (by omega)]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr11, e]; exact kread hl1
        kstep 1
        case hread => tactic => knorm [hr13, e]; exact kread hl2
        kstep 0
        tactic =>
          knorm [e, e2, setWidth_ofNat' u (by omega), ofInt_toNat]
          kfin

/-- (copy `C`) `row1[w] << (u & 63)` by `shl %cl`. -/
theorem blk_shla_C (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrax : s.regs.rax.toBitVec = y) :
    At 168 s (Post 169 { s.regs with rax := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrax, cntcl]
      have hlt : p % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize p % 64 = c at *
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
        kfin
      · simp only [show (c == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c = 1
            · simp only [show (c == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (c == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

/-- (copy `C`) `row2[w] << (u & 63)` by `shl %cl`. -/
theorem blk_shld_C (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrdx : s.regs.rdx.toBitVec = y) :
    At 169 s (Post 170 { s.regs with rdx := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrdx, cntcl]
      have hlt : p % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize p % 64 = c at *
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
        kfin
      · simp only [show (c == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c = 1
            · simp only [show (c == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (c == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

set_option maxRecDepth 20000 in
/-- (copy `C`) the two sign bits, added. -/
theorem blk_pmsb_C (s : MachineData) (a b : BitVec 64) (hrax : s.regs.rax.toBitVec = a)
    (hrdx : s.regs.rdx.toBitVec = b) :
    At 170 s (Post 173
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (a.msb.toNat + b.msb.toNat)), rdx := .ofBitVec (BitVec.ofNat 64 b.msb.toNat) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 1
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
            Kraken.Effects.All]
          intro f3 f4
          sym =>
            kstep 1
            tactic =>
              knorm [hrax, hrdx, shr63, add_msb]
              kfin

section countpair_C
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hcell2 hlab

/-- The count of a member in the pair mode (copy `C`). -/
theorem count_pair_C (hp : Pair E.P) (hs : Sym E.P)
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (pv1 E.P * E.P.m)))
    (hr13 : r1.r13.toBitVec = E.g + BitVec.ofNat 64 (8 * (pv2 E.P * E.P.m))) :
    CountBlk E st cell2 r1 z df (fun _ di => di = r1.rdi) 162 173 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hnle := h.n_le
  have hmlt := h.m_lt
  have h12 := pv1_lt_pv2 E.P hp
  have h2n := hp.2.2.2
  intro i cnt d Q a1 a2 a3 a4 X Y hi hK hd hz hdf himg cont
  have hi : i < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hi
  have hv : (st.lab i).toNat < E.P.n := by omega
  have hl : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofNat 32 (st.lab i).toNat).toNat : Int) := by
    have := h.load_int himg 0 (by simp [Ctx.regions]) st.lab rfl i (by simp [Ctx.regions]; omega)
    rw [toNat_ofNat32 _ (by omega)]
    refine this.trans ?_
    congr 1; omega
  generalize hu : (st.lab i).toNat = u at hv hl
  have hw : u / 64 < E.P.m := by omega
  have hrow : ∀ v < E.P.n, v * E.P.m + u / 64 < E.P.m * E.P.n := by
    intro v hv'
    have : v * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
      rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv'
    omega
  have hl1' : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (pv1 E.P * E.P.m)) + BitVec.ofNat 64 (8 * (u / 64))) 8 =
      some ((E.P.g (pv1 E.P * E.P.m + u / 64)).toNat : Int) := by
    rw [addr_add8]; exact h.load_g himg _ (hrow _ (by omega))
  have hl2' : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (pv2 E.P * E.P.m)) + BitVec.ofNat 64 (8 * (u / 64))) 8 =
      some ((E.P.g (pv2 E.P * E.P.m + u / 64)).toNat : Int) := by
    rw [addr_add8]; exact h.load_g himg _ (hrow _ h2n)
  refine At.seq (blk_pwords_C d E.lab _ _ _ _ i u (by omega) (by rw [hd]; exact hr10) (by rw [hd])
    (by rw [hd]; exact hr11) (by rw [hd]; exact hr13) hl hl1' hl2') ?_
  intro d1 hr1' hz1 hm1 hdf1
  refine At.seq (blk_shla_C d1 _ u (by rw [hr1']) (by rw [hr1'])) ?_
  intro d2 hr2 hz2 hm2 hdf2
  refine At.seq (blk_shld_C d2 _ u (by rw [hr2, hr1']) (by rw [hr2, hr1'])) ?_
  intro d2' hr2' hz2' hm2' hdf2'
  refine At.seq (blk_pmsb_C d2' _ _ (by rw [hr2', hr2]) (by rw [hr2'])) ?_
  intro d2'' hr2'' hz2'' hm2'' hdf2''
  have hce : rowCount E.P u = _ := rowCount_pair_sym E.P hp hs u hv
  refine cont d2'' d2''.regs.rdx d2''.regs.rcx a4 hK ?_ (by rw [hz2'', hz2', hz2, hz1, hz])
    (by rw [hdf2'', hdf2', hdf2, hdf1, hdf]) (by rw [hm2'', hm2', hm2, hm1])
  rw [hr2'', hr2', hr2, hr1', hd, hu, hce]

end countpair_C

set_option maxRecDepth 20000 in
/-- (copy `F`) the word `wlo` of member `i`'s row. -/
theorem blk_orow_F (s : MachineData) (lab G y : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int))
    (hly : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (m * v)) - 8#64) 8 = some (y.toNat : Int)) :
    At 63 s (Post 67
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (m * v)), rax := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 1
    tactic =>
      knorm [hr10, hr12, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr11, addr_m8]; exact kread hly
        kstep 0
        tactic =>
          knorm [ofInt_toNat]
          kfin

set_option maxRecDepth 20000 in
/-- (copy `F`) the count `popcount(row[wlo] & word)`. -/
theorem blk_oand_F (s : MachineData) (y W : BitVec 64) (hrax : s.regs.rax.toBitVec = y)
    (hr13 : s.regs.r13.toBitVec = W) :
    At 67 s (Post 69 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (y &&& W).cpop.toNat) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hr13]
      kfin

/-! ## The loops -/

section countone_F
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hcell2 hlab

/-- The count of a member in the one-word mode (copy `F`). -/
theorem count_one_F (hw1 : E.P.wn = 1)
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
    (hr13 : r1.r13.toBitVec = E.P.ws E.P.wlo) :
    CountBlk E st cell2 r1 z df (fun cx di => cx = r1.rcx ∧ di = r1.rdi) 63 69 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hnle := h.n_le
  have hmlt := h.m_lt
  intro i cnt d Q a1 a2 a3 a4 X Y hi hK hd hz hdf himg cont
  have hi : i < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hi
  have hv : (st.lab i).toNat < E.P.n := by omega
  have hl : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofNat 32 (st.lab i).toNat).toNat : Int) := by
    have := h.load_int himg 0 (by simp [Ctx.regions]) st.lab rfl i (by simp [Ctx.regions]; omega)
    rw [toNat_ofNat32 _ (by omega)]
    refine this.trans ?_
    congr 1; omega
  have hrow : (st.lab i).toNat * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
    rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
  have hly : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)) - 8#64) 8 =
      some ((E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo)).toNat : Int) := by
    rw [hw1, addr_one, Nat.mul_comm E.P.m]
    exact h.load_g himg _ (by omega)
  refine At.seq (blk_orow_F d E.lab _ _ i (st.lab i).toNat E.P.m (by omega) (by omega)
    (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12) (by rw [hd]; exact hr11) hl hly) ?_
  intro d1 hr1' hz1 hm1 hdf1
  refine At.seq (blk_oand_F d1 (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo)) (E.P.ws E.P.wlo) (by rw [hr1'])
    (by rw [hr1', hd]; exact hr13)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have hce : (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo) &&& E.P.ws E.P.wlo).cpop.toNat =
      rowCount E.P (st.lab i).toNat := (rowCount_one E.P _ hw1).symm
  rw [hce] at hr2
  refine cont d2 d2.regs.rdx a2 a4 hK ?_ (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1])
  rw [hr2, hr1', hd]

end countone_F

set_option maxRecDepth 20000 in
/-- (copy `E`) the word `wlo` of member `i`'s row. -/
theorem blk_orow_E (s : MachineData) (lab G y : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int))
    (hly : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (m * v)) - 8#64) 8 = some (y.toNat : Int)) :
    At 72 s (Post 76
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (m * v)), rax := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 1
    tactic =>
      knorm [hr10, hr12, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr11, addr_m8]; exact kread hly
        kstep 0
        tactic =>
          knorm [ofInt_toNat]
          kfin

set_option maxRecDepth 20000 in
/-- (copy `E`) the count `popcount(row[wlo] & word)`. -/
theorem blk_oand_E (s : MachineData) (y W : BitVec 64) (hrax : s.regs.rax.toBitVec = y)
    (hr13 : s.regs.r13.toBitVec = W) :
    At 76 s (Post 78 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (y &&& W).cpop.toNat) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hr13]
      kfin

/-! ## The loops -/

section countone_E
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hcell2 hlab

/-- The count of a member in the one-word mode (copy `E`). -/
theorem count_one_E (hw1 : E.P.wn = 1)
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
    (hr13 : r1.r13.toBitVec = E.P.ws E.P.wlo) :
    CountBlk E st cell2 r1 z df (fun cx di => cx = r1.rcx ∧ di = r1.rdi) 72 78 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hnle := h.n_le
  have hmlt := h.m_lt
  intro i cnt d Q a1 a2 a3 a4 X Y hi hK hd hz hdf himg cont
  have hi : i < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hi
  have hv : (st.lab i).toNat < E.P.n := by omega
  have hl : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofNat 32 (st.lab i).toNat).toNat : Int) := by
    have := h.load_int himg 0 (by simp [Ctx.regions]) st.lab rfl i (by simp [Ctx.regions]; omega)
    rw [toNat_ofNat32 _ (by omega)]
    refine this.trans ?_
    congr 1; omega
  have hrow : (st.lab i).toNat * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
    rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
  have hly : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)) - 8#64) 8 =
      some ((E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo)).toNat : Int) := by
    rw [hw1, addr_one, Nat.mul_comm E.P.m]
    exact h.load_g himg _ (by omega)
  refine At.seq (blk_orow_E d E.lab _ _ i (st.lab i).toNat E.P.m (by omega) (by omega)
    (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12) (by rw [hd]; exact hr11) hl hly) ?_
  intro d1 hr1' hz1 hm1 hdf1
  refine At.seq (blk_oand_E d1 (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo)) (E.P.ws E.P.wlo) (by rw [hr1'])
    (by rw [hr1', hd]; exact hr13)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have hce : (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo) &&& E.P.ws E.P.wlo).cpop.toNat =
      rowCount E.P (st.lab i).toNat := (rowCount_one E.P _ hw1).symm
  rw [hce] at hr2
  refine cont d2 d2.regs.rdx a2 a4 hK ?_ (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1])
  rw [hr2, hr1', hd]

end countone_E

set_option maxRecDepth 20000 in
/-- (copy `C`) the word `wlo` of member `i`'s row. -/
theorem blk_orow_C (s : MachineData) (lab G y : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int))
    (hly : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (m * v)) - 8#64) 8 = some (y.toNat : Int)) :
    At 99 s (Post 103
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (m * v)), rax := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 1
    tactic =>
      knorm [hr10, hr12, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr11, addr_m8]; exact kread hly
        kstep 0
        tactic =>
          knorm [ofInt_toNat]
          kfin

set_option maxRecDepth 20000 in
/-- (copy `C`) the count `popcount(row[wlo] & word)`. -/
theorem blk_oand_C (s : MachineData) (y W : BitVec 64) (hrax : s.regs.rax.toBitVec = y)
    (hr13 : s.regs.r13.toBitVec = W) :
    At 103 s (Post 105 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (y &&& W).cpop.toNat) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hr13]
      kfin

/-! ## The loops -/

section countone_C
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hcell2 hlab

/-- The count of a member in the one-word mode (copy `C`). -/
theorem count_one_C (hw1 : E.P.wn = 1)
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
    (hr13 : r1.r13.toBitVec = E.P.ws E.P.wlo) :
    CountBlk E st cell2 r1 z df (fun cx di => cx = r1.rcx ∧ di = r1.rdi) 99 105 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hnle := h.n_le
  have hmlt := h.m_lt
  intro i cnt d Q a1 a2 a3 a4 X Y hi hK hd hz hdf himg cont
  have hi : i < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hi
  have hv : (st.lab i).toNat < E.P.n := by omega
  have hl : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofNat 32 (st.lab i).toNat).toNat : Int) := by
    have := h.load_int himg 0 (by simp [Ctx.regions]) st.lab rfl i (by simp [Ctx.regions]; omega)
    rw [toNat_ofNat32 _ (by omega)]
    refine this.trans ?_
    congr 1; omega
  have hrow : (st.lab i).toNat * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
    rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
  have hly : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)) - 8#64) 8 =
      some ((E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo)).toNat : Int) := by
    rw [hw1, addr_one, Nat.mul_comm E.P.m]
    exact h.load_g himg _ (by omega)
  refine At.seq (blk_orow_C d E.lab _ _ i (st.lab i).toNat E.P.m (by omega) (by omega)
    (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12) (by rw [hd]; exact hr11) hl hly) ?_
  intro d1 hr1' hz1 hm1 hdf1
  refine At.seq (blk_oand_C d1 (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo)) (E.P.ws E.P.wlo) (by rw [hr1'])
    (by rw [hr1', hd]; exact hr13)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have hce : (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo) &&& E.P.ws E.P.wlo).cpop.toNat =
      rowCount E.P (st.lab i).toNat := (rowCount_one E.P _ hw1).symm
  rw [hce] at hr2
  refine cont d2 d2.regs.rdx a2 a4 hK ?_ (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1])
  rw [hr2, hr1', hd]

end countone_C

section pair
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool) (Q : MachineState → Prop)
  (hr10 : r1.r10.toBitVec = E.lab)
  (hrbx : r1.rbx.toBitVec = E.count)
  (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hrbx hr9 hcell2 hlab

/-- The pair mode's count loop (`.LPair`, instructions 105-160), from the first member. -/
theorem loop_pair (hp : Pair E.P) (hs : Sym E.P)
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (pv1 E.P * E.P.m)))
    (hr13 : r1.r13.toBitVec = E.g + BitVec.ofNat 64 (8 * (pv2 E.P * E.P.m)))
    (cell1 : Nat) (res : (Nat → Int) × Nat × Nat) (Y : UInt64)
    (contS : SameCont E st cell2 r1 z df Q (fun _ di => di = r1.rdi) 146 res Y)
    (contX : res.2.1 ≠ res.2.2 → SplitCont E st cell2 r1
      { z with zmm7 := vx r1.r12.toBitVec, zmm14 := vx r1.r14.toBitVec } df Q (fun _ di => di = r1.rdi) res)
    (cnt : Nat → Int) (d : MachineData) (a1 a2 a3 X : UInt64) (hc : cell1 < cell2)
    (hres : members E.P st.lab (cell2 + 1 - cell1) cell1 cnt (E.P.n + 1) 0 = res) (hmax : res.2.2 ≤ E.P.n + 1)
    (hd : d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := r1.rdi, rbp := X, rsi := Y, r8 := .ofBitVec (BitVec.ofNat 64 cell1) })
    (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img { st with count := cnt } d.dmem) : At 115 d Q :=
  loop_first h st cell2 r1 z { z with zmm7 := vx r1.r12.toBitVec, zmm14 := vx r1.r14.toBitVec }
    df Q (fun _ di => di = r1.rdi) Y hrbx hr9 hcell2
    115 126 129 140 143 146 146 157 174 162 173 182
    (count_pair_F h st cell2 r1 z df hr10 hcell2 hlab hp hs hr11 hr13)
    (count_pair_E h st cell2 r1 z df hr10 hcell2 hlab hp hs hr11 hr13)
    (count_pair_C h st cell2 r1
      { z with zmm7 := vx r1.r12.toBitVec, zmm14 := vx r1.r14.toBitVec } df hr10 hcell2 hlab hp hs hr11 hr13)
    blk_ft_pair blk_et_pair blk_ei_pair (At.here 146)
    (fun s lo _ _ _ _ _ hlo _ hs hz => blk_d_pair s lo hlo z
      r1.r12.toBitVec r1.r14.toBitVec (by rw [hs]) hz (by rw [hs])
      (by rw [hs]))
    blk_cs_pair blk_m_pair blk_jx_pair
    cell1 res contS contX cnt d a1 a2 a3 r1.rdi X hc rfl hres hmax hd hz hdf himg

end pair

section one
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool) (Q : MachineState → Prop)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hrbx : r1.rbx.toBitVec = E.count)
  (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hrbx hr9 hcell2 hlab

/-- The one-word mode's count loop (`.LOne1`, instructions 64-104), from the first member. -/
theorem loop_one (hw1 : E.P.wn = 1)
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
    (hr13 : r1.r13.toBitVec = E.P.ws E.P.wlo)
    (cell1 : Nat) (res : (Nat → Int) × Nat × Nat) (Y : UInt64)
    (contS : SameCont E st cell2 r1 z df Q (fun cx di => cx = r1.rcx ∧ di = r1.rdi) 84 res Y)
    (contX : res.2.1 ≠ res.2.2 → SplitCont E st cell2 r1
      { z with zmm7 := vx r1.rdi.toBitVec, zmm14 := vx r1.r14.toBitVec } df Q (fun cx di => cx = r1.rcx ∧ di = r1.rdi) res)
    (cnt : Nat → Int) (d : MachineData) (a1 a3 X : UInt64) (hc : cell1 < cell2)
    (hres : members E.P st.lab (cell2 + 1 - cell1) cell1 cnt (E.P.n + 1) 0 = res) (hmax : res.2.2 ≤ E.P.n + 1)
    (hd : d.regs = { r1 with
        rdx := a1, rcx := r1.rcx, rax := a3, rdi := r1.rdi, rbp := X, rsi := Y,
        r8 := .ofBitVec (BitVec.ofNat 64 cell1) })
    (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img { st with count := cnt } d.dmem) : At 63 d Q :=
  loop_first h st cell2 r1 z { z with zmm7 := vx r1.rdi.toBitVec, zmm14 := vx r1.r14.toBitVec }
    df Q (fun cx di => cx = r1.rcx ∧ di = r1.rdi) Y hrbx hr9 hcell2
    63 69 72 78 81 84 84 94 106 99 105 114
    (count_one_F h st cell2 r1 z df hr10 hr12 hcell2 hlab hw1 hr11 hr13)
    (count_one_E h st cell2 r1 z df hr10 hr12 hcell2 hlab hw1 hr11 hr13)
    (count_one_C h st cell2 r1
      { z with zmm7 := vx r1.rdi.toBitVec, zmm14 := vx r1.r14.toBitVec } df hr10 hr12 hcell2 hlab hw1 hr11 hr13)
    blk_ft_one blk_et_one blk_ei_one (At.here 84)
    (fun s lo _ _ _ _ _ hlo hK hs hz => blk_d_one s lo hlo z
      r1.rdi.toBitVec r1.r14.toBitVec (by rw [hs]) hz
      (by rw [hs, hK.2]) (by rw [hs]))
    blk_cs_one blk_m_one blk_jx_one
    cell1 res contS contX cnt d a1 r1.rcx a3 r1.rdi X hc ⟨rfl, rfl⟩ hres hmax hd hz hdf himg

end one

end NautyVerified.Hybrid.CellsAsm
