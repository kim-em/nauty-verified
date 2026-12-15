import SgBlocksF

/-!
# Blocks of `refine_sg_pure`: the bitmap sort's bit loop `.Lbb` (instructions 1017-1024)
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem add_m1 (w : BitVec 64) : w + BitVec.ofInt 64 (Int64.toInt (-1)) = w - 1 := by
  rw [show BitVec.ofInt 64 (Int64.toInt (-1)) = -1 from by decide, BitVec.sub_eq_add_neg]

theorem bbval (c : Nat) (T : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 c + BitVec.setWidth 32 T)) =
      BitVec.ofInt 32 ((c + T.toNat : Nat) : Int) := by
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_setWidth]

variable [Kraken.WellFormedLayout sg]

/-- Instructions 1018-1024 (`.Lbb`): `hcl[out++] = base + 64 k + tzcnt w`, `w &= w - 1`; `w ≠ 0`?
    `tzcnt` leaves OF, SF, PF and AF undefined: Kraken quantifies over them, and nothing reads them
    (the `addl` after it sets every flag). -/
theorem blk_bb (s : MachineData) (X w : BitVec 64) (c o : Nat) (hv : c + w.ctz.toNat < 2 ^ 31)
    (ho : o + 1 < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 o)
    (hr12 : s.regs.r12.toBitVec = X) (hr13 : s.regs.r13.toBitVec = w)
    (hm : (Mem.loadInt s.dmem (X + BitVec.ofNat 64 (4 * o)) 4).isSome) :
    At 1017 s (Post (if w &&& (w - 1) = 0 then 1025 else 1017) { s.regs with
        rbx := .ofBitVec (w - 1), r13 := .ofBitVec (w &&& (w - 1)), rsi := .ofBitVec (BitVec.ofNat 64 (o + 1)) }
      s.zmms (Mem.storeInt s.dmem (X + BitVec.ofNat 64 (4 * o)) 4
        (BitVec.ofInt 32 ((c + w.ctz.toNat : Nat) : Int)).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp only [Kraken.Effects.All]
      knorm [hr13]
      have hT : ∃ T, w.ctz = T := ⟨_, rfl⟩
      obtain ⟨T, hT⟩ := hT
      simp only [hT]
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          knorm [hrax, setWidth_ofNat c (by omega)]
          sym =>
            kstep 1
            case mapped => tactic =>
              knorm [hrsi, hr12, setWidth_ofNat o (by omega), setWidth_ofNat' o (by omega), mul4]
              exact hm
            tactic =>
              simp only [Kraken.Effects.All_require_write_access]
              sym =>
                kstep 1
                tactic =>
                  refine hide_flags fun S1 hS1 => ?_
                  sym =>
                    kstep 1
                    tactic =>
                      knorm [hr13, add_m1]
                      sym =>
                        kstep 1
                        tactic =>
                          refine hide_flags fun S2 hS2 => ?_
                          sym =>
                            kstep 1
                            tactic =>
                              subst hS2
                              knorm [hrsi, hr12, hr13, bbval, setWidth_ofNat o (by omega), succ32,
                                setWidth_ofNat' (o + 1) (by omega)]
                              by_cases h : w &&& (w - 1) = 0
                              · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                  Kraken.Effects.All]
                                exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
                              · have h' : (w &&& (w - 1) == 0#64) = false := by simpa using h
                                simp only [h, h', Bool.not_false, ↓reduceIte, Kraken.Effects.All]
                                exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.SgAsm
