import SgBlocksA

/-!
# `part_exit`: the loop test failing, the final `MASH` and the epilogue
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

/-- `MASH(L, c)` on the low 32 bits of `rbx` and the loaded `numcells`. -/
theorem mash_bv32 (L : Nat) (c : Int) (hL : L < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.ofInt 32 c + ((BitVec.ofNat 64 L).setWidth 32 ^^^ 27421#32) &&& 32767#32) =
      BitVec.ofNat 64 (mash L c) := by
  have hX : L ^^^ 27421 < 2 ^ 31 := Nat.xor_lt_two_pow hL (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, mash]
  rw [show (32767 : Nat) % 2 ^ 32 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show L % 2 ^ 64 % 2 ^ 32 = L by omega, show (27421 : Nat) % 2 ^ 32 = 27421 from rfl]
  generalize hy : (c % ((2 ^ 32 : Nat) : Int)).toNat = y
  have hy' : (y : Int) = c % 2 ^ 32 := by rw [← hy, Int.toNat_of_nonneg (by omega)]; rfl
  generalize hz : (((L ^^^ 27421 : Nat) : Int) + c) % 32768 = z
  have hz0 : 0 ≤ z := by rw [← hz]; omega
  have hz1 : z < 32768 := by rw [← hz]; omega
  rw [Nat.mod_eq_of_lt (show z.toNat < 2 ^ 64 by omega)]
  generalize L ^^^ 27421 = X at *
  omega

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `.Lmain` with the loop condition false: `longcode = MASH(longcode, numcells)`, restore
    the callee-saved registers and return. -/
theorem part_exit {s : St} {d : MachineData} {ra : _root_.Int64} (hM : Main E s d) (hW : Wf E.P s)
    (hc : ¬ Cond E.P s)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 37 d (Final E ra { s with longcode := mash s.longcode s.numcells }) := by
  have hn := h.n_lt
  have hna : s.nactive < 2 ^ 31 := by have := hW.nactive; omega
  have hL := hW.longcode
  have hnc := hW.rng.numcells
  -- the loads the blocks need, in any memory holding `s`
  have l148 : ∀ m, E.Img s m → Mem.loadInt m (E.A + 148#64) 4 =
      some ((BitVec.ofInt 32 s.numcells).toNat : Int) := by
    intro m hm
    have := h.load_int hm 9 (by simp [Ctx.regions]) (tailf s) rfl 0 (by simp [Ctx.regions])
    simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero, Nat.mul_zero,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero, tailf, if_pos] at this
    rw [this, BitVec.toNat_ofInt, Int.toNat_of_nonneg (by omega)]
    rfl
  have l132 : ∀ m, E.Img s m → Mem.loadInt m (E.A + 132#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    intro m hm
    have := h.load_struct hm 132 4 (by decide)
    have hf := h.f_n
    rw [show (E.A + 132 : BitVec 64) = E.A + 132#64 from rfl] at hf
    rw [show E.A + 132#64 = E.A + BitVec.ofNat 64 132 from rfl, this, hf, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have z0 := congrArg (·.1) hM.z
  have z1 := congrArg (·.2.1) hM.z
  have z2 := congrArg (·.2.2.1) hM.z
  have z3 := congrArg (·.2.2.2.1) hM.z
  have z4 := congrArg (·.2.2.2.2.1) hM.z
  have z5 := congrArg (·.2.2.2.2.2) hM.z
  simp only at z0 z1 z2 z3 z4 z5
  -- the epilogue, from any state at 917 agreeing with `d`
  have fin : ∀ d' : MachineData, d'.regs.rdi = d.regs.rdi → d'.regs.rbx = d.regs.rbx →
      d'.regs.rsp = d.regs.rsp → d'.zmms = d.zmms → d'.dmem = d.dmem → d'.df = d.df →
      At 917 d' (Final E ra { s with longcode := mash s.longcode s.numcells }) := by
    intro d' e1 e2 e3 e4 e5 e6
    have hfin := blk_end d' E.A (BitVec.ofInt 32 s.numcells) _ _ _ _ _ _ ra (by rw [e1]; exact hM.rdi)
      (by rw [e5]; exact l148 _ hM.img) (by rw [e4]; exact z0) (by rw [e4]; exact z1) (by rw [e4]; exact z2)
      (by rw [e4]; exact z3) (by rw [e4]; exact z4) (by rw [e4]; exact z5)
      (by rw [e5, e3, hM.rsp, h.load_ret hM.img]; exact hret)
    unfold At at *
    refine eventually_trans _ _ _ _ hfin ?_
    rintro u ⟨hpc, hr, hm, hdf⟩
    refine Eventually.done _ ⟨hpc, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hr]
      simp only
      rw [e2, hM.rbx, Nat.mod_eq_of_lt (by omega)]
      exact mash_bv32 _ _ hL
    · rw [hr]; simp only; rw [e3, hM.rsp]
    all_goals first
      | (rw [hr]; done)
      | (rw [hr]; exact UInt64.toBitVec_inj.mp rfl)
      | (rw [hdf, e6, hM.df])
      | (rw [hm, e5]; exact Ctx.img_congr rfl hM.img)
  refine At.seq (blk_test0 d s.nactive hna hM.rbp) fun d1 r1 z1' m1 df1 => ?_
  by_cases h0 : s.nactive = 0
  · simp only [h0, ↓reduceIte]
    exact fin d1 (by rw [r1]) (by rw [r1]) (by rw [r1]) z1' m1 df1
  · simp only [h0, ↓reduceIte]
    have hge : (E.P.n : Int) ≤ s.numcells := by
      simp only [Cond, not_and] at hc; have := hc (by omega); omega
    refine At.seq (blk_cmp d1 E.A s.numcells E.P.n hn hnc (by rw [r1]; exact hM.rdi)
      (by rw [m1]; exact l148 _ hM.img) (by rw [m1]; exact l132 _ hM.img)) fun d2 r2 z2' m2 df2 => ?_
    simp only [hge, ↓reduceIte]
    exact fin d2 (by rw [r2, r1]) (by rw [r2, r1]) (by rw [r2, r1]) (by rw [z2', z1'])
      (by rw [m2, m1]) (by rw [df2, df1])

end

end NautyVerified.Hybrid.SgAsm
