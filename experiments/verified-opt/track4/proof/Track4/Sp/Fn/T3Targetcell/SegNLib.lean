import Track4.Sp.Fn.T3Targetcell.Segs

/-!
# Helpers for `SegN` (agent ST4): value lemmas and the model's one-step unfolding of `nLoop`.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (ofInt_ofBytes_toBytes toInt_sx32 toInt_ofInt32 toInt_ofNat64 idx_addrK)

/-- One round of `nLoop` (the body of `.Lsc_N` on neighbour `e[ep]`). -/
def ST4step (P : Par) (w2 : Nat → Int) (ep : Nat) (w3 : Nat → Int) (hc : Nat) (cur : Int)
    (run : Nat) : (Nat → Int) × Nat × Int × Nat :=
  if w2 (P.e ep).toNat = (P.n : Int) then (w3, hc, cur, run)
  else if w2 (P.e ep).toNat = cur then (w3, hc, cur, run + 1)
  else if upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int))) (w2 (P.e ep).toNat).toNat = 0 then
    (upd (upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int)))) (P.n / 2 + hc) (w2 (P.e ep).toNat),
      hc + 1, w2 (P.e ep).toNat, 1)
  else (upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int))), hc, w2 (P.e ep).toNat, 1)

theorem ST4_nLoop_succ (P : Par) (w2 : Nat → Int) (t ep : Nat) (w3 : Nat → Int) (hc : Nat)
    (cur : Int) (run : Nat) :
    nLoop P w2 (t + 1) ep w3 hc cur run =
      nLoop P w2 t (ep + 1) (ST4step P w2 ep w3 hc cur run).1 (ST4step P w2 ep w3 hc cur run).2.1
        (ST4step P w2 ep w3 hc cur run).2.2.1 (ST4step P w2 ep w3 hc cur run).2.2.2 := by
  simp only [nLoop, ST4step]
  by_cases h1 : w2 (P.e ep).toNat = (P.n : Int)
  · simp only [if_pos h1]
  by_cases h2 : w2 (P.e ep).toNat = cur
  · simp only [if_neg h1, if_pos h2]
  by_cases h3 : upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int))) (w2 (P.e ep).toNat).toNat = 0
  · simp only [if_neg h1, if_neg h2, if_pos h3]
  · simp only [if_neg h1, if_neg h2, if_neg h3]

/-- `hc` only grows. -/
theorem ST4_nLoop_hc : ∀ (P : Par) (w2 : Nat → Int) (t ep : Nat) (w3 : Nat → Int) (hc : Nat)
    (cur : Int) (run : Nat), hc ≤ (nLoop P w2 t ep w3 hc cur run).2.1
  | _, _, 0, _, _, _, _, _ => Nat.le_refl _
  | P, w2, t + 1, ep, w3, hc, cur, run => by
    rw [ST4_nLoop_succ]
    refine Nat.le_trans ?_ (ST4_nLoop_hc P w2 t _ _ _ _ _)
    simp only [ST4step]; split <;> (try split) <;> (try split) <;> simp

theorem ST4_nLoop_zero (P : Par) (w2 : Nat → Int) (ep : Nat) (w3 : Nat → Int) (hc : Nat)
    (cur : Int) (run : Nat) : nLoop P w2 0 ep w3 hc cur run = (w3, hc, cur, run) := rfl

/-- `movslq` of a nonnegative `int` cell, as a natural. -/
theorem ST4_sx_nat {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))) =
      BitVec.ofNat 64 x.toNat := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [toInt_sx32 (by omega) h1, toInt_ofNat64 (by omega)]; omega

theorem ST4_ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

theorem ST4_ofInt_nat {x : Int} (h : 0 ≤ x) : BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h]

theorem ST4_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]

theorem ST4_At_congr {t : MachineData} {P : TP} {s : St} {fr : Nat → Int} {d d' : MachineData}
    (h : At t P s fr d) (hr : d'.regs.rsp = d.regs.rsp) (hd : d'.df = d.df) (ho : d'.rom = d.rom)
    (hm : d'.dmem = d.dmem) : At t P s fr d' :=
  ⟨hr ▸ h.rsp, hd ▸ h.df, ho ▸ h.rom, hm ▸ h.mem, h.fix⟩

theorem ST4_MapC_congr {P : TP} {nnt i : Nat} {mx : Int} {best : Nat} {d d' : MachineData}
    (h : MapC P nnt i mx best d) (h1 : d'.regs.rdi = d.regs.rdi) (h2 : d'.regs.rcx = d.regs.rcx)
    (h3 : d'.regs.r8 = d.regs.r8) (h4 : d'.regs.r9 = d.regs.r9) (h5 : d'.regs.r10 = d.regs.r10)
    (h6 : d'.regs.r12 = d.regs.r12) (h7 : d'.regs.r13 = d.regs.r13)
    (h8 : d'.regs.r14 = d.regs.r14) (h9 : d'.regs.r15 = d.regs.r15) : MapC P nnt i mx best d' :=
  ⟨h1 ▸ h.rdi, h2 ▸ h.rcx, h3 ▸ h.r8, h4 ▸ h.r9, h5 ▸ h.r10, h6 ▸ h.r12, h7 ▸ h.r13, h8 ▸ h.r14,
    h9 ▸ h.r15⟩

theorem ST4_setWidth_ofNat32 {x : Nat} (h : x < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `addl %r11d, mem` with `r11 = run`, on the `int` cell `x`. -/
theorem ST4_add32 (x : Int) (run : Nat) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 run) + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))).toInt =
      i32 (x + run) := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, Track3.Refine.setWidth32_ofNat, ← BitVec.ofInt_natCast,
    ← BitVec.ofInt_add, Int.add_comm]
  rfl

theorem ST4_i32_range (v : Int) : -2147483648 ≤ i32 v ∧ i32 v < 2147483648 := by
  unfold i32
  have h1 : -2147483648 ≤ (BitVec.ofInt 32 v).toInt := BitVec.le_toInt _
  have h2 : (BitVec.ofInt 32 v).toInt < 2147483648 := BitVec.toInt_lt
  exact ⟨h1, h2⟩

theorem ST4_hits_upd {nnt : Nat} {w3 : Nat → Int} (h : HitsI nnt w3) (j : Nat) (v : Int) :
    HitsI nnt (upd w3 j (i32 v)) := by
  intro c hc
  unfold upd
  split
  · exact ST4_i32_range v
  · exact h c hc

/-- `movl %r32, mem` of a 64-bit register holding an `int`. -/
theorem ST4_low32 {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) :
    (BitVec.setWidth 32 (BitVec.ofInt 64 x)).toInt = x := by
  have e : (BitVec.ofInt 64 x).setWidth 32 = BitVec.ofInt 32 x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  rw [e, toInt_ofInt32 h1 h2]

theorem ST4_hits_out {nnt : Nat} {w3 : Nat → Int} (h : HitsI nnt w3) (j : Nat) (hj : nnt ≤ j)
    (v : Int) : HitsI nnt (upd w3 j v) := by
  intro c hc
  unfold upd
  rw [if_neg (by omega)]
  exact h c hc

/-- What one round keeps (`HITS` are `int`s, `cur` a cell, `run ≥ 1` with room for the rest). -/
theorem ST4step_inv (P : Par) (w2 : Nat → Int) (ep : Nat) (w3 : Nat → Int) (hc : Nat)
    (cur : Int) (run k nnt : Nat)
    (hcell : w2 (P.e ep).toNat = P.n ∨ (0 ≤ w2 (P.e ep).toNat ∧ w2 (P.e ep).toNat < nnt))
    (hH : HitsI nnt w3) (hc0 : 0 ≤ cur) (hcn : cur < nnt) (hr : 1 ≤ run)
    (hrk : run + (k + 1) < 2147483648) (hnn : 2 * nnt ≤ P.n) :
    HitsI nnt (ST4step P w2 ep w3 hc cur run).1 ∧ 0 ≤ (ST4step P w2 ep w3 hc cur run).2.2.1 ∧
      (ST4step P w2 ep w3 hc cur run).2.2.1 < nnt ∧ 1 ≤ (ST4step P w2 ep w3 hc cur run).2.2.2 ∧
      (ST4step P w2 ep w3 hc cur run).2.2.2 + k < 2147483648 := by
  unfold ST4step
  by_cases h1 : w2 (P.e ep).toNat = (P.n : Int)
  · rw [if_pos h1]; dsimp only; exact ⟨hH, hc0, hcn, hr, by omega⟩
  rw [if_neg h1]
  have hc' : 0 ≤ w2 (P.e ep).toNat ∧ w2 (P.e ep).toNat < nnt := by omega
  by_cases h2 : w2 (P.e ep).toNat = cur
  · rw [if_pos h2]; dsimp only; exact ⟨hH, hc0, hcn, by omega, by omega⟩
  rw [if_neg h2]
  have hH1 := ST4_hits_upd hH cur.toNat (w3 cur.toNat + (run : Int))
  split
  · dsimp only; exact ⟨ST4_hits_out hH1 _ (by omega) _, hc'.1, hc'.2, Nat.le_refl _, by omega⟩
  · dsimp only; exact ⟨hH1, hc'.1, hc'.2, Nat.le_refl _, by omega⟩

section Step
variable {P : Par} {w2 : Nat → Int} {ep : Nat} {w3 : Nat → Int} {hc : Nat} {cur : Int} {run : Nat}

theorem ST4step_sing (h1 : w2 (P.e ep).toNat = (P.n : Int)) :
    ST4step P w2 ep w3 hc cur run = (w3, hc, cur, run) := by
  unfold ST4step; rw [if_pos h1]

theorem ST4step_same (h1 : ¬ w2 (P.e ep).toNat = (P.n : Int)) (h2 : w2 (P.e ep).toNat = cur) :
    ST4step P w2 ep w3 hc cur run = (w3, hc, cur, run + 1) := by
  unfold ST4step; rw [if_neg h1, if_pos h2]

theorem ST4step_push (h1 : ¬ w2 (P.e ep).toNat = (P.n : Int)) (h2 : ¬ w2 (P.e ep).toNat = cur)
    (h3 : upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int))) (w2 (P.e ep).toNat).toNat = 0) :
    ST4step P w2 ep w3 hc cur run =
      (upd (upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int)))) (P.n / 2 + hc) (w2 (P.e ep).toNat),
        hc + 1, w2 (P.e ep).toNat, 1) := by
  unfold ST4step; rw [if_neg h1, if_neg h2, if_pos h3]

theorem ST4step_nopush (h1 : ¬ w2 (P.e ep).toNat = (P.n : Int)) (h2 : ¬ w2 (P.e ep).toNat = cur)
    (h3 : ¬ upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int))) (w2 (P.e ep).toNat).toNat = 0) :
    ST4step P w2 ep w3 hc cur run =
      (upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int))), hc, w2 (P.e ep).toNat, 1) := by
  unfold ST4step; rw [if_neg h1, if_neg h2, if_neg h3]

end Step

end Track3.SpTargetcell
