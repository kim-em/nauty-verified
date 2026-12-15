import Track4.Fn.T3Targetcell.TcRWv

/-!
# `TSegWv` (part 2): the pair-build loop, the frame loads, the per-`v1` scans.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (at_eq store_eq idx_addrK cond_g32 cond_l64 cond_le64 toInt_ofNat64
  toInt_ofNat32 ofInt_ofBytes_toBytes jb_cond setWidth32_ofNat)

set_option linter.unusedSimpArgs false

theorem wvPairs_step (P : TP) (st j : Nat) (ws : Nat → BitVec 64) (hsj : st ≤ j)
    (h : WvPairs P st ws (j - st)) : WvPairs P st (wvW P st j ws) (j + 1 - st) := by
  intro i hi
  unfold wvW upd
  by_cases hij : i = j - st
  · subst hij
    simp only [show 2 * (j - st) ≠ 2 * (j - st) + 1 by omega, ↓reduceIte, if_true,
      show st + (j - st) = j by omega]
    exact ⟨trivial, trivial⟩
  · have := h i (by omega)
    simp only [show 2 * i ≠ 2 * (j - st) + 1 by omega, show 2 * i ≠ 2 * (j - st) by omega,
      show 2 * i + 1 ≠ 2 * (j - st) + 1 by omega, show 2 * i + 1 ≠ 2 * (j - st) by omega,
      ↓reduceIte]
    exact this

section
variable [WellFormedLayout t3tcRProg]

theorem wvb_loop (t : MachineData) (P : TP) (s0 : St) (fr : SF → Int)
    (hF : Fx P) (st v2 e : Nat) (hen : e < P.n) (hM : 2 * (e + 1 - st) ≤ P.M) :
    ∀ (k j : Nat) (ws : Nat → BitVec 64) (d : MachineData),
      At t P { s0 with ws := ws } fr d → MapWvb P st v2 e j d → st ≤ j → j ≤ e → e + 1 - j ≤ k →
      WvPairs P st ws (j - st) →
      Eventually (step1 t3tcRProg.toExecutable)
        (fun q => q.pc = rA 90 ∧ ∃ w, WvPairs P st w (e + 1 - st) ∧
          At t P { s0 with ws := w } fr q.data ∧ MapWvb P st v2 e (e + 1) q.data)
        ⟨d, rA rWvb⟩ := by
  intro k
  induction k with
  | zero => intro j ws d _ _ h1 h2 h3; omega
  | succ k ih =>
    intro j ws d ha hm hsj hje hk hp
    refine eventually_trans _ _ _ _
      (wvb_iter t P { s0 with ws := ws } fr d hF st v2 e j ha hm (by omega) hsj hje hen (by omega)) ?_
    rintro ⟨qd, qpc⟩ (⟨hc, hpc, hA, hM'⟩ | ⟨hc, hpc, hA, hM'⟩)
    · simp only at hpc
      subst hpc
      exact ih (j + 1) _ qd hA hM' (by omega) (by omega) (by omega) (wvPairs_step P st j ws hsj hp)
    · simp only at hpc
      subst hc
      exact .done _ ⟨hpc, _, wvPairs_step P st j ws hsj hp, hA, hM'⟩

set_option maxHeartbeats 1000000 in
theorem wv_head (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (st v2 e lo hi : Nat) (ha : At t P s fr d) (hm : MapW1 P st v2 e lo hi d) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rA rWvb ∧ At t P s fr q.data ∧ MapWvb P st v2 e st q.data)
      ⟨d, rA rWv⟩ := by
  have h1 := fr_load ha.mem .ws
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp .ws rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  have hp : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr SF.ws))) = P.pS := by
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.ws, ptrI, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨hm.c.rax, hm.rsi, ?_, ?_, ?_, hm.c.r12, hm.c.rdx, hm.c.rbx, hm.c.r15⟩⟩
  · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero]
    exact hm.c.rax
  · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero]
    exact hp
  · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero,
      Nat.sub_self, Nat.mul_zero]
    rw [hp]; exact (BitVec.add_zero _).symm

end

end Track3.Targetcell
