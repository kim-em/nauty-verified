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

/-- `.Ltr_Wv4`: `rcx` v1, `rdx` c2, `r12` g, `r11` wpc, `rbp` m, `r13` workset + 16 (pair 1),
`r14` workset + 16 k (the end of the pairs), `rbx` v2, `r15` bucket. -/
structure MapWv4 (P : TP) (nnt st e v2 v1 : Nat) (c2 : Int) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 v1
  rdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 c2
  r12 : d.regs.r12.toBitVec = P.g
  r11 : d.regs.r11.toBitVec = P.pW + BitVec.ofNat 64 (4 * nnt)
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 P.M
  r13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 16
  r14 : d.regs.r14.toBitVec = P.pS + BitVec.ofNat 64 (16 * (e + 1 - st))
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB

set_option maxHeartbeats 1000000 in
theorem wv_mid (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt st v2 e : Nat) (ha : At t P s fr d) (hN : FrNnt P fr nnt)
    (hm : MapWvb P st v2 e (e + 1) d) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => q.pc = rA rWv4 ∧ At t P s fr q.data ∧ MapWv4 P nnt st e v2 0 0 q.data)
      ⟨d, rA 90⟩ := by
  have hg := fr_load ha.mem SF.g
  have hw := fr_load ha.mem SF.wpc
  have hmm := fr_load ha.mem SF.m
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp
    exact slot_eq0 ha.rsp
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw ?_
    tsimp; exact slot_eq ha.rsp .wpc rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hmm ?_
    tsimp; exact slot_eq ha.rsp .m rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_ofInt8, hN.wpc,
    ha.fix.m, ha.fix.g, BitVec.ofInt_toInt, BitVec.ofInt_natCast, Track4.Fn.ofNat_toNat_u64,
    Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, BitVec.setWidth_eq]
  rename_i v13 _ x _
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
  have h13 : v13 = P.pS + BitVec.ofNat 64 16 := by
    simp (config := {zetaDelta := true}) only [v13, Track4.Fn.ofNat_toNat_bv, Nat.shiftRight_zero,
      hm.r13]
    first | rfl | exact BitVec.add_comm _ _
  clear_value x v13; subst hx h13
  refine .done _ ⟨rfl, ha.kbCongr rfl rfl rfl rfl,
    ⟨rfl, ?_, rfl, rfl, rfl, rfl, ?_, hm.rbx, hm.r15⟩⟩
  · rw [hm.rdx]; rfl
  · exact hm.r14

end

end Track3.Targetcell
