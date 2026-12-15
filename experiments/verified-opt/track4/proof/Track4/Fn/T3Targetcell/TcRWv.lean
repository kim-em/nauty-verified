import Track4.Fn.T3Targetcell.TcRWvPure

/-!
# `TSegWv`: `t3_tcR`'s vertex scan (`2 k ≤ nw`) — WIP

Pair build (`.Ltr_Wvb`, do-while, `r9` j, `r14` write pointer): `workset[2 i] = lab[st+i] >> 6`,
`workset[2 i + 1] = bit(lab[st+i])`; then per `v1` (`.Ltr_Wv4`) the early-exit scans.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (at_eq store_eq idx_addrK cond_g32 cond_l64 cond_le64 toInt_ofNat64
  toInt_ofNat32 ofInt_ofBytes_toBytes jb_cond setWidth32_ofNat)

set_option linter.unusedSimpArgs false

/-- The pairs of the cell positions `st .. st + c - 1` in `ws[0 .. 2c)`. -/
def WvPairs (P : TP) (st : Nat) (ws : Nat → BitVec 64) (c : Nat) : Prop :=
  ∀ i < c, ws (2 * i) = BitVec.ofNat 64 ((P.lab (st + i)).toNat / 64) ∧
    ws (2 * i + 1) = bit (P.lab (st + i)).toNat

/-- `.Ltr_Wvb`: `rax` st, `rsi` e, `r9` j, `r13` workset, `r14` workset + 16 (j - st), `r12` lab,
`rdx` 0, `rbx` v2, `r15` bucket. -/
structure MapWvb (P : TP) (st v2 e j : Nat) (d : MachineData) : Prop where
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 st
  rsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 e
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 j
  r13 : d.regs.r13.toBitVec = P.pS
  r14 : d.regs.r14.toBitVec = P.pS + BitVec.ofNat 64 (16 * (j - st))
  r12 : d.regs.r12.toBitVec = P.pl
  rdx : d.regs.rdx.toBitVec = 0#64
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB

/-- The workset after the pair of position `j`. -/
def wvW (P : TP) (st j : Nat) (ws : Nat → BitVec 64) : Nat → BitVec 64 :=
  upd (upd ws (2 * (j - st)) (BitVec.ofNat 64 ((P.lab j).toNat / 64))) (2 * (j - st) + 1)
    (bit (P.lab j).toNat)

section
variable [WellFormedLayout t3tcRProg]

set_option maxHeartbeats 1000000 in
theorem wvb_body2 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hF : Fx P) (st v2 e j : Nat) (ha : At t P s fr d) (hm : MapWvb P st v2 e j d)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 (P.lab j).toNat)
    (hrdi : d.regs.rdi.toBitVec = bit (P.lab j).toNat)
    (hj : j < P.n) (hsj : st ≤ j) (hje : j ≤ e) (hen : e < P.n) (hM : 2 * (j - st) + 1 < P.M) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (j < e ∧ q.pc = rA rWvb ∧
          At t P { s with ws := wvW P st j s.ws } fr q.data ∧ MapWvb P st v2 e (j + 1) q.data) ∨
        (j = e ∧ q.pc = rA 90 ∧
          At t P { s with ws := wvW P st j s.ws } fr q.data ∧ MapWvb P st v2 e (j + 1) q.data))
      ⟨d, rA 83⟩ := by
  have hnl := hF.nlt
  have hMl := hF.Mlt
  have hl := hF.lab j hj
  have hlt : (P.lab j).toNat < P.n := (Int.toNat_lt hl.1).mpr hl.2
  obtain ⟨F, hws⟩ := ws_load ha.mem (i := 2 * (j - st)) (by omega)
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All,
    Track4.Fn.ofNat_toNat_bv, hrcx, rb_ushr6 _ (show (P.lab j).toNat < 2^64 by omega)]
  intro af
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hws ?_
    tsimp
    rw [hm.r14, cellAddr, show 8 * (2 * (j - st)) = 16 * (j - st) by omega]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  have ea : P.pS + BitVec.ofNat 64 (16 * (j - st)) = cellAddr 8 P.pS (2 * (j - st)) := by
    rw [cellAddr, show 8 * (2 * (j - st)) = 16 * (j - st) by omega]
  rw [hm.r14, ea]
  have hm1 := ws_store ha.mem (i := 2 * (j - st)) (by omega) (BitVec.ofNat 64 ((P.lab j).toNat / 64))
  obtain ⟨F2, hws2⟩ := ws_load hm1 (i := 2 * (j - st) + 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hws2 ?_
    tsimp
    rw [hm.r14, cellAddr, show 8 * (2 * (j - st) + 1) = 16 * (j - st) + 8 by omega, ← rb_add,
      BitVec.add_assoc]
    rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  have ea2 : P.pS + BitVec.ofNat 64 (16 * (j - st)) + BitVec.ofInt 64 (Int64.toInt 8) =
      cellAddr 8 P.pS (2 * (j - st) + 1) := by
    rw [cellAddr, show 8 * (2 * (j - st) + 1) = 16 * (j - st) + 8 by omega, ← rb_add,
      BitVec.add_assoc]
    rfl
  rw [hm.r14, ea2, hrdi]
  have hm2 := ws_store hm1 (i := 2 * (j - st) + 1) (by omega) (bit (P.lab j).toNat)
  sym =>
  kstep 3
  tactic =>
  rename_i v14 s14 v9 s9 vc sf
  have hv14 : v14 = P.pS + BitVec.ofNat 64 (16 * (j + 1 - st)) := by
    simp (config := {zetaDelta := true}) only [v14, hm.r14, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [BitVec.add_comm, BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      rb_add, show 16 * (j - st) + 16 = 16 * (j + 1 - st) by omega]
  have hv9 : v9 = BitVec.ofNat 64 (j + 1) := by
    simp (config := {zetaDelta := true}) only [v9, hm.r9, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]; exact rb_succ j
  have hle : ((sf.sf != sf.of) || sf.zf) = decide (j + 1 ≤ e) := by
    have := cond_le64 (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 e)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [show decide (j + 1 ≤ e) = decide (((j + 1 : Nat) : Int) ≤ ((e : Nat) : Int)) from
      decide_eq_decide.mpr Int.ofNat_le.symm, ← this]
    simp (config := {zetaDelta := true}) only [sf, vc, hv9, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, hm.rsi, toInt_ofNat64 (show j + 1 < 2^63 by omega),
      toInt_ofNat64 (show e < 2^63 by omega)]
  clear_value sf vc s9 v9 s14 v14
  subst hv9 hv14
  sym =>
  kstep 1
  tactic =>
  by_cases hc : j + 1 ≤ e
  · simp only [hle, decide_eq_true hc, ↓reduceIte]
    exact .done _ (Or.inl ⟨by omega, rfl, ⟨ha.rsp, ha.df, ha.rom, hm2, ha.fix⟩,
      ⟨hm.rax, hm.rsi, rfl, hm.r13, rfl, hm.r12, hm.rdx, hm.rbx, hm.r15⟩⟩)
  · simp only [hle, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨by omega, rfl, ⟨ha.rsp, ha.df, ha.rom, hm2, ha.fix⟩,
      ⟨hm.rax, hm.rsi, rfl, hm.r13, rfl, hm.r12, hm.rdx, hm.rbx, hm.r15⟩⟩)

set_option maxHeartbeats 1000000 in
theorem wvb_iter (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (hF : Fx P) (st v2 e j : Nat) (ha : At t P s fr d) (hm : MapWvb P st v2 e j d)
    (hj : j < P.n) (hsj : st ≤ j) (hje : j ≤ e) (hen : e < P.n) (hM : 2 * (j - st) + 1 < P.M) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (j < e ∧ q.pc = rA rWvb ∧
          At t P { s with ws := wvW P st j s.ws } fr q.data ∧ MapWvb P st v2 e (j + 1) q.data) ∨
        (j = e ∧ q.pc = rA 90 ∧
          At t P { s with ws := wvW P st j s.ws } fr q.data ∧ MapWvb P st v2 e (j + 1) q.data))
      ⟨d, rA rWvb⟩ := by
  have hnl := hF.nlt
  have hl := hF.lab j hj
  have hnI : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
  have hl2 : P.lab j < 2147483648 := by omega
  obtain ⟨F, h3⟩ := lab_load ha.mem (i := j) hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp; rw [hm.r12, hm.r9, idx_addrK 4 j (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, rb_sxN _ hl.1 hl2]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcn : cnt = (P.lab j).toNat % 64 := by
    simp only [cnt, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hcn
  have key : ∀ q : MachineData, q.regs.rsp = d.regs.rsp → q.df = d.df → q.rom = d.rom →
      q.dmem = d.dmem → MapWvb P st v2 e j q →
      q.regs.rcx.toBitVec = BitVec.ofNat 64 (P.lab j).toNat →
      q.regs.rdi.toBitVec = bit (P.lab j).toNat →
      Eventually (step1 t3tcRProg.toExecutable) (fun q => (j < e ∧ q.pc = rA rWvb ∧
          At t P { s with ws := wvW P st j s.ws } fr q.data ∧ MapWvb P st v2 e (j + 1) q.data) ∨
        (j = e ∧ q.pc = rA 90 ∧
          At t P { s with ws := wvW P st j s.ws } fr q.data ∧ MapWvb P st v2 e (j + 1) q.data)) ⟨q, rA 83⟩ :=
    fun q h1 h2 h3 h4 hq hc hd =>
      wvb_body2 t P s fr q hF st v2 e j (ha.kbCongr h1 h2 h3 h4) hq hc hd hj hsj hje hen hM
  have hm' : ∀ q : MachineData, q.regs.rax = d.regs.rax → q.regs.rsi = d.regs.rsi →
      q.regs.r9 = d.regs.r9 → q.regs.r13 = d.regs.r13 → q.regs.r14 = d.regs.r14 →
      q.regs.r12 = d.regs.r12 → q.regs.rdx = d.regs.rdx → q.regs.rbx = d.regs.rbx →
      q.regs.r15 = d.regs.r15 → MapWvb P st v2 e j q :=
    fun q e1 e2 e3 e4 e5 e6 e7 e8 e9 => ⟨e1 ▸ hm.rax, e2 ▸ hm.rsi, e3 ▸ hm.r9, e4 ▸ hm.r13,
      e5 ▸ hm.r14, e6 ▸ hm.r12, e7 ▸ hm.rdx, e8 ▸ hm.rbx, e9 ▸ hm.r15⟩
  split
  · rename_i hz
    simp only [beq_iff_eq] at hz
    refine key _ rfl rfl rfl rfl (hm' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl ?_
    show _ = (1#64 <<< 63) >>> ((P.lab j).toNat % 64)
    rw [hz]; rfl
  simp only [Kraken.Effects.All]; intro af2
  split
  · split
    · exact key _ rfl rfl rfl rfl (hm' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl
    · simp only [Kraken.Effects.All]; intro of
      exact key _ rfl rfl rfl rfl (hm' _ rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl
  · exfalso; omega

end

end Track3.Targetcell
