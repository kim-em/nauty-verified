import Track4.Sp.Fn.T3Targetcell.SegST3Lib

/-!
# `SegFirst'`: `.Lsc_first` to `.Lsc_N` or `.Lsc_flush` (agent ST3)
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g64 cond_l64 cond_le64 cond_z64
  cond_g32 cond_ge32 cond_l32 toInt_ofNat64 toInt_ofNat32 ofInt_ofBytes_toBytes setWidth32_ofNat
  ofNat64_add_one gen_status THide)

set_option maxRecDepth 100000

section
variable [WellFormedLayout t3sProg]

/-- **`.Lsc_first`**, corrected: `SegFirst` plus `ep + tl ≤ P.nde` (the edges left fit in `e`).
Without a bound on `tl`, `rdx = tl + 1` may wrap (`tl + 1 ≥ 2^63`) and `decq; jle` would not
decide `tl = 0`, so `SegFirst` as frozen is not provable. The composer has the bound from
`SegN0`'s `ep + tl ≤ P.nde` (`n0Loop` returns `ep' + t' = ep + tl`). -/
def SegFirst' : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep tl : Nat) (c : Int),
    Fx P → At t P s fr d → MapN0 P nnt i mx best ep (tl + 1) d →
    d.regs.rax.toBitVec = BitVec.ofInt 64 c → 0 ≤ c → c < nnt → 2 * nnt ≤ P.n →
    ep + tl ≤ P.nde →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P { s with w3 := upd s.w3 (P.n / 2) c } fr st.data ∧
        MapN P nnt i mx best ep tl 1 c 1 st.data ∧
        ((0 < tl ∧ st.pc = tA kN) ∨ (tl = 0 ∧ st.pc = tA kFlush)))
      ⟨d, tA kFirst⟩

set_option maxHeartbeats 1000000 in
/-- `.Lsc_first`'s body. -/
private theorem st3_first (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep tl : Nat) (c : Int)
    (hP : Fx P) (hA : At t P s fr d) (hM : MapN0 P nnt i mx best ep (tl + 1) d)
    (hax : d.regs.rax.toBitVec = BitVec.ofInt 64 c) (hc0 : 0 ≤ c) (hc1 : c < nnt) (hnn : 2 * nnt ≤ P.n)
    (hep : ep + tl ≤ P.nde) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P { s with w3 := upd s.w3 (P.n / 2) c } fr st.data ∧
        MapN P nnt i mx best ep tl 1 c 1 st.data ∧
        ((0 < tl ∧ st.pc = tA kN) ∨ (tl = 0 ∧ st.pc = tA kFlush)))
      ⟨d, tA kFirst⟩ := by
  have htl : tl < 2 ^ 39 := by have := hP.nde; omega
  have e1 : (BitVec.ofNat 64 (tl + 1)).toInt = ((tl + 1 : Nat) : Int) := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 tl).toInt = (tl : Int) := toInt_ofNat64 (by omega)
  have hn := hP.nlt
  have hc31 : c.toNat < 2 ^ 31 := by omega
  have i1 : P.n / 2 < P.c3 := by have := hP.c3; have := hP.n0; omega
  obtain ⟨F, h1⟩ := w3_load hA.mem i1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp
    rw [hM.c.r10]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  have hv : (BitVec.setWidth 32 d.regs.rax.toBitVec).toInt = c := by
    rw [hax, st3_ofInt_nat hc0, setWidth32_ofNat, toInt_ofNat32 hc31, Int.toNat_of_nonneg hc0]
  rw [hv, ← show cellAddr 4 P.w3 (P.n / 2) = d.regs.r10.toBitVec by rw [hM.c.r10]; rfl]
  have hm1 := w3_store hA.mem i1 c
  sym => kstep 4; tactic =>
  rename_i v st
  have hvv : v = BitVec.ofNat 64 tl := by
    simp only [v, hM.rdx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    rw [← ofNat64_add_one]; bv_omega
  have hcnd : (st.sf != st.of || st.zf) = decide (tl = 0) := by
    simp (config := {zetaDelta := true}) only [st, v, hM.rdx, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, st3_dec]
    exact st3_dec_le tl (by omega)
  clear_value v st
  subst hvv
  sym => kstep 1; tactic =>
  simp only [hcnd]
  have hA1 : At t P { s with w3 := upd s.w3 (P.n / 2) c } fr
      { d with dmem := Mem.storeInt d.dmem (cellAddr 4 P.w3 (P.n / 2)) 4 c } :=
    ⟨hA.rsp, hA.df, hA.rom, hm1, hA.fix⟩
  by_cases h0 : tl = 0
  · simp only [decide_eq_true h0, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hA1.st3 rfl rfl rfl rfl,
      ⟨hM.c.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, hM.rsi, rfl, rfl, hax, rfl⟩, Or.inr ⟨h0, rfl⟩⟩
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hA1.st3 rfl rfl rfl rfl,
      ⟨hM.c.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, hM.rsi, rfl, rfl, hax, rfl⟩,
      Or.inl ⟨Nat.pos_of_ne_zero h0, rfl⟩⟩
/-- **`.Lsc_first`**: `SegFirst'`. -/
theorem segFirst_ok' : SegFirst' := by
  intro t P s fr d nnt i mx best ep tl c hP hA hM hax hc0 hc1 hnn hep
  exact st3_first t P s fr d nnt i mx best ep tl c hP hA hM hax hc0 hc1 hnn hep

end

end Track3.SpTargetcell
