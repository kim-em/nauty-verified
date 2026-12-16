import Track4.Sp.Fn.T3Targetcell.SegNLib
import Track4.Shared.Lib.Nauty

/-!
# `SegN`, `.Lsc_new` (agent ST4): `HITS[cur] += run; cur = c; run = 1;` and the push
`if (HITS[c] == 0) STACK[hc++] = c;`, to `.Lsc_Nnext`.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track3.Refine (at_eq store_eq ofInt_ofBytes_toBytes toInt_sx32 toInt_ofInt32 toInt_ofNat64
  idx_addrK cond_z32)

variable [WellFormedLayout t3sProg]
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1000000 in
/-- `.Lsc_new` to directive 151: `HITS[cur] += run; cur = c; run = 1`. -/
theorem ST4_new1 (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep k hc : Nat) (cur : Int) (run : Nat) (w3 : Nat → Int)
    (c : Int) (hF : Fx P) (ha : At t P { s with w3 := w3 } fr d)
    (hm : MapN P nnt i mx best ep k hc cur run d)
    (hax : d.regs.rax.toBitVec = BitVec.ofInt 64 c) (hc0 : 0 ≤ cur) (hcn : cur < nnt)
    (hnn : 2 * nnt ≤ P.n) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA 151 ∧
        At t P { s with w3 := upd w3 cur.toNat (i32 (w3 cur.toNat + (run : Int))) } fr st.data ∧
        MapN P nnt i mx best ep k hc c 1 st.data ∧ st.data.regs.rax.toBitVec = BitVec.ofInt 64 c)
      ⟨d, tA kNew⟩ := by
  have hnl := hF.nlt
  have hc3 := hF.c3
  have hcurl : cur.toNat < nnt := by omega
  obtain ⟨F, h1⟩ := w3_load ha.mem (i := cur.toNat) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp
    rw [hm.c.r9, hm.rbp, ST4_ofInt_nat hc0, idx_addrK 4 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp
    rw [hm.c.r9, hm.rbp, ST4_ofInt_nat hc0, idx_addrK 4 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hm.c.r9, hm.rbp, ST4_ofInt_nat hc0, idx_addrK 4 _ (by omega), ← cellAddr, hm.r11,
    ST4_add32]
  have hm1 := w3_store ha.mem (i := cur.toNat) (by omega) (i32 (w3 cur.toNat + (run : Int)))
  generalize hS : (StatusFlags.mk _ _ _ _ _ _) = S
  sym =>
  kstep 2
  tactic =>
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩,
    ⟨ST4_MapC_congr hm.c rfl rfl rfl rfl rfl rfl rfl rfl rfl, hm.rsi, hm.rdx, hm.rbx, hax, rfl⟩, hax⟩

set_option maxHeartbeats 1000000 in
/-- Directive 151: `if (HITS[c] == 0) STACK[hc++] = c;`, to `.Lsc_Nnext`. -/
theorem ST4_new2 (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best ep k hc : Nat) (w3 : Nat → Int)
    (c : Int) (hF : Fx P) (ha : At t P { s with w3 := w3 } fr d)
    (hm : MapN P nnt i mx best ep k hc c 1 d)
    (hax : d.regs.rax.toBitVec = BitVec.ofInt 64 c) (hH : HitsI nnt w3)
    (hd0 : 0 ≤ c) (hdn : c < nnt) (hnn : 2 * nnt ≤ P.n)
    (hpush : w3 c.toNat = 0 → hc + 1 ≤ nnt) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kNnext ∧
        ((w3 c.toNat = 0 ∧ At t P { s with w3 := upd w3 (P.n / 2 + hc) c } fr st.data ∧
          MapN P nnt i mx best ep k (hc + 1) c 1 st.data) ∨
         (w3 c.toNat ≠ 0 ∧ At t P { s with w3 := w3 } fr st.data ∧
          MapN P nnt i mx best ep k hc c 1 st.data)))
      ⟨d, tA 151⟩ := by
  have hnl := hF.nlt
  have hc3 := hF.c3
  have hcl : c.toNat < nnt := by omega
  have hw1 := hH c.toNat hcl
  obtain ⟨F1, h2⟩ := w3_load ha.mem (i := c.toNat) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp
    rw [hm.c.r9, hax, ST4_ofInt_nat hd0, idx_addrK 4 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hz : (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (w3 c.toNat))) - 0#32 == BitVec.zero 32) =
      decide (w3 c.toNat = 0) := by
    rw [cond_z32, ofInt_ofBytes_toBytes 32 4 rfl, decide_eq_decide]
    constructor
    · intro h
      have := congrArg BitVec.toInt h
      rw [toInt_ofInt32 hw1.1 hw1.2] at this
      exact this
    · intro h; rw [h]; rfl
  rw [hz]
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : w3 c.toNat = 0
  · simp only [decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hhc := hpush h0
    have hidx : P.n / 2 + hc < P.c3 := by omega
    have hadr : P.w3 + BitVec.ofNat 64 (4 * (P.n / 2)) +
        BitVec.ofInt 64 ((BitVec.ofNat 64 hc).toInt * ((4 : Nat) : Int)) =
        cellAddr 4 P.w3 (P.n / 2 + hc) := by
      rw [idx_addrK 4 _ (by omega), BitVec.add_assoc, ST4_add, cellAddr, Nat.mul_add]
    obtain ⟨Fs, hs⟩ := w3_load ha.mem (i := P.n / 2 + hc) hidx
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hs ?_
      tsimp
      rw [hm.c.r10, hm.rbx, hadr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hm.c.r10, hm.rbx, hadr, hax, ST4_low32 (by omega) (by omega)]
    have hm2 := w3_store ha.mem hidx c
    sym =>
    kstep 1
    tactic =>
    rename_i vb _
    have hvb : vb = BitVec.ofNat 64 (hc + 1) := by
      simp (config := {zetaDelta := true}) only [vb, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        hm.rbx]
      rw [← ST4_add]; rfl
    clear_value vb; subst hvb
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, Or.inl ⟨h0, ⟨ha.rsp, ha.df, ha.rom, hm2, ha.fix⟩,
      ⟨ST4_MapC_congr hm.c rfl rfl rfl rfl rfl rfl rfl rfl rfl, hm.rsi, hm.rdx, rfl, hm.rbp,
        hm.r11⟩⟩⟩
  · simp only [decide_eq_false h0, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, Or.inr ⟨h0, ST4_At_congr ha rfl rfl rfl rfl,
      ⟨ST4_MapC_congr hm.c rfl rfl rfl rfl rfl rfl rfl rfl rfl, hm.rsi, hm.rdx, hm.rbx, hm.rbp,
        hm.r11⟩⟩⟩

end Track3.SpTargetcell
