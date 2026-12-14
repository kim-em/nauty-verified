import Track4.Sp.Fn.T3Triv.Head2

/-!
# `refine_sg`'s splitter choice: a singleton found at `i < 10` (directives 748-769)

`L40b5e3`/`L40b5e6`: `ACTIVE[i] = ACTIVE[--nactive]`, `DELELEMENT(active, split)`,
`MASH(longcode, split)` into slot `0x28`, `eax = vmark1_val`, on to the trivial pass (770).
-/

namespace Track4.Sp.Fn.T3Triv
open Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr)
open NautyVerified.Spec (SetRep bitAt)
open Track4.Sp.Search (sparse_sparseBit)

section
variable [WellFormedLayout tpProg]

set_option maxHeartbeats 4000000 in
/-- 760-769: `DELELEMENT`'s word store, `MASH` into slot `0x28`, `eax = vmark1_val`. -/
theorem tp_hitB (t : MachineData) (P : RP) (V1 : BV) (s : MachineData) (q lc : Nat)
    (hF : Fixed t P) (hat : At t P V1 s) (hq : q < P.n) (hlc : lc < 2 ^ 31)
    (hcode : BitVec.ofInt 64 (V1.fr .s08) = BitVec.ofNat 64 lc)
    (hrbx : s.regs.rbx.toBitVec = P.pact)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 q)
    (hrdx : s.regs.rdx.toBitVec = bitAt (q % 64))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 q)
    (hst1 : 0 ≤ V1.st1 ∧ V1.st1 < 65536)
    {Q : MachineState → Prop}
    (hK : ∀ (s' : MachineData) (Z : Int), BitVec.ofInt 64 Z = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc q) →
      At t P { V1 with fr := setF V1.fr .s28 Z, aw := pkAw V1.aw q } s' →
      s'.regs.rsp = s.regs.rsp → s'.regs.r15 = s.regs.r15 → s'.regs.r12 = s.regs.r12 →
      s'.regs.r11 = s.regs.r11 → s'.regs.rbp = s.regs.rbp →
      s'.regs.rax.toBitVec = BitVec.ofInt 64 V1.st1 →
      Q ⟨s', tA 22⟩) :
    Eventually (step1 tpProg.toExecutable) Q ⟨s, tA 12⟩ := by
  have hm := hat.mem
  have hrsp := hat.mach.rsp
  have hiM : q / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fa, ha⟩ := aw_load hm hiM
  sym =>
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hn := hF.nm.nlt
  have hrcx1 : s1.regs.rcx.toBitVec = BitVec.ofNat 64 (q / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_lo32, hrcx, pk_sar6 (show q < 2147483648 by omega),
      ofNat_toNat_bv, pk_sw32, pk_sext (show q / 64 < 2147483648 by omega)]
  have hrdx1 : s1.regs.rdx.toBitVec = ~~~bitAt (q % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [hrdx, Nat.shiftRight_zero, ofNat_toNat_bv]
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = s.dmem ∧
      s1.regs.r15 = s.regs.r15 ∧ s1.regs.r12 = s.regs.r12 ∧ s1.regs.r11 = s.regs.r11 ∧
      s1.regs.rbp = s.regs.rbp ∧ s1.regs.rax = s.regs.rax ∧ s1.regs.rbx = s.regs.rbx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (e1.2.2.2.1 ▸ ha) ?_
    kaddr
    rw [e1.2.2.2.2.2.2.2.2.2, hrbx, hrcx1, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq (e1.2.2.2.1 ▸ ha) ?_
    kaddr
    rw [e1.2.2.2.2.2.2.2.2.2, hrbx, hrcx1, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hmA := hat.mach.rom.2
  have hA8 : s1.regs.rbx.toBitVec + BitVec.ofInt 64 (s1.regs.rcx.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (q / 64) := by
    rw [e1.2.2.2.2.2.2.2.2.2, hrbx, hrcx1, pk_idx8 (by omega)]
  have hV8 : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V1.aw (q / 64)))) &&&
      s1.regs.rdx.toBitVec) = pkAw V1.aw q (q / 64) := by
    rw [Track4.words, pk_word, hrdx1, pkAw, if_pos rfl, BitVec.and_comm]
  rw [hA8, hV8]
  have hm2 := aw_store hm hiM (pkAw V1.aw q (q / 64))
  have hab2 := hmA.store ha (Int.toBytes_length _ _) (pkAw V1.aw q (q / 64)).toInt
  have hpk : (fun w => if w = q / 64 then pkAw V1.aw q (q / 64) else V1.aw w) = pkAw V1.aw q := by
    funext w; by_cases h : w = q / 64
    · subst h; rw [if_pos rfl]
    · rw [if_neg h, pkAw, if_neg h]
  rw [hpk] at hm2
  rw [← e1.2.2.2.1] at hm2 hab2
  generalize Mem.storeInt s1.dmem (cellAddr 8 P.pact (q / 64)) 8 (pkAw V1.aw q (q / 64)).toInt = m2 at hm2 hab2 ⊢
  obtain ⟨F8, h8⟩ := fr_load hm2 .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h8 ?_
    kaddr; rw [e1.1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  rename_i va _
  have hrax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 q := by rw [e1.2.2.2.2.2.2.2.2.1]; exact hrax
  have hva : BitVec.setWidth 64 va = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc q) := by
    simp (config := { zetaDelta := true }) only [va, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.setWidth_eq, show RSF.s08.width = 8 from rfl,
      ofInt_ofBytes_toBytes 64 8 rfl, hcode, hrax1]
    rw [BitVec.ofNat_toNat]; exact pk_mash_bv lc q hlc (by omega)
  obtain ⟨F28, h28⟩ := fr_load hm2 .s28
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h28 ?_
    kaddr; rw [e1.1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hA' : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s1.regs.rsp.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 40)) =
      P.r - 184#64 + BitVec.ofNat 64 RSF.s28.off := by
    kaddr; rw [e1.1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  rw [hA']
  generalize hZ : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.setWidth 64 va).toNat).toNat).toInt = Z
  have hZ' : BitVec.ofInt 64 Z = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc q) := by
    rw [← hZ, BitVec.ofInt_toInt, ofNat_toNat_bv, ofNat_toNat_bv, hva]
  have hm3 := fr_store hm2 .s28 Z
  have hab3 := hab2.store h28 (Int.toBytes_length _ _) Z
  rw [show RSF.s28.width = 8 from rfl] at hm3 hab3
  generalize Mem.storeInt m2 (P.r - 184#64 + BitVec.ofNat 64 RSF.s28.off) 8 Z = m3 at hm3 hab3 ⊢
  have hs1 := st1_load hm3
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hs1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ (hK _ Z hZ' ⟨⟨?_, ?_, ?_, hab3⟩, pk_frOk hat.fr .s28 Z (by decide), hm3⟩
    ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals try (first | exact e1.1 | exact e1.2.2.2.2.1 | exact e1.2.2.2.2.2.1 |
    exact e1.2.2.2.2.2.2.1 | exact e1.2.2.2.2.2.2.2.1)
  · show s1.regs.rsp.toBitVec = _; rw [e1.1]; exact hrsp
  · show s1.df = _; rw [e1.2.1]; exact hat.mach.df
  · show s1.rom = _; rw [e1.2.2.1]; exact hat.mach.rom.1
  · show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 16 (Int.ofBytes (Int.toBytes 2 V1.st1)))) = _
    rw [ofInt_ofBytes_toBytes 16 2 rfl, pk_zx16 hst1.1 hst1.2]

theorem tp_bit_addr {j : Nat} (hj : j < 64) :
    0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4266656) = cellAddr 8 sparseBit j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4266656 = 4266656 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [BitVec.zero_add, show BitVec.ofInt 64 (4266656 : Int) = 4266656#64 from rfl]
  bv_omega

/-- Normalise the values `kstep` leaves. -/
macro "tp_tsimp" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, ofInt_disp_zero,
  BitVec.add_zero, ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.shiftRight_zero])

section Rom
use_load_rom

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rdx,8), %rdx` (11). -/
theorem tp_rom11 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 tpProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdx := ⟨bitAt j⟩ } }, tA 12⟩) :
    Eventually (step1 tpProg.toExecutable) Q ⟨s, tA 11⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    tp_tsimp
    rw [hrdx, tp_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    tp_tsimp
    rw [hrdx, tp_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end Rom

set_option maxHeartbeats 1000000 in
/-- `L40b5e6` (750): the singleton `ACTIVE[i]` at `rcx`. -/
theorem tp_hit (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hS : PkScan t P st V s) (i : Nat) (hi : i < min st.queue.size 10)
    (hc : st.ptn[st.queue[i]!]! ≤ P.level)
    (hb : ∀ j < i, ¬ st.ptn[st.queue[j]!]! ≤ P.level)
    (hrcx : s.regs.rcx.toBitVec = cellAddr 4 P.p2 i)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 st.queue[i]!)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 st.queue[i]!)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[i]!)) :
    Eventually (step1 tpProg.toExecutable)
      (PickOut t P st fun j => tA (j - 748))
      ⟨s, tA 2⟩ := by
  have hm := hS.at_.mem
  have hrsp := hS.at_.mach.rsp
  obtain ⟨F40, h40⟩ := fr_load hm .s40
  obtain ⟨F24, h24⟩ := fr_load hm .s24
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h40 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h24 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq h24 ?_
    try kaddr
    rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hsz := hS.sti.qle
  have hnl := hF.nm.nlt
  have hip : i < st.queue.size := by omega
  have hq := pk_queue_lt hS.sti hip
  have hl1 : st.queue.size - 1 < st.queue.size := by omega
  have hq1 := pk_queue_lt hS.sti hl1
  have hc2 := hF.c2
  simp only [show RSF.s24.width = 4 from rfl, show RSF.s40.width = 8 from rfl,
    ofInt_ofBytes_toBytes 32 4 rfl, ofInt_ofBytes_toBytes 64 8 rfl, hS.rep.nactive, hS.s40]
  have hA24 : s.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 36) =
      P.r - 184#64 + BitVec.ofNat 64 RSF.s24.off := by
    rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  rw [hA24]
  generalize hY : (BitVec.ofNat 32 st.queue.size - 1#32).toInt = Y
  have hY' : BitVec.ofInt 32 Y = BitVec.ofNat 32 (st.queue.size - 1) := by
    rw [← hY, BitVec.ofInt_toInt]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hm1 := fr_store hm .s24 Y
  have hab1 := hS.at_.mach.rom.2.store h24 (Int.toBytes_length _ _) Y
  rw [show RSF.s24.width = 4 from rfl] at hm1 hab1
  generalize Mem.storeInt s.dmem (P.r - 184#64 + BitVec.ofNat 64 RSF.s24.off) 4 Y = m1 at hm1 hab1 ⊢
  obtain ⟨F24', h24'⟩ := fr_load hm1 .s24
  obtain ⟨Fw, hw⟩ := w2_load hm1 (show st.queue.size - 1 < P.c2 by omega)
  obtain ⟨Fa, ha⟩ := pk_pact_load hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h24' ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access]
  have hsi : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s24.width
      (setF V.fr RSF.s24 Y RSF.s24)))) = BitVec.ofNat 64 (st.queue.size - 1) := by
    rw [setF_self, show RSF.s24.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, hY',
      pk_sext (by omega)]
  rw [hsi]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw ?_
    kaddr
    exact pk_ca _ _ _
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access]
  obtain ⟨Fw', hw'⟩ := w2_load hm1 (Nat.lt_of_lt_of_le (show i < P.n by omega) hF.c2)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw' ?_
    kaddr
    exact hrcx.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hW : (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32
      (Int.ofBytes (Int.toBytes 4 (V.w2 (st.queue.size - 1)))))).toNat).toNat).toInt =
      V.w2 (st.queue.size - 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hS.rep.queue _ hl1, pk_ofInt32_nat, ofNat_toNat_bv,
      pk_sw32, toInt_ofNat32 (by omega)]
  have hAc : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rcx.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 0)) = cellAddr 4 P.p2 i := by
    kaddr; exact hrcx
  rw [hW, hAc, ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
  have hm2 := w2_store hm1 (Nat.lt_of_lt_of_le (show i < P.n by omega) hF.c2) (V.w2 (st.queue.size - 1))
  have hab2 := hab1.store hw' (Int.toBytes_length _ _) (V.w2 (st.queue.size - 1))
  generalize Mem.storeInt m1 (cellAddr 4 P.p2 i) 4 (V.w2 (st.queue.size - 1)) = m2 at hm2 hab2 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vd _
  have hvd : BitVec.setWidth 64 vd = BitVec.ofNat 64 (st.queue[i]! % 64) := by
    simp (config := { zetaDelta := true }) only [vd, pk_lo32, hrdx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.shiftRight_zero]
    rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hst := hS.rep.marks.st1
  have hlc := hS.sti.code
  refine tp_rom11 _ (st.queue[i]! % 64) (Nat.mod_lt _ (by decide)) (by exact hS.at_.mach.rom.1)
    (by exact hab2) (by exact hvd) ?_
  refine tp_hitB t P { V with fr := setF V.fr .s24 Y, w2 := upd V.w2 i (V.w2 (st.queue.size - 1)) }
    _ st.queue[i]! st.longcode hF ?_ hq hlc ?_ ?_ ?_ ?_ ?_
    (show 0 ≤ V.st1 ∧ V.st1 < 65536 from ⟨by omega, by omega⟩) ?_
  · exact ⟨⟨hrsp, hS.at_.mach.df, hS.at_.mach.rom.1, hab2⟩, pk_frOk hS.at_.fr .s24 Y (by decide), hm2⟩
  · show BitVec.ofInt 64 (setF V.fr .s24 Y .s08) = _
    rw [setF_ne _ _ (by decide)]; exact hS.code
  · exact rfl
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rdx.toNat)).setWidth 32 = _
    rw [pk_lo32, hrdx]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · exact rfl
  · exact hrax
  · intro s' Z hZ hat' e1 e2 e3 e4 e5 hrax'
    exact (pk_out (pk_position_found P.level st hi hc hb) hip hS.lt hS.sti hS.rep
      (setF (setF V.fr .s24 Y) .s28 Z) (upd V.w2 i (V.w2 (st.queue.size - 1))) (fun _ _ => rfl)
      (by rw [setF_ne _ _ (by decide), setF_self]; exact hY')
      (by rw [setF_self]; exact hZ)
      (by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hS.s40) hat'
      ⟨by rw [e2]; exact hS.regs.lab, by rw [e3]; exact hS.regs.ptn, by rw [e4]; exact hS.regs.level⟩
      (by rw [e5]; exact hrbp) hrax' (Or.inl ⟨rfl, hc⟩))

set_option maxHeartbeats 1000000 in
/-- `L40b5e3` (748): the first entry is a singleton; `rcx = rbx = &ACTIVE[0]`. -/
theorem tp_748 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hS : PkScan t P st V s) (hc : st.ptn[st.queue[0]!]! ≤ P.level)
    (hrbx : s.regs.rbx.toBitVec = P.p2)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 st.queue[0]!)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 st.queue[0]!)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[0]!)) :
    Eventually (step1 tpProg.toExecutable)
      (PickOut t P st fun j => tA (j - 748))
      ⟨s, tA 0⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact tp_hit t P st V _ hF (pk_scan_regs hS _ rfl rfl rfl rfl rfl rfl rfl) 0
    (by have := hS.ne; omega) hc (fun j hj => absurd hj (Nat.not_lt_zero _))
    (by show s.regs.rbx.toBitVec = _; rw [hrbx]; simp [cellAddr]) hrdx hrax hrbp

end

/-- `PickOut` after a singleton pick: its `PassIn` branch at `t3s_tp950` (22). -/
theorem tp_conv [WellFormedLayout tpProg] {t : MachineData} {P : RP} {st : RefineSt P.n}
    {m : MachineState} (hlt : st.numcells < P.n)
    (hc : st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level)
    (h : PickOut t P st (fun j => tA (j - 748)) m) :
    m.pc = tA 22 ∧ st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level ∧
      ∃ V', PassIn t P (preSplit (RefineSt.position P.level st) st)
        st.queue[RefineSt.position P.level st]! V' m.data := by
  rcases h with ⟨_, hn, _⟩ | ⟨_, V', hP, ⟨hpc, hc'⟩ | ⟨_, hl, _⟩⟩
  · omega
  · exact ⟨hpc, hc', V', hP⟩
  · omega

/-- **`t3s_tp963`** (0). -/
theorem seg_pick963 : SegPick963 := by
  intro _ t P st V s hF hS hc hrbx hrdx hrax hrbp
  have hpos : RefineSt.position P.level st = 0 :=
    pk_position_found P.level st (by have := hS.ne; omega) hc (fun j hj => absurd hj (Nat.not_lt_zero _))
  refine ev_post (tp_748 t P st V s hF hS hc hrbx hrdx hrax hrbp) ?_
  intro m h
  exact tp_conv hS.lt (by rw [hpos]; exact hc) h

/-- **`t3s_tp887`** (2). -/
theorem seg_pick887 : SegPick887 := by
  intro _ t P st V s hF hS i hi hc hb hrcx hrdx hrax hrbp
  have hpos : RefineSt.position P.level st = i := pk_position_found P.level st hi hc hb
  refine ev_post (tp_hit t P st V s hF hS i hi hc hb hrcx hrdx hrax hrbp) ?_
  intro m h
  exact tp_conv hS.lt (by rw [hpos]; exact hc) h

end Track4.Sp.Fn.T3Triv
