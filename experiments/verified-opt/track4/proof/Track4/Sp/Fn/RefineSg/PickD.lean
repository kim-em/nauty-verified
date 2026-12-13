import Track4.Sp.Fn.RefineSg.PickC
import Track4.Sp.Fn.Search.Spec
import Track4.Lib.IO

/-!
# `refine_sg`'s splitter choice: the last queue entry (directives 418-442)

`L40b0df`: no singleton among the first `min nactive 10` entries: `split = ACTIVE[--nactive]`,
`DELELEMENT(active, split)`, `MASH(longcode, split)` into slot `0x28`, `eax = vmark1_val`,
`r9d = eax + 1`, then `ptn[split] ≤ level` to the trivial pass (770), else the nontrivial (443).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr)
open NautyVerified.Spec (SetRep bitAt)
open Track4.Sp.Search (sparse_sparseBit)

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- 431-442: `DELELEMENT`'s word store, `MASH` into slot `0x28`, `eax = vmark1_val`,
`r9d = eax + 1`, `ptn[split]` against `level`. -/
theorem pk_lastB (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (Y : Int) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hrep : Rep P V st) (hsti : StI P st) (hlt : st.numcells < P.n)
    (hne : 0 < st.queue.size)
    (hpos : RefineSt.position P.level st = st.queue.size - 1)
    (hY : BitVec.ofInt 32 Y = BitVec.ofNat 32 (st.queue.size - 1))
    (hcode : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 st.longcode)
    (h40 : BitVec.ofInt 64 (V.fr .s40) = P.p2)
    (hat : At t P { V with fr := setF V.fr .s24 Y } s) (hregs : LoopRegs P s)
    (hrbx : s.regs.rbx.toBitVec = P.pact)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (st.queue[st.queue.size - 1]! / 64))
    (hrax : s.regs.rax.toBitVec = bitAt (st.queue[st.queue.size - 1]! % 64))
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 st.queue[st.queue.size - 1]!)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.ptn[st.queue[st.queue.size - 1]!]!)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[st.queue.size - 1]!)) :
    Eventually (step1 refineSgProg.toExecutable)
      (PickOut t P st fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 431⟩ := by
  have hm := hat.mem
  have hrsp := hat.mach.rsp
  have hl1 : st.queue.size - 1 < st.queue.size := by omega
  have hq := pk_queue_lt hsti hl1
  have hn := hF.nm.nlt
  have hiM : st.queue[st.queue.size - 1]! / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fa, ha⟩ := aw_load hm hiM
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrcx1 : s1.regs.rcx.toBitVec = BitVec.ofNat 64 (st.queue[st.queue.size - 1]! / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_lo32, hrcx,
      pk_sext (show st.queue[st.queue.size - 1]! / 64 < 2147483648 by omega)]
  have hrax1 : s1.regs.rax.toBitVec = ~~~bitAt (st.queue[st.queue.size - 1]! % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, ofNat_toNat_bv]
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = s.dmem ∧
      s1.regs.r15 = s.regs.r15 ∧ s1.regs.r12 = s.regs.r12 ∧ s1.regs.r11 = s.regs.r11 ∧
      s1.regs.rbp = s.regs.rbp ∧ s1.regs.rsi = s.regs.rsi ∧ s1.regs.rbx = s.regs.rbx ∧
      s1.regs.rdx = s.regs.rdx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (e1.2.2.2.1 ▸ ha) ?_
    kaddr
    rw [e1.2.2.2.2.2.2.2.2.2.1, hrbx, hrcx1, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq (e1.2.2.2.1 ▸ ha) ?_
    kaddr
    rw [e1.2.2.2.2.2.2.2.2.2.1, hrbx, hrcx1, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hmA := hat.mach.rom.2
  have hA8 : s1.regs.rbx.toBitVec + BitVec.ofInt 64 (s1.regs.rcx.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (st.queue[st.queue.size - 1]! / 64) := by
    rw [e1.2.2.2.2.2.2.2.2.2.1, hrbx, hrcx1, pk_idx8 (by omega)]
  have hV8 : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8
      (Track4.words V.aw (st.queue[st.queue.size - 1]! / 64)))) &&& s1.regs.rax.toBitVec) =
      pkAw V.aw st.queue[st.queue.size - 1]! (st.queue[st.queue.size - 1]! / 64) := by
    rw [Track4.words, pk_word, hrax1, pkAw, if_pos rfl, BitVec.and_comm]
  rw [hA8, hV8]
  generalize hqq : st.queue[st.queue.size - 1]! = q at hq hiM ha hA8 hV8 hrsi hrdx hrbp ⊢
  have hm2 := aw_store hm hiM (pkAw V.aw q (q / 64))
  have hab2 := hmA.store ha (Int.toBytes_length _ _) (pkAw V.aw q (q / 64)).toInt
  have hpk : (fun w => if w = q / 64 then pkAw V.aw q (q / 64) else V.aw w) = pkAw V.aw q := by
    funext w; by_cases h : w = q / 64
    · subst h; rw [if_pos rfl]
    · rw [if_neg h, pkAw, if_neg h]
  rw [hpk] at hm2
  rw [← e1.2.2.2.1] at hm2 hab2
  generalize Mem.storeInt s1.dmem (cellAddr 8 P.pact (q / 64)) 8 (pkAw V.aw q (q / 64)).toInt = m2 at hm2 hab2 ⊢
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
  have hlc : st.longcode < 2 ^ 31 := hsti.code
  have hrsi1 : s1.regs.rsi.toBitVec = BitVec.ofNat 64 q := by rw [e1.2.2.2.2.2.2.2.2.1]; exact hrsi
  have hva : BitVec.setWidth 64 va = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode q) := by
    simp (config := { zetaDelta := true }) only [va, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.setWidth_eq, setF_ne _ _ (show RSF.s08 ≠ RSF.s24 by decide),
      show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hcode, hrsi1]
    rw [BitVec.ofNat_toNat, BitVec.add_comm]; exact pk_mash_bv st.longcode q hlc (by omega)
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
  have hZ' : BitVec.ofInt 64 Z = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode q) := by
    rw [← hZ, BitVec.ofInt_toInt, ofNat_toNat_bv, ofNat_toNat_bv, hva]
  have hm3 := fr_store hm2 .s28 Z
  have hab3 := hab2.store h28 (Int.toBytes_length _ _) Z
  rw [show RSF.s28.width = 8 from rfl] at hm3 hab3
  generalize Mem.storeInt m2 (P.r - 184#64 + BitVec.ofNat 64 RSF.s28.off) 8 Z = m3 at hm3 hab3 ⊢
  have r439 := hAd.ripB.r439
  have hs1 := st1_load hm3
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r439]
    exact at_eq hs1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hst := hrep.marks.st1
  have hst1 : 0 ≤ V.st1 ∧ V.st1 < 65536 := ⟨by omega, by omega⟩
  have hr9 : s2.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V.st1 + 1) := by
    subst hs2
    simp only [address_size, ofInt_ofBytes_toBytes 16 2 rfl, pk_zx16 hst1.1 hst1.2]
    rw [ofNat_toNat_bv, BitVec.ofInt_toInt, show Int64.toInt 1 = 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt]
    omega
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = m3 ∧
      s2.regs.r15 = s.regs.r15 ∧ s2.regs.r12 = s.regs.r12 ∧ s2.regs.r11 = s.regs.r11 ∧
      s2.regs.rbp = s.regs.rbp ∧ s2.regs.rdx = s.regs.rdx := by
    subst hs2
    exact ⟨e1.1, e1.2.1, e1.2.2.1, rfl, e1.2.2.2.2.1, e1.2.2.2.2.2.1, e1.2.2.2.2.2.2.1,
      e1.2.2.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.2.2.2⟩
  have hrax2 : s2.regs.rax.toBitVec = BitVec.ofInt 64 V.st1 := by
    subst hs2
    show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 16 (Int.ofBytes (Int.toBytes 2 V.st1)))) = _
    rw [ofInt_ofBytes_toBytes 16 2 rfl, pk_zx16 hst1.1 hst1.2]
  clear hs2
  have hrdx2 : s2.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.ptn[q]! := by
    rw [e2.2.2.2.2.2.2.2.2]; exact hrdx
  have hlv2 : s2.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level := by
    rw [e2.2.2.2.2.2.2.1]; exact hregs.level
  have hat3 : At t P { V with fr := setF (setF V.fr .s24 Y) .s28 Z, aw := pkAw V.aw q } s2 :=
    ⟨⟨by rw [e2.1]; exact hrsp, by rw [e2.2.1]; exact hat.mach.df,
      by rw [e2.2.2.1]; exact hat.mach.rom.1, by rw [e2.2.2.2.1]; exact hab3⟩,
      pk_frOk hat.fr .s28 Z (by decide), by rw [e2.2.2.2.1]; exact hm3⟩
  have hregs3 : LoopRegs P s2 :=
    ⟨by rw [e2.2.2.2.2.1]; exact hregs.lab, by rw [e2.2.2.2.2.2.1]; exact hregs.ptn, hlv2⟩
  have hrbp3 : s2.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * q) := by
    rw [e2.2.2.2.2.2.2.2.1]; exact hrbp
  have hps := hrep.ptnSmall _ hq
  have hlv := hF.levlt
  sym =>
  kstep 1
  tactic =>
  rename_i vt fl
  have hvt : vt = BitVec.ofNat 32 st.ptn[q]! - BitVec.ofNat 32 P.level := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero]
    rw [ofNat_toNat_bv, ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.ofNat_toNat, hrdx2, hlv2]
  clear_value vt
  subst hvt
  simp (config := { zetaDelta := true }) only [fl, Nat.shiftRight_zero, ofNat_toNat_bv,
    BitVec.ofNat_toNat, hrdx2, hlv2]
  have hfl := pk_sub_flags st.ptn[q]! P.level hps hlv
  rw [hfl.1, hfl.2.1, hfl.2.2]
  have hp1 : st.queue.size - 1 < st.queue.size := by omega
  have hout : ∀ (f : StatusFlags) (s' : MachineState), s'.data = { s2 with status := f } →
      ((s'.pc = refineSgProg.toExecutable.addrOf (min 770 1555) ∧ st.ptn[q]! ≤ P.level) ∨
        (s'.pc = refineSgProg.toExecutable.addrOf (min 443 1555) ∧ P.level < st.ptn[q]! ∧
          s'.data.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V.st1 + 1))) →
      PickOut t P st (fun j => refineSgProg.toExecutable.addrOf (min j 1555)) s' := by
    intro f s' hd hex
    obtain ⟨d', pc'⟩ := s'
    simp only at hd hex
    subst hd
    subst hqq
    exact pk_out hpos hp1 hlt hsti hrep (setF (setF V.fr .s24 Y) .s28 Z) V.w2
      (fun i hi => by rw [if_neg (by omega)])
      (by rw [setF_ne _ _ (by decide), setF_self]; exact hY) (by rw [setF_self]; exact hZ')
      (by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact h40)
      (pk_at_status hat3 f) ⟨hregs3.lab, hregs3.ptn, hregs3.level⟩ hrbp3 hrax2 hex
  by_cases hle : st.ptn[q]! ≤ P.level
  · rcases Nat.lt_or_ge st.ptn[q]! P.level with h3 | h3
    · simp only [decide_eq_true h3, decide_eq_false (Nat.ne_of_lt h3)]
      sym =>
      kstep 1
      tactic =>
      simp only [if_true]
      sym =>
      kstep 0
      tactic =>
      exact .done _ (hout _ _ rfl (Or.inl ⟨rfl, hle⟩))
    · simp only [decide_eq_false (Nat.not_lt_of_ge h3), decide_eq_true (show st.ptn[q]! = P.level by omega)]
      sym =>
      kstep 1
      tactic =>
      simp only [if_true]
      sym =>
      kstep 0
      tactic =>
      exact .done _ (hout _ _ rfl (Or.inl ⟨rfl, hle⟩))
  · simp only [decide_eq_false (show ¬ st.ptn[q]! < P.level by omega),
      decide_eq_false (show ¬ st.ptn[q]! = P.level by omega)]
    sym =>
    kstep 1
    tactic =>
    simp only [if_false]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (hout _ _ rfl (Or.inr ⟨rfl, by omega, hr9⟩))

section Rom
use_load_rom

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rax,8), %rax` (430). -/
theorem pk_rom430 {Q : MachineState → Prop} (s : MachineData) (j : Nat)
    (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rax := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 431⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 430⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    pk_tsimp
    rw [hrax, pk_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    pk_tsimp
    rw [hrax, pk_bit_addr hj, hrom]
    exact sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end Rom

set_option maxHeartbeats 2000000 in
/-- `L40b0df` (418). -/
theorem pk_last (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hS : PkScan t P st V s)
    (hb : ∀ j < min st.queue.size 10, ¬ st.ptn[st.queue[j]!]! ≤ P.level) :
    Eventually (step1 refineSgProg.toExecutable)
      (PickOut t P st fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 418⟩ := by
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
  have hne := hS.ne
  have hnl := hF.nm.nlt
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
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  generalize hqq : st.queue[st.queue.size - 1]! = q at hq1
  have hrsiV : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
      (V.w2 (st.queue.size - 1))))) = BitVec.ofNat 64 q := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hS.rep.queue _ hl1, pk_ofInt32_nat, hqq, pk_sext (by omega)]
  rw [hrsiV, ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
  obtain ⟨Fp, hp⟩ := ptn_load hm1 hq1
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq hp ?_
    kaddr
    rw [hS.regs.ptn, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 3
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro _ _
  refine pk_ckpt fun s3 hs3 => ?_
  have hqn : q < 2147483648 := by omega
  have hrax3 : s3.regs.rax.toBitVec = BitVec.ofNat 64 (q % 64) := by
    subst hs3
    rename_i vd _ _ _
    show BitVec.setWidth 64 vd = _
    simp (config := { zetaDelta := true }) only [vd, ofNat_toNat_bv, BitVec.ofNat_toNat]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.shiftRight_zero]
    rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hrcx3 : s3.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (q / 64) := by
    subst hs3
    dsimp only
    have hin : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32
        (BitVec.ofNat 64 (BitVec.ofNat 64 q).toNat).toNat)).toNat).toNat = BitVec.ofNat 32 q := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [hin, pk_sar6 hqn]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hrdx3 : s3.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.ptn[q]! := by
    subst hs3
    show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn q))))) = _
    have hps := hS.rep.ptnSmall _ hq1
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hS.rep.ptn _ hq1, pk_ofInt32_nat]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hrbp3 : s3.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * q) := by
    subst hs3
    dsimp only
    rw [ofNat_toNat_bv]
    exact pk_lea4 (by omega)
  have e3 : s3.regs.rsp = s.regs.rsp ∧ s3.df = s.df ∧ s3.rom = s.rom ∧ s3.dmem = m1 ∧
      s3.regs.r15 = s.regs.r15 ∧ s3.regs.r12 = s.regs.r12 ∧ s3.regs.r11 = s.regs.r11 ∧
      s3.regs.rbx.toBitVec = P.pact ∧ s3.regs.rsi.toBitVec = BitVec.ofNat 64 q := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  subst hqq
  refine pk_rom430 s3 _ (Nat.mod_lt _ (by decide)) (by rw [e3.2.2.1]; exact hS.at_.mach.rom.1)
    (by rw [e3.2.2.2.1]; exact hab1) hrax3 ?_
  exact pk_lastB t P st V _ Y hAd hF hS.rep hS.sti hS.lt hne (pk_position_none _ _ hb) hY' hS.code hS.s40
    ⟨⟨by show s3.regs.rsp.toBitVec = _; rw [e3.1]; exact hrsp,
      by show s3.df = _; rw [e3.2.1]; exact hS.at_.mach.df,
      by show s3.rom = _; rw [e3.2.2.1]; exact hS.at_.mach.rom.1,
      by show Absent _ _ s3.dmem; rw [e3.2.2.2.1]; exact hab1⟩,
      pk_frOk hS.at_.fr .s24 Y (by decide), by show Body _ _ s3.dmem; rw [e3.2.2.2.1]; exact hm1⟩
    ⟨by show s3.regs.r15.toBitVec = _; rw [e3.2.2.2.2.1]; exact hS.regs.lab,
      by show s3.regs.r12.toBitVec = _; rw [e3.2.2.2.2.2.1]; exact hS.regs.ptn,
      by show s3.regs.r11.toBitVec.setWidth 32 = _; rw [e3.2.2.2.2.2.2.1]; exact hS.regs.level⟩
    e3.2.2.2.2.2.2.2.1 hrcx3 rfl e3.2.2.2.2.2.2.2.2 hrdx3 hrbp3

end

end Track4.Sp.Fn.RefineSg
