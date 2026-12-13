import Track4.Sp.Fn.RefineSg.DistDefs
import Track4.Sp.Fn.Search.Spec
import Track4.Lib.IO

/-!
# `EntrySeg`, part A: 196-203 (to the `bit[]` load at 204)
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem de_sw32 (x : Nat) : (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem de_zx (x : Nat) (h : x < 2 ^ 32) : (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- The values after the stores of 203 and 209. -/
def deV (V : BV) (Z : Int) (q : Nat) : BV := { V with fr := setF V.fr .s10 Z, aw := pkAw V.aw q }

/-- The body but the callee's return-address slot. -/
def DEB (P : RP) (V : BV) : Mem 64 → Prop := Owned 720 (P.r - 912#64) ⋆ rest P V 0

theorem deb_body_eq (P : RP) (V : BV) : Body P V = Owned 8 (P.r - 192#64) ⋆ DEB P V := by
  rw [body_focus P V 0 (by decide)]
  have e0 : (items P V)[0]'(by simp [items]) = Owned 728 (P.r - 912#64) := rfl
  rw [e0, show (728 : Nat) = 720 + 8 from rfl, Owned.split 720 8 _ (by omega),
    show P.r - 912#64 + BitVec.ofNat 64 720 = P.r - 192#64 by bv_omega]
  unfold DEB; ac_rfl

/-- **At 205** (after the `bit[]` load). -/
structure S205 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (Z : Int)
    (m : MachineData) : Prop where
  rsp : m.regs.rsp.toBitVec = P.r - 184#64
  df : m.df = false
  rom : m.rom = sparseImage.romMem
  hab : Absent sparseBit 512 m.dmem
  mem : m.dmem =⋆ Body P { V with fr := setF V.fr .s10 Z }
  hZ : BitVec.ofInt 64 Z = P.pl
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 (st.queue[0]! / 64)
  rdx : m.regs.rdx.toBitVec = bitAt (st.queue[0]! % 64)
  rbx : m.regs.rbx.toBitVec = P.pact
  rcx : m.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n
  rsi : m.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 st.lab[st.queue[0]!]!
  rdi : m.regs.rdi.toBitVec = P.sg
  r14 : m.regs.r14.toBitVec = P.pp
  r15 : m.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level

/-- **At `distvals`' entry** (from 211, back to `ret`). -/
structure EK (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (Z : Int) (ret : Int64)
    (m : MachineData) : Prop where
  rsp : m.regs.rsp.toBitVec = P.r - 192#64
  df : m.df = false
  mem : m.dmem =⋆ RetCell ret (P.r - 192#64) ⋆ DEB P (deV V Z st.queue[0]!)
  hZ : BitVec.ofInt 64 Z = P.pl
  rdi : m.regs.rdi.toBitVec = P.sg
  rsi : m.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 st.lab[st.queue[0]!]!
  rdx : m.regs.rdx.toBitVec = P.p3
  rcx : m.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n
  r12 : m.regs.r12.toBitVec = 0#64
  r13 : m.regs.r13.toBitVec = P.p3
  r14 : m.regs.r14.toBitVec = P.pp
  r15 : m.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level

theorem de_bit_addr {j : Nat} (hj : j < 64) :
    0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4266656) = cellAddr 8 sparseBit j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4266656 = 4266656 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [BitVec.zero_add, show BitVec.ofInt 64 (4266656 : Int) = 4266656#64 from rfl]
  bv_omega

/-- Normalise the values `kstep` leaves. -/
macro "de_tsimp" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, ofInt_disp_zero,
  BitVec.add_zero, ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.shiftRight_zero])

section Rom
use_load_rom

set_option maxHeartbeats 1000000 in
/-- `mov bit(,%rdx,8), %rdx` (204). -/
theorem de_rom204 [WellFormedLayout refineSgProg] {Q : MachineState → Prop} (s : MachineData)
    (j : Nat) (hj : j < 64) (hrom : s.rom = sparseImage.romMem)
    (habs : Absent sparseBit 512 s.dmem) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hK : Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdx := ⟨bitAt j⟩ } }, refineSgProg.toExecutable.addrOf 205⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 204⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    de_tsimp
    rw [hrdx, de_bit_addr hj]
    exact loadInt_none (by decide) (habs (8 * j) (by omega))
  case h_rom => tactic =>
    de_tsimp
    rw [hrdx, de_bit_addr hj, hrom]
    exact Track4.Sp.Search.sparse_sparseBit j hj
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, bitU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end Rom

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- **205-211**: `cltq`, `r13 = work3`, `r12 = 0`, `DELELEMENT`'s word store, the call. -/
theorem de_205 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (Z : Int) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hq : st.queue[0]! < P.n) (hS : S205 t P st V Z s) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 212 1555) + -1334 ∧
        EK t P st V Z (refineSgProg.toExecutable.addrOf (min 212 1555)) m'.data)
      ⟨s, refineSgProg.toExecutable.addrOf 205⟩ := by
  have hm := hS.mem
  have hrsp := hS.rsp
  have hn1 := hF.nm.nlt
  have hiM : st.queue[0]! / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fa, ha⟩ := aw_load hm hiM
  obtain ⟨Fb, hb⟩ := b_load hm .work3
  have r206 := hAd.ripB.r206
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r206]
    exact at_eq hb (by decide)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 (st.queue[0]! / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [hS.rax, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, de_sw32, pk_sext (show st.queue[0]! / 64 < 2147483648 by omega)]
  have hrdx1 : s1.regs.rdx.toBitVec = ~~~bitAt (st.queue[0]! % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [hS.rdx, Nat.shiftRight_zero, ofNat_toNat_bv]
  have hr12 : s1.regs.r12.toBitVec = 0#64 := by
    subst hs1
    simp (config := { zetaDelta := true }) only [BitVec.xor_self, Nat.shiftRight_zero, ofNat_toNat_bv]
    rfl
  have hr13 : s1.regs.r13.toBitVec = P.p3 := by
    subst hs1
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b .work3))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl]
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = s.dmem ∧
      s1.regs.r15 = s.regs.r15 ∧ s1.regs.r14 = s.regs.r14 ∧ s1.regs.rbx = s.regs.rbx ∧
      s1.regs.rcx = s.regs.rcx ∧ s1.regs.rsi = s.regs.rsi ∧ s1.regs.rdi = s.regs.rdi := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := e1
  have hA8 : s1.regs.rbx.toBitVec + BitVec.ofInt 64 (s1.regs.rax.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (st.queue[0]! / 64) := by
    rw [e7, hS.rbx, hrax1, pk_idx8 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (e4 ▸ ha) ?_
    kaddr
    rw [e7, hS.rbx, hrax1, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq (e4 ▸ ha) ?_
    kaddr
    rw [e7, hS.rbx, hrax1, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hV8 : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V.aw (st.queue[0]! / 64)))) &&&
      s1.regs.rdx.toBitVec) = pkAw V.aw st.queue[0]! (st.queue[0]! / 64) := by
    rw [Track4.words, pk_word, hrdx1, pkAw, if_pos rfl, BitVec.and_comm]
  rw [hA8, hV8]
  have hm2 := aw_store hm hiM (pkAw V.aw st.queue[0]! (st.queue[0]! / 64))
  have hab2 := hS.hab.store ha (Int.toBytes_length _ _) (pkAw V.aw st.queue[0]! (st.queue[0]! / 64)).toInt
  have hpk : (fun w => if w = st.queue[0]! / 64 then pkAw V.aw st.queue[0]! (st.queue[0]! / 64)
      else V.aw w) = pkAw V.aw st.queue[0]! := by
    funext w; by_cases h : w = st.queue[0]! / 64
    · subst h; rw [if_pos rfl]
    · rw [if_neg h, pkAw, if_neg h]
  rw [hpk] at hm2
  rw [← e4] at hm2 hab2
  generalize Mem.storeInt s1.dmem (cellAddr 8 P.pact (st.queue[0]! / 64)) 8
    (pkAw V.aw st.queue[0]! (st.queue[0]! / 64)).toInt = m2 at hm2 hab2 ⊢
  have hm3 : m2 =⋆ Body P (deV V Z st.queue[0]!) := hm2
  clear hm2
  rw [deb_body_eq] at hm3
  obtain ⟨bs, hbs, hmc⟩ := Kraken.Stack.Owned.elim hm3
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact at_eq hmc (by simp (config := { zetaDelta := true }) only [e1, hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 192#64 := by
    simp (config := { zetaDelta := true }) only [e1, hrsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, ⟨rfl, by rw [e2]; exact hS.df, Mem.storeInt_sep _ 8 _ _ _ ⟨hmc, hbs⟩ _,
    hS.hZ, by rw [e10]; exact hS.rdi, by rw [e9]; exact hS.rsi, hr13, by rw [e8]; exact hS.rcx,
    hr12, hr13, by rw [e6]; exact hS.r14, by rw [e5]; exact hS.r15⟩⟩

set_option maxHeartbeats 4000000 in
/-- **196-211**: from the distance split's entry to `distvals`' entry. -/
theorem de_196 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hD : DistIn t P st V s) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 212 1555) + -1334 ∧
        EK t P st V s.regs.r11.toBitVec.toInt (refineSgProg.toExecutable.addrOf (min 212 1555))
          m'.data)
      ⟨s, refineSgProg.toExecutable.addrOf 196⟩ := by
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hq0 : 0 < st.queue.size := by rw [hD.q1]; omega
  have hq := pk_queue_lt hD.sti hq0
  obtain ⟨Fa, ha⟩ := pk_pact_load hm
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Fl, hl⟩ := lab_load hm (show st.queue[0]! < P.n from hq)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl ?_
    kaddr
    rw [hD.lab, hD.split]
    simp only [cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s10).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s10 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl) rfl
  clear hX
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 (st.queue[0]! / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, pk_sw32, pk_lo32, hD.split,
      de_sw32, pk_sar6 (show st.queue[0]! < 2147483648 by omega)]
    exact de_zx _ (by omega)
  have hrdx1 : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (st.queue[0]! % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_lo32, hD.rdx, de_sw32, Nat.shiftRight_zero,
      ofNat_toNat_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.shiftRight_zero, BitVec.toNat_ushiftRight]
    rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hrbx1 : s1.regs.rbx.toBitVec = P.pact := by
    subst hs1
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr P.pact))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
  have hrcx1 : s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n := by
    subst hs1
    show (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbx.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, pk_lo32]; exact hD.rbx
  have hrsi1 : s1.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 st.lab[st.queue[0]!]! := by
    subst hs1
    show (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab st.queue[0]!))))).setWidth 32 = _
    rw [setWidth_setWidth32, ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.lab _ hq, BitVec.ofInt_natCast]
  have hrdi1 : s1.regs.rdi.toBitVec = P.sg := by
    subst hs1; exact hD.g
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = dm1 ∧
      s1.regs.r15 = s.regs.r15 ∧ s1.regs.r11 = s.regs.r11 ∧ s1.regs.r14 = s.regs.r14 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  refine de_rom204 s1 (st.queue[0]! % 64) (Nat.mod_lt _ (by decide))
    (by rw [e1.2.2.1]; exact hD.at_.mach.rom.1) (by rw [e1.2.2.2.1]; exact hab1) hrdx1 ?_
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e1
  exact de_205 t P st V _ _ hAd hF hq
    ⟨by rw [e1]; exact hrsp, by rw [e2]; exact hD.at_.mach.df, by rw [e3]; exact hD.at_.mach.rom.1,
      by rw [e4]; exact hab1, by rw [e4]; exact hm1, by rw [BitVec.ofInt_toInt]; exact hD.lab,
      hrax1, rfl, hrbx1, hrcx1, hrsi1, hrdi1, by rw [e7]; exact hD.ptn, by rw [e5]; exact hD.level⟩

end
end Track4.Sp.Fn.RefineSg
