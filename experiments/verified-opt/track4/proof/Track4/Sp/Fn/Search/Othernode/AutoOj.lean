import Track4.Sp.Fn.Search.Othernode.LeafAutoB
import Track4.Sp.Fn.Search.Othernode.LeafAutoB1
import Track4.Sp.Fn.Search.Othernode.LeafAutoB2
import Track4.Sp.Fn.Search.Othernode.LeafAutoB3
import Track4.Sp.Fn.Search.Othernode.Fmseg
import Track4.Sp.Fn.Search.Othernode.Half
import Track4.Sp.Fn.Search.Othernode.Classify

/-!
# `othernode0`: the `orbjoin` calls of the automorphism leaves (chunk-level)

`fmptr += 2 * M; orbjoin(orbits, workperm, n)`, with `writeautoms = 0` on the `autoFirst` side.

* `oseg_oj476` (476 to `L402988`, 484): `fmptr += 16 M`; `writeautoms = 0`, so the `jne` to
  `L402ce0` (688) is not taken: **`writeperm` (0x402d51) is not reached**.
* `oseg_oj484` (484 to 489): `rdi = orbits`, `edx = n`, `rsi = workperm`, `r15 = stats`.
* `oseg_oj769` (769 to 775): `r15 = stats`, `eax = m`, `edx = n`, `rsi = workperm`,
  `ecx = numorbits`, `rdi = orbits`.
* `oseg_oj775` (775 to 780): the old `numorbits` to the low half of the frame slot `v08`,
  `fmptr += 16 M`.
* `oseg_ojc` (780 / 489): `call orbjoin`, return address `addrOf 781` / `addrOf 490`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search

open Track4.Sp.Search.Firstpath (Env Outer fp_conv ofInt_ptr owned_pull toBytes8_congr)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

namespace AutoOj

theorem shl3 {M : Nat} (hM : M < 2 ^ 31) :
    BitVec.ofNat 64 M <<< 3 = BitVec.ofNat 64 (8 * M) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : M < 2 ^ 64)]
  omega

theorem add32 {M : Nat} : BitVec.ofNat 32 M + BitVec.ofNat 32 M = BitVec.ofNat 32 (2 * M) := by
  rw [Nat.two_mul, BitVec.ofNat_add]

theorem sw_toNat {M : Nat} (h : M < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 M)).toNat = M := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem sw (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

end AutoOj

open AutoOj

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 476 to `L402988` (484): `eax = m`, `r11d = writeautoms`, `fmptr += 2 m` setwords;
`writeautoms = 0`, so the `jne` to `L402ce0` (the `writeperm` call at 0x402d51) is not taken. -/
theorem oseg_oj476 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop)
    (M : Nat) (hM : M < 2 ^ 25) (pf : BitVec 64)
    (hbm : bs .m = M) (hbw : bs .writeautoms = 0) (hf : bs .fmptr = ptr pf)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 484 ∧
      (t.data.dmem =⋆ nautyR.At (setF bs .fmptr (ptr (pf + BitVec.ofNat 64 (8 * (2 * M))))) ⋆ R) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 476⟩ := by
  have h1 := nautyR.load hm .m
  have h2 := nautyR.load hm .writeautoms
  have h3 := nautyR.load hm .fmptr
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .m) (bs .m))) =
      BitVec.ofNat 32 M := by
    rw [show nautyR.width .m = 4 from rfl, hbm, Track4.Sp.IO.ofInt_cell4]
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .writeautoms)
      (bs .writeautoms))) = 0#32 := by
    rw [show nautyR.width .writeautoms = 4 from rfl, hbw]; rfl
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .fmptr) (bs .fmptr))) = pf := by
    rw [show nautyR.width .fmptr = 8 from rfl, ofInt_bytes8, hf, ofInt_ptr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a477]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a478]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1, hv2]
  sym =>
  kstep 2
  kstep 1
  tactic =>
  rename_i cnt
  have hc : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hc
  simp only [show ((3:Nat) == 0) = false from rfl, show ((3:Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, ite_true]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a482]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a482]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have h2M : 2 * M < 2 ^ 31 := by omega
  have hv1 : BitVec.ofInt 64 v1.toInt = BitVec.ofInt 64 (ptr (pf + BitVec.ofNat 64 (8 * (2 * M)))) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_toInt, ofInt_ptr, hv3,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.shiftRight_zero, sw, add32,
      signExtend_ofNat32' h2M, shl3 h2M]
    rw [sw_toNat (by omega), signExtend_ofNat32' h2M, shl3 h2M, BitVec.add_comm]
  clear_value v1
  have hm5 : Mem.storeInt s.dmem (nautyR.addr .fmptr) 8 v1.toInt =⋆
      nautyR.At (setF bs .fmptr (ptr (pf + BitVec.ofNat 64 (8 * (2 * M))))) ⋆ R :=
    store_bytes (toBytes8_congr hv1) (nautyR.store hm .fmptr _)
  sym =>
  kstep 1
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, store_at (a' := nautyR.addr .fmptr)
    (by simp only [address_size, rip_addr, c19a482]; decide) hm5,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402988` (484 to 489): `rdi = orbits`, `edx = n`, `rsi = workperm`, `r15 = stats`. -/
theorem oseg_oj484 (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop)
    (n : Nat) (hn : n < 2 ^ 31) (po pw sb : BitVec 64)
    (hbo : bs .orbits = ptr po) (hbn : bs .n = n) (hbw : bs .workperm = ptr pw)
    (hbs : bs .stats = ptr sb)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 489 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rdi.toBitVec = po ∧ t.data.regs.rsi.toBitVec = pw ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      t.data.regs.r15.toBitVec = sb ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14)
      ⟨s, chunk019.toExecutable.addrOf 484⟩ := by
  have h1 := nautyR.load hm .orbits
  have h2 := nautyR.load hm .n
  have h3 := nautyR.load hm .workperm
  have h4 := nautyR.load hm .stats
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .orbits) (bs .orbits))) = po := by
    rw [show nautyR.width .orbits = 8 from rfl, ofInt_bytes8, hbo, ofInt_ptr]
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .n) (bs .n))) =
      BitVec.ofNat 32 n := by
    rw [show nautyR.width .n = 4 from rfl, hbn, Track4.Sp.IO.ofInt_cell4]
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .workperm) (bs .workperm))) =
      pw := by
    rw [show nautyR.width .workperm = 8 from rfl, ofInt_bytes8, hbw, ofInt_ptr]
  have hv4 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats) (bs .stats))) = sb := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8, hbs, ofInt_ptr]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a486]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a487]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a488]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a489]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, rfl, hv1, hv3, by simp only [hv2, sw], hv4, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 769 to 775: `r15 = stats`, `eax = m`, `edx = n`, `rsi = workperm`,
`ecx = stats->numorbits`, `rdi = orbits`. -/
theorem oseg_oj769 (s : MachineData) (bs : NautyF → Int) (sb : BitVec 64) (sf : StatsF → Int)
    (R : Mem 64 → Prop) (M n no : Nat) (hn : n < 2 ^ 31) (hno : no < 2 ^ 31) (po pw : BitVec 64)
    (hbs : bs .stats = ptr sb) (hbm : bs .m = M) (hbn : bs .n = n) (hbw : bs .workperm = ptr pw)
    (hbo : bs .orbits = ptr po) (hsf : sf .numorbits = no)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 775 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.r15.toBitVec = sb ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      t.data.regs.rsi.toBitVec = pw ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 no ∧
      t.data.regs.rdi.toBitVec = po ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14)
      ⟨s, chunk019.toExecutable.addrOf 769⟩ := by
  have h1 := nautyR.load hm .stats
  have h2 := nautyR.load hm .m
  have h3 := nautyR.load hm .n
  have h4 := nautyR.load hm .workperm
  have h6 := nautyR.load hm .orbits
  have hm' : s.dmem =⋆ (statsR sb).At sf ⋆ (nautyR.At bs ⋆ R) := fp_conv (by ac_rfl) hm
  have h5 := (statsR sb).load hm' .numorbits
  have h5' : s.dmem =⋆ Eq ((Int.toBytes 4 (no : Int)).At (sb + 0xc#64)) ⋆
      ((statsR sb).rest sf .numorbits ⋆ (nautyR.At bs ⋆ R)) := by
    rw [← hsf]; exact h5
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats) (bs .stats))) = sb := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8, hbs, ofInt_ptr]
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .m) (bs .m))) =
      BitVec.ofNat 32 M := by
    rw [show nautyR.width .m = 4 from rfl, hbm, Track4.Sp.IO.ofInt_cell4]
  have hv3 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .n) (bs .n))) =
      BitVec.ofNat 32 n := by
    rw [show nautyR.width .n = 4 from rfl, hbn, Track4.Sp.IO.ofInt_cell4]
  have hv4 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .workperm) (bs .workperm))) =
      pw := by
    rw [show nautyR.width .workperm = 8 from rfl, ofInt_bytes8, hbw, ofInt_ptr]
  have hv6 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .orbits) (bs .orbits))) = po := by
    rw [show nautyR.width .orbits = 8 from rfl, ofInt_bytes8, hbo, ofInt_ptr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a770]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a771]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a772]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a773]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h5' (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a775]
    exact sep_at h6 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, by simp only [hv2, sw], by simp only [hv3, sw], hv4,
    by simp only [Track4.Sp.IO.ofInt_cell4, sw], hv6, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 775 to 780: `add %eax,%eax; cltq`, the old `numorbits` (`ecx`) to the low half of the
frame slot `v08` (`0x8(%rsp)`), `shl $3`, `fmptr += 2 m` setwords. -/
theorem oseg_oj775 (E : Env) (b : OP → Int) (s : MachineData) (bs : NautyF → Int)
    (X : Mem 64 → Prop) (M no : Nat) (hM : M < 2 ^ 25) (hno : no < 2 ^ 31) (pf : BitVec 64)
    (hf : bs .fmptr = ptr pf)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 no)
    (hm : OBody E b (nautyR.At bs ⋆ X) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 780 ∧
      OBody E (setF b .v08 (lo4 no (b .v08)))
        (nautyR.At (setF bs .fmptr (ptr (pf + BitVec.ofNat 64 (8 * (2 * M))))) ⋆ X) t.data ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 775⟩ := by
  obtain ⟨F4, hf4⟩ := obody_load4 hm .v08 rfl
  have ha32 : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 M := by
    rw [show s.regs.rax.toNat = s.regs.rax.toBitVec.toNat from rfl, ← hrax]
    apply BitVec.eq_of_toNat_eq; simp
  have hc32 : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 no := by
    rw [show s.regs.rcx.toNat = s.regs.rcx.toBitVec.toNat from rfl, ← hrcx]
    apply BitVec.eq_of_toNat_eq; simp
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf4 (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt s.dmem _ 4 _ = dm2
  have hm2 : dm2 =⋆ (oframeR E.a).At (setF b .v08 (lo4 no (b .v08))) ⋆
      (Outer E ⋆ (nautyR.At bs ⋆ X)) := by
    rw [← hA2]
    refine store_at (by simp (config := { zetaDelta := true }) only [OP.off, hrsp]; daddr)
      (store_bytes ?_ (obody_store4 hm .v08 rfl (no : Int)))
    rw [toBytes_toInt (n := 4) (BitVec.ofNat 32 s.regs.rcx.toNat)]
    rw [show (BitVec.ofNat (8 * 4) s.regs.rcx.toNat) = BitVec.ofNat 32 no from hc32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmB : dm2 =⋆ nautyR.At bs ⋆ ((oframeR E.a).At (setF b .v08 (lo4 no (b .v08))) ⋆
      (Outer E ⋆ X)) := fp_conv (by ac_rfl) hm2
  have h3 := nautyR.load hmB .fmptr
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .fmptr) (bs .fmptr))) = pf := by
    rw [show nautyR.width .fmptr = 8 from rfl, ofInt_bytes8, hf, ofInt_ptr]
  clear hA2
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hc : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hc
  simp only [show ((3:Nat) == 0) = false from rfl, show ((3:Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, ite_true]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a780]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a780]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have h2M : 2 * M < 2 ^ 31 := by omega
  have hv1 : BitVec.ofInt 64 v1.toInt = BitVec.ofInt 64 (ptr (pf + BitVec.ofNat 64 (8 * (2 * M)))) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_toInt, ofInt_ptr, hv3, ha32,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.shiftRight_zero, sw, add32,
      signExtend_ofNat32' h2M, shl3 h2M]
    have h2a : BitVec.ofNat 32 (2 * s.regs.rax.toBitVec.toNat) = BitVec.ofNat 32 (2 * M) := by
      rw [← add32, ← add32]; exact congrArg (fun x => x + x) ha32
    rw [h2a, signExtend_ofNat32' h2M, shl3 h2M, BitVec.add_comm]
  clear_value v1
  have hm5 : Mem.storeInt dm2 (nautyR.addr .fmptr) 8 v1.toInt =⋆
      nautyR.At (setF bs .fmptr (ptr (pf + BitVec.ofNat 64 (8 * (2 * M))))) ⋆
        ((oframeR E.a).At (setF b .v08 (lo4 no (b .v08))) ⋆ (Outer E ⋆ X)) :=
    store_bytes (toBytes8_congr hv1) (nautyR.store hmB .fmptr _)
  exact .done _ ⟨rfl, fp_conv (by ac_rfl) (store_at (a' := nautyR.addr .fmptr)
    (by simp only [address_size, rip_addr, c19a780]; decide) hm5),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 780 / 489: `call orbjoin`, return address `addrOf 781` / `addrOf 490`. -/
theorem oseg_ojc (k off : Nat) (hk : (k = 780 ∧ off = 12250) ∨ (k = 489 ∧ off = 13480))
    (E : Env) (s : MachineData) (R : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf (k + 1) + Int64.ofNat off ∧
      t.data.regs.rsp.toBitVec = E.a - 8#64 ∧ t.data.df = s.df ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf (k + 1)) (E.a - 8#64) ⋆ R))
      ⟨s, chunk019.toExecutable.addrOf k⟩ := by
  obtain ⟨b8, hl8, g8⟩ := owned_pull hm
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    sym =>
    kstep 1
    case h_mem => tactic =>
      rename_i rr
      have hrr : rr = E.a - 8#64 := by
        simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
      rw [hrr]; exact g8
    case h_len => exact hl8
    kstep 0
    tactic =>
    rename_i ra
    have hra : ra = E.a - 8#64 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
    clear_value ra; subst hra
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Mem.storeInt_sep _ _ _ _ _ ⟨g8, hl8⟩ _⟩

end C

end Track4.Sp.Search.Othernode
