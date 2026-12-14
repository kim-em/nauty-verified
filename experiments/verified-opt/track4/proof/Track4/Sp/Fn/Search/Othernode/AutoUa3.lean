import Track4.Sp.Fn.Search.Othernode.AutoUa2

/-!
# `othernode0`: the `userautomproc` call and `doschreier` of the automorphism leaves (chunk-level)

* `oseg_ua490` (490 to 498): `r10 = userautomproc`, `numorbits := eax`, `numgenerators += 1`;
  `userautomproc ≠ 0`: the `je` to `L4029ea` (504) is not taken.
* `oseg_uac` (796 / 498): `ecx = numorbits`, `r9d = n`, `r8d = stabvertex`, `rdx = orbits`,
  `rsi = workperm`, `call *%r10`, return address `addrOf 802` / `addrOf 504`.
* `oseg_uad` (802 / 504 to 806 / 509): `doschreier = 0`: the `jne` to `L402f5d` (833) /
  `L402d0b` (708) is not taken, so **`addgenerator` (0x402fc4 / 0x402d72) is not reached**.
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
open AutoUa2

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 490 to 498: `r10 = userautomproc`, `stats->numorbits := eax`, `numgenerators += 1`,
`userautomproc ≠ 0`. -/
theorem oseg_ua490 (s : MachineData) (bs : NautyF → Int) (sb : BitVec 64) (sf : StatsF → Int)
    (R : Mem 64 → Prop) (no' ng : Nat) (hno' : no' < 2 ^ 31)
    (hbs : bs .stats = ptr sb) (hbu : bs .userautomproc = emitGeneratorA)
    (hsf : sf .numgenerators = ng)
    (hr15 : s.regs.r15.toBitVec = sb)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 no')
    (hm : s.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 498 ∧
      (t.data.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At
        (setF (setF sf .numorbits no') .numgenerators (ng + 1)) ⋆ R)) ∧
      t.data.regs.rax.toBitVec = sb ∧
      t.data.regs.r10.toBitVec = BitVec.ofInt 64 emitGeneratorA ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 490⟩ := by
  have h3 := nautyR.load hm .userautomproc
  have hm' : s.dmem =⋆ (statsR sb).At sf ⋆ (nautyR.At bs ⋆ R) := fp_conv (by ac_rfl) hm
  have h2 : s.dmem =⋆ Eq ((Int.toBytes 4 (sf .numorbits)).At (sb + 0xc#64)) ⋆
      ((statsR sb).rest sf .numorbits ⋆ (nautyR.At bs ⋆ R)) := (statsR sb).load hm' .numorbits
  have ha32 := v32 hrax
  have hr15n : s.regs.r15.toNat = sb.toNat := by rw [← hr15]; rfl
  have hsa : (statsR sb).addr .numorbits = sb + 0xc#64 := rfl
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .userautomproc)
      (bs .userautomproc))) = 0x402030#64 := by
    rw [show nautyR.width .userautomproc = 8 from rfl, hbu, uaA]; rfl
  have hv4 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats) (bs .stats))) = sb := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8, hbs, ofInt_ptr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a491]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv3]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by simp (config := { zetaDelta := true }) only [hr15, hr15n]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt s.dmem _ 4 _ = dm2
  have hm2 : dm2 =⋆ (statsR sb).At (setF sf .numorbits no') ⋆ (nautyR.At bs ⋆ R) := by
    rw [← hA2]
    exact store_at (by rw [hsa]; simp (config := { zetaDelta := true }) only [hr15, hr15n]; daddr)
      (store_bytes (bytes32 ha32 (by omega)) ((statsR sb).store hm' .numorbits _))
  have hmB : dm2 =⋆ nautyR.At bs ⋆ ((statsR sb).At (setF sf .numorbits no') ⋆ R) :=
    fp_conv (by ac_rfl) hm2
  have h4 := nautyR.load hmB .stats
  have h5 : dm2 =⋆ Eq ((Int.toBytes 4 ((ng : Nat) : Int)).At (sb + 0x10#64)) ⋆
      ((statsR sb).rest (setF sf .numorbits no') .numgenerators ⋆ (nautyR.At bs ⋆ R)) := by
    have := (statsR sb).load hm2 .numgenerators
    rw [setF_ne _ _ (by decide), hsf] at this; exact this
  clear hA2
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a493]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv4]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h5 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.IO.ofInt_cell4]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at h5 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 4 _ = dm3
  have hm3 : dm3 =⋆ nautyR.At bs ⋆ ((statsR sb).At
      (setF (setF sf .numorbits no') .numgenerators (ng + 1)) ⋆ R) := by
    rw [← hA3]
    have hsa2 : (statsR sb).addr .numgenerators = sb + 0x10#64 := rfl
    refine fp_conv (by ac_rfl) (store_at (by rw [hsa2]; daddr)
      (store_bytes (bytes32w ?_)
        ((statsR sb).store hm2 .numgenerators ((ng + 1 : Nat) : Int))))
    simp (config := { zetaDelta := true }) only [sw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    first | rfl | (rw [BitVec.ofNat_add]; rfl) | bv_omega
  clear hA3
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hz : (x == BitVec.zero 64) = false := by
    first | (simp (config := { zetaDelta := true }); done) | (simp (config := { zetaDelta := true }); decide)
  clear_value x
  simp only [hz, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte]
  exact .done _ ⟨rfl, hm3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 796 / 498 to `userautomproc`'s entry: `ecx = numorbits`, `r9d = n`,
`r8d = stabvertex`, `rdx = orbits`, `rsi = workperm`, `call *%r10`. -/
theorem oseg_uac (k : Nat) (hk : k = 796 ∨ k = 498)
    (E : Env) (s : MachineData) (bs : NautyF → Int) (sb : BitVec 64) (sf : StatsF → Int)
    (R : Mem 64 → Prop) (n : Nat) (hn : n < 2 ^ 31) (pw : BitVec 64)
    (hbn : bs .n = n) (hbw : bs .workperm = ptr pw)
    (hrax : s.regs.rax.toBitVec = sb)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofInt 64 emitGeneratorA)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At sf ⋆ (Owned 8 (E.a - 8#64) ⋆ R))) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = Int64.ofBitVec (BitVec.ofInt 64 emitGeneratorA) ∧
      t.data.regs.rsp.toBitVec = E.a - 8#64 ∧ t.data.df = s.df ∧
      t.data.regs.rsi.toBitVec = pw ∧
      t.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf (k + 6)) (E.a - 8#64) ⋆
        (nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R))))
      ⟨s, chunk019.toExecutable.addrOf k⟩ := by
  have h2 := nautyR.load hm .n
  have hraxn : s.regs.rax.toNat = sb.toNat := by rw [← hrax]; rfl
  have h3 := nautyR.load hm .stabvertex
  have h4 := nautyR.load hm .orbits
  have h5 := nautyR.load hm .workperm
  have hm' : s.dmem =⋆ (statsR sb).At sf ⋆ (nautyR.At bs ⋆ (Owned 8 (E.a - 8#64) ⋆ R)) :=
    fp_conv (by ac_rfl) hm
  have h1 : s.dmem =⋆ Eq ((Int.toBytes 4 (sf .numorbits)).At (sb + 0xc#64)) ⋆
      ((statsR sb).rest sf .numorbits ⋆ (nautyR.At bs ⋆ (Owned 8 (E.a - 8#64) ⋆ R))) :=
    (statsR sb).load hm' .numorbits
  have hR : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ (nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R)) :=
    fp_conv (by ac_rfl) hm
  obtain ⟨b8, hl, h0⟩ := owned_pull hR
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .n) (bs .n))) =
      BitVec.ofNat 32 n := by
    rw [show nautyR.width .n = 4 from rfl, hbn, Track4.Sp.IO.ofInt_cell4]
  have hv5 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .workperm) (bs .workperm))) =
      pw := by
    rw [show nautyR.width .workperm = 8 from rfl, ofInt_bytes8, hbw, ofInt_ptr]
  rcases hk with rfl | rfl
  all_goals
    sym =>
    kstep 1
    case h_mem => tactic =>
      exact sep_at h1 (by simp (config := { zetaDelta := true }) only [hrax, hraxn]; daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a798, c19a500]
      exact sep_at h2 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a799, c19a501]
      exact sep_at h3 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a800, c19a502]
      exact sep_at h4 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a801, c19a503]
      exact sep_at h5 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      rename_i rr
      have hrr : rr = E.a - 8#64 := by
        simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
      rw [hrr]; exact h0
    case h_len => exact hl
    kstep 0
    tactic =>
    rename_i ra
    have hra : ra = E.a - 8#64 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
    clear_value ra; subst hra
    refine .done _ ⟨?_, rfl, rfl, hv5, by simp only [hv2, sw], rfl, rfl, rfl, rfl, rfl, rfl,
      Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩
    first
      | (rw [← hr10]; rfl)
      | (simp (config := { zetaDelta := true }) only [hr10]; first | rfl | decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402ed5` (802) / `L4029ea` (504): `doschreier = 0`, so the `jne` to the `addgenerator` call
(0x402fc4 / 0x402d72) is not taken; to `L402ee1` (806) / index 509. -/
theorem oseg_uad (k e : Nat) (hk : (k = 802 ∧ e = 806) ∨ (k = 504 ∧ e = 509))
    (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (hbd : bs .doschreier = 0)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf e ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf k⟩ := by
  have h1 := nautyR.load hm .doschreier
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .doschreier)
      (bs .doschreier))) = 0#32 := by
    rw [show nautyR.width .doschreier = 4 from rfl, hbd]; rfl
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · sym =>
    kstep 2
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a804]
      exact sep_at h1 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [hv1]
    sym =>
    kstep 2
    tactic =>
    rename_i x _
    have hz : (x == BitVec.zero 32) = true := by simp (config := { zetaDelta := true })
    clear_value x
    simp only [hz, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · sym =>
    kstep 2
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a506]
      exact sep_at h1 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [hv1]
    sym =>
    kstep 2
    tactic =>
    rename_i x _
    have hz : (x == BitVec.zero 32) = true := by simp (config := { zetaDelta := true })
    clear_value x
    simp only [hz, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end C

end Track4.Sp.Search.Othernode
