import Track4.Sp.Fn.RefineSg.StartPure
import Track4.Sp.Fn.RefineSg.Pro0
import Track4.Sp.Fn.RefineSg.Finish
import Track4.Sp.Fn.DenseNextelement
import Track4.Shared.Fn.Refine.Pick
import Track4.Shared.Fn.Refine.Prologue0
import Track4.Shared.Lib.IO

/-!
# `refine_sg`'s start, part 1: the active scan's states and its entry (directives 116-126)

The scan (116-142) calls `nextelement(active, m, pos)` until it returns `-1`, storing each
result in `ACTIVE` (`work2`). Its loop head is `L40ac87` (132): `ScanH` there, `ScanR` after
the call (137), `NxK` at `nextelement`'s entry. `SV` are the value facts of `ProOut` (kept:
the scan writes only `work2` and frame slots).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Track4.IO (rip_addr bv_ne_zero)
open Track4.Fn.RefineP (pr_jbe pr_toInt64 pr_toNat_ofInt pr_ofInt_i64)
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## Value facts and frame facts -/

/-- `ProOut`'s value facts. -/
structure SV (P : RP) (lab ptn : Array Nat) (active : VSet P.n) (numcells : Nat) (V : BV) :
    Prop where
  lab : ∀ i < P.n, V.lab i = (lab[i]! : Int)
  ptn : ∀ i < P.n, V.ptn i = (ptn[i]! : Int)
  nc : V.nc = (numcells : Int)
  act : NautyVerified.Spec.SetRep V.aw P.M active
  marks : MarksOk P V

theorem frOk_set {t : MachineData} {P : RP} {fr : RSF → Int} (h : FrOk t P fr) {f : RSF}
    (hf : f ≠ .rbx ∧ f ≠ .rbp ∧ f ≠ .r12 ∧ f ≠ .r13 ∧ f ≠ .r14 ∧ f ≠ .r15 ∧ f ≠ .s50 ∧
      f ≠ .s58 ∧ f ≠ .s60 ∧ f ≠ .s68) (v : Int) : FrOk t P (setF fr f v) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hf
  exact ⟨⟨by rw [setF_ne _ _ (Ne.symm e1)]; exact h1, by rw [setF_ne _ _ (Ne.symm e2)]; exact h2,
    by rw [setF_ne _ _ (Ne.symm e3)]; exact h3, by rw [setF_ne _ _ (Ne.symm e4)]; exact h4,
    by rw [setF_ne _ _ (Ne.symm e5)]; exact h5, by rw [setF_ne _ _ (Ne.symm e6)]; exact h6⟩,
    by rw [setF_ne _ _ (Ne.symm e7)]; exact h7, by rw [setF_ne _ _ (Ne.symm e8)]; exact h8,
    by rw [setF_ne _ _ (Ne.symm e9)]; exact h9, by rw [setF_ne _ _ (Ne.symm e10)]; exact h10⟩

theorem MarksOk.setfr {P : RP} {V : BV} (h : MarksOk P V) (x : RSF → Int) :
    MarksOk P { V with fr := x } := ⟨h.st1, h.st2, h.mk1, h.mk2, h.hits⟩
theorem MarksOk.setw1 {P : RP} {V : BV} (h : MarksOk P V) (x : Nat → Int) :
    MarksOk P { V with w1 := x } := ⟨h.st1, h.st2, h.mk1, h.mk2, h.hits⟩
theorem MarksOk.setw2 {P : RP} {V : BV} (h : MarksOk P V) (x : Nat → Int) :
    MarksOk P { V with w2 := x } := ⟨h.st1, h.st2, h.mk1, h.mk2, h.hits⟩

theorem SV.setfr {P : RP} {lab ptn : Array Nat} {active : VSet P.n} {numcells : Nat} {V : BV}
    (h : SV P lab ptn active numcells V) (x : RSF → Int) :
    SV P lab ptn active numcells { V with fr := x } :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.marks.setfr x⟩
theorem SV.setw1 {P : RP} {lab ptn : Array Nat} {active : VSet P.n} {numcells : Nat} {V : BV}
    (h : SV P lab ptn active numcells V) (x : Nat → Int) :
    SV P lab ptn active numcells { V with w1 := x } :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.marks.setw1 x⟩
theorem SV.setw2 {P : RP} {lab ptn : Array Nat} {active : VSet P.n} {numcells : Nat} {V : BV}
    (h : SV P lab ptn active numcells V) (x : Nat → Int) :
    SV P lab ptn active numcells { V with w2 := x } :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.marks.setw2 x⟩

theorem push_getElem! (q : Array Nat) (x i : Nat) (hi : i ≤ q.size) :
    (q.push x)[i]! = if i = q.size then x else q[i]! := by
  by_cases h : i = q.size
  · subst h; simp
  · have : i < q.size := by omega
    rw [if_neg h, getElem!_pos (q.push x) i (by simp; omega), getElem!_pos q i this,
      Array.getElem_push_lt this]

/-! ## The stack arguments in the body -/

section SA
variable {P : RP} {V : BV} {m : Mem 64}

theorem items18 (P : RP) (V : BV) :
    (items P V)[18]'(by rw [items_length]; omega) = StackArgs P.r P.pact P.pcode P.M P.n := rfl

/-- `active` (`0xc0(%rsp)` in the body). -/
theorem sa_pact_load (h : m =⋆ Body P V) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr P.pact)).At (P.r + 8#64)) ⋆ F := by
  have h18 := body_get h 18 (by decide)
  rw [items18, StackArgs] at h18
  have e : ∀ A B C D E : Mem 64 → Prop, A ⋆ B ⋆ C ⋆ D ⋆ E = A ⋆ (B ⋆ C ⋆ D ⋆ E) :=
    fun _ _ _ _ _ => by ac_rfl
  rw [e] at h18
  exact ⟨_, h18⟩

/-- `n` (`0xd8(%rsp)` in the body), its low 4 bytes. -/
theorem sa_n_load (h : m =⋆ Body P V) :
    ∃ v : BitVec 64, v.setWidth 32 = BitVec.ofInt 32 (P.n : Int) ∧
      ∃ F, m =⋆ Eq ((Int.toBytes 4 v.toInt).At (P.r + 32#64)) ⋆ F := by
  have h18 := body_get h 18 (by decide)
  rw [items18, StackArgs] at h18
  have e : ∀ A B C D E : Mem 64 → Prop, A ⋆ B ⋆ C ⋆ D ⋆ E = D ⋆ (A ⋆ B ⋆ C ⋆ E) :=
    fun _ _ _ _ _ => by ac_rfl
  rw [e] at h18
  obtain ⟨v, hv, h2⟩ := stackInt_elim h18
  exact ⟨v, hv, _, cell8_load4 h2⟩

end SA


/-! ## The body around the call: the return-address slot `r - 192` and `active` split out -/

/-- The body but the return-address slot and `active`. -/
def NxR (P : RP) (V : BV) : Mem 64 → Prop :=
  Owned 720 (P.r - 912#64) ⋆ sepList (((items P V).eraseIdx 0).eraseIdx 6)

theorem nx_body_eq (P : RP) (V : BV) :
    Body P V = Owned 8 (P.r - 192#64) ⋆ (CellsAt 8 P.pact (words V.aw) P.M ⋆ NxR P V) := by
  rw [body_focus P V 0 (by decide)]
  have e1 : rest P V 0 = CellsAt 8 P.pact (words V.aw) P.M ⋆
      sepList (((items P V).eraseIdx 0).eraseIdx 6) :=
    sgSepList_focus _ 6 (by simp [items])
  have e0 : (items P V)[0]'(by simp [items]) = Owned 728 (P.r - 912#64) := rfl
  rw [e1, e0, show (728 : Nat) = 720 + 8 from rfl, Owned.split 720 8 _ (by omega),
    show P.r - 912#64 + BitVec.ofNat 64 720 = P.r - 192#64 by bv_omega]
  unfold NxR; ac_rfl

/-! ## The scan's states -/

/-- What holds throughout the scan (`q` the entries stored so far, `r12 = q.size`). -/
structure ScanC (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData) : Prop where
  at_ : At t P V s
  sv : SV P lab ptn active numcells V
  r13 : s.regs.r13.toBitVec = P.pact
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.M
  r14 : s.regs.r14.toBitVec = P.pp
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 q.size
  s10 : BitVec.ofInt 64 (V.fr .s10) = P.sg
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.pl
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 numcells
  q : ∀ i < q.size, V.w2 i = (q[i]! : Int)

/-- **The scan's head `L40ac87` (132)**: `edx = pos` (the previous result, or `-1`). -/
structure ScanH (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (last : Option Nat) (s : MachineData) : Prop where
  c : ScanC t P lab ptn active numcells V q s
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (NautyVerified.Spec.posOf last)

/-- At `nextelement`'s entry (called from 136, returning to `ret`). -/
structure NxK (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (last : Option Nat) (ret : Int64)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 192#64
  df : s.df = false
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ RetCell ret (P.r - 192#64) ⋆ (CellsAt 8 P.pact (words V.aw) P.M ⋆ NxR P V)
  sv : SV P lab ptn active numcells V
  r13 : s.regs.r13.toBitVec = P.pact
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.M
  r14 : s.regs.r14.toBitVec = P.pp
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 q.size
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 q.size
  s10 : BitVec.ofInt 64 (V.fr .s10) = P.sg
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.pl
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 numcells
  q : ∀ i < q.size, V.w2 i = (q[i]! : Int)
  rdi : s.regs.rdi.toBitVec = P.pact
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.M
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (NautyVerified.Spec.posOf last)

/-- **Back from `nextelement` (137)**: `eax` its result. -/
structure ScanR (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (last : Option Nat) (s : MachineData) : Prop where
  c : ScanC t P lab ptn active numcells V q s
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 q.size
  rax : NautyVerified.Proofs.Nextelement.NextSpec V.aw P.M (NautyVerified.Spec.posOf last)
    (s.regs.rax.toBitVec.setWidth 32).toInt

/-- **At `L40bcef` (1210)**, the queue empty: slot `0x08` = `numcells`. -/
structure Cl (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (s : MachineData) : Prop where
  at_ : At t P V s
  sv : SV P lab ptn active numcells V
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 numcells

/-- **At 145** (the scan done, the queue `q` not empty): `r11 = lab`, `r12 = g`, slot `0x24` =
`nactive`. -/
structure S145 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData) : Prop where
  at_ : At t P V s
  sv : SV P lab ptn active numcells V
  r11 : s.regs.r11.toBitVec = P.pl
  r14 : s.regs.r14.toBitVec = P.pp
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 numcells
  s24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 q.size
  q : ∀ i < q.size, V.w2 i = (q[i]! : Int)
  r12 : s.regs.r12.toBitVec = P.sg

/-- The exits of one turn of the scan from 137. -/
def ScanOut (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q : Array Nat) (last : Option Nat) (A : Nat → Int64) (m : MachineState) :
    Prop :=
  (m.pc = A 132 ∧ ∃ r : Nat, active.nextElem last = some r ∧
    ∃ V', ScanH t P lab ptn active numcells V' (q.push r) (some r) m.data) ∨
  (m.pc = A 1210 ∧ active.nextElem last = none ∧ q.size = 0 ∧
    ∃ V', Cl t P lab ptn active numcells V' m.data) ∨
  (m.pc = A 145 ∧ active.nextElem last = none ∧ 0 < q.size ∧
    ∃ V', S145 t P lab ptn active numcells V' q m.data)

/-! ## Stores in the body, keeping `Absent` -/

section St
variable {P : RP} {V : BV} {m m' : Mem 64}

theorem bfr_st (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) (f : RSF) {x : BitVec 64}
    {k : Nat} {v : Int} (hm' : m.storeInt x k v = m')
    (hx : x = P.r - 184#64 + BitVec.ofNat 64 f.off) (hk : f.width = k) :
    (m' =⋆ Body P { V with fr := setF V.fr f v }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx hk
  obtain ⟨F, hF⟩ := fr_load h f
  exact ⟨fr_store h f v, hab.store hF (Int.toBytes_length _ _) v⟩

theorem bfr_st4 (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) (f : RSF) (hw : f.width = 8)
    {x : BitVec 64} {v : Int} (hm' : m.storeInt x 4 v = m')
    (hx : x = P.r - 184#64 + BitVec.ofNat 64 f.off) :
    (m' =⋆ Body P { V with fr := setF V.fr f (lo32 (V.fr f) v) }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx
  obtain ⟨F, hF⟩ := fr_load4 h f hw
  exact ⟨fr_store4 h f hw v, hab.store hF (Int.toBytes_length _ _) v⟩

theorem bw1_st (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) {i : Nat} (hi : i < P.c1)
    {x : BitVec 64} {v : Int} (hm' : m.storeInt x 4 v = m') (hx : x = cellAddr 4 P.p1 i) :
    (m' =⋆ Body P { V with w1 := upd V.w1 i v }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx
  obtain ⟨F, hF⟩ := w1_load h hi
  exact ⟨w1_store h hi v, hab.store hF (Int.toBytes_length _ _) v⟩

theorem bw2_st (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) {i : Nat} (hi : i < P.c2)
    {x : BitVec 64} {v : Int} (hm' : m.storeInt x 4 v = m') (hx : x = cellAddr 4 P.p2 i) :
    (m' =⋆ Body P { V with w2 := upd V.w2 i v }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx
  obtain ⟨F, hF⟩ := w2_load h hi
  exact ⟨w2_store h hi v, hab.store hF (Int.toBytes_length _ _) v⟩

end St

/-! ## `CLEANUP` of a value up to `2^31` (the empty-queue exit, on `numcells`) -/

theorem sg_magic31 (C : Nat) (h : C < 2 ^ 31) : C * 9223653520421683209 / 2^78 = C / 32767 := by
  omega

/-- The quotient `C / 32767` by multiply-high and `sar $14`, for `C < 2^31`. -/
theorem sg_quot31 (C : Nat) (hC : C < 2 ^ 31) :
    (BitVec.ofNat 64 ((BitVec.ofInt 128 ((C : Int) * -9223090553287868407)).toNat >>> 64) +
      BitVec.ofNat 64 C).sshiftRight 14 = BitVec.ofNat 64 (C / 32767) := by
  rw [sg_hi_add C]
  have hy : C * 9223653520421683209 / 2^64 < 2^63 := by omega
  rw [BitVec.sshiftRight_eq_of_msb_false (by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : C * 9223653520421683209 / 2^64 < 2^64),
    Nat.div_div_eq_div_mul, sg_magic31 C hC]
  omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- `L40ac42` (116-126) to the scan head (132). -/
theorem sc_entry (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hO : ProOut t P lab ptn active numcells V s) (hnc : numcells < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 132 1555) ∧
        ∃ V', ScanH t P lab ptn active numcells V' #[] none m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 116⟩ := by
  have hm := hO.at_.mem
  have hrsp := hO.at_.mach.rsp
  have hab := hO.at_.mach.rom.2
  obtain ⟨F1, hF1⟩ := fr_load hm .s60
  obtain ⟨F2, hF2⟩ := fr_load hm .s10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access,
    Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s10 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨F3, hF3⟩ := fr_load hm1 .s18
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s18 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨F4, hF4⟩ := sa_pact_load hm2
  have hF5 := nc_load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF4 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF5 ?_
    kaddr
    rw [show RSF.s60.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hO.at_.fr.nc]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F6, hF6⟩ := fr_load4 hm2 .s28 rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF6 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  obtain ⟨hm3, hab3⟩ := bfr_st4 hm2 hab2 .s28 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl)
  clear hX
  obtain ⟨F7, hF7⟩ := fr_load hm3 .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF7 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm4
  obtain ⟨hm4, hab4⟩ := bfr_st hm3 hab3 .s08 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  sym =>
  kstep 1
  tactic =>
  rename_i vx va
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true }) only [vx, BitVec.xor_self]
  clear_value vx
  subst hvx
  dsimp only at hm4
  refine .done _ ⟨rfl, _, ⟨⟨⟨⟨hrsp, hO.at_.mach.df, hO.at_.mach.rom.1, hab4⟩,
    frOk_set (frOk_set (frOk_set (frOk_set hO.at_.fr (by decide) _) (by decide) _) (by decide) _)
      (by decide) _, hm4⟩,
    (SV.setfr ⟨hO.lab, hO.ptn, hO.nc, hO.act, hO.marks⟩ _), ?_, hO.regs.M, hO.regs.ptn, hO.regs.level, ?_, ?_, ?_,
    ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, ?_⟩⟩
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.pact.toNat : Int))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rfl
  · simp only [setF, ↓reduceIte, reduceCtorEq, BitVec.ofInt_toInt, hO.regs.g]
  · simp only [setF, ↓reduceIte, reduceCtorEq, BitVec.ofInt_toInt, hO.regs.lab]
  · simp only [setF, ↓reduceIte, reduceCtorEq, BitVec.ofInt_toInt]
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hO.nc, BitVec.ofInt_natCast]
    rw [ofNat_toNat_bv, ofNat_toNat_bv]
    exact Track4.signExtend_ofNat32' hnc
  · rfl


set_option maxHeartbeats 4000000 in
/-- The scan head (132-136): `nextelement(active, m, pos)` called, returning to 137. -/
theorem sc_call (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (last : Option Nat) (s : MachineData)
    (hH : ScanH t P lab ptn active numcells V q last s) (hq : q.size < 2 ^ 32) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 137 1555) + 17708 ∧
        NxK t P lab ptn active numcells V q last (refineSgProg.toExecutable.addrOf (min 137 1555))
          m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 132⟩ := by
  have hC := hH.c
  have hrsp := hC.at_.mach.rsp
  have hm := hC.at_.mem
  rw [nx_body_eq] at hm
  have hc := Kraken.Stack.Owned.elim hm
  have hbs := hc.choose_spec.1
  have hmc := hc.choose_spec.2
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    exact at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 192#64 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, ⟨by simp only [hrsp] <;> bv_omega, hC.at_.mach.df, hC.at_.fr,
    Mem.storeInt_sep _ 8 _ _ _ ⟨hmc, hbs⟩ _, hC.sv, hC.r13, hC.rbx, hC.r14, hC.r15, hC.r12, ?_,
    hC.s10, hC.s18, hC.s08, hC.q, hC.r13, ?_, hH.rdx⟩⟩
  · show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r12.toBitVec.toNat) = _
    rw [hC.r12]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbx.toBitVec.toNat)) = _
    rw [BitVec.ofNat_toNat, hC.rbx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega


set_option maxHeartbeats 4000000 in
/-- Back from `nextelement` (137-144, 128-131): store the result and loop, or leave the scan. -/
theorem sc_ret (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (last : Option Nat) (s : MachineData)
    (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j) (hF : Fixed t P)
    (hR : ScanR t P lab ptn active numcells V q last s)
    (hk : ∀ r, active.nextElem last = some r → q.size < P.n) (hqn : q.size ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (ScanOut t P lab ptn active numcells q last
        fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 137⟩ := by
  have hC := hR.c
  have hrsp := hC.at_.mach.rsp
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have e := Track4.Fn.RefineP.pk_nextElem (Track4.Fn.RefineP.pk_hrep hC.sv.act) hC.sv.act.1 hR.rax
  have hn30 := hF.nm.nlt
  sym =>
  kstep 2
  tactic =>
  rename_i vt va
  have hvt : vt = s.regs.rax.toBitVec.setWidth 32 := by
    simp (config := { zetaDelta := true }) only [vt, BitVec.and_self, ofNat_toNat_bv,
      BitVec.ofNat_toNat, Nat.shiftRight_zero, BitVec.setWidth_eq]
  clear_value vt
  subst hvt
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hsf' : sf.sf = (s.regs.rax.toBitVec.setWidth 32).msb := by rw [← hsf]
  sym =>
  kstep 1
  tactic =>
  by_cases hmsb : (s.regs.rax.toBitVec.setWidth 32).msb = true
  · simp only [hsf', hmsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hneg : (s.regs.rax.toBitVec.setWidth 32).toInt < 0 := by
      rw [BitVec.msb_eq_toInt] at hmsb; simpa using hmsb
    have hr1 : (s.regs.rax.toBitVec.setWidth 32).toInt = -1 := by
      rcases hR.rax with ⟨h1, -⟩ | ⟨v, h1, -⟩
      · exact h1
      · omega
    rw [if_pos hr1] at e
    obtain ⟨F1, hF1⟩ := fr_load hm .s24
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s24 hX
      (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
    clear hX
    obtain ⟨F2, hF2⟩ := fr_load hm1 .s18
    obtain ⟨F3, hF3⟩ := fr_load hm1 .s10
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    rename_i vz vb
    have hvz : vz = BitVec.ofNat 32 q.size := by
      simp (config := { zetaDelta := true }) only [vz, BitVec.and_self, hR.rbp]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      omega
    clear_value vz
    subst hvz
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hzf : sf2.zf = decide (q.size = 0) := by
      rw [← hsf2]
      show (BitVec.ofNat 32 q.size == 0#32) = _
      by_cases h0 : q.size = 0
      · simp [h0]
      · simp only [h0, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
    have hs24 : BitVec.ofInt 32 (setF V.fr RSF.s24 (BitVec.ofNat 32 s.regs.r12.toNat).toInt
        RSF.s24) = BitVec.ofNat 32 q.size := by
      rw [setF_self, BitVec.ofInt_toInt]
      show BitVec.ofNat 32 s.regs.r12.toBitVec.toNat = _
      rw [hC.r12]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    sym =>
    kstep 1
    tactic =>
    by_cases h0 : q.size = 0
    · simp only [hzf, h0, decide_true, ↓reduceIte]
      refine .done _ (Or.inr (Or.inl ⟨rfl, e, h0, _, ⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
        by exact frOk_set hC.at_.fr (by decide) _, hm1⟩, by exact hC.sv.setfr _, ?_⟩⟩))
      simp only [setF, reduceCtorEq, ↓reduceIte]; exact hC.s08
    · simp only [hzf, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine .done _ (Or.inr (Or.inr ⟨rfl, e, by omega, _, ⟨⟨⟨hrsp, hC.at_.mach.df,
        hC.at_.mach.rom.1, hab1⟩, by exact frOk_set hC.at_.fr (by decide) _, hm1⟩,
        by exact hC.sv.setfr _, ?_, hC.r14, hC.r15, ?_, hs24, by exact hC.q, ?_⟩⟩))
      · simp only [setF, reduceCtorEq, ↓reduceIte, RSF.width, ofInt_ofBytes_toBytes 64 8 rfl]
        exact hC.s18
      · simp only [setF, reduceCtorEq, ↓reduceIte]; exact hC.s08
      · simp only [setF, reduceCtorEq, ↓reduceIte, RSF.width, ofInt_ofBytes_toBytes 64 8 rfl]
        exact hC.s10
  · simp only [Bool.not_eq_true] at hmsb
    simp only [hsf', hmsb, Bool.not_false, ↓reduceIte]
    have r129 := hA.ripB.r129
    obtain ⟨Fw, hw⟩ := b_load hm .work2
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, r129]
      exact at_eq hw rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    have hpos : 0 ≤ (s.regs.rax.toBitVec.setWidth 32).toInt := by
      rw [BitVec.msb_eq_toInt] at hmsb; simpa using hmsb
    have hr1 : (s.regs.rax.toBitVec.setWidth 32).toInt ≠ -1 := by omega
    rw [if_neg hr1] at e
    have hqn := hk _ e
    have hq2 : q.size < P.c2 := by have := hF.c2; omega
    have hp2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nausparseR.width NausparseF.work2)
        (P.b NausparseF.work2))) = P.p2 := ofInt_ofBytes_toBytes 64 8 rfl _
    simp only [hp2]
    obtain ⟨F4, hF4⟩ := w2_load hm hq2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF4 ?_
      kaddr
      simp only [cellAddr, hC.r12, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bw2_st hm hab hq2 hX
      (by kaddr; simp only [cellAddr, hC.r12, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
    clear hX
    sym =>
    kstep 1
    tactic =>
    rename_i vr stt
    have hvr : vr = BitVec.ofNat 64 (q.size + 1) := by
      simp (config := { zetaDelta := true }) only [vr, ofNat_toNat_bv, hC.r12, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    clear_value vr
    subst hvr
    have hv32 : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64
        (BitVec.ofNat 32 s.regs.rax.toNat)).toNat).toNat = s.regs.rax.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      show s.regs.rax.toBitVec.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 64 % 2 ^ 32 = _
      omega
    refine .done _ (Or.inl ⟨rfl, _, e, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw2 _, hC.r13, hC.rbx, hC.r14, hC.r15, ?_,
      by exact hC.s10, by exact hC.s18, by exact hC.s08, ?_⟩, ?_⟩⟩)
    · show BitVec.ofNat 64 (q.size + 1) = _
      rw [Array.size_push]
    · intro i hi
      rw [Array.size_push] at hi
      show upd V.w2 q.size _ i = _
      rw [push_getElem! _ _ _ (by omega), hv32]
      unfold upd
      by_cases h : i = q.size
      · rw [if_pos h, if_pos h, Int.toNat_of_nonneg hpos]
      · rw [if_neg h, if_neg h, hC.q i (by omega)]
    · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat)) = _
      simp only [NautyVerified.Spec.posOf, Int.toNat_of_nonneg hpos, BitVec.ofInt_toInt]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      show s.regs.rax.toBitVec.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = _
      omega

set_option maxHeartbeats 4000000 in
/-- `L40bcef` (1210-1226): `ecx = CLEANUP(longcode)` (`longcode = numcells`), to the epilogue. -/
theorem sc_clean (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (s : MachineData) (hC : Cl t P lab ptn active numcells V s)
    (hnc : numcells < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 705 1555) ∧
        EpiIn t P V (Hex.GraphIso.Nauty.cleanup numcells) m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1210⟩ := by
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  obtain ⟨F, hF⟩ := fr_load hm .s08
  have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 numcells := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h08]
  sym =>
  kstep 2
  tactic =>
  rename_i a v s' _ _ _ _ low cf
  have hs1 : s'.dmem = s.dmem := by simp only [s']; split <;> rfl
  have hs2 : s'.rom = s.rom := by simp only [s']; split <;> rfl
  have hs3 : s'.df = s.df := by simp only [s']; split <;> rfl
  have hs4 : s'.regs.rsp = s.regs.rsp := by simp only [s']; split <;> rfl
  have ha : a.toInt = (numcells : Int) := by
    simp only [a, ofNat_toNat_shr0, BitVec.setWidth_eq, ofNat_toNat_bv]
    rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have hs5 : s'.regs.rbx.toBitVec = BitVec.ofNat 64 numcells := by
    simp only [s']; split
    · contradiction
    · rfl
  have hs6 : s'.regs.rdx.toBitVec = BitVec.ofNat 64 ((BitVec.ofInt 128
      ((numcells : Int) * -9223090553287868407)).toNat >>> 64) := by
    simp only [s']; split
    · contradiction
    · dsimp only
      rw [BitVec.setWidth_eq, show v = (numcells : Int) * -9223090553287868407
        by simp only [v, ha]]
  clear_value s'
  sym =>
  kstep 5
  tactic =>
  rename_i cnt
  have hcnt : cnt = 63 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 14 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, ↓reduceIte]
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 15 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 3
  tactic =>
  rename_i v9 _ _ _ _ _ v4 _ _ _ v1 _ v0 _
  have hz63 : (BitVec.ofNat 64 numcells).sshiftRight 63 = 0#64 := by
    rw [BitVec.sshiftRight_eq_of_msb_false (by
      rw [BitVec.msb_eq_decide]
      simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
      omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hq := sg_quot31 _ hnc
  have hv0 : v0 = BitVec.ofNat 32 (numcells % 32767) := by
    simp (config := { zetaDelta := true }) only [v0, v1, v4, v9, hs5, hs6, ofNat_toNat_shr0,
      BitVec.setWidth_eq, ofNat_toNat_bv, Int.natCast_one, Int.mul_one, BitVec.ofInt_toInt,
      ofInt_disp_zero, BitVec.add_zero, hz63, BitVec.sub_zero]
    have hrbxn : s'.regs.rbx.toNat = numcells := by
      show s'.regs.rbx.toBitVec.toNat = _
      rw [hs5, BitVec.toNat_ofNat]; omega
    rw [hq, hrbxn]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  clear_value v0
  subst hv0
  refine .done _ ⟨rfl, ⟨⟨⟨by show s'.regs.rsp.toBitVec = _; rw [hs4]; exact hrsp,
    by show s'.df = _; rw [hs3]; exact hC.at_.mach.df,
    by show s'.rom = _; rw [hs2]; exact hC.at_.mach.rom.1,
    by show Track4.Absent _ _ s'.dmem; rw [hs1]; exact hC.at_.mach.rom.2⟩, hC.at_.fr,
    by show Body P V s'.dmem; rw [hs1]; exact hm⟩, ?_⟩⟩
  show (BitVec.setWidth 64 (BitVec.ofNat 32 _)).setWidth 32 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Hex.GraphIso.Nauty.cleanup]
  omega

end

end Track4.Sp.Fn.RefineSg
