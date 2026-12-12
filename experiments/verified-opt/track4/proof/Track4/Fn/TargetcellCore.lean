import Track4.Lib.Target
import Track4.Fn.Shortprune
import Track4.Fn.Isautom
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.TargetcellCore

open Track4.Dense Track4.NautyState Track4.Fn Track4.Targetcell
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet)

/-! ## The fixed part of the core's state -/

/-- What stays fixed through `bestcell`'s loops: the entry state `t`, the return address, the
saved registers, the arguments, naugraph.c's statics `b`, and the caller's frame `F`. -/
structure K where
  t : MachineData
  ra : Int64
  vs : Nat → Int
  hint : Int
  M : Nat
  n : Nat
  rows : Array (VSet n)
  g : BitVec 64
  gw : Nat → BitVec 64
  labA : BitVec 64
  ptnA : BitVec 64
  labv : Array Nat
  ptnv : Array Nat
  level : Nat
  b : NaugraphF → Int
  F : Mem 64 → Prop

namespace K
variable (c : K)

abbrev r : BitVec 64 := c.t.regs.rsp.toBitVec
abbrev wp : BitVec 64 := BitVec.ofInt 64 (c.b .workperm)
abbrev bk : BitVec 64 := BitVec.ofInt 64 (c.b .bucket)
abbrev ws : BitVec 64 := BitVec.ofInt 64 (c.b .workset)
abbrev capP : Nat := (c.b .workpermSz).toNat
abbrev capB : Nat := (c.b .bucketSz).toNat
abbrev capS : Nat := (c.b .worksetSz).toNat

/-- The statics and the stack arguments. -/
def Z : Mem 64 → Prop :=
  naugraphR.At c.b ⋆ (ArgInt (c.r + 8) c.hint ⋆ (ArgInt (c.r + 16) c.M ⋆
    (ArgInt (c.r + 24) c.n ⋆ c.F)))

/-- The memory above the frame: `workperm` (`P`, `n` cells), the bucket block `Bk`, `workset`
(`W`, `M` cells), the graph, `lab`, `ptn` and `Z`. -/
def Inner (P : Nat → Int) (Bk : Mem 64 → Prop) (W : Nat → Int) : Mem 64 → Prop :=
  ArrCap 4 c.wp P c.n c.capP ⋆ (Bk ⋆ (ArrCap 8 c.ws W c.M c.capS ⋆
    (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆ (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆
    (CellsAt 4 c.ptnA (arrInt c.ptnv) c.n ⋆ c.Z)))))

end K

/-- The pure facts about the fixed part. -/
structure KOk (c : K) : Prop where
  n0 : 0 < c.n
  nlt : c.n < 1073741824
  nM : c.n ≤ 64 * c.M
  M0 : 0 < c.M
  Mlt : c.M < 33554432
  lev : c.level < 2147483648
  part : PartOk c.n c.level c.labv c.ptnv
  graph : ∀ v < c.n, SetRep (fun w => c.gw (c.M * v + w)) c.M c.rows[v]!
  capP : c.n ≤ c.capP
  capS : c.M ≤ c.capS
  capB : c.n + 2 ≤ c.capB
  bP : 0 ≤ c.b .workperm ∧ c.b .workperm + 4 * c.capP ≤ 2 ^ 47
  bS : 0 ≤ c.b .workset ∧ c.b .workset + 8 * c.capS ≤ 2 ^ 47
  bB : 0 ≤ c.b .bucket ∧ c.b .bucket + 4 * c.capB ≤ 2 ^ 47
  bit : RomCells 8 bitTbl bitsU 64 c.t.rom
  saved : Track4.NautyState.SavedOk c.t c.vs

/-- A state of the core: the frame with locals `bs`, the arrays, `rbp = g`. -/
structure St (c : K) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop) (W : Nat → Int)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = c.r - 168
  df : s.df = false
  rom : s.rom = c.t.rom
  absent : Absent naugraphBit 512 s.dmem
  bsLen : bs.length = 120
  mem : s.dmem =⋆ TFrame c.r bs c.vs c.ra (c.Inner P Bk W)
  rbp : s.regs.rbp.toBitVec = c.g

/-! ## Access to the arrays -/

/-- A load of, and a store into, an array that the frame's contents split off. -/
theorem frame_cells {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : (Nat → Int) → Mem 64 → Prop} {B : Mem 64 → Prop} {k n i : Nat} {a : BitVec 64}
    {P : Nat → Int} (hA : ∀ Q, A Q = CellsAt k a Q n ⋆ B)
    (h : m =⋆ TFrame r bs vs ra (A P)) (hi : i < n) :
    (∃ F, m =⋆ Eq ((Int.toBytes k (P i)).At (cellAddr k a i)) ⋆ F) ∧
      ∀ v, m.storeInt (cellAddr k a i) k v =⋆ TFrame r bs vs ra (A (upd P i v)) := by
  rw [TFrame.pull (hA P)] at h
  refine ⟨CellsAt.load h hi, fun v => ?_⟩
  rw [TFrame.pull (hA _)]
  exact CellsAt.store h hi v

theorem inner_wp (c : K) (Bk : Mem 64 → Prop) (W : Nat → Int) : ∀ Q, c.Inner Q Bk W =
    CellsAt 4 c.wp Q c.n ⋆ (Owned (4 * (c.capP - c.n)) (cellAddr 4 c.wp c.n) ⋆ (Bk ⋆
      (ArrCap 8 c.ws W c.M c.capS ⋆ (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆
      (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆ (CellsAt 4 c.ptnA (arrInt c.ptnv) c.n ⋆ c.Z)))))) :=
  fun Q => by unfold K.Inner ArrCap; ac_rfl

theorem inner_ws (c : K) (P : Nat → Int) (Bk : Mem 64 → Prop) : ∀ Q, c.Inner P Bk Q =
    CellsAt 8 c.ws Q c.M ⋆ (Owned (8 * (c.capS - c.M)) (cellAddr 8 c.ws c.M) ⋆
      (ArrCap 4 c.wp P c.n c.capP ⋆ (Bk ⋆ (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆
      (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆ (CellsAt 4 c.ptnA (arrInt c.ptnv) c.n ⋆ c.Z)))))) :=
  fun Q => by unfold K.Inner ArrCap; ac_rfl

theorem inner_ptn (c : K) (P : Nat → Int) (Bk : Mem 64 → Prop) (W : Nat → Int) :
    ∀ Q, (fun Q => CellsAt 4 c.ptnA Q c.n ⋆ (ArrCap 4 c.wp P c.n c.capP ⋆ (Bk ⋆
      (ArrCap 8 c.ws W c.M c.capS ⋆ (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆
      (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆ c.Z)))))) Q =
    CellsAt 4 c.ptnA Q c.n ⋆ (ArrCap 4 c.wp P c.n c.capP ⋆ (Bk ⋆
      (ArrCap 8 c.ws W c.M c.capS ⋆ (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆
      (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆ c.Z))))) := fun _ => rfl

theorem ptn_load {c : K} {bs : List UInt8} {P : Nat → Int} {Bk : Mem 64 → Prop} {W : Nat → Int}
    {m : Mem 64} (h : m =⋆ TFrame c.r bs c.vs c.ra (c.Inner P Bk W)) {i : Nat} (hi : i < c.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt c.ptnv i)).At (cellAddr 4 c.ptnA i)) ⋆ F := by
  have e : c.Inner P Bk W = CellsAt 4 c.ptnA (arrInt c.ptnv) c.n ⋆ (ArrCap 4 c.wp P c.n c.capP ⋆
      (Bk ⋆ (ArrCap 8 c.ws W c.M c.capS ⋆ (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆
      (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆ c.Z))))) := by unfold K.Inner; ac_rfl
  rw [e] at h
  exact (frame_cells (inner_ptn c P Bk W) h hi).1

theorem lab_load {c : K} {bs : List UInt8} {P : Nat → Int} {Bk : Mem 64 → Prop} {W : Nat → Int}
    {m : Mem 64} (h : m =⋆ TFrame c.r bs c.vs c.ra (c.Inner P Bk W)) {i : Nat} (hi : i < c.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt c.labv i)).At (cellAddr 4 c.labA i)) ⋆ F := by
  have e : c.Inner P Bk W = CellsAt 4 c.labA (arrInt c.labv) c.n ⋆ (ArrCap 4 c.wp P c.n c.capP ⋆
      (Bk ⋆ (ArrCap 8 c.ws W c.M c.capS ⋆ (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆
      (CellsAt 4 c.ptnA (arrInt c.ptnv) c.n ⋆ c.Z))))) := by unfold K.Inner; ac_rfl
  rw [e, TFrame.pull rfl] at h
  exact CellsAt.load h hi

theorem g_load {c : K} {bs : List UInt8} {P : Nat → Int} {Bk : Mem 64 → Prop} {W : Nat → Int}
    {m : Mem 64} (h : m =⋆ TFrame c.r bs c.vs c.ra (c.Inner P Bk W)) {i : Nat} (hi : i < c.M * c.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words c.gw i)).At (cellAddr 8 c.g i)) ⋆ F := by
  have e : c.Inner P Bk W = CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆ (ArrCap 4 c.wp P c.n c.capP ⋆
      (Bk ⋆ (ArrCap 8 c.ws W c.M c.capS ⋆ (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆
      (CellsAt 4 c.ptnA (arrInt c.ptnv) c.n ⋆ c.Z))))) := by unfold K.Inner; ac_rfl
  rw [e, TFrame.pull rfl] at h
  exact CellsAt.load h hi

theorem ng_load {c : K} {bs : List UInt8} {P : Nat → Int} {Bk : Mem 64 → Prop} {W : Nat → Int}
    {m : Mem 64} (h : m =⋆ TFrame c.r bs c.vs c.ra (c.Inner P Bk W)) (f : NaugraphF) :
    ∃ F, m =⋆ Eq ((Int.toBytes (naugraphR.width f) (c.b f)).At (naugraphR.addr f)) ⋆ F := by
  have e : c.Inner P Bk W = naugraphR.At c.b ⋆ (ArgInt (c.r + 8) c.hint ⋆ (ArgInt (c.r + 16) c.M ⋆
      (ArgInt (c.r + 24) c.n ⋆ (c.F ⋆ (ArrCap 4 c.wp P c.n c.capP ⋆ (Bk ⋆
      (ArrCap 8 c.ws W c.M c.capS ⋆ (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆
      (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆ CellsAt 4 c.ptnA (arrInt c.ptnv) c.n))))))))) := by
    unfold K.Inner K.Z; ac_rfl
  rw [e, TFrame.pull rfl] at h
  exact ⟨_, naugraphR.load h f⟩

theorem argM_load {c : K} {bs : List UInt8} {P : Nat → Int} {Bk : Mem 64 → Prop} {W : Nat → Int}
    {m : Mem 64} (h : m =⋆ TFrame c.r bs c.vs c.ra (c.Inner P Bk W)) :
    ∃ (xs : List UInt8) (F : Mem 64 → Prop), xs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes xs) = BitVec.ofInt 32 (c.M : Int) ∧ (m =⋆ Eq (xs.At (c.r + 16)) ⋆ F) := by
  have e : c.Inner P Bk W = ArgInt (c.r + 16) c.M ⋆ (naugraphR.At c.b ⋆ (ArgInt (c.r + 8) c.hint ⋆
      (ArgInt (c.r + 24) c.n ⋆ (c.F ⋆ (ArrCap 4 c.wp P c.n c.capP ⋆ (Bk ⋆
      (ArrCap 8 c.ws W c.M c.capS ⋆ (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆
      (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆ CellsAt 4 c.ptnA (arrInt c.ptnv) c.n))))))))) := by
    unfold K.Inner K.Z; ac_rfl
  rw [e, TFrame.pull rfl] at h
  have e2 : ArgInt (c.r + 16) (c.M : Int) = StackInt (c.r + 16) (c.M : Int) := rfl
  rw [e2] at h
  exact StackInt.load h


theorem toInt_ofInt64 {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 63) : (BitVec.ofInt 64 x).toInt = x := by
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact toInt_ofInt64_nat (by omega)

def Hide (p : Prop) : Prop := p
theorem Hide.mk {p : Prop} (h : p) : Hide p := h
theorem Hide.out {p : Prop} (h : Hide p) : p := h

section Blocks
attribute [local instance] chunk052_layout

theorem rip_wp : (chunk052.toExecutable.addrOf 95 + 159941).toBitVec = naugraphR.addr .workperm := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem entry_spec (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c.n) {Q : MachineState → Prop}
    (hK : ∀ s', St c (setW bs 48 (Int.toBytes 8 (c.b .workperm))) P Bk W s' →
      s'.regs.rdx.toBitVec.setWidth 32 = 0#32 → s'.regs.r12.toBitVec = 0#64 →
      s'.regs.rsi.toBitVec = c.wp → s'.regs.rbx = s.regs.rbx → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.regs.r9 = s.regs.r9 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 107⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 93⟩ := by
  replace hK := Hide.mk hK
  obtain ⟨F, hF⟩ := ng_load hs.mem .workperm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF ?_
    simp only [address_size]
    rw [Track4.IO.rip_addr, rip_wp]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show naugraphR.width .workperm = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]
  obtain ⟨F2, hF2⟩ := locals_load hs.mem hs.bsLen (o := 48) (k := 8) (by omega)
  have hwl : (window bs 48 8).length = 8 := by simp [window, hs.bsLen]
  have hr := hs.rsp
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [hr]; rfl
  case h_len => exact hwl
  kstep 0
  tactic =>
  paddr
  rw [hr, show BitVec.ofInt 64 (Int64.toInt 48) = BitVec.ofNat 64 48 from rfl,
    toInt_ofInt64 hk.bP.1 (by have := hk.bP.2; omega)]
  simp only [BitVec.xor_self]
  have hab1 := hs.absent.store hF2 hwl (c.b .workperm)
  have hm1 := locals_store hs.mem hs.bsLen (o := 48) (k := 8) (by omega) rfl (c.b .workperm)
  generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 c.n := by
    simp (config := { zetaDelta := true })
    rw [← hrbx]; apply BitVec.eq_of_toNat_eq; simp
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 32 c.n == BitVec.zero 32) = false := by
    have := hk.n0; have := hk.nlt
    simp only [BitVec.zero, beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hsg : (BitVec.ofNat 32 c.n).msb = false := msb_ofNat32 (by have := hk.nlt; omega)
  simp only [hz, hsg]
  sym =>
  kstep 1
  tactic =>
  simp only [ite_true]
  sym => kstep 0; tactic =>
  refine hK.out _ ⟨hr, hs.df, hs.rom, hab1, ?_, hm1, hs.rbp⟩ rfl rfl ?_ rfl rfl rfl rfl
  · rw [setW_length (by rw [Int.toBytes_length, hs.bsLen]; omega), hs.bsLen]
  · simp only [Prune.ofNat_toNat_bv]


/-! ## Phase 1: the starts of the nontrivial cells into `workperm` -/

/-- The registers phase 1 keeps. -/
structure P1Regs (c : K) (s : MachineData) : Prop where
  rsi : s.regs.rsi.toBitVec = c.wp
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c.n
  r14 : s.regs.r14.toBitVec = c.ptnA
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level
  r9 : s.regs.r9.toBitVec = c.labA

theorem idx_m4 (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 (i + 1) * BitVec.ofInt 64 ((4 : Nat) : Int) +
      BitVec.ofInt 64 (-4 : Int64).toInt = cellAddr 4 p i := by
  rw [cellAddr, show ((-4 : Int64).toInt) = -4 from by decide,
    show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, show BitVec.ofInt 64 (-4) = -4#64 from rfl,
    BitVec.ofNat_add, show 4 * i = i * 4 by omega, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 i = x
  bv_omega

set_option maxHeartbeats 1000000 in
theorem p1_inner_step (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s) (hr : P1Regs c s) (j : Nat)
    (hj : j < c.n) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j) {Q : MachineState → Prop}
    (hloop : ∀ s', St c bs P Bk W s' → P1Regs c s' → s'.regs.rcx = s.regs.rcx → c.level < c.ptnv[j]! →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (j + 1) →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 119⟩)
    (hexit : ∀ s', St c bs P Bk W s' → P1Regs c s' → s'.regs.rcx = s.regs.rcx → c.ptnv[j]! ≤ c.level →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 j →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 124⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 119⟩ := by
  replace hloop := Hide.mk hloop
  replace hexit := Hide.mk hexit
  obtain ⟨Fp, hp⟩ := ptn_load hs.mem hj
  sym =>
  kstep 4
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    paddr
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hrax, hr.r14, one_add_ofNat64]
    rw [idx_m4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hpj := hk.part.ptnSmall j hj
  have hcnd : (st.sf != st.of) = decide (c.level < c.ptnv[j]!) := by
    rw [← hst]
    simp only
    rw [cond_l32]
    simp only [Track4.IO.ofNat32_toNat, hr.r15, ofInt_ofBytes_toBytes 32 4 rfl, arrInt,
      toInt_ofInt32_nat hpj, toInt_ofNat32 hk.lev, Int.ofNat_lt]
  rename_i va _
  have hva : va = BitVec.ofNat 64 (j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hrax, one_add_ofNat64]
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_add_mod]
  clear_value va; subst hva
  have hrd : (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat)).setWidth 32 = BitVec.ofNat 32 j := by
    rw [setWidth_setWidth32, Track4.IO.ofNat32_toNat, hrax]
    apply BitVec.eq_of_toNat_eq; simp
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : c.level < c.ptnv[j]!
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hloop.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.rsi, hr.rbx, hr.r14, hr.r15, hr.r9⟩ rfl hlt rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hexit.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.rsi, hr.rbx, hr.r14, hr.r15, hr.r9⟩ rfl (by omega) hrd


theorem idx4 (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * BitVec.ofInt 64 ((4 : Nat) : Int) = cellAddr 4 p i := by
  rw [cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, show 4 * i = i * 4 by omega,
    BitVec.ofNat_mul]

theorem sw32_add1 {x : UInt64} {e : Nat} (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 e) :
    BitVec.ofNat 32 x.toNat + 1#32 = BitVec.ofNat 32 (e + 1) := by
  rw [Track4.IO.ofNat32_toNat, h, ofNat32_add_one]

set_option maxHeartbeats 1000000 in
/-- `L40934d`: `add $1,%edx; movslq %ecx,%r12; cmp %edx,%ebx; jg L409317`, after the cell `[i, e]`. -/
theorem p1_tail (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s) (hr : P1Regs c s) (e k : Nat)
    (he : e < c.n) (hkn : k + 1 < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 e)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1)) {Q : MachineState → Prop}
    (hnext : ∀ s', St c bs P Bk W s' → P1Regs c s' → e + 1 < c.n →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (e + 1) →
      s'.regs.r12.toBitVec = BitVec.ofNat 64 (k + 1) →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 107⟩)
    (hdone : ∀ s', St c bs P Bk W s' → P1Regs c s' → c.n ≤ e + 1 →
      s'.regs.r12.toBitVec = BitVec.ofNat 64 (k + 1) →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 129⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 124⟩ := by
  replace hnext := Hide.mk hnext
  replace hdone := Hide.mk hdone
  sym =>
  kstep 4
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  rename_i v1 _ v2 _
  have hv1 : v1 = BitVec.ofNat 32 (e + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
      BitVec.ofNat_toNat]
    rw [hrdx, one_add_ofNat32]
  clear_value v1; subst hv1
  have hcnd : (!st.zf && (st.sf == st.of)) = decide (e + 1 < c.n) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
      BitVec.ofNat_toNat, setWidth_setWidth32, hr.rbx]
    have := hk.nlt
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [decide_eq_decide]; omega
  have h12 : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rcx.toNat) = BitVec.ofNat 64 (k + 1) := by
    rw [Track4.IO.ofNat32_toNat, hrcx, signExtend_ofNat32' hkn]
  simp only [h12]
  have hrd : (BitVec.setWidth 64 (BitVec.ofNat 32 (e + 1))).setWidth 32 = BitVec.ofNat 32 (e + 1) :=
    setWidth_setWidth32 _
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : e + 1 < c.n
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hnext.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.rsi, hr.rbx, hr.r14, hr.r15, hr.r9⟩ hlt hrd rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hdone.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.rsi, hr.rbx, hr.r14, hr.r15, hr.r9⟩ (by omega) rfl


set_option maxHeartbeats 1000000 in
/-- `L409310`: `add $1,%edx; cmp %edx,%ebx; jle L409357`, after the singleton cell `[i]`. -/
theorem p1_skip (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s) (hr : P1Regs c s) (i : Nat)
    (hi : i < c.n) (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    {Q : MachineState → Prop}
    (hnext : ∀ s', St c bs P Bk W s' → P1Regs c s' → i + 1 < c.n →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (i + 1) → s'.regs.r12 = s.regs.r12 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 107⟩)
    (hdone : ∀ s', St c bs P Bk W s' → P1Regs c s' → c.n ≤ i + 1 → s'.regs.r12 = s.regs.r12 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 129⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 103⟩ := by
  replace hnext := Hide.mk hnext
  replace hdone := Hide.mk hdone
  sym =>
  kstep 3
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  rename_i v1 _ v2 _
  have hv1 : v1 = BitVec.ofNat 32 (i + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
      BitVec.ofNat_toNat]
    rw [hrdx, one_add_ofNat32]
  clear_value v1; subst hv1
  have hcnd : ((st.sf != st.of) || st.zf) = decide (c.n ≤ i + 1) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
      BitVec.ofNat_toNat, setWidth_setWidth32, hr.rbx]
    have := hk.nlt
    rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [decide_eq_decide]; omega
  have hrd : (BitVec.setWidth 64 (BitVec.ofNat 32 (i + 1))).setWidth 32 = BitVec.ofNat 32 (i + 1) :=
    setWidth_setWidth32 _
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : c.n ≤ i + 1
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hdone.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.rsi, hr.rbx, hr.r14, hr.r15, hr.r9⟩ hlt rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hnext.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.rsi, hr.rbx, hr.r14, hr.r15, hr.r9⟩ (by omega) hrd rfl

set_option maxHeartbeats 2000000 in
/-- `L409317`: position `i`, `k` starts found. -/
theorem p1_step (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s) (hr : P1Regs c s) (i k : Nat)
    (hi : i < c.n) (hki : k ≤ i) (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 k)
    {Q : MachineState → Prop}
    (hA : ∀ s', St c bs P Bk W s' → P1Regs c s' → c.ptnv[i]! ≤ c.level →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 i → s'.regs.r12 = s.regs.r12 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 103⟩)
    (hB : ∀ s', St c bs (upd P k i) Bk W s' → P1Regs c s' → c.level < c.ptnv[i]! →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1) →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1) →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 119⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 107⟩ := by
  replace hA := Hide.mk hA
  replace hB := Hide.mk hB
  obtain ⟨Fp, hp⟩ := ptn_load hs.mem hi
  sym =>
  kstep 4
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    paddr
    rw [Track4.IO.ofNat32_toNat, hrdx, signExtend_ofNat32' (by have := hk.nlt; omega), hr.r14, idx4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hpi := hk.part.ptnSmall i hi
  have hcnd : (st.sf == st.of) = decide (c.ptnv[i]! ≤ c.level) := by
    rw [← hst]
    simp only
    rw [cond_ge32]
    simp only [Track4.IO.ofNat32_toNat, hr.r15, ofInt_ofBytes_toBytes 32 4 rfl, arrInt,
      toInt_ofInt32_nat hpi, toInt_ofNat32 hk.lev, Int.ofNat_le]
  paddr
  simp only [Track4.IO.ofNat32_toNat, hrdx, signExtend_ofNat32' (show i < 2 ^ 31 by have := hk.nlt; omega),
    hr.r14, idx4]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hle : c.ptnv[i]! ≤ c.level
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hA.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.rsi, hr.rbx, hr.r14, hr.r15, hr.r9⟩ hle hrdx rfl
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨Fw, hw⟩, hwst⟩ := frame_cells (inner_wp c Bk W) hs.mem (show k < c.n by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' hw ?_
      paddr
      rw [hr.rsi, hr12, idx4]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    paddr
    simp only [hr.rsi, hr12, idx4]
    have hiv : (BitVec.ofNat 32 s.regs.rdx.toNat).toInt = (i : Int) := by
      rw [Track4.IO.ofNat32_toNat, hrdx, toInt_ofNat32 (by have := hk.nlt; omega)]
    rw [hiv]
    have hab1 := hs.absent.store hw (Int.toBytes_length _ _) (i : Int)
    have hm1 := hwst (i : Int)
    generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
    obtain ⟨Fp2, hp2⟩ := ptn_load hm1 hi
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine sep_at_eq' hp2 ?_
      paddr
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    refine gen_status _ _ fun st2 hst2 => ?_
    simp only at hst2 ⊢
    have hcnd2 : (st2.sf == st2.of) = false := by
      rw [← hst2]
      simp only
      rw [cond_ge32]
      simp only [Track4.IO.ofNat32_toNat, hr.r15, ofInt_ofBytes_toBytes 32 4 rfl, arrInt,
        toInt_ofInt32_nat hpi, toInt_ofNat32 hk.lev, Int.ofNat_le]
      simpa using hle
    sym => kstep 1; tactic =>
    simp only [hcnd2, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 3; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 (i + 1) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
        BitVec.ofNat_toNat]
      rw [hrdx, one_add_ofNat32]
    clear_value v; subst hv
    have hn := hk.nlt
    refine hB.out _ ⟨hs.rsp, hs.df, hs.rom, hab1, hs.bsLen, hm1, hs.rbp⟩
      ⟨hr.rsi, hr.rbx, hr.r14, hr.r15, hr.r9⟩ (by omega) ?_ ?_
    · rw [setWidth_setWidth32, hr12, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from by simp,
        ofNat64_add_one]
      apply BitVec.eq_of_toNat_eq; simp
    · simp only [Prune.ofNat_toNat_bv, BitVec.ofNat_toNat, setWidth_setWidth32]
      exact signExtend_ofNat32' (by omega)


end Blocks

/-- The starts of the nontrivial cells (HexGraphIso's `bestcell`). -/
def S (c : K) : List Nat :=
  NautyVerified.Spec.Bestcell.startsOf (Hex.GraphIso.Nauty.cells.go c.ptnv c.level c.n (c.n - 0) 0)

theorem drop_cons {L R : List Nat} {k x : Nat} (h : L.drop k = x :: R) :
    k < L.length ∧ L[k]! = x ∧ L.drop (k + 1) = R := by
  have hk : k < L.length := by
    rcases Nat.lt_or_ge k L.length with h' | h'
    · exact h'
    · rw [List.drop_of_length_le h'] at h; exact absurd h (by simp)
  refine ⟨hk, ?_, ?_⟩
  · rw [getElem!_pos L k hk]
    have := congrArg List.head? h
    rw [List.head?_drop, List.getElem?_eq_getElem hk] at this
    simpa using this
  · rw [← List.drop_drop, h]; rfl

theorem drop_nil {L : List Nat} {k : Nat} (h : L.drop k = []) : L.length ≤ k := by
  simpa using h

section Loops
attribute [local instance] chunk052_layout

theorem p1_inner (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (i : Nat) (hi : i < c.n) (R0 : UInt64) {Q : MachineState → Prop}
    (hexit : ∀ s', St c bs P Bk W s' → P1Regs c s' → s'.regs.rcx = R0 →
      s'.regs.rdx.toBitVec.setWidth 32 =
        BitVec.ofNat 32 (Hex.GraphIso.Nauty.cellEnd c.ptnv c.level i) →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 124⟩) :
    ∀ d j s, Hex.GraphIso.Nauty.cellEnd c.ptnv c.level i - j = d → i < j →
      j ≤ Hex.GraphIso.Nauty.cellEnd c.ptnv c.level i → St c bs P Bk W s → P1Regs c s →
      s.regs.rcx = R0 → s.regs.rax.toBitVec = BitVec.ofNat 64 j →
      Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 119⟩ := by
  have sp := NautyVerified.Spec.cellEnd_spec hk.part.ptnSize hi hk.part.ptnLast
  generalize Hex.GraphIso.Nauty.cellEnd c.ptnv c.level i = e at sp hexit ⊢
  intro d
  induction d with
  | zero =>
    intro j s hd hij hje hs hr hrc hrax
    refine p1_inner_step c hk bs P Bk W s hs hr j (by omega) hrax ?_ ?_
    · intro s' _ _ _ hlt _
      have : j = e := by omega
      subst this; omega
    · intro s' hs' hr' hrc' hle hrd
      have : j = e := by
        rcases Nat.lt_or_ge j e with h | h
        · have := sp.2.2.2 j (by omega) h; omega
        · omega
      subst this
      exact hexit s' hs' hr' (hrc'.trans hrc) hrd
  | succ d ih =>
    intro j s hd hij hje hs hr hrc hrax
    refine p1_inner_step c hk bs P Bk W s hs hr j (by omega) hrax ?_ ?_
    · intro s' hs' hr' hrc' hlt hrax'
      exact ih (j + 1) s' (by omega) (by omega) (by omega) hs' hr' (hrc'.trans hrc) hrax'
    · intro s' hs' hr' hrc' hle hrd
      have : j = e := by
        rcases Nat.lt_or_ge j e with h | h
        · have := sp.2.2.2 j (by omega) h; omega
        · omega
      subst this
      exact hexit s' hs' hr' (hrc'.trans hrc) hrd

theorem p1_loop (c : K) (hk : KOk c) (bs : List UInt8) (Bk : Mem 64 → Prop) (W : Nat → Int)
    {Q : MachineState → Prop}
    (hX : ∀ s' P', St c bs P' Bk W s' → P1Regs c s' →
      (∀ j < (S c).length, P' j = ((S c)[j]! : Int)) →
      s'.regs.r12.toBitVec = BitVec.ofNat 64 (S c).length →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 129⟩) :
    ∀ d i k P s, c.n - i = d → i < c.n → k ≤ i → k ≤ (S c).length →
      (S c).drop k = NautyVerified.Spec.Bestcell.startsOf
        (Hex.GraphIso.Nauty.cells.go c.ptnv c.level c.n (c.n - i) i) →
      (∀ j < k, P j = ((S c)[j]! : Int)) → St c bs P Bk W s → P1Regs c s →
      s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 i → s.regs.r12.toBitVec = BitVec.ofNat 64 k →
      Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 107⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro i k P s hd hi hki hkS hdrop hP hs hr hrdx hr12
  have hstep := NautyVerified.Spec.Bestcell.starts_step hk.part.ptnSize hk.part.ptnLast hi
  have sp := NautyVerified.Spec.cellEnd_spec hk.part.ptnSize hi hk.part.ptnLast
  have hn := hk.nlt
  refine p1_step c hk bs P Bk W s hs hr i k hi hki hrdx hr12 ?_ ?_
  · -- a singleton cell
    intro s1 hs1 hr1 hle hrd1 h121
    have hce := NautyVerified.Spec.Bestcell.cellEnd_self hk.part.ptnSize hk.part.ptnLast hi hle
    rw [ite_eq_right (by omega), hce, List.nil_append] at hstep
    rw [hstep] at hdrop
    refine p1_skip c hk bs P Bk W s1 hs1 hr1 i hi hrd1 ?_ ?_
    · intro s2 hs2 hr2 hlt hrd2 h122
      exact ih (c.n - (i + 1)) (by omega) (i + 1) k P s2 rfl hlt (by omega) hkS hdrop hP hs2 hr2 hrd2
        (by rw [h122, h121, hr12])
    · intro s2 hs2 hr2 hge h122
      rw [NautyVerified.Spec.Bestcell.starts_end _ _ hge] at hdrop
      have hl := drop_nil hdrop
      have hkl : k = (S c).length := by omega
      subst hkl
      exact hX s2 P hs2 hr2 hP (by rw [h122, h121, hr12])
  · intro s1 hs1 hr1 hlt hrc1 hrax1
    rw [ite_eq_left hlt, List.singleton_append] at hstep
    rw [hstep] at hdrop
    obtain ⟨hkl, hSk, hdrop'⟩ := drop_cons hdrop
    have hne := NautyVerified.Spec.Bestcell.cellEnd_ne hk.part.ptnSize hk.part.ptnLast hi hlt
    have hP' : ∀ j < k + 1, upd P k (i : Int) j = ((S c)[j]! : Int) := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk; simp [upd, hSk]
      · simp only [upd, hjk, ↓reduceIte]; exact hP j (by omega)
    refine p1_inner c hk bs (upd P k i) Bk W i hi s1.regs.rcx ?_ _ (i + 1) s1 rfl (by omega)
      (by omega) hs1 hr1 rfl hrax1
    intro s2 hs2 hr2 hrc2 hrd2
    refine p1_tail c hk bs (upd P k i) Bk W s2 hs2 hr2 _ k sp.2.1 (by omega) hrd2
      (by rw [hrc2]; exact hrc1) ?_ ?_
    · intro s3 hs3 hr3 hlt3 hrd3 h123
      exact ih _ (by omega) _ (k + 1) _ s3 rfl hlt3 (by omega) hkl hdrop' hP' hs3 hr3 hrd3 h123
    · intro s3 hs3 hr3 hge h123
      rw [NautyVerified.Spec.Bestcell.starts_end _ _ hge] at hdrop'
      have hl := drop_nil hdrop'
      have hkl' : k + 1 = (S c).length := by omega
      rw [hkl'] at hP' h123
      exact hX s3 _ hs3 hr3 hP' h123

end Loops

/-! ## Back to the caller's view -/

theorem arrCap_dyn {k : Nat} {cap p : Int} {vs : Nat → Int} {n : Nat} {m : Mem 64}
    (hn : n ≤ cap.toNat) (hc : 0 ≤ cap) (hb : 0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47)
    (h : ArrCap k (BitVec.ofInt 64 p) vs n cap.toNat m) : DynBlock k cap p m := by
  refine DynBlock.intro hc (.inr hb) ?_
  have hkc : k * cap.toNat ≤ 2 ^ 64 := by omega
  have e : k * cap.toNat = k * n + k * (cap.toNat - n) := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [e, Owned.split _ _ _ (by omega)]
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  refine ⟨m1, m2, hu, hd, CellsAt.owned k _ vs n m1 (by
    have : k * n ≤ k * cap.toNat := Nat.mul_le_mul_left _ hn
    omega) h1, ?_⟩
  simpa [cellAddr] using h2

theorem inner_cargs (c : K) (hk : KOk c) (P : Nat → Int) (Bk : Mem 64 → Prop) (W : Nat → Int)
    (hBk : ∀ m, Bk m → DynBlock 4 (c.b .bucketSz) (c.b .bucket) m) (m : Mem 64)
    (h : c.Inner P Bk W m) :
    CArgs c.r c.rows c.g c.gw c.labA c.ptnA c.labv c.ptnv c.level c.hint c.M c.b c.F m := by
  have e : c.Inner P Bk W = ArgInt (c.r + 8) c.hint ⋆ (ArgInt (c.r + 16) c.M ⋆
      (ArgInt (c.r + 24) c.n ⋆ (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆
      ((CellsAt 4 c.labA (arrInt c.labv) c.n ⋆ CellsAt 4 c.ptnA (arrInt c.ptnv) c.n) ⋆
      ((naugraphR.At c.b ⋆ (Bk ⋆ (ArrCap 4 c.wp P c.n c.capP ⋆ ArrCap 8 c.ws W c.M c.capS))) ⋆
      c.F))))) := by
    unfold K.Inner K.Z; ac_rfl
  rw [e] at h
  have hP0 : 0 ≤ c.b .workpermSz := by
    have := hk.capP; have := hk.n0; simp only [K.capP] at *; omega
  have hS0 : 0 ≤ c.b .worksetSz := by
    have := hk.capS; have := hk.M0; simp only [K.capS] at *; omega
  unfold CArgs NgOpen
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => ?_) h) h) h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  refine ⟨m1, m2, hu, hd, ⟨hk.graph, h1⟩, ?_⟩
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := h2
  refine ⟨m3, m4, hu', hd', ⟨hk.part, h3⟩, ?_⟩
  refine sep_mono (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (hBk) (fun _ h =>
    sep_mono (fun _ h => arrCap_dyn hk.capP hP0 hk.bP h)
      (fun _ h => arrCap_dyn hk.capS hS0 hk.bS h) h) h) h) (fun _ h => h) h4

theorem tframe_mono {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A B : Mem 64 → Prop} (hAB : ∀ m, A m → B m) {m : Mem 64} (h : TFrame r bs vs ra A m) :
    TFrame r bs vs ra B m := by
  unfold TFrame at h ⊢
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) hAB h) h) h) h

section Exit
attribute [local instance] chunk052_layout

/-- The return, from index 37 (`L409214`'s `add`) or 306, with `eax = v`. -/
theorem core_exit (c : K) (hk : KOk c) (k : Nat) (hk' : k = 37 ∨ k = 306) (bs : List UInt8)
    (P : Nat → Int) (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hBk : ∀ m, Bk m → DynBlock 4 (c.b .bucketSz) (c.b .bucket) m) (v : Nat)
    (hv : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = c.ra ∧ st.data.rom = c.t.rom ∧
      SysV.Ret 200 (CArgs c.r c.rows c.g c.gw c.labA c.ptnA c.labv c.ptnv c.level c.hint c.M c.b c.F)
        c.ra c.t st.data ∧ st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
      ⟨s, chunk052.toExecutable.addrOf k⟩ := by
  have hm := tframe_mono (inner_cargs c hk P Bk W hBk) hs.mem
  refine eventually_weaken _ _ _ _ ?_ (exit_spec k hk' c.t c.ra _ bs c.vs hs.bsLen hk.saved s hs.rsp
    hs.df hm)
  rintro st ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2.trans hs.rom, h3, by rw [h4]; exact hv⟩

end Exit
/-! ## The `memset` calls' frame -/

/-- The frame with the callee's return-address slot taken out. -/
def TF8 (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64) (A : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Owned 24 (r - 200) ⋆ (Locals r bs ⋆ (Saved r vs ⋆ (RetCell ra r ⋆ A)))

theorem tframe_eq8 (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (A : Mem 64 → Prop) : TFrame r bs vs ra A = Owned 8 (r - 176) ⋆ TF8 r bs vs ra A := by
  unfold TFrame TF8
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show r - 200 + BitVec.ofNat 64 24 = r - 176 by bv_omega]
  ac_rfl

/-- At a `call memset` of `chunk052` with return address `retA`, `memset(d, 0, len)`. -/
structure AtCall (c : K) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop) (W : Nat → Int)
    (retA : Int64) (d : BitVec 64) (len : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = c.r - 176
  df : s.df = false
  rom : s.rom = c.t.rom
  absent : Absent naugraphBit 512 s.dmem
  bsLen : bs.length = 120
  mem : s.dmem =⋆ RetCell retA (c.r - 176) ⋆ TF8 c.r bs c.vs c.ra (c.Inner P Bk W)
  rbp : s.regs.rbp.toBitVec = c.g
  rdi : s.regs.rdi.toBitVec = d
  rsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8
  rdx : s.regs.rdx.toBitVec.toNat = len

theorem win_load {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFrame r bs vs ra A) (hbl : bs.length = 120) {o k : Nat}
    (hok : o + k ≤ 120) {xs : List UInt8} (hw : window bs o k = xs) :
    ∃ F, m =⋆ Eq (xs.At (r - 168 + BitVec.ofNat 64 o)) ⋆ F := by
  rw [← hw]; exact locals_load h hbl hok

theorem window_length' {bs : List UInt8} (hbl : bs.length = 120) {o k : Nat} (hok : o + k ≤ 120) :
    (window bs o k).length = k := by
  simp [window, hbl]; omega

theorem setW_len {bs : List UInt8} (hbl : bs.length = 120) {o k : Nat} (hok : o + k ≤ 120)
    (v : Int) : (setW bs o (Int.toBytes k v)).length = 120 := by
  rw [setW_length (by rw [Int.toBytes_length]; omega), hbl]

theorem win_ne {bs : List UInt8} (hbl : bs.length = 120) {o k : Nat} (hok : o + k ≤ 120) (v : Int)
    {o' k' : Nat} (hd : o' + k' ≤ o ∨ o + k ≤ o') :
    window (setW bs o (Int.toBytes k v)) o' k' = window bs o' k' :=
  window_setW_ne (by rw [Int.toBytes_length]; omega) (by rw [Int.toBytes_length]; exact hd)

theorem win_self {bs : List UInt8} (hbl : bs.length = 120) {o k : Nat} (hok : o + k ≤ 120)
    (v : Int) : window (setW bs o (Int.toBytes k v)) o k = Int.toBytes k v := by
  have := window_setW_self (bs := bs) (o := o) (xs := Int.toBytes k v)
    (by rw [Int.toBytes_length]; omega)
  rwa [Int.toBytes_length] at this

theorem sw_ofNat64 {j : Nat} (hj : j < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 j)) = BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega)]
theorem sub1_ofNat64 {k : Nat} (hk : 0 < k) :
    BitVec.ofNat 64 k + BitVec.ofInt 64 (Int64.toInt (-1)) = BitVec.ofNat 64 (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 from by simp, Nat.add_sub_cancel,
    ← ofNat64_add_one, BitVec.add_assoc, show (1#64 + -1#64) = 0#64 from by decide, BitVec.add_zero]

theorem sx_ofNat64 {j : Nat} (hj : j < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 j)) = BitVec.ofNat 64 j := by
  rw [show BitVec.setWidth 32 (BitVec.ofNat 64 j) = BitVec.ofNat 32 j by
    apply BitVec.eq_of_toNat_eq; simp, signExtend_ofNat32' hj]

theorem shl2 (k : Nat) : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mul_comm]
theorem shl3 (k : Nat) : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mul_comm]

section BlockB
attribute [local instance] chunk052_layout

theorem rip_bk : (chunk052.toExecutable.addrOf 135 + 159799).toBitVec = naugraphR.addr .bucket := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- Index 133 (`k > 0`): `memset(bucket, 0, 4 k)`. -/
theorem blockB1 (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s) (hr : P1Regs c s) (k : Nat)
    (hk0 : 0 < k) (hkn : k ≤ c.n) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 k)
    {Q : MachineState → Prop}
    (hcall : ∀ s',
      AtCall c (setW bs 80 (Int.toBytes 8 c.bk.toInt)) P Bk W
        (chunk052.toExecutable.addrOf 144) c.bk (4 * k) s' →
      s'.regs.r12.toBitVec = BitVec.ofNat 64 k → s'.regs.r14.toBitVec = c.ptnA →
      s'.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level →
      Eventually (step1 chunk052.toExecutable) Q
        ⟨s', chunk052.toExecutable.addrOf 144 + -31376⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 133⟩ := by
  replace hcall := Hide.mk hcall
  have hn := hk.nlt
  obtain ⟨F2, hF2⟩ := ng_load hs.mem .bucket
  sym =>
  kstep 1
  tactic =>
  paddr
  rw [hr12, sub1_ofNat64 hk0, sw_ofNat64 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    simp only [address_size]
    rw [Track4.IO.rip_addr, rip_bk]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show naugraphR.width .bucket = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]
  obtain ⟨F3, hF3⟩ := locals_load hs.mem hs.bsLen (o := 80) (k := 8) (by omega)
  have hr0 := hs.rsp
  sym =>
  kstep 4
  tactic =>
  rename_i vsi _ cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  have hvsi : vsi = 0#32 := by simp (config := { zetaDelta := true })
  clear_value cnt vsi; subst hcnt hvsi
  simp only [show ((2 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((2 : Nat) == 1) = false from rfl, show (2 : Nat) < 64 from by decide, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [Prune.ofNat_toNat_bv, Track4.IO.ofNat32_toNat, BitVec.setWidth_eq, hr12, sw_ofNat64 (show k < 2 ^ 32 by omega), shl2]
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF3 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hs.bsLen (by omega)
  kstep 0
  tactic =>
  rename_i ax
  have hax : ax = BitVec.ofNat 64 (k - 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv]
  clear_value ax; subst hax
  rw [sx_ofNat64 (by omega)]
  paddr
  rw [hr0, show BitVec.ofInt 64 (Int64.toInt 80) = BitVec.ofNat 64 80 from rfl]
  have hab2 := hs.absent.store hF3 (window_length' hs.bsLen (by omega)) c.bk.toInt
  have hm2 := locals_store hs.mem hs.bsLen (o := 80) (k := 8) (by omega) rfl c.bk.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hab2 hm2 ⊢
  rw [tframe_eq8] at hm2
  obtain ⟨b8, hb8, hm8⟩ := Owned.elim hm2
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' hm8 (by simp (config := { zetaDelta := true }) only [hr0] <;> bv_omega)
  case h_len => exact hb8
  kstep 0
  tactic =>
  rename_i va _ rsp'
  have hva : va = 0#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, BitVec.sub_self]
  have hrsp : rsp' = c.r - 176 := by
    simp (config := { zetaDelta := true }) only [Prune.ofNat_toNat_u64, hr0]
    show _ = c.t.regs.rsp.toBitVec - 176; bv_omega
  clear_value va rsp'; subst hva hrsp
  paddr
  refine hcall.out _ ⟨rfl, hs.df, hs.rom, hab2.store hm8 hb8 _, setW_len hs.bsLen (by omega) _,
    Mem.storeInt_sep _ 8 b8 _ _ ⟨hm8, hb8⟩ _, hs.rbp, ?_, by simp, by simp; omega⟩ hr12 hr.r14 hr.r15
  simp

set_option maxHeartbeats 2000000 in
/-- `L409357`: `k` starts found. `k = 0`: return `n`; otherwise on to index 133. -/
theorem blockB (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s) (hr : P1Regs c s) (k : Nat)
    (hkn : k ≤ c.n) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 k) {Q : MachineState → Prop}
    (hzero : ∀ s' bs', St c bs' P Bk W s' → k = 0 →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c.n →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 37⟩)
    (hpos : ∀ s', St c (setW bs 56 (Int.toBytes 8 c.labA.toInt)) P Bk W s' → P1Regs c s' → 0 < k →
      s'.regs.r12.toBitVec = BitVec.ofNat 64 k →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 133⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 129⟩ := by
  replace hzero := Hide.mk hzero
  replace hpos := Hide.mk hpos
  obtain ⟨F1, hF1⟩ := locals_load hs.mem hs.bsLen (o := 56) (k := 8) (by omega)
  have hr0 := hs.rsp
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hs.bsLen (by omega)
  kstep 0
  tactic =>
  paddr
  rw [hr0, show BitVec.ofInt 64 (Int64.toInt 56) = BitVec.ofNat 64 56 from rfl, hr.r9]
  have hab1 := hs.absent.store hF1 (window_length' hs.bsLen (by omega)) c.labA.toInt
  have hm1 := locals_store hs.mem hs.bsLen (o := 56) (k := 8) (by omega) rfl c.labA.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 k := by
    simp (config := { zetaDelta := true })
    rw [Track4.IO.ofNat32_toNat, hr12]; apply BitVec.eq_of_toNat_eq; simp
  clear_value vt; subst hvt
  have hn := hk.nlt
  have hz : (BitVec.ofNat 32 k == BitVec.zero 32) = decide (k = 0) := by
    by_cases h0 : k = 0
    · subst h0; rfl
    · simp only [h0, decide_false, BitVec.zero, beq_eq_false_iff_ne, ne_eq]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
  simp only [hz]
  have hbl1 := setW_len hs.bsLen (o := 56) (k := 8) (by omega) c.labA.toInt
  by_cases h0 : k = 0
  · subst h0
    simp only [decide_true]
    sym => kstep 1; tactic =>
    simp only [ite_true]
    sym => kstep 4; tactic =>
    refine hzero.out _ _ ⟨hs.rsp, hs.df, hs.rom, hab1, hbl1, hm1, hs.rbp⟩ rfl ?_
    show (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbx.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, Track4.IO.ofNat32_toNat, hr.rbx]
  · simp only [h0, decide_false]
    sym => kstep 1; tactic =>
    simp only [ite_false]
    sym => kstep 0; tactic =>
    exact hpos.out _ ⟨hs.rsp, hs.df, hs.rom, hab1, hbl1, hm1, hs.rbp⟩ ⟨hr.rsi, hr.rbx, hr.r14, hr.r15, hr.r9⟩ (by omega) hr12

end BlockB

/-! ## The `memset` calls in the dense program -/

theorem tgt1 : (letI := chunk052_layout; chunk052.toExecutable.addrOf 144) + -31376 =
    (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [chunk004_exe]; decide +kernel

theorem tgt2 : (letI := chunk052_layout; chunk052.toExecutable.addrOf 199) + -31613 =
    (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [chunk004_exe]; decide +kernel

/-- `memset(a, 0, k n)` on an array the frame's contents split off: from the `call`'s target
(memset's entry), back at `retA` with the array zero. -/
theorem memset_frame (c : K) (hal : c.r.toNat % 16 = 8) {bs : List UInt8}
    {A : (Nat → Int) → Mem 64 → Prop} {B : Mem 64 → Prop} {k n : Nat} {a : BitVec 64}
    (hA : ∀ Q, A Q = CellsAt k a Q n ⋆ B) (hkn : k * n ≤ 2 ^ 64) (Q0 : Nat → Int) (retA : Int64)
    (s : MachineData) (hrsp : s.regs.rsp.toBitVec = c.r - 176) (hdf : s.df = false)
    (habs : Absent naugraphBit 512 s.dmem)
    (hm : s.dmem =⋆ RetCell retA (c.r - 176) ⋆ TF8 c.r bs c.vs c.ra (A Q0))
    (hrdi : s.regs.rdi.toBitVec = a) (hrsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8)
    (hrdx : s.regs.rdx.toBitVec.toNat = k * n) {P : MachineState → Prop}
    (hK : ∀ s', s'.regs.rsp.toBitVec = c.r - 168 → s'.df = false → SysV.SavedRegs s s' →
      s'.rom = s.rom → Absent naugraphBit 512 s'.dmem →
      (s'.dmem =⋆ TFrame c.r bs c.vs c.ra (A (fun _ => 0))) →
      Eventually (step1 denseProg.toExecutable) P ⟨s', retA⟩) :
    Eventually (step1 denseProg.toExecutable) P
      ⟨s, (letI := chunk004_WF; chunk004.toExecutable.addrOf 0)⟩ := by
  have hcall : SysV.Call 0 (CellsAt k a Q0 n ⋆ TF8 c.r bs c.vs c.ra B) retA s := by
    refine ⟨?_, hdf, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hrsp]; bv_omega
    · simp only [Reserve, Owned.zero, emp_sep]
      rw [hrsp]
      have e : TF8 c.r bs c.vs c.ra (A Q0) = CellsAt k a Q0 n ⋆ TF8 c.r bs c.vs c.ra B := by
        rw [hA]; unfold TF8; ac_rfl
      rw [← e]; exact hm
  refine eventually_trans _ _ _ _ (memset_cells_dense k n a Q0 _ retA s hcall hrdi hrsi hrdx hkn
    naugraphBit 512 habs) fun st ⟨hpc, ⟨hrsp', hdf', hsv, hm'⟩, _, hrom, hab⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc hrsp' hdf' hsv hm' hrom hab
  subst hpc
  refine hK d (by rw [hrsp', hrsp]; bv_omega) hdf' hsv hrom hab ?_
  simp only [Reserve, Owned.zero, emp_sep] at hm'
  rw [hrsp] at hm'
  rw [tframe_eq8, hA]
  have e : TF8 c.r bs c.vs c.ra (CellsAt k a (fun _ => 0) n ⋆ B) =
      CellsAt k a (fun _ => 0) n ⋆ TF8 c.r bs c.vs c.ra B := by unfold TF8; ac_rfl
  rw [e]; exact hm'

section BlockC
attribute [local instance] chunk052_layout

set_option maxHeartbeats 1000000 in
/-- `L4095fc`: `mov 0x30(%rsp),%rax; mov (%rax),%eax`, then the return: `eax = P i`, the
`workperm` cell `i` the local at `0x30` points at. -/
theorem exit304 (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s) (i v : Nat) (hi : i < c.n)
    (hv : P i = v) (hv' : v < 2 ^ 31)
    (hw : window bs 48 8 = Int.toBytes 8 (cellAddr 4 c.wp i).toInt)
    (hBk : ∀ m, Bk m → DynBlock 4 (c.b .bucketSz) (c.b .bucket) m) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = c.ra ∧ st.data.rom = c.t.rom ∧
      SysV.Ret 200 (CArgs c.r c.rows c.g c.gw c.labA c.ptnA c.labv c.ptnv c.level c.hint c.M c.b c.F)
        c.ra c.t st.data ∧ st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
      ⟨s, chunk052.toExecutable.addrOf 303⟩ := by
  obtain ⟨F1, hF1⟩ := win_load hs.mem hs.bsLen (o := 48) (k := 8) (by omega) hw
  obtain ⟨⟨F2, hF2⟩, -⟩ := frame_cells (inner_wp c Bk W) hs.mem hi
  have hr0 := hs.rsp
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine core_exit c hk 306 (.inr rfl) bs P Bk W _ ?_ hBk v ?_
  · exact ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
  show (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (P i))))).setWidth 32 = _
  rw [setWidth_setWidth32, ofInt_ofBytes_toBytes 32 4 rfl, hv, BitVec.ofInt_natCast]

end BlockC

section BlockC1
attribute [local instance] chunk052_layout

set_option maxHeartbeats 1000000 in
/-- Index 144, back from `memset(bucket)`: `cmp $1,%r12d; je L4095fc`. -/
theorem blockC1 (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s) (k : Nat) (hk0 : 0 < k)
    (hkn : k ≤ c.n) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 k) {Q : MachineState → Prop}
    (hone : ∀ s', St c bs P Bk W s' → k = 1 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 303⟩)
    (hmore : ∀ s', St c bs P Bk W s' → 2 ≤ k → s'.regs = s.regs →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 146⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 144⟩ := by
  replace hone := Hide.mk hone
  replace hmore := Hide.mk hmore
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hn := hk.nlt
  have hcnd : st.zf = decide (k = 1) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
      BitVec.ofNat_toNat, hr12]
    rw [cond_z32]
    have : BitVec.setWidth 32 (BitVec.ofNat 64 k) = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq; simp
    try rw [this]
    by_cases h1 : k = 1
    · subst h1; simp
    · simp only [h1, decide_false, decide_eq_false_iff_not]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases h1 : k = 1
  · simp only [h1, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hone.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩ h1
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hmore.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩ (by omega) rfl

end BlockC1

theorem subd_ofNat64 {k d : Nat} (hd : d ≤ k) (x : Int64) (hx : BitVec.ofInt 64 x.toInt = -BitVec.ofNat 64 d) :
    BitVec.ofNat 64 k + BitVec.ofInt 64 x.toInt = BitVec.ofNat 64 (k - d) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + d := ⟨k - d, by omega⟩
  rw [hx, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

section Setup
attribute [local instance] chunk052_layout

theorem rip_ws : (chunk052.toExecutable.addrOf 150 + 159768).toBitVec = naugraphR.addr .workset := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- Indices 146–153 of the set-up of the joined-cell loops. -/
theorem setup1 (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s) (k : Nat) (hk2 : 2 ≤ k)
    (hkn : k ≤ c.n) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 k)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level)
    (hw8 : window bs 8 8 = Int.toBytes 8 (c.M : Int)) {Q : MachineState → Prop}
    (hK : ∀ s', St c (setW (setW bs 92 (Int.toBytes 4 (c.level : Int))) 64 (Int.toBytes 8 (k : Int)))
        P Bk W s' → s'.regs.rax.toBitVec = BitVec.ofNat 64 (8 * c.M) →
      s'.regs.rbx.toBitVec = c.ws → s'.regs.rsi.toBitVec = BitVec.ofNat 64 c.M →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 k →
      s'.regs.r8 = s.regs.r8 → s'.regs.r14 = s.regs.r14 → s'.regs.r12 = s.regs.r12 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 154⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 146⟩ := by
  replace hK := Hide.mk hK
  have hn := hk.nlt
  have hM := hk.Mlt
  have hr0 := hs.rsp
  obtain ⟨F1, hF1⟩ := win_load hs.mem hs.bsLen (o := 8) (k := 8) (by omega) hw8
  obtain ⟨F2, hF2⟩ := locals_load hs.mem hs.bsLen (o := 92) (k := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hs.bsLen (by omega)
  kstep 0
  tactic =>
  paddr
  rw [ofInt_ofBytes_toBytes 64 8 rfl, hr12, subd_ofNat64 (d := 2) (by omega) _ (by simp),
    sw_ofNat64 (by omega), hr0, show BitVec.ofInt 64 (Int64.toInt 92) = BitVec.ofNat 64 92 from rfl]
  have hlv : (BitVec.ofNat 32 s.regs.r15.toNat).toInt = (c.level : Int) := by
    rw [Track4.IO.ofNat32_toNat, hr15, toInt_ofNat32 hk.lev]
  rw [hlv]
  have hab1 := hs.absent.store hF2 (window_length' hs.bsLen (by omega)) (c.level : Int)
  have hm1 := locals_store hs.mem hs.bsLen (o := 92) (k := 4) (by omega) rfl (c.level : Int)
  have hbl1 := setW_len hs.bsLen (o := 92) (k := 4) (by omega) (c.level : Int)
  generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
  obtain ⟨F3, hF3⟩ := ng_load hm1 .workset
  obtain ⟨xs, F4, hxl, hxv, hF4⟩ := argM_load hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF3 ?_
    simp only [address_size]
    rw [Track4.IO.rip_addr, rip_ws]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF4 ?_
    paddr
    rw [hr0]; show _ = c.t.regs.rsp.toBitVec - 168 + 184#64; bv_omega
  case h_len => exact hxl
  kstep 0
  tactic =>
  have hMv : BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes xs)) = BitVec.ofNat 64 c.M := by
    rw [hxv, BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hMv, show naugraphR.width .workset = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl,
    BitVec.ofInt_natCast]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((3 : Nat) == 1) = false from rfl, show (3 : Nat) < 64 from by decide,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  paddr
  have hcx : BitVec.ofNat 64 (k - 2) + BitVec.ofInt 64 (Int64.toInt 2) = BitVec.ofNat 64 k := by
    rw [show BitVec.ofInt 64 (Int64.toInt 2) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  rw [hcx, shl3]
  obtain ⟨F5, hF5⟩ := locals_load hm1 hbl1 (o := 64) (k := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF5 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hbl1 (by omega)
  kstep 0
  tactic =>
  paddr
  rw [hr0, show BitVec.ofInt 64 (Int64.toInt 64) = BitVec.ofNat 64 64 from rfl,
    toInt_ofNat64 (by omega)]
  have hab2 := hab1.store hF5 (window_length' hbl1 (by omega)) (k : Int)
  have hm2 := locals_store hm1 hbl1 (o := 64) (k := 8) (by omega) rfl (k : Int)
  generalize Mem.storeInt _ _ _ _ = dm2 at hab2 hm2 ⊢
  exact hK.out _ ⟨hs.rsp, hs.df, hs.rom, hab2, setW_len hbl1 (by omega) _, hm2, hs.rbp⟩ rfl rfl rfl rfl
    rfl rfl rfl

end Setup

theorem sw64_ofNat32 {x : Nat} (h : x < 2 ^ 32) : (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

section Setup2
attribute [local instance] chunk052_layout

set_option maxHeartbeats 2000000 in
/-- Indices 154–166 of the set-up. -/
theorem setup2 (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hw56 : window bs 56 8 = Int.toBytes 8 c.labA.toInt)
    (hw80 : window bs 80 8 = Int.toBytes 8 c.bk.toInt)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (8 * c.M)) (hrbx : s.regs.rbx.toBitVec = c.ws)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 c.M) {Q : MachineState → Prop}
    (hK : ∀ s', St c (setW (setW (setW (setW bs 104 (Int.toBytes 8 ((8 * c.M : Nat) : Int))) 72
          (Int.toBytes 8 (c.ws + BitVec.ofNat 64 (8 * c.M)).toInt)) 96 (Int.toBytes 8 c.ws.toInt)) 88
          (Int.toBytes 4 ((c.M - 1 : Nat) : Int))) P Bk W s' →
      s'.regs.r15.toBitVec = c.labA → s'.regs.rcx.toBitVec = 1#64 → s'.regs.rdi.toBitVec = 1#64 →
      s'.regs.rsi.toBitVec = BitVec.ofNat 64 (c.M - 1) →
      s'.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 c.M - 2#32) →
      s'.regs.rbx.toBitVec = c.ws → s'.regs.r8.toBitVec = c.bk →
      s'.regs.r14 = s.regs.r14 → s'.regs.r12 = s.regs.r12 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 167⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 154⟩ := by
  replace hK := Hide.mk hK
  have hn := hk.nlt
  have hM := hk.Mlt
  have hM0 := hk.M0
  have hr0 := hs.rsp
  obtain ⟨F1, hF1⟩ := win_load hs.mem hs.bsLen (o := 56) (k := 8) (by omega) hw56
  obtain ⟨F2, hF2⟩ := locals_load hs.mem hs.bsLen (o := 104) (k := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hs.bsLen (by omega)
  kstep 0
  tactic =>
  paddr
  rw [hr0, show BitVec.ofInt 64 (Int64.toInt 104) = BitVec.ofNat 64 104 from rfl, hrax,
    toInt_ofNat64 (by omega), ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, hrbx]
  have hab1 := hs.absent.store hF2 (window_length' hs.bsLen (by omega)) ((8 * c.M : Nat) : Int)
  have hm1 := locals_store hs.mem hs.bsLen (o := 104) (k := 8) (by omega) rfl ((8 * c.M : Nat) : Int)
  have hbl1 := setW_len hs.bsLen (o := 104) (k := 8) (by omega) ((8 * c.M : Nat) : Int)
  generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
  have hw80' : window (setW bs 104 (Int.toBytes 8 ((8 * c.M : Nat) : Int))) 80 8 =
      Int.toBytes 8 c.bk.toInt := by rw [win_ne hs.bsLen (by omega) _ (by omega), hw80]
  obtain ⟨F3, hF3⟩ := win_load hm1 hbl1 (o := 80) (k := 8) (by omega) hw80'
  obtain ⟨F4, hF4⟩ := locals_load hm1 hbl1 (o := 72) (k := 8) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF3 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF4 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hbl1 (by omega)
  kstep 0
  tactic =>
  paddr
  simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, BitVec.ofNat_toNat, hrsi,
    ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  rw [show BitVec.setWidth 32 (BitVec.ofNat 64 c.M) = BitVec.ofNat 32 c.M from by
    apply BitVec.eq_of_toNat_eq; simp]
  simp only [ofNat32_sub_one _ hM0, sw64_ofNat32 (show c.M - 1 < 2 ^ 32 by omega)]
  rw [hr0, show BitVec.ofInt 64 (Int64.toInt 72) = BitVec.ofNat 64 72 from rfl]
  have hab2 := hab1.store hF4 (window_length' hbl1 (by omega)) (c.ws + BitVec.ofNat 64 (8 * c.M)).toInt
  have hm2 := locals_store hm1 hbl1 (o := 72) (k := 8) (by omega) rfl (c.ws + BitVec.ofNat 64 (8 * c.M)).toInt
  have hbl2 := setW_len hbl1 (o := 72) (k := 8) (by omega) (c.ws + BitVec.ofNat 64 (8 * c.M)).toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hab2 hm2 ⊢
  obtain ⟨xs, F5, hxl, hxv, hF5⟩ := argM_load hm2
  obtain ⟨F6, hF6⟩ := locals_load hm2 hbl2 (o := 96) (k := 8) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF5 ?_
    paddr
    rw [hr0]; show _ = c.t.regs.rsp.toBitVec - 168 + 184#64; bv_omega
  case h_len => exact hxl
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF6 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hbl2 (by omega)
  kstep 0
  tactic =>
  paddr
  simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, BitVec.ofNat_toNat, hrax,
    BitVec.add_sub_cancel, hxv]
  rw [hr0, show BitVec.ofInt 64 (Int64.toInt 96) = BitVec.ofNat 64 96 from rfl]
  have hab3 := hab2.store hF6 (window_length' hbl2 (by omega)) c.ws.toInt
  have hm3 := locals_store hm2 hbl2 (o := 96) (k := 8) (by omega) rfl c.ws.toInt
  have hbl3 := setW_len hbl2 (o := 96) (k := 8) (by omega) c.ws.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hab3 hm3 ⊢
  obtain ⟨F7, hF7⟩ := locals_load hm3 hbl3 (o := 88) (k := 4) (by omega)
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF7 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hbl3 (by omega)
  kstep 0
  tactic =>
  paddr
  have hax : BitVec.ofNat 32 ((BitVec.ofNat 64 ((BitVec.setWidth 64
      (BitVec.ofInt 32 (c.M : Int))).toNat >>> 0)).toNat >>> 0) = BitVec.ofNat 32 c.M := by
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    have : ((c.M : Int) % (2 ^ 32 : Nat)).toNat = c.M := by omega
    rw [this]; omega
  have hsv : (BitVec.ofNat 32 (BitVec.ofNat 64 (c.M - 1)).toNat).toInt = ((c.M - 1 : Nat) : Int) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toInt_ofNat']
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  rw [hax, hsv, hr0, show BitVec.ofInt 64 (Int64.toInt 88) = BitVec.ofNat 64 88 from rfl]
  have hab4 := hab3.store hF7 (window_length' hbl3 (by omega)) ((c.M - 1 : Nat) : Int)
  have hm4 := locals_store hm3 hbl3 (o := 88) (k := 4) (by omega) rfl ((c.M - 1 : Nat) : Int)
  generalize Mem.storeInt _ _ _ _ = dm4 at hab4 hm4 ⊢
  exact hK.out _ ⟨hs.rsp, hs.df, hs.rom, hab4, setW_len hbl3 (by omega) _, hm4, hs.rbp⟩
    rfl rfl rfl rfl rfl hrbx rfl rfl rfl

end Setup2

theorem toInt_ofNat32_sub (M d : Nat) (h0 : d ≤ M + 1) (h : M < 33554432) (hd : d < 3) :
    (BitVec.ofNat 32 M - BitVec.ofNat 32 d).toInt = (M : Int) - d := by
  rw [BitVec.toInt_sub, BitVec.toInt_ofNat', BitVec.toInt_ofNat']
  rw [Int.bmod_eq_of_le (n := (M : Int)) (by omega) (by omega),
    Int.bmod_eq_of_le (n := (d : Int)) (by omega) (by omega)]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

theorem low32_sw {x : BitVec 64} {y : BitVec 32} (h : x = BitVec.setWidth 64 y) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = y := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have := y.isLt
  omega

theorem low8_replaceLow (x : BitVec 64) (a : BitVec 8) :
    BitVec.setWidth 8 (x.replaceLow a) = a := by
  simp only [BitVec.replaceLow, BitVec.drop]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  change (decide (i < 64) && ((BitVec.extractLsb' 8 (64 - 8) x) ++ a).getLsbD i) = a[i]
  rw [BitVec.getLsbD_append]
  simp [hi]; intro; omega
theorem low8_or' (p q : BitVec 64) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 p ||| BitVec.setWidth 32 q)) =
      BitVec.setWidth 8 p ||| BitVec.setWidth 8 q := by
  ext i hi
  simp
theorem low8_or (x y : BitVec 64) (a b : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 ((BitVec.ofNat 64 ((x.replaceLow a).toNat >>> 0)).toNat >>> 0) |||
      BitVec.ofNat 32 ((BitVec.ofNat 64 ((y.replaceLow b).toNat >>> 0)).toNat >>> 0))) = a ||| b := by
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [low8_or', low8_replaceLow, low8_replaceLow]

section Setup3
attribute [local instance] chunk052_layout

set_option maxHeartbeats 2000000 in
/-- Indices 167–178 of the set-up. -/
theorem setup3 (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hrax : s.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 c.M - 2#32))
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (c.M - 1)) (hrcx : s.regs.rcx.toBitVec = 1#64)
    (hrdi : s.regs.rdi.toBitVec = 1#64) {Q : MachineState → Prop}
    (hK : ∀ s', St c (setW (setW (setW bs 80 (Int.toBytes 8 s.regs.r14.toBitVec.toInt)) 40
          (Int.toBytes 4 (c.M : Int))) 24 (Int.toBytes 8 ((c.M - 1 : Nat) : Int))) P Bk W s' →
      s'.regs.rdi.toBitVec = BitVec.ofNat 64 c.M → s'.regs.r14.toBitVec = 1#64 →
      s'.regs.rdx.toBitVec.setWidth 8 = (if c.M = 1 then 1#8 else 0#8) →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (c.M - 1) →
      s'.regs.rsi.toBitVec = BitVec.ofNat 64 (c.M - 1) →
      s'.regs.rbx = s.regs.rbx → s'.regs.r8 = s.regs.r8 → s'.regs.r15 = s.regs.r15 →
      s'.regs.r12 = s.regs.r12 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 179⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 167⟩ := by
  replace hK := Hide.mk hK
  have hn := hk.nlt
  have hM := hk.Mlt
  have hM0 := hk.M0
  have hr0 := hs.rsp
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have ha := low32_sw hrax
  have hv2 : (BitVec.ofNat 32 c.M - 2#32).toInt = (c.M : Int) - 2 :=
    toInt_ofNat32_sub c.M 2 (by omega) hM (by omega)
  have hge : (st.sf == st.of) = true := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [ha]
    have := cond_ge32 (BitVec.ofNat 32 c.M - 2#32) 4294967295#32
    rw [show (4294967295#32).toInt = -1 from rfl] at this
    rw [this, hv2]
    simp only [decide_eq_true_eq]; omega
  obtain ⟨xs, F1, hxl, hxv, hF1⟩ := argM_load hs.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr0]; show _ = c.t.regs.rsp.toBitVec - 168 + 184#64; bv_omega
  case h_len => exact hxl
  kstep 0
  tactic =>
  rename_i v
  have hv : v = BitVec.ofNat 32 c.M := by
    simp (config := { zetaDelta := true }) only [hge, ite_true]
    rw [hxv, BitVec.ofInt_natCast]
  clear_value v; subst hv
  obtain ⟨F2, hF2⟩ := locals_load hs.mem hs.bsLen (o := 80) (k := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hs.bsLen (by omega)
  kstep 0
  tactic =>
  paddr
  rw [hr0, show BitVec.ofInt 64 (Int64.toInt 80) = BitVec.ofNat 64 80 from rfl]
  have hab1 := hs.absent.store hF2 (window_length' hs.bsLen (by omega)) s.regs.r14.toBitVec.toInt
  have hm1 := locals_store hs.mem hs.bsLen (o := 80) (k := 8) (by omega) rfl s.regs.r14.toBitVec.toInt
  have hbl1 := setW_len hs.bsLen (o := 80) (k := 8) (by omega) s.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
  obtain ⟨xs2, F3, hxl2, hxv2, hF3⟩ := argM_load hm1
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF3 ?_
    paddr
    rw [hr0]; show _ = c.t.regs.rsp.toBitVec - 168 + 184#64; bv_omega
  case h_len => exact hxl2
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st2 hst2 => ?_
  simp only at hst2 ⊢
  have hz2 : st2.zf = decide (c.M = 1) := by
    rw [← hst2]
    simp only [hxv2, BitVec.ofInt_natCast]
    rw [cond_z32]
    by_cases h1 : c.M = 1
    · rw [h1]; rfl
    · simp only [h1, decide_false, decide_eq_false_iff_not]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun st3 hst3 => ?_
  simp only at hst3 ⊢
  have hl3 : (st3.sf != st3.of) = false := by
    rw [← hst3]
    simp (config := { zetaDelta := true }) only [ha]
    have := cond_l32 (BitVec.ofNat 32 c.M - 2#32) 4294967295#32
    rw [show (4294967295#32).toInt = -1 from rfl] at this
    rw [this, hv2]
    exact decide_eq_false (show ¬ ((c.M : Int) - 2 < -1) by omega)
  simp only [hz2]
  obtain ⟨F4, hF4⟩ := locals_load hm1 hbl1 (o := 40) (k := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF4 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hbl1 (by omega)
  kstep 0
  tactic =>
  paddr
  have hsv : (BitVec.ofNat 32 (BitVec.setWidth 64 (BitVec.ofNat 32 c.M)).toNat).toInt = (c.M : Int) := by
    have : (BitVec.setWidth 64 (BitVec.ofNat 32 c.M)).toNat = c.M := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    rw [this, BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)]
  rw [hsv, hr0, show BitVec.ofInt 64 (Int64.toInt 40) = BitVec.ofNat 64 40 from rfl]
  have hab2 := hab1.store hF4 (window_length' hbl1 (by omega)) (c.M : Int)
  have hm2 := locals_store hm1 hbl1 (o := 40) (k := 4) (by omega) rfl (c.M : Int)
  have hbl2 := setW_len hbl1 (o := 40) (k := 4) (by omega) (c.M : Int)
  generalize Mem.storeInt _ _ _ _ = dm2 at hab2 hm2 ⊢
  obtain ⟨F5, hF5⟩ := locals_load hm2 hbl2 (o := 24) (k := 8) (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hl3]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF5 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hbl2 (by omega)
  kstep 0
  tactic =>
  paddr
  have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rsi.toNat) = BitVec.ofNat 64 (c.M - 1) := by
    rw [Track4.IO.ofNat32_toNat, hrsi, sx_ofNat64 (by omega)]
  rw [hsx, hr0, show BitVec.ofInt 64 (Int64.toInt 24) = BitVec.ofNat 64 24 from rfl,
    toInt_ofNat64 (by omega)]
  have hab3 := hab2.store hF5 (window_length' hbl2 (by omega)) ((c.M - 1 : Nat) : Int)
  have hm3 := locals_store hm2 hbl2 (o := 24) (k := 8) (by omega) rfl ((c.M - 1 : Nat) : Int)
  generalize Mem.storeInt _ _ _ _ = dm3 at hab3 hm3 ⊢
  refine hK.out _ ⟨hs.rsp, hs.df, hs.rom, hab3, setW_len hbl2 (by omega) _, hm3, hs.rbp⟩
    ?_ hrcx ?_ rfl hrsi rfl rfl rfl rfl
  · show BitVec.setWidth 64 (BitVec.ofNat 32 c.M) = _
    apply BitVec.eq_of_toNat_eq; simp; omega
  · show BitVec.setWidth 8 (BitVec.setWidth 64 _) = _
    rw [low8_or]
    by_cases h1 : c.M = 1 <;> simp [h1]

end Setup3

theorem and_mask_even {m : Nat} (hm : m < 2 ^ 32) : m &&& 4294967294 = 2 * (m / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases i with _ | i
  · simp [Nat.testBit_zero]
  · rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      show 4294967294 / 2 = 2 ^ 31 - 1 from rfl, Nat.testBit_two_pow_sub_one,
      show 2 * (m / 2) / 2 = m / 2 by omega]
    by_cases hi : i < 31
    · simp [hi]
    · have : m / 2 < 2 ^ i :=
        Nat.lt_of_lt_of_le (show m / 2 < 2 ^ 31 by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow this]

theorem toInt_sub_ofNat32 (a b : Nat) (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt = (a : Int) - b := by
  rw [BitVec.toInt_sub, BitVec.toInt_ofNat', BitVec.toInt_ofNat']
  rw [Int.bmod_eq_of_le (n := (a : Int)) (by omega) (by omega),
    Int.bmod_eq_of_le (n := (b : Int)) (by omega) (by omega)]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

theorem ofNat32_sw64 (x : BitVec 32) : BitVec.ofNat 32 (BitVec.setWidth 64 x).toNat = x := by
  have := x.isLt
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem not_shl4 {q : Nat} (hq : 0 < q) (hq' : q < 2 ^ 30) :
    ~~~(BitVec.ofNat 64 (q - 1)) <<< 4 = -BitVec.ofNat 64 (16 * q) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_not, BitVec.toNat_neg, Nat.shiftLeft_eq]
  omega
theorem sw_sw (x : BitVec 64) (h : x.toNat < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

section Setup4
attribute [local instance] chunk052_layout

set_option maxHeartbeats 2000000 in
/-- Indices 179–190 of the set-up. -/
theorem setup4 (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Bk : Mem 64 → Prop)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (c.M - 1))
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (c.M - 1))
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 c.M) (hrbx : s.regs.rbx.toBitVec = c.ws)
    (hdl : s.regs.rdx.toBitVec.setWidth 8 = (if c.M = 1 then 1#8 else 0#8))
    {Q : MachineState → Prop}
    (hK : ∀ s', St c (setW (setW (setW bs 16 (Int.toBytes 1 (if c.M = 1 then 1 else 0))) 36
          (Int.toBytes 4 ((2 * (c.M / 2) : Nat) : Int))) 44
          (Int.toBytes 4 ((c.M : Int) - 1 - ((2 * (c.M / 2) : Nat) : Int)))) P Bk W s' →
      s'.regs.r13.toBitVec = c.ws + BitVec.ofNat 64 (8 * (c.M - 1)) - 8#64 →
      (2 ≤ c.M → s'.regs.r12.toBitVec = -BitVec.ofNat 64 (16 * (c.M / 2))) →
      s'.regs.rbx = s.regs.rbx → s'.regs.r8 = s.regs.r8 → s'.regs.r15 = s.regs.r15 →
      s'.regs.r14 = s.regs.r14 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 191⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 179⟩ := by
  replace hK := Hide.mk hK
  have hn := hk.nlt
  have hM := hk.Mlt
  have hM0 := hk.M0
  have hr0 := hs.rsp
  sym =>
  kstep 1
  tactic =>
  paddr
  have hr13 : s.regs.rbx.toBitVec + s.regs.rax.toBitVec * 8#64 + BitVec.ofInt 64 (Int64.toInt (-8)) =
      c.ws + BitVec.ofNat 64 (8 * (c.M - 1)) - 8#64 := by
    rw [hrbx, hrax, show BitVec.ofInt 64 (Int64.toInt (-8)) = -8#64 by simp, BitVec.ofNat_mul]
    rw [BitVec.mul_comm]; bv_omega
  rw [hr13]
  generalize c.ws + BitVec.ofNat 64 (8 * (c.M - 1)) - 8#64 = r13v at hK ⊢
  sym =>
  kstep 3
  tactic =>
  rename_i vdi _ cnt
  have hcnt : cnt = 1 := by simp (config := { zetaDelta := true })
  have hvdi : vdi = BitVec.ofNat 32 (2 * (c.M / 2)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
      BitVec.ofNat_toNat, hrdi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show c.M < 2 ^ 64 by omega)]
    simp only [Nat.mod_eq_of_lt (show c.M < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show 4294967294 < 2 ^ 32 by decide),
      Nat.mod_eq_of_lt (show 2 * (c.M / 2) < 2 ^ 32 by omega), and_mask_even (show c.M < 2 ^ 32 by omega)]
  clear_value cnt vdi; subst hcnt hvdi
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((1 : Nat) == 1) = true from rfl, show (1 : Nat) < 32 from by decide, ↓reduceIte]
  have hax : BitVec.setWidth 64 ((BitVec.ofNat 32 (BitVec.ofNat 64
      (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rdi.toNat)).toNat).toNat).ushiftRight 1) =
      BitVec.ofNat 64 (c.M / 2) := by
    rw [Track4.IO.ofNat32_toNat, hrdi]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  rw [hax]
  simp only [Kraken.Effects.All]
  obtain ⟨F1, hF1⟩ := locals_load hs.mem hs.bsLen (o := 16) (k := 1) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hs.bsLen (by omega)
  kstep 0
  tactic =>
  paddr
  have hsiv : BitVec.ofNat 32 ((BitVec.ofNat 64 (s.regs.rsi.toBitVec.toNat >>> 0)).toNat >>> 0) -
      BitVec.ofNat 32 ((BitVec.ofNat 64 ((BitVec.setWidth 64 (BitVec.ofNat 32 (2 * (c.M / 2)))).toNat >>> 0)).toNat >>> 0) =
      BitVec.ofNat 32 (c.M - 1) - BitVec.ofNat 32 (2 * (c.M / 2)) := by
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, BitVec.ofNat_toNat, hrsi]
    rw [show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (2 * (c.M / 2)))) =
      BitVec.ofNat 32 (2 * (c.M / 2)) by apply BitVec.eq_of_toNat_eq; simp <;> omega]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 (c.M - 1)) = BitVec.ofNat 32 (c.M - 1) by
      apply BitVec.eq_of_toNat_eq; simp]
  have hdlv : (BitVec.ofNat 8 s.regs.rdx.toNat).toInt = if c.M = 1 then 1 else 0 := by
    rw [show BitVec.ofNat 8 s.regs.rdx.toNat = BitVec.setWidth 8 s.regs.rdx.toBitVec from
      by rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat], hdl]
    by_cases h1 : c.M = 1 <;> simp [h1]
  rw [hsiv, hdlv, hr0, show BitVec.ofInt 64 (Int64.toInt 16) = BitVec.ofNat 64 16 from rfl]
  have hab1 := hs.absent.store hF1 (window_length' hs.bsLen (by omega)) (if c.M = 1 then 1 else 0)
  have hm1 := locals_store hs.mem hs.bsLen (o := 16) (k := 1) (by omega) rfl (if c.M = 1 then 1 else 0)
  have hbl1 := setW_len hs.bsLen (o := 16) (k := 1) (by omega) (if c.M = 1 then 1 else 0)
  generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
  obtain ⟨F2, hF2⟩ := locals_load hm1 hbl1 (o := 36) (k := 4) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hbl1 (by omega)
  kstep 0
  tactic =>
  paddr
  have hv36 : (BitVec.ofNat 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (2 * (c.M / 2)))).toNat).toInt =
      ((2 * (c.M / 2) : Nat) : Int) := by
    rw [ofNat32_sw64, BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)]
  rw [hv36, hr0, show BitVec.ofInt 64 (Int64.toInt 36) = BitVec.ofNat 64 36 from rfl]
  have hab2 := hab1.store hF2 (window_length' hbl1 (by omega)) ((2 * (c.M / 2) : Nat) : Int)
  have hm2 := locals_store hm1 hbl1 (o := 36) (k := 4) (by omega) rfl ((2 * (c.M / 2) : Nat) : Int)
  have hbl2 := setW_len hbl1 (o := 36) (k := 4) (by omega) ((2 * (c.M / 2) : Nat) : Int)
  generalize Mem.storeInt _ _ _ _ = dm2 at hab2 hm2 ⊢
  obtain ⟨F3, hF3⟩ := locals_load hm2 hbl2 (o := 44) (k := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF3 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hbl2 (by omega)
  kstep 0
  tactic =>
  paddr
  have hv44 : (BitVec.ofNat 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (c.M - 1) -
      BitVec.ofNat 32 (2 * (c.M / 2)))).toNat).toInt = (c.M : Int) - 1 - ((2 * (c.M / 2) : Nat) : Int) := by
    rw [ofNat32_sw64, toInt_sub_ofNat32 _ _ (by omega) (by omega)]; omega
  rw [hv44, hr0, show BitVec.ofInt 64 (Int64.toInt 44) = BitVec.ofNat 64 44 from rfl]
  have hab3 := hab2.store hF3 (window_length' hbl2 (by omega)) ((c.M : Int) - 1 - ((2 * (c.M / 2) : Nat) : Int))
  have hm3 := locals_store hm2 hbl2 (o := 44) (k := 4) (by omega) rfl
    ((c.M : Int) - 1 - ((2 * (c.M / 2) : Nat) : Int))
  generalize Mem.storeInt _ _ _ _ = dm3 at hab3 hm3 ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i vn cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  have hvn : 2 ≤ c.M → BitVec.ofNat 64 (BitVec.ofNat 64 vn.toNat).toNat <<< 4 =
      -BitVec.ofNat 64 (16 * (c.M / 2)) := by
    intro h2
    simp (config := { zetaDelta := true }) only [Prune.ofNat_toNat_bv, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [sub1_ofNat64 (by omega), sw_sw _ (by rw [BitVec.toNat_ofNat]; omega), not_shl4 (by omega) (by omega)]
  clear_value cnt; subst hcnt
  generalize BitVec.ofNat 64 (BitVec.ofNat 64 vn.toNat).toNat = vn' at hvn ⊢
  simp only [show ((4 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((4 : Nat) == 1) = false from rfl, show (4 : Nat) < 64 from by decide,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  sym =>
  kstep 1
  tactic =>
  exact hK.out _ ⟨hs.rsp, hs.df, hs.rom, hab3, setW_len hbl2 (by omega) _, hm3, hs.rbp⟩ rfl
    (fun h => hvn h) rfl rfl rfl rfl

end Setup4

/-! ## The joined-cell loops -/

/-- The locals during the joined-cell loops (`k` nontrivial cells). -/
structure Loc (c : K) (k : Nat) (bs : List UInt8) : Prop where
  len : bs.length = 120
  w8 : window bs 8 8 = Int.toBytes 8 (c.M : Int)
  w16 : window bs 16 1 = Int.toBytes 1 (if c.M = 1 then 1 else 0)
  w24 : window bs 24 8 = Int.toBytes 8 ((c.M - 1 : Nat) : Int)
  w36 : window bs 36 4 = Int.toBytes 4 ((2 * (c.M / 2) : Nat) : Int)
  w40 : window bs 40 4 = Int.toBytes 4 (c.M : Int)
  w44 : window bs 44 4 = Int.toBytes 4 ((c.M : Int) - 1 - ((2 * (c.M / 2) : Nat) : Int))
  w48 : window bs 48 8 = Int.toBytes 8 c.wp.toInt
  w64 : window bs 64 8 = Int.toBytes 8 (k : Int)
  w72 : window bs 72 8 = Int.toBytes 8 (c.ws + BitVec.ofNat 64 (8 * c.M)).toInt
  w80 : window bs 80 8 = Int.toBytes 8 c.ptnA.toInt
  w88 : window bs 88 4 = Int.toBytes 4 ((c.M - 1 : Nat) : Int)
  w92 : window bs 92 4 = Int.toBytes 4 (c.level : Int)
  w96 : window bs 96 8 = Int.toBytes 8 c.ws.toInt
  w104 : window bs 104 8 = Int.toBytes 8 ((8 * c.M : Nat) : Int)

theorem Loc.set56 {c : K} {k : Nat} {bs : List UInt8} (h : Loc c k bs) (v : Int) :
    Loc c k (setW bs 56 (Int.toBytes 8 v)) := by
  have hl := h.len
  exact ⟨setW_len hl (by omega) v,
    by rw [win_ne hl (by omega) _ (by omega), h.w8], by rw [win_ne hl (by omega) _ (by omega), h.w16],
    by rw [win_ne hl (by omega) _ (by omega), h.w24], by rw [win_ne hl (by omega) _ (by omega), h.w36],
    by rw [win_ne hl (by omega) _ (by omega), h.w40], by rw [win_ne hl (by omega) _ (by omega), h.w44],
    by rw [win_ne hl (by omega) _ (by omega), h.w48], by rw [win_ne hl (by omega) _ (by omega), h.w64],
    by rw [win_ne hl (by omega) _ (by omega), h.w72], by rw [win_ne hl (by omega) _ (by omega), h.w80],
    by rw [win_ne hl (by omega) _ (by omega), h.w88], by rw [win_ne hl (by omega) _ (by omega), h.w92],
    by rw [win_ne hl (by omega) _ (by omega), h.w96], by rw [win_ne hl (by omega) _ (by omega), h.w104]⟩

/-- The registers at `L409460`, the head of row `v2`. -/
structure RowR (c : K) (v2 : Nat) (s : MachineData) : Prop where
  rbx : s.regs.rbx.toBitVec = c.ws
  r15 : s.regs.r15.toBitVec = c.labA
  r8 : s.regs.r8.toBitVec = c.bk
  r14 : s.regs.r14.toBitVec = BitVec.ofNat 64 v2
  r13 : s.regs.r13.toBitVec = c.ws + BitVec.ofNat 64 (8 * (c.M - 1)) - 8#64
  r12 : 2 ≤ c.M → s.regs.r12.toBitVec = -BitVec.ofNat 64 (16 * (c.M / 2))

theorem nc64' (a b : BitVec 64) :
    (!((a - b).unsigned != a.unsigned - b.unsigned)) = decide (b.toNat ≤ a.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : b.toNat ≤ a.toNat
  · have h1 : (a - b).unsigned = a.unsigned - b.unsigned := by
      simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    simp [h1, h]
  · have h1 : (a - b).unsigned ≠ a.unsigned - b.unsigned := by
      simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    simp [h1, h]

theorem ws_toNat (c : K) (hk : KOk c) : c.ws.toNat = (c.b .workset).toNat := by
  have h := hk.bS
  show (BitVec.ofInt 64 (c.b .workset)).toNat = _
  rw [BitVec.toNat_ofInt]; omega

section BlockH
attribute [local instance] chunk052_layout

set_option maxHeartbeats 2000000 in
/-- `L409460` to the `memset(workset, 0, 8m)` of row `v2` (index 198). -/
theorem blockH (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hl : Loc c k bs) (v2 : Nat) (hr : RowR c v2 s) {Q : MachineState → Prop}
    (hcall : ∀ s', AtCall c (setW bs 56 (Int.toBytes 8 c.bk.toInt)) P Bk W
        (chunk052.toExecutable.addrOf 199) c.ws (8 * c.M) s' →
      s'.regs.rbx = s.regs.rbx → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 199 + -31613⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 191⟩ := by
  replace hcall := Hide.mk hcall
  have hn := hk.nlt
  have hM := hk.Mlt
  have hr0 := hs.rsp
  have hbS := hk.bS
  have hcS := hk.capS
  have hwsn := ws_toNat c hk
  have hM0 := hk.M0
  have hS0 : 0 ≤ c.b .worksetSz := by simp only [K.capS] at hcS; omega
  have hb2 : c.b .workset + 8 * c.b .worksetSz ≤ 2 ^ 47 := by
    have := hbS.2; rwa [K.capS, Int.toNat_of_nonneg hS0] at this
  obtain ⟨F1, hF1⟩ := win_load hs.mem hs.bsLen (o := 72) (k := 8) (by omega) hl.w72
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hcnd : (!st.cf) = false := by
    rw [← hst]
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, BitVec.ofNat_toNat, hr.rbx,
      ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
    rw [nc64']
    apply decide_eq_false
    show ¬ (c.ws + BitVec.ofNat 64 (8 * c.M)).toNat ≤ c.ws.toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hwsn]
    omega
  sym => kstep 1; tactic =>
  simp only [hcnd, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  obtain ⟨F2, hF2⟩ := win_load hs.mem hs.bsLen (o := 104) (k := 8) (by omega) hl.w104
  obtain ⟨F3, hF3⟩ := win_load hs.mem hs.bsLen (o := 96) (k := 8) (by omega) hl.w96
  obtain ⟨F4, hF4⟩ := locals_load hs.mem hs.bsLen (o := 56) (k := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF3 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF4 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact window_length' hs.bsLen (by omega)
  kstep 0
  tactic =>
  paddr
  rw [hr0, show BitVec.ofInt 64 (Int64.toInt 56) = BitVec.ofNat 64 56 from rfl, hr.r8]
  have hab2 := hs.absent.store hF4 (window_length' hs.bsLen (by omega)) c.bk.toInt
  have hm2 := locals_store hs.mem hs.bsLen (o := 56) (k := 8) (by omega) rfl c.bk.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hab2 hm2 ⊢
  rw [tframe_eq8] at hm2
  obtain ⟨b8, hb8, hm8⟩ := Owned.elim hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hm8 (by simp (config := { zetaDelta := true }) only [hr0] <;> bv_omega)
  case h_len => exact hb8
  kstep 0
  tactic =>
  rename_i rsp'
  have hrsp : rsp' = c.r - 176 := by
    simp (config := { zetaDelta := true }) only [Prune.ofNat_toNat_u64, hr0]
    show _ = c.t.regs.rsp.toBitVec - 176; bv_omega
  clear_value rsp'; subst hrsp
  paddr
  refine hcall.out _ ⟨rfl, hs.df, hs.rom, hab2.store hm8 hb8 _, setW_len hs.bsLen (by omega) _,
    Mem.storeInt_sep _ 8 b8 _ _ ⟨hm8, hb8⟩ _, hs.rbp, ?_, by simp, ?_⟩ rfl rfl rfl rfl rfl
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 c.ws.toInt)) = c.ws
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  · show (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ((8 * c.M : Nat) : Int)))).toNat = 8 * c.M
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.toNat_ofInt]; omega

end BlockH

/-- The registers of the `ADDELEMENT` loop of row `v2`. -/
structure AddR (c : K) (v2 : Nat) (s : MachineData) : Prop where
  row : RowR c v2 s
  rcx : s.regs.rcx.toBitVec = c.ptnA
  r9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level

theorem RowR.mono {c : K} {v2 : Nat} {s s' : MachineData} (h : RowR c v2 s)
    (e1 : s'.regs.rbx = s.regs.rbx) (e2 : s'.regs.r15 = s.regs.r15) (e3 : s'.regs.r8 = s.regs.r8)
    (e4 : s'.regs.r14 = s.regs.r14) (e5 : s'.regs.r13 = s.regs.r13) (e6 : s'.regs.r12 = s.regs.r12) :
    RowR c v2 s' :=
  ⟨by rw [e1]; exact h.rbx, by rw [e2]; exact h.r15, by rw [e3]; exact h.r8, by rw [e4]; exact h.r14,
    by rw [e5]; exact h.r13, fun h2 => by rw [e6]; exact h.r12 h2⟩

section BlockI
attribute [local instance] chunk052_layout

set_option maxHeartbeats 2000000 in
/-- Index 199 (after `memset`) to `L409498`: reload `bucket`, `workperm`, `ptn`, `level`, and
`workperm[v2]`. -/
theorem blockI (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hl : Loc c k bs) (hw56 : window bs 56 8 = Int.toBytes 8 c.bk.toInt) (v2 lo : Nat)
    (hv2 : v2 < c.n) (hlo : lo < c.n) (hP : P v2 = (lo : Int))
    (hrbx : s.regs.rbx.toBitVec = c.ws) (hr15 : s.regs.r15.toBitVec = c.labA)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 v2)
    (hr13 : s.regs.r13.toBitVec = c.ws + BitVec.ofNat 64 (8 * (c.M - 1)) - 8#64)
    (hr12 : 2 ≤ c.M → s.regs.r12.toBitVec = -BitVec.ofNat 64 (16 * (c.M / 2)))
    {Q : MachineState → Prop}
    (hK : ∀ s', St c bs P Bk W s' → AddR c v2 s' → s'.regs.rsi.toBitVec = BitVec.ofNat 64 lo →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 206⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 199⟩ := by
  replace hK := Hide.mk hK
  have hn := hk.nlt
  have hr0 := hs.rsp
  obtain ⟨F1, hF1⟩ := win_load hs.mem hs.bsLen (o := 56) (k := 8) (by omega) hw56
  obtain ⟨F2, hF2⟩ := win_load hs.mem hs.bsLen (o := 48) (k := 8) (by omega) hl.w48
  obtain ⟨F3, hF3⟩ := win_load hs.mem hs.bsLen (o := 80) (k := 8) (by omega) hl.w80
  obtain ⟨F4, hF4⟩ := win_load hs.mem hs.bsLen (o := 92) (k := 4) (by omega) hl.w92
  obtain ⟨F5, hF5⟩ := (frame_cells (inner_wp c Bk W) hs.mem (i := v2) (by omega)).1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF3 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF4 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF5 ?_
    paddr
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, hr14]
    rw [idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, hP, ofInt_ofBytes_toBytes 32 4 rfl]
  rw [BitVec.ofInt_natCast, signExtend_ofNat32' (by omega)]
  refine hK.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
    ⟨⟨hrbx, hr15, rfl, hr14, hr13, hr12⟩, rfl, ?_⟩ rfl
  show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (c.level : Int))) = _
  rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp

end BlockI

theorem upd_words_addW (ws : Nat → BitVec 64) (x : Nat) :
    upd (words ws) (x / 64) (ws (x / 64) ||| bitAt (x % 64)).toInt = words (addW ws x) := by
  rw [upd_words]
  congr 1; funext w
  by_cases hw : w = x / 64
  · subst hw; simp [Track4.addW]
  · simp [Track4.addW, hw]

theorem bit_addr' {j : Nat} (hj : j < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4250528) = cellAddr 8 naugraphBit j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4250528 = 4250528 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4250528 : Int) = 4250528#64 from rfl]
  bv_omega

theorem lab32 {y : Nat} (hy : y < 2 ^ 30) :
    BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64
      (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (y : Int))))).toNat).toNat)).toNat).toNat =
      BitVec.ofNat 32 y := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem lab32s {y : Nat} (hy : y < 2 ^ 30) :
    BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32
      (Int.ofBytes (Int.toBytes 4 (y : Int))))).toNat).toNat = BitVec.ofNat 32 y := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem and63 {y : Nat} (hy : y < 2 ^ 32) : BitVec.ofNat 32 y &&& 63#32 = BitVec.ofNat 32 (y % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (show y % 64 < 2 ^ 32 by omega),
    show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

section BitStep
attribute [local instance] chunk052_layout
use_load_rom

set_option maxHeartbeats 1000000 in
/-- Index 212, `mov bit(,%rdx,8),%rdx`: naugraph.c's `bit[b]`, from `.rodata`. -/
theorem bit_step (c : K) (hk : KOk c) (s : MachineData) (b : Nat) (hb : b < 64)
    (hrom : s.rom = c.t.rom) (habs : Absent naugraphBit 512 s.dmem)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 b) {Q : MachineState → Prop}
    (hK : Eventually (step1 chunk052.toExecutable) Q
      ⟨{ s with regs := { s.regs with rdx := ⟨bitAt b⟩ } }, chunk052.toExecutable.addrOf 213⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 212⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrdx, BitVec.setWidth_eq]
    rw [bit_addr' hb]
    exact loadInt_none (by decide) (habs (8 * b) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrdx, BitVec.setWidth_eq]
    rw [bit_addr' hb, hrom]
    exact hk.bit b hb
  kstep 0
  tactic =>
  simp only [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hK

end BitStep

section Addel
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
/-- One `ADDELEMENT(workset, lab[j])` of the loop at `L409498`. -/
theorem addel_step (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (Wv : Nat → BitVec 64) (s : MachineData)
    (hs : St c bs P Bk (words Wv) s) (v2 j : Nat) (hj : j < c.n) (hr : AddR c v2 s)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 j) {Q : MachineState → Prop}
    (hloop : ∀ s', St c bs P Bk (words (addW Wv c.labv[j]!)) s' → AddR c v2 s' →
      c.level < c.ptnv[j]! → s'.regs.rsi.toBitVec = BitVec.ofNat 64 (j + 1) →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 206⟩)
    (hexit : ∀ s', St c bs P Bk (words (addW Wv c.labv[j]!)) s' → AddR c v2 s' →
      c.ptnv[j]! ≤ c.level →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 217⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 206⟩ := by
  replace hloop := Hide.mk hloop
  replace hexit := Hide.mk hexit
  have hn := hk.nlt
  have hx := hk.part.labSmall j hj
  have hnM := hk.nM
  generalize hxd : c.labv[j]! = x at hx hloop hexit
  obtain ⟨F1, hF1⟩ := lab_load hs.mem hj
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hrsi, hr.row.r15]
    rw [idx4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 4
  tactic =>
  rename_i vsi _ vdx _ cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  have hl32 := lab32 (y := x) (by omega)
  have hvdx : vdx = BitVec.ofNat 32 (x % 64) := by
    simp (config := { zetaDelta := true }) only [arrInt, hxd, Nat.shiftRight_zero]
    rw [lab32s (by omega), and63 (by omega)]
  have hvsi : vsi = BitVec.ofNat 64 (j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hrsi]
    rw [one_add_ofNat64]
  clear_value cnt vdx vsi; subst hcnt hvdx hvsi
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((6 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [arrInt, hxd, hl32]
  have hsar : BitVec.setWidth 64 ((BitVec.ofNat 32 x).sshiftRight 6) = BitVec.ofNat 64 (x / 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.sshiftRight_eq_of_msb_false (by
      rw [BitVec.msb_eq_decide]; simp; omega)]
    simp; omega
  rw [hsar]
  refine bit_step c hk _ (x % 64) (Nat.mod_lt _ (by decide)) ?_ ?_ ?_ ?_
  · exact hs.rom
  · exact hs.absent
  · exact sw64_ofNat32 (by omega)
  dsimp only
  have hxM : x / 64 < c.M := by omega
  obtain ⟨⟨F2, hF2⟩, hst⟩ := frame_cells (inner_ws c P Bk) hs.mem hxM
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr.row.rbx]
    rw [sx_ofNat64 (by omega), cellAddr, show 8 * (x / 64) = x / 64 * 8 by omega, BitVec.ofNat_mul]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr.row.rbx]
    rw [sx_ofNat64 (by omega), cellAddr, show 8 * (x / 64) = x / 64 * 8 by omega, BitVec.ofNat_mul]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  rename_i a _
  have ha : a = BitVec.ofNat 64 (x / 64) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv]
  clear_value a; subst ha
  have haddr : s.regs.rbx.toBitVec + BitVec.ofInt 64 ((BitVec.signExtend 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 (x / 64)))).toInt * ((8 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0) =
      cellAddr 8 c.ws (x / 64) := by
    rw [sx_ofNat64 (by omega), hr.row.rbx, Prune.ofInt_toInt_mul, Prune.ofInt_disp_zero, BitVec.add_zero,
      cellAddr, show 8 * (x / 64) = x / 64 * 8 by omega, BitVec.ofNat_mul]; rfl
  simp only [haddr, words, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  have hab1 := hs.absent.store hF2 (Int.toBytes_length _ _) (Wv (x / 64) ||| bitAt (x % 64)).toInt
  have hm1 := hst (Wv (x / 64) ||| bitAt (x % 64)).toInt
  have hwx : words Wv (x / 64) = (Wv (x / 64)).toInt := rfl
  rw [upd_words_addW] at hm1
  generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
  obtain ⟨Fp, hp⟩ := ptn_load hm1 hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    paddr
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr.rcx]
    rw [idx_m4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst2 => ?_
  simp only at hst2 ⊢
  have hpj := hk.part.ptnSmall j hj
  have hcnd : (st.sf != st.of) = decide (c.level < c.ptnv[j]!) := by
    rw [← hst2]
    simp only
    rw [cond_l32]
    simp only [Track4.IO.ofNat32_toNat, hr.r9, ofInt_ofBytes_toBytes 32 4 rfl, arrInt,
      toInt_ofInt32_nat hpj, toInt_ofNat32 hk.lev, Int.ofNat_lt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : c.level < c.ptnv[j]!
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hloop.out _ ⟨hs.rsp, hs.df, hs.rom, hab1, hs.bsLen, hm1, hs.rbp⟩
      ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.rcx, hr.r9⟩ hlt rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hexit.out _ ⟨hs.rsp, hs.df, hs.rom, hab1, hs.bsLen, hm1, hs.rbp⟩
      ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.rcx, hr.r9⟩ (by omega)

end Addel

/-- The set of `lab[lo..j-1]`, `ADDELEMENT`ed so far. -/
def preW (n : Nat) (lab : Array Nat) (lo j : Nat) : VSet n :=
  (List.range (j - lo)).foldl (fun w o => w.insert lab[lo + o]!) VSet.empty

theorem preW_succ (n : Nat) (lab : Array Nat) {lo j : Nat} (h : lo ≤ j) :
    preW n lab lo (j + 1) = (preW n lab lo j).insert lab[j]! := by
  unfold preW
  rw [show j + 1 - lo = (j - lo) + 1 by omega, List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show lo + (j - lo) = j by omega]

theorem preW_end (n : Nat) (lab : Array Nat) (lo e : Nat) :
    preW n lab lo (e + 1) = Hex.GraphIso.Nauty.worksetOf n lab lo e := rfl

section AddLoop
attribute [local instance] chunk052_layout

/-- The `ADDELEMENT` loop: `workset` becomes the cell `[lo, e]` of `lab`. -/
theorem addel_loop (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (v2 lo : Nat) (hlo : lo < c.n) {Q : MachineState → Prop}
    (hexit : ∀ s' (Wv : Nat → BitVec 64),
      SetRep Wv c.M (Hex.GraphIso.Nauty.worksetOf c.n c.labv lo (Hex.GraphIso.Nauty.cellEnd c.ptnv c.level lo)) →
      St c bs P Bk (words Wv) s' → AddR c v2 s' →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 217⟩) :
    ∀ d j (Wv : Nat → BitVec 64) s, Hex.GraphIso.Nauty.cellEnd c.ptnv c.level lo + 1 - j = d →
      lo ≤ j → j ≤ Hex.GraphIso.Nauty.cellEnd c.ptnv c.level lo →
      SetRep Wv c.M (preW c.n c.labv lo j) → St c bs P Bk (words Wv) s → AddR c v2 s →
      s.regs.rsi.toBitVec = BitVec.ofNat 64 j →
      Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 206⟩ := by
  have sp := NautyVerified.Spec.cellEnd_spec hk.part.ptnSize hlo hk.part.ptnLast
  generalize Hex.GraphIso.Nauty.cellEnd c.ptnv c.level lo = e at sp hexit
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro j Wv s hd hj1 hj2 hW hs hr hrsi
  have hjn : j < c.n := by omega
  have hxn := hk.part.labSmall j hjn
  have hW' : SetRep (addW Wv c.labv[j]!) c.M (preW c.n c.labv lo (j + 1)) := by
    rw [preW_succ _ _ hj1]; exact setRep_addW hW hxn
  refine addel_step c hk bs P Bk Wv s hs v2 j hjn hr hrsi ?_ ?_
  · intro s' hs' hr' hlt hrsi'
    have hje : j < e := by
      rcases Nat.lt_or_ge j e with h | h
      · exact h
      · have : j = e := by omega
        subst this; omega
    exact ih (e + 1 - (j + 1)) (by omega) (j + 1) _ s' rfl (by omega) (by omega) hW' hs' hr' hrsi'
  · intro s' hs' hr' hle
    have hje : j = e := by
      rcases Nat.lt_or_ge j e with h | h
      · have := sp.2.2.2 j hj1 h; omega
      · omega
    subst hje
    rw [preW_end] at hW'
    exact hexit s' _ hW' hs' hr'

end AddLoop

/-- The registers of the `v1` loop at `L4094d0`. -/
structure V1R (c : K) (v2 v1 : Nat) (s : MachineData) : Prop where
  row : RowR c v2 s
  r9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (c.M - 1)
  r10 : s.regs.r10.toBitVec = c.wp
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 v1

section V1
attribute [local instance] chunk052_layout

set_option maxHeartbeats 2000000 in
/-- Indices 217–220: into the `v1` loop. -/
theorem v1pre (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hl : Loc c k bs) (v2 : Nat) (hr : RowR c v2 s) {Q : MachineState → Prop}
    (hK : ∀ s', St c bs P Bk W s' → V1R c v2 0 s' →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 221⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 217⟩ := by
  replace hK := Hide.mk hK
  have hM := hk.Mlt
  have hr0 := hs.rsp
  obtain ⟨F1, hF1⟩ := win_load hs.mem hs.bsLen (o := 88) (k := 4) (by omega) hl.w88
  obtain ⟨F2, hF2⟩ := win_load hs.mem hs.bsLen (o := 48) (k := 8) (by omega) hl.w48
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  refine hK.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
    ⟨hr.mono rfl rfl rfl rfl rfl rfl, ?_, ?_, ?_⟩
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 ((c.M - 1 : Nat) : Int))))) = _
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 c.wp.toInt)) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  · rfl

end V1

section V1Head
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
/-- `L4094d0`: row `u = lab[workperm[v1]]` of the graph; to the `m = 1` path or the SSE loop. -/
theorem v1head (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hl : Loc c k bs) (v2 v1 a : Nat) (hr : V1R c v2 v1 s) (hv1 : v1 < c.n) (ha : a < c.n)
    (hP : P v1 = (a : Int)) {Q : MachineState → Prop}
    (hone : ∀ s', St c bs P Bk W s' → V1R c v2 v1 s' → c.M = 1 →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (8 * (c.labv[a]! * c.M)) →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 343⟩)
    (hsse : ∀ s', St c bs P Bk W s' → V1R c v2 v1 s' → 2 ≤ c.M →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (8 * (c.labv[a]! * c.M)) →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 (c.labv[a]! * c.M) →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 230⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 221⟩ := by
  replace hone := Hide.mk hone
  replace hsse := Hide.mk hsse
  have hn := hk.nlt
  have hM := hk.Mlt
  have hM0 := hk.M0
  have hr0 := hs.rsp
  have hu := hk.part.labSmall a ha
  generalize hud : c.labv[a]! = u at hu hone hsse
  obtain ⟨F1, hF1⟩ := (frame_cells (inner_wp c Bk W) hs.mem (i := v1) hv1).1
  obtain ⟨F2, hF2⟩ := lab_load hs.mem ha
  obtain ⟨F3, hF3⟩ := win_load hs.mem hs.bsLen (o := 8) (k := 8) (by omega) hl.w8
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr.r10, hr.r11]
    rw [idx4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hP, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  rw [signExtend_ofNat32' (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    simp only [hr.row.r15]
    rw [idx4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [arrInt, hud, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  rw [signExtend_ofNat32' (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF3 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _ _ _ _
  simp only [Prune.ofNat_toNat_bv, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  rw [← BitVec.ofNat_mul]
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have h9 : BitVec.ofNat 32 s.regs.r9.toNat = BitVec.ofNat 32 (c.M - 1) := by
    rw [Track4.IO.ofNat32_toNat, hr.r9]
  have hsf : st.sf = false := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
      BitVec.and_self, BitVec.ofNat_toNat, hr.r9]
    rw [BitVec.msb_eq_decide]; simp; omega
  sym => kstep 1; tactic =>
  simp only [hsf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  have hrax : 0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 (u * c.M)).toNat).toInt *
      ((8 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (8 * (u * c.M)) := by
    rw [Prune.ofNat_toNat_bv, Prune.ofInt_toInt_mul, Prune.ofInt_disp_zero, BitVec.add_zero,
      BitVec.zero_add, Prune.mul_scale8, show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul,
      Nat.mul_comm]
  rw [hrax]
  obtain ⟨F4, hF4⟩ := win_load hs.mem hs.bsLen (o := 16) (k := 1) (by omega) hl.w16
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF4 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st2 hst2 => ?_
  simp only at hst2 ⊢
  have hz : st2.zf = !decide (c.M = 1) := by
    rw [← hst2]
    simp only [ofInt_ofBytes_toBytes 8 1 rfl, BitVec.sub_zero]
    by_cases h1 : c.M = 1
    · simp only [h1, ↓reduceIte]; decide
    · simp only [h1, ↓reduceIte]; decide
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases h1 : c.M = 1
  · simp only [h1, decide_true, Bool.not_true, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hone.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩ h1 (by rw [h1])
  · simp only [h1, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All]
    exact hsse.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩ (by omega) rfl rfl

end V1Head

theorem low128_replaceLow (z : BitVec 512) (X : BitVec 128) :
    (BitVec.replaceLow z X).extractLsb' 0 128 = X := by
  simp only [BitVec.replaceLow, BitVec.drop]
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth]
  change (decide (0 + i < 512) && ((BitVec.extractLsb' 128 (512 - 128) z) ++ X).getLsbD (0 + i)) = X[i]
  rw [BitVec.getLsbD_append]
  simp [hi]; intro; omega

theorem ofNat128_replaceLow (z : BitVec 512) (X : BitVec 128) :
    BitVec.ofNat 128 (BitVec.replaceLow z X).toNat = X := by
  rw [BitVec.ofNat_toNat]
  simp only [BitVec.replaceLow, BitVec.drop]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  change (decide (i < 512) && ((BitVec.extractLsb' 128 (512 - 128) z) ++ X).getLsbD i) = X[i]
  rw [BitVec.getLsbD_append]
  simp [hi]; intro; omega

section SsePre
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
/-- Indices 230–235: the SSE loop's set-up for `m ≥ 2`. -/
theorem sse_pre (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hl : Loc c k bs) (v2 v1 u : Nat) (hr : V1R c v2 v1 s) (hu : u < c.n) (hM2 : 2 ≤ c.M)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (u * c.M)) {Q : MachineState → Prop}
    (hK : ∀ s', St c bs P Bk W s' → V1R c v2 v1 s' → s'.regs.rax = s.regs.rax →
      s'.regs.rcx.toBitVec = cellAddr 8 c.g (u * c.M + c.M - 2) → s'.regs.rdx.toBitVec = 0#64 →
      s'.zmms.zmm3.extractLsb' 0 128 = 0#128 → s'.zmms.zmm2.extractLsb' 0 128 = 0#128 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 236⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 230⟩ := by
  replace hK := Hide.mk hK
  have hn := hk.nlt
  have hM := hk.Mlt
  have hr0 := hs.rsp
  obtain ⟨F5, hF5⟩ := win_load hs.mem hs.bsLen (o := 24) (k := 8) (by omega) hl.w24
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF5 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, hrdx]
  rw [← BitVec.ofNat_add]
  sym =>
  kstep 1
  tactic =>
  simp only [BitVec.xor_self]
  sym =>
  kstep 1
  tactic =>
  paddr
  have hrc : s.regs.rbp.toBitVec + BitVec.ofNat 64 (c.M - 1 + u * c.M) * 8#64 +
      BitVec.ofInt 64 (Int64.toInt (-8)) = cellAddr 8 c.g (u * c.M + c.M - 2) := by
    rw [hs.rbp, show BitVec.ofInt 64 (Int64.toInt (-8)) = -8#64 by simp, cellAddr]
    rw [show c.M - 1 + u * c.M = (u * c.M + c.M - 2) + 1 by omega, BitVec.ofNat_add, BitVec.add_mul,
      show BitVec.ofNat 64 (8 * (u * c.M + c.M - 2)) = BitVec.ofNat 64 (u * c.M + c.M - 2) * 8#64 by
        rw [show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]]
    bv_omega
  rw [hrc]
  sym =>
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  refine hK.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
    ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩ rfl rfl rfl ?_ ?_
  · dsimp only; exact low128_replaceLow _ _
  · dsimp only
    have h1 := ofNat128_replaceLow s.zmms.zmm3 0#128
    have h2 := low128_replaceLow s.zmms.zmm2 0#128
    exact (congrArg (fun X => BitVec.extractLsb' 0 128 (BitVec.replaceLow s.zmms.zmm2 X)) h1).trans h2

end SsePre

/-- `Track4.Fn.KStep` and `Track4.Fn.Shortprune` both register 16-byte `kspec` lemmas, which
makes `kstep` reject `movdqu`; drop `KStep`'s until the end of the current section. -/
syntax (name := usePruneAvx) "use_prune_avx" : command

open Lean Elab Command in
@[command_elab usePruneAvx] def elabUsePruneAvx : CommandElab := fun _ =>
  modifyEnv fun env => kspecExtension.modifyState env fun s =>
    (s.erase ``Track4.Fn.loadAvx_sep).erase ``Track4.Fn.storeAvx_sep

/-! ## SIMD helpers -/

theorem foldl_lanes8 (f : Nat → BitVec 8) (k : Nat) (hk : k < 128) : ∀ (N : Nat) (a : BitVec 128),
    ((List.range N).foldl (fun acc i => acc ||| ((f i).setWidth 128 <<< (8 * i))) a).getLsbD k =
      (a.getLsbD k || (decide (k < 8 * N) && (f (k / 8)).getLsbD (k % 8)))
  | 0, a => by simp
  | N + 1, a => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      foldl_lanes8 f k hk N a]
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h1 : k < 8 * N
    · have : ¬ k < 8 * N - 8 * N := by omega
      simp only [h1, decide_true, Bool.true_and, show k < 8 * (N + 1) by omega]
      cases (f (k / 8)).getLsbD (k % 8) <;> simp
    · by_cases h2 : k < 8 * (N + 1)
      · have e1 : k / 8 = N := by omega
        have e2 : k - 8 * N = k % 8 := by omega
        simp [h1, h2, e1, e2, hk, show k % 8 < 128 by omega]
      · have : (f N).getLsbD (k - 8 * N) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [h1, h2, this]

theorem getLsbD_ofLanes8 (f : Nat → BitVec 8) {k : Nat} (hk : k < 128) :
    (BitVec.ofLanes 128 8 f).getLsbD k = (f (k / 8)).getLsbD (k % 8) := by
  rw [BitVec.ofLanes, foldl_lanes8 f k hk]
  simp [show k < 8 * (128 / 8) by omega]

/-- `palignr x, x, 8` swaps the two words. -/
theorem align8 (hi lo : BitVec 64) :
    BitVec.alignBytes (hi ++ lo) (hi ++ lo) 8#8 = lo ++ hi := by
  ext k hk
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.alignBytes, getLsbD_ofLanes8 _ hk]
  simp only [BitVec.lane, BitVec.toNat_ofNat]
  by_cases h : k < 64
  · have : k / 8 % 16 + 8 < 16 := by omega
    simp only [this, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have e : 8 * (16 * (k / 8 / 16) + (k / 8 % 16 + 8 % 2 ^ 8)) + k % 8 = k + 64 := by omega
    rw [e]; simp [h, show k % 8 < 8 by omega]
  · have : ¬ (k / 8 % 16 + 8 < 16) := by omega
    have h2 : k / 8 % 16 + 8 < 32 := by omega
    simp only [this, h2, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have e : 8 * (16 * (k / 8 / 16) + (k / 8 % 16 + 8 % 2 ^ 8) - 16) + k % 8 = k - 64 := by omega
    rw [e]; simp [h, show k % 8 < 8 by omega, show k - 64 < 64 by omega]

theorem toBytes8_ofInt (v : Int) : Int.toBytes 8 v = Int.toBytes 8 (BitVec.ofInt 64 v).toInt := by
  rw [← Int.toBytes_emod 8 v, ← Int.toBytes_emod 8 (BitVec.ofInt 64 v).toInt]
  congr 1
  simp only [Int.take, BitVec.toInt_ofInt]
  rw [Int.bmod_def]
  split <;> omega

theorem ofBytes_pairI (a b : Int) :
    BitVec.ofInt 128 (Int.ofBytes (Int.toBytes 8 a ++ Int.toBytes 8 b)) =
      BitVec.ofInt 64 b ++ BitVec.ofInt 64 a := by
  rw [toBytes8_ofInt a, toBytes8_ofInt b, Track4.Fn.Prune.ofBytes_pair]

/-- `f a ||| … ||| f (a + d - 1)`. -/
def orFrom (f : Nat → BitVec 64) (a : Nat) : Nat → BitVec 64
  | 0 => 0
  | d + 1 => f a ||| orFrom f (a + 1) d

theorem orFrom_two (f : Nat → BitVec 64) (a d : Nat) :
    orFrom f a (d + 2) = f a ||| f (a + 1) ||| orFrom f (a + 2) d := by
  simp only [orFrom, BitVec.or_assoc]

theorem orFrom_eq_zero (f : Nat → BitVec 64) : ∀ (d a : Nat),
    orFrom f a d = 0 ↔ ∀ i, a ≤ i → i < a + d → f i = 0
  | 0, a => by simp [orFrom]; intro i h1 h2; omega
  | d + 1, a => by
    have hor : ∀ x y : BitVec 64, x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
      intro x y
      constructor
      · intro h
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_or] at h1
        have h2 := Nat.or_eq_zero_iff.mp h1
        exact ⟨BitVec.eq_of_toNat_eq (by simpa using h2.1), BitVec.eq_of_toNat_eq (by simpa using h2.2)⟩
      · rintro ⟨rfl, rfl⟩; rfl
    rw [orFrom, hor, orFrom_eq_zero f d (a + 1)]
    constructor
    · rintro ⟨h0, h1⟩ i hi1 hi2
      by_cases h : i = a
      · subst h; exact h0
      · exact h1 i (by omega) (by omega)
    · intro h; exact ⟨h a (by omega) (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

theorem hilo_or (x y : BitVec 128) :
    (x ||| y).extractLsb' 64 64 ||| (x ||| y).extractLsb' 0 64 =
      (x.extractLsb' 64 64 ||| x.extractLsb' 0 64) ||| (y.extractLsb' 64 64 ||| y.extractLsb' 0 64) := by
  ext i hi; simp
  cases x.getLsbD (64 + i) <;> cases x.getLsbD i <;> cases y.getLsbD (64 + i) <;> cases y.getLsbD i <;> rfl

theorem hilo_app (x y : BitVec 64) : (x ++ y).extractLsb' 64 64 = x ∧ (x ++ y).extractLsb' 0 64 = y := by
  constructor
  · ext i hi; simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_append]; simp [show ¬ 64 + i < 64 by omega, hi]
  · ext i hi; simp only [BitVec.getElem_extractLsb']; rw [BitVec.getLsbD_append]; simp [hi]

/-- The two words of the low 128 bits of an `xmm` register, or-ed. -/
theorem low128_rl (z : ZmmValue) (X : BitVec 128) :
    (BitVec.replaceLow (w := 512) z X).extractLsb' 0 128 = X := low128_replaceLow z X
theorem ofNat128_rl (z : ZmmValue) (X : BitVec 128) :
    BitVec.ofNat 128 (BitVec.replaceLow (w := 512) z X).toNat = X := ofNat128_replaceLow z X

theorem ofNat128_toNat (z : BitVec 512) : BitVec.ofNat 128 z.toNat = z.extractLsb' 0 128 := by
  rw [BitVec.ofNat_toNat]
  ext i hi
  simp
theorem ofNat128_toNat' (z : ZmmValue) : BitVec.ofNat 128 (BitVec.toNat (w := 512) z) = z.extractLsb' 0 128 :=
  ofNat128_toNat z

def hilo (z : BitVec 512) : BitVec 64 :=
  (z.extractLsb' 0 128).extractLsb' 64 64 ||| (z.extractLsb' 0 128).extractLsb' 0 64

/-- Row `u`'s words met with `workset`'s: `ws ∧ ¬ g` and `ws ∧ g`. -/
def f3 (c : K) (W : Nat → Int) (u i : Nat) : BitVec 64 := ~~~(c.gw (u * c.M + i)) &&& BitVec.ofInt 64 (W i)
def f2 (c : K) (W : Nat → Int) (u i : Nat) : BitVec 64 := c.gw (u * c.M + i) &&& BitVec.ofInt 64 (W i)

theorem g_pair {c : K} {bs : List UInt8} {P : Nat → Int} {Bk : Mem 64 → Prop} {W : Nat → Int}
    {m : Mem 64} (h : m =⋆ TFrame c.r bs c.vs c.ra (c.Inner P Bk W)) {i : Nat} (hi : i + 2 ≤ c.M * c.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words c.gw i) ++ Int.toBytes 8 (words c.gw (i + 1))).At
      (cellAddr 8 c.g i)) ⋆ F := by
  have e : c.Inner P Bk W = CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆ (ArrCap 4 c.wp P c.n c.capP ⋆
      (Bk ⋆ (ArrCap 8 c.ws W c.M c.capS ⋆ (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆
      (CellsAt 4 c.ptnA (arrInt c.ptnv) c.n ⋆ c.Z))))) := by unfold K.Inner; ac_rfl
  rw [e, TFrame.pull rfl, Prune.CellsAt.pair c.g _ hi, sep_assoc] at h
  exact ⟨_, h⟩

theorem ws_pair {c : K} {bs : List UInt8} {P : Nat → Int} {Bk : Mem 64 → Prop} {W : Nat → Int}
    {m : Mem 64} (h : m =⋆ TFrame c.r bs c.vs c.ra (c.Inner P Bk W)) {i : Nat} (hi : i + 2 ≤ c.M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (W i) ++ Int.toBytes 8 (W (i + 1))).At (cellAddr 8 c.ws i)) ⋆ F := by
  rw [inner_ws c P Bk W, TFrame.pull rfl, Prune.CellsAt.pair c.ws _ hi, sep_assoc] at h
  exact ⟨_, h⟩

theorem cell_sub (a : BitVec 64) {j t : Nat} (h : 2 * t ≤ j) (hj : 8 * j < 2 ^ 64) :
    cellAddr 8 a j + -BitVec.ofNat 64 (16 * t) = cellAddr 8 a (j - 2 * t) := by
  simp only [cellAddr]
  rw [BitVec.add_assoc]
  congr 1
  rw [← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem r13_cell (a : BitVec 64) {M : Nat} (h : 2 ≤ M) (hM : M < 2 ^ 50) :
    a + BitVec.ofNat 64 (8 * (M - 1)) - 8#64 = cellAddr 8 a (M - 2) := by
  simp only [cellAddr]
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine congrArg (a + ·) ?_
  rw [← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega


theorem not_app (x y : BitVec 64) : ~~~(x ++ y) = ~~~x ++ ~~~y := by
  ext i hi
  simp only [BitVec.getElem_not, BitVec.getElem_append]
  split <;> simp

theorem hilo_acc (z : ZmmValue) (x y : BitVec 64) :
    hilo (BitVec.replaceLow (w := 512) z (z.extractLsb' 0 128 ||| (x ++ y))) = hilo z ||| (x ||| y) := by
  unfold hilo
  rw [low128_rl, hilo_or, (hilo_app x y).1, (hilo_app x y).2]

theorem orFrom_step (f : Nat → BitVec 64) {M t : Nat} (h : 2 * t + 2 ≤ M) :
    orFrom f (M - 2 * t) (2 * t) ||| (f (M - 2 - 2 * t) ||| f (M - 2 - 2 * t + 1)) =
      orFrom f (M - 2 * (t + 1)) (2 * (t + 1)) := by
  rw [show 2 * (t + 1) = 2 * t + 2 by omega, orFrom_two, show M - (2 * t + 2) = M - 2 - 2 * t by omega,
    show M - 2 - 2 * t + 2 = M - 2 * t by omega, BitVec.or_comm]

section SseLoop
attribute [local instance] chunk052_layout

use_prune_avx

set_option maxHeartbeats 4000000 in
/-- Indices 236–248: the SSE loop, at words `m - 2 t - 2`, `m - 2 t - 1`. -/
theorem sse_loop (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (hl : Loc c k bs) (v2 v1 u : Nat) (hu : u < c.n)
    (hM2 : 2 ≤ c.M) (rax0 : UInt64) {Q : MachineState → Prop}
    (hK : ∀ s', St c bs P Bk W s' → V1R c v2 v1 s' → s'.regs.rax = rax0 →
      hilo s'.zmms.zmm3 = orFrom (f3 c W u) (c.M - 2 * (c.M / 2)) (2 * (c.M / 2)) →
      hilo s'.zmms.zmm2 = orFrom (f2 c W u) (c.M - 2 * (c.M / 2)) (2 * (c.M / 2)) →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 249⟩) :
    ∀ (d t : Nat) (s : MachineData), c.M / 2 - t = d → t < c.M / 2 →
      St c bs P Bk W s → V1R c v2 v1 s → s.regs.rax = rax0 →
      s.regs.rcx.toBitVec = cellAddr 8 c.g (u * c.M + c.M - 2) →
      s.regs.rdx.toBitVec = -BitVec.ofNat 64 (16 * t) →
      hilo s.zmms.zmm3 = orFrom (f3 c W u) (c.M - 2 * t) (2 * t) →
      hilo s.zmms.zmm2 = orFrom (f2 c W u) (c.M - 2 * t) (2 * t) →
      Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 236⟩ := by
  replace hK := Hide.mk hK
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro t s hd ht hs hr hrax hrcx hrdx h3 h2
  have hn := hk.nlt
  have hM := hk.Mlt
  have hun : u * c.M + c.M ≤ c.M * c.n := by
    rw [Nat.mul_comm c.M c.n]; have := Nat.mul_le_mul_right c.M (show u + 1 ≤ c.n by omega)
    rw [Nat.succ_mul] at this; omega
  have hnM : c.M * c.n < 2 ^ 55 := by
    have := Nat.mul_le_mul_right c.n (show c.M ≤ 33554432 by omega)
    have := Nat.mul_le_mul_left 33554432 (show c.n ≤ 1073741824 by omega)
    omega
  obtain ⟨F1, hF1⟩ := g_pair hs.mem (i := u * c.M + (c.M - 2 - 2 * t)) (by omega)
  obtain ⟨F2, hF2⟩ := ws_pair hs.mem (i := c.M - 2 - 2 * t) (by omega)
  have hj8 : 8 * (u * c.M + c.M - 2) < 2 ^ 64 := by omega
  have ha1 : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec = cellAddr 8 c.g (u * c.M + (c.M - 2 - 2 * t)) := by
    rw [hrcx, hrdx, cell_sub _ (by omega) hj8, show u * c.M + c.M - 2 - 2 * t = u * c.M + (c.M - 2 - 2 * t) by omega]
  have ha2 : s.regs.r13.toBitVec + s.regs.rdx.toBitVec = cellAddr 8 c.ws (c.M - 2 - 2 * t) := by
    rw [hr.row.r13, hrdx, r13_cell _ hM2 (by omega), cell_sub _ (by omega) (by omega)]
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    exact ha1.symm
  case h_len => exact (by simp [Int.toBytes_length])
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    exact ha2.symm
  case h_len => exact (by simp [Int.toBytes_length])
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofBytes_pairI, show ∀ i, words c.gw i = (c.gw i).toInt from fun _ => rfl, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  tactic =>
  rename_i vd _
  have hvd : vd = -BitVec.ofNat 64 (16 * (t + 1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hrdx]
    rw [Nat.mul_succ]
    bv_omega
  clear_value vd; subst hvd
  sym =>
  kstep 7
  tactic =>
  simp only [ofNat128_rl, low128_rl, ofNat128_replaceLow, low128_replaceLow, align8]
  have e3 := hilo_acc s.zmms.zmm3 (f3 c W u (c.M - 2 - 2 * t)) (f3 c W u (c.M - 2 - 2 * t + 1))
  have e2 := hilo_acc s.zmms.zmm2 (f2 c W u (c.M - 2 - 2 * t)) (f2 c W u (c.M - 2 - 2 * t + 1))
  rw [h3, orFrom_step _ (by omega)] at e3
  rw [h2, orFrom_step _ (by omega)] at e2
  simp only [f3, f2] at e3 e2
  sym => kstep 1; tactic =>
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hcnd : st.zf = decide (t + 1 = c.M / 2) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [cond_z64, Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr.row.r12 hM2]
    rw [decide_eq_decide, BitVec.neg_inj]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  sym => kstep 1; tactic =>
  simp only [hcnd, ofNat128_toNat, ofNat128_toNat', not_app, Prune.and_pair]
  by_cases hlast : t + 1 = c.M / 2
  · simp only [hlast, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hlast] at e3 e2
    sym => kstep 0; tactic =>
    exact hK.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩ hrax e3 e2
  · simp only [hlast, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ih (c.M / 2 - (t + 1)) (by omega) (t + 1) _ rfl (by omega)
      ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩ hrax hrcx rfl e3 e2

end SseLoop

theorem mapLanes128 (f : BitVec 128 → BitVec 128) (a : BitVec 128) : BitVec.mapLanes 128 f a = f a := by
  simp [BitVec.mapLanes, BitVec.ofLanes, BitVec.lane]

theorem hilo_shr (A : BitVec 128) :
    ((A >>> 64) ||| A).extractLsb' 0 64 = A.extractLsb' 64 64 ||| A.extractLsb' 0 64 := by
  ext i hi
  simp

theorem fold_val (z : BitVec 512) :
    BitVec.ofNat 64 ((BitVec.ofNat 128 z.toNat ||| BitVec.ofNat 128 z.toNat >>> 64).toNat) = hilo z := by
  rw [ofNat128_toNat, BitVec.ofNat_toNat]
  unfold hilo
  ext i hi
  simp [show 64 + i < 128 by omega, show i < 128 by omega]
  rw [Bool.or_comm]

section Fold
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
/-- Indices 249–260: the SSE loop's two accumulators folded into `rsi` and `rdi`; for odd `m`,
on to the last word. -/
theorem fold_blk (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hl : Loc c k bs) (v2 v1 u : Nat) (hr : V1R c v2 v1 s) {Q : MachineState → Prop}
    (h3 : hilo s.zmms.zmm3 = orFrom (f3 c W u) (c.M - 2 * (c.M / 2)) (2 * (c.M / 2)))
    (h2 : hilo s.zmms.zmm2 = orFrom (f2 c W u) (c.M - 2 * (c.M / 2)) (2 * (c.M / 2)))
    (heven : ∀ s', St c bs P Bk W s' → V1R c v2 v1 s' → c.M % 2 = 0 →
      s'.regs.rsi.toBitVec = orFrom (f2 c W u) 0 c.M → s'.regs.rdi.toBitVec = orFrom (f3 c W u) 0 c.M →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 271⟩)
    (hodd : ∀ s', St c bs P Bk W s' → V1R c v2 v1 s' → c.M % 2 = 1 → s'.regs.rax = s.regs.rax →
      s'.regs.rsi.toBitVec = orFrom (f2 c W u) 1 (c.M - 1) →
      s'.regs.rdi.toBitVec = orFrom (f3 c W u) 1 (c.M - 1) → s'.regs.rdx.toBitVec = 0#64 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 261⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 249⟩ := by
  replace heven := Hide.mk heven
  replace hodd := Hide.mk hodd
  have hM := hk.Mlt
  have hr0 := hs.rsp
  obtain ⟨F1, hF1⟩ := win_load hs.mem hs.bsLen (o := 40) (k := 4) (by omega) hl.w40
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 7
  tactic =>
  simp only [ofNat128_rl, low128_rl, ofNat128_replaceLow, low128_replaceLow, mapLanes128]
  rename_i c3 c2
  have hc3 : c3 = 8 := by simp (config := { zetaDelta := true })
  have hc2 : c2 = 8 := by simp (config := { zetaDelta := true })
  clear_value c3 c2; subst hc3 hc2
  simp only [show (8 < 16) = True from propext ⟨fun _ => trivial, fun _ => by omega⟩, ite_true]
  have e3 := (fold_val s.zmms.zmm3).trans h3
  have e2 := (fold_val s.zmms.zmm2).trans h2
  obtain ⟨F2, hF2⟩ := win_load hs.mem hs.bsLen (o := 36) (k := 4) (by omega) hl.w36
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hcnd : st.zf = decide (c.M % 2 = 0) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [cond_z32]
    rw [ofInt_ofBytes_toBytes 32 4 rfl, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast,
      BitVec.ofInt_natCast, decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp
      omega
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hev : c.M % 2 = 0
  · simp only [hev, decide_true, ↓reduceIte]
    rw [show c.M - 2 * (c.M / 2) = 0 by omega, show 2 * (c.M / 2) = c.M by omega] at e3 e2
    sym => kstep 0; tactic =>
    exact heven.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩ hev e2 e3
  · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show c.M - 2 * (c.M / 2) = 1 by omega, show 2 * (c.M / 2) = c.M - 1 by omega] at e3 e2
    obtain ⟨F3, hF3⟩ := win_load hs.mem hs.bsLen (o := 44) (k := 4) (by omega) hl.w44
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' hF3 ?_
      paddr
      rw [hr0]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym => kstep 0; tactic =>
    refine hodd.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩ (by omega) rfl e2 e3 ?_
    show BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 ((c.M : Int) - 1 - ((2 * (c.M / 2) : Nat) : Int))))) = _
    rw [ofInt_ofBytes_toBytes 32 4 rfl, show (c.M : Int) - 1 - ((2 * (c.M / 2) : Nat) : Int) = 0 by omega]
    rfl

end Fold

section Scalar
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
/-- `L409578`: the scalar word `0` of row `u`. -/
theorem scalar_blk (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (v2 v1 u : Nat) (hr : V1R c v2 v1 s) (hu : u < c.n) (X Y : BitVec 64)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (8 * (u * c.M)))
    (hrdx : s.regs.rdx.toBitVec = 0#64) (hrsi : s.regs.rsi.toBitVec = X)
    (hrdi : s.regs.rdi.toBitVec = Y) {Q : MachineState → Prop}
    (hK : ∀ s', St c bs P Bk W s' → V1R c v2 v1 s' →
      s'.regs.rsi.toBitVec = X ||| f2 c W u 0 → s'.regs.rdi.toBitVec = Y ||| f3 c W u 0 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 271⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 261⟩ := by
  replace hK := Hide.mk hK
  have hn := hk.nlt
  have hM := hk.Mlt
  have hM0 := hk.M0
  have hun : u * c.M < c.M * c.n := by
    rw [Nat.mul_comm c.M c.n]; exact Nat.mul_lt_mul_of_pos_right hu hM0
  have hnM : c.M * c.n < 2 ^ 55 := by
    have := Nat.mul_le_mul_right c.n (show c.M ≤ 33554432 by omega)
    have := Nat.mul_le_mul_left 33554432 (show c.n ≤ 1073741824 by omega)
    omega
  obtain ⟨F1, hF1⟩ := (frame_cells (inner_ws c P Bk) hs.mem (i := 0) hM0).1
  obtain ⟨F2, hF2⟩ := g_load hs.mem hun
  sym =>
  kstep 2
  tactic =>
  paddr
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hrdx, hr.row.rbx]
    simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hrdx, hrax, hs.rbp]
    simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 6
  tactic =>
  refine hK.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
    ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩ ?_ ?_
  · simp (config := { zetaDelta := true }) only [hrsi, ofInt_ofBytes_toBytes 64 8 rfl, f2, words,
      BitVec.ofInt_toInt, Nat.add_zero]
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv]
  · simp (config := { zetaDelta := true }) only [hrdi, ofInt_ofBytes_toBytes 64 8 rfl, f3, words,
      BitVec.ofInt_toInt, Nat.add_zero]
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv]

end Scalar

theorem orFrom_zero_succ (f : Nat → BitVec 64) {M : Nat} (h : 0 < M) :
    orFrom f 1 (M - 1) ||| f 0 = orFrom f 0 M := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [orFrom, Nat.add_sub_cancel, BitVec.or_comm, Nat.zero_add]

section M1
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
/-- `L409670`: for `m = 1`, the scalar word alone. -/
theorem m1_blk (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (v2 v1 u : Nat) (hr : V1R c v2 v1 s) (hu : u < c.n) (hM1 : c.M = 1)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (8 * (u * c.M))) {Q : MachineState → Prop}
    (hK : ∀ s', St c bs P Bk W s' → V1R c v2 v1 s' →
      s'.regs.rsi.toBitVec = orFrom (f2 c W u) 0 c.M → s'.regs.rdi.toBitVec = orFrom (f3 c W u) 0 c.M →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 271⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 343⟩ := by
  replace hK := Hide.mk hK
  sym =>
  kstep 5
  tactic =>
  refine scalar_blk c hk k bs P Bk W _ ?_ v2 v1 u ?_ hu 0#64 0#64 ?_ ?_ ?_ ?_ ?_
  · exact ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
  · exact ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩
  · exact hrax
  · show BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.r9.toNat) = _
    have h9 := hr.r9
    rw [hM1] at h9
    rw [show BitVec.ofNat 32 s.regs.r9.toNat = s.regs.r9.toBitVec.setWidth 32 from rfl, h9]
    rfl
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true })
  · intro s' hs' hr' h1 h2
    refine hK.out s' hs' hr' ?_ ?_
    · rw [h1, ← orFrom_zero_succ _ hk.M0, hM1]; simp [orFrom]
    · rw [h2, ← orFrom_zero_succ _ hk.M0, hM1]; simp [orFrom]

end M1

section Row
attribute [local instance] chunk052_layout

/-- Indices 221–270: row `u = lab[workperm[v1]]` met with `workset`, or-ed into `rsi`, `rdi`. -/
theorem row_blk (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hl : Loc c k bs) (v2 v1 a : Nat) (hr : V1R c v2 v1 s) (hv1 : v1 < c.n) (ha : a < c.n)
    (hP : P v1 = (a : Int)) {Q : MachineState → Prop}
    (hK : ∀ s', St c bs P Bk W s' → V1R c v2 v1 s' →
      s'.regs.rsi.toBitVec = orFrom (f2 c W c.labv[a]!) 0 c.M →
      s'.regs.rdi.toBitVec = orFrom (f3 c W c.labv[a]!) 0 c.M →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 271⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 221⟩ := by
  have hu := hk.part.labSmall a ha
  refine v1head c hk k bs P Bk W s hs hl v2 v1 a hr hv1 ha hP ?_ ?_
  · intro s1 hs1 hr1 hM1 hrax1
    exact m1_blk c hk k bs P Bk W s1 hs1 v2 v1 _ hr1 hu hM1 hrax1 hK
  · intro s1 hs1 hr1 hM2 hrax1 hrdx1
    refine sse_pre c hk k bs P Bk W s1 hs1 hl v2 v1 _ hr1 hu hM2 hrdx1 ?_
    intro s2 hs2 hr2 hrax2 hrcx2 hrdx2 hz3 hz2
    refine sse_loop c hk k bs P Bk W hl v2 v1 _ hu hM2 s2.regs.rax ?_ (c.M / 2 - 0) 0 s2 rfl
      (by omega) hs2 hr2 rfl hrcx2 (by rw [hrdx2]; rfl) (by unfold hilo; rw [hz3]; rfl)
      (by unfold hilo; rw [hz2]; rfl)
    intro s3 hs3 hr3 hrax3 h3 h2
    refine fold_blk c hk k bs P Bk W s3 hs3 hl v2 v1 _ hr3 h3 h2 ?_ ?_
    · intro s4 hs4 hr4 _ h1 h2
      exact hK s4 hs4 hr4 h1 h2
    · intro s4 hs4 hr4 _ hrax4 h1 h2 hrdx4
      refine scalar_blk c hk k bs P Bk W s4 hs4 v2 v1 _ hr4 hu _ _ ?_ hrdx4 h1 h2 ?_
      · rw [hrax4, hrax3, hrax2, hrax1]
      · intro s5 hs5 hr5 h1' h2'
        exact hK s5 hs5 hr5 (by rw [h1', orFrom_zero_succ _ hk.M0])
          (by rw [h2', orFrom_zero_succ _ hk.M0])

end Row

/-! ## The joined-cell counts -/

/-- The bucket block with the counts `B` in its first `kk` cells. -/
def Bkt (c : K) (B : Array Nat) (kk : Nat) : Mem 64 → Prop := ArrCap 4 c.bk (arrInt B) kk c.capB

theorem inner_bk (c : K) (P : Nat → Int) (W : Nat → Int) (kk : Nat) :
    ∀ Q, c.Inner P (ArrCap 4 c.bk Q kk c.capB) W =
    CellsAt 4 c.bk Q kk ⋆ (Owned (4 * (c.capB - kk)) (cellAddr 4 c.bk kk) ⋆
      (ArrCap 4 c.wp P c.n c.capP ⋆ (ArrCap 8 c.ws W c.M c.capS ⋆
      (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆ (CellsAt 4 c.labA (arrInt c.labv) c.n ⋆
      (CellsAt 4 c.ptnA (arrInt c.ptnv) c.n ⋆ c.Z)))))) :=
  fun Q => by unfold K.Inner ArrCap; ac_rfl

theorem upd_arrInt (B : Array Nat) {i : Nat} (hi : i < B.size) (v : Nat) :
    upd (arrInt B) i (v : Int) = arrInt (B.set! i v) := by
  funext j
  simp only [upd, arrInt, NautyVerified.Spec.Bestcell.get_set]
  by_cases h : j = i
  · subst h; simp [hi]
  · rw [if_neg h, if_neg (fun h' => h h'.1.symm)]

theorem ofInt32_succ {b : Nat} (hb : b + 1 < 2 ^ 31) :
    (BitVec.ofInt 32 (b : Int) + 1#32).toInt = ((b + 1 : Nat) : Int) := by
  rw [show BitVec.ofInt 32 (b : Int) + 1#32 = BitVec.ofNat 32 (b + 1) by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_add]]
  rw [toInt_ofNat32 hb]

/-- `rowStep`'s update. -/
def bump (B : Array Nat) (v1 v2 : Nat) : Array Nat := (B.set! v1 (B[v1]! + 1)).set! v2 (B[v2]! + 1)

section Inc
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
/-- Indices 271–277: both counts up when `workset` meets row `u` and is not inside it. -/
theorem inc_blk (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (B : Array Nat) (kk : Nat)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P (Bkt c B kk) W s) (hB : B.size = kk)
    (v2 v1 : Nat) (hr : V1R c v2 v1 s) (hv1 : v1 < v2) (hv2 : v2 < kk) (hkn : kk ≤ c.n)
    (hb1 : B[v1]! + 1 < 2 ^ 31) (hb2 : B[v2]! + 1 < 2 ^ 31) (X Y : BitVec 64)
    (hrsi : s.regs.rsi.toBitVec = X) (hrdi : s.regs.rdi.toBitVec = Y) {Q : MachineState → Prop}
    (hK : ∀ s', St c bs P (Bkt c (if X ≠ 0 ∧ Y ≠ 0 then bump B v1 v2 else B) kk) W s' →
      V1R c v2 v1 s' →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 278⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 271⟩ := by
  replace hK := Hide.mk hK
  have hn := hk.nlt
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hc1 : st.zf = decide (X = 0) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
      BitVec.and_self, hrsi]
    by_cases h : X = 0#64 <;> simp [BitVec.zero, h]
  sym => kstep 1; tactic =>
  simp only [hc1]
  by_cases hX : X = 0
  · simp only [hX, decide_true, ↓reduceIte]
    have hK' := hK.out
    rw [if_neg (fun h => h.1 hX)] at hK'
    sym => kstep 0; tactic =>
    exact hK' _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩
  · simp only [hX, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    kstep 1
    tactic =>
    refine gen_status _ _ fun st2 hst2 => ?_
    simp only at hst2 ⊢
    have hc2 : st2.zf = decide (Y = 0) := by
      rw [← hst2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
        BitVec.and_self, hrdi]
      by_cases h : Y = 0#64 <;> simp [BitVec.zero, h]
    sym => kstep 1; tactic =>
    simp only [hc2]
    by_cases hY : Y = 0
    · simp only [hY, decide_true, ↓reduceIte]
      have hK' := hK.out
      rw [if_neg (fun h => h.2 hY)] at hK'
      sym => kstep 0; tactic =>
      exact hK' _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
        ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩
    · simp only [hY, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hK' := hK.out
      rw [if_pos ⟨hX, hY⟩] at hK'
      have hm : s.dmem =⋆ TFrame c.r bs c.vs c.ra (c.Inner P (ArrCap 4 c.bk (arrInt B) kk c.capB) W) :=
        hs.mem
      obtain ⟨⟨F1, hF1⟩, hst1⟩ := frame_cells (inner_bk c P W kk) hm (i := v1) (by omega)
      sym =>
      kstep 0
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' hF1 ?_
        paddr
        simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr.row.r8, hr.r11]
        rw [idx4]
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      sym =>
      kstep 0
      case h_mem => tactic =>
        refine sep_at_eq' hF1 ?_
        paddr
        simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr.row.r8, hr.r11]
        rw [idx4]
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      have ha1 : s.regs.r8.toBitVec + BitVec.ofInt 64 (s.regs.r11.toBitVec.toInt * ((4 : Nat) : Int)) +
          BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 4 c.bk v1 := by
        rw [Prune.ofInt_toInt_mul, Prune.ofInt_disp_zero, BitVec.add_zero, hr.row.r8, hr.r11, idx4]
      have hv1' : (1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt B v1)))).toInt =
          ((B[v1]! + 1 : Nat) : Int) := by
        rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.add_comm, ofInt32_succ hb1]
      simp only [ha1, hv1']
      have hab1 := hs.absent.store hF1 (Int.toBytes_length _ _) ((B[v1]! + 1 : Nat) : Int)
      have hm1 := hst1 ((B[v1]! + 1 : Nat) : Int)
      rw [upd_arrInt B (by omega)] at hm1
      generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
      generalize hB1 : B.set! v1 (B[v1]! + 1) = B1 at hm1
      have hB1s : B1.size = kk := by rw [← hB1, Array.size_set!, hB]
      have hB1v : B1[v2]! = B[v2]! := by
        rw [← hB1, NautyVerified.Spec.Bestcell.get_set, if_neg (fun h => by omega)]
      obtain ⟨⟨F2, hF2⟩, hst2⟩ := frame_cells (inner_bk c P W kk) hm1 (i := v2) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' hF2 ?_
        paddr
        simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr.row.r8, hr.row.r14]
        rw [idx4]
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      sym =>
      kstep 0
      case h_mem => tactic =>
        refine sep_at_eq' hF2 ?_
        paddr
        simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr.row.r8, hr.row.r14]
        rw [idx4]
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      have ha2 : s.regs.r8.toBitVec + BitVec.ofInt 64 (s.regs.r14.toBitVec.toInt * ((4 : Nat) : Int)) +
          BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 4 c.bk v2 := by
        rw [Prune.ofInt_toInt_mul, Prune.ofInt_disp_zero, BitVec.add_zero, hr.row.r8, hr.row.r14, idx4]
      have hv2' : (1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt B1 v2)))).toInt =
          ((B[v2]! + 1 : Nat) : Int) := by
        rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.add_comm, hB1v, ofInt32_succ hb2]
      simp only [ha2, hv2']
      have hab2 := hab1.store hF2 (Int.toBytes_length _ _) ((B[v2]! + 1 : Nat) : Int)
      have hm2 := hst2 ((B[v2]! + 1 : Nat) : Int)
      rw [upd_arrInt B1 (by omega), ← hB1] at hm2
      generalize Mem.storeInt _ _ _ _ = dm2 at hab2 hm2 ⊢
      sym => kstep 1; tactic =>
      exact hK' _ ⟨hs.rsp, hs.df, hs.rom, hab2, hs.bsLen, hm2, hs.rbp⟩
        ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, hr.r11⟩

end Inc

section Tail
attribute [local instance] chunk052_layout

theorem ofNat64_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; rw [h]

set_option maxHeartbeats 4000000 in
/-- Indices 278–284: the next `v1`, the next row `v2`, or the counts are done. -/
theorem tail_blk (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int)
    (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hl : Loc c k bs) (v2 v1 : Nat) (hr : V1R c v2 v1 s) (hv : v1 < v2) (hv2 : v2 < k)
    (hkn : k ≤ c.n) {Q : MachineState → Prop}
    (hnext : ∀ s', St c bs P Bk W s' → V1R c v2 (v1 + 1) s' → v1 + 1 < v2 →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 221⟩)
    (hrow : ∀ s', St c bs P Bk W s' → RowR c (v2 + 1) s' → v1 + 1 = v2 → v2 + 1 < k →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 191⟩)
    (hdone : ∀ s', St c bs P Bk W s' → s'.regs.r8.toBitVec = c.bk → v1 + 1 = v2 → v2 + 1 = k →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 285⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 278⟩ := by
  replace hnext := Hide.mk hnext
  replace hrow := Hide.mk hrow
  replace hdone := Hide.mk hdone
  have hn := hk.nlt
  have hr0 := hs.rsp
  sym =>
  kstep 2
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 64 (v1 + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr.r11]
    rw [BitVec.ofNat_add, BitVec.add_comm]
  clear_value va; subst hva
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hc1 : st.zf = decide (v1 + 1 = v2) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [cond_z64, Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
      hr.row.r14]
    rw [decide_eq_decide, ofNat64_ne (by omega) (by omega)]
  sym => kstep 1; tactic =>
  simp only [hc1]
  by_cases h1 : v1 + 1 = v2
  · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F1, hF1⟩ := win_load hs.mem hs.bsLen (o := 64) (k := 8) (by omega) hl.w64
    sym =>
    kstep 0
    kstep 1
    tactic =>
    paddr
    rw [show BitVec.ofNat 64 v2 + BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 (v2 + 1) by
      rw [BitVec.ofNat_add]; rfl]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' hF1 ?_
      paddr
      rw [hr0]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    refine gen_status _ _ fun st2 hst2 => ?_
    simp only at hst2 ⊢
    have hc2 : st2.zf = decide (v2 + 1 = k) := by
      rw [← hst2]
      simp (config := { zetaDelta := true }) only [cond_z64, ofInt_ofBytes_toBytes 64 8 rfl,
        BitVec.ofInt_natCast]
      rw [decide_eq_decide]
      constructor
      · intro h; have := congrArg BitVec.toNat h; simp at this; omega
      · intro h; rw [← h]; simp; rw [Nat.mod_eq_of_lt (by omega)]
    sym => kstep 1; tactic =>
    simp only [hc2]
    by_cases h2 : v2 + 1 = k
    · simp only [h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact hdone.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩ hr.row.r8 h1 h2
    · simp only [h2, decide_false, Bool.not_false, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact hrow.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
        ⟨hr.row.rbx, hr.row.r15, hr.row.r8, rfl, hr.row.r13, hr.row.r12⟩ h1 (by omega)
  · simp only [h1, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hnext.out _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
      ⟨hr.row.mono rfl rfl rfl rfl rfl rfl, hr.r9, hr.r10, rfl⟩ (by omega)

end Tail

section Argmax
attribute [local instance] chunk052_layout
open Hex.GraphIso.Nauty (argmaxLoop)

theorem range'_cons {i n : Nat} (h : i < n) : List.range' i (n - i) = i :: List.range' (i + 1) (n - (i + 1)) := by
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ]

set_option maxHeartbeats 4000000 in
/-- `L4095d8`: the first largest count among `1, …, kk - 1`. -/
theorem amax_loop (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (B : Array Nat) (kk : Nat)
    (W : Nat → Int) (hB : B.size = kk) (hbnd : ∀ x : Nat, B[x]! < 2 ^ 31) (hkk : kk ≤ c.n) (R : Nat)
    {Q : MachineState → Prop}
    (hK : ∀ s', St c bs P (Bkt c B kk) W s' → s'.regs.rsi.toBitVec = BitVec.ofNat 64 R →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 300⟩) :
    ∀ (d i j m : Nat) (s : MachineData), kk - i = d → i < kk →
      St c bs P (Bkt c B kk) W s → s.regs.r8.toBitVec = c.bk →
      s.regs.rax.toBitVec = BitVec.ofNat 64 i → s.regs.rdi.toBitVec = BitVec.ofNat 64 kk →
      s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 m → s.regs.rsi.toBitVec = BitVec.ofNat 64 j →
      m < 2 ^ 31 → argmaxLoop B (List.range' i (kk - i)) j m = R →
      Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 290⟩ := by
  replace hK := Hide.mk hK
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro i j m s hd hi hs hr8 hrax hrdi hrcx hrsi hm hR
  have hn := hk.nlt
  rw [range'_cons hi] at hR
  have hm' : s.dmem =⋆ TFrame c.r bs c.vs c.ra (c.Inner P (ArrCap 4 c.bk (arrInt B) kk c.capB) W) :=
    hs.mem
  obtain ⟨⟨F1, hF1⟩, -⟩ := frame_cells (inner_bk c P W kk) hm' (i := i) hi
  have hbi := hbnd i
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    simp only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, hr8, hrax]
    rw [idx4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hc : (st.sf == st.of) = decide (B[i]! ≤ m) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [cond_ge32, Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
      BitVec.ofNat_toNat, ofInt_ofBytes_toBytes 32 4 rfl, arrInt]
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, hrcx, toInt_ofInt32_nat hbi,
      toInt_ofNat32 hm, decide_eq_decide]
    omega
  sym => kstep 1; tactic =>
  simp only [hc]
  have hstep : ∀ (j' m' : Nat) (s' : MachineData), St c bs P (Bkt c B kk) W s' →
      s'.regs.r8 = s.regs.r8 → s'.regs.rax = s.regs.rax → s'.regs.rdi = s.regs.rdi →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 m' → s'.regs.rsi.toBitVec = BitVec.ofNat 64 j' →
      m' < 2 ^ 31 → argmaxLoop B (List.range' (i + 1) (kk - (i + 1))) j' m' = R →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 296⟩ := by
    intro j' m' s' hs' e8 eax edi hcx hsi hm'' hR'
    sym =>
    kstep 2
    tactic =>
    rename_i va _
    have hva : va = BitVec.ofNat 64 (i + 1) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Prune.ofNat_toNat_bv, eax, hrax]
      rw [BitVec.ofNat_add, BitVec.add_comm]
    clear_value va; subst hva
    sym =>
    kstep 1
    tactic =>
    refine gen_status _ _ fun st2 hst2 => ?_
    simp only at hst2 ⊢
    have hc2 : st2.zf = decide (i + 1 = kk) := by
      rw [← hst2]
      simp (config := { zetaDelta := true }) only [cond_z64, Nat.shiftRight_zero, Prune.ofNat_toNat_bv,
        edi, hrdi]
      rw [decide_eq_decide]
      constructor
      · intro h; have := congrArg BitVec.toNat h; simp at this; omega
      · intro h; rw [h]
    sym => kstep 1; tactic =>
    simp only [hc2]
    by_cases hlast : i + 1 = kk
    · simp only [hlast, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show kk - (i + 1) = 0 by omega, List.range'_zero, argmaxLoop] at hR'
      subst hR'
      sym => kstep 0; tactic =>
      exact hK.out _ ⟨hs'.rsp, hs'.df, hs'.rom, hs'.absent, hs'.bsLen, hs'.mem, hs'.rbp⟩ hsi
    · simp only [hlast, decide_false, Bool.not_false, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact ih (kk - (i + 1)) (by omega) (i + 1) j' m' _ rfl (by omega)
        ⟨hs'.rsp, hs'.df, hs'.rom, hs'.absent, hs'.bsLen, hs'.mem, hs'.rbp⟩ (by rw [← hr8, e8]) rfl
        (by rw [← hrdi, edi]) hcx hsi hm'' hR'
  by_cases hle : B[i]! ≤ m
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hstep j m _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩ rfl rfl rfl hrcx hrsi hm ?_
    rw [argmaxLoop, ite_eq_right (by omega)] at hR; exact hR
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    kstep 2
    tactic =>
    refine hstep i B[i]! _ ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩ rfl rfl rfl ?_ ?_ hbi ?_
    · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64
        (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt B i))))).toNat).toNat)) = _
      rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      simp
    · show BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rax.toNat) = _
      rw [Track4.IO.ofNat32_toNat, hrax, sx_ofNat64 (by omega)]
    · rw [argmaxLoop, ite_eq_left (by omega)] at hR; exact hR

end Argmax

section ArgmaxBlk
attribute [local instance] chunk052_layout
open Hex.GraphIso.Nauty (argmaxLoop)

set_option maxHeartbeats 4000000 in
/-- Indices 285–302 and the exit: `workperm[argmax]`. -/
theorem amax_blk (c : K) (hk : KOk c) (k : Nat) (bs : List UInt8) (P : Nat → Int) (B : Array Nat)
    (W : Nat → Int) (s : MachineData) (hs : St c bs P (Bkt c B k) W s) (hl : Loc c k bs)
    (hB : B.size = k) (h2 : 2 ≤ k) (hkn : k ≤ c.n) (hbnd : ∀ x : Nat, B[x]! < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = c.bk) (v : Nat)
    (hv : P (argmaxLoop B (List.range' 1 (k - 1)) 0 B[0]!) = v) (hv' : v < 2 ^ 31)
    (hBk : ∀ m, Bkt c B k m → DynBlock 4 (c.b .bucketSz) (c.b .bucket) m) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = c.ra ∧ st.data.rom = c.t.rom ∧
      SysV.Ret 200 (CArgs c.r c.rows c.g c.gw c.labA c.ptnA c.labv c.ptnv c.level c.hint c.M c.b c.F)
        c.ra c.t st.data ∧ st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
      ⟨s, chunk052.toExecutable.addrOf 285⟩ := by
  have hn := hk.nlt
  have hr0 := hs.rsp
  generalize hR : argmaxLoop B (List.range' 1 (k - 1)) 0 B[0]! = R at hv
  have hRk : R < k := by
    rw [← hR]
    exact NautyVerified.Spec.Bestcell.argmax_lt B k _ 0 B[0]! (fun i hi => by
      simp [List.mem_range'] at hi; omega) (by omega)
  have hm' : s.dmem =⋆ TFrame c.r bs c.vs c.ra (c.Inner P (ArrCap 4 c.bk (arrInt B) k c.capB) W) :=
    hs.mem
  obtain ⟨⟨F1, hF1⟩, -⟩ := frame_cells (inner_bk c P W k) hm' (i := 0) (by omega)
  obtain ⟨F2, hF2⟩ := win_load hs.mem hs.bsLen (o := 64) (k := 8) (by omega) hl.w64
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF1 ?_
    paddr
    rw [hr8]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hF2 ?_
    paddr
    rw [hr0]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 4
  tactic =>
  refine amax_loop c hk bs P B k W hB hbnd hkn R ?_ (k - 1) 1 0 B[0]! _ rfl (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    (hbnd 0) hR
  · intro s' hs' hrsi
    have hr0' := hs'.rsp
    obtain ⟨F3, hF3⟩ := win_load hs'.mem hs'.bsLen (o := 48) (k := 8) (by omega) hl.w48
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' hF3 ?_
      paddr
      rw [hr0']; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    tactic =>
    paddr
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, hrsi, idx4]
    obtain ⟨F4, hF4⟩ := locals_load hs'.mem hs'.bsLen (o := 48) (k := 8) (by omega)
    have hab1 := hs'.absent.store hF4 (window_length' hs'.bsLen (by omega)) (cellAddr 4 c.wp R).toInt
    have hm1 := locals_store hs'.mem hs'.bsLen (o := 48) (k := 8) (by omega) rfl (cellAddr 4 c.wp R).toInt
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' hF4 ?_
      paddr
      rw [hr0']; rfl
    case h_len => exact window_length' hs'.bsLen (by omega)
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    paddr
    rw [hr0', show BitVec.ofInt 64 (Int64.toInt 48) = BitVec.ofNat 64 48 from rfl]
    generalize Mem.storeInt _ _ _ _ = dm1 at hab1 hm1 ⊢
    sym => kstep 0; tactic =>
    refine exit304 c hk _ P (Bkt c B k) W _ ?_ R v (by omega) hv hv' (win_self hs'.bsLen (by omega) _) hBk
    exact ⟨hr0', hs'.df, hs'.rom, hab1, setW_len hs'.bsLen (by omega) _, hm1, hs'.rbp⟩
  · exact ⟨hs.rsp, hs.df, hs.rom, hs.absent, hs.bsLen, hs.mem, hs.rbp⟩
  · exact hr8
  · rfl
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (k : Int))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt B 0))))) = _
    rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp
  · simp (config := { zetaDelta := true })

end ArgmaxBlk

/-! ## Setwords tests as `VSet` tests -/

theorem setRep_zero_iff {n M : Nat} {z : Nat → BitVec 64} {u : VSet n} (h : SetRep z M u) :
    (∀ i < M, z i = 0) ↔ u = Hex.GraphIso.Nauty.VSet.empty := by
  rw [Hex.GraphIso.Nauty.VSet.eq_empty_iff]
  constructor
  · intro hz v
    by_cases hv : v < 64 * M
    · rw [← h.2 v hv, NautyVerified.Spec.SetwordsMem, hz (v / 64) (by omega)]
      simp
    · cases hm : u.mem v
      · rfl
      · have := Hex.GraphIso.Nauty.VSet.mem_lt hm; have := h.1; omega
  · intro hu i hi
    apply BitVec.eq_of_getMsbD_eq
    intro j hj
    have hv : 64 * i + j < 64 * M := by omega
    have h1 := h.2 _ hv
    simp only [NautyVerified.Spec.SetwordsMem, show (64 * i + j) / 64 = i by omega,
      show (64 * i + j) % 64 = j by omega, hu] at h1
    rw [h1]; simp

theorem orFrom_ne_zero_iff (f : Nat → BitVec 64) (M : Nat) :
    orFrom f 0 M ≠ 0 ↔ ¬ ∀ i < M, f i = 0 := by
  rw [Ne, orFrom_eq_zero f M 0]
  simp

/-- The test of the `v1` step: `workset` meets row `u` and is not inside it. -/
theorem row_test (c : K) (hk : KOk c) {Wv : Nat → BitVec 64} {Ws : VSet c.n}
    (hW : SetRep Wv c.M Ws) {u : Nat} (hu : u < c.n) :
    (orFrom (f2 c (words Wv) u) 0 c.M ≠ 0 ∧ orFrom (f3 c (words Wv) u) 0 c.M ≠ 0) ↔
      (¬ Ws.interIsEmpty c.rows[u]! = true ∧ ¬ Ws.subset c.rows[u]! = true) := by
  have hg := hk.graph u hu
  have hi := NautyVerified.Spec.setRep_inter hW hg
  have hs := NautyVerified.Spec.setRep_subset hW hg
  rw [orFrom_ne_zero_iff, orFrom_ne_zero_iff, Hex.GraphIso.Nauty.VSet.interIsEmpty_eq,
    Hex.GraphIso.Nauty.VSet.isEmpty_iff, ← setRep_zero_iff hi, ← hs]
  have e2 : ∀ i, f2 c (words Wv) u i = Wv i &&& c.gw (c.M * u + i) := by
    intro i; simp only [f2, words, BitVec.ofInt_toInt, Nat.mul_comm u c.M, BitVec.and_comm]
  have e3 : ∀ i, f3 c (words Wv) u i = Wv i &&& ~~~c.gw (c.M * u + i) := by
    intro i; simp only [f3, words, BitVec.ofInt_toInt, Nat.mul_comm u c.M, BitVec.and_comm]
  simp only [e2, e3]

/-! ## The `v1` loop -/

open Hex.GraphIso.Nauty (Ctx worksetOf cellEnd) in
/-- Row `v2`'s set: the cell starting at `S[v2]`. -/
def WsOf (c : K) (v2 : Nat) : VSet c.n :=
  worksetOf c.n c.labv (S c).toArray[v2]! (cellEnd c.ptnv c.level (S c).toArray[v2]!)

/-- One `v1` step of row `v2`. -/
def rstep (c : K) (v2 : Nat) : Array Nat → Nat → Array Nat :=
  NautyVerified.Spec.Bestcell.rowStep (⟨c.rows⟩ : Hex.GraphIso.Nauty.Ctx c.n) c.labv (S c).toArray
    (WsOf c v2) v2

theorem S_lt (c : K) (hk : KOk c) {j : Nat} (hj : j < (S c).length) : (S c)[j]! < c.n := by
  have := NautyVerified.Spec.Bestcell.mem_starts hk.part.ptnSize hk.part.ptnLast (c.n - 0) 0
    (S c)[j]! (by rw [getElem!_pos (S c) j hj]; exact List.getElem_mem hj)
  exact this.2.1

theorem rstep_eq (c : K) (hk : KOk c) {Wv : Nat → BitVec 64} {v2 v1 : Nat}
    (hW : SetRep Wv c.M (WsOf c v2)) (hv1 : v1 < (S c).length) (B : Array Nat) :
    (if orFrom (f2 c (words Wv) c.labv[(S c)[v1]!]!) 0 c.M ≠ 0 ∧
        orFrom (f3 c (words Wv) c.labv[(S c)[v1]!]!) 0 c.M ≠ 0 then bump B v1 v2 else B) =
      rstep c v2 B v1 := by
  have hu := hk.part.labSmall _ (S_lt c hk hv1)
  unfold rstep NautyVerified.Spec.Bestcell.rowStep
  have hSA : (S c).toArray[v1]! = (S c)[v1]! := List.getElem!_toArray
  rw [hSA]
  dsimp only
  have e := row_test c hk hW hu
  by_cases h : orFrom (f2 c (words Wv) c.labv[(S c)[v1]!]!) 0 c.M ≠ 0 ∧
      orFrom (f3 c (words Wv) c.labv[(S c)[v1]!]!) 0 c.M ≠ 0
  · rw [ite_eq_left h, ite_eq_left (e.mp h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mpr h'))]

theorem starts_len {ptn : Array Nat} {level n : Nat} (hs : ptn.size = n) (hlast : ptn[n - 1]! ≤ level) :
    ∀ d c, n - c = d → (NautyVerified.Spec.Bestcell.startsOf
      (Hex.GraphIso.Nauty.cells.go ptn level n (n - c) c)).length ≤ n - c := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro c hd
  by_cases hc : c < n
  · rw [NautyVerified.Spec.Bestcell.starts_step hs hlast hc, List.length_append]
    have he := (NautyVerified.Spec.cellEnd_spec hs hc hlast)
    have := ih (n - (Hex.GraphIso.Nauty.cellEnd ptn level c + 1)) (by omega) _ rfl
    split <;> simp <;> omega
  · rw [NautyVerified.Spec.Bestcell.starts_end _ _ (by omega)]; simp

theorem S_len (c : K) (hk : KOk c) : (S c).length ≤ c.n := by
  have := starts_len hk.part.ptnSize hk.part.ptnLast (c.n - 0) 0 rfl
  unfold S; omega

section V1Loop
attribute [local instance] chunk052_layout

/-- The `v1` loop of row `v2`, from `v1` on. -/
theorem v1_loop (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int) (Wv : Nat → BitVec 64)
    (hl : Loc c (S c).length bs) (hP : ∀ j < (S c).length, P j = ((S c)[j]! : Int))
    (v2 : Nat) (hW : SetRep Wv c.M (WsOf c v2)) (hv2 : v2 < (S c).length)
    (B0 : Array Nat) (hB0s : B0.size = (S c).length)
    (hB0 : ∀ x : Nat, B0[x]! ≤ if x < v2 then v2 - 1 else 0) {Q : MachineState → Prop}
    (hrow : ∀ s', St c bs P (Bkt c ((List.range v2).foldl (rstep c v2) B0) (S c).length) (words Wv) s' →
      RowR c (v2 + 1) s' → v2 + 1 < (S c).length →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 191⟩)
    (hdone : ∀ s', St c bs P (Bkt c ((List.range v2).foldl (rstep c v2) B0) (S c).length) (words Wv) s' →
      s'.regs.r8.toBitVec = c.bk → v2 + 1 = (S c).length →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 285⟩) :
    ∀ (d v1 : Nat) (s : MachineData), v2 - v1 = d → v1 < v2 →
      St c bs P (Bkt c ((List.range v1).foldl (rstep c v2) B0) (S c).length) (words Wv) s →
      V1R c v2 v1 s →
      Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 221⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro v1 s hd hv1 hs hr
  have hkn := S_len c hk
  have hn := hk.nlt
  have hv1k : v1 < (S c).length := by omega
  have hbd := NautyVerified.Spec.Bestcell.row_bound (⟨c.rows⟩ : Hex.GraphIso.Nauty.Ctx c.n) c.labv
    (S c).toArray (WsOf c v2) v2 B0 hB0 v1 (by omega)
  have hsz : ((List.range v1).foldl (rstep c v2) B0).size = (S c).length := by
    unfold rstep; rw [NautyVerified.Spec.Bestcell.size_row, hB0s]
  have hb : ∀ x : Nat, ((List.range v1).foldl (rstep c v2) B0)[x]! ≤ v2 := by
    intro x
    have := hbd x
    unfold rstep
    rcases NautyVerified.Spec.Bestcell.bnd_cases v2 v1 x with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;>
      rw [e] at this <;> omega
  refine row_blk c hk (S c).length bs P _ (words Wv) s hs hl v2 v1 (S c)[v1]! hr (by omega)
    (S_lt c hk hv1k) (hP v1 hv1k) ?_
  intro s1 hs1 hr1 hX hY
  refine inc_blk c hk bs P _ (S c).length (words Wv) s1 hs1 hsz v2 v1 hr1 hv1 hv2 hkn
    (by have := hb v1; omega) (by have := hb v2; omega) _ _ hX hY ?_
  intro s2 hs2 hr2
  rw [rstep_eq c hk hW hv1k] at hs2
  have e1 : rstep c v2 ((List.range v1).foldl (rstep c v2) B0) v1 =
      (List.range (v1 + 1)).foldl (rstep c v2) B0 := by
    rw [List.range_succ, List.foldl_append]; rfl
  rw [e1] at hs2
  refine tail_blk c hk (S c).length bs P _ (words Wv) s2 hs2 hl v2 v1 hr2 hv1 hv2 hkn ?_ ?_ ?_
  · intro s3 hs3 hr3 hlt
    exact ih (v2 - (v1 + 1)) (by omega) (v1 + 1) s3 rfl hlt hs3 hr3
  · intro s3 hs3 hr3 heq hlt
    rw [heq] at hs3
    exact hrow s3 hs3 hr3 hlt
  · intro s3 hs3 h8 heq hlast
    rw [heq] at hs3
    exact hdone s3 hs3 h8 hlast

end V1Loop

/-! ## The `v2` loop, with the `memset` of `workset` -/

/-- The core's result: back at `ra` with `v` in `eax`. -/
def CPost (c : K) (v : Nat) (st : MachineState) : Prop :=
  st.pc = c.ra ∧ st.data.rom = c.t.rom ∧
  SysV.Ret 200 (CArgs c.r c.rows c.g c.gw c.labA c.ptnA c.labv c.ptnv c.level c.hint c.M c.b c.F)
    c.ra c.t st.data ∧
  st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v

section V2
attribute [local instance] chunk052_layout

/-- Index 191 to the return of `memset(workset, 0, 8m)`. -/
theorem row_call (c : K) (hk : KOk c) (hal : c.r.toNat % 16 = 8) (k : Nat) (bs : List UInt8)
    (P : Nat → Int) (Bk : Mem 64 → Prop) (W : Nat → Int) (s : MachineData) (hs : St c bs P Bk W s)
    (hl : Loc c k bs) (v2 : Nat) (hr : RowR c v2 s) {Q : MachineState → Prop}
    (hK : ∀ s', St c (setW bs 56 (Int.toBytes 8 c.bk.toInt)) P Bk (fun _ => 0) s' →
      s'.regs.rbx.toBitVec = c.ws → s'.regs.r15.toBitVec = c.labA →
      s'.regs.r14.toBitVec = BitVec.ofNat 64 v2 →
      s'.regs.r13.toBitVec = c.ws + BitVec.ofNat 64 (8 * (c.M - 1)) - 8#64 →
      (2 ≤ c.M → s'.regs.r12.toBitVec = -BitVec.ofNat 64 (16 * (c.M / 2))) →
      Eventually (step1 denseProg.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 199⟩) :
    Eventually (step1 denseProg.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 191⟩ := by
  have hM := hk.Mlt
  refine eventually_trans _ _ _ _ (chunk052_eventually' (blockH c hk k bs P Bk W s hs hl v2 hr
    (Q := fun st => st.pc = chunk052.toExecutable.addrOf 199 + -31613 ∧
      AtCall c (setW bs 56 (Int.toBytes 8 c.bk.toInt)) P Bk W (chunk052.toExecutable.addrOf 199)
        c.ws (8 * c.M) st.data ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
      st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
    (fun s' hat e1 e2 e3 e4 e5 => .done _ ⟨rfl, hat, e1, e2, e3, e4, e5⟩))) ?_
  rintro ⟨s1, pc⟩ ⟨hpc, hat, e1, e2, e3, e4, e5⟩
  simp only at hpc hat e1 e2 e3 e4 e5
  subst hpc
  rw [tgt2]
  refine memset_frame c hal (inner_ws c P Bk) (by omega) W _ s1 hat.rsp hat.df hat.absent hat.mem
    hat.rdi hat.rsi hat.rdx ?_
  intro s2 h1 h2 hsv h3 h4 h5
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hsv
  refine hK s2 ⟨h1, h2, h3.trans hat.rom, h4, hat.bsLen, h5, by rw [f2]; exact hat.rbp⟩
    (by rw [f1, e1]; exact hr.rbx) (by rw [f6, e5]; exact hr.r15) (by rw [f5, e4]; exact hr.r14)
    (by rw [f4, e3]; exact hr.r13) (fun h => by rw [f3, e2]; exact hr.r12 h)

end V2

section RowBody
attribute [local instance] chunk052_layout

theorem words_zero' : (fun _ => (0 : Int)) = words (fun _ => 0#64) := by
  funext i; simp [words]

/-- Index 199 (after the `memset`) through row `v2`: `workset`, then the `v1` loop. -/
theorem row_body (c : K) (hk : KOk c) (bs : List UInt8) (P : Nat → Int)
    (hl : Loc c (S c).length bs) (hP : ∀ j < (S c).length, P j = ((S c)[j]! : Int))
    (v2 : Nat) (h1 : 1 ≤ v2) (hv2 : v2 < (S c).length)
    (B0 : Array Nat) (hB0s : B0.size = (S c).length)
    (hB0 : ∀ x : Nat, B0[x]! ≤ if x < v2 then v2 - 1 else 0) (s : MachineData)
    (hs : St c (setW bs 56 (Int.toBytes 8 c.bk.toInt)) P (Bkt c B0 (S c).length) (fun _ => 0) s)
    (hrbx : s.regs.rbx.toBitVec = c.ws) (hr15 : s.regs.r15.toBitVec = c.labA)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 v2)
    (hr13 : s.regs.r13.toBitVec = c.ws + BitVec.ofNat 64 (8 * (c.M - 1)) - 8#64)
    (hr12 : 2 ≤ c.M → s.regs.r12.toBitVec = -BitVec.ofNat 64 (16 * (c.M / 2)))
    {Q : MachineState → Prop}
    (hrow : ∀ s' W', St c (setW bs 56 (Int.toBytes 8 c.bk.toInt)) P
        (Bkt c ((List.range v2).foldl (rstep c v2) B0) (S c).length) W' s' →
      RowR c (v2 + 1) s' → v2 + 1 < (S c).length →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 191⟩)
    (hdone : ∀ s' W', St c (setW bs 56 (Int.toBytes 8 c.bk.toInt)) P
        (Bkt c ((List.range v2).foldl (rstep c v2) B0) (S c).length) W' s' →
      s'.regs.r8.toBitVec = c.bk → v2 + 1 = (S c).length →
      Eventually (step1 chunk052.toExecutable) Q ⟨s', chunk052.toExecutable.addrOf 285⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf 199⟩ := by
  have hl1 := hl.set56 c.bk.toInt
  have hkn := S_len c hk
  have hlo := S_lt c hk hv2
  have hce := NautyVerified.Spec.cellEnd_spec hk.part.ptnSize hlo hk.part.ptnLast
  refine blockI c hk _ _ P _ _ s hs hl1 (win_self hl.len (by omega) _) v2 (S c)[v2]! (by omega) hlo
    (hP v2 hv2) hrbx hr15 hr14 hr13 hr12 ?_
  intro s1 hs1 hr1 hrsi1
  rw [words_zero'] at hs1
  refine addel_loop c hk _ P _ v2 (S c)[v2]! hlo ?_ _ (S c)[v2]! _ s1 rfl (Nat.le_refl _) hce.1 ?_ hs1
    hr1 hrsi1
  · intro s2 Wv hW hs2 hr2
    refine v1pre c hk _ _ P _ _ s2 hs2 hl1 v2 hr2.row ?_
    intro s3 hs3 hr3
    have hW' : SetRep Wv c.M (WsOf c v2) := by
      unfold WsOf; rw [List.getElem!_toArray]; exact hW
    exact v1_loop c hk _ P Wv hl1 hP v2 hW' hv2 B0 hB0s hB0 (fun s' hs' hr' h => hrow s' _ hs' hr' h)
      (fun s' hs' h8 h => hdone s' _ hs' h8 h) (v2 - 0) 0 s3 rfl (by omega) hs3 hr3
  · unfold preW; rw [Nat.sub_self]; exact NautyVerified.Spec.setRep_empty hk.nM

end RowBody

/-- The counts before row `v2`. -/
def B0of (c : K) (v2 : Nat) : Array Nat :=
  (List.range' 1 (v2 - 1)).foldl
    (NautyVerified.Spec.Bestcell.rowsStep (⟨c.rows⟩ : Hex.GraphIso.Nauty.Ctx c.n) c.labv c.ptnv c.level
      (S c).toArray) (Array.replicate (S c).length 0)

theorem size_rows {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (lab ptn : Array Nat) (level : Nat)
    (SA : Array Nat) : ∀ (l : List Nat) (B : Array Nat),
    (l.foldl (NautyVerified.Spec.Bestcell.rowsStep ctx lab ptn level SA) B).size = B.size
  | [], _ => rfl
  | v :: l, B => by
    rw [List.foldl_cons, size_rows ctx lab ptn level SA l]
    unfold NautyVerified.Spec.Bestcell.rowsStep
    rw [NautyVerified.Spec.Bestcell.size_row]

theorem B0of_size (c : K) (v2 : Nat) : (B0of c v2).size = (S c).length := by
  unfold B0of; rw [size_rows]; simp

theorem B0of_bound (c : K) {v2 : Nat} (h : 1 ≤ v2) (x : Nat) :
    (B0of c v2)[x]! ≤ if x < v2 then v2 - 1 else 0 :=
  NautyVerified.Spec.Bestcell.rows_bound _ _ _ _ _ _ v2 h x

theorem B0of_succ (c : K) {v2 : Nat} (h : 1 ≤ v2) :
    (List.range v2).foldl (rstep c v2) (B0of c v2) = B0of c (v2 + 1) := by
  unfold B0of
  rw [show v2 + 1 - 1 = (v2 - 1) + 1 by omega, List.range'_concat, List.foldl_append,
    show 1 + 1 * (v2 - 1) = v2 by omega, List.foldl_cons, List.foldl_nil]
  rfl

section V2Loop
attribute [local instance] chunk052_layout
open Hex.GraphIso.Nauty (argmaxLoop)

/-- The rows `v2, …, kk - 1`, then the argmax. -/
theorem v2_loop (c : K) (hk : KOk c) (hal : c.r.toNat % 16 = 8) (P : Nat → Int)
    (hP : ∀ j < (S c).length, P j = ((S c)[j]! : Int)) (h2 : 2 ≤ (S c).length) :
    ∀ (d v2 : Nat) (bs : List UInt8) (W : Nat → Int) (s : MachineData), (S c).length - v2 = d →
      1 ≤ v2 → v2 < (S c).length → St c bs P (Bkt c (B0of c v2) (S c).length) W s →
      Loc c (S c).length bs → RowR c v2 s →
      Eventually (step1 denseProg.toExecutable)
        (CPost c (S c)[argmaxLoop (B0of c (S c).length) (List.range' 1 ((S c).length - 1)) 0
          (B0of c (S c).length)[0]!]!)
        ⟨s, chunk052.toExecutable.addrOf 191⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro v2 bs W s hd h1 hv2 hs hl hr
  have hkn := S_len c hk
  have hn := hk.nlt
  refine row_call c hk hal _ bs P _ W s hs hl v2 hr ?_
  intro s1 hs1 e1 e2 e3 e4 e5
  have hl1 := hl.set56 c.bk.toInt
  refine eventually_trans _ _ _ _ (chunk052_eventually' (row_body c hk bs P hl hP v2 h1 hv2 (B0of c v2)
    (B0of_size c v2) (B0of_bound c h1) s1 hs1 e1 e2 e3 e4 e5
    (Q := fun st => (st.pc = chunk052.toExecutable.addrOf 191 ∧ ∃ W', St c (setW bs 56 (Int.toBytes 8 c.bk.toInt)) P
        (Bkt c (B0of c (v2 + 1)) (S c).length) W' st.data ∧ RowR c (v2 + 1) st.data ∧ v2 + 1 < (S c).length) ∨
      (st.pc = chunk052.toExecutable.addrOf 285 ∧ ∃ W', St c (setW bs 56 (Int.toBytes 8 c.bk.toInt)) P
        (Bkt c (B0of c (v2 + 1)) (S c).length) W' st.data ∧ st.data.regs.r8.toBitVec = c.bk ∧
        v2 + 1 = (S c).length))
    (fun s' W' hs' hr' h => .done _ (.inl ⟨rfl, W', by rw [← B0of_succ c h1]; exact hs', hr', h⟩))
    (fun s' W' hs' h8 h => .done _ (.inr ⟨rfl, W', by rw [← B0of_succ c h1]; exact hs', h8, h⟩)))) ?_
  rintro ⟨s2, pc⟩ (⟨hpc, W', hs2, hr2, hlt⟩ | ⟨hpc, W', hs2, h8, heq⟩)
  · simp only at hpc hs2 hr2
    subst hpc
    exact ih ((S c).length - (v2 + 1)) (by omega) (v2 + 1) _ W' s2 rfl (by omega) hlt hs2 hl1 hr2
  · simp only at hpc hs2 h8
    subst hpc
    have hR := NautyVerified.Spec.Bestcell.argmax_lt (B0of c (S c).length) (S c).length
      (List.range' 1 ((S c).length - 1)) 0 (B0of c (S c).length)[0]!
      (fun i hi => by simp [List.mem_range'] at hi; omega) (by omega)
    have hlt := S_lt c hk hR
    rw [heq] at hs2
    refine chunk052_eventually' (amax_blk c hk (S c).length _ P (B0of c (S c).length) W' s2 hs2 hl1
      (B0of_size c _) h2 hkn (fun x => ?_) h8 _ (hP _ hR) (by omega) ?_)
    · have := B0of_bound c (v2 := (S c).length) (by omega) x
      split at this <;> omega
    · intro m hm
      have hcB := hk.capB
      have hbB := hk.bB
      have hc0 : 0 ≤ c.b .bucketSz := by
        rcases Int.lt_or_le (c.b .bucketSz) 0 with h | h
        · exfalso
          simp only [K.capB] at hcB
          rw [Int.toNat_of_nonpos (by omega)] at hcB; omega
        · exact h
      exact arrCap_dyn (by simp only [K.capB] at hcB; omega) hc0 hbB hm

end V2Loop

/-! ## From `CoreAt` to the core's state -/

theorem sep_ex' {α : Type} {X : Mem 64 → Prop} {Y : α → Mem 64 → Prop} :
    (X ⋆ fun m => ∃ a, Y a m) = fun m => ∃ a, (X ⋆ Y a) m := by
  funext m; apply propext; constructor
  · rintro ⟨m1, m2, hu, hd, h1, a, h2⟩; exact ⟨a, m1, m2, hu, hd, h1, h2⟩
  · rintro ⟨a, m1, m2, hu, hd, h1, h2⟩; exact ⟨m1, m2, hu, hd, h1, a, h2⟩

theorem tframe_ex {α : Type} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {Y : α → Mem 64 → Prop} {m : Mem 64}
    (h : TFrame r bs vs ra (fun m => ∃ a, Y a m) m) : ∃ a, TFrame r bs vs ra (Y a) m := by
  unfold TFrame at h ⊢
  rw [sep_ex', sep_ex', sep_ex', sep_ex'] at h
  exact h

theorem sep_prop {X Y : Mem 64 → Prop} {p : Prop} {m : Mem 64} (h : (X ⋆ Y) m)
    (hp : ∀ m, Y m → p) : p := by
  obtain ⟨_, m2, _, _, _, h2⟩ := h; exact hp m2 h2

theorem tframe_prop {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} {p : Prop} {m : Mem 64}
    (h : TFrame r bs vs ra A m) (hp : ∀ m, A m → p) : p := by
  unfold TFrame at h
  exact sep_prop h fun _ h => sep_prop h fun _ h => sep_prop h fun _ h => sep_prop h hp

theorem dyn_arrCap {k : Nat} {cap p : Int} {n : Nat} {m : Mem 64} (hn : n ≤ cap.toNat)
    (hkc : k * cap.toNat ≤ 2 ^ 64) (h : DynBlock k cap p m) :
    ∃ vs, ArrCap k (BitVec.ofInt 64 p) vs n cap.toNat m := by
  have h1 := h.owned
  have e : k * cap.toNat = k * n + k * (cap.toNat - n) := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [e, Owned.split _ _ _ (by omega)] at h1
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h1
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned k _ n m1 (by have := Nat.mul_le_mul_left k hn; omega) h1
  exact ⟨vs, m1, m2, hu, hd, hvs, by simpa [cellAddr] using h2⟩

/-- The pure facts in `CArgs`. -/
theorem cargs_facts {n : Nat} {r : BitVec 64} {rows : Array (VSet n)} {g : BitVec 64}
    {gw : Nat → BitVec 64} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int}
    {M : Nat} {b : NaugraphF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : CArgs r rows g gw lab ptn labv ptnv level hint M b F m) :
    (∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!) ∧ PartOk n level labv ptnv ∧
    (0 ≤ b .workpermSz ∧ ((b .workpermSz).toNat = 0 ∨ (0 ≤ b .workperm ∧ b .workperm + 4 * (b .workpermSz).toNat ≤ 2 ^ 47))) ∧
    (0 ≤ b .worksetSz ∧ ((b .worksetSz).toNat = 0 ∨ (0 ≤ b .workset ∧ b .workset + 8 * (b .worksetSz).toNat ≤ 2 ^ 47))) ∧
    (0 ≤ b .bucketSz ∧ ((b .bucketSz).toNat = 0 ∨ (0 ≤ b .bucket ∧ b .bucket + 4 * (b .bucketSz).toNat ≤ 2 ^ 47))) := by
  obtain ⟨_, r1, _, _, _, hr1⟩ := h
  obtain ⟨_, r2, _, _, _, hr2⟩ := hr1
  obtain ⟨_, r3, _, _, _, hr3⟩ := hr2
  obtain ⟨_, r4, _, _, ⟨hg, _⟩, hr4⟩ := hr3
  obtain ⟨_, r5, _, _, ⟨hp, _⟩, hr5⟩ := hr4
  obtain ⟨a6, _, _, _, ha6, _⟩ := hr5
  obtain ⟨_, r7, _, _, _, hr7⟩ := ha6
  obtain ⟨a8, r8, _, _, ha8, hr8⟩ := hr7
  obtain ⟨a9, a10, _, _, ha9, ha10⟩ := hr8
  exact ⟨hg, hp, ⟨ha9.1, ha9.2.1⟩, ⟨ha10.1, ha10.2.1⟩, ⟨ha8.1, ha8.2.1⟩⟩

/-- `CArgs` as the core's `Inner`, the three arrays' contents unknown. -/
theorem cargs_inner (c : K) (kk : Nat) (hcP : c.n ≤ c.capP) (hcS : c.M ≤ c.capS) (hcB : kk ≤ c.capB)
    (hP4 : 4 * c.capP ≤ 2 ^ 64) (hS8 : 8 * c.capS ≤ 2 ^ 64) (hB4 : 4 * c.capB ≤ 2 ^ 64) (m : Mem 64)
    (h : CArgs c.r c.rows c.g c.gw c.labA c.ptnA c.labv c.ptnv c.level c.hint c.M c.b c.F m) :
    ∃ x : (Nat → Int) × (Nat → Int) × (Nat → Int), c.Inner x.1 (ArrCap 4 c.bk x.2.2 kk c.capB) x.2.1 m := by
  obtain ⟨a1, r1, hu1, hd1, ha1, hr1⟩ := h
  obtain ⟨a2, r2, hu2, hd2, ha2, hr2⟩ := hr1
  obtain ⟨a3, r3, hu3, hd3, ha3, hr3⟩ := hr2
  obtain ⟨a4, r4, hu4, hd4, ⟨_, ha4⟩, hr4⟩ := hr3
  obtain ⟨a5, r5, hu5, hd5, ⟨_, ha5⟩, hr5⟩ := hr4
  obtain ⟨a6, r6, hu6, hd6, ha6, hr6⟩ := hr5
  obtain ⟨a7, r7, hu7, hd7, ha7, hr7⟩ := ha6
  obtain ⟨a8, r8, hu8, hd8, ha8, hr8⟩ := hr7
  obtain ⟨a9, a10, hu9, hd9, ha9, ha10⟩ := hr8
  obtain ⟨Qb, hQb⟩ := dyn_arrCap hcB hB4 ha8
  obtain ⟨P, hP⟩ := dyn_arrCap hcP hP4 ha9
  obtain ⟨W, hW⟩ := dyn_arrCap hcS hS8 ha10
  refine ⟨(P, W, Qb), ?_⟩
  have e : c.Inner P (ArrCap 4 c.bk Qb kk c.capB) W = ArgInt (c.r + 8) c.hint ⋆ (ArgInt (c.r + 16) c.M ⋆
      (ArgInt (c.r + 24) c.n ⋆ (CellsAt 8 c.g (words c.gw) (c.M * c.n) ⋆
      ((CellsAt 4 c.labA (arrInt c.labv) c.n ⋆ CellsAt 4 c.ptnA (arrInt c.ptnv) c.n) ⋆
      ((naugraphR.At c.b ⋆ (ArrCap 4 c.bk Qb kk c.capB ⋆ (ArrCap 4 c.wp P c.n c.capP ⋆
        ArrCap 8 c.ws W c.M c.capS))) ⋆ c.F))))) := by
    unfold K.Inner K.Z; ac_rfl
  rw [e]
  exact ⟨a1, r1, hu1, hd1, ha1, a2, r2, hu2, hd2, ha2, a3, r3, hu3, hd3, ha3, a4, r4, hu4, hd4, ha4,
    a5, r5, hu5, hd5, ha5, a6, r6, hu6, hd6, ⟨a7, r7, hu7, hd7, ha7, a8, r8, hu8, hd8, hQb, a9, a10,
    hu9, hd9, hP, hW⟩, hr6⟩

/-! ## From index 93 to the `memset` of `bucket` -/

/-- `bestcell`'s result. -/
def vB (c : K) : Nat := Hex.GraphIso.Nauty.bestcell (⟨c.rows⟩ : Hex.GraphIso.Nauty.Ctx c.n) c.labv c.ptnv c.level

theorem vB_nil (c : K) (h : (S c).length = 0) : vB c = c.n :=
  NautyVerified.Spec.Bestcell.bestcell_nil _ _ _ _ h

open Hex.GraphIso.Nauty (argmaxLoop) in
theorem vB_eq (c : K) (h : (S c).length ≠ 0) :
    vB c = (S c)[argmaxLoop (B0of c (S c).length) (List.range' 1 ((S c).length - 1)) 0
      (B0of c (S c).length)[0]!]! :=
  NautyVerified.Spec.Bestcell.bestcell_eq _ _ _ _ h

theorem bk_dyn (c : K) (hk : KOk c) (Q : Nat → Int) {kk : Nat} (hkk : kk ≤ c.n) (m : Mem 64)
    (h : ArrCap 4 c.bk Q kk c.capB m) : DynBlock 4 (c.b .bucketSz) (c.b .bucket) m := by
  have hcB := hk.capB
  have hc0 : 0 ≤ c.b .bucketSz := by
    rcases Int.lt_or_le (c.b .bucketSz) 0 with h | h
    · exfalso
      simp only [K.capB] at hcB
      rw [Int.toNat_of_nonpos (by omega)] at hcB; omega
    · exact h
  exact arrCap_dyn (by simp only [K.capB] at hcB; omega) hc0 hk.bB h

section Pre
attribute [local instance] chunk052_layout

/-- Index 93 to the `memset(bucket, 0, 4 k)` (or `bestcell`'s early returns). -/
theorem core_pre (c : K) (hk : KOk c) (bs : List UInt8) (P0 Qb W : Nat → Int) (s : MachineData)
    (hs : St c bs P0 (ArrCap 4 c.bk Qb (S c).length c.capB) W s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c.n)
    (hr9 : s.regs.r9.toBitVec = c.labA) (hr14 : s.regs.r14.toBitVec = c.ptnA)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level) :
    Eventually (step1 chunk052.toExecutable) (fun st => CPost c (vB c) st ∨
      (st.pc = chunk052.toExecutable.addrOf 144 + -31376 ∧ ∃ P', (∀ j < (S c).length, P' j = ((S c)[j]! : Int)) ∧
        AtCall c (setW (setW (setW bs 48 (Int.toBytes 8 (c.b .workperm))) 56 (Int.toBytes 8 c.labA.toInt)) 80
          (Int.toBytes 8 c.bk.toInt)) P' (ArrCap 4 c.bk Qb (S c).length c.capB) W
          (chunk052.toExecutable.addrOf 144) c.bk (4 * (S c).length) st.data ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 (S c).length ∧ st.data.regs.r14.toBitVec = c.ptnA ∧
        st.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level ∧ 0 < (S c).length))
      ⟨s, chunk052.toExecutable.addrOf 93⟩ := by
  have hkn := S_len c hk
  refine entry_spec c hk bs P0 _ W s hs hrbx ?_
  intro s1 hs1 hrdx1 hr12_1 hrsi1 e_rbx e_r14 e_r15 e_r9
  refine p1_loop c hk _ _ W ?_ (c.n - 0) 0 0 P0 s1 rfl hk.n0 (Nat.le_refl _) (Nat.zero_le _)
    (by rw [List.drop_zero]; rfl) (fun j hj => absurd hj (Nat.not_lt_zero _)) hs1
    ⟨hrsi1, by rw [e_rbx]; exact hrbx, by rw [e_r14]; exact hr14, by rw [e_r15]; exact hr15,
      by rw [e_r9]; exact hr9⟩ hrdx1 hr12_1
  intro s2 P' hs2 hpr2 hP' hr12_2
  refine blockB c hk _ P' _ W s2 hs2 hpr2 (S c).length hkn hr12_2 ?_ ?_
  · intro s3 bs3 hs3 hk0 hrax3
    refine eventually_weaken _ _ _ _ (fun st h => .inl ?_)
      (core_exit c hk 37 (.inl rfl) bs3 P' _ W s3 hs3 (bk_dyn c hk Qb hkn) c.n hrax3)
    unfold CPost; rw [vB_nil c hk0]; exact h
  · intro s3 hs3 hpr3 hk0 hr12_3
    refine blockB1 c hk _ P' _ W s3 hs3 hpr3 (S c).length hk0 hkn hr12_3 ?_
    intro s4 hat hr12 hr14' hr15'
    exact .done _ (.inr ⟨rfl, P', hP', hat, hr12, hr14', hr15', hk0⟩)

end Pre

/-! ## After the `memset` of `bucket`: the locals, to the `v2` loop -/

theorem wn {bs : List UInt8} {o k o' k' : Nat} (v : Int) (hbl : bs.length = 120) (hok : o + k ≤ 120)
    (hd : o' + k' ≤ o ∨ o + k ≤ o') :
    window (setW bs o (Int.toBytes k v)) o' k' = window bs o' k' := win_ne hbl hok v hd

theorem wsf {bs : List UInt8} {o k : Nat} (v : Int) (hbl : bs.length = 120) (hok : o + k ≤ 120) :
    window (setW bs o (Int.toBytes k v)) o k = Int.toBytes k v := win_self hbl hok v

macro "blen" : tactic => `(tactic| repeat (first | apply setW_len | assumption | decide))

set_option maxHeartbeats 1000000 in
theorem loc_init (c : K) (hk : KOk c) (bs : List UInt8) (hbl : bs.length = 120)
    (hw8 : window bs 8 8 = Int.toBytes 8 (c.M : Int)) (k : Nat) :
    Loc c k (setW (setW (setW (setW (setW (setW (setW (setW (setW (setW (setW (setW
      (setW (setW (setW bs 48 (Int.toBytes 8 (c.b .workperm))) 56 (Int.toBytes 8 c.labA.toInt)) 80
      (Int.toBytes 8 c.bk.toInt)) 92 (Int.toBytes 4 (c.level : Int))) 64 (Int.toBytes 8 (k : Int)))
      104 (Int.toBytes 8 ((8 * c.M : Nat) : Int))) 72
          (Int.toBytes 8 (c.ws + BitVec.ofNat 64 (8 * c.M)).toInt)) 96 (Int.toBytes 8 c.ws.toInt)) 88
          (Int.toBytes 4 ((c.M - 1 : Nat) : Int))) 80 (Int.toBytes 8 c.ptnA.toInt)) 40
          (Int.toBytes 4 (c.M : Int))) 24 (Int.toBytes 8 ((c.M - 1 : Nat) : Int))) 16
          (Int.toBytes 1 (if c.M = 1 then 1 else 0))) 36
          (Int.toBytes 4 ((2 * (c.M / 2) : Nat) : Int))) 44
          (Int.toBytes 4 ((c.M : Int) - 1 - ((2 * (c.M / 2) : Nat) : Int)))) := by
  refine ⟨by blen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := blen) only [wn, wsf, hw8]
  rw [toInt_ofInt64 hk.bP.1 (by have := hk.bP.2; omega)]

section Post
attribute [local instance] chunk052_layout
open Hex.GraphIso.Nauty (argmaxLoop)

set_option maxHeartbeats 4000000 in
/-- Index 144 (after the `memset` of `bucket`) to the `v2` loop at index 191, or the return when
there is one nontrivial cell. -/
theorem core_post (c : K) (hk : KOk c) (bs : List UInt8) (hbl : bs.length = 120)
    (hw8 : window bs 8 8 = Int.toBytes 8 (c.M : Int)) (P' W : Nat → Int)
    (hP' : ∀ j < (S c).length, P' j = ((S c)[j]! : Int)) (s : MachineData)
    (hs : St c (setW (setW (setW bs 48 (Int.toBytes 8 (c.b .workperm))) 56 (Int.toBytes 8 c.labA.toInt)) 80
          (Int.toBytes 8 c.bk.toInt)) P' (ArrCap 4 c.bk (fun _ => 0) (S c).length c.capB) W s)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (S c).length) (hr14 : s.regs.r14.toBitVec = c.ptnA)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level) (hk0 : 0 < (S c).length) :
    Eventually (step1 chunk052.toExecutable) (fun st => CPost c (vB c) st ∨
      (st.pc = chunk052.toExecutable.addrOf 191 ∧ 2 ≤ (S c).length ∧ ∃ bs', St c bs' P' (Bkt c (B0of c 1) (S c).length) W st.data ∧
        Loc c (S c).length bs' ∧ RowR c 1 st.data))
      ⟨s, chunk052.toExecutable.addrOf 144⟩ := by
  have hkn := S_len c hk
  have hn := hk.nlt
  refine blockC1 c hk _ P' _ W s hs (S c).length hk0 hkn hr12 ?_ ?_
  · intro s' hs' hk1
    have hw : window (setW (setW (setW bs 48 (Int.toBytes 8 (c.b .workperm))) 56
        (Int.toBytes 8 c.labA.toInt)) 80 (Int.toBytes 8 c.bk.toInt)) 48 8 =
        Int.toBytes 8 (cellAddr 4 c.wp 0).toInt := by
      simp (disch := blen) only [wn, wsf]
      rw [Prune.cellAddr_zero, toInt_ofInt64 hk.bP.1 (by have := hk.bP.2; omega)]
    have hS := S_lt c hk (show 0 < (S c).length from hk0)
    refine eventually_weaken _ _ _ _ (fun st h => .inl ?_)
      (exit304 c hk _ P' _ W s' hs' 0 ((S c)[0]!) (by omega) (hP' 0 hk0) (by omega) hw
        (bk_dyn c hk _ hkn))
    have e : argmaxLoop (B0of c (S c).length) (List.range' 1 ((S c).length - 1)) 0
        (B0of c (S c).length)[0]! = 0 := by rw [hk1]; rfl
    unfold CPost; rw [vB_eq c (by omega), e]; exact h
  · intro s1 hs1 h2 hregs
    have hB : arrInt (B0of c 1) = fun _ => 0 := by
      funext x
      show ((B0of c 1)[x]! : Int) = 0
      rw [show B0of c 1 = Array.replicate (S c).length 0 from rfl, NautyVerified.Spec.Bestcell.get_rep]
      rfl
    have e14 : s1.regs.r14 = s.regs.r14 := by rw [hregs]
    refine setup1 c hk _ P' _ W s1 hs1 _ h2 hkn (by rw [hregs]; exact hr12) (by rw [hregs]; exact hr15)
      (by simp (disch := blen) only [wn, hw8])
      (fun s2 hs2 hrax hrbx hrsi hrcx h8 h14 h12 => ?_)
    refine setup2 c hk _ P' _ W s2 hs2 (by simp (disch := blen) only [wn, wsf])
      (by simp (disch := blen) only [wn, wsf]) hrax hrbx hrsi
      (fun s3 hs3 hr15a hrcx hrdi hrsi hrax hrbx hr8 h14a h12a => ?_)
    refine setup3 c hk _ P' _ W s3 hs3 hrax hrsi hrcx hrdi
      (fun s4 hs4 hrdi hr14d hdl hrax hrsi hrbxb hr8b hr15b hr12b => ?_)
    refine setup4 c hk _ P' _ W s4 hs4 hrax hrsi hrdi (by rw [hrbxb]; exact hrbx) hdl
      (fun s5 hs5 hr13 hr12c hrbxc hr8c hr15c hr14c => ?_)
    have hp14 : s3.regs.r14.toBitVec = c.ptnA := by rw [h14a, h14, e14]; exact hr14
    rw [hp14] at hs5
    refine .done _ (.inr ⟨rfl, h2, _, by unfold Bkt; rw [hB]; exact hs5, ?_, ?_⟩)
    · exact loc_init c hk bs hbl hw8 _
    · exact ⟨by rw [hrbxc, hrbxb, hrbx], by rw [hr15c, hr15b, hr15a], by rw [hr8c, hr8b, hr8],
        by rw [hr14c]; exact hr14d, hr13, hr12c⟩

end Post

/-! ## The whole of `bestcell`'s part -/

section Main
attribute [local instance] chunk052_layout

/-- Index 93 to the return, on the dense image. -/
theorem core_main (c : K) (hk : KOk c) (hal : c.r.toNat % 16 = 8) (bs : List UInt8)
    (hw8 : window bs 8 8 = Int.toBytes 8 (c.M : Int)) (P0 Qb W : Nat → Int) (s : MachineData)
    (hs : St c bs P0 (ArrCap 4 c.bk Qb (S c).length c.capB) W s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c.n)
    (hr9 : s.regs.r9.toBitVec = c.labA) (hr14 : s.regs.r14.toBitVec = c.ptnA)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level) :
    Eventually (step1 denseProg.toExecutable) (CPost c (vB c))
      ⟨s, chunk052.toExecutable.addrOf 93⟩ := by
  have hkn := S_len c hk
  have hn := hk.nlt
  refine eventually_trans _ _ _ _ (chunk052_eventually' (core_pre c hk bs P0 Qb W s hs hrbx hr9 hr14 hr15)) ?_
  rintro ⟨s1, pc⟩ (h | ⟨hpc, P', hP', hat, h12, h14, h15, hk0⟩)
  · exact .done _ h
  simp only at hpc hat h12 h14 h15
  subst hpc
  rw [tgt1]
  refine memset_frame c hal (inner_bk c P' W (S c).length) (by omega) Qb _ s1 hat.rsp hat.df
    hat.absent hat.mem hat.rdi hat.rsi hat.rdx ?_
  intro s2 e1 e2 hsv e3 e4 e5
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hsv
  have hs2 := (⟨e1, e2, e3.trans hat.rom, e4, hat.bsLen, e5, by rw [f2]; exact hat.rbp⟩ :
    St c _ P' (ArrCap 4 c.bk (fun _ => 0) (S c).length c.capB) W s2)
  refine eventually_trans _ _ _ _ (chunk052_eventually' (core_post c hk bs hs.bsLen hw8 P' W hP' s2 hs2
    (by rw [f3]; exact h12) (by rw [f5]; exact h14) (by rw [f6]; exact h15) hk0)) ?_
  rintro ⟨s3, pc⟩ (h | ⟨hpc, h2, bs', hs3, hl, hr⟩)
  · exact .done _ h
  simp only at hpc hs3 hr
  subst hpc
  rw [vB_eq c (by omega)]
  exact v2_loop c hk hal P' hP' h2 _ 1 bs' W s3 rfl (Nat.le_refl _) (by omega) hs3 hl hr

end Main

open Track4.NautyState in
/-- `bestcell`'s part of `targetcell`, from `L4092ec` (chunk 52, index 93) to the return. -/
theorem targetcell_core {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (b : NaugraphF → Int) (F : Mem 64 → Prop) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (hc : CoreAt t ra rows g gw lab ptn labv ptnv level hint M b F bs vs s)
    (hrom : t.rom = denseImage.romMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hn0 : 0 < n) (hn : n < 1073741824) (hnM : n ≤ 64 * M) (hM0 : 0 < M) (hM : M < 33554432)
    (hlev : level < 2147483648) :
    Eventually (step1 denseProg.toExecutable) (CoreDone t ra rows g gw lab ptn labv ptnv level hint M b F)
      ⟨s, denseProg.toExecutable.addrOf (8974 + 93)⟩ := by
  let c : K := ⟨t, ra, vs, hint, M, n, rows, g, gw, lab, ptn, labv, ptnv, level, b, F⟩
  obtain ⟨hg, hp, ⟨hP0, hP1⟩, ⟨hS0, hS1⟩, ⟨hB0, hB1⟩⟩ := tframe_prop hc.mem fun _ h => cargs_facts h
  have cP := hc.capP
  have cS := hc.capS
  have cB := hc.capB
  have hbP : 0 ≤ b .workperm ∧ b .workperm + 4 * (b .workpermSz).toNat ≤ 2 ^ 47 := by
    rcases hP1 with h | h
    · omega
    · exact h
  have hbS : 0 ≤ b .workset ∧ b .workset + 8 * (b .worksetSz).toNat ≤ 2 ^ 47 := by
    rcases hS1 with h | h
    · omega
    · exact h
  have hbB : 0 ≤ b .bucket ∧ b .bucket + 4 * (b .bucketSz).toNat ≤ 2 ^ 47 := by
    rcases hB1 with h | h
    · omega
    · exact h
  have hk : KOk c := ⟨hn0, hn, hnM, hM0, hM, hlev, hp, hg, by show n ≤ (b .workpermSz).toNat; omega,
    by show M ≤ (b .worksetSz).toNat; omega, by show n + 2 ≤ (b .bucketSz).toNat; omega, hbP, hbS, hbB,
    by show RomCells 8 bitTbl bitsU 64 t.rom; rw [hrom]; exact dense_bitTbl, hc.saved⟩
  have hkn := S_len c hk
  obtain ⟨⟨P0, W, Qb⟩, hm⟩ := tframe_ex (tframe_mono (fun m h => cargs_inner c (S c).length hk.capP hk.capS
    (by have := hk.capB; omega) (by have := hk.bP; omega) (by have := hk.bS; omega)
    (by have := hk.bB; omega) m h) hc.mem)
  have hs : St c bs P0 (ArrCap 4 c.bk Qb (S c).length c.capB) W s :=
    ⟨hc.rsp, hc.df, hc.rom, hc.absent, hc.bsLen, hm, hc.rbp⟩
  rw [← chunk052_addrOf' 93 (by omega)]
  exact core_main c hk hal bs hc.mloc P0 Qb W s hs hc.rbx hc.r9 hc.r14 hc.r15

end Track4.TargetcellCore
