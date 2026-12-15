import Track4.Fn.T3Refine.NcSegs

/-!
# Helpers for the nontrivial cell loop's count part (K4)
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- An in-range value read back from its bytes. -/
theorem nc_ofBytes_nat (k : Nat) {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ (8 * k)) :
    Int.ofBytes (Int.toBytes k v) = v := by
  rw [ofBytes_toBytes, Int.take, Int.emod_eq_of_lt h0 h1]

/-- `movslq` of an `int` cell. -/
theorem nc_sx (x : Int) (h : I32 x) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))) = BitVec.ofInt 64 x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [toInt_sx32 h.1 h.2, BitVec.toInt_ofInt, Int.bmod_def]
  obtain ⟨h1, h2⟩ := h
  split <;> omega

/-- An `int` cell read as a 32-bit value. -/
theorem nc_toInt32 (x : Int) (h : I32 x) :
    (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))).toInt = x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, toInt_ofInt32 h.1 h.2]

/-- A 64-bit register's `ofInt` from an 8-byte cell. -/
theorem nc_ofInt8 (x : Int) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x)) = BitVec.ofInt 64 x :=
  ofInt_ofBytes_toBytes 64 8 rfl x

/-- The low 4 bytes of an 8-byte cell, with a frame (copy of the main-loop agent's `low4`). -/
theorem nc_low4 {m : Mem 64} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ Eq ((Int.toBytes 8 v).At a) ⋆ F) :
    m =⋆ Eq (((Int.toBytes 8 v).take 4).At a) ⋆
      ((Eq (((Int.toBytes 8 v).take 0).At a) ⋆
        Eq (((Int.toBytes 8 v).drop (0 + 4)).At (a + BitVec.ofNat 64 (0 + 4)))) ⋆ F) := by
  obtain ⟨m1, m2, hu, hd, hc, h2⟩ := h
  rw [Track4.eqAt_window _ a 0 4 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length])] at hc
  rw [show a + BitVec.ofNat 64 0 = a by simp, List.drop_zero] at hc
  rw [← Std.ExtHashMap.sep_assoc]; exact ⟨m1, m2, hu, hd, hc, h2⟩

theorem nc_low4_len (v : Int) : ((Int.toBytes 8 v).take 4).length = 4 := by
  simp [Int.toBytes_length]

theorem nc_low4_val (v : Int) :
    BitVec.ofInt 32 (Int.ofBytes ((Int.toBytes 8 v).take 4)) = BitVec.ofInt 32 v := by
  rw [← BitVec.ofInt_ofBytes_take 32 4 rfl, ofBytes_toBytes]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, Int.take]
  rw [Int.emod_emod_of_dvd _ (by decide)]

/-- `cmp` + `je`/`jne` on two small naturals. -/
theorem nc_zf {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == BitVec.zero 64) = decide (a = b) := by
  rw [cond_z64]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this; omega
    simp [h, this]

theorem nc_zero {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.zero 64) = decide (a = 0) := by
  have := nc_zf (a := a) (b := 0) ha (by decide)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at this

/-- `movl %r32, mem` of a 64-bit register holding an `int`. -/
theorem nc_low32 (x : Int) (h : I32 x) : (BitVec.setWidth 32 (BitVec.ofInt 64 x)).toInt = x := by
  have e : (BitVec.ofInt 64 x).setWidth 32 = BitVec.ofInt 32 x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  rw [e, toInt_ofInt32 h.1 h.2]

theorem nc_ofInt_mul8 (x : BitVec 64) :
    BitVec.ofInt 64 (x.toInt * ((8 : Nat) : Int)) = x * BitVec.ofNat 64 8 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]
  rfl

theorem nc_negaddr (X : BitVec 64) (a b : Nat) (hb : b ≤ a) (ha : 8 * a < 2^64) :
    X + BitVec.ofNat 64 (8 * a) + BitVec.ofInt 64 ((-BitVec.ofNat 64 b).toInt * ((8 : Nat) : Int)) =
      X + BitVec.ofNat 64 (8 * (a - b)) := by
  rw [nc_ofInt_mul8, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat]
  have h1 : b % 2^64 = b := Nat.mod_eq_of_lt (by omega)
  have h2 : (8 * a) % 2^64 = 8 * a := Nat.mod_eq_of_lt (by omega)
  have h3 : (8 * (a - b)) % 2^64 = 8 * (a - b) := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3]
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · subst h0; simp; omega
  · rw [Nat.mod_eq_of_lt (show 2^64 - b < 2^64 by omega)]
    have : (2 ^ 64 - b) * 8 % 2 ^ 64 = 2^64 - 8 * b := by omega
    rw [this]; omega

theorem nc_negsucc (a : Nat) (h : 0 < a) (h' : a < 2^63) :
    -BitVec.ofNat 64 a + 1 = -BitVec.ofNat 64 (a - 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2^64 by omega), Nat.mod_eq_of_lt (show a - 1 < 2^64 by omega)]
  omega

theorem nc_neg_zero {a : Nat} (h : a < 2^64) :
    (-BitVec.ofNat 64 a == BitVec.zero 64) = decide (a = 0) := by
  by_cases h0 : a = 0
  · subst h0; rfl
  · have : -BitVec.ofNat 64 a ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_neg, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt h] at this
      omega
    simp only [h0, decide_false]
    simpa [BitVec.zero] using this

theorem nc_addpop (sum : Nat) (x : BitVec 64) (h : sum + 64 < 2^64) :
    x.cpop + BitVec.ofNat 64 sum = BitVec.ofNat 64 (sum + x.cpop.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := BitVec.toNat_cpop_le x
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show sum < 2^64 by omega), Nat.add_comm]

theorem nc_mul (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem nc_add (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]

theorem nc_setb (b : Bool) : (0#64).replaceLow (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 64 b.toNat := by
  cases b <;> rfl
theorem nc_setb' (b : Bool) : (BitVec.setWidth 64 (0#32)).replaceLow (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 64 b.toNat := by
  cases b <;> rfl

theorem nc_succ (j : Nat) : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem nc_pred (j : Nat) (h : 0 < j) (h' : j < 2 ^ 63) : BitVec.ofNat 64 j - 1 = BitVec.ofNat 64 (j - 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem At.ncCongr {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : At t P s fr d) (hr : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df) (hrom : d'.rom = d.rom)
    (hm : d'.dmem = d.dmem) : At t P s fr d' :=
  ⟨hr ▸ h.rsp, hdf ▸ h.df, hrom ▸ h.rom, hm ▸ h.mem, h.fix⟩

theorem ModeRegs.ncCongr {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d d' : MachineData}
    (h : ModeRegs P sp ws fr d)
    (hbx : d'.regs.rbx = d.regs.rbx) (h13 : d'.regs.r13 = d.regs.r13)
    (h15 : d'.regs.r15 = d.regs.r15) (hbp : d'.regs.rbp = d.regs.rbp) : ModeRegs P sp ws fr d' := by
  unfold ModeRegs at *
  rw [hbx, h13, h15, hbp]; exact h

theorem ModeRegs.ncFr {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr fr' : SF → Int} {d : MachineData}
    (h : ModeRegs P sp ws fr d) (hm : fr' .mode = fr .mode) : ModeRegs P sp ws fr' d := by
  unfold ModeRegs at *
  rw [hm]; exact h

theorem MapN.ncCongr {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d d' : MachineData}
    (h : MapN P sp ws fr d) (h12 : d'.regs.r12 = d.regs.r12) (h14 : d'.regs.r14 = d.regs.r14)
    (hbx : d'.regs.rbx = d.regs.rbx) (h13 : d'.regs.r13 = d.regs.r13)
    (h15 : d'.regs.r15 = d.regs.r15) (hbp : d'.regs.rbp = d.regs.rbp) : MapN P sp ws fr d' :=
  ⟨h12 ▸ h.r12, h14 ▸ h.r14, h.mode.ncCongr hbx h13 h15 hbp⟩

theorem MapN.ncFr {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr fr' : SF → Int} {d : MachineData}
    (h : MapN P sp ws fr d) (hm : fr' .mode = fr .mode) : MapN P sp ws fr' d :=
  ⟨h.r12, h.r14, h.mode.ncFr hm⟩

/-- What the count part's blocks keep: the registers but `rax`, `rcx`, `rdx`, `rsi` and the
status, memory, `rom`, `df`. -/
def NcKeep (d d' : MachineData) : Prop :=
  d'.regs.rdi = d.regs.rdi ∧ d'.regs.rsp = d.regs.rsp ∧ d'.regs.r8 = d.regs.r8 ∧
    d'.regs.r9 = d.regs.r9 ∧ d'.regs.r10 = d.regs.r10 ∧ d'.regs.r11 = d.regs.r11 ∧
    d'.regs.r12 = d.regs.r12 ∧ d'.regs.r13 = d.regs.r13 ∧ d'.regs.r14 = d.regs.r14 ∧
    d'.regs.r15 = d.regs.r15 ∧ d'.regs.rbx = d.regs.rbx ∧ d'.regs.rbp = d.regs.rbp ∧
    d'.dmem = d.dmem ∧ d'.rom = d.rom ∧ d'.df = d.df

theorem NcKeep.refl (d : MachineData) : NcKeep d d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem NcKeep.trans {d1 d2 d3 : MachineData} (h1 : NcKeep d1 d2) (h2 : NcKeep d2 d3) : NcKeep d1 d3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem NcKeep.at {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : NcKeep d d') (ha : At t P s fr d) : At t P s fr d' :=
  ha.ncCongr h.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem NcKeep.mapN {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d d' : MachineData}
    (h : NcKeep d d') (hN : MapN P sp ws fr d) : MapN P sp ws fr d' :=
  hN.ncCongr h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1

/-- `NcKeep` without `r10`, `r11` and memory. -/
def NcKeepR (d d' : MachineData) : Prop :=
  d'.regs.rdi = d.regs.rdi ∧ d'.regs.rsp = d.regs.rsp ∧ d'.regs.r8 = d.regs.r8 ∧
    d'.regs.r9 = d.regs.r9 ∧ d'.regs.r12 = d.regs.r12 ∧ d'.regs.r13 = d.regs.r13 ∧
    d'.regs.r14 = d.regs.r14 ∧ d'.regs.r15 = d.regs.r15 ∧ d'.regs.rbx = d.regs.rbx ∧
    d'.regs.rbp = d.regs.rbp ∧ d'.rom = d.rom ∧ d'.df = d.df

theorem NcKeepR.refl (d : MachineData) : NcKeepR d d :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem NcKeepR.trans {d1 d2 d3 : MachineData} (h1 : NcKeepR d1 d2) (h2 : NcKeepR d2 d3) :
    NcKeepR d1 d3 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12⟩

theorem NcKeep.toR {d d' : MachineData} (h : NcKeep d d') : NcKeepR d d' := by
  obtain ⟨a1, a2, a3, a4, _, _, a7, a8, a9, a10, a11, a12, _, a14, a15⟩ := h
  exact ⟨a1, a2, a3, a4, a7, a8, a9, a10, a11, a12, a14, a15⟩

theorem NcKeepR.mapN {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d d' : MachineData}
    (h : NcKeepR d d') (hN : MapN P sp ws fr d) : MapN P sp ws fr d' := by
  obtain ⟨_, _, _, _, a5, a6, a7, a8, a9, a10, _, _⟩ := h
  exact hN.ncCongr a5 a7 a9 a6 a8 a10

theorem NcKeepR.at {t : MachineData} {P : TP} {s s' : St} {fr : SF → Int} {d d' : MachineData}
    (h : NcKeepR d d') (ha : At t P s fr d) (hm : d'.dmem =⋆ Body P s' fr) : At t P s' fr d' :=
  ⟨h.2.1 ▸ ha.rsp, h.2.2.2.2.2.2.2.2.2.2.2 ▸ ha.df, h.2.2.2.2.2.2.2.2.2.2.1 ▸ ha.rom, hm, ha.fix⟩

theorem nc_low32n {c : Nat} (h : c < 2 ^ 31) : (BitVec.setWidth 32 (BitVec.ofNat 64 c)).toInt = c := by
  rw [setWidth32_ofNat, toInt_ofNat32 h]

/-- `incl` of a small `int` cell. -/
theorem nc_inc32 (x : Int) (h0 : 0 ≤ x) (h1 : x < 2147483647) :
    (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) + 1).toInt = x + 1 := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  rw [show (1 : BitVec 32) = BitVec.ofInt 32 1 from rfl, ← BitVec.ofInt_add, toInt_ofInt32 (by omega) (by omega)]

end Track3.Refine
