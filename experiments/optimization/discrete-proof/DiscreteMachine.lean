import Kraken.Tactics
import DiscreteProgram

namespace DiscreteMachine

open Std

local instance : Kraken.WellFormedLayout program := layout

abbrev exe := program.toExecutable
abbrev At (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 exe) P ⟨s, exe.addrOf pc⟩

private theorem branch {k dest : Nat} {label : String} {cc : CondCode}
    (s : MachineData) {P : MachineState → Prop}
    (op : program[k]? = some (.instr (.regular .W64 .W64 (.jcc cc label))))
    (atLabel : program.findIdx? (·.isLabel label) = some dest)
    (go : At (if cc.interp s.status then dest else k+1) s P) : At k s P := by
  unfold At
  apply step_at op
  letI := exe.labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! label⟩ else .done ⟨s, exe.addrOf (k+1)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf atLabel)]
  cases h : cc.interp s.status <;>
    simpa only [h, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, At] using go

private theorem cmpIndex (s : MachineData) (i n : Nat) (hi : i ≤ n) (hn : n < 2^31)
    (a : s.regs.rax = UInt64.ofNat i) (r : s.regs.r10 = UInt64.ofNat n) :
    At 6 s fun t => t.pc = exe.addrOf (if i = n then 16 else 8) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem ∧ t.data.df = s.df := by
  unfold At
  sym => kstep 1; tactic =>
  apply branch (cc := .z) (label := "L24") _ rfl (dest := 16) rfl
  apply Eventually.done
  refine ⟨?_, rfl, rfl, rfl⟩
  have eq : BitVec.ofNat 32 i = BitVec.ofNat 32 n ↔ i = n := by
    constructor
    · intro h
      simpa [Nat.mod_eq_of_lt (by omega : i < 2^32),
        Nat.mod_eq_of_lt (by omega : n < 2^32)] using congrArg BitVec.toNat h
    · rintro rfl; rfl
  simp (config := {zetaDelta := true}) [CondCode.interp, Nat.shiftRight_zero,
    a, r, Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have sub0 (x y : BitVec 32) : x - y = 0#32 ↔ x = y := by bv_decide
  simp only [sub0, eq]

def indexed (base : UInt64) (i : Nat) : BitVec 64 :=
  base.toBitVec + BitVec.ofNat 64 i * 4

def orbitWrite (μ : DataMem) (base : UInt64) (i : Nat) : DataMem :=
  Mem.storeInt μ (indexed base i) 4 (i : Int)

private theorem writeOrbit (s : MachineData) (i : Nat) (hi : i+1 < 2^31)
    (a : s.regs.rax = UInt64.ofNat i)
    (part : Mem.loadInt s.dmem (indexed s.regs.rdx i) 4 = some 0)
    (slot : ∃ x, Mem.loadInt s.dmem (indexed s.regs.rcx i) 4 = some x) :
    At 8 s fun t => t.pc = exe.addrOf 5 ∧
      t.data.regs = {s.regs with rax := UInt64.ofNat (i+1)} ∧
      t.data.dmem = orbitWrite s.dmem s.regs.rcx i ∧ t.data.df = s.df := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      have ai : s.regs.rax.toBitVec = BitVec.ofNat 64 i := by rw [a]; rfl
      have addr : s.regs.rdx.toBitVec + BitVec.ofNat 64 i * BitVec.ofInt 64 ((4 : Nat) : Int) +
          BitVec.ofInt 64 (Int64.toInt 0) = indexed s.regs.rdx i := by
        change (_ + _ * 4#64) + 0#64 = _
        exact BitVec.add_zero _
      simp only [address_size, BitVec.setWidth_eq, BitVec.ofInt_mul, BitVec.ofInt_toInt,
        BitVec.ofNat_uInt64ToNat, ai, addr, MachineData.load, Width.bytes, part,
        Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      apply branch (k := 9) (cc := .nz) (label := "L1a") _ rfl (dest := 13) rfl
      change At 10 _ _
      unfold At
      sym =>
        kstep 1
        tactic =>
          obtain ⟨x, hx⟩ := slot
          have addr' : s.regs.rcx.toBitVec + BitVec.ofNat 64 i * BitVec.ofInt 64 ((4 : Nat) : Int) +
              BitVec.ofInt 64 (Int64.toInt 0) = indexed s.regs.rcx i := by
            change (_ + _ * 4#64) + 0#64 = _
            exact BitVec.add_zero _
          simp only [address_size, BitVec.setWidth_eq, BitVec.ofInt_mul, BitVec.ofInt_toInt,
            BitVec.ofNat_uInt64ToNat, ai, addr', MachineData.store, Width.bytes, hx,
            Kraken.Effects.All_require_write_access, Kraken.Effects.All]
          sym => kstep 2; tactic =>
            apply Eventually.done
            refine ⟨rfl, ?_, ?_, rfl⟩
            · simp (config := {zetaDelta := true}) [a, Nat.mod_eq_of_lt (by omega : i < 2^64)]
              rfl
            · have pos : (BitVec.ofNat 32 i).toInt = (i : Int) := by
                change (BitVec.ofInt 32 (i : Int)).toInt = (i : Int)
                apply BitVec.toInt_ofInt_eq_self <;> omega
              simp [orbitWrite, a, Nat.mod_eq_of_lt (by omega : i < 2^64), pos]

def orbitMemory (base : UInt64) (initial : DataMem) : Nat → DataMem
  | 0 => initial
  | i+1 => orbitWrite (orbitMemory base initial i) base i

structure ScanImage (s : MachineData) (n : Nat) : Prop where
  ptn : ∀ i < n, Mem.loadInt (orbitMemory s.regs.rcx s.dmem i) (indexed s.regs.rdx i) 4 = some 0
  slot : ∀ i < n, ∃ x, Mem.loadInt (orbitMemory s.regs.rcx s.dmem i) (indexed s.regs.rcx i) 4 = some x

private theorem scan (s : MachineData) (n i : Nat) (hn : n < 2^31) (hi : i ≤ n)
    (im : ScanImage s n) (t : MachineData)
    (regs : t.regs = {s.regs with rax := UInt64.ofNat i, r10 := UInt64.ofNat n})
    (mem : t.dmem = orbitMemory s.regs.rcx s.dmem i) (df : t.df = s.df) :
    At 5 t fun u => u.pc = exe.addrOf 16 ∧
      u.data.regs = {s.regs with rax := UInt64.ofNat n, r10 := UInt64.ofNat n} ∧
      u.data.dmem = orbitMemory s.regs.rcx s.dmem n ∧ u.data.df = s.df := by
  rw [show At 5 t = At 6 t from rfl]
  refine eventually_trans _ _ _ _ (cmpIndex t i n hi hn (by rw [regs]) (by rw [regs])) ?_
  rintro ⟨u,pc⟩ ⟨rfl, ur, um, ud⟩
  by_cases ei : i = n
  · subst i
    exact Eventually.done _ ⟨by simp, ur.trans regs, um.trans mem, ud.trans df⟩
  · simp only [ite_eq_right ei]
    have hlt : i < n := by omega
    refine eventually_trans _ _ _ _ (writeOrbit u i (by omega)
      (by rw [ur, regs])
      (by rw [um, mem, ur, regs]; exact im.ptn _ hlt)
      (by rw [um, mem, ur, regs]; exact im.slot _ hlt)) ?_
    rintro ⟨v,pc⟩ ⟨rfl, vr, vm, vd⟩
    exact scan s n (i+1) hn (by omega) im v
      (by rw [vr, ur, regs]) (by rw [vm, um, mem, ur, regs]; rfl) (vd.trans (ud.trans df))
termination_by n - i

private theorem entry (s : MachineData) (n : Nat) (hn : n < 2^31)
    (stack : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 16) 4 = some (n : Int)) :
    At 3 s fun t => t.pc = exe.addrOf 5 ∧
      t.data.regs = {s.regs with rax := 0, r10 := UInt64.ofNat n} ∧
      t.data.dmem = s.dmem ∧ t.data.df = s.df := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      change Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 16#64) 4 = some (n : Int) at stack
      simp only [address_size, BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
        show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero,
        MachineData.load, Width.bytes, stack, Kraken.Effects.All_require_read_access,
        Kraken.Effects.All]
      sym => kstep 1; tactic =>
        apply Eventually.done
        refine ⟨rfl, ?_, rfl, rfl⟩
        have h : (BitVec.ofInt 32 (n : Int)).signExtend 64 = BitVec.ofNat 64 n := by
          rw [BitVec.signExtend_eq_setWidth_of_msb_false]
          · change (BitVec.ofNat 32 n).setWidth 64 = _
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : n < 2^32)]
          · change (BitVec.ofNat 32 n).msb = false
            simp [BitVec.msb_eq_toNat, Nat.mod_eq_of_lt (by omega : n < 2^32)]
            omega
        change (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n at h
        simp (config := {zetaDelta := true}) [h]
        rfl

theorem partition_scan (s : MachineData) (n : Nat) (hn : n < 2^31)
    (stack : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 16) 4 = some (n : Int))
    (im : ScanImage s n) :
    At 2 s fun t => t.pc = exe.addrOf 16 ∧
      t.data.regs = {s.regs with rax := UInt64.ofNat n, r10 := UInt64.ofNat n} ∧
      t.data.dmem = orbitMemory s.regs.rcx s.dmem n ∧ t.data.df = s.df := by
  rw [show At 2 s = At 3 s from rfl]
  refine eventually_trans _ _ _ _ (entry s n hn stack) ?_
  rintro ⟨t,pc⟩ ⟨rfl, tr, tm, df⟩
  exact scan s n 0 hn (Nat.zero_le _) im t tr tm df

def statsFields (n : Nat) : List (Nat × Nat × Int) :=
  [(12, 4, n), (16, 4, 0), (20, 4, 0), (24, 8, 1),
   (32, 8, 0), (40, 4, 1), (48, 8, 0), (56, 8, 1)]

def writeFields (base : BitVec 64) (μ : DataMem) : List (Nat × Nat × Int) → DataMem
  | [] => μ
  | (offset, size, value) :: fields =>
    writeFields base (Mem.storeInt μ (base + BitVec.ofNat 64 offset) size value) fields

def fieldsPresent (base : BitVec 64) (μ : DataMem) : List (Nat × Nat × Int) → Prop
  | [] => True
  | (offset, size, value) :: fields =>
    (∃ x, Mem.loadInt μ (base + BitVec.ofNat 64 offset) size = some x) ∧
    fieldsPresent base (Mem.storeInt μ (base + BitVec.ofNat 64 offset) size value) fields

local macro "step_stats " off:num h:term " then " rest:tacticSeq : tactic =>
  `(tactic| sym => kstep 1; tactic =>
    simp only [address_size, BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 (Int64.toInt $off) = BitVec.ofNat 64 $off from rfl,
      MachineData.store, Width.bytes, Kraken.Effects.All_require_write_access, ($h),
      Kraken.Effects.All]
    · $rest)

theorem stats_write (s : MachineData) (n : Nat) (hn : n < 2^31)
    (r : s.regs.r10 = UInt64.ofNat n)
    (ready : fieldsPresent s.regs.r9.toBitVec s.dmem (statsFields n)) :
    At 16 s fun t => t.pc = exe.addrOf 25 ∧ t.data.regs = s.regs ∧
      t.data.dmem = writeFields s.regs.r9.toBitVec s.dmem (statsFields n) ∧ t.data.df = s.df := by
  rw [show At 16 s = At 17 s from rfl]
  unfold At
  simp only [statsFields, fieldsPresent] at ready
  rcases ready with ⟨⟨v1,h1⟩, ⟨v2,h2⟩, ⟨v3,h3⟩, ⟨v4,h4⟩, ⟨v5,h5⟩, ⟨v6,h6⟩, ⟨v7,h7⟩, ⟨v8,h8⟩, _⟩
  have pos : (BitVec.ofNat 32 n).toInt = (n : Int) := by
    change (BitVec.ofInt 32 (n : Int)).toInt = (n : Int)
    apply BitVec.toInt_ofInt_eq_self <;> omega
  have pos' : (BitVec.ofNat 32 s.regs.r10.toNat).toInt = (n : Int) := by
    simp [r, Nat.mod_eq_of_lt (by omega : n < 2^64), pos]
  step_stats 12 h1 then
    simp only [pos']
    step_stats 16 h2 then
      step_stats 20 h3 then
        step_stats 24 h4 then
          step_stats 32 h5 then
            step_stats 40 h6 then
              step_stats 48 h7 then
                step_stats 56 h8 then
                  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

/-- Execution from the linked entry to the first instruction after the root
statistics writes, with exact memory effects and unchanged direction flag. -/
theorem discrete_prefix (s : MachineData) (n : Nat) (hn : n < 2^31)
    (stack : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 16) 4 = some (n : Int))
    (im : ScanImage s n)
    (ready : fieldsPresent s.regs.r9.toBitVec (orbitMemory s.regs.rcx s.dmem n) (statsFields n)) :
    At 2 s fun t => t.pc = exe.addrOf 25 ∧
      t.data.regs = {s.regs with rax := UInt64.ofNat n, r10 := UInt64.ofNat n} ∧
      t.data.dmem = writeFields s.regs.r9.toBitVec (orbitMemory s.regs.rcx s.dmem n) (statsFields n) ∧
      t.data.df = s.df := by
  refine eventually_trans _ _ _ _ (partition_scan s n hn stack im) ?_
  rintro ⟨t,pc⟩ ⟨rfl, tr, tm, td⟩
  refine eventually_weaken _ _ _ _ ?_ (stats_write t n hn
    (by rw [tr]) (by rw [tr, tm]; exact ready))
  rintro ⟨u,pc⟩ ⟨rfl, ur, um, ud⟩
  exact ⟨rfl, ur.trans tr, by rw [um, tm, tr], ud.trans td⟩

/-- The accessed bytes are disjoint, including in the presence of address wrapping. -/
def ByteDisjoint (a : BitVec 64) (m : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ i < m, ∀ j < n, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

theorem load_store_other (μ : DataMem) (a b : BitVec 64) (m n : Nat) (v : Int)
    (sep : ByteDisjoint a m b n) :
    Mem.loadInt (Mem.storeInt μ b n v) a m = Mem.loadInt μ a m := by
  unfold Mem.loadInt Mem.loadBytes
  congr 2
  apply List.map_congr_left
  intro i hi
  have ni : a + BitVec.ofNat 64 i ∉ (Int.toBytes n v).At b := by
    rw [mem_At_iff]
    rintro ⟨j, hj, e⟩
    exact sep i (List.mem_range.mp hi) j (by simpa [Int.toBytes_length] using hj) e
  simp only [Mem.storeInt, Mem.storeBytes, ExtHashMap.union_eq, ExtHashMap.get?_eq_getElem?,
    ExtHashMap.getElem?_union_of_not_mem_right ni]

theorem load_store_same (μ : DataMem) (a : BitVec 64) (n : Nat) (v : Int) (hn : n ≤ 2^64)
    (hv : 0 ≤ v) (hfit : v < (2 : Int)^(8*n)) :
    Mem.loadInt (Mem.storeInt μ a n v) a n = some v := by
  unfold Mem.loadInt Mem.loadBytes
  have hm : (List.range n).map (fun i => (Mem.storeInt μ a n v).get? (a + BitVec.ofNat 64 i)) =
      (Int.toBytes n v).map some := by
    apply List.ext_getElem
    · simp [Int.toBytes_length]
    · intro i hi hj
      have ilt : i < n := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, Mem.storeInt, Mem.storeBytes, ExtHashMap.union_eq]
      rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.getElem?_union]
      have h := get?_At_idx (Int.toBytes n v) a i (by omega) (by simpa [Int.toBytes_length])
      rw [ExtHashMap.get?_eq_getElem?, List.getElem?_eq_getElem (by simpa [Int.toBytes_length] using ilt)] at h
      rw [h]
      rfl
  rw [hm]
  have hm' (xs : List UInt8) : (xs.map some).mapM (m := Option) id = some xs := by
    induction xs <;> simp_all
  rw [hm']
  simp [ofBytes_toBytes, Int.take, Int.emod_eq_of_lt hv hfit]

theorem orbit_framed (μ : DataMem) (base : UInt64) (n : Nat) (a : BitVec 64) (w : Nat)
    (sep : ∀ j < n, ByteDisjoint a w (indexed base j) 4) :
    Mem.loadInt (orbitMemory base μ n) a w = Mem.loadInt μ a w := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [orbitMemory, orbitWrite, load_store_other _ _ _ _ _ _ (sep _ (by omega))]
    exact ih (fun k hk => sep k (by omega))

private theorem indexed_separate (base : UInt64) (i j : Nat)
    (hi : i < 2^31) (hj : j < 2^31) (ne : i ≠ j) :
    ByteDisjoint (indexed base i) 4 (indexed base j) 4 := by
  intro k hk l hl h
  unfold indexed at h
  simp only [BitVec.add_assoc] at h
  have h' := congrArg (fun addr : BitVec 64 => (addr - base.toBitVec).toNat) h
  simp only [BitVec.add_comm base.toBitVec, BitVec.add_sub_cancel, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, BitVec.reduceToNat,
    Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : j < 2^64),
    Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega : l < 2^64),
    Nat.mod_eq_of_lt (by omega : i * 4 < 2^64), Nat.mod_eq_of_lt (by omega : j * 4 < 2^64),
    Nat.mod_eq_of_lt (by omega : i * 4 + k < 2^64),
    Nat.mod_eq_of_lt (by omega : j * 4 + l < 2^64)] at h'
  omega

theorem orbit_value (μ : DataMem) (base : UInt64) (n i : Nat) (hi : i < n) (hn : n < 2^31) :
    Mem.loadInt (orbitMemory base μ n) (indexed base i) 4 = some (i : Int) := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [orbitMemory, orbitWrite]
    by_cases e : i = j
    · subst i
      apply load_store_same <;> omega
    · rw [load_store_other _ _ _ _ _ _ (indexed_separate base i j (by omega) (by omega) e)]
      exact ih (by omega) (by omega)

theorem scanImage_of_disjoint (s : MachineData) (n : Nat) (hn : n < 2^31)
    (ptn : ∀ i < n, Mem.loadInt s.dmem (indexed s.regs.rdx i) 4 = some 0)
    (slots : ∀ i < n, ∃ x, Mem.loadInt s.dmem (indexed s.regs.rcx i) 4 = some x)
    (sep : ∀ i < n, ∀ j < n, ByteDisjoint (indexed s.regs.rdx i) 4 (indexed s.regs.rcx j) 4) :
    ScanImage s n := by
  constructor
  · intro i hi
    rw [orbit_framed _ _ _ _ _ (fun j hj => sep i hi j (by omega))]
    exact ptn i hi
  · intro i hi
    rw [orbit_framed _ _ _ _ _ (fun j hj => indexed_separate s.regs.rcx i j
      (by omega) (by omega) (by omega))]
    exact slots i hi

theorem fields_framed (μ : DataMem) (base : BitVec 64) (fields : List (Nat × Nat × Int))
    (a : BitVec 64) (w : Nat)
    (sep : ∀ f ∈ fields, ByteDisjoint a w (base + .ofNat 64 f.1) f.2.1) :
    Mem.loadInt (writeFields base μ fields) a w = Mem.loadInt μ a w := by
  induction fields generalizing μ with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨off, sz, value⟩
    rw [writeFields, ih _ (fun g hg => sep g (.tail _ hg)),
      load_store_other _ _ _ _ _ _ (sep _ (.head _))]

def SeparateFields (base : BitVec 64) (fields : List (Nat × Nat × Int)) : Prop :=
  fields.Pairwise fun a b => ByteDisjoint (base + .ofNat 64 a.1) a.2.1
    (base + .ofNat 64 b.1) b.2.1

private theorem disjoint_symm {a b : BitVec 64} {w v : Nat}
    (h : ByteDisjoint a w b v) : ByteDisjoint b v a w :=
  fun i hi j hj eq => h j hj i hi eq.symm

private theorem separated_offsets (base : BitVec 64) (a b aw bw : Nat)
    (le : a + aw ≤ b) (hi : b + bw ≤ 2^64) :
    ByteDisjoint (base + .ofNat 64 a) aw (base + .ofNat 64 b) bw := by
  intro i ii j jj eq
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have h := congrArg (fun addr : BitVec 64 => (addr - base).toNat) eq
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a + i < 2^64),
    Nat.mod_eq_of_lt (by omega : b + j < 2^64)] at h
  omega

private theorem statsSeparated (base : BitVec 64) (n : Nat) : SeparateFields base (statsFields n) := by
  simp only [SeparateFields, statsFields, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
  repeat' apply And.intro
  all_goals first
    | exact List.Pairwise.nil
    | intro f h
      repeat' first | (subst f; apply separated_offsets <;> decide)
                    | rcases h with e | h

theorem fieldsPresent_of_initial (μ : DataMem) (base : BitVec 64) (fields : List (Nat × Nat × Int))
    (sep : SeparateFields base fields)
    (present : ∀ f ∈ fields, ∃ x, Mem.loadInt μ (base + .ofNat 64 f.1) f.2.1 = some x) :
    fieldsPresent base μ fields := by
  induction fields generalizing μ with
  | nil => trivial
  | cons f fs ih =>
    rcases f with ⟨off, sz, value⟩
    rcases List.pairwise_cons.mp sep with ⟨other, tail⟩
    rw [fieldsPresent]
    refine ⟨present (off, sz, value) List.mem_cons_self,
      ih (Mem.storeInt μ (base + BitVec.ofNat 64 off) sz value) tail ?_⟩
    intro g hg
    change ∃ x, Mem.loadInt (Mem.storeInt μ (base + BitVec.ofNat 64 off) sz value)
      (base + BitVec.ofNat 64 g.1) g.2.1 = some x
    rw [load_store_other _ _ _ _ _ _ (disjoint_symm (other g hg))]
    exact present g (.tail _ hg)

theorem field_value (μ : DataMem) (base : BitVec 64) (fields : List (Nat × Nat × Int))
    (sep : SeparateFields base fields) {f : Nat × Nat × Int} (hf : f ∈ fields)
    (size : f.2.1 ≤ 2^64) (nonneg : 0 ≤ f.2.2) (fits : f.2.2 < (2 : Int)^(8*f.2.1)) :
    Mem.loadInt (writeFields base μ fields) (base + .ofNat 64 f.1) f.2.1 = some f.2.2 := by
  induction fields generalizing μ with
  | nil => simp at hf
  | cons g gs ih =>
    rcases g with ⟨off, sz, value⟩
    rcases List.pairwise_cons.mp sep with ⟨other, tail⟩
    rcases List.mem_cons.mp hf with rfl | rest
    · rw [writeFields, fields_framed _ _ _ _ _ other]
      exact load_store_same _ _ _ _ size nonneg fits
    · exact ih _ tail rest

/-- Initial bytes required by the linked prefix, with disjoint orbit and
statistics writes and a zero-filled partition. Addresses are modulo 2^64. -/
structure EntryImage (s : MachineData) (n : Nat) : Prop where
  stack : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 16) 4 = some (n : Int)
  ptn : ∀ i < n, Mem.loadInt s.dmem (indexed s.regs.rdx i) 4 = some 0
  orbit : ∀ i < n, ∃ x, Mem.loadInt s.dmem (indexed s.regs.rcx i) 4 = some x
  stats : ∀ f ∈ statsFields n, ∃ x,
    Mem.loadInt s.dmem (s.regs.r9.toBitVec + .ofNat 64 f.1) f.2.1 = some x
  partitionOrbit : ∀ i < n, ∀ j < n,
    ByteDisjoint (indexed s.regs.rdx i) 4 (indexed s.regs.rcx j) 4
  statsOrbit : ∀ f ∈ statsFields n, ∀ j < n,
    ByteDisjoint (s.regs.r9.toBitVec + .ofNat 64 f.1) f.2.1 (indexed s.regs.rcx j) 4

private theorem stats_value (μ : DataMem) (base : BitVec 64) (n : Nat) (hn : n < 2^31)
    {f : Nat × Nat × Int} (hf : f ∈ statsFields n) :
    Mem.loadInt (writeFields base μ (statsFields n)) (base + .ofNat 64 f.1) f.2.1 = some f.2.2 := by
  apply field_value _ _ _ (statsSeparated base n) hf <;>
    simp only [statsFields, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.snd, Prod.fst] <;> omega

/-- In each successful execution, load back the singleton orbits and exact
root statistics, and preserve every caller load disjoint from the writes. -/
theorem linked_discrete_prefix (s : MachineData) (n : Nat) (hn : n < 2^31) (im : EntryImage s n) :
    At 2 s fun t => t.pc = exe.addrOf 25 ∧
      t.data.regs = {s.regs with rax := UInt64.ofNat n, r10 := UInt64.ofNat n} ∧ t.data.df = s.df ∧
      (∀ i < n, Mem.loadInt t.data.dmem (indexed s.regs.rcx i) 4 = some (i : Int)) ∧
      (∀ f ∈ statsFields n,
        Mem.loadInt t.data.dmem (s.regs.r9.toBitVec + .ofNat 64 f.1) f.2.1 = some f.2.2) ∧
      (∀ a w, (∀ i < n, ByteDisjoint a w (indexed s.regs.rcx i) 4) →
        (∀ f ∈ statsFields n, ByteDisjoint a w (s.regs.r9.toBitVec + .ofNat 64 f.1) f.2.1) →
        Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w) := by
  have ready := fieldsPresent_of_initial (orbitMemory s.regs.rcx s.dmem n) s.regs.r9.toBitVec
    (statsFields n) (statsSeparated _ n) (by
      intro f hf
      rw [orbit_framed _ _ _ _ _ (im.statsOrbit f hf)]
      exact im.stats f hf)
  refine eventually_weaken _ _ _ _ ?_
    (discrete_prefix s n hn im.stack (scanImage_of_disjoint s n hn im.ptn im.orbit im.partitionOrbit) ready)
  rintro ⟨t,pc⟩ ⟨rfl, regs, mem, df⟩
  refine ⟨rfl, regs, df, ?_, ?_, ?_⟩
  · intro i hi
    rw [mem, fields_framed _ _ _ _ _ (fun f hf => disjoint_symm (im.statsOrbit f hf i hi))]
    exact orbit_value _ _ n i hi hn
  · intro f hf
    rw [mem]
    exact stats_value _ _ n hn hf
  · intro a w orbits stats
    rw [mem, fields_framed _ _ _ _ _ stats, orbit_framed _ _ _ _ _ orbits]

end DiscreteMachine
