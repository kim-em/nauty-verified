import Track4.Sp.Fn.Sortints.Entry

/-!
# `sortints`: `L408343`, the insertion sort of a segment of length `≤ 10`

Port of `Sortindirect/Ins.lean`. The outer loop `L408360` (`edx = i`, pass `i + 1` of the
model's `insStep` with the identity keys `Yid`) has its inner loop fully unrolled into 9
levels; level `ℓ` compares `x[i - ℓ]` with the key `ecx = x[i + 1]` and either stores the key at
the hole (via `L408453`, idx 318) or moves `x[i - ℓ]` up one place. Level `ℓ` of the machine is
the model's `shift` at `j = i + 1 - ℓ`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortints

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC
open Track4.Sp.Fn.Sortindirect (x_load x_store ld32 addrD sw32_ofNat z32 z0 vb_set add4 shift_succ
  shift_zero outer_mem ss32 zx32 ofNat64_toNat)

/-- Registers common to the whole insertion loop. -/
def ICm (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i : Nat) (s : MachineData) : Prop :=
  s.regs.r15.toBitVec = P.p + BitVec.ofNat 64 (4 * s0) ∧
    s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 (nn - 1) ∧
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length ∧
    s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 i

/-- At `L408360` (start of pass `i + 1`). -/
def ILoop (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i : Nat) (x : Array Nat)
    (s : MachineData) : Prop :=
  ∃ A L, Base P x A L s ∧ StkOk P.p A L rest ∧ ICm P s0 nn rest i s ∧
    s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + i))

/-- At a level of the unrolled inner loop (`ecx = key`). -/
def ILv (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key : Nat) (x : Array Nat)
    (s : MachineData) : Prop :=
  ∃ A L, Base P x A L s ∧ StkOk P.p A L rest ∧ ICm P s0 nn rest i s ∧
    s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + i + 1)) ∧
    s.regs.rax.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + i)) ∧
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 key

/-- At `L408453` (store the key at the hole `res.2`). -/
def ITl (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key : Nat) (res : Array Nat × Nat)
    (s : MachineData) : Prop :=
  ∃ A L, Base P res.1 A L s ∧ StkOk P.p A L rest ∧ ICm P s0 nn rest i s ∧
    s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + i + 1)) ∧
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 key ∧
    s.regs.rsi.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + res.2))

theorem swi (v : Nat) (h : v < 2 ^ 31) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 v))).toInt = (v : Int) := by
  rw [ss32, Track4.Search.Othernode.toInt32_ofNat h]

/-- The entries of the segment at a cut point are `int`s. -/
theorem out_vals {P : Par} (hok : P.Ok) {a : Array Nat} {stk : List (Nat × Nat)} (h : P.Out a stk) :
    ∀ i, P.start ≤ i → i < P.start + P.len → a[i]! < 2 ^ 31 := by
  intro i hi1 hi2
  obtain ⟨r, hr1, hr2, e⟩ := outer_mem hok.1 h i hi1 hi2
  rw [e]
  exact hok.2.2.1 r hr1 hr2

theorem shift_props (y : Array Nat) (s key N nn : Nat) : ∀ (j : Nat) (x : Array Nat), j < nn →
    (∀ k, s ≤ k → k < s + nn → x[k]! < N) →
    (NautyVerified.Spec.SortC.shift y s key j x).1.size = x.size ∧
      (NautyVerified.Spec.SortC.shift y s key j x).2 ≤ j ∧
      (∀ k, s ≤ k → k < s + nn → (NautyVerified.Spec.SortC.shift y s key j x).1[k]! < N) := by
  intro j
  induction j with
  | zero => intro x _ hv; exact ⟨rfl, Nat.le_refl _, hv⟩
  | succ j ih =>
    intro x hj hv
    rw [shift_succ]
    split
    · exact ⟨rfl, Nat.le_refl _, hv⟩
    · obtain ⟨h1, h2, h3⟩ := ih (x.set! (s + j + 1) x[s + j]!) (by omega)
        (vb_set hv _ _ (hv _ (by omega) (by omega)))
      refine ⟨by rw [h1]; simp, by omega, h3⟩

section Blocks
variable [WellFormedLayout sortintsProg]

set_option maxHeartbeats 400000 in
/-- `L408590` (idx 416): the hole reached position 0. -/
theorem ins_z (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key : Nat)
    (x : Array Nat) (s : MachineData) (h : ILv P s0 nn rest i key x s) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
        ITl P s0 nn rest i key (x, 0) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 416⟩ := by
  obtain ⟨A, L, hb, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩ := h
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  exact .done _ ⟨rfl, A, L, hb, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx, by simpa using h15⟩


set_option maxHeartbeats 2000000 in
/-- Level 2 (`idx 270`): `x[i-2]` against the key. -/
theorem ins_lv2 (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 2 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) →
      ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key j x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 277⟩) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
        ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 270⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax,
    hcx⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hv0 : x[s0 + j]! < 2 ^ 31 := hvb (s0 + j) (by omega) (by omega)
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0 + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hax, address_size]
      rw [show Int64.toInt (-8) = -8 from rfl]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-4) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  sym => kstep 1; tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 key - BitVec.ofNat 32 x[s0 + j]! := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hle : (st.sf == st.of) = decide (x[s0 + j]! ≤ key) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hv]
    rw [cond_ge32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hv0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, yid_get hv0]
  by_cases hc : x[s0 + j]! ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hmem⟩,
      hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx, by simp only [Nat.add_assoc]⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + j + 1) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by
        simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          ofNat64_toNat, hax, address_size, Int64.reduceToInt]
        exact addrD _ _ _ _ (by omega))
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [Int64.reduceToInt, address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, hax]
    rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-4) =
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm, swi _ hv0]
    have hm2 := x_store hmem (j := s0 + j + 1) (by omega) (by omega) x[s0 + j]!
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 i - BitVec.ofNat 32 2 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        BitVec.ofNat_toNat, hdx]
    clear_value v
    subst hv
    sym => kstep 1; tactic =>
    simp only [z32 i 2 (by omega) (by omega)]
    have hsz : (x.set! (s0 + j + 1) x[s0 + j]!).size = P.X.size := by simp [hx]
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! hv0
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 2) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩
    · have hd : decide (i = 2) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩


set_option maxHeartbeats 2000000 in
/-- Level 3 (`idx 277`): `x[i-3]` against the key. -/
theorem ins_lv3 (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 3 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) →
      ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key j x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 284⟩) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
        ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 277⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax,
    hcx⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hv0 : x[s0 + j]! < 2 ^ 31 := hvb (s0 + j) (by omega) (by omega)
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0 + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hax, address_size]
      rw [show Int64.toInt (-12) = -12 from rfl]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-8) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  sym => kstep 1; tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 x[s0 + j]! - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hle : ((st.sf != st.of) || st.zf) = decide (x[s0 + j]! ≤ key) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hv0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, yid_get hv0]
  by_cases hc : x[s0 + j]! ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hmem⟩,
      hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx, by simp only [Nat.add_assoc]⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + j + 1) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by
        simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          ofNat64_toNat, hax, address_size, Int64.reduceToInt]
        exact addrD _ _ _ _ (by omega))
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [Int64.reduceToInt, address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, hax]
    rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-8) =
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm, swi _ hv0]
    have hm2 := x_store hmem (j := s0 + j + 1) (by omega) (by omega) x[s0 + j]!
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 i - BitVec.ofNat 32 3 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        BitVec.ofNat_toNat, hdx]
    clear_value v
    subst hv
    sym => kstep 1; tactic =>
    simp only [z32 i 3 (by omega) (by omega)]
    have hsz : (x.set! (s0 + j + 1) x[s0 + j]!).size = P.X.size := by simp [hx]
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! hv0
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 3) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩
    · have hd : decide (i = 3) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩


set_option maxHeartbeats 2000000 in
/-- Level 4 (`idx 284`): `x[i-4]` against the key. -/
theorem ins_lv4 (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 4 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) →
      ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key j x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 291⟩) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
        ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 284⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax,
    hcx⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hv0 : x[s0 + j]! < 2 ^ 31 := hvb (s0 + j) (by omega) (by omega)
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0 + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hax, address_size]
      rw [show Int64.toInt (-16) = -16 from rfl]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-12) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  sym => kstep 1; tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 x[s0 + j]! - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hle : ((st.sf != st.of) || st.zf) = decide (x[s0 + j]! ≤ key) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hv0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, yid_get hv0]
  by_cases hc : x[s0 + j]! ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hmem⟩,
      hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx, by simp only [Nat.add_assoc]⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + j + 1) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by
        simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          ofNat64_toNat, hax, address_size, Int64.reduceToInt]
        exact addrD _ _ _ _ (by omega))
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [Int64.reduceToInt, address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, hax]
    rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-12) =
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm, swi _ hv0]
    have hm2 := x_store hmem (j := s0 + j + 1) (by omega) (by omega) x[s0 + j]!
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 i - BitVec.ofNat 32 4 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        BitVec.ofNat_toNat, hdx]
    clear_value v
    subst hv
    sym => kstep 1; tactic =>
    simp only [z32 i 4 (by omega) (by omega)]
    have hsz : (x.set! (s0 + j + 1) x[s0 + j]!).size = P.X.size := by simp [hx]
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! hv0
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 4) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩
    · have hd : decide (i = 4) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩


set_option maxHeartbeats 2000000 in
/-- Level 5 (`idx 291`): `x[i-5]` against the key. -/
theorem ins_lv5 (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 5 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) →
      ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key j x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 298⟩) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
        ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 291⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax,
    hcx⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hv0 : x[s0 + j]! < 2 ^ 31 := hvb (s0 + j) (by omega) (by omega)
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0 + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hax, address_size]
      rw [show Int64.toInt (-20) = -20 from rfl]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-16) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  sym => kstep 1; tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 key - BitVec.ofNat 32 x[s0 + j]! := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hle : (st.sf == st.of) = decide (x[s0 + j]! ≤ key) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hv]
    rw [cond_ge32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hv0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, yid_get hv0]
  by_cases hc : x[s0 + j]! ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hmem⟩,
      hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx, by simp only [Nat.add_assoc]⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + j + 1) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by
        simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          ofNat64_toNat, hax, address_size, Int64.reduceToInt]
        exact addrD _ _ _ _ (by omega))
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [Int64.reduceToInt, address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, hax]
    rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-16) =
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm, swi _ hv0]
    have hm2 := x_store hmem (j := s0 + j + 1) (by omega) (by omega) x[s0 + j]!
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 i - BitVec.ofNat 32 5 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        BitVec.ofNat_toNat, hdx]
    clear_value v
    subst hv
    sym => kstep 1; tactic =>
    simp only [z32 i 5 (by omega) (by omega)]
    have hsz : (x.set! (s0 + j + 1) x[s0 + j]!).size = P.X.size := by simp [hx]
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! hv0
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 5) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩
    · have hd : decide (i = 5) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩


set_option maxHeartbeats 2000000 in
/-- Level 6 (`idx 298`): `x[i-6]` against the key. -/
theorem ins_lv6 (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 6 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) →
      ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key j x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 305⟩) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
        ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 298⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax,
    hcx⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hv0 : x[s0 + j]! < 2 ^ 31 := hvb (s0 + j) (by omega) (by omega)
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0 + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hax, address_size]
      rw [show Int64.toInt (-24) = -24 from rfl]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-20) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  sym => kstep 1; tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 key - BitVec.ofNat 32 x[s0 + j]! := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hle : (st.sf == st.of) = decide (x[s0 + j]! ≤ key) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hv]
    rw [cond_ge32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hv0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, yid_get hv0]
  by_cases hc : x[s0 + j]! ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hmem⟩,
      hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx, by simp only [Nat.add_assoc]⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + j + 1) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by
        simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          ofNat64_toNat, hax, address_size, Int64.reduceToInt]
        exact addrD _ _ _ _ (by omega))
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [Int64.reduceToInt, address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, hax]
    rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-20) =
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm, swi _ hv0]
    have hm2 := x_store hmem (j := s0 + j + 1) (by omega) (by omega) x[s0 + j]!
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 i - BitVec.ofNat 32 6 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        BitVec.ofNat_toNat, hdx]
    clear_value v
    subst hv
    sym => kstep 1; tactic =>
    simp only [z32 i 6 (by omega) (by omega)]
    have hsz : (x.set! (s0 + j + 1) x[s0 + j]!).size = P.X.size := by simp [hx]
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! hv0
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 6) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩
    · have hd : decide (i = 6) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩


set_option maxHeartbeats 2000000 in
/-- Level 7 (`idx 305`): `x[i-7]` against the key. -/
theorem ins_lv7 (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 7 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) →
      ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key j x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 312⟩) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
        ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 305⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax,
    hcx⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hv0 : x[s0 + j]! < 2 ^ 31 := hvb (s0 + j) (by omega) (by omega)
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0 + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hax, address_size]
      rw [show Int64.toInt (-28) = -28 from rfl]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-24) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  sym => kstep 1; tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 key - BitVec.ofNat 32 x[s0 + j]! := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hle : (st.sf == st.of) = decide (x[s0 + j]! ≤ key) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hv]
    rw [cond_ge32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hv0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, yid_get hv0]
  by_cases hc : x[s0 + j]! ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hmem⟩,
      hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx, by simp only [Nat.add_assoc]⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + j + 1) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by
        simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          ofNat64_toNat, hax, address_size, Int64.reduceToInt]
        exact addrD _ _ _ _ (by omega))
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [Int64.reduceToInt, address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, hax]
    rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-24) =
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm, swi _ hv0]
    have hm2 := x_store hmem (j := s0 + j + 1) (by omega) (by omega) x[s0 + j]!
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 i - BitVec.ofNat 32 7 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        BitVec.ofNat_toNat, hdx]
    clear_value v
    subst hv
    sym => kstep 1; tactic =>
    simp only [z32 i 7 (by omega) (by omega)]
    have hsz : (x.set! (s0 + j + 1) x[s0 + j]!).size = P.X.size := by simp [hx]
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! hv0
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 7) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩
    · have hd : decide (i = 7) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩


set_option maxHeartbeats 2000000 in
/-- Level 8 (`idx 312`): `x[i-8]` against the key (here `i = 8`). -/
theorem ins_lv8 (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 8 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key x s) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
        ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 312⟩ := by
  have hj0 : j = 0 := by omega
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax,
    hcx⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hv0 : x[s0 + j]! < 2 ^ 31 := hvb (s0 + j) (by omega) (by omega)
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0 + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hax, address_size]
      rw [show Int64.toInt (-32) = -32 from rfl]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-28) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  sym => kstep 1; tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 x[s0 + j]! - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hle : ((st.sf != st.of) || st.zf) = decide (x[s0 + j]! ≤ key) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hv0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, yid_get hv0]
  by_cases hc : x[s0 + j]! ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hmem⟩,
      hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx, by simp only [Nat.add_assoc]⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + j + 1) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by
        simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          ofNat64_toNat, hax, address_size, Int64.reduceToInt]
        exact addrD _ _ _ _ (by omega))
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [Int64.reduceToInt, address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, hax]
    rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-28) =
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm, swi _ hv0]
    have hm2 := x_store hmem (j := s0 + j + 1) (by omega) (by omega) x[s0 + j]!
    sym => kstep 1; kstep 0; tactic =>
    subst hj0
    rw [shift_zero]
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hm2⟩,
      hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx, by simpa using h15⟩


set_option maxHeartbeats 2000000 in
/-- Level 1 (`idx 264`): `x[i-1]` against the key. -/
theorem ins_lv1 (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 1 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) →
      ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key j x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 270⟩) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
        ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 264⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax,
    hcx⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hv0 : x[s0 + j]! < 2 ^ 31 := hvb (s0 + j) (by omega) (by omega)
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0 + j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hax, address_size]
      rw [show Int64.toInt (-4) = -4 from rfl]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, ld32]
  sym => kstep 1; tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 key - BitVec.ofNat 32 x[s0 + j]! := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hle : (st.sf == st.of) = decide (x[s0 + j]! ≤ key) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, hcx, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hv]
    rw [cond_ge32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hv0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, yid_get hv0]
  by_cases hc : x[s0 + j]! ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; kstep 1; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hmem⟩,
      hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx, by rw [hax, show s0 + i = s0 + (j + 1) by omega]⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + j + 1) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by
        simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          ofNat64_toNat, hax, address_size, Int64.reduceToInt]
        exact addrD _ _ _ _ (by omega))
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [Int64.reduceToInt, address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, hax]
    rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 0 =
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm, swi _ hv0]
    have hm2 := x_store hmem (j := s0 + j + 1) (by omega) (by omega) x[s0 + j]!
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 i - BitVec.ofNat 32 1 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        BitVec.ofNat_toNat, hdx]
    clear_value v
    subst hv
    sym => kstep 1; tactic =>
    simp only [z32 i 1 (by omega) (by omega)]
    have hsz : (x.set! (s0 + j + 1) x[s0 + j]!).size = P.X.size := by simp [hx]
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! hv0
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 1) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩
    · have hd : decide (i = 1) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hax, hcx⟩


set_option maxHeartbeats 2000000 in
/-- Level 0 (`idx 253`, `L408360`): load the key `x[i+1]` and compare with `x[i]`. -/
theorem ins_lv0 (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (h : ILoop P s0 nn rest i x s)
    (hnext : 1 ≤ i → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) →
      ILv P s0 nn rest i x[s0 + i + 1]! x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i x[s0 + i + 1]! (NautyVerified.Spec.SortC.shift Yid s0 x[s0 + i + 1]! i x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 264⟩) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
        ITl P s0 nn rest i x[s0 + i + 1]!
          (NautyVerified.Spec.SortC.shift Yid s0 x[s0 + i + 1]! (i + 1) x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 253⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i v _
  have hv : v = P.p + BitVec.ofNat 64 (4 * (s0 + i + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdi]
    exact add4 _ _
  clear_value v
  subst hv
  have hv0 : x[s0 + i]! < 2 ^ 31 := hvb (s0 + i) (by omega) (by omega)
  have hv1 : x[s0 + i + 1]! < 2 ^ 31 := hvb (s0 + i + 1) (by omega) (by omega)
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0 + i + 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hdi, address_size, Int64.reduceToInt]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, ld32]
  generalize hK : x[s0 + i + 1]! = key at hv1 hnext ⊢
  obtain ⟨F1, hl1⟩ := x_load hmem (j := s0 + i) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hdi, address_size, Int64.reduceToInt]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  sym => kstep 1; tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 x[s0 + i]! - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hle : ((st.sf != st.of) || st.zf) = decide (x[s0 + i]! ≤ key) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, ofNat32_toNat, ss32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hv0, Track4.Search.Othernode.toInt32_ofNat hv1]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, yid_get hv0]
  have hcx : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 key)) = BitVec.ofNat 32 key :=
    ss32 key
  by_cases hc : x[s0 + i]! ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hmem⟩,
      hstk, ⟨h15, h14, h9, hdx⟩, rfl, hcx, by simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_assoc]⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + i + 1) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by
        simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq, BitVec.ofInt_toInt,
          ofNat64_toNat, hdi, address_size, Int64.reduceToInt]
        exact addrD _ _ _ _ (by omega))
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [Int64.reduceToInt, address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
      BitVec.ofNat_toNat, hdi]
    rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 4 =
        cellAddr 4 P.p (s0 + i + 1) from (addrD _ _ _ _ (by omega)).symm, swi _ hv0]
    have hm2 := x_store hmem (j := s0 + i + 1) (by omega) (by omega) x[s0 + i]!
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 32 i := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        BitVec.ofNat_toNat, hdx, BitVec.and_self]
    clear_value v
    subst hv
    sym => kstep 1; tactic =>
    simp only [z0 i (by omega)]
    have hsz : (x.set! (s0 + i + 1) x[s0 + i]!).size = P.X.size := by simp [hx]
    have hvb' := vb_set hvb (s0 + i + 1) x[s0 + i]! hv0
    by_cases hi0 : i = 0
    · subst hi0
      simp only [decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest 0 key _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, rfl, rfl, hcx⟩
    · have hd : decide (i = 0) = false := decide_eq_false hi0
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
        by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, hdx⟩, rfl, rfl, hcx⟩



/-- The unrolled inner loop, levels `ℓ ≥ 1` (`hj : j + 1 + ℓ = i + 1`). -/
theorem ins_inner (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key : Nat)
    (hseg : s0 + nn ≤ P.X.size) (hi : i + 1 < nn) (hnn : nn ≤ 10) (hkey : key < 2 ^ 31)
    (hi1 : 1 ≤ i) : ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) →
      ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key i x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 264⟩ := by
  have c8 : ∀ j x' s', j + 1 + 8 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) → ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 312⟩ :=
    fun j x' s' hj hx hv h => ins_lv8 P s0 nn rest i key j x' s' hx hseg hv hi hnn hj hkey h
  have c7 : ∀ j x' s', j + 1 + 7 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) → ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 305⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv7 P s0 nn rest i key j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c8 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c6 : ∀ j x' s', j + 1 + 6 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) → ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 298⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv6 P s0 nn rest i key j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c7 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c5 : ∀ j x' s', j + 1 + 5 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) → ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 291⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv5 P s0 nn rest i key j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c6 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c4 : ∀ j x' s', j + 1 + 4 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) → ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 284⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv4 P s0 nn rest i key j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c5 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c3 : ∀ j x' s', j + 1 + 3 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) → ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 277⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv3 P s0 nn rest i key j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c4 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c2 : ∀ j x' s', j + 1 + 2 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) → ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 270⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv2 P s0 nn rest i key j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c3 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c1 : ∀ j x' s', j + 1 + 1 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < 2 ^ 31) → ILv P s0 nn rest i key x' s' →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => st.pc = sortintsProg.toExecutable.addrOf 318 ∧
          ITl P s0 nn rest i key (NautyVerified.Spec.SortC.shift Yid s0 key (j + 1) x') st.data)
        ⟨s', sortintsProg.toExecutable.addrOf 264⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv1 P s0 nn rest i key j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c2 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  intro x' s' hx hv h
  have := c1 (i - 1) x' s' (by omega) hx hv h
  rwa [show i - 1 + 1 = i by omega] at this


set_option maxHeartbeats 2000000 in
/-- `L408453` (idx 318): store the key at the hole, `edx += 1`, loop or exit. -/
theorem ins_tail (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key : Nat)
    (res : Array Nat × Nat) (s : MachineData) (hsz : res.1.size = P.X.size)
    (hseg : s0 + nn ≤ P.X.size) (hh : res.2 ≤ i + 1) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hkey : key < 2 ^ 31) (h : ITl P s0 nn rest i key res s) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => (i + 2 = nn ∧ st.pc = sortintsProg.toExecutable.addrOf 323 ∧
          ∃ A L, Base P (res.1.set! (s0 + res.2) key) A L st.data ∧ StkOk P.p A L rest ∧
            st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length) ∨
        (i + 2 < nn ∧ st.pc = sortintsProg.toExecutable.addrOf 253 ∧
          ILoop P s0 nn rest (i + 1) (res.1.set! (s0 + res.2) key) st.data))
      ⟨s, sortintsProg.toExecutable.addrOf 318⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, ⟨h15, h14, h9, hdx⟩, hdi, hcx,
    hsi⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  sym => kstep 0; kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      BitVec.ofNat_toNat, hdx]
    rw [BitVec.add_comm, BitVec.ofNat_add]
  clear_value v
  subst hv
  have hh' : s0 + res.2 < P.X.size := by omega
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0 + res.2) hh'
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hsi, address_size, Int64.reduceToInt]
      exact addrD _ _ _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Int64.reduceToInt, address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, hsi]
  have e8 : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 key := by
    rw [← hcx, UInt64.toNat, BitVec.ofNat_toNat]
  rw [e8, Track4.Search.Othernode.toInt32_ofNat hkey,
    show P.p + BitVec.ofNat 64 (4 * (s0 + res.2)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 0 =
      cellAddr 4 P.p (s0 + res.2) from (addrD _ _ _ _ (by omega)).symm]
  have hm2 := x_store hmem (j := s0 + res.2) (by omega) (by omega) key
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (nn - 1) - BitVec.ofNat 32 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      BitVec.ofNat_toNat, h14, ss32]
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  simp only [z32 (nn - 1) (i + 1) (by omega) (by omega)]
  by_cases he : nn - 1 = i + 1
  · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨by omega, rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
      by rw [hr]; exact hm2⟩, hstk, h9⟩)
  · simp only [he, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inr ⟨by omega, rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf,
      by rw [hr]; exact hm2⟩, hstk, ⟨h15, h14, h9, ss32 _⟩, ?_⟩)
    show s.regs.rdi.toBitVec = _
    rw [hdi, Nat.add_assoc]

set_option maxHeartbeats 1000000 in
/-- `L408343` (idx 246 → 253): `nn > 1`, `rdi = x0`, `r14d = nn - 1`, `edx = 0`. -/
theorem ins_entry (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData)
    (hd : AtDisp P a s0 nn rest s) (hnn : nn ≤ 10) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 253 ∧ ILoop P s0 nn rest 0 a st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 246⟩ := by
  obtain ⟨hout, A, L, hb, hstk, -, h15, h14, h9, -⟩ := hd
  have hob := outer_bounds hout
  sym => kstep 0; kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 nn - 1#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      BitVec.ofNat_toNat, h14]
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  have e14 : BitVec.ofNat 32 s.regs.r14.toNat = BitVec.ofNat 32 nn := by
    rw [← h14, UInt64.toNat, BitVec.ofNat_toNat]
  simp only [e14, cle1 nn (by omega)]
  have hd : decide (nn ≤ 1) = false := decide_eq_false (by omega)
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (nn - 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      BitVec.ofNat_toNat, h14]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 32 0 := by
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value w
  subst hw
  sym => kstep 1; kstep 0; tactic =>
  exact .done _ ⟨rfl, A, L, hb, hstk, ⟨h15, ss32 _, h9, rfl⟩, by rw [Nat.add_zero]; exact h15⟩

theorem ins_vb (s0 nn i : Nat) (x : Array Nat) (hi : i + 1 < nn)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) :
    (insStep Yid s0 x (i + 1)).size = x.size ∧
      ∀ j, s0 ≤ j → j < s0 + nn → (insStep Yid s0 x (i + 1))[j]! < 2 ^ 31 := by
  obtain ⟨h1, -, h3⟩ := shift_props Yid s0 Yid[x[s0 + (i + 1)]!]! (2 ^ 31) nn (i + 1) x hi hvb
  unfold insStep
  exact ⟨by simp [h1], vb_set h3 _ _ (hvb _ (by omega) (by omega))⟩

/-- One pass (`edx = i`) from `L408360` to the end of `L408453`. -/
theorem ins_pass (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (h : ILoop P s0 nn rest i x s) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => (i + 2 = nn ∧ st.pc = sortintsProg.toExecutable.addrOf 323 ∧
          ∃ A L, Base P (insStep Yid s0 x (i + 1)) A L st.data ∧ StkOk P.p A L rest ∧
            st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length) ∨
        (i + 2 < nn ∧ st.pc = sortintsProg.toExecutable.addrOf 253 ∧
          ILoop P s0 nn rest (i + 1) (insStep Yid s0 x (i + 1)) st.data))
      ⟨s, sortintsProg.toExecutable.addrOf 253⟩ := by
  have hkey : x[s0 + i + 1]! < 2 ^ 31 := hvb (s0 + i + 1) (by omega) (by omega)
  have hk : insStep Yid s0 x (i + 1) =
      (NautyVerified.Spec.SortC.shift Yid s0 x[s0 + i + 1]! (i + 1) x).1.set!
        (s0 + (NautyVerified.Spec.SortC.shift Yid s0 x[s0 + i + 1]! (i + 1) x).2) x[s0 + i + 1]! := by
    unfold insStep
    rw [show s0 + (i + 1) = s0 + i + 1 by omega, yid_get hkey]
  rw [hk]
  obtain ⟨h1, h2, -⟩ := shift_props Yid s0 x[s0 + i + 1]! (2 ^ 31) nn (i + 1) x hi hvb
  refine eventually_trans _ _ _ _ (ins_lv0 P s0 nn rest i x s hx hseg hvb hi hnn h
    (fun hi1 => ins_inner P s0 nn rest i _ hseg hi hnn hkey hi1)) ?_
  rintro ⟨d, pc⟩ ⟨hpc, ht⟩
  simp only at hpc; subst hpc
  exact ins_tail P s0 nn rest i _ _ d (h1.trans hx) hseg h2 hi hnn hkey ht

/-- The outer loop, for any pass function `f` (kept abstract so that no conversion ever
looks inside `insStep Yid`). -/
theorem ins_loop_gen (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat))
    (f : Array Nat → Nat → Array Nat) (V : Array Nat → Prop)
    (hpass : ∀ i x s, i + 1 < nn → V x → ILoop P s0 nn rest i x s →
      Eventually (step1 sortintsProg.toExecutable)
        (fun st => (i + 2 = nn ∧ st.pc = sortintsProg.toExecutable.addrOf 323 ∧
            ∃ A L, Base P (f x (i + 1)) A L st.data ∧ StkOk P.p A L rest ∧
              st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length) ∨
          (i + 2 < nn ∧ st.pc = sortintsProg.toExecutable.addrOf 253 ∧
            ILoop P s0 nn rest (i + 1) (f x (i + 1)) st.data))
        ⟨s, sortintsProg.toExecutable.addrOf 253⟩)
    (hV : ∀ i x, i + 1 < nn → V x → V (f x (i + 1))) :
    ∀ (k i : Nat) (x : Array Nat) (s : MachineData),
    nn - 1 - i = k → i + 1 < nn → V x → ILoop P s0 nn rest i x s →
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 323 ∧
          ∃ A L, Base P ((List.range' (i + 1) k).foldl f x) A L st.data ∧
            StkOk P.p A L rest ∧ st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length)
      ⟨s, sortintsProg.toExecutable.addrOf 253⟩ := by
  intro k
  induction k with
  | zero => intro i x s hk hi; omega
  | succ k ih =>
    intro i x s hk hi hvx h
    refine eventually_trans _ _ _ _ (hpass i x s hi hvx h) ?_
    rintro ⟨d, pc⟩ (⟨he, hpc, hp⟩ | ⟨he, hpc, hp⟩)
    · simp only at hpc; subst hpc
      obtain rfl : k = 0 := by omega
      refine .done _ ⟨rfl, ?_⟩
      simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]
      exact hp
    · simp only at hpc; subst hpc
      rw [List.range'_succ, List.foldl_cons]
      exact ih (i + 1) (f x (i + 1)) d (by omega) (by omega) (hV i x hi hvx) hp

/-- The outer loop from pass `i` to the exit `L408461`. -/
theorem ins_loop (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (hnn : nn ≤ 10) : ∀ (k i : Nat) (x : Array Nat) (s : MachineData),
    nn - 1 - i = k → i + 1 < nn → x.size = P.X.size →
    (∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31) → ILoop P s0 nn rest i x s →
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 323 ∧
          ∃ A L, Base P ((List.range' (i + 1) k).foldl (insStep Yid s0) x) A L st.data ∧
            StkOk P.p A L rest ∧ st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length)
      ⟨s, sortintsProg.toExecutable.addrOf 253⟩ := by
  intro k i x s hk hi hx hvb h
  refine ins_loop_gen P s0 nn rest (insStep Yid s0)
    (fun x => x.size = P.X.size ∧ ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < 2 ^ 31)
    (fun i x s hi hv h => ins_pass P s0 nn rest i x s hv.1 hseg hv.2 hi hnn h)
    (fun i x hi hv => ⟨(ins_vb s0 nn i x hi hv.2).1.trans hv.1, (ins_vb s0 nn i x hi hv.2).2⟩)
    k i x s hk hi ⟨hx, hvb⟩ h

/-- `InsB`. -/
theorem ins_b (P : Par) (hok : P.Ok) : InsB P := by
  intro a s0 nn rest s hd hnn
  have hout := hd.1
  have hob := outer_bounds hout
  have hvb : ∀ j, s0 ≤ j → j < s0 + nn → a[j]! < 2 ^ 31 := fun j h1 h2 =>
    out_vals hok hout j (by omega) (by omega)
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  refine eventually_trans _ _ _ _ (ins_entry P a s0 nn rest s hd hnn) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hl⟩
  simp only at hpc; subst hpc
  refine eventually_weaken _ _ _ _ ?_ (ins_loop P s0 nn rest hseg hnn (nn - 1 - 0) 0 a d rfl
    (by omega) hob.1 hvb hl)
  rintro st ⟨hpc, A', L', hb', hstk', h9⟩
  refine ⟨hpc, outer_ins hout (by omega), A', L', ?_, hstk', h9⟩
  simp only [Nat.zero_add, Nat.sub_zero] at hb'
  rw [insertion_eq]
  exact hb'


end Blocks

end Track4.Sp.Fn.Sortints
