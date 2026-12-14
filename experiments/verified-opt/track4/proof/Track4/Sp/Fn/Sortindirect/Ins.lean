import Track4.Sp.Fn.Sortindirect.Pop
import Track4.Sp.Fn.Sortindirect.Vals

/-!
# `sortindirect`: `L407c4f`, the insertion sort of a segment of length `≤ 10`

The outer loop `L407c68` (`edx = i`, pass `i + 1` of the model's `insStep`) has its inner
loop fully unrolled into 9 levels; level `ℓ` compares `y[x[i - ℓ]]` with the key and either
stores the key's entry at the hole (via `L407d72`, idx 325) or moves `x[i - ℓ]` up one place.
Level `ℓ` of the machine is the model's `shift` at `j = i + 1 - ℓ`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortindirect

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC

/-- Registers common to the whole insertion loop. -/
def ICm (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i : Nat) (s : MachineData) : Prop :=
  s.regs.r13.toBitVec = P.p + BitVec.ofNat 64 (4 * s0) ∧
    s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (nn - 1) ∧
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length ∧
    s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 i

/-- At `L407c68` (start of pass `i + 1`). -/
def ILoop (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i : Nat) (x : Array Nat)
    (s : MachineData) : Prop :=
  ∃ A L, Base P x A L s ∧ StkOk P.p A L rest ∧ ICm P s0 nn rest i s ∧
    s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + i))

/-- At a level of the unrolled inner loop. -/
def ILv (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp : Nat) (x : Array Nat)
    (s : MachineData) : Prop :=
  ∃ A L, Base P x A L s ∧ StkOk P.p A L rest ∧ ICm P s0 nn rest i s ∧
    s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + i + 1)) ∧
    s.regs.rax.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + i)) ∧
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 key ∧
    s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tmp

/-- At `L407d72` (store the entry at the hole `res.2`). -/
def ITl (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i tmp : Nat) (res : Array Nat × Nat)
    (s : MachineData) : Prop :=
  ∃ A L, Base P res.1 A L s ∧ StkOk P.p A L rest ∧ ICm P s0 nn rest i s ∧
    s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + i + 1)) ∧
    s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tmp ∧
    s.regs.rsi.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + res.2))

theorem x_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {p : BitVec 64} {x : Array Nat} {N : Nat} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr r vs l0 l1 l2 A L ra (CellsAt 4 p (arrInt x) N ⋆ Rest)) {j : Nat} (hj : j < N) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt x j)).At (cellAddr 4 p j)) ⋆ F := by
  rw [fr_rest] at h
  exact CellsAt.load h hj
theorem y_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {p q : BitVec 64} {x y : Array Nat} {N M : Nat} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr r vs l0 l1 l2 A L ra (CellsAt 4 p (arrInt x) N ⋆ (CellsAt 4 q (arrInt y) M ⋆ Rest)))
    {j : Nat} (hj : j < M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt y j)).At (cellAddr 4 q j)) ⋆ F := by
  rw [fr_rest, fr_rest] at h
  exact CellsAt.load₃ (A := emp) (by rw [emp_sep]; exact h) hj

theorem sext32 (v : Nat) (h : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int)))) = BitVec.ofNat 64 v := by
  rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  rw [BitVec.toInt_eq_toNat_of_msb, BitVec.toInt_eq_toNat_of_msb]
  · simp only [BitVec.toNat_ofNat]; omega
  · simp [BitVec.msb_eq_decide]; omega
  · simp [BitVec.msb_eq_decide]; omega
theorem ld32 (v : Nat) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int))) = BitVec.ofNat 32 v := by
  rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
theorem arrInt_set (x : Array Nat) (j v : Nat) (hj : j < x.size) :
    arrInt (x.set! j v) = upd (arrInt x) j (v : Int) := by
  funext k
  unfold arrInt upd
  by_cases hk : k = j
  · subst hk; simp [Array.set!, Array.setIfInBounds, hj]
  · simp only [hk, ite_false]
    rw [Array.getElem!_set!_ne]; omega
theorem x_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {p : BitVec 64} {x : Array Nat} {Rest : Mem 64 → Prop}
    {N : Nat} (h : m =⋆ Fr r vs l0 l1 l2 A L ra (CellsAt 4 p (arrInt x) N ⋆ Rest)) {j : Nat}
    (hj : j < x.size) (hjN : j < N) (v : Nat) :
    m.storeInt (cellAddr 4 p j) 4 (v : Int) =⋆
      Fr r vs l0 l1 l2 A L ra (CellsAt 4 p (arrInt (x.set! j v)) N ⋆ Rest) := by
  rw [fr_rest] at h ⊢
  rw [arrInt_set x j v hj]
  exact CellsAt.store h hjN _

/-- Address arithmetic: compare `toNat`s. -/
theorem toInt64_ofNat {v : Nat} (h : v < 2 ^ 63) : (BitVec.ofNat 64 v).toInt = v := by
  rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega

theorem ofNat64_toNat (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by simp

/-- Address arithmetic: compare `toNat`s. -/
macro "addr_nat" : tactic => `(tactic| (
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  all_goals omega))

theorem sw32_ofNat (v : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem z32 (i k : Nat) (hi : i < 2 ^ 31) (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 i - BitVec.ofNat 32 k == BitVec.zero 32) = decide (i = k) := by
  rw [Track4.cond_z32]
  by_cases h : i = k
  · subst h; simp
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem vb_set {x : Array Nat} {s0 nn N : Nat} (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < N)
    (a v : Nat) (hv : v < N) : ∀ j, s0 ≤ j → j < s0 + nn → (x.set! a v)[j]! < N := by
  intro j h1 h2
  by_cases hj : j = a
  · subst hj
    by_cases ha : j < x.size
    · simp [Array.set!, Array.setIfInBounds, ha]; exact hv
    · have : x.set! j v = x := by simp [Array.set!, Array.setIfInBounds, ha]
      rw [this]; exact hvb j h1 h2
  · rw [Array.getElem!_set!_ne]
    · exact hvb j h1 h2
    · omega

theorem add4 (p : BitVec 64) (a : Nat) : 4#64 + (p + BitVec.ofNat 64 (4 * a)) =
    p + BitVec.ofNat 64 (4 * (a + 1)) := by
  rw [show 4 * (a + 1) = 4 * a + 4 by omega, BitVec.ofNat_add]
  ac_rfl

theorem zx32 (k : Nat) :
    BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat).toNat =
      BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem z0 (i : Nat) (hi : i < 2 ^ 31) :
    (BitVec.ofNat 32 i == BitVec.zero 32) = decide (i = 0) := by
  have := z32 i 0 hi (by decide)
  rwa [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.sub_zero] at this

theorem ss32 (k : Nat) : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 k)) = BitVec.ofNat 32 k := by
  rw [← zx32 k]; simp

theorem shift_succ (y : Array Nat) (s key j : Nat) (x : Array Nat) :
    NautyVerified.Spec.SortC.shift y s key (j + 1) x =
      if y[x[s + j]!]! ≤ key then (x, j + 1)
      else NautyVerified.Spec.SortC.shift y s key j (x.set! (s + j + 1) x[s + j]!) := rfl

theorem shift_zero (y : Array Nat) (s key : Nat) (x : Array Nat) :
    NautyVerified.Spec.SortC.shift y s key 0 x = (x, 0) := rfl

theorem addrD (p : BitVec 64) (a b : Nat) (c : Int) (hc : 4 * (a : Int) + c = 4 * (b : Int)) :
    p + BitVec.ofNat 64 (4 * b) = p + BitVec.ofNat 64 (4 * a) + BitVec.ofInt 64 0 + BitVec.ofInt 64 c := by
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 2
  push_cast
  omega
theorem addrY (q : BitVec 64) (v : Nat) (h : v < 2 ^ 63) :
    q + BitVec.ofNat 64 (4 * v) = q + BitVec.ofInt 64 ((BitVec.ofNat 64 v).toInt * ((4 : Nat) : Int)) + BitVec.ofInt 64 0 := by
  have : (BitVec.ofNat 64 v).toInt = v := by
    rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega
  rw [this, ← BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofInt_add]
  congr 2
  push_cast
  omega

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 400000 in
/-- `L407ef0` (idx 438): the hole reached position 0. -/
theorem ins_z (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp : Nat)
    (x : Array Nat) (s : MachineData) (h : ILv P s0 nn rest i key tmp x s) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
        ITl P s0 nn rest i tmp (x, 0) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 438⟩ := by
  obtain ⟨A, L, hb, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩ := h
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  exact .done _ ⟨rfl, A, L, hb, hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8, by simpa using h13⟩

set_option maxHeartbeats 2000000 in
/-- Level 2 (`idx 276`): `x[i-2]` against the key. -/
theorem ins_lv2 (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 2 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key tmp x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) →
      ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key j x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 283⟩) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
        ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 276⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax,
    hcx, h8⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  have hv0 : x[s0 + j]! < 2 ^ 31 := by have := hvb (s0 + j) (by omega) (by omega); omega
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
  simp only [arrInt, sext32 _ hv0]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-4) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  obtain ⟨Fy0, hy0⟩ := y_load hmem (j := x[s0 + j]!) (hvb _ (by omega) (by omega))
  have hk0 : P.Y[x[s0 + j]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  simp only [arrInt] at hy0
  generalize hK0 : P.Y[x[s0 + j]!]! = k0 at hk0 hy0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx]
  have hle : ((st.sf != st.of) || st.zf) = decide (k0 ≤ key) := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hk0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, hK0]
  by_cases hc : k0 ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hmem⟩,
      hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8, by simp only [Nat.add_assoc]⟩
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
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm,
      show (BitVec.setWidth 32 (BitVec.ofNat 64 x[s0 + j]!)).toInt = (x[s0 + j]! : Int) by
        rw [sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat hv0]]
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
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! (hvb _ (by omega) (by omega))
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 2) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key tmp _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩
    · have hd : decide (i = 2) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩


set_option maxHeartbeats 2000000 in
/-- Level 3 (`idx 283`): `x[i-3]` against the key. -/
theorem ins_lv3 (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 3 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key tmp x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) →
      ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key j x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 290⟩) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
        ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 283⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax,
    hcx, h8⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  have hv0 : x[s0 + j]! < 2 ^ 31 := by have := hvb (s0 + j) (by omega) (by omega); omega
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
  simp only [arrInt, sext32 _ hv0]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-8) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  obtain ⟨Fy0, hy0⟩ := y_load hmem (j := x[s0 + j]!) (hvb _ (by omega) (by omega))
  have hk0 : P.Y[x[s0 + j]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  simp only [arrInt] at hy0
  generalize hK0 : P.Y[x[s0 + j]!]! = k0 at hk0 hy0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 key - BitVec.ofNat 32 k0 := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx]
  have hle : (st.sf == st.of) = decide (k0 ≤ key) := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx, hv]
    rw [cond_ge32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hk0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, hK0]
  by_cases hc : k0 ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hmem⟩,
      hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8, by simp only [Nat.add_assoc]⟩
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
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm,
      show (BitVec.setWidth 32 (BitVec.ofNat 64 x[s0 + j]!)).toInt = (x[s0 + j]! : Int) by
        rw [sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat hv0]]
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
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! (hvb _ (by omega) (by omega))
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 3) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key tmp _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩
    · have hd : decide (i = 3) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩


set_option maxHeartbeats 2000000 in
/-- Level 4 (`idx 290`): `x[i-4]` against the key. -/
theorem ins_lv4 (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 4 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key tmp x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) →
      ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key j x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 297⟩) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
        ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 290⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax,
    hcx, h8⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  have hv0 : x[s0 + j]! < 2 ^ 31 := by have := hvb (s0 + j) (by omega) (by omega); omega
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
  simp only [arrInt, sext32 _ hv0]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-12) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  obtain ⟨Fy0, hy0⟩ := y_load hmem (j := x[s0 + j]!) (hvb _ (by omega) (by omega))
  have hk0 : P.Y[x[s0 + j]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  simp only [arrInt] at hy0
  generalize hK0 : P.Y[x[s0 + j]!]! = k0 at hk0 hy0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx]
  have hle : ((st.sf != st.of) || st.zf) = decide (k0 ≤ key) := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hk0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, hK0]
  by_cases hc : k0 ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hmem⟩,
      hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8, by simp only [Nat.add_assoc]⟩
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
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm,
      show (BitVec.setWidth 32 (BitVec.ofNat 64 x[s0 + j]!)).toInt = (x[s0 + j]! : Int) by
        rw [sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat hv0]]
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
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! (hvb _ (by omega) (by omega))
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 4) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key tmp _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩
    · have hd : decide (i = 4) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩


set_option maxHeartbeats 2000000 in
/-- Level 5 (`idx 297`): `x[i-5]` against the key. -/
theorem ins_lv5 (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 5 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key tmp x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) →
      ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key j x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 304⟩) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
        ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 297⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax,
    hcx, h8⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  have hv0 : x[s0 + j]! < 2 ^ 31 := by have := hvb (s0 + j) (by omega) (by omega); omega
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
  simp only [arrInt, sext32 _ hv0]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-16) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  obtain ⟨Fy0, hy0⟩ := y_load hmem (j := x[s0 + j]!) (hvb _ (by omega) (by omega))
  have hk0 : P.Y[x[s0 + j]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  simp only [arrInt] at hy0
  generalize hK0 : P.Y[x[s0 + j]!]! = k0 at hk0 hy0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx]
  have hle : ((st.sf != st.of) || st.zf) = decide (k0 ≤ key) := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hk0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, hK0]
  by_cases hc : k0 ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hmem⟩,
      hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8, by simp only [Nat.add_assoc]⟩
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
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm,
      show (BitVec.setWidth 32 (BitVec.ofNat 64 x[s0 + j]!)).toInt = (x[s0 + j]! : Int) by
        rw [sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat hv0]]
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
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! (hvb _ (by omega) (by omega))
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 5) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key tmp _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩
    · have hd : decide (i = 5) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩


set_option maxHeartbeats 2000000 in
/-- Level 6 (`idx 304`): `x[i-6]` against the key. -/
theorem ins_lv6 (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 6 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key tmp x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) →
      ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key j x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 311⟩) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
        ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 304⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax,
    hcx, h8⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  have hv0 : x[s0 + j]! < 2 ^ 31 := by have := hvb (s0 + j) (by omega) (by omega); omega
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
  simp only [arrInt, sext32 _ hv0]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-20) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  obtain ⟨Fy0, hy0⟩ := y_load hmem (j := x[s0 + j]!) (hvb _ (by omega) (by omega))
  have hk0 : P.Y[x[s0 + j]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  simp only [arrInt] at hy0
  generalize hK0 : P.Y[x[s0 + j]!]! = k0 at hk0 hy0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx]
  have hle : ((st.sf != st.of) || st.zf) = decide (k0 ≤ key) := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hk0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, hK0]
  by_cases hc : k0 ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hmem⟩,
      hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8, by simp only [Nat.add_assoc]⟩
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
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm,
      show (BitVec.setWidth 32 (BitVec.ofNat 64 x[s0 + j]!)).toInt = (x[s0 + j]! : Int) by
        rw [sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat hv0]]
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
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! (hvb _ (by omega) (by omega))
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 6) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key tmp _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩
    · have hd : decide (i = 6) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩


set_option maxHeartbeats 2000000 in
/-- Level 7 (`idx 311`): `x[i-7]` against the key. -/
theorem ins_lv7 (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 7 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key tmp x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) →
      ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key j x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 318⟩) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
        ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 311⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax,
    hcx, h8⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  have hv0 : x[s0 + j]! < 2 ^ 31 := by have := hvb (s0 + j) (by omega) (by omega); omega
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
  simp only [arrInt, sext32 _ hv0]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-24) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  obtain ⟨Fy0, hy0⟩ := y_load hmem (j := x[s0 + j]!) (hvb _ (by omega) (by omega))
  have hk0 : P.Y[x[s0 + j]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  simp only [arrInt] at hy0
  generalize hK0 : P.Y[x[s0 + j]!]! = k0 at hk0 hy0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx]
  have hle : ((st.sf != st.of) || st.zf) = decide (k0 ≤ key) := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hk0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, hK0]
  by_cases hc : k0 ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hmem⟩,
      hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8, by simp only [Nat.add_assoc]⟩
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
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm,
      show (BitVec.setWidth 32 (BitVec.ofNat 64 x[s0 + j]!)).toInt = (x[s0 + j]! : Int) by
        rw [sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat hv0]]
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
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! (hvb _ (by omega) (by omega))
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 7) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key tmp _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩
    · have hd : decide (i = 7) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩


set_option maxHeartbeats 2000000 in
/-- Level 8 (`idx 318`): `x[i-8]` against the key (here `i = 8`). -/
theorem ins_lv8 (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 8 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key tmp x s) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
        ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 318⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax,
    hcx, h8⟩ := h
  have hj0 : j = 0 := by omega
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  have hv0 : x[s0 + j]! < 2 ^ 31 := by have := hvb (s0 + j) (by omega) (by omega); omega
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
  simp only [arrInt, sext32 _ hv0]
  simp only [Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, hax]
  rw [show P.p + BitVec.ofNat 64 (4 * (s0 + i)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-28) =
      P.p + BitVec.ofNat 64 (4 * (s0 + j + 1)) by
    exact (addrD _ _ _ _ (by omega)).symm]
  sym => kstep 1; tactic =>
  obtain ⟨Fy0, hy0⟩ := y_load hmem (j := x[s0 + j]!) (hvb _ (by omega) (by omega))
  have hk0 : P.Y[x[s0 + j]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  simp only [arrInt] at hy0
  generalize hK0 : P.Y[x[s0 + j]!]! = k0 at hk0 hy0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx]
  have hle : ((st.sf != st.of) || st.zf) = decide (k0 ≤ key) := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hk0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, hK0]
  by_cases hc : k0 ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hmem⟩,
      hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8, by simp only [Nat.add_assoc]⟩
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
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm,
      show (BitVec.setWidth 32 (BitVec.ofNat 64 x[s0 + j]!)).toInt = (x[s0 + j]! : Int) by
        rw [sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat hv0]]
    have hm2 := x_store hmem (j := s0 + j + 1) (by omega) (by omega) x[s0 + j]!
    sym => kstep 1; kstep 0; tactic =>
    subst hj0
    rw [shift_zero]
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hm2⟩,
      hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8, by simpa using h13⟩

set_option maxHeartbeats 2000000 in
/-- Level 1 (`idx 270`): `x[i-1]` against the key. -/
theorem ins_lv1 (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp j : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (hj : j + 1 + 1 = i + 1) (hkey : key < 2 ^ 31)
    (h : ILv P s0 nn rest i key tmp x s)
    (hnext : 1 ≤ j → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) →
      ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key j x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 276⟩) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
        ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 270⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax,
    hcx, h8⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  have hv0 : x[s0 + j]! < 2 ^ 31 := by have := hvb (s0 + j) (by omega) (by omega); omega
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
  simp only [arrInt, sext32 _ hv0]
  obtain ⟨Fy0, hy0⟩ := y_load hmem (j := x[s0 + j]!) (hvb _ (by omega) (by omega))
  have hk0 : P.Y[x[s0 + j]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  simp only [arrInt] at hy0
  generalize hK0 : P.Y[x[s0 + j]!]! = k0 at hk0 hy0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 key := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx]
  have hle : ((st.sf != st.of) || st.zf) = decide (k0 ≤ key) := by
    simp (config := { zetaDelta := true }) only [ld32, ofNat32_toNat, hcx, hv]
    rw [cond_le32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hk0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, hK0]
  by_cases hc : k0 ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; kstep 1; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hmem⟩,
      hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8, by rw [hax, show s0 + i = s0 + (j + 1) by omega]⟩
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
        cellAddr 4 P.p (s0 + j + 1) from (addrD _ _ _ _ (by omega)).symm,
      show (BitVec.setWidth 32 (BitVec.ofNat 64 x[s0 + j]!)).toInt = (x[s0 + j]! : Int) by
        rw [sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat hv0]]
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
    have hvb' := vb_set hvb (s0 + j + 1) x[s0 + j]! (hvb _ (by omega) (by omega))
    by_cases hj0 : j = 0
    · subst hj0
      have hd : decide (i = 1) = true := decide_eq_true (by omega)
      simp only [hd, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest i key tmp _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩
    · have hd : decide (i = 1) = false := decide_eq_false (by omega)
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, hax, hcx, h8⟩


set_option maxHeartbeats 2000000 in
/-- Level 0 (`idx 257`, `L407c68`): load the entry `x[i+1]` and its key, compare with `x[i]`. -/
theorem ins_lv0 (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (h : ILoop P s0 nn rest i x s)
    (hnext : 1 ≤ i → ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) →
      ILv P s0 nn rest i P.Y[x[s0 + i + 1]!]! x[s0 + i + 1]! x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i x[s0 + i + 1]! (NautyVerified.Spec.SortC.shift P.Y s0 P.Y[x[s0 + i + 1]!]! i x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 270⟩) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
        ITl P s0 nn rest i x[s0 + i + 1]!
          (NautyVerified.Spec.SortC.shift P.Y s0 P.Y[x[s0 + i + 1]!]! (i + 1) x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 257⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi⟩ := h
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i v _
  have hv : v = P.p + BitVec.ofNat 64 (4 * (s0 + i + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdi]
    exact add4 _ _
  clear_value v
  subst hv
  have hv0 : x[s0 + i]! < 2 ^ 31 := by have := hvb (s0 + i) (by omega) (by omega); omega
  have hv1 : x[s0 + i + 1]! < 2 ^ 31 := by have := hvb (s0 + i + 1) (by omega) (by omega); omega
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
  simp only [arrInt, sext32 _ hv1]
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
  kstep 1
  tactic =>
  simp only [arrInt, sext32 _ hv0]
  obtain ⟨Fy1, hy1⟩ := y_load hmem (j := x[s0 + i + 1]!) (hvb _ (by omega) (by omega))
  have hkey : P.Y[x[s0 + i + 1]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  simp only [arrInt] at hy1
  generalize hK : P.Y[x[s0 + i + 1]!]! = key at hkey hy1 hnext ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ld32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨Fy0, hy0⟩ := y_load hmem (j := x[s0 + i]!) (hvb _ (by omega) (by omega))
  have hk0 : P.Y[x[s0 + i]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  simp only [arrInt] at hy0
  generalize hK0 : P.Y[x[s0 + i]!]! = k0 at hk0 hy0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 key - BitVec.ofNat 32 k0 := by
    simp (config := { zetaDelta := true }) only [ld32, zx32]
  have hle : (st.sf == st.of) = decide (k0 ≤ key) := by
    simp (config := { zetaDelta := true }) only [ld32, zx32, hv]
    rw [cond_ge32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hk0, Track4.Search.Othernode.toInt32_ofNat hkey]
    simp
  clear_value st v
  subst hv
  sym => kstep 1; tactic =>
  simp only [hle]
  rw [shift_succ, hK0]
  have hcx : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 key)) = BitVec.ofNat 32 key := by
    rw [← zx32 key]; simp
  have h8 : BitVec.setWidth 32 (BitVec.ofNat 64 x[s0 + i + 1]!) = BitVec.ofNat 32 x[s0 + i + 1]! :=
    sw32_ofNat _
  by_cases hc : k0 ≤ key
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hmem⟩,
      hstk, ⟨h13, h15, h9, hdx⟩, rfl, h8, by rw [Nat.add_assoc]⟩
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
        cellAddr 4 P.p (s0 + i + 1) from (addrD _ _ _ _ (by omega)).symm,
      show (BitVec.setWidth 32 (BitVec.ofNat 64 x[s0 + i]!)).toInt = (x[s0 + i]! : Int) by
        rw [sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat hv0]]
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
    have hvb' := vb_set hvb (s0 + i + 1) x[s0 + i]! (hvb _ (by omega) (by omega))
    by_cases hi0 : i = 0
    · subst hi0
      simp only [decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      rw [shift_zero]
      refine ins_z P s0 nn rest 0 key x[s0 + 0 + 1]! _ _ ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, rfl, rfl, hcx, h8⟩
    · have hd : decide (i = 0) = false := decide_eq_false hi0
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext (by omega) _ _ hsz hvb' ?_
      exact ⟨A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
        by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, hdx⟩, rfl, rfl, hcx, h8⟩



/-- The unrolled inner loop, levels `ℓ ≥ 1` (`hj : j + 1 + ℓ = i + 1`). -/
theorem ins_inner (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i key tmp : Nat)
    (hseg : s0 + nn ≤ P.X.size) (hi : i + 1 < nn) (hnn : nn ≤ 10) (hkey : key < 2 ^ 31)
    (hi1 : 1 ≤ i) : ∀ x' s', x'.size = P.X.size → (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) →
      ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key i x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 270⟩ := by
  have c8 : ∀ j x' s', j + 1 + 8 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) → ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 318⟩ :=
    fun j x' s' hj hx hv h => ins_lv8 P hok s0 nn rest i key tmp j x' s' hx hseg hv hi hnn hj hkey h
  have c7 : ∀ j x' s', j + 1 + 7 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) → ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 311⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv7 P hok s0 nn rest i key tmp j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c8 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c6 : ∀ j x' s', j + 1 + 6 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) → ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 304⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv6 P hok s0 nn rest i key tmp j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c7 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c5 : ∀ j x' s', j + 1 + 5 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) → ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 297⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv5 P hok s0 nn rest i key tmp j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c6 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c4 : ∀ j x' s', j + 1 + 4 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) → ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 290⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv4 P hok s0 nn rest i key tmp j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c5 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c3 : ∀ j x' s', j + 1 + 3 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) → ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 283⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv3 P hok s0 nn rest i key tmp j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c4 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c2 : ∀ j x' s', j + 1 + 2 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) → ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 276⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv2 P hok s0 nn rest i key tmp j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c3 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  have c1 : ∀ j x' s', j + 1 + 1 = i + 1 → x'.size = P.X.size →
      (∀ j, s0 ≤ j → j < s0 + nn → x'[j]! < P.Y.size) → ILv P s0 nn rest i key tmp x' s' →
      Eventually (step1 sortindirectProg.toExecutable)
        (fun st => st.pc = sortindirectProg.toExecutable.addrOf 325 ∧
          ITl P s0 nn rest i tmp (NautyVerified.Spec.SortC.shift P.Y s0 key (j + 1) x') st.data)
        ⟨s', sortindirectProg.toExecutable.addrOf 270⟩ := by
    intro j x' s' hj hx hv h
    refine ins_lv1 P hok s0 nn rest i key tmp j x' s' hx hseg hv hi hnn hj hkey h ?_
    intro hj1 x'' s'' hx' hv' h'
    have := c2 (j - 1) x'' s'' (by omega) hx' hv' h'
    rwa [show j - 1 + 1 = j by omega] at this
  intro x' s' hx hv h
  have := c1 (i - 1) x' s' (by omega) hx hv h
  rwa [show i - 1 + 1 = i by omega] at this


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

set_option maxHeartbeats 2000000 in
/-- `L407d72` (idx 325): store the entry at the hole, `edx += 1`, loop or exit. -/
theorem ins_tail (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (i tmp : Nat)
    (res : Array Nat × Nat) (s : MachineData) (hsz : res.1.size = P.X.size)
    (hseg : s0 + nn ≤ P.X.size) (hh : res.2 ≤ i + 1) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (htmp : tmp < 2 ^ 31) (h : ITl P s0 nn rest i tmp res s) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => (i + 2 = nn ∧ st.pc = sortindirectProg.toExecutable.addrOf 330 ∧
          ∃ A L, Base P (res.1.set! (s0 + res.2) tmp) A L st.data ∧ StkOk P.p A L rest ∧
            st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length) ∨
        (i + 2 < nn ∧ st.pc = sortindirectProg.toExecutable.addrOf 257 ∧
          ILoop P s0 nn rest (i + 1) (res.1.set! (s0 + res.2) tmp) st.data))
      ⟨s, sortindirectProg.toExecutable.addrOf 325⟩ := by
  obtain ⟨A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩, hstk, ⟨h13, h15, h9, hdx⟩, hdi, h8,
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
  have e8 : BitVec.ofNat 32 s.regs.r8.toNat = BitVec.ofNat 32 tmp := by
    rw [← h8, UInt64.toNat, BitVec.ofNat_toNat]
  rw [e8, Track4.Search.Othernode.toInt32_ofNat htmp,
    show P.p + BitVec.ofNat 64 (4 * (s0 + res.2)) + BitVec.ofInt 64 0 + BitVec.ofInt 64 0 =
      cellAddr 4 P.p (s0 + res.2) from (addrD _ _ _ _ (by omega)).symm]
  have hm2 := x_store hmem (j := s0 + res.2) (by omega) (by omega) tmp
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (i + 1) - BitVec.ofNat 32 (nn - 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      BitVec.ofNat_toNat, h15, ss32]
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  simp only [z32 (i + 1) (nn - 1) (by omega) (by omega)]
  by_cases he : i + 1 = nn - 1
  · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨by omega, rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
      by rw [hr]; exact hm2⟩, hstk, h9⟩)
  · simp only [he, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨by omega, rfl, A, L, ⟨vs, l0, l1, l2, hsav, by rw [hrsp, hr], hdf, hr12,
      by rw [hr]; exact hm2⟩, hstk, ⟨h13, h15, h9, ss32 _⟩, by rw [hdi, Nat.add_assoc]⟩)


theorem cle1 (v : Nat) (h : v < 2 ^ 31) :
    ((BitVec.ofNat 32 v - 1#32).msb != ((BitVec.ofNat 32 v - 1#32).toInt != (BitVec.ofNat 32 v).toInt - 1) ||
      BitVec.ofNat 32 v - 1#32 == BitVec.zero 32) = decide (v ≤ 1) := by
  have := Track4.cond_le32 (BitVec.ofNat 32 v) 1#32
  rw [Track4.Search.Othernode.toInt32_ofNat h, show (1#32).toInt = 1 from rfl] at this
  simp only [Track4.Search.Othernode.toInt32_ofNat h] at this ⊢
  rw [this]; simp only [decide_eq_decide]; omega

set_option maxHeartbeats 1000000 in
/-- `L407c4f` (idx 250 → 257): `nn > 1`, `rdi = x0`, `r15d = nn - 1`, `edx = 0`. -/
theorem ins_entry (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData)
    (hd : AtDisp P a s0 nn rest s) (hnn : nn ≤ 10) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 257 ∧ ILoop P s0 nn rest 0 a st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 250⟩ := by
  obtain ⟨hout, A, L, hb, hstk, -, h13, h15, h9, -⟩ := hd
  have hob := outer_bounds hout
  sym => kstep 0; kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 nn - 1#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      BitVec.ofNat_toNat, h15]
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  have e15 : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 nn := by
    rw [← h15, UInt64.toNat, BitVec.ofNat_toNat]
  simp only [e15, cle1 nn (by omega)]
  have hd : decide (nn ≤ 1) = false := decide_eq_false (by omega)
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (nn - 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      BitVec.ofNat_toNat, h15]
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
  exact .done _ ⟨rfl, A, L, hb, hstk, ⟨h13, ss32 _, h9, rfl⟩, by rw [Nat.add_zero]; exact h13⟩


/-- One pass (`edx = i`) from `L407c68` to the end of `L407d72`. -/
theorem ins_pass (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat)) (i : Nat)
    (x : Array Nat) (s : MachineData) (hx : x.size = P.X.size) (hseg : s0 + nn ≤ P.X.size)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) (hi : i + 1 < nn) (hnn : nn ≤ 10)
    (h : ILoop P s0 nn rest i x s) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => (i + 2 = nn ∧ st.pc = sortindirectProg.toExecutable.addrOf 330 ∧
          ∃ A L, Base P (insStep P.Y s0 x (i + 1)) A L st.data ∧ StkOk P.p A L rest ∧
            st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length) ∨
        (i + 2 < nn ∧ st.pc = sortindirectProg.toExecutable.addrOf 257 ∧
          ILoop P s0 nn rest (i + 1) (insStep P.Y s0 x (i + 1)) st.data))
      ⟨s, sortindirectProg.toExecutable.addrOf 257⟩ := by
  have hkey : P.Y[x[s0 + i + 1]!]! < 2 ^ 31 := hok.2.2.2.2.1 _ (hvb _ (by omega) (by omega))
  have htmp : x[s0 + i + 1]! < 2 ^ 31 := by
    have := hvb (s0 + i + 1) (by omega) (by omega); have := hok.2.2.2.1; omega
  obtain ⟨h1, h2, -⟩ := shift_props P.Y s0 P.Y[x[s0 + i + 1]!]! P.Y.size nn (i + 1) x hi hvb
  refine eventually_trans _ _ _ _ (ins_lv0 P hok s0 nn rest i x s hx hseg hvb hi hnn h
    (fun hi1 => ins_inner P hok s0 nn rest i _ _ hseg hi hnn hkey hi1)) ?_
  rintro ⟨d, pc⟩ ⟨hpc, ht⟩
  simp only at hpc; subst hpc
  exact ins_tail P s0 nn rest i _ _ d (h1.trans hx) hseg h2 hi hnn htmp ht

theorem ins_vb (P : Par) (s0 nn i : Nat) (x : Array Nat) (hi : i + 1 < nn)
    (hvb : ∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) :
    (insStep P.Y s0 x (i + 1)).size = x.size ∧
      ∀ j, s0 ≤ j → j < s0 + nn → (insStep P.Y s0 x (i + 1))[j]! < P.Y.size := by
  obtain ⟨h1, -, h3⟩ := shift_props P.Y s0 P.Y[x[s0 + (i + 1)]!]! P.Y.size nn (i + 1) x hi hvb
  unfold insStep
  exact ⟨by simp [h1], vb_set h3 _ _ (hvb _ (by omega) (by omega))⟩

/-- The outer loop from pass `i` to the exit `L407d81`. -/
theorem ins_loop (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (hnn : nn ≤ 10) : ∀ (k i : Nat) (x : Array Nat) (s : MachineData),
    nn - 1 - i = k → i + 1 < nn → x.size = P.X.size →
    (∀ j, s0 ≤ j → j < s0 + nn → x[j]! < P.Y.size) → ILoop P s0 nn rest i x s →
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 330 ∧
          ∃ A L, Base P ((List.range' (i + 1) k).foldl (insStep P.Y s0) x) A L st.data ∧
            StkOk P.p A L rest ∧ st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 rest.length)
      ⟨s, sortindirectProg.toExecutable.addrOf 257⟩ := by
  intro k
  induction k with
  | zero => intro i x s hk hi; omega
  | succ k ih =>
    intro i x s hk hi hx hvb h
    obtain ⟨hs1, hv1⟩ := ins_vb P s0 nn i x hi hvb
    refine eventually_trans _ _ _ _ (ins_pass P hok s0 nn rest i x s hx hseg hvb hi hnn h) ?_
    rintro ⟨d, pc⟩ (⟨he, hpc, hp⟩ | ⟨he, hpc, hp⟩)
    · simp only at hpc; subst hpc
      obtain rfl : k = 0 := by omega
      exact .done _ ⟨rfl, hp⟩
    · simp only at hpc; subst hpc
      rw [List.range'_succ, List.foldl_cons]
      exact ih (i + 1) _ d (by omega) (by omega) (by rw [hs1, hx]) hv1 hp

/-- `InsB`. -/
theorem ins_b (P : Par) (hok : P.Ok) : InsB P := by
  intro a s0 nn rest s hd hnn
  have hout := hd.1
  have hob := outer_bounds hout
  have hvb : ∀ j, s0 ≤ j → j < s0 + nn → a[j]! < P.Y.size := fun j h1 h2 =>
    out_vals hok hout j (by omega) (by omega)
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  refine eventually_trans _ _ _ _ (ins_entry P a s0 nn rest s hd hnn) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hl⟩
  simp only at hpc; subst hpc
  refine eventually_weaken _ _ _ _ ?_ (ins_loop P hok s0 nn rest hseg hnn (nn - 1 - 0) 0 a d rfl
    (by omega) hob.1 hvb hl)
  rintro st ⟨hpc, A', L', hb', hstk', h9⟩
  refine ⟨hpc, outer_ins hout (by omega), A', L', ?_, hstk', h9⟩
  rw [insertion_eq]
  exact hb'


end Blocks

end Track4.Sp.Fn.Sortindirect
