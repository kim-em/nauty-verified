import Track4.Sp.Fn.Sortindirect.Part

/-!
# `sortindirect`'s partition block: the pushes (`PushB`, idx 223 → 330 / 244)

`L407be9` compares `ba = r10d`, `dc = r11d` and pushes the fragments of length `> 1` exactly as
`children` (smaller fragment on top): `push_main`, by cases on `ba ≤ dc`, `ba ≤ 1`, `dc ≤ 1`.
Paths through `L407f53` jump into `L407d8a` (idx 333) and replay `next_pop`'s tail (`pop333`);
paths with no push end at `L407d81` (idx 330); the dead branch (`dc < ba ≤ 1`, `dc > 1`) is
discharged by `omega`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortindirect.Part

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath Track4.Sp.Fn.Sortindirect
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC

theorem rd32 (v : Nat) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 ((BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat >>> 0)).toNat >>> 0) =
      BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq; simp

theorem rd32' (v : Nat) :
    BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat).toNat =
      BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq; simp

theorem cond_le1 (v : Nat) (h : v < 2 ^ 31) :
    ((BitVec.ofNat 32 v - 1#32).msb != ((BitVec.ofNat 32 v - 1#32).toInt != (BitVec.ofNat 32 v).toInt - 1) ||
      BitVec.ofNat 32 v - 1#32 == BitVec.zero 32) = decide (v ≤ 1) := by
  have := Track4.cond_le32 (BitVec.ofNat 32 v) 1#32
  rw [Track4.Search.Othernode.toInt32_ofNat h, show (1#32).toInt = 1 from rfl] at this
  simp only [Track4.Search.Othernode.toInt32_ofNat h] at this ⊢
  rw [this]; simp only [decide_eq_decide]; omega

theorem sext32n (k : Nat) (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  have := sext_ofNat k hk
  rwa [sw32_ofNat] at this

theorem shl16 (k : Nat) (_hk : k < 2 ^ 31) : BitVec.ofNat 64 k <<< 4 = BitVec.ofNat 64 (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem stk_off (rsp r : BitVec 64) (k : Nat) (hk : k < 2 ^ 31) (h : rsp = r - 592) (c : Int) :
    rsp + BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 (16 * k)).toNat).toInt * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 c = r - 592 + BitVec.ofNat 64 (16 * k) + BitVec.ofInt 64 c := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, toInt64_ofNat (by omega), h]
  rw [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, BitVec.ofInt_natCast]

theorem stk_a8 (r : BitVec 64) (k : Nat) :
    r - 592 + BitVec.ofNat 64 (16 * k) + BitVec.ofInt 64 (-96) = entA r k + 8 := by
  simp only [entA]
  generalize BitVec.ofNat 64 (16 * k) = z
  have : BitVec.ofInt 64 (-96) = -96#64 := rfl
  rw [this]; bv_omega

theorem stk_a0 (r : BitVec 64) (k : Nat) :
    r - 592 + BitVec.ofNat 64 (16 * k) + BitVec.ofInt 64 (-104) = entA r k := by
  simp only [entA]
  generalize BitVec.ofNat 64 (16 * k) = z
  have : BitVec.ofInt 64 (-104) = -104#64 := rfl
  rw [this]; bv_omega

theorem children_len (s0 nn ba dc : Nat) (rest : List (Nat × Nat)) :
    (children s0 nn ba dc rest).length =
      rest.length + (if 1 < ba then 1 else 0) + (if 1 < dc then 1 else 0) := by
  unfold children
  by_cases h1 : 1 < ba <;> by_cases h2 : 1 < dc <;> by_cases h3 : ba > dc <;> simp [h1, h2, h3] <;> omega

theorem stk_push {p : BitVec 64} {A L A' L' : Nat → Int} {rest : List (Nat × Nat)} {s1 n1 : Nat}
    (h : StkOk p A L rest) (hA : ∀ i < rest.length, A' i = A i) (hL : ∀ i < rest.length, L' i = L i)
    (ha : BitVec.ofInt 64 (A' rest.length) = p + BitVec.ofNat 64 (4 * s1))
    (hl : L' rest.length = (n1 : Int)) : StkOk p A' L' ((s1, n1) :: rest) := by
  intro i hi
  simp only [List.length_cons] at hi
  by_cases hi' : i < rest.length
  · rw [rev_lt _ _ _ hi', hA i hi', hL i hi']
    exact h i hi'
  · have : i = rest.length := by omega
    subst this
    rw [rev_top]
    exact ⟨ha, hl⟩

theorem upd_ne (f : Nat → Int) (k : Nat) (v : Int) (i : Nat) (h : i < k) : upd f k v i = f i := by
  unfold upd; simp [Nat.ne_of_lt h]

theorem upd_eq (f : Nat → Int) (k : Nat) (v : Int) : upd f k v k = v := by
  unfold upd; simp

theorem sub32 (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem sx2 (k : Nat) (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 k))) = BitVec.ofNat 64 k := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, sext32n _ hk]

theorem lea_x (r13 p : BitVec 64) (s0 j : Nat) (h : r13 = p + BitVec.ofNat 64 (4 * s0)) (hj : j < 2 ^ 31) :
    BitVec.ofInt 64 (BitVec.ofNat 64 (UInt64.ofBitVec r13).toNat).toInt +
        BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0) =
      p + BitVec.ofNat 64 (4 * (s0 + j)) := by
  have e1 : (BitVec.ofNat 64 j).toInt = (j : Int) := toInt64_ofNat (by omega)
  have e2 : BitVec.ofInt 64 (BitVec.ofNat 64 (UInt64.ofBitVec r13).toNat).toInt = r13 := by simp
  rw [e1, e2, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero, h, BitVec.add_assoc]
  congr 1
  rw [show (j : Int) * ((4 : Nat) : Int) = ((4 * j : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem inc32 (u : UInt64) (k : Nat) (h : u.toBitVec.setWidth 32 = BitVec.ofNat 32 k) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (1#32 + BitVec.ofNat 32 ((BitVec.ofNat 64 (u.toBitVec.toNat >>> 0)).toNat >>> 0))) =
      BitVec.ofNat 32 (k + 1) := by
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  rw [h]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 2000000 in
/-- `L407d8a` (idx 333): `next_pop` after its `je`. -/
theorem pop333 (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData)
    (hout : P.Out a ((s0, nn) :: rest)) (A L : Nat → Int) (hb : Base P a A L s)
    (hstk : StkOk P.p A L ((s0, nn) :: rest))
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (rest.length + 1)) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 244 ∧ AtPop P a s0 nn rest st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 333⟩ := by
  have hb' := hb
  obtain ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩ := hb'
  have hob := outer_bounds hout
  have hlen : ((s0, nn) :: rest).length ≤ 30 := by
    refine Deep.length_lt hok.2.1 hob.2.2.2.2.2.2 ?_
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hob.2.2.1
    · exact (hob.2.2.2.2.2.1 p hp).1
  simp only [List.length_cons] at hlen
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  sym => kstep 0; kstep 1; tactic =>
  simp only [address_size]
  rw [lea_dec s.regs.r9 rest.length _ (by decide) hr9 (by omega)]
  sym => kstep 1; kstep 1; tactic =>
  rename_i w
  have hw : w = BitVec.ofNat 64 rest.length := by
    simp (config := { zetaDelta := true }) [Nat.mod_eq_of_lt (show rest.length < 2 ^ 64 by omega)]
  clear_value w
  subst hw
  rw [sext_ofNat _ (by omega)]
  sym => kstep 1; kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; tactic =>
  have h16 : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64
      (BitVec.ofNat 64 rest.length).toNat).toNat).toNat).toNat <<< 4 =
      BitVec.ofNat 64 (16 * rest.length) := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  simp only [h16]
  obtain ⟨FL, hL⟩ := stk_len_load hmem (k := rest.length) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hL (by
      simp (config := { zetaDelta := true })
      rw [hrsp, Nat.mod_eq_of_lt (by omega)]
      generalize BitVec.ofNat 64 (16 * rest.length) = z
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  have hL0 : L rest.length = (nn : Int) := by
    have := (hstk rest.length (by simp)).2
    rw [this, rev_top]
  refine .done _ ⟨rfl, hout, A, L, ⟨vs, l0, l1, l2, hsav, ?_, hdf, hr12, by rw [hr]; exact hmem⟩, hstk, rfl, ?_, ?_⟩
  · simp only; rw [hrsp, hr]
  · simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [← hr9, UInt64.toNat, BitVec.ofNat_toNat]
  · simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, hL0, BitVec.ofInt_natCast]

/-- The post of `PushB` for the stack `stk`. -/
def Post (P : Par) (x : Array Nat) (stk : List (Nat × Nat)) (st : MachineState) : Prop :=
  (st.pc = sortindirectProg.toExecutable.addrOf 330 ∧ AtNext P x stk st.data) ∨
    ∃ s1 n1 rest1, stk = (s1, n1) :: rest1 ∧ st.pc = sortindirectProg.toExecutable.addrOf 244 ∧
      AtPop P x s1 n1 rest1 st.data

set_option maxHeartbeats 2000000 in
theorem push_main (P : Par) (hok : P.Ok) (x : Array Nat) (s0 nn ba dc : Nat) (rest : List (Nat × Nat))
    (s : MachineData)
    (hout : P.Out x (children s0 nn ba dc rest)) (hlr : ba + dc < nn) (hnn : nn < 2 ^ 31)
    (hseg : s0 + nn ≤ P.X.size) (hcl : (children s0 nn ba dc rest).length ≤ 30)
    (hps : PSb P s0 nn rest x ba dc s)
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 ba)
    (h11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 dc) :
    Eventually (step1 sortindirectProg.toExecutable) (Post P x (children s0 nn ba dc rest))
      ⟨s, sortindirectProg.toExecutable.addrOf 223⟩ := by
  have hba : ba < 2 ^ 31 := by omega
  have hdc : dc < 2 ^ 31 := by omega
  have hps' := hps
  obtain ⟨A, L, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, hcm, hvb⟩ := hps'
  obtain ⟨hstk, hA0, h13, h15, h9, h14⟩ := hcm
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have h330 : children s0 nn ba dc rest = rest → ∀ st : MachineData, st.regs.rsp = s.regs.rsp →
      st.df = s.df → st.regs.r12 = s.regs.r12 → st.dmem = s.dmem → st.regs.r9 = s.regs.r9 →
      AtNext P x (children s0 nn ba dc rest) st := by
    intro hch st e1 e2 e3 e4 e5
    refine ⟨hout, A, L, ⟨vs, nn, ba, dc, hsav, by rw [e1, hrsp, hr], by rw [e2, hdf], by rw [e3, hr12],
      by rw [e4, hr]; exact hmem⟩, by rw [hch]; exact hstk, by rw [hch, e5, h9]⟩
  have e9 : BitVec.ofNat 32 s.regs.r9.toNat = BitVec.ofNat 32 rest.length := by
    rw [← h9, UInt64.toNat, BitVec.ofNat_toNat]
  have e14 : BitVec.ofNat 32 s.regs.r14.toNat = BitVec.ofNat 32 (rest.length + 1) := by
    rw [← h14, UInt64.toNat, BitVec.ofNat_toNat]
  have e15 : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 nn := by
    rw [← h15, UInt64.toNat, BitVec.ofNat_toNat]
  sym => kstep 0; kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 ba - BitVec.ofNat 32 dc := by
    simp (config := { zetaDelta := true }) only [h10, h11, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v; subst hv
  have e10 : BitVec.ofNat 32 s.regs.r10.toNat = BitVec.ofNat 32 ba := by
    rw [← h10, UInt64.toNat, BitVec.ofNat_toNat]
  have e11 : BitVec.ofNat 32 s.regs.r11.toNat = BitVec.ofNat 32 dc := by
    rw [← h11, UInt64.toNat, BitVec.ofNat_toNat]
  sym => kstep 1; tactic =>
  simp only [e10, e11]
  rw [Track4.cond_le32, Track4.Search.Othernode.toInt32_ofNat hba, Track4.Search.Othernode.toInt32_ofNat hdc]
  by_cases hle : ba ≤ dc
  · simp only [Int.ofNat_le, hle, decide_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := l2_load hmem
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by simp (config := { zetaDelta := true }); rw [hrsp]; bv_omega)
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [ld32]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 dc - 1#32 := by
      simp (config := { zetaDelta := true }) only [rd32]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    simp only [rd32']
    rw [cond_le1 _ hdc]
    by_cases hd1 : dc ≤ 1
    · simp only [hd1, decide_true, ↓reduceIte]
      obtain ⟨F1, hl1⟩ := l1_load hmem
      generalize hB : ((ba : Nat) : Int) = B at hl1
      sym =>
      kstep 0
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hl1 (by simp (config := { zetaDelta := true }); rw [hrsp]; bv_omega)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      rename_i v st
      have hv : v = BitVec.ofNat 32 ba - 1#32 := by
        simp (config := { zetaDelta := true }) only [← hB, ld32]
      have hle : ((st.sf != st.of) || st.zf) = decide (ba ≤ 1) := by
        simp (config := { zetaDelta := true }) only [← hB, ld32, hv]
        exact cond_le1 _ hba
      clear_value st v
      subst hv
      sym => kstep 1; tactic =>
      simp only [hle]
      have hb1 : ba ≤ 1 := by omega
      simp only [hb1, decide_true, ↓reduceIte]
      have hch : children s0 nn ba dc rest = rest := by
        unfold children; simp [show ¬ ba > dc by omega, show ¬ 1 < dc by omega, show ¬ 1 < ba by omega]
      sym => kstep 0; tactic =>
      exact .done _ (Or.inl ⟨rfl, h330 hch _ rfl rfl rfl rfl rfl⟩)
    · simp only [hd1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hk : rest.length + 1 ≤ 30 := by
        have := children_len s0 nn ba dc rest
        simp only [show 1 < dc by omega, ↓reduceIte] at this; omega
      sym => kstep 1; tactic =>
      rename_i v sv
      have hv : v = BitVec.ofNat 32 (nn - dc) := by
        simp (config := { zetaDelta := true }) only [e15, rd32, rd32', ofNat_toNat_shr0, BitVec.setWidth_eq]
        rw [h15, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
        exact sub32 nn dc (by omega) (by omega)
      clear_value v; subst hv
      sym => kstep 1; kstep 1; tactic =>
      simp only [e9, sext32n _ (by omega : rest.length < 2 ^ 31), sx2 _ (by omega : nn - dc < 2 ^ 31),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      sym => kstep 1; tactic =>
      rename_i cnt
      have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False', ite_True']
      sym => kstep 0; tactic =>
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, shl16 _ (by omega : rest.length < 2 ^ 31)]
      obtain ⟨F1, hl1⟩ := l1_load hmem
      generalize hB : ((ba : Nat) : Int) = B at hl1
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hl1 (by simp (config := { zetaDelta := true }); rw [hrsp]; bv_omega)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      rename_i v st
      have hv : v = BitVec.ofNat 32 ba - 1#32 := by
        simp (config := { zetaDelta := true }) only [← hB, ld32]
      have hle : ((st.sf != st.of) || st.zf) = decide (ba ≤ 1) := by
        simp (config := { zetaDelta := true }) only [← hB, ld32, hv]
        exact cond_le1 _ hba
      clear_value st v
      subst hv
      sym => kstep 1; tactic =>
      simp only [address_size, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [lea_x s.regs.r13.toBitVec P.p s0 (nn - dc) h13 (by omega), show s0 + (nn - dc) = s0 + nn - dc by omega]
      obtain ⟨FL, hL⟩ := stk_len_load hmem (k := rest.length) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hL (by
          simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
            ofNat64_toNat, BitVec.ofInt_toInt]
          rw [stk_off _ r _ (by omega) hrsp, stk_a8])
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
      rw [stk_off _ r _ (by omega) hrsp, stk_a8, rd32', Track4.Search.Othernode.toInt32_ofNat hdc]
      have hm1 := stk_len_store hmem (k := rest.length) (by omega) (dc : Int)
      obtain ⟨FA, hA⟩ := stk_addr_load hm1 (k := rest.length) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hA (by
          simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
            ofNat64_toNat, BitVec.ofInt_toInt]
          rw [stk_off _ r _ (by omega) hrsp, stk_a0])
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
      rw [stk_off _ r _ (by omega) hrsp, stk_a0]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hm2 := stk_addr_store hm1 (k := rest.length) (by omega)
        (P.p + BitVec.ofNat 64 (4 * (s0 + nn - dc))).toInt
      have hst1 : StkOk P.p (upd A rest.length (P.p + BitVec.ofNat 64 (4 * (s0 + nn - dc))).toInt)
          (upd L rest.length dc) ((s0 + nn - dc, dc) :: rest) :=
        stk_push hstk (fun i hi => upd_ne A _ _ i hi) (fun i hi => upd_ne L _ _ i hi)
          (by rw [upd_eq, BitVec.ofInt_toInt]) (upd_eq L _ _)
      sym => kstep 1; tactic =>
      simp only [hle]
      by_cases hb1 : ba ≤ 1
      · simp only [hb1, decide_true, ↓reduceIte]
        have hch : children s0 nn ba dc rest = (s0 + nn - dc, dc) :: rest := by
          unfold children; simp [show ¬ ba > dc by omega, show 1 < dc by omega, show ¬ 1 < ba by omega]
        sym => kstep 0; kstep 1; kstep 1; tactic =>
        rw [hch] at hout ⊢
        refine eventually_weaken _ _ _ _ (fun st h => Or.inr ⟨_, _, rest, rfl, h⟩) ?_
        refine pop333 P hok x _ _ rest _ hout _ _
          ⟨vs, nn, ba, dc, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hm2⟩ hst1 ?_
        simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
        rw [← h14, UInt64.toNat, BitVec.ofNat_toNat]
      · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hk2 : rest.length + 2 ≤ 30 := by
          have := children_len s0 nn ba dc rest
          simp only [show 1 < ba by omega, show 1 < dc by omega, ↓reduceIte] at this; omega
        obtain ⟨F1', hl1'⟩ := l1_load hm2
        sym =>
        kstep 0
        kstep 1
        case h_mem => tactic =>
          exact sep_at_eq' hl1' (by simp (config := { zetaDelta := true }); rw [hrsp]; bv_omega)
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        kstep 1
        tactic =>
        simp only [ld32, e14, sext32n _ (by omega : rest.length + 1 < 2 ^ 31), BitVec.ofNat_toNat, BitVec.setWidth_eq]
        sym => kstep 1; tactic =>
        rename_i cnt
        have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
        clear_value cnt; subst hcnt
        sym => kstep 0; tactic =>
        simp only [ite_False', ite_True']
        sym => kstep 0; tactic =>
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, shl16 _ (by omega : rest.length + 1 < 2 ^ 31)]
        obtain ⟨FA2, hA2⟩ := stk_addr_load hm2 (k := rest.length + 1) (by omega)
        sym =>
        kstep 1
        case h_mem => tactic =>
          exact sep_at_eq' hA2 (by
            simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
              ofNat64_toNat, BitVec.ofInt_toInt]
            rw [stk_off _ r _ (by omega) hrsp, stk_a0])
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        tactic =>
        simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
        rw [stk_off _ r _ (by omega) hrsp, stk_a0]
        have hm3 := stk_addr_store hm2 (k := rest.length + 1) (by omega) s.regs.r13.toBitVec.toInt
        obtain ⟨FL2, hL2⟩ := stk_len_load hm3 (k := rest.length + 1) (by omega)
        sym =>
        kstep 1
        kstep 1
        case h_mem => tactic =>
          exact sep_at_eq' hL2 (by
            simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
              ofNat64_toNat, BitVec.ofInt_toInt]
            rw [stk_off _ r _ (by omega) hrsp, stk_a8])
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        tactic =>
        simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
        rw [stk_off _ r _ (by omega) hrsp, stk_a8, rd32', Track4.Search.Othernode.toInt32_ofNat hba]
        have hm4 := stk_len_store hm3 (k := rest.length + 1) (by omega) (ba : Int)
        have hch : children s0 nn ba dc rest = (s0, ba) :: (s0 + nn - dc, dc) :: rest := by
          unfold children; simp [show ¬ ba > dc by omega, show 1 < dc by omega, show 1 < ba by omega]
        have hst2 : StkOk P.p (upd (upd A rest.length (P.p + BitVec.ofNat 64 (4 * (s0 + nn - dc))).toInt)
            (rest.length + 1) s.regs.r13.toBitVec.toInt)
            (upd (upd L rest.length dc) (rest.length + 1) ba) ((s0, ba) :: (s0 + nn - dc, dc) :: rest) :=
          stk_push hst1 (fun i hi => upd_ne _ _ _ i (by simpa using hi))
            (fun i hi => upd_ne _ _ _ i (by simpa using hi))
            (by simp only [List.length_cons, upd_eq, BitVec.ofInt_toInt]; exact h13)
            (by simp only [List.length_cons, upd_eq])
        sym => kstep 1; kstep 1; kstep 1; kstep 0; tactic =>
        rw [hch] at hout ⊢
        refine .done _ (Or.inr ⟨_, _, _, rfl, rfl, hout, _, _,
          ⟨vs, nn, ba, dc, hsav, by simp only; rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hm4⟩, hst2, ?_, ?_, ?_⟩)
        · simp (config := { zetaDelta := true }) only
          rw [e14, sext32n _ (by omega)]; rfl
        · simp (config := { zetaDelta := true }) only
          exact inc32 _ _ h14
        · simp (config := { zetaDelta := true }) only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
            BitVec.setWidth_eq]
  · simp only [Int.ofNat_le, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 ba - 1#32 := by
      simp (config := { zetaDelta := true }) only [h10, ofNat_toNat_shr0, BitVec.setWidth_eq]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    simp only [e10]
    rw [cond_le1 _ hba]
    by_cases hb1 : ba ≤ 1
    · simp only [hb1, decide_true, ↓reduceIte]
      sym => kstep 0; kstep 1; tactic =>
      rename_i v sv
      have hv : v = BitVec.ofNat 32 dc - 1#32 := by
        simp (config := { zetaDelta := true }) only [h11, ofNat_toNat_shr0, BitVec.setWidth_eq]
      clear_value v; subst hv
      sym => kstep 1; tactic =>
      simp only [e11]
      rw [cond_le1 _ hdc]
      have hd1 : dc ≤ 1 := by omega
      simp only [hd1, decide_true, ↓reduceIte]
      have hch : children s0 nn ba dc rest = rest := by
        unfold children; simp [show ¬ 1 < dc by omega, show ¬ 1 < ba by omega]
      sym => kstep 0; tactic =>
      exact .done _ (Or.inl ⟨rfl, h330 hch _ rfl rfl rfl rfl rfl⟩)
    · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hk : rest.length + 1 ≤ 30 := by
        have := children_len s0 nn ba dc rest
        simp only [show 1 < ba by omega, ↓reduceIte] at this; omega
      sym => kstep 1; kstep 1; tactic =>
      rename_i cnt
      have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False', ite_True']
      sym => kstep 0; tactic =>
      simp only [e9, sext32n _ (by omega : rest.length < 2 ^ 31), BitVec.ofNat_toNat, BitVec.setWidth_eq,
        shl16 _ (by omega : rest.length < 2 ^ 31)]
      obtain ⟨FL, hL⟩ := stk_len_load hmem (k := rest.length) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hL (by
          simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
            ofNat64_toNat, BitVec.ofInt_toInt]
          rw [stk_off _ r _ (by omega) hrsp, stk_a8])
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
      rw [stk_off _ r _ (by omega) hrsp, stk_a8, e10, Track4.Search.Othernode.toInt32_ofNat hba]
      have hm1 := stk_len_store hmem (k := rest.length) (by omega) (ba : Int)
      have hst1 : StkOk P.p A (upd L rest.length ba) ((s0, ba) :: rest) :=
        stk_push hstk (fun _ _ => rfl) (fun i hi => upd_ne L _ _ i hi) hA0 (upd_eq L _ _)
      sym => kstep 1; tactic =>
      rename_i v sv
      have hv : v = BitVec.ofNat 32 dc - 1#32 := by
        simp (config := { zetaDelta := true }) only [h11, ofNat_toNat_shr0, BitVec.setWidth_eq]
      clear_value v; subst hv
      sym => kstep 1; tactic =>
      simp only [e11]
      rw [cond_le1 _ hdc]
      by_cases hd1 : dc ≤ 1
      · simp only [hd1, decide_true, ↓reduceIte]
        have hch : children s0 nn ba dc rest = (s0, ba) :: rest := by
          unfold children; simp [show ba > dc by omega, show ¬ 1 < dc by omega, show 1 < ba by omega]
        sym => kstep 0; kstep 1; kstep 1; tactic =>
        rw [hch] at hout ⊢
        refine eventually_weaken _ _ _ _ (fun st h => Or.inr ⟨s0, ba, rest, rfl, h⟩) ?_
        refine pop333 P hok x s0 ba rest _ hout A (upd L rest.length ba)
          ⟨vs, nn, ba, dc, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hm1⟩ hst1 ?_
        simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
        rw [← h14, UInt64.toNat, BitVec.ofNat_toNat]
      · simp only [hd1, decide_false, Bool.false_eq_true, ↓reduceIte]
        sym => kstep 0; kstep 1; tactic =>
        rename_i v sv
        have hv : v = BitVec.ofNat 32 (nn - dc) := by
          simp (config := { zetaDelta := true }) only [e11, e15, ofNat_toNat_shr0, BitVec.setWidth_eq]
          rw [h15, h11]; exact sub32 nn dc (by omega) (by omega)
        clear_value v; subst hv
        sym => kstep 1; kstep 1; tactic =>
        simp only [e14, sext32n _ (by omega : rest.length + 1 < 2 ^ 31), sx2 _ (by omega : nn - dc < 2 ^ 31),
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
        sym => kstep 1; tactic =>
        rename_i cnt
        have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
        clear_value cnt; subst hcnt
        sym => kstep 0; tactic =>
        simp only [ite_False', ite_True']
        sym => kstep 0; kstep 1; kstep 1; tactic =>
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, shl16 _ (by omega : rest.length + 1 < 2 ^ 31)]
        rw [lea_x s.regs.r13.toBitVec P.p s0 (nn - dc) h13 (by omega), e11]
        have hk2 : rest.length + 2 ≤ 30 := by
          have := children_len s0 nn ba dc rest
          simp only [show 1 < ba by omega, show 1 < dc by omega, ↓reduceIte] at this; omega
        obtain ⟨FL2, hL2⟩ := stk_len_load hm1 (k := rest.length + 1) (by omega)
        sym =>
        kstep 1
        case h_mem => tactic =>
          exact sep_at_eq' hL2 (by
            simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
              ofNat64_toNat, BitVec.ofInt_toInt]
            rw [stk_off _ r _ (by omega) hrsp, stk_a8])
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        tactic =>
        simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
        rw [stk_off _ r _ (by omega) hrsp, stk_a8, e11, Track4.Search.Othernode.toInt32_ofNat hdc]
        have hm2 := stk_len_store hm1 (k := rest.length + 1) (by omega) (dc : Int)
        obtain ⟨FA2, hA2⟩ := stk_addr_load hm2 (k := rest.length + 1) (by omega)
        sym =>
        kstep 1
        case h_mem => tactic =>
          exact sep_at_eq' hA2 (by
            simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
              ofNat64_toNat, BitVec.ofInt_toInt]
            rw [stk_off _ r _ (by omega) hrsp, stk_a0])
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        tactic =>
        simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
        rw [stk_off _ r _ (by omega) hrsp, stk_a0]
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [show s0 + (nn - dc) = s0 + nn - dc by omega]
        have hm3 := stk_addr_store hm2 (k := rest.length + 1) (by omega)
          (P.p + BitVec.ofNat 64 (4 * (s0 + nn - dc))).toInt
        have hch : children s0 nn ba dc rest = (s0 + nn - dc, dc) :: (s0, ba) :: rest := by
          unfold children; simp [show ba > dc by omega, show 1 < dc by omega, show 1 < ba by omega]
        have hst2 : StkOk P.p (upd A (rest.length + 1) (P.p + BitVec.ofNat 64 (4 * (s0 + nn - dc))).toInt)
            (upd (upd L rest.length ba) (rest.length + 1) dc) ((s0 + nn - dc, dc) :: (s0, ba) :: rest) :=
          stk_push hst1 (fun i hi => upd_ne A _ _ i (by simpa using hi))
            (fun i hi => upd_ne _ _ _ i (by simpa using hi)) (by simp only [List.length_cons, upd_eq, BitVec.ofInt_toInt]) (by simp only [List.length_cons, upd_eq])
        sym => kstep 1; kstep 1; kstep 0; tactic =>
        rw [hch] at hout ⊢
        refine .done _ (Or.inr ⟨_, _, _, rfl, rfl, hout, _, _,
          ⟨vs, nn, ba, dc, hsav, by simp only; rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hm3⟩, hst2, ?_, ?_, ?_⟩)
        · simp (config := { zetaDelta := true }) only
          rw [e14, sext32n _ (by omega)]; rfl
        · simp (config := { zetaDelta := true }) only
          exact inc32 _ _ h14
        · simp (config := { zetaDelta := true }) only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
            BitVec.setWidth_eq]

/-- `PushB`. -/
theorem push_b (P : Par) (hok : P.Ok) : PushB P := by
  intro a s0 nn rest s hout hn ⟨hps, h10, h11⟩
  have hob := outer_bounds hout
  have hout' := outer_part hout (by omega)
  have hpr := (partition_proper a P.Y s0 nn (by rw [hob.1]; omega) (by omega)).1
  have hl := hok.2.1
  have hcl : (children s0 nn (partition a P.Y s0 nn).2.1 (partition a P.Y s0 nn).2.2 rest).length ≤ 30 := by
    obtain ⟨-, -, -, ⟨-, -, h3⟩, hd⟩ := hout'
    exact Deep.length_lt hok.2.1 hd (fun p hp => (h3 p hp).1)
  exact push_main P hok _ s0 nn _ _ rest s hout' hpr (by omega) (by omega) hcl hps h10 h11

end Blocks

end Track4.Sp.Fn.Sortindirect.Part
