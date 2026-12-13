import Track4.Sp.Fn.Sortindirect.PartSimd
import Track4.Sp.Fn.Memcpy

/-!
# `sortindirect`'s left block swap: `RunLB` (idx 66 → 147)

* `runl_pre` (66 → 85): `ba = b - aa`, `dc = d - c` spilled, `left = min (aa - s0) ba` in `esi`/`r8`,
  `rcx = x0 + 4 (b - left)` (`LQ`), and the flags of `test %esi,%esi`.
* the swap of `[s0, s0 + left)` with `[b - left, b)`: the scalar loop `L407fac` (`rl_sc_entry`), the
  16-byte loop `L407a70`, the 8-byte step `L407ab2` (`rl_two`, `movq`) and the last cell `L407ae9`
  (`rl_one1`). Every chunk is two block loads and two block stores (`blk_load`, `blk_store`, `ovl_swap`).
* `rl_q_tail` (113 → 147), `rl_sw` (86 → 147: alias test, `left = 1`, `left ≤ 3`, 16-byte loop), `rl_jle` (85),
  and `runl_b : RunLB P`.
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

theorem subP (p : BitVec 64) (a b : Nat) (h : a ≤ b) (hb : p.toNat + 4 * b < 2 ^ 64) :
    (p + BitVec.ofNat 64 (4 * b)) - (p + BitVec.ofNat 64 (4 * a)) = BitVec.ofNat 64 (4 * (b - a)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sar2 (m : Nat) (h : 4 * m < 2 ^ 63) :
    (BitVec.ofNat 64 (4 * m)).sshiftRight 2 = BitVec.ofNat 64 m := by
  rw [BitVec.sshiftRight_eq_of_msb_false (by simp [BitVec.msb_eq_decide]; omega)]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem stk_m112 (rsp : UInt64) (r : BitVec 64) (h : rsp.toBitVec = r - 0x250) :
    rsp.toBitVec + BitVec.ofInt 64 (-112) = r - 0x2c0 := by
  rw [h]; bv_omega
theorem subM4 (p y z : BitVec 64) (c d : Nat) (hy : y + 4 = p + BitVec.ofNat 64 (4 * d))
    (hz : z + 4 = p + BitVec.ofNat 64 (4 * c)) (h : c ≤ d) (hb : p.toNat + 4 * d < 2 ^ 64) :
    y - z = BitVec.ofNat 64 (4 * (d - c)) := by
  have e : y - z = (y + 4) - (z + 4) := by bv_omega
  rw [e, hy, hz]; exact subP p c d h hb

theorem subB (p : BitVec 64) (b k : Nat) (h : k ≤ b) (hb : p.toNat + 4 * b < 2 ^ 64) :
    (p + BitVec.ofNat 64 (4 * b)) - BitVec.ofNat 64 (4 * k) = p + BitVec.ofNat 64 (4 * (b - k)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem stk_m108 (rsp : UInt64) (r : BitVec 64) (h : rsp.toBitVec = r - 0x250) :
    rsp.toBitVec + BitVec.ofInt 64 (-108) = r - 0x2bc := by
  rw [h]; bv_omega

theorem lea4 (m : Nat) (h : m < 2 ^ 31) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 m).toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (4 * m) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, toInt64_ofNat (by omega)]
  exact l4nn m h

/-- idx 86 / 147: after the spills, `left` in `esi`, `r8`, `4 left` in `rbp`, `rcx = x0 + b - left`. -/
def LQ (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (x : Array Nat) (aa b c d lf : Nat)
    (s : MachineData) : Prop :=
  PSb P s0 nn rest x (b - aa) (d - c) s ∧
    s.regs.rdx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.rax.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d) ∧
    s.regs.r10.toBitVec = BitVec.ofNat 64 (b - aa) ∧ s.regs.r11.toBitVec = BitVec.ofNat 64 (d - c) ∧
    s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 lf ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 lf ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * lf) ∧
    s.regs.rcx.toBitVec = P.p + BitVec.ofNat 64 (4 * (b - lf))

theorem tz32 (m : Nat) (h : m < 2 ^ 31) :
    (((BitVec.ofNat 32 m).msb != false) || (BitVec.ofNat 32 m == BitVec.zero 32)) = decide (m = 0) := by
  have hm : (BitVec.ofNat 32 m).msb = false := by simp [BitVec.msb_eq_decide]; omega
  rw [hm]
  by_cases h0 : m = 0
  · subst h0; rfl
  · have e : (BitVec.ofNat 32 m == BitVec.zero 32) = false := by
      rw [beq_eq_false_iff_ne]; intro he; have := congrArg BitVec.toNat he; simp [BitVec.zero] at this; omega
    rw [e]; simp [h0]

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 4000000 in
theorem runl_pre (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hn : 10 < nn) (hseg : s0 + nn ≤ P.X.size) (x : Array Nat) (aa b c d : Nat)
    (hnn : nn < 2 ^ 31) (hcb : c ≤ b) (hbd : Bd s0 nn aa b c d) (hps : PS P s0 nn rest x s)
    (hdx : s.regs.rdx.toBitVec = P.p + BitVec.ofNat 64 (4 * b))
    (hdi : s.regs.rdi.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c))
    (hax : s.regs.rax.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d))
    (h11 : s.regs.r11.toBitVec = P.p + BitVec.ofNat 64 (4 * aa)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 85 ∧
        LQ P s0 nn rest x aa b c d (min (aa - s0) (b - aa)) st.data ∧
        (st.data.status.sf != st.data.status.of || st.data.status.zf) = decide (min (aa - s0) (b - aa) = 0))
      ⟨s, sortindirectProg.toExecutable.addrOf 66⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, ⟨hstk, hA0, h13, h15, h9, h14⟩, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hp4 := hok.2.2.2.2.2.1
  have hpN := hok.2.2.2.2.2.2.1
  unfold Bd at hbd
  sym => kstep 0; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; tactic =>
  rename_i v10 _ vsi _
  have hv10 : v10 = BitVec.ofNat 64 (4 * (b - aa)) := by
    simp (config := { zetaDelta := true }) only [hdx, h11, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact subP P.p aa b (by omega) (by omega)
  have hvsi : vsi = BitVec.ofNat 64 (4 * (aa - s0)) := by
    simp (config := { zetaDelta := true }) only [h11, h13, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact subP P.p s0 aa (by omega) (by omega)
  clear_value v10 vsi; subst hv10 hvsi
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sar2 (b - aa) (by omega), sar2 (aa - s0) (by omega)]
  sym => kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 (b - aa) - BitVec.ofNat 32 (aa - s0) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, sw32_ofNat]
  clear_value v; subst hv
  obtain ⟨F1, hl1⟩ := l1_load hmem
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      exact (stk_m112 _ _ hrsp).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat (show b - aa < 2 ^ 31 by omega), add_ofInt0]
  rw [stk_m112 _ _ hrsp]
  have hm1 := l1_store hmem ((b - aa : Nat) : Int)
  sym => kstep 1; tactic =>
  rename_i w
  obtain ⟨lf, hlf⟩ : ∃ lf, lf = min (aa - s0) (b - aa) := ⟨_, rfl⟩
  have hw : w = BitVec.ofNat 32 lf := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', BitVec.setWidth_eq, sw32_ofNat]
    rw [cm_le (show b - aa < 2 ^ 31 by omega) (show aa - s0 < 2 ^ 31 by omega), ite32]
    congr 1; rw [hlf, Nat.min_def]; split <;> split <;> omega
  clear_value w; subst hw
  sym => kstep 1; tactic =>
  rename_i v11 s11
  have hv11 : v11 = BitVec.ofNat 64 (4 * (d - c)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact subM4 P.p _ _ c d hax hdi (by omega) (by omega)
  clear_value v11; subst hv11
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False']
  sym => kstep 0; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sar2 (d - c) (by omega)]
  have hl31 : lf < 2 ^ 31 := by rw [hlf]; omega
  sym => kstep 1; tactic =>
  obtain ⟨F2, hl2⟩ := l2_load hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      exact (stk_m108 _ _ hrsp).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, sw32_ofNat, Track4.Search.Othernode.toInt32_ofNat (show d - c < 2 ^ 31 by omega), add_ofInt0]
  rw [stk_m108 _ _ hrsp]
  have hm2 := l2_store hm1 ((d - c : Nat) : Int)
  sym => kstep 1; tactic =>
  simp only [sx2 _ hl31, address_size, BitVec.setWidth_eq, lea4 _ hl31]
  sym => kstep 1; tactic =>
  rename_i vcx scx
  have hvcx : vcx = P.p + BitVec.ofNat 64 (4 * (b - lf)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdx]
    exact subB P.p b _ (by rw [hlf]; omega) (by omega)
  clear_value vcx; subst hvcx
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 (lf) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, rdw, rdw', BitVec.and_self]
  clear_value vt
  subst hlf
  exact .done _ ⟨rfl, ⟨⟨A, L, ⟨vs, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hm2⟩,
    ⟨hstk, hA0, h13, h15, h9, h14⟩, hvb⟩, hdx, hax, rfl, rfl, rdw' _, rfl, rfl, rfl⟩,
    by show ((vt.msb != false) || (vt == BitVec.zero 32)) = _; rw [hvt]; exact tz32 _ hl31⟩


def Kp (s st : MachineData) : Prop :=
  st.regs.rsp = s.regs.rsp ∧ st.df = s.df ∧ st.regs.r12 = s.regs.r12 ∧ st.regs.r13 = s.regs.r13 ∧
    st.regs.r15 = s.regs.r15 ∧ st.regs.r9 = s.regs.r9 ∧ st.regs.r14 = s.regs.r14 ∧
    st.regs.rdx = s.regs.rdx ∧ st.regs.rax = s.regs.rax ∧ st.regs.r10 = s.regs.r10 ∧
    st.regs.r11 = s.regs.r11

theorem addrM4 (p : BitVec 64) (u : Nat) :
    p + BitVec.ofNat 64 (4 * (u + 1)) + BitVec.ofInt 64 (-4) = p + BitVec.ofNat 64 (4 * u) := by
  rw [← m4_of p u, show BitVec.ofInt 64 (-4) = -4#64 from rfl]
  generalize p + BitVec.ofNat 64 (4 * u) = z
  bv_omega

def SwP (s0 : MachineData) (p : BitVec 64) (N : Nat) (R : Mem 64 → Prop) (y : Array Nat)
    (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R) ∧ Kp s0 st

/-- The scalar swap loop's head `L407fb8` after `t` swaps. -/
def ScI (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop) (i j k t : Nat)
    (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j t x)) N ⋆ R) ∧ Kp s0 st ∧
    st.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * (i + t)) ∧
    st.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * (j + t)) ∧
    st.regs.r8.toBitVec = p + BitVec.ofNat 64 (4 * (i + k))

theorem z64c (p : BitVec 64) (a b : Nat) (ha : p.toNat + 4 * a < 2 ^ 64) (hb : p.toNat + 4 * b < 2 ^ 64) :
    ((p + BitVec.ofNat 64 (4 * a)) - (p + BitVec.ofNat 64 (4 * b)) == BitVec.zero 64) = decide (a = b) := by
  rw [Track4.cond_z64]; simp only [decide_eq_decide]; constructor
  · intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_add] at this; omega
  · rintro rfl; rfl

set_option maxHeartbeats 2000000 in
theorem rl_sc_body (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k t : Nat) (hij : i + k ≤ j) (hjN : j + k ≤ N) (htk : t < k) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j t x)) N ⋆ R) (hkp : Kp s0 s)
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * (i + t)))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * (j + t)))
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (4 * (i + k))) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      (st.pc = sortindirectProg.toExecutable.addrOf 505 ∧ t + 1 < k ∧ ScI s0 p x N R i j k (t + 1) st.data) ∨
      (st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ SwP s0 p N R (swapRun i j k x) st.data))
      ⟨s, sortindirectProg.toExecutable.addrOf 505⟩ := by
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := j + t) (k := 1) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := i + t) (k := 1) (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      exact hcx.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      exact hsi.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  kstep 1
  tactic =>
  rename_i vsi ssi vcx scx
  have hvsi : vsi = p + BitVec.ofNat 64 (4 * (i + t + 1)) := by
    simp (config := { zetaDelta := true }) only [hsi, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]; exact m4_of p (i + t)
  have hvcx : vcx = p + BitVec.ofNat 64 (4 * (j + t + 1)) := by
    simp (config := { zetaDelta := true }) only [hcx, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]; exact m4_of p (j + t)
  clear_value vsi vcx; subst hvsi hvcx
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (addrM4 p (i + t)).symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, addrM4, rdw']
  have hy := swapRun_size i j t x
  have m1 := blk_store hmem (i := i + t) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt (swapRun i j t x)) (j + t)
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + t) (k := 1) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      exact (addrM4 p (j + t)).symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, addrM4, rdw']
  have m2 := blk_store m1 (i := j + t) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt (swapRun i j t x)) (i + t)
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  rw [ovl_swap _ (i + t) (j + t) 1 (by omega) (by omega) (by omega), ← swapRun_add] at m2
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : (vz == BitVec.zero 64) = decide (k = t + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h8]
    rw [z64c p (i + t + 1) (i + k) (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases hk1 : k = t + 1
  · simp only [hk1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    subst hk1
    exact .done _ (Or.inr ⟨rfl, m2, hkp⟩)
  · simp only [hk1, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, m2, hkp, rfl, rfl, h8⟩)

theorem leaR (a b : UInt64) (p : BitVec 64) (i k : Nat) (ha : a.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hb : b.toBitVec = BitVec.ofNat 64 k) (hk : k < 2 ^ 31) :
    BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt + BitVec.ofInt 64 ((BitVec.ofNat 64 b.toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = p + BitVec.ofNat 64 (4 * (i + k)) := by
  have e1 : (BitVec.ofNat 64 b.toNat).toInt = (k : Int) := by rw [ofNat64_toNat, hb]; exact toInt64_ofNat (by omega)
  rw [e1, ofNat64_toNat, BitVec.ofInt_toInt, ha, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
    BitVec.add_assoc]
  congr 1
  rw [show (k : Int) * ((4 : Nat) : Int) = ((4 * k : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem rl_sc_loop (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k : Nat) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) : ∀ n t s, k = t + n + 1 → ScI s0 p x N R i j k t s →
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ SwP s0 p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 505⟩ := by
  intro n
  induction n with
  | zero =>
    intro t s hk ⟨hm, hkp, hsi, hcx, h8⟩
    refine eventually_weaken _ _ _ _ ?_ (rl_sc_body s0 s p x N R i j k t hij hjN (by omega) hN hpN hm hkp hsi hcx h8)
    rintro st (⟨_, hlt, _⟩ | h)
    · omega
    · exact h
  | succ n ih =>
    intro t s hk ⟨hm, hkp, hsi, hcx, h8⟩
    refine eventually_trans _ _ _ _ (rl_sc_body s0 s p x N R i j k t hij hjN (by omega) hN hpN hm hkp hsi hcx h8) ?_
    rintro ⟨d, pc⟩ (⟨hpc, _, hI⟩ | ⟨hpc, hP⟩)
    · simp only at hpc; subst hpc
      exact ih (t + 1) d (by omega) hI
    · exact .done _ ⟨hpc, hP⟩

set_option maxHeartbeats 2000000 in
/-- `L407fac` (idx 501): the scalar block swap. -/
theorem rl_sc_entry (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ SwP s p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 501⟩ := by
  sym => kstep 0; kstep 1; tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  rw [leaR _ _ p i k h13 h8 hk31]
  sym => kstep 1; kstep 1; tactic =>
  exact rl_sc_loop s p x N R i j k hij hjN hN hpN (k - 1) 0 _ (by omega)
    ⟨hmem, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [h13, Nat.add_zero], by rw [hcx, Nat.add_zero], rfl⟩

set_option maxHeartbeats 2000000 in
/-- `L407ae9` (idx 142): the last single swap. -/
theorem rl_one1 (s : MachineData) (p : BitVec 64) (y : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (u v : Nat) (huv : u + 1 ≤ v) (hvN : v + 1 ≤ N) (hN : y.size = N)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R)
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * u))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * v)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ SwP s p N R (swapRun u v 1 y) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 142⟩ := by
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := u) (k := 1) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := v) (k := 1) (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      exact hdi.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      exact hcx.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      exact hdi.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, rdw', hdi, hcx]
  have m1 := blk_store hmem (i := u) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt y) v
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := v) (k := 1) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      exact hcx.symm)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, rdw', hcx]
  have m2 := blk_store m1 (i := v) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt y) u
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  rw [ovl_swap _ u v 1 (by omega) (by omega) (by omega)] at m2
  exact .done _ ⟨rfl, m2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem shl2 (q : Nat) (hq : q < 2 ^ 31) : BitVec.ofNat 64 q <<< 2 = BitVec.ofNat 64 (4 * q) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem leaR1 (a : UInt64) (p : BitVec 64) (i m : Nat) (ha : a.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hm : 4 * m < 2 ^ 63) :
    BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
        BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 (4 * m)).toNat).toInt * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = p + BitVec.ofNat 64 (4 * (i + m)) := by
  rw [ofNat64_toNat, BitVec.ofInt_toInt, ha, BitVec.ofNat_toNat, BitVec.setWidth_eq, toInt64_ofNat hm,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
  congr 1
  rw [show ((4 * m : Nat) : Int) * ((1 : Nat) : Int) = ((4 * m : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem subadd (p : BitVec 64) (j k q : Nat) (hq : q ≤ k) (hb : p.toNat + 4 * (j + k) < 2 ^ 63) :
    p + BitVec.ofNat 64 (4 * (j + k)) + (BitVec.ofNat 64 (4 * q) - BitVec.ofNat 64 (4 * k)) =
      p + BitVec.ofNat 64 (4 * (j + q)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem movq_int (z : ZmmValue) (v : BitVec 64) :
    (BitVec.ofNat 64 (BitVec.ofNat 128 (BitVec.replaceLow z (BitVec.setWidth 128 v)).toNat).toNat).toInt = v.toInt := by
  have e : BitVec.setWidth 64 (BitVec.setWidth 128 (BitVec.replaceLow z (BitVec.setWidth 128 v))) = v := by
    simp only [BitVec.replaceLow, BitVec.drop]
    bv_decide
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, e]

theorem add8 (p : BitVec 64) (u : Nat) :
    p + BitVec.ofNat 64 (4 * u) + 8#64 = p + BitVec.ofNat 64 (4 * (u + 2)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem Kp.trans {s t u : MachineData} (h1 : Kp s t) (h2 : Kp t u) : Kp s u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11⟩

set_option maxHeartbeats 2000000 in
/-- `L407ab2` (idx 125): the 2-wide swap of cells `i + q`, `j + q`, then maybe one more. -/
theorem rl_two (s : MachineData) (p : BitVec 64) (y : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k q : Nat) (hq : q + 2 ≤ k) (hk3 : k ≤ q + 3) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : y.size = N)
    (hk31 : k < 2 ^ 31) (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 q) (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * k))
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * (j + k)))
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k - q))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * (j + q)))
    (hdi : s.regs.rdi.toBitVec = p + BitVec.ofNat 64 (4 * (i + q))) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ SwP s p N R (swapRun (i + q) (j + q) (k - q) y) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 125⟩ := by
  sym => kstep 0; kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False']
  sym => kstep 0; tactic =>
  simp only [BitVec.ofNat_toNat, h8, shl2 q (by omega), ite_True', ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  simp only [address_size, BitVec.setWidth_eq]
  rw [leaR1 _ p i q h13 (by omega)]
  sym => kstep 1; kstep 1; tactic =>
  rename_i v1 s1 v2 s2
  have hv2 : v2 = p + BitVec.ofNat 64 (4 * (j + q)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hbp, hdx]
    first
    | exact subadd p j k q (by omega) (by omega)
    | (rw [BitVec.add_comm]; exact subadd p j k q (by omega) (by omega))
  clear_value v2 v1; subst hv2
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := i + q) (k := 2) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := j + q) (k := 2) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [movq_int]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, add_ofInt0,
    BitVec.ofNat_toNat]
  have m1 := blk_store hmem (i := i + q) (k := 2) (by omega) (by omega) 8 rfl _ (arrInt y) (j + q)
    (Memcpy.toBytes_ofInt_ofBytes 8 _ (blk_length (arrInt y) (j + q) 2))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + q) (k := 2) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0]
  have m2 := blk_store m1 (i := j + q) (k := 2) (by omega) (by omega) 8 rfl _ (arrInt y) (i + q)
    (Memcpy.toBytes_ofInt_ofBytes 8 _ (blk_length (arrInt y) (i + q) 2))
  rw [ovl_swap _ (i + q) (j + q) 2 (by omega) (by omega) (by omega)] at m2
  sym => kstep 1; kstep 1; tactic =>
  rename_i va _
  have hva : va = 2#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw', e32 hbx]
    rcases (show k - q = 2 ∨ k - q = 3 by omega) with h | h <;> rw [h] <;> decide
  clear_value va; subst hva
  sym => kstep 1; kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False']
  sym => kstep 0; tactic =>
  simp only [BitVec.ofNat_toNat, ite_True', ↓reduceIte, show (2#64 <<< 2 : BitVec 64) = 8#64 by decide]
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i vc sc vd sd
  have hvc : vc = p + BitVec.ofNat 64 (4 * (j + q + 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hcx]
    first | exact add8 p (j + q) | (rw [BitVec.add_comm]; exact add8 p (j + q))
  have hvd : vd = p + BitVec.ofNat 64 (4 * (i + q + 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdi]
    first | exact add8 p (i + q) | (rw [BitVec.add_comm]; exact add8 p (i + q))
  clear_value vc vd; subst hvc hvd
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : (vz == BitVec.zero 32) = decide (k - q = 2) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      e32 hbx]
    rw [Track4.cond_z32, hbx]
    rcases (show k - q = 2 ∨ k - q = 3 by omega) with h | h <;> rw [h] <;> decide
  clear_value vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases h2 : k - q = 2
  · simp only [h2, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨rfl, m2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h3 : k - q = 3 := by omega
    refine eventually_weaken _ _ _ _ ?_ (rl_one1 _ p _ N R (i + q + 2) (j + q + 2) (by omega) (by omega)
      (by rw [swapRun_size]; exact hN) m2 rfl rfl)
    rintro st ⟨hpc, hm, hkp⟩
    refine ⟨hpc, ?_, Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp⟩
    rw [h3, show 3 = 2 + 1 from rfl, swapRun_add]; exact hm

end Blocks

theorem xmm_int (z : ZmmValue) (v : BitVec 128) :
    (BitVec.ofNat 128 (BitVec.replaceLow z v).toNat).toInt = v.toInt := by
  have e : BitVec.setWidth 128 (BitVec.replaceLow z v) = v := by
    simp only [BitVec.replaceLow, BitVec.drop]
    bv_decide
  rw [BitVec.ofNat_toNat, e]

theorem idx16 (p : BitVec 64) (i t : Nat) (ht : 16 * t < 2 ^ 63) :
    p + BitVec.ofNat 64 (4 * i) + BitVec.ofInt 64 ((BitVec.ofNat 64 (16 * t)).toInt * ((1 : Nat) : Int)) =
      cellAddr 4 p (i + 4 * t) := by
  rw [toInt64_ofNat ht, show ((16 * t : Nat) : Int) * ((1 : Nat) : Int) = ((16 * t : Nat) : Int) by push_cast; omega,
    BitVec.ofInt_natCast]
  unfold cellAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

/-- The 16-byte loop's head `L407a70` after `t` chunks. -/
def QI (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop) (i j m t : Nat)
    (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j (4 * t) x)) N ⋆ R) ∧ Kp s0 st ∧
    st.regs.rdi.toBitVec = BitVec.ofNat 64 (16 * t) ∧ st.regs.r8.toBitVec = BitVec.ofNat 64 (16 * m) ∧
    st.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j) ∧ st.regs.rsi = s0.regs.rsi ∧ st.regs.rbp = s0.regs.rbp

/-- Several 16-byte `kspec` pairs may be in scope (`Track4.Fn`, `Track4.Fn.Prune`, `Track4.Sp.Fn.Prune`);
keep only `Track4.Sp.Fn`'s until the end of the current section. -/
syntax (name := useSortAvx) "use_sort_avx" : command

open Lean Elab Command in
@[command_elab useSortAvx] def elabUseSortAvx : CommandElab := fun _ =>
  modifyEnv fun env => kspecExtension.modifyState env fun s =>
    (((((s.erase `Track4.Fn.loadAvx_sep).erase `Track4.Fn.storeAvx_sep).erase
      `Track4.Fn.Prune.loadAvx_sep).erase `Track4.Fn.Prune.storeAvx_sep).erase
      `Track4.Sp.Fn.Prune.loadAvx_sep).erase `Track4.Sp.Fn.Prune.storeAvx_sep

section Blocks
variable [WellFormedLayout sortindirectProg]
use_sort_avx

set_option maxHeartbeats 2000000 in
theorem rl_q_body (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j m t : Nat) (hij : i + 4 * m ≤ j) (hjN : j + 4 * m ≤ N) (htm : t < m) (hm : m < 2 ^ 30) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (h13 : s0.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * i)) (hI : QI s0 p x N R i j m t s) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      (st.pc = sortindirectProg.toExecutable.addrOf 105 ∧ t + 1 < m ∧ QI s0 p x N R i j m (t + 1) st.data) ∨
      (st.pc = sortindirectProg.toExecutable.addrOf 113 ∧ t + 1 = m ∧ QI s0 p x N R i j m (t + 1) st.data))
      ⟨s, sortindirectProg.toExecutable.addrOf 105⟩ := by
  obtain ⟨hmem, hkp, hdi, h8, hcx, hsi, hbp⟩ := hI
  have h13' : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * i) := by rw [hkp.2.2.2.1, h13]
  have hy := swapRun_size i j (4 * t) x
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := i + 4 * t) (k := 4) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := j + 4 * t) (k := 4) (by omega) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      rw [h13', hdi, idx16 p i t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0]
      rw [hcx, hdi, idx16 p j t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rw [h13', hdi, idx16 p i t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [xmm_int]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, add_ofInt0,
    BitVec.ofNat_toNat, h13', hdi, hcx, idx16 p i t (by omega), idx16 p j t (by omega)]
  have m1 := blk_store hmem (i := i + 4 * t) (k := 4) (by omega) (by omega) 16 rfl _ (arrInt (swapRun i j (4 * t) x))
    (j + 4 * t) (Memcpy.toBytes_ofInt_ofBytes 16 _ (blk_length (arrInt (swapRun i j (4 * t) x)) (j + 4 * t) 4))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + 4 * t) (k := 4) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt, Int64.reduceToInt, add_ofInt0,
        BitVec.ofNat_toNat]
      rw [hcx, hdi, idx16 p j t (by omega)])
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [xmm_int]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, add_ofInt0, hcx, hdi, idx16 p j t (by omega)]
  have m2 := blk_store m1 (i := j + 4 * t) (k := 4) (by omega) (by omega) 16 rfl _ (arrInt (swapRun i j (4 * t) x))
    (i + 4 * t) (Memcpy.toBytes_ofInt_ofBytes 16 _ (blk_length (arrInt (swapRun i j (4 * t) x)) (i + 4 * t) 4))
  rw [ovl_swap _ (i + 4 * t) (j + 4 * t) 4 (by omega) (by omega) (by omega), ← swapRun_add,
    show 4 * t + 4 = 4 * (t + 1) by omega] at m2
  sym => kstep 1; kstep 1; tactic =>
  rename_i vd sd vz sz
  have hvd : vd = BitVec.ofNat 64 (16 * (t + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdi]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have hz : (vz == BitVec.zero 64) = decide (m = t + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h8, hvd]
    rw [Track4.cond_z64]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value vz; clear_value vd; subst hvd
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases hm1 : m = t + 1
  · simp only [decide_eq_true hm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, hm1.symm, m2, hkp, rfl, h8, hcx, hsi, hbp⟩)
  · simp only [decide_eq_false hm1, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, m2, hkp, rfl, h8, hcx, hsi, hbp⟩)


theorem rl_q_loop (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j m : Nat) (hij : i + 4 * m ≤ j) (hjN : j + 4 * m ≤ N) (hm : m < 2 ^ 30) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (h13 : s0.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * i)) :
    ∀ n t s, m = t + n + 1 → QI s0 p x N R i j m t s →
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 113 ∧ QI s0 p x N R i j m m st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 105⟩ := by
  intro n
  induction n with
  | zero =>
    intro t s hk hI
    refine eventually_weaken _ _ _ _ ?_ (rl_q_body s0 s p x N R i j m t hij hjN (by omega) hm hN hpN h13 hI)
    rintro st (⟨_, hlt, _⟩ | ⟨hpc, he, hI'⟩)
    · omega
    · rw [he] at hI'; exact ⟨hpc, hI'⟩
  | succ n ih =>
    intro t s hk hI
    refine eventually_trans _ _ _ _ (rl_q_body s0 s p x N R i j m t hij hjN (by omega) hm hN hpN h13 hI) ?_
    rintro ⟨d, pc⟩ (⟨hpc, _, hI'⟩ | ⟨hpc, he, hI'⟩)
    · simp only at hpc; subst hpc
      exact ih (t + 1) d (by omega) hI'
    · omega

end Blocks

/-! ## The tail of the 16-byte loop, the dispatch at idx 86, and `runl_b` -/

theorem andm4c (k : Nat) (hk : k < 2 ^ 32) :
    BitVec.ofNat 32 k &&& 0xfffffffc#32 = BitVec.ofNat 32 (4 * (k / 4)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, show 0xfffffffc % 2 ^ 32 = 2 ^ 32 - 4 by decide]
  rw [Nat.mod_eq_of_lt (by omega)]
  have e1 : (2 : Nat) ^ 32 - 4 = (2 ^ 30 - 1) <<< 2 := by decide
  have e2 : 4 * (k / 4) = (k >>> 2) <<< 2 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases hi : 2 ≤ i
  · rw [show 2 + (i - 2) = i by omega]
    by_cases h32 : i < 32
    · simp [hi, show i - 2 < 30 by omega]
    · have : k.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

theorem zx64 (v : Nat) (hv : v < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem tw32 (v : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 v) = BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd v (show 2 ^ 32 ∣ 2 ^ 64 by decide)]

theorem addq (p : BitVec 64) (u m : Nat) :
    p + BitVec.ofNat 64 (4 * u) + BitVec.ofNat 64 (4 * (4 * m)) = p + BitVec.ofNat 64 (4 * (u + 4 * m)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

theorem cond_le3 (v : Nat) (h : v < 2 ^ 31) :
    ((BitVec.ofNat 32 v - 3#32).msb != ((BitVec.ofNat 32 v - 3#32).toInt != (BitVec.ofNat 32 v).toInt - 3) ||
      BitVec.ofNat 32 v - 3#32 == BitVec.zero 32) = decide (v ≤ 3) := by
  have := Track4.cond_le32 (BitVec.ofNat 32 v) 3#32
  rw [Track4.Search.Othernode.toInt32_ofNat h, show (3#32).toInt = 3 from rfl] at this
  simp only [Track4.Search.Othernode.toInt32_ofNat h] at this ⊢
  rw [this]; simp only [decide_eq_decide]; omega

theorem ushr2 (k : Nat) (hk : k < 2 ^ 32) : (BitVec.ofNat 32 k).ushiftRight 2 = BitVec.ofNat 32 (k / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem shl4q (q : Nat) (hq : q < 2 ^ 31) : BitVec.ofNat 64 q <<< 4 = BitVec.ofNat 64 (16 * q) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 2000000 in
theorem rl_q_tail (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k m : Nat) (hm : m = k / 4) (h4 : 4 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N)
    (hN : x.size = N) (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (h13 : s0.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi : s0.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hbp : s0.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * k))
    (hdx : s0.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * (j + k)))
    (hI : QI s0 p x N R i j m m s) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ SwP s0 p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 113⟩ := by
  obtain ⟨hmem, hkp, hdi, h8, hcx, hsi', hbp'⟩ := hI
  have h13' : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * i) := by rw [hkp.2.2.2.1, h13]
  have hsis : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 k := by rw [hsi', hsi]
  sym => kstep 0; kstep 1; kstep 1; tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (4 * m) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw', e32 hsis, rdw]
    rw [hm]; exact andm4c k (by omega)
  clear_value va; subst hva
  sym => kstep 1; kstep 1; tactic =>
  have h4m : 4 * m < 2 ^ 31 := by omega
  simp only [address_size, Int64.reduceToInt, BitVec.ofNat_toNat, BitVec.setWidth_eq, zx64 _ (show 4 * m < 2 ^ 32 by omega),
    tw32, toInt64_ofNat (show 4 * m < 2 ^ 63 by omega)]
  rw [l4nn _ h4m]
  sym => kstep 1; kstep 1; tactic =>
  rename_i vc sc vd sd
  have hvc : vc = p + BitVec.ofNat 64 (4 * (j + 4 * m)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hcx]
    first | exact addq p j m | (rw [BitVec.add_comm]; exact addq p j m)
  have hvd : vd = p + BitVec.ofNat 64 (4 * (i + 4 * m)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h13']
    first | exact addq p i m | (rw [BitVec.add_comm]; exact addq p i m)
  clear_value vc vd; subst hvc hvd
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : (vz == BitVec.zero 32) = decide (4 * m = k) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      e32 hsis, hsis]
    rw [Track4.cond_z32]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; subst h; simp
  clear_value vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases he : 4 * m = k
  · simp only [decide_eq_true he, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [← he]
    exact .done _ ⟨rfl, hmem, Kp.trans hkp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; kstep 1; kstep 1; tactic =>
    rename_i vs ss vo so
    have hvs : vs = BitVec.ofNat 32 (k - 4 * m) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        e32 hsis, hsis]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    clear_value vs; subst hvs
    have ho : (vo == BitVec.zero 32) = decide (k - 4 * m = 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        rdw]
      rw [Track4.cond_z32]; simp only [decide_eq_decide]
      constructor
      · intro h; have := congrArg BitVec.toNat h; simp at this; omega
      · intro h; rw [h]
    clear_value vo
    sym => kstep 1; tactic =>
    simp only [ho]
    have hy := swapRun_size i j (4 * m) x
    by_cases h1 : k - 4 * m = 1
    · simp only [decide_eq_true h1, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (rl_one1 _ p _ N R (i + 4 * m) (j + 4 * m) (by omega) (by omega)
        (by rw [hy]; exact hN) hmem rfl rfl)
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, Kp.trans hkp (Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp')⟩
      rw [show k = 4 * m + 1 by omega, swapRun_add]; exact hm'
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (rl_two _ p _ N R i j k (4 * m) (by omega) (by omega) hij hjN
        (by rw [hy]; exact hN) hk31 hpN hmem rfl (by rw [hbp', hbp]) (by rw [hkp.2.2.2.2.2.2.2.1, hdx]) h13'
        (by simp only [rdw', BitVec.ofNat_toNat, BitVec.setWidth_eq, zx64 _ (show k - 4 * m < 2 ^ 32 by omega), tw32]) rfl rfl)
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, Kp.trans hkp (Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp')⟩
      rw [show k = 4 * m + (k - 4 * m) by omega, swapRun_add]; exact hm'


set_option maxHeartbeats 2000000 in
theorem rl_alias (s : MachineData) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 95 ∧ st.data.dmem = s.dmem ∧ Kp s st.data ∧
        st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rbp = s.regs.rbp)
      ⟨s, sortindirectProg.toExecutable.addrOf 86⟩ := by
  sym => kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; tactic =>
  exact .done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem rl_sw96 (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * (j + k)))
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * k)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ SwP s p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 96⟩ := by
  sym => kstep 1; tactic =>
  rename_i vo so
  have ho : (vo == BitVec.zero 32) = decide (k = 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
      rdw, e32 hsi, hsi]
    rw [Track4.cond_z32]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value vo
  sym => kstep 1; tactic =>
  simp only [ho]
  by_cases h1 : k = 1
  · simp only [decide_eq_true h1, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rl_sc_entry _ p x N R i j k hk hk31 hij hjN hN hpN hmem h13 hcx h8)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
  · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; kstep 1; tactic =>
    rename_i vt st
    have hle : ((st.sf != st.of) || st.zf) = decide (k ≤ 3) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, BitVec.setWidth_eq, rdw',
        rdw, e32 hsi, hsi]
      exact cond_le3 k hk31
    clear_value st vt
    sym => kstep 1; tactic =>
    simp only [hle]
    by_cases h3 : k ≤ 3
    · simp only [decide_eq_true h3, ↓reduceIte]
      sym => kstep 0; kstep 1; kstep 1; kstep 1; tactic =>
      rename_i vx _
      have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
      clear_value vx; subst hvx
      refine eventually_weaken _ _ _ _ ?_ (rl_two _ p x N R i j k 0 (by omega) (by omega) hij hjN hN hk31 hpN hmem
        rfl hbp (by rw [hdx]) h13 (by simp only [rdw', e32 hsi, Nat.sub_zero]) (by rw [hcx, Nat.add_zero]) (by rw [h13, Nat.add_zero]))
      rintro st ⟨hpc, hm', hkp'⟩
      refine ⟨hpc, ?_, Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
      simpa using hm'
    · simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; kstep 1; kstep 1; tactic =>
      rename_i vx _ cnt
      have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False', ite_True']
      sym => kstep 0; tactic =>
      have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
      clear_value vx; subst hvx
      simp only [e32 hsi, zx64 _ (show k < 2 ^ 32 by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq, tw32,
        ushr2 k (by omega), zx64 _ (show k / 4 < 2 ^ 32 by omega)]
      sym => kstep 1; tactic =>
      rename_i cnt
      have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False']
      sym => kstep 0; tactic =>
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, shl4q (k / 4) (by omega), ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_trans _ _ _ _ (rl_q_loop _ p x N R i j (k / 4) (by omega) (by omega) (by omega) hN hpN h13
        (k / 4 - 1) 0 _ (by omega) ⟨by rw [Nat.mul_zero, swapRun_zero]; exact hmem,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hcx, rfl, rfl⟩) ?_
      rintro ⟨d, pc⟩ ⟨hpc, hI⟩
      simp only at hpc; subst hpc
      refine eventually_weaken _ _ _ _ ?_ (rl_q_tail _ d p x N R i j k (k / 4) rfl (by omega) hk31 hij hjN hN hpN
        h13 hsi hbp hdx hI)
      rintro st ⟨hpc, hm', hkp'⟩
      exact ⟨hpc, hm', Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩

set_option maxHeartbeats 2000000 in
theorem rl_sw95 (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * (j + k)))
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * k)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ SwP s p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 95⟩ := by
  sym => kstep 1; tactic =>
  by_cases hz : s.status.zf = true
  · simp only [hz, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rl_sc_entry _ p x N R i j k hk hk31 hij hjN hN hpN hmem h13 hcx h8)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (rl_sw96 _ p x N R i j k hk hk31 hij hjN hN hpN hmem h13 hcx hdx hsi h8 hbp)
    rintro st ⟨hpc, hm', hkp'⟩
    exact ⟨hpc, hm', Kp.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hkp'⟩

/-- idx 86 → 147: the block swap of `[i, i + k)` with `[j, j + k)`, `1 ≤ k`. -/
theorem rl_sw (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (h13 : s.regs.r13.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hcx : s.regs.rcx.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 (4 * (j + k)))
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * k)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ SwP s p N R (swapRun i j k x) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 86⟩ := by
  refine eventually_trans _ _ _ _ (rl_alias s) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hdm, hkp, hc, hs, h8', hb⟩
  simp only at hpc hdm hkp hc hs h8' hb; subst hpc
  refine eventually_weaken _ _ _ _ ?_ (rl_sw95 d p x N R i j k hk hk31 hij hjN hN hpN (by rw [hdm]; exact hmem)
    (by rw [hkp.2.2.2.1, h13]) (by rw [hc, hcx]) (by rw [hkp.2.2.2.2.2.2.2.1, hdx]) (by rw [hs, hsi])
    (by rw [h8', h8]) (by rw [hb, hbp]))
  rintro st ⟨hpc, hm', hkp'⟩
  exact ⟨hpc, hm', Kp.trans hkp hkp'⟩

/-- The `jle` at idx 85. -/
theorem rl_jle (s : MachineData) (lf : Nat)
    (hf : (s.status.sf != s.status.of || s.status.zf) = decide (lf = 0)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st => st.data = s ∧
      ((st.pc = sortindirectProg.toExecutable.addrOf 147 ∧ lf = 0) ∨
        (st.pc = sortindirectProg.toExecutable.addrOf 86 ∧ lf ≠ 0)))
      ⟨s, sortindirectProg.toExecutable.addrOf 85⟩ := by
  sym => kstep 1; tactic =>
  simp only [hf]
  by_cases h0 : lf = 0
  · simp only [decide_eq_true h0, ↓reduceIte]
    exact .done _ ⟨rfl, Or.inl ⟨rfl, h0⟩⟩
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, Or.inr ⟨rfl, h0⟩⟩

theorem runl_b (P : Par) (hok : P.Ok) : RunLB P := by
  intro a s0 nn rest s hout hn hex
  obtain ⟨x, aa, b, c, d, hpt, hcb, hbd, hps, hdx, hdi, hax, h11⟩ := hex
  have hob := outer_bounds hout
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  have hnn : nn < 2 ^ 31 := by have := hok.2.1; omega
  have hpN := hok.2.2.2.2.2.2.1
  refine eventually_trans _ _ _ _ (runl_pre P hok a s0 nn rest s hn hseg x aa b c d hnn hcb hbd hps hdx hdi hax h11) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hlq, hfl⟩
  simp only at hpc; subst hpc
  obtain ⟨lf, hlf⟩ : ∃ lf, lf = min (aa - s0) (b - aa) := ⟨_, rfl⟩
  rw [← hlf] at hlq hfl
  refine eventually_trans _ _ _ _ (rl_jle d1 lf hfl) ?_
  rintro ⟨d2, pc2⟩ ⟨hd2, (⟨hpc, h0⟩ | ⟨hpc, h0⟩)⟩
  all_goals simp only at hd2 hpc; subst hd2 hpc
  · obtain ⟨hpsb, hdx', hax', h10, h11', -⟩ := hlq
    refine .done _ ⟨rfl, x, aa, b, c, d, hpt, hcb, hbd, ?_, hdx', hax', by rw [h10, tw32],
      by rw [h11', tw32]⟩
    rw [← hlf, h0]; exact hpsb
  · obtain ⟨hpsb, hdx', hax', h10, h11', hsi, h8, hbp, hcx⟩ := hlq
    obtain ⟨A, L, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, ⟨c1, c2, c3, c4, c5, c6⟩, hvb⟩ := hpsb
    rw [fr_rest] at hmem
    unfold Bd at hbd
    have hlf1 : lf ≤ aa - s0 := by rw [hlf]; exact Nat.min_le_left _ _
    have hlf2 : lf ≤ b - aa := by rw [hlf]; exact Nat.min_le_right _ _
    refine eventually_weaken _ _ _ _ ?_ (rl_sw _ P.p x P.X.size _ s0 (b - lf) lf (by omega) (by omega) (by omega)
      (by omega) hvb.1 hpN hmem c3 hcx (by rw [hdx']; congr 3; omega) hsi h8 hbp)
    rintro st ⟨hpc, hm', kp⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := kp
    subst hlf
    refine ⟨hpc, x, aa, b, c, d, hpt, hcb, ⟨hbd.1, hbd.2.1, hbd.2.2.1, hbd.2.2.2.1, hbd.2.2.2.2⟩,
      ⟨A, L, ⟨vs, hsav, by rw [k1, hrsp], by rw [k2, hdf], by rw [k3, hr12], by rw [fr_rest]; exact hm'⟩,
        ⟨c1, c2, by rw [k4, c3], by rw [k5, c4], by rw [k6, c5], by rw [k7, c6]⟩,
        vb_swapRun hvb _ _ _ (by omega) (by omega) (by omega) (by omega) hseg⟩,
      by rw [k8, hdx'], by rw [k9, hax'], by rw [k10, h10, tw32], by rw [k11, h11', tw32]⟩

end Blocks

end Track4.Sp.Fn.Sortindirect.Part
