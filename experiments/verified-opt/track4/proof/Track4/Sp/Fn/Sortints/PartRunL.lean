import Track4.Sp.Fn.Sortints.Part
import Track4.Sp.Fn.Sortindirect.PartRunL

/-!
# `sortints`'s left block copy: `RunLB` (idx 62 → 143) — IN PROGRESS

* `runl_pre` (62 → 82): `ba = b - aa`, `dc = d - c` spilled, `left = min (aa - s0) ba` in `edi`/`r8`,
  `rbx = 4 left`, `rsi = x0 + 4 (b - left)` (`LQ`), and the flags of `test %edi,%edi`.
* TODO: the copy of `[b - left, b)` to `[s0, s0 + left)` with `v` written back (idx 83 → 143; equal
  to `swapRun s0 (b - left) left` because `x[s0 + i] = v` there, `exit_cuts.left_eq`), and `runl_b`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortints.Part

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath Track4.Sp.Fn.Sortints
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC
open Track4.Sp.Fn.Sortindirect.Part (ld32 l1_load l2_load l1_store l2_store ofNat64_toNat add_ofInt0
  subP sar2 stk_m112 subM4 subB stk_m108 lea4 tz32 cm_le ite32 sw2 rdw rdw' sx2 blk blk_length blk_load
  blk_store ovl_swap toInt64_ofNat)

/-- (copy of `Sortindirect.Part.leaR`, which needs `WellFormedLayout sortindirectProg`) -/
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

/-- The registers the copy loops keep. -/
def Kp (s st : MachineData) : Prop :=
  st.regs.rsp = s.regs.rsp ∧ st.df = s.df ∧ st.regs.r15 = s.regs.r15 ∧ st.regs.r9 = s.regs.r9 ∧
    st.regs.r14 = s.regs.r14 ∧ st.regs.r11 = s.regs.r11 ∧ st.regs.rcx = s.regs.rcx ∧
    st.regs.rdx = s.regs.rdx ∧ st.regs.rax = s.regs.rax ∧ st.regs.r10 = s.regs.r10 ∧
    st.regs.r13 = s.regs.r13

/-- Memory holds `y`, registers kept. -/
def SwP (s0 : MachineData) (p : BitVec 64) (N : Nat) (R : Mem 64 → Prop) (y : Array Nat)
    (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt y) N ⋆ R) ∧ Kp s0 st

/-- The scalar copy loop's head `L408640` (idx 478) after `t` copies. -/
def ScI (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop) (i j k t : Nat)
    (st : MachineData) : Prop :=
  (st.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j t x)) N ⋆ R) ∧ Kp s0 st ∧
    st.regs.rdi.toBitVec = BitVec.ofNat 64 t ∧
    st.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j) ∧
    st.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i) ∧
    st.regs.r8.toBitVec = BitVec.ofNat 64 k

theorem z64n (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == BitVec.zero 64) = decide (a = b) := by
  rw [Track4.cond_z64]; simp only [decide_eq_decide]; constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · rintro rfl; rfl

/-- Outside both blocks a run leaves the entry alone. -/
theorem swapRun_out (i j t : Nat) (x : Array Nat) (hd : i + t ≤ j) (hj : j + t ≤ x.size) (q : Nat)
    (hq : ¬ (i ≤ q ∧ q < i + t)) (hq' : ¬ (j ≤ q ∧ q < j + t)) : (swapRun i j t x)[q]! = x[q]! := by
  rw [swapRun_get i j t x (Or.inl hd) (by omega) hj q, if_neg hq, if_neg hq']

/-- The bytes of `v` are the block of one cell holding `v`. -/
theorem blk1 (y : Array Nat) (q v : Nat) (h : y[q]! = v) :
    Int.toBytes 4 (v : Int) = blk (arrInt y) q 1 := by
  simp only [blk, List.nil_append, arrInt, Nat.add_zero, h]

/-- idx 82 (the `jle` after `test %edi,%edi`): `ba`, `dc` spilled, `left` in `edi`, `r8`, `4 left`
in `rbx`, `rsi = x0 + 4 (b - left)`, `rcx = xb`, `eax = v`. -/
def LQ (P : Par) (s0 nn : Nat) (rest : List (Nat × Nat)) (x : Array Nat) (aa b c d lf v : Nat)
    (s : MachineData) : Prop :=
  PSb P s0 nn rest x (b - aa) (d - c) s ∧
    s.regs.rcx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) ∧
    s.regs.rdx.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d) ∧
    s.regs.r10.toBitVec = BitVec.ofNat 64 (b - aa) ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 (d - c) ∧
    s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 lf ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 lf ∧
    s.regs.rbx.toBitVec = BitVec.ofNat 64 (4 * lf) ∧
    s.regs.rsi.toBitVec = P.p + BitVec.ofNat 64 (4 * (b - lf)) ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v

section Blocks
variable [WellFormedLayout sortintsProg]

set_option maxHeartbeats 4000000 in
/-- idx 62 (`L4080d2`) → 82: the block lengths and `left`. -/
theorem runl_pre (P : Par) (hok : P.Ok) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hn : 10 < nn) (hseg : s0 + nn ≤ P.X.size) (x : Array Nat) (aa b c d v : Nat)
    (hnn : nn < 2 ^ 31) (hcb : c ≤ b) (hbd : Bd s0 nn aa b c d) (hps : PS P s0 nn rest x s)
    (hcx : s.regs.rcx.toBitVec = P.p + BitVec.ofNat 64 (4 * b))
    (hbp : s.regs.rbp.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c))
    (hdx : s.regs.rdx.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d))
    (h8 : s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * aa))
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 82 ∧
        LQ P s0 nn rest x aa b c d (min (aa - s0) (b - aa)) v st.data ∧
        (st.data.status.sf != st.data.status.of || st.data.status.zf) = decide (min (aa - s0) (b - aa) = 0))
      ⟨s, sortintsProg.toExecutable.addrOf 62⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hmem⟩, ⟨hstk, hA0, h15, h14, h9, h11⟩, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hp4 := hok.2.2.2.1
  have hpN := hok.2.2.2.2
  unfold Bd at hbd
  sym => kstep 0; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; tactic =>
  rename_i v10 _ vdi _
  have hv10 : v10 = BitVec.ofNat 64 (4 * (b - aa)) := by
    simp (config := { zetaDelta := true }) only [hcx, h8, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact subP P.p aa b (by omega) (by omega)
  have hvdi : vdi = BitVec.ofNat 64 (4 * (aa - s0)) := by
    simp (config := { zetaDelta := true }) only [h8, h15, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact subP P.p s0 aa (by omega) (by omega)
  clear_value v10 vdi; subst hv10 hvdi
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
  rename_i vc sv
  have hv : vc = BitVec.ofNat 32 (b - aa) - BitVec.ofNat 32 (aa - s0) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Sortindirect.sw32_ofNat]
  clear_value vc; subst hv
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
    BitVec.ofNat_toNat, Sortindirect.sw32_ofNat,
    Track4.Search.Othernode.toInt32_ofNat (show b - aa < 2 ^ 31 by omega), add_ofInt0]
  rw [stk_m112 _ _ hrsp]
  have hm1 := l1_store hmem ((b - aa : Nat) : Int)
  sym => kstep 1; tactic =>
  rename_i w
  obtain ⟨lf, hlf⟩ : ∃ lf, lf = min (aa - s0) (b - aa) := ⟨_, rfl⟩
  have hw : w = BitVec.ofNat 32 lf := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw',
      BitVec.setWidth_eq, Sortindirect.sw32_ofNat]
    rw [cm_le (show b - aa < 2 ^ 31 by omega) (show aa - s0 < 2 ^ 31 by omega), ite32]
    congr 1; rw [hlf, Nat.min_def]; split <;> split <;> omega
  clear_value w; subst hw
  sym => kstep 1; tactic =>
  rename_i v12 s12
  have hv12 : v12 = BitVec.ofNat 64 (4 * (d - c)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact subM4 P.p _ _ c d hdx hbp (by omega) (by omega)
  clear_value v12; subst hv12
  have hl31 : lf < 2 ^ 31 := by rw [hlf]; omega
  sym => kstep 1; kstep 1; kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False']
  sym => kstep 0; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sar2 (d - c) (by omega)]
  sym => kstep 1; tactic =>
  simp only [sx2 _ hl31, address_size, BitVec.setWidth_eq, lea4 _ hl31]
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
    BitVec.ofNat_toNat, Sortindirect.sw32_ofNat,
    Track4.Search.Othernode.toInt32_ofNat (show d - c < 2 ^ 31 by omega), add_ofInt0]
  rw [stk_m108 _ _ hrsp]
  have hm2 := l2_store hm1 ((d - c : Nat) : Int)
  sym => kstep 1; tactic =>
  rename_i vsi ssi
  have hvsi : vsi = P.p + BitVec.ofNat 64 (4 * (b - lf)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, hcx]
    exact subB P.p b _ (by rw [hlf]; omega) (by omega)
  clear_value vsi; subst hvsi
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 lf := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      rdw, rdw', BitVec.and_self]
  clear_value vt
  subst hlf
  exact .done _ ⟨rfl, ⟨⟨A, L, ⟨vs, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hm2⟩,
    ⟨hstk, hA0, h15, h14, h9, h11⟩, hvb⟩, hcx, hdx, rfl, rfl, rdw' _, rfl, rfl, rfl, hax⟩,
    by show ((vt.msb != false) || (vt == BitVec.zero 32)) = _; rw [hvt]; exact tz32 _ hl31⟩

set_option maxHeartbeats 2000000 in
/-- `L408640` (idx 478): one copy `x[i+t] := x[j+t]; x[j+t] := v` (a swap, as `x[i+t] = v`). -/
theorem rl_sc_body (s0 s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k t v : Nat) (hij : i + k ≤ j) (hjN : j + k ≤ N) (htk : t < k) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hk31 : k < 2 ^ 31) (hv : ∀ u, u < k → x[i + u]! = v) (hv31 : v < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt (swapRun i j t x)) N ⋆ R) (hkp : Kp s0 s)
    (hdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 t)
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      (st.pc = sortintsProg.toExecutable.addrOf 478 ∧ t + 1 < k ∧ ScI s0 p x N R i j k (t + 1) st.data) ∨
      (st.pc = sortintsProg.toExecutable.addrOf 143 ∧ SwP s0 p N R (swapRun i j k x) st.data))
      ⟨s, sortintsProg.toExecutable.addrOf 478⟩ := by
  have hy := swapRun_size i j t x
  have hyv : (swapRun i j t x)[i + t]! = v := by
    rw [swapRun_out i j t x (by omega) (by omega) (i + t) (by omega) (by omega)]; exact hv t htk
  obtain ⟨F1, hl1⟩ := blk_load hmem (i := j + t) (k := 1) (by omega) (by omega)
  obtain ⟨F2, hl2⟩ := blk_load hmem (i := i + t) (k := 1) (by omega) (by omega)
  have eax : (BitVec.setWidth 32 s.regs.rax.toBitVec).toInt = (v : Int) := by
    rw [hax, Track4.Search.Othernode.toInt32_ofNat hv31]
  have eax' : (BitVec.ofNat 32 s.regs.rax.toNat).toInt = (v : Int) := by
    rw [← eax, UInt64.toNat, BitVec.ofNat_toNat]
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp only [address_size, BitVec.setWidth_eq]
      rw [leaR _ _ p j t hsi hdi (by omega)]; rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp only [address_size, BitVec.setWidth_eq]
      rw [leaR _ _ p i t h15 hdi (by omega)]; rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, BitVec.setWidth_eq, BitVec.ofNat_toNat, rdw']
  rw [leaR _ _ p i t h15 hdi (by omega), show p + BitVec.ofNat 64 (4 * (i + t)) = cellAddr 4 p (i + t) from rfl]
  have m1 := blk_store hmem (i := i + t) (k := 1) (by omega) (by omega) 4 rfl _ (arrInt (swapRun i j t x)) (j + t)
    (Memcpy.toBytes_ofInt_ofBytes 4 _ (blk_length _ _ _))
  obtain ⟨F3, hl3⟩ := blk_load m1 (i := j + t) (k := 1) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl3 (by
      simp only [address_size, BitVec.setWidth_eq]
      rw [leaR _ _ p j t hsi hdi (by omega)]; rfl)
  case h_len => exact blk_length _ _ _
  kstep 0
  tactic =>
  simp only [address_size, BitVec.setWidth_eq, eax, eax']
  rw [leaR _ _ p j t hsi hdi (by omega), show p + BitVec.ofNat 64 (4 * (j + t)) = cellAddr 4 p (j + t) from rfl]
  have m2 := blk_store m1 (i := j + t) (k := 1) (by omega) (by omega) 4 rfl (v : Int) (arrInt (swapRun i j t x))
    (i + t) (blk1 _ _ _ hyv)
  rw [ovl_swap _ (i + t) (j + t) 1 (by omega) (by omega) (by omega), ← swapRun_add] at m2
  sym => kstep 1; tactic =>
  rename_i vdi sdi
  have hvdi : vdi = BitVec.ofNat 64 (t + 1) := by
    simp (config := { zetaDelta := true }) only [hdi, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  clear_value vdi sdi; subst hvdi
  sym => kstep 1; tactic =>
  rename_i vz sz
  have hz : (vz == BitVec.zero 64) = decide (t + 1 = k) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h8]
    exact z64n _ _ (by omega) (by omega)
  clear_value vz
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases hk1 : t + 1 = k
  · simp only [hk1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    subst hk1
    exact .done _ (Or.inr ⟨rfl, m2, hkp⟩)
  · simp only [hk1, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, m2, hkp, rfl, hsi, h15, h8⟩)

theorem rl_sc_loop (s0 : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k v : Nat) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hk31 : k < 2 ^ 31) (hv : ∀ u, u < k → x[i + u]! = v)
    (hv31 : v < 2 ^ 31) (hax : s0.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v) :
    ∀ n t s, k = t + n + 1 → ScI s0 p x N R i j k t s →
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 143 ∧ SwP s0 p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 478⟩ := by
  intro n
  induction n with
  | zero =>
    intro t s hk ⟨hm, hkp, hdi, hsi, h15, h8⟩
    refine eventually_weaken _ _ _ _ ?_ (rl_sc_body s0 s p x N R i j k t v hij hjN (by omega) hN hpN hk31 hv
      hv31 (by rw [hkp.2.2.2.2.2.2.2.2.1]; exact hax) hm hkp hdi hsi h15 h8)
    rintro st (⟨_, hlt, _⟩ | h)
    · omega
    · exact h
  | succ n ih =>
    intro t s hk ⟨hm, hkp, hdi, hsi, h15, h8⟩
    refine eventually_trans _ _ _ _ (rl_sc_body s0 s p x N R i j k t v hij hjN (by omega) hN hpN hk31 hv
      hv31 (by rw [hkp.2.2.2.2.2.2.2.2.1]; exact hax) hm hkp hdi hsi h15 h8) ?_
    rintro ⟨d, pc⟩ (⟨hpc, _, hI⟩ | ⟨hpc, hP⟩)
    · simp only at hpc; subst hpc
      exact ih (t + 1) d (by omega) hI
    · exact .done _ ⟨hpc, hP⟩

set_option maxHeartbeats 2000000 in
/-- `L408637` (idx 475): the scalar block copy. -/
theorem rl_sc_entry (s : MachineData) (p : BitVec 64) (x : Array Nat) (N : Nat) (R : Mem 64 → Prop)
    (i j k v : Nat) (hk : 1 ≤ k) (hk31 : k < 2 ^ 31) (hij : i + k ≤ j) (hjN : j + k ≤ N) (hN : x.size = N)
    (hpN : p.toNat + 4 * N ≤ 2 ^ 47) (hv : ∀ u, u < k → x[i + u]! = v) (hv31 : v < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hmem : s.dmem =⋆ CellsAt 4 p (arrInt x) N ⋆ R)
    (h15 : s.regs.r15.toBitVec = p + BitVec.ofNat 64 (4 * i))
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (4 * j))
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 143 ∧ SwP s p N R (swapRun i j k x) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 475⟩ := by
  sym => kstep 0; kstep 1; tactic =>
  rename_i vx sx
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true })
  clear_value vx; subst hvx
  sym => kstep 1; tactic =>
  exact rl_sc_loop s p x N R i j k v hij hjN hN hpN hk31 hv hv31 hax (k - 1) 0 _ (by omega)
    ⟨hmem, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, hsi, h15, h8⟩

end Blocks

end Track4.Sp.Fn.Sortints.Part
