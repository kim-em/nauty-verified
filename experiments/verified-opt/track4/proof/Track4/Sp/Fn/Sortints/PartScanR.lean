import Track4.Sp.Fn.Sortints.PartScan

/-!
# `sortints`'s partition loop: the right scan head `L40849a` (idx 343) and the partition loop
`scan_loop` (from either scan head to the loop exit `L4080d2`, idx 62).
Port of `Sortindirect/PartScan.lean` (`rs_eq`, `rs_lt`, `right_step`, `scan_loop`).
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
open Track4.Sp.Fn.Sortindirect.Part (ld32 x_load x_store swap_set cond_be64 tn_add tn_m4 m4_of m4_inv
  add_ofInt0 sv32 sv32' cond_a64 iterF_stop ofNat64_toNat)

theorem sw3264 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem swap_comm (x : Array Nat) (i j : Nat) (hi : i < x.size) (hj : j < x.size) :
    x.swapIfInBounds i j = x.swapIfInBounds j i := by
  apply Array.ext
  · simp
  · intro k h1 h2
    have hk : k < x.size := by simpa using h1
    rw [← getElem!_pos _ k h1, ← getElem!_pos _ k h2, get_swap x i j k hi hj hk,
      get_swap x j i k hj hi hk]
    by_cases e1 : k = i <;> by_cases e2 : k = j <;> simp_all

/-- A pass of the partition loop as `contL`, whether or not it stops at once. -/
theorem iterF_contL (y : Array Nat) (v len g : Nat) (x : Array Nat) (a b c d : Nat)
    (hg : b < c → 1 ≤ g) :
    iterF (bodyP y v len) g (x, a, b, c, d) = contL y v len g len x a b c d := by
  by_cases h : c ≤ b
  · rw [iterF_stop _ _ _ _ _ _ _ _ _ h, contL_stop _ _ _ _ _ _ _ _ _ _ h,
      contR_stop _ _ _ _ _ _ _ _ _ _ h]
  · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by have := hg (by omega); omega⟩
    exact passes_unfold _ _ _ _ _ _ _ _ _

section Blocks
variable [WellFormedLayout sortintsProg]

set_option maxHeartbeats 2000000 in
/-- idx 337: the right entry equals the pivot: copy `x[d-1]` to `c - 1`, the pivot to `d - 1`
(= swap, as `x[c-1] = v`), back to the right head. -/
theorem rs_eq (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g f : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (hps : PS P s0 nn rest x s)
    (hT : PT P a s0 nn = contR Yid (PV P a s0 nn) nn g x aa b c d (f + 1))
    (hbd : Bd s0 nn aa b c d) (hbc : b < c) (hf : c - b ≤ f + 1) (hg : c - b < g)
    (hkb : PV P a s0 nn < Yid[x[b]!]!) (hkc : x[c - 1]! = PV P a s0 nn)
    (hdi : s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * b))
    (h10 : s.regs.r10.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4)
    (hbp : s.regs.rbp.toBitVec = P.p + BitVec.ofNat 64 (4 * (c - 1)))
    (hdx : s.regs.rdx.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d))
    (h8 : s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * aa))
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn))
    (hcx : s.regs.rcx.toBitVec = P.p + BitVec.ofNat 64 (4 * b)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 343 ∧
        PRight P a s0 nn rest g f (x.swapIfInBounds (c - 1) (d - 1)) aa b (c - 1) (d - 1) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 337⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hmem⟩, hcm, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hp4 := hok.2.2.2.1
  have hpN := hok.2.2.2.2
  have hxs := hvb.1
  unfold Bd at hbd
  have hdx' := m4_inv _ _ _ hdx (by omega)
  have hV : PV P a s0 nn < 2 ^ 31 := pv31 P a s0 nn
  obtain ⟨Fd, hld⟩ := x_load hmem (j := d - 1) (by omega)
  have hvd0 : x[d - 1]! < 2 ^ 31 := hvb.2 (d - 1) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hld (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, hdx', address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  rename_i w sw
  have hw : w + 4 = P.p + BitVec.ofNat 64 (4 * (d - 1)) := by
    simp (config := { zetaDelta := true }) only [hdx', ofNat_toNat_shr0, BitVec.setWidth_eq]
    exact BitVec.sub_add_cancel _ _
  clear_value w sw
  obtain ⟨Fc, hlc⟩ := x_load hmem (j := c - 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hlc (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, hbp, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    hbp, sv32 _ hvd0, sv32' _ hvd0, add_ofInt0, BitVec.ofNat_toNat]
  have hm1 := x_store hmem (j := c - 1) (by omega) (by omega) x[d - 1]!
  obtain ⟨Fd2, hld2⟩ := x_load hm1 (j := d - 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hld2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, BitVec.ofNat_toNat, address_size, Int64.reduceToInt, add_ofInt0]
      rw [← hw]; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 0
  kstep 1
  kstep 0
  tactic =>
  rename_i w2 sw2
  have hw2 : w2 + 4 = P.p + BitVec.ofNat 64 (4 * (c - 1)) := by
    simp (config := { zetaDelta := true }) only [hbp, ofNat_toNat_shr0, BitVec.setWidth_eq, BitVec.ofNat_toNat]
    exact BitVec.sub_add_cancel _ _
  clear_value w2 sw2
  have eax : (BitVec.setWidth 32 s.regs.rax.toBitVec).toInt = (PV P a s0 nn : Int) := by
    rw [hax, Track4.Search.Othernode.toInt32_ofNat hV]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    eax, add_ofInt0, BitVec.ofNat_toNat, ofNat32_toNat]
  rw [show w + BitVec.ofInt 64 4 = cellAddr 4 P.p (d - 1) from hw]
  have hm2 := x_store hm1 (j := d - 1) (by simp; omega) (by omega) (PV P a s0 nn)
  rw [copy_swap x (d - 1) (c - 1) _ (by omega) (by omega) hkc,
    swap_comm x (d - 1) (c - 1) (by omega) (by omega)] at hm2
  have hvb' := vb_swap hvb (i := c - 1) (j := d - 1) (by omega) (by omega) (by omega) (by omega) hseg
  have hbc1 : b ≠ c - 1 := fun e => by
    rw [e, yid_get (hvb.2 (c - 1) (by omega) (by omega)), hkc] at hkb; omega
  have hxb : (x.swapIfInBounds (c - 1) (d - 1))[b]! = x[b]! := swap_get_ne _ (by omega) (by omega)
  have hy0 : Yid[x[c - 1]!]! = PV P a s0 nn := by
    rw [yid_get (hvb.2 (c - 1) (by omega) (by omega)), hkc]
  refine .done _ ⟨rfl, ⟨A, L, l1, l2, ⟨vs, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hm2⟩, hcm,
    hvb'⟩, hT.trans (contR_eq _ _ _ _ _ _ _ _ _ _ hbc hy0), by unfold Bd; omega, by omega, by omega,
    fun _ => by rw [hxb]; exact hkb, hdi, h10, hw2, by show w + 4 = _; rw [hw],
    h8, hax, hcx⟩

set_option maxHeartbeats 2000000 in
/-- idx 349: the right scan stopped below the pivot: swap `b`, `c - 1`, then `L4080c5` (`adv`). -/
theorem rs_lt (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (hps : PS P s0 nn rest x s)
    (hT : PT P a s0 nn = iterF (bodyP Yid (PV P a s0 nn) nn) (g - 1)
      (x.swapIfInBounds b (c - 1), aa, b + 1, c - 1, d))
    (hbd : Bd s0 nn aa b c d) (hbc : b + 1 < c) (hg : c - b < g)
    (hdi : s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * b))
    (h10 : s.regs.r10.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4)
    (hbp : s.regs.rbp.toBitVec = P.p + BitVec.ofNat 64 (4 * (c - 1)))
    (hdx : s.regs.rdx.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d))
    (h8 : s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * aa))
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn))
    (hsi : s.regs.rsi.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 x[c - 1]!)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      (st.pc = sortintsProg.toExecutable.addrOf 46 ∧
        PHead P a s0 nn rest (g - 1) nn (x.swapIfInBounds b (c - 1)) aa (b + 1) (c - 1) d st.data) ∨
      (st.pc = sortintsProg.toExecutable.addrOf 62 ∧ PExit P a s0 nn rest st.data))
      ⟨s, sortintsProg.toExecutable.addrOf 349⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hmem⟩, hcm, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hp4 := hok.2.2.2.1
  have hpN := hok.2.2.2.2
  have hxs := hvb.1
  unfold Bd at hbd
  sym => kstep 1; tactic =>
  rename_i v0 st0
  have hv0 : v0 = s.regs.rdi.toBitVec - s.regs.rbp.toBitVec := by
    simp (config := { zetaDelta := true })
  clear_value v0; subst hv0
  sym => kstep 1; tactic =>
  rw [cond_a64, hdi, hbp, tn_add _ _ (by omega), tn_add _ _ (by omega)]
  have hn : ¬ (P.p.toNat + 4 * (c - 1) < P.p.toNat + 4 * b) := by omega
  simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Fb, hlb⟩ := x_load hmem (j := b) (by omega)
  have hvb0 : x[b]! < 2 ^ 31 := hvb.2 b (by omega) (by omega)
  have hvc0 : x[c - 1]! < 2 ^ 31 := hvb.2 (c - 1) (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hlb (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, hdi, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  rename_i w sw
  have hw : w + 4 = P.p + BitVec.ofNat 64 (4 * (c - 1)) := by
    simp (config := { zetaDelta := true }) only [hbp, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.sub_add_cancel _ _
  clear_value w sw
  obtain ⟨Fb2, hlb2⟩ := x_load hmem (j := b) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hlb2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, hdi, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have esi1 : (BitVec.ofNat 32 s.regs.rsi.toNat).toInt = (x[c - 1]! : Int) := by
    rw [UInt64.toNat, hsi, BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq, Track4.Search.Othernode.toInt32_ofNat hvc0]
  have esi2 : (BitVec.setWidth 32 s.regs.rsi.toBitVec).toInt = (x[c - 1]! : Int) := by
    rw [hsi, BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq, Track4.Search.Othernode.toInt32_ofNat hvc0]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    hdi, esi1, esi2, add_ofInt0, BitVec.ofNat_toNat, ofNat32_toNat]
  have hm1 := x_store hmem (j := b) (by omega) (by omega) x[c - 1]!
  obtain ⟨Fc, hlc⟩ := x_load hm1 (j := c - 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hlc (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, BitVec.ofNat_toNat, address_size, Int64.reduceToInt, add_ofInt0]
      rw [← hw]; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    sv32 _ hvb0, sv32' _ hvb0, add_ofInt0, BitVec.ofNat_toNat]
  rw [show w + BitVec.ofInt 64 4 = cellAddr 4 P.p (c - 1) from hw]
  have hm2 := x_store hm1 (j := c - 1) (by simp; omega) (by omega) x[b]!
  rw [← swap_set x b (c - 1) (by omega) (by omega)] at hm2
  have hvb' := vb_swap hvb (i := b) (j := c - 1) (by omega) (by omega) (by omega) (by omega) hseg
  have hT' : PT P a s0 nn = contL Yid (PV P a s0 nn) nn (g - 1) nn (x.swapIfInBounds b (c - 1)) aa
      (b + 1) (c - 1) d := hT.trans (iterF_contL _ _ _ _ _ _ _ _ _ (fun _ => by omega))
  sym => kstep 1; kstep 1; tactic =>
  exact adv P hok a s0 nn rest hseg (g - 1) nn _ aa b (c - 1) d _
    ⟨A, L, l1, l2, ⟨vs, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hm2⟩, hcm, hvb'⟩
    hT' (by unfold Bd; omega) (by omega) (by omega) hdi h10 h10 hw hdx h8 hax

set_option maxHeartbeats 2000000 in
/-- `L40849a` (idx 343): one step of the right scan. -/
theorem right_step (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g f : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (h : PRight P a s0 nn rest g f x aa b c d s) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      (st.pc = sortintsProg.toExecutable.addrOf 343 ∧ ∃ g' f' x' aa' b' c' d', c' - b' < c - b ∧
        PRight P a s0 nn rest g' f' x' aa' b' c' d' st.data) ∨
      (st.pc = sortintsProg.toExecutable.addrOf 46 ∧ ∃ g' f' x' aa' b' c' d', c' - b' + 1 < c - b ∧
        PHead P a s0 nn rest g' f' x' aa' b' c' d' st.data) ∨
      (st.pc = sortintsProg.toExecutable.addrOf 62 ∧ PExit P a s0 nn rest st.data))
      ⟨s, sortintsProg.toExecutable.addrOf 343⟩ := by
  obtain ⟨hps, hT, hbd, hf, hg, hkb, hdi, h10, hbp, hdx, h8, hax, hcx⟩ := h
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hmem⟩, hcm, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hp4 := hok.2.2.2.1
  have hpN := hok.2.2.2.2
  have hxs := hvb.1
  have hbd' := hbd
  unfold Bd at hbd'
  sym => kstep 0; kstep 1; tactic =>
  rename_i v0 st0
  have hv0 : v0 = s.regs.rdi.toBitVec - s.regs.rbp.toBitVec := by
    simp (config := { zetaDelta := true })
  clear_value v0; subst hv0
  sym => kstep 1; tactic =>
  have hpn := tn_m4 _ _ _ hbp (by omega) (by omega)
  rw [cond_a64, hdi, tn_add _ _ (by omega)]
  by_cases hcb : c ≤ b
  · have hx : s.regs.rbp.toBitVec.toNat < P.p.toNat + 4 * b := by omega
    simp only [hx, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr (Or.inr ⟨rfl, x, aa, b, c, d,
      hT.trans (contR_stop _ _ _ _ _ _ _ _ _ _ hcb), hcb, hbd, ps_of hps rfl rfl rfl rfl rfl rfl rfl,
      hcx, hbp, hdx, h8, hax⟩))
  have hx : ¬ s.regs.rbp.toBitVec.toNat < P.p.toNat + 4 * b := by omega
  simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hbp' := m4_inv _ _ _ hbp (by omega)
  obtain ⟨Fc, hlc⟩ := x_load hmem (j := c - 1) (by omega)
  have hvc0 : x[c - 1]! < 2 ^ 31 := hvb.2 (c - 1) (by omega) (by omega)
  have hV : PV P a s0 nn < 2 ^ 31 := pv31 P a s0 nn
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hlc (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, hbp', address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  rename_i v st
  have hv : v = BitVec.ofNat 32 x[c - 1]! - BitVec.ofNat 32 (PV P a s0 nn) := by
    simp (config := { zetaDelta := true }) only [arrInt, ld32, ofNat_toNat_shr0, BitVec.setWidth_eq,
      sw3264, hax]
  have hge : ((st.sf == st.of)) = decide (PV P a s0 nn ≤ x[c - 1]!) := by
    simp (config := { zetaDelta := true }) only [arrInt, ld32, ofNat_toNat_shr0, BitVec.setWidth_eq,
      sw3264, hax, hv]
    rw [Track4.cond_ge32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hvc0, Track4.Search.Othernode.toInt32_ofNat hV]
    simp
  have hz : st.zf = decide (x[c - 1]! = PV P a s0 nn) := by
    simp (config := { zetaDelta := true }) only [arrInt, ld32, ofNat_toNat_shr0, BitVec.setWidth_eq,
      sw3264, hax, hv]
    rw [Track4.cond_z32]
    have hz' : (BitVec.ofNat 32 x[c - 1]! = BitVec.ofNat 32 (PV P a s0 nn)) ↔ x[c - 1]! = PV P a s0 nn :=
      ⟨fun h => ofNat32_inj hvc0 hV h, fun h => h ▸ rfl⟩
    simp only [hz']
  clear_value st v
  subst hv
  have hy0 : Yid[x[c - 1]!]! = x[c - 1]! := yid_get hvc0
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  sym => kstep 1; tactic =>
  simp only [hge]
  by_cases hge' : PV P a s0 nn ≤ x[c - 1]!
  · simp only [hge', decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    simp only [hz]
    by_cases heq : x[c - 1]! = PV P a s0 nn
    · simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (rs_eq P hok a s0 nn rest hseg g f' x aa b c d _
        (ps_of hps rfl rfl rfl rfl rfl rfl rfl) hT hbd (by omega) hf hg (hkb (by omega))
        heq hdi h10 hbp' hdx h8 hax hcx)
      rintro st ⟨hpc, hh⟩
      exact Or.inl ⟨hpc, g, f', _, aa, b, c - 1, d - 1, by omega, hh⟩
    · simp only [heq, decide_false, Bool.not_false, ↓reduceIte]
      sym => kstep 0; kstep 1; kstep 0; tactic =>
      rename_i w2 sw2
      have hw2 : w2 + 4 = P.p + BitVec.ofNat 64 (4 * (c - 1)) := by
        simp (config := { zetaDelta := true }) only [hbp', ofNat_toNat_shr0, BitVec.setWidth_eq,
          BitVec.ofNat_toNat]
        exact BitVec.sub_add_cancel _ _
      clear_value w2 sw2
      have hgt : PV P a s0 nn < Yid[x[c - 1]!]! := by rw [hy0]; exact Nat.lt_of_le_of_ne hge' (Ne.symm heq)
      exact .done _ (Or.inl ⟨rfl, g, f', x, aa, b, c - 1, d, by omega,
        ps_of hps rfl rfl rfl rfl rfl rfl rfl,
        hT.trans (contR_gt _ _ _ _ _ _ _ _ _ _ (by omega) hgt), by unfold Bd; omega, by omega, by omega,
        fun h => hkb (by omega), hdi, h10, hw2, hdx, h8, hax, hcx⟩)
  · simp only [hge', decide_false, Bool.false_eq_true, ↓reduceIte]
    have hbc1 : b ≠ c - 1 := by
      intro e; have := hkb (by omega); rw [e, hy0] at this; exact hge' (Nat.le_of_lt this)
    have hT' := hT.trans (contR_lt _ _ _ _ _ _ _ _ _ _ (by omega)
      (show Yid[x[c - 1]!]! < PV P a s0 nn by rw [hy0]; exact Nat.lt_of_not_le hge'))
    sym => kstep 0; tactic =>
    refine eventually_weaken _ _ _ _ ?_ (rs_lt P hok a s0 nn rest hseg g x aa b c d _
      (ps_of hps rfl rfl rfl rfl rfl rfl rfl) hT' hbd (by omega) hg hdi h10 hbp' hdx h8 hax rfl)
    rintro st (⟨hpc, hh⟩ | ⟨hpc, hh⟩)
    · exact Or.inr (Or.inl ⟨hpc, _, _, _, aa, b + 1, c - 1, d, by omega, hh⟩)
    · exact Or.inr (Or.inr ⟨hpc, hh⟩)

/-- The partition loop, from either scan head, to its exit. -/
theorem scan_loop (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) : ∀ n g f x aa b c d s,
      (2 * (c - b) + 1 ≤ n → PHead P a s0 nn rest g f x aa b c d s →
        Eventually (step1 sortintsProg.toExecutable) (fun st =>
          st.pc = sortintsProg.toExecutable.addrOf 62 ∧ PExit P a s0 nn rest st.data)
          ⟨s, sortintsProg.toExecutable.addrOf 46⟩) ∧
      (2 * (c - b) ≤ n → PRight P a s0 nn rest g f x aa b c d s →
        Eventually (step1 sortintsProg.toExecutable) (fun st =>
          st.pc = sortintsProg.toExecutable.addrOf 62 ∧ PExit P a s0 nn rest st.data)
          ⟨s, sortintsProg.toExecutable.addrOf 343⟩) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro g f x aa b c d s
  constructor
  · intro hn h
    refine eventually_trans _ _ _ _ (head_step P hok a s0 nn rest hseg g f x aa b c d s h) ?_
    rintro ⟨d', pc'⟩ (⟨hpc, g', f', x', aa', b', c', d'', hlt, hh⟩ | ⟨hpc, f', hh⟩ | hex)
    · simp only at hpc; subst hpc
      exact (ih (2 * (c' - b') + 1) (by omega) g' f' x' aa' b' c' d'' d').1 (Nat.le_refl _) hh
    · simp only at hpc; subst hpc
      exact (ih (2 * (c - b)) (by omega) g f' x aa b c d d').2 (Nat.le_refl _) hh
    · exact .done _ hex
  · intro hn h
    refine eventually_trans _ _ _ _ (right_step P hok a s0 nn rest hseg g f x aa b c d s h) ?_
    rintro ⟨d', pc'⟩ (⟨hpc, g', f', x', aa', b', c', d'', hlt, hh⟩ |
      ⟨hpc, g', f', x', aa', b', c', d'', hlt, hh⟩ | hex)
    · simp only at hpc; subst hpc
      exact (ih (2 * (c' - b')) (by omega) g' f' x' aa' b' c' d'' d').2 (Nat.le_refl _) hh
    · simp only at hpc; subst hpc
      exact (ih (2 * (c' - b') + 1) (by omega) g' f' x' aa' b' c' d'' d').1 (Nat.le_refl _) hh
    · exact .done _ hex

end Blocks

end Track4.Sp.Fn.Sortints.Part
