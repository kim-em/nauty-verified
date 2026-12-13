import Track4.Sp.Fn.Sortints.PartDefs
import Track4.Sp.Fn.Sortindirect.PartPiv

/-!
# `sortints`'s partition block: the pivot (`PivB`, idx 18 → 46)

Port of `Sortindirect/PartPiv.lean`. `piv_entry` (idx 18 → 32 / 357: spill `nn`, load `x[s0]`,
`x[s0+nn/2]`, `x[s0+nn-1]` into `eax`/`edx`/`esi`, `rbp = xc`), then for `nn < 320` the median
of 3 `med3` (idx 32 → 38, with the branch at `L408598`), otherwise the median of 9: `ld9a` +
`med9a` (idx 357 → 366, `ecx`), `ld9b` + `med9b` (366 → 375, `eax`), `ld9c` + `med9c`
(375 → 384, `edx`), `med_fin` (384 → 38, `eax`); finally `piv_tail` (idx 38 → 46, `PHead` of
the first pass). `piv_b` chains them. The keys are the entries themselves (`Yid`).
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
open Track4.Sp.Fn.Sortindirect.Part (ld32 x_load x_store l0_load l0_store cond_be64 tn_add tn_m4 m4_of
  m4_inv add_ofInt0 cond_a64 ofNat64_toNat toInt64_ofNat addrD e32 sw2 cm_l cm_ge cm_le cm_g ite32
  lt31_ite rdw rdw' l4nn dlea sar1 addrJ cond_g319 addrR median_lt sext32n)

/-- The registers and memory the median blocks keep. -/
def Fx (s st : MachineData) : Prop :=
  st.regs.rbp = s.regs.rbp ∧ st.regs.rsp = s.regs.rsp ∧ st.df = s.df ∧ st.dmem = s.dmem ∧
    st.regs.r15 = s.regs.r15 ∧ st.regs.r14 = s.regs.r14 ∧ st.regs.r9 = s.regs.r9 ∧
    st.regs.r11 = s.regs.r11

theorem Fx.trans {s t u : MachineData} (h1 : Fx s t) (h2 : Fx t u) : Fx s u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8⟩

theorem ps_fx {P : Par} {s0 nn : Nat} {rest : List (Nat × Nat)} {x : Array Nat} {s t : MachineData}
    (h : PS P s0 nn rest x s) (f : Fx s t) : PS P s0 nn rest x t :=
  ps_of h f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2.1 f.2.2.2.2.2.2.1 f.2.2.2.2.2.2.2

/-- After the pivot loads (idx 32 / 357). -/
def PE (P : Par) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData) : Prop :=
  PS P s0 nn rest a s ∧ s.regs.rbp.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * (s0 + nn)) ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 a[s0]! ∧
    s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 a[s0 + nn / 2]! ∧
    s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 a[s0 + nn - 1]! ∧
    s.regs.r8.toBitVec = BitVec.ofNat 64 (4 * (nn / 2)) ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * nn)

section Blocks
variable [WellFormedLayout sortintsProg]

/-- idx 18 (`L408040`) to the first left scan head. -/
def PivB (P : Par) : Prop :=
  ∀ a s0 nn rest s, AtDisp P a s0 nn rest s → 10 < nn →
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 46 ∧
        PHead P a s0 nn rest (nn + 1) nn a s0 s0 (s0 + nn) (s0 + nn) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 18⟩

set_option maxHeartbeats 2000000 in
/-- idx 18 (`L408040`): spill `nn`, load the three keys, branch on `nn < 320`. -/
theorem piv_entry (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hd : AtDisp P a s0 nn rest s) (hn : 10 < nn) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      ((nn < 320 ∧ st.pc = sortintsProg.toExecutable.addrOf 32) ∨
        (320 ≤ nn ∧ st.pc = sortintsProg.toExecutable.addrOf 357)) ∧ PE P a s0 nn rest st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 18⟩ := by
  obtain ⟨hout, A, L, ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩, hstk, hA0, h15, h14, h9, h11⟩ := hd
  have hob := outer_bounds hout
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  have hvals := out_vals hok hout
  have hvb : VB P s0 nn a := ⟨hob.1, fun j h1 h2 => hvals j (by omega) (by omega)⟩
  have hp4 := hok.2.2.2.1
  have hpN := hok.2.2.2.2
  have hnn : nn < 2 ^ 31 := by have := hok.2.1; omega
  have hxs := hob.1
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have e14 : BitVec.ofNat 32 s.regs.r14.toNat = BitVec.ofNat 32 nn := by
    rw [← h14, UInt64.toNat, BitVec.ofNat_toNat]
  obtain ⟨F0, hl0⟩ := x_load hmem (j := s0) (by omega)
  sym =>
  kstep 0
  kstep 1
  tactic =>
  simp only [e14, sext32n _ hnn]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h15, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, ld32]
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 1 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; tactic =>
  simp only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, rdw', e14, sar1 nn hnn]
  obtain ⟨Fl, hll⟩ := l0_load hmem
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hll (by simp (config := { zetaDelta := true }); rw [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, toInt64_ofNat (show nn < 2 ^ 63 by omega)]
  rw [show s.regs.rsp.toBitVec + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-120) = r - 0x2c8 by
    rw [hrsp]; bv_omega, l4nn nn hnn]
  have hm1 := l0_store hmem (nn : Int)
  sym =>
  kstep 1
  kstep 1
  kstep 1
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat, toInt64_ofNat (show 4 * nn < 2 ^ 63 by omega), rdw',
    sext32n _ (by omega : nn / 2 < 2 ^ 31), toInt64_ofNat (show nn / 2 < 2 ^ 63 by omega),
    l4nn _ (by omega : nn / 2 < 2 ^ 31)]
  rw [dlea _ _ s0 nn h15 (by omega) (by omega)]
  obtain ⟨F1, hl1⟩ := x_load hm1 (j := s0 + nn - 1) (by omega)
  obtain ⟨F2, hl2⟩ := x_load hm1 (j := s0 + nn / 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, address_size, Int64.reduceToInt]
      simp only [add_ofInt0, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, address_size, Int64.reduceToInt, h15,
        toInt64_ofNat (show nn / 2 < 2 ^ 63 by omega)]
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, toInt64_ofNat (show nn / 2 < 2 ^ 63 by omega)]
      exact (addrJ _ _ _).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 nn - 319#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq, h14]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [e14, cond_g319 nn hnn]
  have hfin : ∀ st : MachineData, st.regs.rsp = s.regs.rsp → st.df = s.df →
      st.dmem = Mem.storeInt s.dmem (r - 712) 8 ↑nn →
      st.regs.r15 = s.regs.r15 → st.regs.r9 = s.regs.r9 → st.regs.r14 = s.regs.r14 →
      st.regs.r11 = s.regs.r11 →
      st.regs.rbp.toBitVec = P.p + BitVec.ofNat 64 (4 * (s0 + nn - 1)) →
      st.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 a[s0]!) →
      st.regs.rdx.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt a (s0 + nn / 2))))) →
      st.regs.rsi.toBitVec = BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt a (s0 + nn - 1))))) →
      st.regs.r8.toBitVec = BitVec.ofNat 64 (4 * (nn / 2)) → st.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * nn) →
      PE P a s0 nn rest st := by
    intro st e1 e2 e4 e5 e6 e7 e8 ebp eax edx esi e8' edi
    refine ⟨⟨A, L, l1, l2, ⟨vs, hsav, by rw [e1, hrsp, hr], by rw [e2, hdf],
      by rw [e4, hr]; exact hm1⟩, ⟨hstk, hA0, by rw [e5, h15], by rw [e7, h14], by rw [e6, h9],
      by rw [e8, h11]⟩, hvb⟩, ?_, ?_, ?_, ?_, e8', edi⟩
    · rw [ebp, m4_of, show s0 + nn - 1 + 1 = s0 + nn by omega]
    · rw [eax, rdw']
    · rw [edx, arrInt, ld32, rdw']
    · rw [esi, arrInt, ld32, rdw']
  by_cases hc : 319 < nn
  · simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨Or.inr ⟨by omega, rfl⟩, hfin _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, hfin _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

set_option maxHeartbeats 2000000 in
/-- idx 32 (`nn < 320`): `eax := median k0 kM kL` (`eax = k0`, `edx = kM`, `esi = kL`). -/
theorem med3 (s : MachineData) (k0 kM kL : Nat) (h0 : k0 < 2 ^ 31) (hM : kM < 2 ^ 31) (hL : kL < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 k0)
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 kM)
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 kL) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 38 ∧
        st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (median k0 kM kL) ∧ Fx s st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 32⟩ := by
  have eax := e32 hax
  have edx := e32 hdx
  have esi := e32 hsi
  sym => kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 kM := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, hdx]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [eax, edx, esi]
  rw [Track4.cond_g32, Track4.Search.Othernode.toInt32_ofNat h0, Track4.Search.Othernode.toInt32_ofNat hM]
  by_cases c1 : kM < k0
  · simp only [Int.ofNat_lt, c1, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kM - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdx, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kM < kL then kL else kM) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdx, hsi, edx, esi]
      rw [cm_l hM hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kL < k0 then (if kM < kL then kL else kM) else k0) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, hsi, eax, esi]
      rw [cm_g h0 hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind
  · simp only [Int.ofNat_lt, c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if k0 < kL then kL else k0) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, hsi, eax, esi]
      rw [cm_l h0 hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kM - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdx, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kM ≤ kL then kM else (if k0 < kL then kL else k0)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdx, hsi, edx, esi]
      rw [cm_le hM hL, ite32]
    clear_value w; subst hw
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind

set_option maxHeartbeats 2000000 in
/-- idx 360: `ecx := median k0 k1 k2` (`eax = k0`, `ecx = k1`, `r10d = k2`). -/
theorem med9a (s : MachineData) (k0 k1 k2 : Nat) (h0 : k0 < 2 ^ 31) (h1 : k1 < 2 ^ 31) (h2 : k2 < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 k0)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k1)
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 k2) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 366 ∧
        st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (median k0 k1 k2) ∧ Fx s st.data ∧
        st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rdi = s.regs.rdi)
      ⟨s, sortintsProg.toExecutable.addrOf 360⟩ := by
  have eax := e32 hax
  have ecx := e32 hcx
  have e10 := e32 h10
  sym => kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 k1 - BitVec.ofNat 32 k0 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hcx, hax]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [eax, ecx, e10]
  rw [Track4.cond_l32, Track4.Search.Othernode.toInt32_ofNat h1, Track4.Search.Othernode.toInt32_ofNat h0]
  by_cases c1 : k1 < k0
  · simp only [Int.ofNat_lt, c1, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k1 - BitVec.ofNat 32 k2 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hcx, h10]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if k1 < k2 then k2 else k1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hcx, h10, ecx, e10]
      rw [cm_l h1 h2, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k2 - BitVec.ofNat 32 k0 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', h10, hax]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if k0 ≤ k2 then k0 else (if k1 < k2 then k2 else k1)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', h10, hax, e10, eax]
      rw [cm_ge h2 h0, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind
  · simp only [Int.ofNat_lt, c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k2 - BitVec.ofNat 32 k0 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', h10, hax]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if k0 ≤ k2 then k2 else k0) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', h10, hax, e10, eax]
      rw [cm_ge h2 h0, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 k1 - BitVec.ofNat 32 k2 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hcx, h10]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if k2 < k1 then (if k0 ≤ k2 then k2 else k0) else k1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hcx, h10, ecx, e10]
      rw [cm_g h1 h2, ite32]
    clear_value w; subst hw
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind

set_option maxHeartbeats 2000000 in
/-- idx 369: `eax := median kA kM kB` (`eax = kA`, `edx = kM`, `r8d = kB`). -/
theorem med9b (s : MachineData) (kA kM kB : Nat) (hA : kA < 2 ^ 31) (hM : kM < 2 ^ 31) (hB : kB < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 kA)
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 kM)
    (h8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 kB) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 375 ∧
        st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (median kA kM kB) ∧ Fx s st.data ∧
        st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdi = s.regs.rdi)
      ⟨s, sortintsProg.toExecutable.addrOf 369⟩ := by
  have eax := e32 hax
  have edx := e32 hdx
  have e8 := e32 h8
  sym => kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 kA - BitVec.ofNat 32 kM := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, hdx]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [eax, edx, e8]
  rw [Track4.cond_g32, Track4.Search.Othernode.toInt32_ofNat hA, Track4.Search.Othernode.toInt32_ofNat hM]
  by_cases c1 : kM < kA
  · simp only [Int.ofNat_lt, c1, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kB - BitVec.ofNat 32 kM := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', h8, hdx]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kM ≤ kB then kB else kM) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', h8, hdx, e8, edx]
      rw [cm_ge hB hM, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kA - BitVec.ofNat 32 kB := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, h8]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kB < kA then (if kM ≤ kB then kB else kM) else kA) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, h8, eax, e8]
      rw [cm_g hA hB, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind
  · simp only [Int.ofNat_lt, c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kA - BitVec.ofNat 32 kB := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, h8]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kA < kB then kB else kA) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, h8, eax, e8]
      rw [cm_l hA hB, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kB - BitVec.ofNat 32 kM := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', h8, hdx]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kM ≤ kB then kM else (if kA < kB then kB else kA)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', h8, hdx, e8, edx]
      rw [cm_ge hB hM, ite32]
    clear_value w; subst hw
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind

set_option maxHeartbeats 2000000 in
/-- idx 378: `edx := median kC kD kL` (`edx = kC`, `edi = kD`, `esi = kL`). -/
theorem med9c (s : MachineData) (kC kD kL : Nat) (hC : kC < 2 ^ 31) (hD : kD < 2 ^ 31) (hL : kL < 2 ^ 31)
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 kC)
    (hdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 kD)
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 kL) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 384 ∧
        st.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (median kC kD kL) ∧ Fx s st.data ∧
        st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rax = s.regs.rax)
      ⟨s, sortintsProg.toExecutable.addrOf 378⟩ := by
  have edx := e32 hdx
  have edi := e32 hdi
  have esi := e32 hsi
  sym => kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 kC - BitVec.ofNat 32 kD := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdx, hdi]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [edx, edi, esi]
  rw [Track4.cond_g32, Track4.Search.Othernode.toInt32_ofNat hC, Track4.Search.Othernode.toInt32_ofNat hD]
  by_cases c1 : kD < kC
  · simp only [Int.ofNat_lt, c1, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kD - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdi, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kD < kL then kL else kD) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdi, hsi, edi, esi]
      rw [cm_l hD hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kC - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdx, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kL < kC then (if kD < kL then kL else kD) else kC) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdx, hsi, edx, esi]
      rw [cm_g hC hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind
  · simp only [Int.ofNat_lt, c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kC - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdx, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kC < kL then kL else kC) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdx, hsi, edx, esi]
      rw [cm_l hC hL, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 kD - BitVec.ofNat 32 kL := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdi, hsi]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if kD ≤ kL then kD else (if kC < kL then kL else kC)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hdi, hsi, edi, esi]
      rw [cm_le hD hL, ite32]
    clear_value w; subst hw
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind

set_option maxHeartbeats 2000000 in
/-- idx 384 (`L40851e`): `eax := median m1 m2 m3` (`ecx = m1`, `eax = m2`, `edx = m3`). -/
theorem med_fin (s : MachineData) (m1 m2 m3 : Nat) (h1 : m1 < 2 ^ 31) (h2 : m2 < 2 ^ 31) (h3 : m3 < 2 ^ 31)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 m1)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 m2)
    (hdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m3) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 38 ∧
        st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (median m1 m2 m3) ∧ Fx s st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 384⟩ := by
  have ecx := e32 hcx
  have eax := e32 hax
  have edx := e32 hdx
  sym => kstep 0; kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 m1 - BitVec.ofNat 32 m2 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hcx, hax]
  clear_value v; subst hv
  sym => kstep 1; tactic =>
  simp only [ecx, eax, edx]
  rw [Track4.cond_g32, Track4.Search.Othernode.toInt32_ofNat h1, Track4.Search.Othernode.toInt32_ofNat h2]
  by_cases c1 : m2 < m1
  · simp only [Int.ofNat_lt, c1, decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 m2 - BitVec.ofNat 32 m3 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, hdx]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if m2 < m3 then m3 else m2) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, hdx, eax, edx]
      rw [cm_l h2 h3, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 m1 - BitVec.ofNat 32 m3 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hcx, hdx]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if m1 ≤ m3 then m1 else (if m2 < m3 then m3 else m2)) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hcx, hdx, ecx, edx]
      rw [cm_le h1 h3, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind
  · simp only [Int.ofNat_lt, c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 m1 - BitVec.ofNat 32 m3 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hcx, hdx]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if m1 < m3 then m3 else m1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hcx, hdx, ecx, edx]
      rw [cm_l h1 h3, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 m2 - BitVec.ofNat 32 m3 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, hdx]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i w
    have hw : w = BitVec.ofNat 32 (if m3 < m2 then (if m1 < m3 then m3 else m1) else m2) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.ofNat_toNat, sw2, rdw, rdw', hax, hdx, eax, edx]
      rw [cm_g h2 h3, ite32]
    clear_value w; subst hw
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp only [rdw, rdw', BitVec.ofNat_toNat, sw2]
    congr 1
    unfold median; grind

set_option maxHeartbeats 2000000 in
/-- idx 357 (`L4084c6`): `ecx = x[s0+1]`, `r10d = x[s0+2]`. -/
theorem ld9a (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hn : 10 < nn) (hseg : s0 + nn ≤ P.X.size) (hps : PS P s0 nn rest a s) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 360 ∧
        st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 a[s0 + 1]! ∧
        st.data.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 a[s0 + 2]! ∧ Fx s st.data ∧
        st.data.regs.rax = s.regs.rax ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rdi = s.regs.rdi)
      ⟨s, sortintsProg.toExecutable.addrOf 357⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hmem⟩, ⟨_, _, h15, _⟩, hvb⟩ := hps'
  have hxs := hvb.1
  have hpN := hok.2.2.2.2
  obtain ⟨F1, hl1⟩ := x_load hmem (j := s0 + 1) (by omega)
  obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + 2) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h15, address_size, Int64.reduceToInt,
        BitVec.ofNat_toNat]
      exact addrD _ _ _ _ (by push_cast; omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h15, address_size, Int64.reduceToInt,
        BitVec.ofNat_toNat]
      exact addrD _ _ _ _ (by push_cast; omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [arrInt, ld32, rdw']
  · simp only [arrInt, ld32, rdw']

set_option maxHeartbeats 2000000 in
/-- idx 366 (`L4084e3`): `eax = x[s0+nn/2-1]`, `r8d = x[s0+nn/2+1]`. -/
theorem ld9b (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hn : 10 < nn) (hseg : s0 + nn ≤ P.X.size) (hps : PS P s0 nn rest a s)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (4 * (nn / 2))) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 369 ∧
        st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 a[s0 + nn / 2 - 1]! ∧
        st.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 a[s0 + nn / 2 + 1]! ∧ Fx s st.data ∧
        st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdi = s.regs.rdi)
      ⟨s, sortintsProg.toExecutable.addrOf 366⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hmem⟩, ⟨_, _, h15, _⟩, hvb⟩ := hps'
  have hxs := hvb.1
  have hpN := hok.2.2.2.2
  obtain ⟨F1, hl1⟩ := x_load hmem (j := s0 + nn / 2 - 1) (by omega)
  obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + nn / 2 + 1) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h15, h8, toInt64_ofNat (show 4 * (nn / 2) < 2 ^ 63 by omega), address_size, Int64.reduceToInt,
        BitVec.ofNat_toNat]
      exact (addrR _ _ _ _ _ (by push_cast; omega)).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h15, h8, toInt64_ofNat (show 4 * (nn / 2) < 2 ^ 63 by omega), address_size, Int64.reduceToInt,
        BitVec.ofNat_toNat]
      exact (addrR _ _ _ _ _ (by push_cast; omega)).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  · simp only [arrInt, ld32, rdw']
  · simp only [arrInt, ld32, rdw']

set_option maxHeartbeats 2000000 in
/-- idx 375 (`L408502`): `edx = x[s0+nn-3]`, `edi = x[s0+nn-2]`. -/
theorem ld9c (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hn : 10 < nn) (hseg : s0 + nn ≤ P.X.size) (hps : PS P s0 nn rest a s)
    (hdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * nn)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 378 ∧
        st.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 a[s0 + nn - 3]! ∧
        st.data.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 a[s0 + nn - 2]! ∧ Fx s st.data ∧
        st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rax = s.regs.rax ∧ st.data.regs.rsi = s.regs.rsi)
      ⟨s, sortintsProg.toExecutable.addrOf 375⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hmem⟩, ⟨_, _, h15, _⟩, hvb⟩ := hps'
  have hxs := hvb.1
  have hpN := hok.2.2.2.2
  obtain ⟨F1, hl1⟩ := x_load hmem (j := s0 + nn - 3) (by omega)
  obtain ⟨F2, hl2⟩ := x_load hmem (j := s0 + nn - 2) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h15, hdi, toInt64_ofNat (show 4 * nn < 2 ^ 63 by omega), address_size, Int64.reduceToInt,
        BitVec.ofNat_toNat]
      exact (addrR _ _ _ _ _ (by push_cast; omega)).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h15, hdi, toInt64_ofNat (show 4 * nn < 2 ^ 63 by omega), address_size, Int64.reduceToInt,
        BitVec.ofNat_toNat]
      exact (addrR _ _ _ _ _ (by push_cast; omega)).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · simp only [arrInt, ld32, rdw']
  · simp only [arrInt, ld32, rdw']

set_option maxHeartbeats 2000000 in
/-- idx 38 (`L40808e`): `x0 ≤ xc`, so no early exit; the cursors of the first pass. -/
theorem piv_tail (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (s : MachineData) (hn : 10 < nn) (hseg : s0 + nn ≤ P.X.size) (hps : PS P s0 nn rest a s)
    (hbp : s.regs.rbp.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * (s0 + nn)))
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      st.pc = sortintsProg.toExecutable.addrOf 46 ∧
        PHead P a s0 nn rest (nn + 1) nn a s0 s0 (s0 + nn) (s0 + nn) st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 38⟩ := by
  have hp4 := hok.2.2.2.1
  have hpN := hok.2.2.2.2
  have h15 : s.regs.r15.toBitVec = P.p + BitVec.ofNat 64 (4 * s0) := by
    obtain ⟨_, _, _, _, _, hcm, _⟩ := hps; exact hcm.2.2.1
  sym => kstep 0; kstep 1; tactic =>
  rename_i v0 st0
  have hv0 : v0 = s.regs.r15.toBitVec - s.regs.rbp.toBitVec := by
    simp (config := { zetaDelta := true })
  clear_value v0; subst hv0
  sym => kstep 1; tactic =>
  have e2 := tn_m4 _ _ _ hbp (by omega) (by omega)
  rw [cond_a64, h15, tn_add _ _ (by omega)]
  have hn' : ¬ (s.regs.rbp.toBitVec.toNat < P.p.toNat + 4 * s0) := by omega
  simp only [hn', decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 1; kstep 1; kstep 1; kstep 1; kstep 1; kstep 0; tactic =>
  refine .done _ ⟨rfl, ps_of hps rfl rfl rfl rfl rfl rfl rfl, passes_unfold _ _ _ _ _ _ _ _ _,
    ⟨Nat.le_refl _, Nat.le_refl _, by omega, Nat.le_refl _, Nat.le_refl _⟩, by omega, by omega, by omega,
    h15, ?_, hbp, hbp, h15, hax⟩
  simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    Int64.reduceToInt, add_ofInt0, h15]
  rfl

set_option maxHeartbeats 2000000 in
theorem piv_b (P : Par) (hok : P.Ok) : PivB P := by
  intro a s0 nn rest s hd hn
  have hob := outer_bounds hd.1
  have hseg : s0 + nn ≤ P.X.size := by have := hok.1; omega
  have hvals := out_vals hok hd.1
  have y : ∀ j, s0 ≤ j → j < s0 + nn → a[j]! < 2 ^ 31 := fun j h1 h2 => hvals j (by omega) (by omega)
  have yy : ∀ j, s0 ≤ j → j < s0 + nn → Yid[a[j]!]! = a[j]! := fun j h1 h2 => yid_get (y j h1 h2)
  refine eventually_trans _ _ _ _ (piv_entry P hok a s0 nn rest s hd hn) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hps, hbp, hax, hdx, hsi, h8, hdi⟩
  rcases hpc with ⟨hlt, hpc⟩ | ⟨hge, hpc⟩ <;> simp only at hpc <;> subst hpc
  · refine eventually_trans _ _ _ _ (med3 d1 _ _ _ (y (s0) (by omega) (by omega)) (y (s0 + nn / 2) (by omega) (by omega))
      (y (s0 + nn - 1) (by omega) (by omega)) hax hdx hsi) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc, hax2, f2⟩
    simp only at hpc; subst hpc
    have hpv : PV P a s0 nn = median a[s0]! a[s0 + nn / 2]! a[s0 + nn - 1]! := by
      unfold PV pivot
      simp only [if_pos hlt, Nat.add_zero]
      rw [show s0 + (nn - 1) = s0 + nn - 1 by omega, yy s0 (by omega) (by omega),
        yy (s0 + nn / 2) (by omega) (by omega), yy (s0 + nn - 1) (by omega) (by omega)]
    exact piv_tail P hok a s0 nn rest d2 hn hseg (ps_fx hps f2) (by rw [f2.1]; exact hbp)
      (by rw [hax2, hpv])
  · refine eventually_trans _ _ _ _ (ld9a P hok a s0 nn rest d1 hn hseg hps) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc, hcx2, h102, f2, ax2, dx2, si2, r82, di2⟩
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (med9a d2 _ _ _ (y (s0) (by omega) (by omega)) (y (s0 + 1) (by omega) (by omega))
      (y (s0 + 2) (by omega) (by omega)) (by rw [ax2]; exact hax) hcx2 h102) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc, hcx3, f3, dx3, si3, r83, di3⟩
    simp only at hpc; subst hpc
    have f13 := f2.trans f3
    refine eventually_trans _ _ _ _ (ld9b P hok a s0 nn rest d3 hn hseg (ps_fx hps f13)
      (by rw [r83, r82]; exact h8)) ?_
    rintro ⟨d4, pc4⟩ ⟨hpc, hax4, h84, f4, cx4, dx4, si4, di4⟩
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (med9b d4 _ _ _ (y (s0 + nn / 2 - 1) (by omega) (by omega)) (y (s0 + nn / 2) (by omega) (by omega))
      (y (s0 + nn / 2 + 1) (by omega) (by omega)) hax4 (by rw [dx4, dx3, dx2]; exact hdx) h84) ?_
    rintro ⟨d5, pc5⟩ ⟨hpc, hax5, f5, cx5, si5, di5⟩
    simp only at hpc; subst hpc
    have f15 := (f13.trans f4).trans f5
    refine eventually_trans _ _ _ _ (ld9c P hok a s0 nn rest d5 hn hseg (ps_fx hps f15)
      (by rw [di5, di4, di3, di2]; exact hdi)) ?_
    rintro ⟨d6, pc6⟩ ⟨hpc, hdx6, hdi6, f6, cx6, ax6, si6⟩
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (med9c d6 _ _ _ (y (s0 + nn - 3) (by omega) (by omega)) (y (s0 + nn - 2) (by omega) (by omega))
      (y (s0 + nn - 1) (by omega) (by omega)) hdx6 hdi6 (by rw [si6, si5, si4, si3, si2]; exact hsi)) ?_
    rintro ⟨d7, pc7⟩ ⟨hpc, hdx7, f7, cx7, ax7⟩
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (med_fin d7 _ _ _
      (median_lt (y (s0) (by omega) (by omega)) (y (s0 + 1) (by omega) (by omega))
      (y (s0 + 2) (by omega) (by omega)))
      (median_lt (y (s0 + nn / 2 - 1) (by omega) (by omega)) (y (s0 + nn / 2) (by omega) (by omega))
      (y (s0 + nn / 2 + 1) (by omega) (by omega)))
      (median_lt (y (s0 + nn - 3) (by omega) (by omega)) (y (s0 + nn - 2) (by omega) (by omega))
      (y (s0 + nn - 1) (by omega) (by omega)))
      (by rw [cx7, cx6, cx5, cx4]; exact hcx3) (by rw [ax7, ax6]; exact hax5) hdx7) ?_
    rintro ⟨d8, pc8⟩ ⟨hpc, hax8, f8⟩
    simp only at hpc; subst hpc
    have f18 := ((f15.trans f6).trans f7).trans f8
    have hpv : PV P a s0 nn = median (median a[s0]! a[s0 + 1]! a[s0 + 2]!)
        (median a[s0 + nn / 2 - 1]! a[s0 + nn / 2]! a[s0 + nn / 2 + 1]!)
        (median a[s0 + nn - 3]! a[s0 + nn - 2]! a[s0 + nn - 1]!) := by
      unfold PV pivot
      simp only [if_neg (show ¬ nn < 320 by omega), Nat.add_zero]
      rw [show s0 + (nn - 1) = s0 + nn - 1 by omega, show s0 + (nn - 2) = s0 + nn - 2 by omega,
        show s0 + (nn - 3) = s0 + nn - 3 by omega, show s0 + (nn / 2 - 1) = s0 + nn / 2 - 1 by omega,
        show s0 + (nn / 2 + 1) = s0 + nn / 2 + 1 by omega,
        yy s0 (by omega) (by omega), yy (s0 + 1) (by omega) (by omega), yy (s0 + 2) (by omega) (by omega),
        yy (s0 + nn / 2 - 1) (by omega) (by omega), yy (s0 + nn / 2) (by omega) (by omega),
        yy (s0 + nn / 2 + 1) (by omega) (by omega), yy (s0 + nn - 3) (by omega) (by omega),
        yy (s0 + nn - 2) (by omega) (by omega), yy (s0 + nn - 1) (by omega) (by omega)]
    exact piv_tail P hok a s0 nn rest d8 hn hseg (ps_fx hps f18) (by rw [f18.1]; exact hbp)
      (by rw [hax8, hpv])

end Blocks

end Track4.Sp.Fn.Sortints.Part
