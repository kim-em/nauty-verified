import Track4.Sp.Fn.Sortindirect.PartDefs

/-!
# `sortindirect`'s partition loop: the left scan head `L4079b0` and the right scan head
`L407db9`, to the loop exit `L4079e2`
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

/-- `ja` after `cmp y, x`. -/
theorem cond_a64 (x y : BitVec 64) :
    ((!((x - y).unsigned != x.unsigned - y.unsigned)) && !((x - y) == BitVec.zero 64)) =
      decide (y.toNat < x.toNat) := by
  rw [← Bool.not_or, cond_be64]
  by_cases h : x.toNat ≤ y.toNat
  · simp [h]
  · simp [h]; omega

theorem sv32' (v : Nat) (h : v < 2 ^ 31) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 v))).toInt = (v : Int) := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq,
    Track4.Search.Othernode.toInt32_ofNat h]

/-- The pass after a swap, stopped at once. -/
theorem iterF_stop (y : Array Nat) (v len g : Nat) (x : Array Nat) (a b c d : Nat) (h : c ≤ b) :
    iterF (bodyP y v len) g (x, a, b, c, d) = (x, a, b, c, d) := by
  cases g with
  | zero => rfl
  | succ g => exact passes_stop y v len g x a b c d h

theorem m4_inv (y p : BitVec 64) (k : Nat) (e : y + 4 = p + BitVec.ofNat 64 (4 * k)) (hk : 1 ≤ k) :
    y = p + BitVec.ofNat 64 (4 * (k - 1)) := by
  have h := m4_of p (k - 1)
  rw [show k - 1 + 1 = k by omega, ← e] at h
  have := congrArg (· - 4) h
  simpa using this.symm

theorem add_ofInt0 (y : BitVec 64) : y + BitVec.ofInt 64 0 = y := by simp

theorem sv32 (v : Nat) (h : v < 2 ^ 31) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat).toNat).toInt =
      (v : Int) := by
  rw [← Track4.Search.Othernode.toInt32_ofNat h]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 2000000 in
/-- `L407df8` (idx 368): load the next left key, back to the left scan head. -/
theorem df8 (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g f : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (hps : PS P s0 nn rest x s) (hT : PT P a s0 nn = contL P.Y (PV P a s0 nn) nn g f x aa b c d)
    (hbd : Bd s0 nn aa b c d) (hbc : b < c) (hf : c - b ≤ f) (hg : c - b < g)
    (h8 : s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * b))
    (hbx : s.regs.rbx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4)
    (hdi : s.regs.rdi.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c))
    (hax : s.regs.rax.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d))
    (h11 : s.regs.r11.toBitVec = P.p + BitVec.ofNat 64 (4 * aa))
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 50 ∧ PHead P a s0 nn rest g f x aa b c d st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 368⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, hcm, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  have hxs := hvb.1
  unfold Bd at hbd
  obtain ⟨F0, hl0⟩ := x_load hmem (j := b) (by omega)
  have hvb0 : x[b]! < P.Y.size := hvb.2 b (by omega) (by omega)
  have hv0 : x[b]! < 2 ^ 31 := by omega
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h8, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sext32 _ hv0]
  obtain ⟨Fy, hy⟩ := y_load hmem (j := x[b]!) hvb0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, ps_of hps rfl rfl rfl rfl rfl rfl rfl rfl, hT, hbd, hbc, hf, hg, h8, hbx, hdi, hax,
    h11, ?_, h10⟩
  simp only [arrInt, ld32, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

set_option maxHeartbeats 2000000 in
/-- `L4079ce` (idx 60): advance the left cursor; continue the scan or leave the loop. -/
theorem adv (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g f : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (hps : PS P s0 nn rest x s) (hT : PT P a s0 nn = contL P.Y (PV P a s0 nn) nn g f x aa (b + 1) c d)
    (hbd : Bd s0 nn aa (b + 1) c d) (hf : c - (b + 1) ≤ f) (hg : c - b < g)
    (h8 : s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * b))
    (hbx : s.regs.rbx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4)
    (hdi : s.regs.rdi.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c))
    (hax : s.regs.rax.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d))
    (h11 : s.regs.r11.toBitVec = P.p + BitVec.ofNat 64 (4 * aa))
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn)) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      (st.pc = sortindirectProg.toExecutable.addrOf 50 ∧
        PHead P a s0 nn rest g f x aa (b + 1) c d st.data) ∨
      (st.pc = sortindirectProg.toExecutable.addrOf 66 ∧ PExit P a s0 nn rest st.data))
      ⟨s, sortindirectProg.toExecutable.addrOf 60⟩ := by
  have hp4 := hok.2.2.2.2.2.1
  have hpN := hok.2.2.2.2.2.2.1
  unfold Bd at hbd
  sym => kstep 0; kstep 1; kstep 1; kstep 1; kstep 1; tactic =>
  rename_i v8 s8 vb sb vc sc
  have hv8 : v8 = P.p + BitVec.ofNat 64 (4 * (b + 1)) := by
    simp (config := { zetaDelta := true }) only [h8, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]; exact m4_of P.p b
  have hvb : vb = P.p + BitVec.ofNat 64 (4 * (b + 1)) + 4 := by
    simp (config := { zetaDelta := true }) only [hbx, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]; exact congrArg (· + 4) (m4_of P.p b)
  have hvc : vc = s.regs.rbx.toBitVec - s.regs.rdi.toBitVec := by
    simp (config := { zetaDelta := true })
  clear_value v8 vb vc
  subst hv8 hvb hvc
  sym => kstep 1; tactic =>
  have hcond : (((s.regs.rbx.toBitVec - s.regs.rdi.toBitVec).unsigned !=
      s.regs.rbx.toBitVec.unsigned - s.regs.rdi.toBitVec.unsigned) ||
      (s.regs.rbx.toBitVec - s.regs.rdi.toBitVec == BitVec.zero 64)) = decide (b + 1 < c) := by
    rw [cond_be64]
    have e1 : s.regs.rbx.toBitVec.toNat = P.p.toNat + 4 * (b + 1) := by
      rw [hbx, m4_of, tn_add _ _ (by omega)]
    have e2 := tn_m4 _ _ _ hdi (by omega) (by omega)
    rw [e1]
    by_cases hh : b + 1 < c
    · simp only [hh, decide_true, decide_eq_true_eq]; omega
    · simp only [hh, decide_false, decide_eq_false_iff_not]; omega
  simp only [hcond]
  by_cases hh : b + 1 < c
  · simp only [hh, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine eventually_weaken _ _ _ _ (fun st h => Or.inl h) (df8 P hok a s0 nn rest hseg g f x aa (b + 1) c d _
      (ps_of hps rfl rfl rfl rfl rfl rfl rfl rfl) hT hbd hh hf (by omega) rfl rfl hdi hax h11 h10)
  · simp only [hh, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inr ⟨rfl, x, aa, b + 1, c, d, ?_, by omega, hbd,
      ps_of hps rfl rfl rfl rfl rfl rfl rfl rfl, by show s.regs.rbx.toBitVec = _; rw [hbx, m4_of],
      hdi, hax, h11⟩)
    exact hT.trans (by rw [contL_stop _ _ _ _ _ _ _ _ _ _ (by omega), contR_stop _ _ _ _ _ _ _ _ _ _ (by omega)])

set_option maxHeartbeats 2000000 in
theorem head_step (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g f : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (h : PHead P a s0 nn rest g f x aa b c d s) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      (st.pc = sortindirectProg.toExecutable.addrOf 50 ∧ ∃ g' f' x' aa' b' c' d', c' - b' < c - b ∧
        PHead P a s0 nn rest g' f' x' aa' b' c' d' st.data) ∨
      (st.pc = sortindirectProg.toExecutable.addrOf 350 ∧ ∃ f',
        PRight P a s0 nn rest g f' x aa b c d st.data) ∨
      (st.pc = sortindirectProg.toExecutable.addrOf 66 ∧ PExit P a s0 nn rest st.data))
      ⟨s, sortindirectProg.toExecutable.addrOf 50⟩ := by
  obtain ⟨hps, hT, hbd, hbc, hf, hg, h8, hbx, hdi, hax, h11, hcx, h10⟩ := h
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, hcm, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hY31 := hok.2.2.2.1
  have hxs := hvb.1
  obtain ⟨F0, hl0⟩ := x_load hmem (j := b) (by unfold Bd at hbd; omega)
  have hv0 : x[b]! < 2 ^ 31 := by have := hvb.2 b (by unfold Bd at hbd; omega) (by unfold Bd at hbd; omega); omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h8, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, ld32]
  have hK : P.Y[x[b]!]! < 2 ^ 31 := by
    have := hok.2.2.2.2.1 x[b]! (hvb.2 b (by unfold Bd at hbd; omega) (by unfold Bd at hbd; omega)); omega
  have hV : pivot a P.Y s0 nn < 2 ^ 31 := pv31 hok a s0 nn
  sym => kstep 1; kstep 1; tactic =>
  rename_i vc sc
  have hvc : vc = BitVec.ofNat 32 (pivot a P.Y s0 nn) - BitVec.ofNat 32 P.Y[x[b]!]! := by
    simp (config := { zetaDelta := true }) only [h10, hcx, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value vc; subst hvc
  have e10 : BitVec.ofNat 32 s.regs.r10.toNat = BitVec.ofNat 32 (pivot a P.Y s0 nn) := by
    rw [← h10, UInt64.toNat, BitVec.ofNat_toNat]
  have ecx : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 P.Y[x[b]!]! := by
    rw [← hcx, UInt64.toNat, BitVec.ofNat_toNat]
  sym => kstep 1; tactic =>
  simp only [e10, ecx]
  rw [Track4.cond_l32, Track4.Search.Othernode.toInt32_ofNat hV, Track4.Search.Othernode.toInt32_ofNat hK]
  have hbd' := hbd
  unfold Bd at hbd'
  by_cases hlt : pivot a P.Y s0 nn < P.Y[x[b]!]!
  · simp only [Int.ofNat_lt, hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inr (Or.inl ⟨rfl, nn, ps_of hps rfl rfl rfl rfl rfl rfl rfl rfl, ?_, hbd, by omega,
      hg, fun _ => hlt, h8, h8, hbx, hdi, hax, h11, h10⟩))
    exact hT.trans (contL_gt _ _ _ _ _ _ _ _ _ _ hlt)
  · simp only [Int.ofNat_lt, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    have hz : (BitVec.ofNat 32 (pivot a P.Y s0 nn) = BitVec.ofNat 32 P.Y[x[b]!]!) ↔
        pivot a P.Y s0 nn = P.Y[x[b]!]! :=
      ⟨fun h => by
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega, fun h => h ▸ rfl⟩
    have hzc : (BitVec.ofNat 32 (pivot a P.Y s0 nn) - BitVec.ofNat 32 P.Y[x[b]!]! == BitVec.zero 32) =
        decide (pivot a P.Y s0 nn = P.Y[x[b]!]!) := by
      rw [Track4.cond_z32]; simp only [hz]
    simp only [hzc]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases heq : pivot a P.Y s0 nn = P.Y[x[b]!]!
    · simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨Fa, hla⟩ := x_load hmem (j := aa) (by omega)
      have hva : x[aa]! < 2 ^ 31 := by
        have := hvb.2 aa (by omega) (by omega); omega
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hla (by
          simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
            BitVec.ofInt_toInt, ofNat64_toNat, h11, address_size, Int64.reduceToInt]
          simp)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      simp only [arrInt, ld32]
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hla (by
          simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
            BitVec.ofInt_toInt, ofNat64_toNat, h11, address_size, Int64.reduceToInt]
          simp)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
        h11, sv32 _ hv0]
      have hm1 := x_store hmem (j := aa) (by omega) (by omega) x[b]!
      obtain ⟨Fb, hlb⟩ := x_load hm1 (j := b) (by omega)
      sym =>
      kstep 1
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hlb (by
          simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
            BitVec.ofInt_toInt, ofNat64_toNat, h8, address_size, Int64.reduceToInt]
          simp)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      rename_i v11 st11
      have hv11 : v11 = P.p + BitVec.ofNat 64 (4 * (aa + 1)) := by
        simp (config := { zetaDelta := true }) only [h11, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [BitVec.add_comm]; exact m4_of P.p aa
      clear_value v11; subst hv11
      simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
        h8, sv32 _ hva, add_ofInt0]
      have hm2 := x_store hm1 (j := b) (by simp; omega) (by omega) x[aa]!
      have hxa : (x.set! aa x[b]!)[b]! = x[b]! := by
        by_cases hab : aa = b
        · subst hab; simp [Array.set!, Array.setIfInBounds, show aa < x.size by omega]
        · rw [Array.getElem!_set!_ne]; omega
      rw [← swap_set x aa b (by omega) (by omega)] at hm2
      have hT' := hT.trans (contL_eq _ _ _ _ _ _ _ _ _ _ hbc heq.symm)
      have hvb' := vb_swap hvb (i := aa) (j := b) (by omega) (by omega) (by omega) (by omega) hseg
      refine eventually_weaken _ _ _ _ ?_ (adv P hok a s0 nn rest hseg g f' (x.swapIfInBounds aa b) (aa + 1) b c d _
        ⟨A, L, l1, l2, ⟨vs, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hm2⟩, hcm, hvb'⟩
        hT' (by unfold Bd; omega) (by omega) hg h8 hbx hdi hax rfl h10)
      rintro st (⟨hpc, hh⟩ | ⟨hpc, hh⟩)
      · exact Or.inl ⟨hpc, g, f', _, aa + 1, b + 1, c, d, by omega, hh⟩
      · exact Or.inr (Or.inr ⟨hpc, hh⟩)
    · simp only [heq, decide_false, Bool.not_false, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (adv P hok a s0 nn rest hseg g f' x aa b c d _
        (ps_of hps rfl rfl rfl rfl rfl rfl rfl rfl)
        (hT.trans (contL_lt _ _ _ _ _ _ _ _ _ _ hbc (by omega))) (by unfold Bd; omega) (by omega) hg
        h8 hbx hdi hax h11 h10)
      rintro st (⟨hpc, hh⟩ | ⟨hpc, hh⟩)
      · exact Or.inl ⟨hpc, g, f', x, aa, b + 1, c, d, by omega, hh⟩
      · exact Or.inr (Or.inr ⟨hpc, hh⟩)

set_option maxHeartbeats 2000000 in
/-- idx 357: the right scan stopped below the pivot: swap `b`, `c - 1`, start the next pass. -/
theorem rs_lt (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g f : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (hps : PS P s0 nn rest x s) (hT : PT P a s0 nn = contR P.Y (PV P a s0 nn) nn g x aa b c d f)
    (hbd : Bd s0 nn aa b c d) (hbc : b < c) (hg : c - b < g)
    (hkb : PV P a s0 nn < P.Y[x[b]!]!) (hkc : P.Y[x[c - 1]!]! < PV P a s0 nn)
    (h8 : s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * b))
    (hbx : s.regs.rbx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4)
    (hdi : s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * (c - 1)))
    (hax : s.regs.rax.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d))
    (h11 : s.regs.r11.toBitVec = P.p + BitVec.ofNat 64 (4 * aa))
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn))
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 x[c - 1]!) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      (st.pc = sortindirectProg.toExecutable.addrOf 50 ∧
        PHead P a s0 nn rest (g - 1) nn (x.swapIfInBounds b (c - 1)) aa (b + 1) (c - 1) d st.data) ∨
      (st.pc = sortindirectProg.toExecutable.addrOf 66 ∧ PExit P a s0 nn rest st.data))
      ⟨s, sortindirectProg.toExecutable.addrOf 357⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, hcm, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hp4 := hok.2.2.2.2.2.1
  have hpN := hok.2.2.2.2.2.2.1
  have hxs := hvb.1
  unfold Bd at hbd
  have hbc1 : b ≠ c - 1 := fun e => by rw [e] at hkb; omega
  sym => kstep 1; tactic =>
  rename_i v0 st0
  have hv0 : v0 = s.regs.r8.toBitVec - s.regs.rdi.toBitVec := by
    simp (config := { zetaDelta := true })
  clear_value v0; subst hv0
  sym => kstep 1; tactic =>
  rw [cond_a64, h8, hdi, tn_add _ _ (by omega), tn_add _ _ (by omega)]
  have hn : ¬ (P.p.toNat + 4 * (c - 1) < P.p.toNat + 4 * b) := by omega
  simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Fb, hlb⟩ := x_load hmem (j := b) (by omega)
  have hvb0 : x[b]! < 2 ^ 31 := by have := hvb.2 b (by omega) (by omega); have := hok.2.2.2.1; omega
  have hvc0 : x[c - 1]! < 2 ^ 31 := by have := hvb.2 (c - 1) (by omega) (by omega); have := hok.2.2.2.1; omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hlb (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h8, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  rename_i w sw
  have hw : w + 4 = P.p + BitVec.ofNat 64 (4 * (c - 1)) := by
    simp (config := { zetaDelta := true }) only [hdi, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.sub_add_cancel _ _
  clear_value w sw
  obtain ⟨Fb2, hlb2⟩ := x_load hmem (j := b) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hlb2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, h8, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have esi : (BitVec.ofNat 32 s.regs.rsi.toNat).toInt = (x[c - 1]! : Int) := by
    rw [UInt64.toNat, hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Track4.Search.Othernode.toInt32_ofNat hvc0]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    h8, esi, add_ofInt0]
  have hm1 := x_store hmem (j := b) (by omega) (by omega) x[c - 1]!
  obtain ⟨Fc, hlc⟩ := x_load hm1 (j := c - 1) (by omega)
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hlc (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, BitVec.ofNat_toNat, address_size, Int64.reduceToInt, add_ofInt0]
      rw [← hw]; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v8 s8
  have hv8 : v8 = P.p + BitVec.ofNat 64 (4 * (b + 1)) := by
    simp (config := { zetaDelta := true }) only [h8, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]; exact m4_of P.p b
  clear_value v8; subst hv8
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    sv32 _ hvb0, add_ofInt0, BitVec.ofNat_toNat]
  rw [show w + BitVec.ofInt 64 4 = cellAddr 4 P.p (c - 1) from hw]
  have hm2 := x_store hm1 (j := c - 1) (by simp; omega) (by omega) x[b]!
  rw [← swap_set x b (c - 1) (by omega) (by omega)] at hm2
  sym => kstep 1; kstep 1; kstep 1; tactic =>
  simp only [sv32' _ hvb0]
  rename_i vbx sbx vcm scm
  have hvbx : vbx = P.p + BitVec.ofNat 64 (4 * (b + 1)) + 4 := by
    simp (config := { zetaDelta := true }) only [hbx, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]; exact congrArg (· + 4) (m4_of P.p b)
  have hvcm : vcm = s.regs.rbx.toBitVec - w := by
    simp (config := { zetaDelta := true })
  clear_value vbx vcm; subst hvbx hvcm
  sym => kstep 1; tactic =>
  have hwn := tn_m4 _ _ _ hw (by omega) (by omega)
  have hbn : s.regs.rbx.toBitVec.toNat = P.p.toNat + 4 * (b + 1) := by
    rw [hbx, m4_of, tn_add _ _ (by omega)]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [cond_a64, hbn]
  have hT' := hT.trans (contR_lt _ _ _ _ _ _ _ _ _ _ hbc hkc)
  have hvb' := vb_swap hvb (i := b) (j := c - 1) (by omega) (by omega) (by omega) (by omega) hseg
  by_cases hex : w.toNat < P.p.toNat + 4 * (b + 1)
  · simp only [hex, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inr ⟨rfl, _, aa, b + 1, c - 1, d,
      hT'.trans (iterF_stop _ _ _ _ _ _ _ _ _ (by omega)), by omega, by unfold Bd; omega,
      ⟨A, L, l1, l2, ⟨vs, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hm2⟩, hcm, hvb'⟩,
      by show s.regs.rbx.toBitVec = _; rw [hbx, m4_of], hw, hax, h11⟩)
  · simp only [hex, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    obtain ⟨g', hg'⟩ : ∃ g', g - 1 = g' + 1 := ⟨g - 2, by omega⟩
    rw [hg']
    exact eventually_weaken _ _ _ _ (fun st h => Or.inl h) (df8 P hok a s0 nn rest hseg (g' + 1) nn _ aa
      (b + 1) (c - 1) d _ ⟨A, L, l1, l2, ⟨vs, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hm2⟩, hcm, hvb'⟩
      (hT'.trans (by rw [hg', passes_unfold])) (by unfold Bd; omega) (by omega) (by omega) (by omega)
      rfl rfl (by show w + 4 = _; exact hw) hax h11 h10)

set_option maxHeartbeats 2000000 in
/-- idx 344: the right key equals the pivot: swap `c - 1`, `d - 1`, back to the right head. -/
theorem rs_eq (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g f : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (hps : PS P s0 nn rest x s)
    (hT : PT P a s0 nn = contR P.Y (PV P a s0 nn) nn g x aa b c d (f + 1))
    (hbd : Bd s0 nn aa b c d) (hbc : b < c) (hf : c - b ≤ f + 1) (hg : c - b < g)
    (hkb : PV P a s0 nn < P.Y[x[b]!]!) (hkc : P.Y[x[c - 1]!]! = PV P a s0 nn)
    (h8 : s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * b))
    (hdx : s.regs.rdx.toBitVec = P.p + BitVec.ofNat 64 (4 * b))
    (hbx : s.regs.rbx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4)
    (hdi : s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * (c - 1)))
    (hax : s.regs.rax.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d))
    (h11 : s.regs.r11.toBitVec = P.p + BitVec.ofNat 64 (4 * aa))
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn))
    (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 x[c - 1]!) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      st.pc = sortindirectProg.toExecutable.addrOf 350 ∧
        PRight P a s0 nn rest g f (x.swapIfInBounds (c - 1) (d - 1)) aa b (c - 1) (d - 1) st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 344⟩ := by
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, hcm, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hp4 := hok.2.2.2.2.2.1
  have hpN := hok.2.2.2.2.2.2.1
  have hxs := hvb.1
  unfold Bd at hbd
  have hax' := m4_inv _ _ _ hax (by omega)
  obtain ⟨Fd, hld⟩ := x_load hmem (j := d - 1) (by omega)
  have hvd0 : x[d - 1]! < 2 ^ 31 := by have := hvb.2 (d - 1) (by omega) (by omega); have := hok.2.2.2.1; omega
  have hvc0 : x[c - 1]! < 2 ^ 31 := by have := hvb.2 (c - 1) (by omega) (by omega); have := hok.2.2.2.1; omega
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hld (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, hax', address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, ld32]
  rename_i w sw
  have hw : w + 4 = P.p + BitVec.ofNat 64 (4 * (d - 1)) := by
    simp (config := { zetaDelta := true }) only [hax', ofNat_toNat_shr0, BitVec.setWidth_eq]
    exact BitVec.sub_add_cancel _ _
  clear_value w sw
  obtain ⟨Fc, hlc⟩ := x_load hmem (j := c - 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hlc (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, hdi, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    hdi, sv32 _ hvd0, sv32' _ hvd0, add_ofInt0, BitVec.ofNat_toNat]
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
  kstep 1
  kstep 0
  tactic =>
  rename_i w2 sw2
  have hw2 : w2 + 4 = P.p + BitVec.ofNat 64 (4 * (c - 1)) := by
    simp (config := { zetaDelta := true }) only [hdi, ofNat_toNat_shr0, BitVec.setWidth_eq, BitVec.ofNat_toNat]
    exact BitVec.sub_add_cancel _ _
  clear_value w2 sw2
  have ecx : (BitVec.ofNat 32 s.regs.rcx.toNat).toInt = (x[c - 1]! : Int) := by
    rw [UInt64.toNat, hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Track4.Search.Othernode.toInt32_ofNat hvc0]
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    ecx, add_ofInt0, BitVec.ofNat_toNat]
  rw [show w + BitVec.ofInt 64 4 = cellAddr 4 P.p (d - 1) from hw]
  have hxc : (x.set! (c - 1) x[d - 1]!)[d - 1]! = x[d - 1]! := by
    by_cases hcd : c - 1 = d - 1
    · rw [hcd]; simp [Array.set!, Array.setIfInBounds, show d - 1 < x.size by omega]
    · rw [Array.getElem!_set!_ne]; omega
  have hm2 := x_store hm1 (j := d - 1) (by simp; omega) (by omega) x[c - 1]!
  rw [← swap_set x (c - 1) (d - 1) (by omega) (by omega)] at hm2
  have hvb' := vb_swap hvb (i := c - 1) (j := d - 1) (by omega) (by omega) (by omega) (by omega) hseg
  have hbc1 : b ≠ c - 1 := fun e => by rw [e] at hkb; omega
  have hxb : (x.swapIfInBounds (c - 1) (d - 1))[b]! = x[b]! := swap_get_ne _ (by omega) (by omega)
  refine .done _ ⟨rfl, ⟨A, L, l1, l2, ⟨vs, hsav, by rw [hrsp, hr], hdf, hr12, by rw [hr]; exact hm2⟩, hcm,
    hvb'⟩, hT.trans (contR_eq _ _ _ _ _ _ _ _ _ _ hbc hkc), by unfold Bd; omega, by omega, by omega,
    fun _ => by rw [hxb]; exact hkb, h8, hdx, hbx, hw2, by show w + 4 = _; rw [hw],
    h11, h10⟩

set_option maxHeartbeats 2000000 in
/-- `L407db9` (idx 350): one step of the right scan. -/
theorem right_step (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g f : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (h : PRight P a s0 nn rest g f x aa b c d s) :
    Eventually (step1 sortindirectProg.toExecutable) (fun st =>
      (st.pc = sortindirectProg.toExecutable.addrOf 350 ∧ ∃ g' f' x' aa' b' c' d', c' - b' < c - b ∧
        PRight P a s0 nn rest g' f' x' aa' b' c' d' st.data) ∨
      (st.pc = sortindirectProg.toExecutable.addrOf 50 ∧ ∃ g' f' x' aa' b' c' d', c' - b' + 1 < c - b ∧
        PHead P a s0 nn rest g' f' x' aa' b' c' d' st.data) ∨
      (st.pc = sortindirectProg.toExecutable.addrOf 66 ∧ PExit P a s0 nn rest st.data))
      ⟨s, sortindirectProg.toExecutable.addrOf 350⟩ := by
  obtain ⟨hps, hT, hbd, hf, hg, hkb, h8, hdx, hbx, hdi, hax, h11, h10⟩ := h
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hr12, hmem⟩, hcm, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hp4 := hok.2.2.2.2.2.1
  have hpN := hok.2.2.2.2.2.2.1
  have hxs := hvb.1
  have hbd' := hbd
  unfold Bd at hbd'
  sym => kstep 0; kstep 1; tactic =>
  rename_i v0 st0
  have hv0 : v0 = s.regs.r8.toBitVec - s.regs.rdi.toBitVec := by
    simp (config := { zetaDelta := true })
  clear_value v0; subst hv0
  sym => kstep 1; tactic =>
  have hdn := tn_m4 _ _ _ hdi (by omega) (by omega)
  rw [cond_a64, h8, tn_add _ _ (by omega)]
  by_cases hcb : c ≤ b
  · have hx : s.regs.rdi.toBitVec.toNat < P.p.toNat + 4 * b := by omega
    simp only [hx, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr (Or.inr ⟨rfl, x, aa, b, c, d,
      hT.trans (contR_stop _ _ _ _ _ _ _ _ _ _ hcb), hcb, hbd, ps_of hps rfl rfl rfl rfl rfl rfl rfl rfl,
      hdx, hdi, hax, h11⟩))
  have hx : ¬ s.regs.rdi.toBitVec.toNat < P.p.toNat + 4 * b := by omega
  simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hdi' := m4_inv _ _ _ hdi (by omega)
  obtain ⟨Fc, hlc⟩ := x_load hmem (j := c - 1) (by omega)
  have hvc : x[c - 1]! < P.Y.size := hvb.2 (c - 1) (by omega) (by omega)
  have hvc0 : x[c - 1]! < 2 ^ 31 := by have := hok.2.2.2.1; omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hlc (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, hdi', address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [arrInt, sext32 _ hvc0]
  obtain ⟨Fy, hy⟩ := y_load hmem (j := x[c - 1]!) hvc
  have hK : P.Y[x[c - 1]!]! < 2 ^ 31 := y31 hok _
  have hV : pivot a P.Y s0 nn < 2 ^ 31 := pv31 hok a s0 nn
  simp only [arrInt] at hy
  generalize hK0 : P.Y[x[c - 1]!]! = k0 at hK hy ⊢
  have e10 : BitVec.ofNat 32 s.regs.r10.toNat = BitVec.ofNat 32 (pivot a P.Y s0 nn) := by
    rw [← h10, UInt64.toNat, BitVec.ofNat_toNat]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hy (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.ofInt_toInt, ofNat64_toNat, hr12, address_size]
      rw [show Int64.toInt 0 = 0 from rfl]
      exact addrY _ _ (by omega))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hv : v = BitVec.ofNat 32 k0 - BitVec.ofNat 32 (pivot a P.Y s0 nn) := by
    simp (config := { zetaDelta := true }) only [ld32, e10, BitVec.setWidth_eq]
  have hge : ((st.sf == st.of)) = decide (pivot a P.Y s0 nn ≤ k0) := by
    simp (config := { zetaDelta := true }) only [ld32, e10, hv, BitVec.setWidth_eq]
    rw [Track4.cond_ge32]
    simp only [Track4.Search.Othernode.toInt32_ofNat hK, Track4.Search.Othernode.toInt32_ofNat hV]
    simp
  have hz : st.zf = decide (k0 = pivot a P.Y s0 nn) := by
    simp (config := { zetaDelta := true }) only [ld32, e10, hv, BitVec.setWidth_eq]
    rw [Track4.cond_z32]
    have hz' : (BitVec.ofNat 32 k0 = BitVec.ofNat 32 (pivot a P.Y s0 nn)) ↔ k0 = pivot a P.Y s0 nn :=
      ⟨fun h => by
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega, fun h => h ▸ rfl⟩
    simp only [hz']
  clear_value st v
  subst hv
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  sym => kstep 1; tactic =>
  simp only [hge]
  by_cases hge' : pivot a P.Y s0 nn ≤ k0
  · simp only [hge', decide_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    simp only [hz]
    by_cases heq : k0 = pivot a P.Y s0 nn
    · simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (rs_eq P hok a s0 nn rest hseg g f' x aa b c d _
        (ps_of hps rfl rfl rfl rfl rfl rfl rfl rfl) hT hbd (by omega) hf hg (hkb (by omega))
        (hK0.trans heq) h8 hdx hbx hdi' hax h11 h10
        (by show BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 x[c - 1]!).toNat).toNat = _
            simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
      rintro st ⟨hpc, hh⟩
      exact Or.inl ⟨hpc, g, f', _, aa, b, c - 1, d - 1, by omega, hh⟩
    · simp only [heq, decide_false, Bool.not_false, ↓reduceIte]
      sym => kstep 0; kstep 1; kstep 0; tactic =>
      rename_i w2 sw2
      have hw2 : w2 + 4 = P.p + BitVec.ofNat 64 (4 * (c - 1)) := by
        simp (config := { zetaDelta := true }) only [hdi', ofNat_toNat_shr0, BitVec.setWidth_eq,
          BitVec.ofNat_toNat]
        exact BitVec.sub_add_cancel _ _
      clear_value w2 sw2
      have hgt : pivot a P.Y s0 nn < P.Y[x[c - 1]!]! := by rw [hK0]; omega
      exact .done _ (Or.inl ⟨rfl, g, f', x, aa, b, c - 1, d, by omega,
        ps_of hps rfl rfl rfl rfl rfl rfl rfl rfl,
        hT.trans (contR_gt _ _ _ _ _ _ _ _ _ _ (by omega) hgt), by unfold Bd; omega, by omega, by omega,
        fun h => hkb (by omega), h8, hdx, hbx, hw2, hax, h11, h10⟩)
  · simp only [hge', decide_false, Bool.false_eq_true, ↓reduceIte]
    have hbc1 : b ≠ c - 1 := by
      intro e; have := hkb (by omega); rw [e, hK0] at this; omega
    sym => kstep 0; tactic =>
    refine eventually_weaken _ _ _ _ ?_ (rs_lt P hok a s0 nn rest hseg g (f' + 1) x aa b c d _
      (ps_of hps rfl rfl rfl rfl rfl rfl rfl rfl) hT hbd (by omega) hg (hkb (by omega))
      (by show P.Y[x[c - 1]!]! < pivot a P.Y s0 nn; rw [hK0]; omega) h8 hbx hdi' hax h11 h10 rfl)
    rintro st (⟨hpc, hh⟩ | ⟨hpc, hh⟩)
    · exact Or.inr (Or.inl ⟨hpc, _, _, _, aa, b + 1, c - 1, d, by omega, hh⟩)
    · exact Or.inr (Or.inr ⟨hpc, hh⟩)

/-- The partition loop, from either scan head, to its exit. -/
theorem scan_loop (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) : ∀ n g f x aa b c d s,
      (2 * (c - b) + 1 ≤ n → PHead P a s0 nn rest g f x aa b c d s →
        Eventually (step1 sortindirectProg.toExecutable) (fun st =>
          st.pc = sortindirectProg.toExecutable.addrOf 66 ∧ PExit P a s0 nn rest st.data)
          ⟨s, sortindirectProg.toExecutable.addrOf 50⟩) ∧
      (2 * (c - b) ≤ n → PRight P a s0 nn rest g f x aa b c d s →
        Eventually (step1 sortindirectProg.toExecutable) (fun st =>
          st.pc = sortindirectProg.toExecutable.addrOf 66 ∧ PExit P a s0 nn rest st.data)
          ⟨s, sortindirectProg.toExecutable.addrOf 350⟩) := by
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

end Track4.Sp.Fn.Sortindirect.Part
