import Track4.Sp.Fn.Sortints.PartDefs
import Track4.Sp.Fn.Sortindirect.PartScan

/-!
# `sortints`'s partition loop: the left scan head `L4080a8` (idx 46) and the right scan head
`L40849a` (idx 343), to the loop exit `L4080d2` (idx 62). Port of `Sortindirect/PartScan.lean`.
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

theorem copy_swap (x : Array Nat) (i j v : Nat) (hi : i < x.size) (hj : j < x.size)
    (hv : x[j]! = v) : (x.set! j x[i]!).set! i v = x.swapIfInBounds i j := by
  apply Array.ext
  · simp
  · intro k h1 h2
    have hk : k < x.size := by simpa using h2
    rw [← getElem!_pos _ k h1, ← getElem!_pos _ k h2, get_swap x i j k hi hj hk]
    by_cases hki : k = i
    · subst hki
      simp only [Array.set!, Array.setIfInBounds, hj, dite_true, Array.size_set, hk]
      rw [getElem!_pos _ k (by simpa using hk), Array.getElem_set_self]
      simp only [ite_true, hv]
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hki)]
      by_cases hkj : k = j
      · subst hkj; simp [Array.set!, Array.setIfInBounds, hj, hki]
      · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hkj)]; simp [hki, hkj]

theorem ofNat32_inj {u w : Nat} (hu : u < 2 ^ 31) (hw : w < 2 ^ 31)
    (h : BitVec.ofNat 32 u = BitVec.ofNat 32 w) : u = w := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

section Blocks
variable [WellFormedLayout sortintsProg]

set_option maxHeartbeats 2000000 in
/-- `L4080c5` (idx 57): advance the left cursor (`rcx = r10 = xb + 4`); continue the scan or leave
the loop. -/
theorem adv (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g f : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (hps : PS P s0 nn rest x s) (hT : PT P a s0 nn = contL Yid (PV P a s0 nn) nn g f x aa (b + 1) c d)
    (hbd : Bd s0 nn aa (b + 1) c d) (hf : c - (b + 1) ≤ f) (hg : c - b < g)
    (hdi : s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * b))
    (h10 : s.regs.r10.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4)
    (hcx : s.regs.rcx.toBitVec = P.p + BitVec.ofNat 64 (4 * b) + 4)
    (hbp : s.regs.rbp.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * c))
    (hdx : s.regs.rdx.toBitVec + 4 = P.p + BitVec.ofNat 64 (4 * d))
    (h8 : s.regs.r8.toBitVec = P.p + BitVec.ofNat 64 (4 * aa))
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (PV P a s0 nn)) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      (st.pc = sortintsProg.toExecutable.addrOf 46 ∧
        PHead P a s0 nn rest g f x aa (b + 1) c d st.data) ∨
      (st.pc = sortintsProg.toExecutable.addrOf 62 ∧ PExit P a s0 nn rest st.data))
      ⟨s, sortintsProg.toExecutable.addrOf 57⟩ := by
  have hp4 := hok.2.2.2.1
  have hpN := hok.2.2.2.2
  unfold Bd at hbd
  sym => kstep 0; kstep 1; kstep 1; kstep 1; tactic =>
  rename_i vd sd v10 s10 vc sc
  have hvd : vd = P.p + BitVec.ofNat 64 (4 * (b + 1)) := by
    simp (config := { zetaDelta := true }) only [hdi, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]; exact m4_of P.p b
  have hv10 : v10 = P.p + BitVec.ofNat 64 (4 * (b + 1)) + 4 := by
    simp (config := { zetaDelta := true }) only [h10, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]; exact congrArg (· + 4) (m4_of P.p b)
  have hvc : vc = s.regs.rcx.toBitVec - s.regs.rbp.toBitVec := by
    simp (config := { zetaDelta := true })
  clear_value vd v10 vc
  subst hvd hv10 hvc
  sym => kstep 1; tactic =>
  have hcond : (((s.regs.rcx.toBitVec - s.regs.rbp.toBitVec).unsigned !=
      s.regs.rcx.toBitVec.unsigned - s.regs.rbp.toBitVec.unsigned) ||
      (s.regs.rcx.toBitVec - s.regs.rbp.toBitVec == BitVec.zero 64)) = decide (b + 1 < c) := by
    rw [cond_be64]
    have e1 : s.regs.rcx.toBitVec.toNat = P.p.toNat + 4 * (b + 1) := by
      rw [hcx, m4_of, tn_add _ _ (by omega)]
    have e2 := tn_m4 _ _ _ hbp (by omega) (by omega)
    rw [e1]
    by_cases hh : b + 1 < c
    · simp only [hh, decide_true, decide_eq_true_eq]; omega
    · simp only [hh, decide_false, decide_eq_false_iff_not]; omega
  simp only [hcond]
  by_cases hh : b + 1 < c
  · simp only [hh, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, ps_of hps rfl rfl rfl rfl rfl rfl rfl, hT, hbd, hh, hf, by omega,
      rfl, rfl, hbp, hdx, h8, hax⟩)
  · simp only [hh, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inr ⟨rfl, x, aa, b + 1, c, d, ?_, by omega, hbd,
      ps_of hps rfl rfl rfl rfl rfl rfl rfl, by show s.regs.rcx.toBitVec = _; rw [hcx, m4_of],
      hbp, hdx, h8, hax⟩)
    exact hT.trans (by rw [contL_stop _ _ _ _ _ _ _ _ _ _ (by omega), contR_stop _ _ _ _ _ _ _ _ _ _ (by omega)])

set_option maxHeartbeats 2000000 in
/-- `L4080a8` (idx 46): one step of the left scan. -/
theorem head_step (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat))
    (hseg : s0 + nn ≤ P.X.size) (g f : Nat) (x : Array Nat) (aa b c d : Nat) (s : MachineData)
    (h : PHead P a s0 nn rest g f x aa b c d s) :
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      (st.pc = sortintsProg.toExecutable.addrOf 46 ∧ ∃ g' f' x' aa' b' c' d', c' - b' < c - b ∧
        PHead P a s0 nn rest g' f' x' aa' b' c' d' st.data) ∨
      (st.pc = sortintsProg.toExecutable.addrOf 343 ∧ ∃ f',
        PRight P a s0 nn rest g f' x aa b c d st.data) ∨
      (st.pc = sortintsProg.toExecutable.addrOf 62 ∧ PExit P a s0 nn rest st.data))
      ⟨s, sortintsProg.toExecutable.addrOf 46⟩ := by
  obtain ⟨hps, hT, hbd, hbc, hf, hg, hdi, h10, hbp, hdx, h8, hax⟩ := h
  have hps' := hps
  obtain ⟨A, L, l1, l2, ⟨vs, hsav, hrsp, hdf, hmem⟩, hcm, hvb⟩ := hps'
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have hxs := hvb.1
  have hbd' := hbd
  unfold Bd at hbd'
  obtain ⟨F0, hl0⟩ := x_load hmem (j := b) (by omega)
  have hv0 : x[b]! < 2 ^ 31 := hvb.2 b (by omega) (by omega)
  have hV : PV P a s0 nn < 2 ^ 31 := pv31 P a s0 nn
  sym =>
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hl0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofNat64_toNat, hdi, address_size, Int64.reduceToInt]
      simp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vc sc
  have hvc : vc = BitVec.ofNat 32 x[b]! - BitVec.ofNat 32 (PV P a s0 nn) := by
    simp (config := { zetaDelta := true }) only [arrInt, ld32, ofNat32_toNat, hax, ofNat_toNat_shr0,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value vc; subst hvc
  have hzc : (BitVec.ofNat 32 x[b]! - BitVec.ofNat 32 (PV P a s0 nn) == BitVec.zero 32) =
      decide (x[b]! = PV P a s0 nn) := by
    rw [Track4.cond_z32]
    by_cases he : x[b]! = PV P a s0 nn
    · simp [he]
    · simp only [he, decide_false, decide_eq_false_iff_not]
      exact fun h' => he (ofNat32_inj hv0 hV h')
  have hzf : sc.zf = decide (x[b]! = PV P a s0 nn) := by
    simp (config := { zetaDelta := true }) only [arrInt, ld32, ofNat32_toNat, hax]
    exact hzc
  have hsf : (sc.sf == sc.of) = decide (PV P a s0 nn ≤ x[b]!) := by
    simp (config := { zetaDelta := true }) only [arrInt, ld32, ofNat32_toNat, hax]
    rw [Track4.cond_ge32, Track4.Search.Othernode.toInt32_ofNat hv0, Track4.Search.Othernode.toInt32_ofNat hV]
    simp
  have hgt : (!decide (x[b]! = PV P a s0 nn) && decide (PV P a s0 nn ≤ x[b]!)) =
      decide (PV P a s0 nn < x[b]!) := by
    by_cases h1 : PV P a s0 nn < x[b]!
    · simp [h1, show x[b]! ≠ PV P a s0 nn by omega, show PV P a s0 nn ≤ x[b]! by omega]
    · by_cases h2 : x[b]! = PV P a s0 nn
      · simp [h1, h2]
      · simp [h1, h2]; omega
  clear_value sc
  sym => kstep 1; tactic =>
  simp only [hzf, hsf, hgt]
  have hy0 : Yid[x[b]!]! = x[b]! := yid_get hv0
  by_cases hlt : PV P a s0 nn < x[b]!
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inr (Or.inl ⟨rfl, nn, ps_of hps rfl rfl rfl rfl rfl rfl rfl, ?_, hbd, by omega,
      hg, fun _ => by rw [hy0]; exact hlt, hdi, h10, hbp, hdx, h8, hax, hdi⟩))
    exact hT.trans (contL_gt _ _ _ _ _ _ _ _ _ _ (by rw [hy0]; exact hlt))
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    simp only [hzf]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases heq : x[b]! = PV P a s0 nn
    · simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hxb : x[b]! = PV P a s0 nn := heq
      obtain ⟨Fa, hla⟩ := x_load hmem (j := aa) (by omega)
      have hva : x[aa]! < 2 ^ 31 := hvb.2 aa (by omega) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hla (by
          simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
            BitVec.ofInt_toInt, ofNat64_toNat, h8, address_size, Int64.reduceToInt]
          simp)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      simp only [arrInt, ld32]
      sym => kstep 1; tactic =>
      rename_i v8 st8
      have hv8 : v8 = P.p + BitVec.ofNat 64 (4 * (aa + 1)) := by
        simp (config := { zetaDelta := true }) only [h8, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [BitVec.add_comm]; exact m4_of P.p aa
      clear_value v8 st8; subst hv8
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hl0 (by
          simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
            BitVec.ofInt_toInt, ofNat64_toNat, hdi, address_size, Int64.reduceToInt]
          simp)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
        hdi, sv32' _ hva, add_ofInt0, BitVec.ofNat_toNat]
      have hm1 := x_store hmem (j := b) (by omega) (by omega) x[aa]!
      obtain ⟨Fa2, hla2⟩ := x_load hm1 (j := aa) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hla2 (by
          simp (config := { zetaDelta := true }) only [cellAddr, BitVec.setWidth_eq,
            BitVec.ofInt_toInt, ofNat64_toNat, address_size, Int64.reduceToInt, BitVec.ofNat_toNat]
          exact Sortindirect.Part.addrD _ _ _ _ (by omega))
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      have eax : (BitVec.setWidth 32 s.regs.rax.toBitVec).toInt = (PV P a s0 nn : Int) := by
        rw [hax, Track4.Search.Othernode.toInt32_ofNat hV]
      simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
        BitVec.ofNat_toNat, ofNat32_toNat, eax]
      rw [← Sortindirect.Part.addrD P.p (aa + 1) aa (-4) (by omega)]
      have hm2 := x_store hm1 (j := aa) (by simp; omega) (by omega) (PV P a s0 nn)
      have hsw : ((x.set! b x[aa]!).set! aa (PV P a s0 nn)) = x.swapIfInBounds aa b :=
        copy_swap x aa b _ (by omega) (by omega) hxb
      rw [hsw] at hm2
      have hT' := hT.trans (contL_eq _ _ _ _ _ _ _ _ _ _ hbc (by rw [hy0, hxb]))
      have hvb' := vb_swap hvb (i := aa) (j := b) (by omega) (by omega) (by omega) (by omega) hseg
      sym => kstep 0; kstep 1; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (adv P hok a s0 nn rest hseg g f' (x.swapIfInBounds aa b) (aa + 1) b c d _
        ⟨A, L, l1, l2, ⟨vs, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hm2⟩, hcm, hvb'⟩
        hT' (by unfold Bd; omega) (by omega) hg hdi h10 h10 hbp hdx rfl hax)
      rintro st (⟨hpc, hh⟩ | ⟨hpc, hh⟩)
      · exact Or.inl ⟨hpc, g, f', _, aa + 1, b + 1, c, d, by omega, hh⟩
      · exact Or.inr (Or.inr ⟨hpc, hh⟩)
    · simp only [heq, decide_false, Bool.not_false, ↓reduceIte]
      sym => kstep 0; kstep 1; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (adv P hok a s0 nn rest hseg g f' x aa b c d _
        (ps_of hps rfl rfl rfl rfl rfl rfl rfl)
        (hT.trans (contL_lt _ _ _ _ _ _ _ _ _ _ hbc (by rw [hy0]; omega))) (by unfold Bd; omega) (by omega) hg
        hdi h10 h10 hbp hdx h8 hax)
      rintro st (⟨hpc, hh⟩ | ⟨hpc, hh⟩)
      · exact Or.inl ⟨hpc, g, f', x, aa, b + 1, c, d, by omega, hh⟩
      · exact Or.inr (Or.inr ⟨hpc, hh⟩)

end Blocks

end Track4.Sp.Fn.Sortints.Part
