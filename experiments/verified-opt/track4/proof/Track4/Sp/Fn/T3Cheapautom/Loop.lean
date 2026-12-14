import Track4.Sp.Fn.T3Cheapautom.Cell

/-!
# `t3s_cheapautom`: the singleton loop `.Lc_sing` (8..14, 15..16, 29..32) (any layout)

`loop_spec`: at `.Lc_sing` with `rax = i < n`, `r8d = K`, `r9d = J` (`K ≤ i`, `J ≤ K`), the
routine returns `cheapRes (cheapautom.go ptn level f i (K + (n − i)) (K − J))` (`f ≥ n − i`).
A singleton steps to `i + 1` (`go_sing`); a nontrivial cell runs `in_spec` and continues at its
end plus one (`go_cell`), or returns false early (`res_false`); `i = n` is `fin_spec` (`go_end`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track3.SpCheapautom
open Track4 (CellsAt cellAddr)
open Track4.Sp Track4.Sp.Fn Track4.Sp.Fn.Cheap
open Hex.GraphIso.Nauty (cellEnd)

variable [WellFormedLayout caProg]
variable {t : MachineData} {ra : Int64}

section
variable {ptn : Array Nat} {level n : Nat} {p : BitVec 64} {R0 : Mem 64 → Prop}
  (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (CellsAt 4 p (arrInt ptn) n ⋆ R0)))
  (hsz : ptn.size = n) (hsm : ∀ x < n, ptn[x]! < 2^31) (hlast : ptn[n - 1]! ≤ level)
  (hn : n < 2^30) (hlev : level < 2^31)
include hmem hsz hsm hlast hn hlev

/-- `.Lc_sing` (8), with `rax = i`, `r8d = K`, `r9d = J`: the routine returns the model's
result from the cell start `i`. -/
theorem loop_spec : ∀ (d i K J : Nat) (s : MachineData), n - i = d → i < n → K ≤ i → J ≤ K →
    Frame t s → s.regs.rdi.toBitVec = p →
    s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
    s.regs.rcx.toBitVec = BitVec.ofNat 64 n →
    s.regs.rax.toBitVec = BitVec.ofNat 64 i →
    s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 K →
    s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 J →
    ∀ f, n - i ≤ f →
    Eventually (step1 caProg.toExecutable)
      (CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R0) ra
        (cheapRes (Hex.GraphIso.Nauty.cheapautom.go ptn level f i (K + (n - i)) (K - J))))
      ⟨s, caProg.toExecutable.addrOf 8⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro i K J s hd hi hKi hJK hf hrdi hrsi hrcx hrax hr8 hr9 f hfu
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨F, hF⟩ := CellsAt.load₃ hmem hi
  have hpi := hsm i hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size]
    rw [hrdi, hrax, addr_4 _ i (by omega), hf.2.2.2]
    exact hF
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hc : (st.sf != st.of) = decide (level < ptn[i]!) := by
    rw [← hst]
    simp only
    rw [cond_l32]
    simp only [ofNat32_toNat, hrsi, ofInt_ofBytes_toBytes 32 4 rfl, arrInt, toInt_ofInt32_nat hpi,
      toInt_ofNat32 hlev, Int.ofNat_lt]
  sym => kstep 1; tactic =>
  simp only [hc]
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  by_cases hgt : level < ptn[i]!
  · simp only [hgt, decide_true, ↓reduceIte]
    have hi1 : i + 1 < n := by
      rcases Nat.lt_or_ge (i + 1) n with h | h
      · exact h
      · have : i = n - 1 := by omega
        subst this; omega
    have hb : 5 ≤ K + (cellEnd ptn level (i + 1) - i) →
        2 ≤ J + (cellEnd ptn level (i + 1) - i - 1) →
        cheapRes (Hex.GraphIso.Nauty.cheapautom.go ptn level (f + 1) i (K + (n - i)) (K - J)) =
          false := fun h1 h2 => res_false hsz hlast f i K J (cellEnd ptn level (i + 1) - 1) hi hJK hgt
      (by have := (NautyVerified.Spec.cellEnd_spec hsz hi1 hlast).1; omega)
      (by have := (NautyVerified.Spec.cellEnd_spec hsz hi1 hlast).1; omega)
      (by have := (NautyVerified.Spec.cellEnd_spec hsz hi1 hlast).1; omega)
      (by have := (NautyVerified.Spec.cellEnd_spec hsz hi1 hlast).1; omega)
    rw [go_cell hsz hlast f i K J hi hJK hgt] at hb ⊢
    have hsp := NautyVerified.Spec.cellEnd_spec hsz hi1 hlast
    generalize cellEnd ptn level (i + 1) = e at hsp hb ⊢
    sym => kstep 1; tactic =>
    rename_i v8 _
    have hv8 : v8 = BitVec.ofNat 32 (K + (i - i) + 1) := by
      simp (config := { zetaDelta := true }) only
      rw [r32_add1 _ _ hr8]; congr 1; omega
    clear_value v8; subst hv8
    sym => kstep 0; tactic =>
    refine in_spec hmem hsm hn hlev i e K J s.regs.rcx _ (by omega) hsp.2.1 hsp.2.2.1
      (fun x h1 h2 => hsp.2.2.2 x (by omega) h2) (by omega) hJK
      (fun h1 h2 => hb (by omega) (by omega)) ⟨fun s' hf' hrdi' hrsi' hrcx' hrax' hr8' hr9' => ?_⟩
      (e - i) i _ rfl (Nat.le_refl _) (by omega) ?_ (by simpa using hrdi) (by simpa using hrsi) rfl
      (by simpa using hrax) (by simp) (by simpa using hr9)
    · have hrcx'' : s'.regs.rcx.toBitVec = BitVec.ofNat 64 n := by rw [hrcx']; exact hrcx
      sym => kstep 1; tactic =>
      rename_i v _
      have hv : v = BitVec.ofNat 64 (e + 1) := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax',
          one_add_ofNat64]
        rw [Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      clear_value v; subst hv
      sym => kstep 1; tactic =>
      rename_i v st
      have hst' : st.cf = decide (e + 1 < n) := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, hrcx'']
        exact b64 _ _ (by omega) (by omega)
      clear_value v st
      sym => kstep 1; tactic =>
      simp only [hst']
      obtain ⟨hrsp', hdf', hsaved', hdmem'⟩ := hf'
      by_cases hmore : e + 1 < n
      · simp only [hmore, decide_true, ↓reduceIte]
        sym => kstep 0; tactic =>
        refine ih (n - (e + 1)) (by omega) (e + 1) (K + (e - i)) (J + (e - i - 1)) _ rfl hmore
          (by omega) (by omega) ?_ (by simpa using hrdi') (by simpa using hrsi')
          (by simpa using hrcx'') (by simp) (by simpa using hr8') (by simpa using hr9') f (by omega)
        simp [Frame, SavedRegs, hrsp', hdf', hdmem', hsaved']
      · simp only [hmore, decide_false, Bool.false_eq_true, ↓reduceIte]
        sym => kstep 0; tactic =>
        have he : e + 1 = n := by omega
        rw [he, go_end hsz f _ _ (by omega)]
        refine fin_spec hmem _ _ (by omega) (by omega) _ ?_ (by simpa using hr8')
          (by simpa using hr9')
        simp [Frame, SavedRegs, hrsp', hdf', hdmem', hsaved']
    · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [go_sing hsz f i K J hi (by omega)]
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 64 (i + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax,
        one_add_ofNat64]
      rw [Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    rename_i v st
    have hst' : st.cf = decide (i + 1 < n) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrcx]
      exact b64 _ _ (by omega) (by omega)
    clear_value v st
    sym => kstep 1; tactic =>
    simp only [hst']
    by_cases hmore : i + 1 < n
    · simp only [hmore, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine ih (n - (i + 1)) (by omega) (i + 1) K J _ rfl hmore (by omega) hJK ?_
        (by simpa using hrdi) (by simpa using hrsi) (by simpa using hrcx) (by simp)
        (by simpa using hr8) (by simpa using hr9) f (by omega)
      simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simp only [hmore, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; tactic =>
      have he : i + 1 = n := by omega
      rw [he, go_end hsz f _ _ hJK]
      refine fin_spec hmem _ _ (by omega) (by omega) _ ?_ (by simpa using hr8)
        (by simpa using hr9)
      simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]

end
end Track3.SpCheapautom
