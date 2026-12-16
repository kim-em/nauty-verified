import Track4.Sp.Fn.T3Cheapautom2.Head
import Track4.Sp.Fn.T3Cheapautom2.Cell

/-!
# `t3s_cheapautom2`: the loop (12..55)

`loop2`: at a cell start `i < n` with `r8d = K`, `r9d = J` (`K ≤ i`, `J ≤ K`), `r10 = n − 8` and
`xmm0 = splatL level`, from both `.Lc2_sing` (31) and `.Lc2_v` (12) the routine returns
`cheapRes (cheapautom.go ptn level f i (K + (n − i)) (K − J))` (`f ≥ n − i`). By strong
induction on `n − i`; at each `d` the `.Lc2_sing` part comes first, since `.Lc2_v` may fall to
`.Lc2_sing` at the same `i`. A skipped block is eight singletons (`go_skip`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track3.SpCheapautom2
open Track3.SpCheapautom (Hk r32 be32 b32 b64 r32_add1 res_false go_sing go_cell go_end)
open Track4 (CellsAt cellAddr)
open Track4.Sp Track4.Sp.Fn Track4.Sp.Fn.Cheap
open Hex.GraphIso.Nauty (cellEnd)

/-- `m` singletons in a row. -/
theorem go_skip {ptn : Array Nat} {level n : Nat} (hsz : ptn.size = n) (K J : Nat) :
    ∀ (m f i : Nat), i + m ≤ n → (∀ k < m, ptn[i + k]! ≤ level) →
    Hex.GraphIso.Nauty.cheapautom.go ptn level (f + m) i (K + (n - i)) (K - J) =
      Hex.GraphIso.Nauty.cheapautom.go ptn level f (i + m) (K + (n - (i + m))) (K - J)
  | 0, f, i, _, _ => rfl
  | m + 1, f, i, h, hle => by
    rw [show f + (m + 1) = (f + m) + 1 by omega,
      go_sing hsz (f + m) i K J (by omega) (by simpa using hle 0 (by omega)),
      go_skip hsz K J m f (i + 1) (by omega) (fun k hk => by
        rw [show i + 1 + k = i + (k + 1) by omega]; exact hle (k + 1) (by omega)),
      show i + 1 + m = i + (m + 1) by omega]

variable [WellFormedLayout ca2Prog]
variable {t : MachineData} {ra : Int64}

section
variable {ptn : Array Nat} {level n : Nat} {p : BitVec 64} {R0 : Mem 64 → Prop}
  (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (CellsAt 4 p (arrInt ptn) n ⋆ R0)))
  (hsz : ptn.size = n) (hsm : ∀ x < n, ptn[x]! < 2^31) (hlast : ptn[n - 1]! ≤ level)
  (hn : n < 2^30) (hlev : level < 2^31)
include hmem hsz hsm hlast hn hlev

/-- The loop's invariant at a cell start. -/
structure LInv (p : BitVec 64) (level n i K J : Nat) (s : MachineData) : Prop where
  rdi : s.regs.rdi.toBitVec = p
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 i
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 K
  r9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 J
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 n - 8#64
  zmm0 : s.zmms.zmm0.setWidth 128 = splatL level

omit hmem hsz hsm hlast hn hlev in
theorem LInv.keep {p : BitVec 64} {level n i K J : Nat} {s s' : MachineData}
    (h : LInv p level n i K J s) (hk : Keep s s') : LInv p level n i K J s' :=
  ⟨by rw [hk.rdi]; exact h.rdi, by rw [hk.rsi]; exact h.rsi, by rw [hk.rcx]; exact h.rcx,
    by rw [hk.rax]; exact h.rax, by rw [hk.r8]; exact h.r8, by rw [hk.r9]; exact h.r9,
    by rw [hk.r10]; exact h.r10, by rw [hk.zmm0]; exact h.zmm0⟩

set_option maxHeartbeats 4000000 in
theorem loop2 : ∀ (d i K J : Nat) (s : MachineData), n - i = d → i < n → K ≤ i → J ≤ K →
    Frame t s → LInv p level n i K J s → ∀ f, n - i ≤ f →
    Eventually (step1 ca2Prog.toExecutable)
      (CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R0) ra
        (cheapRes (Hex.GraphIso.Nauty.cheapautom.go ptn level f i (K + (n - i)) (K - J))))
      ⟨s, ca2Prog.toExecutable.addrOf 31⟩ ∧
    Eventually (step1 ca2Prog.toExecutable)
      (CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R0) ra
        (cheapRes (Hex.GraphIso.Nauty.cheapautom.go ptn level f i (K + (n - i)) (K - J))))
      ⟨s, ca2Prog.toExecutable.addrOf 12⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro i K J s hd hi hKi hJK hf hI f hfu
  have hS : ∀ (s : MachineData), Frame t s → LInv p level n i K J s →
      Eventually (step1 ca2Prog.toExecutable)
        (CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R0) ra
          (cheapRes (Hex.GraphIso.Nauty.cheapautom.go ptn level f i (K + (n - i)) (K - J))))
        ⟨s, ca2Prog.toExecutable.addrOf 31⟩ := by
    intro s hf hI
    obtain ⟨hrdi, hrsi, hrcx, hrax, hr8, hr9, hr10, hz0⟩ := hI
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨F, hF⟩ := Track4.Sp.CellsAt.load₃ hmem hi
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
      refine in_spec hmem hsm hn hlev i e K J (s.regs.rcx, s.regs.r10, s.zmms.zmm0) _ (by omega)
        hsp.2.1 hsp.2.2.1
        (fun x h1 h2 => hsp.2.2.2 x (by omega) h2) (by omega) hJK
        (fun h1 h2 => hb (by omega) (by omega)) ⟨fun s' hf' hrdi' hrsi' hrcx' hrax' hr8' hr9' => ?_⟩
        (e - i) i _ rfl (Nat.le_refl _) (by omega) ?_ (by simpa using hrdi) (by simpa using hrsi) rfl
        (by simpa using hrax) (by simp) (by simpa using hr9)
      · simp only [Prod.mk.injEq] at hrcx'
        obtain ⟨hc1, hc2, hc3⟩ := hrcx'
        have hrcx'' : s'.regs.rcx.toBitVec = BitVec.ofNat 64 n := by rw [hc1]; exact hrcx
        have hr10' : s'.regs.r10.toBitVec = BitVec.ofNat 64 n - 8#64 := by rw [hc2]; exact hr10
        have hz0' : s'.zmms.zmm0.setWidth 128 = splatL level := by rw [hc3]; exact hz0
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
          refine (ih (n - (e + 1)) (by omega) (e + 1) (K + (e - i)) (J + (e - i - 1)) _ rfl hmore
            (by omega) (by omega) ?_ ?_ f (by omega)).2
          · simp [Frame, SavedRegs, hrsp', hdf', hdmem', hsaved']
          · exact ⟨by simpa using hrdi', by simpa using hrsi', by simpa using hrcx'',
              by simp, by simpa using hr8', by simpa using hr9', hr10', hz0'⟩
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
        refine (ih (n - (i + 1)) (by omega) (i + 1) K J _ rfl hmore (by omega) hJK ?_ ?_
          f (by omega)).1
        · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
        · exact ⟨by simpa using hrdi, by simpa using hrsi, by simpa using hrcx, by simp,
            by simpa using hr8, by simpa using hr9, hr10, hz0⟩
      · simp only [hmore, decide_false, Bool.false_eq_true, ↓reduceIte]
        sym => kstep 1; tactic =>
        have he : i + 1 = n := by omega
        rw [he, go_end hsz f _ _ hJK]
        refine fin_spec hmem _ _ (by omega) (by omega) _ ?_ (by simpa using hr8)
          (by simpa using hr9)
        simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
  refine ⟨hS s hf hI, ?_⟩
  refine head_spec i n (by omega) hn s hf hI.rax hI.r10 _
    ⟨fun s' hf' hk _ => hS s' hf' (hI.keep hk)⟩ ⟨fun s' hf' hk hi8 => ?_⟩
  have hI' := hI.keep hk
  refine blk_spec hmem hsm hn hlev i hi8 s' hf' hI'.rdi hI'.rax hI'.zmm0 _
    ⟨fun s'' hf'' hk' => hS s'' hf'' (hI'.keep hk')⟩ ⟨fun s'' hf'' hk' hle => ?_⟩
  have hI'' := hI'.keep hk'
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 8 := ⟨f - 8, by omega⟩
  rw [go_skip hsz K J 8 f i hi8 hle]
  refine skip_spec i n hi8 hn s'' hf'' hI''.rax hI''.rcx _
    ⟨fun s3 hf3 hrax3 hr83 hr93 hn8 => ?_⟩
    ⟨fun s3 hf3 hrax3 hc3 hs3 hd3 h83 h93 h103 hz3 hlt => ?_⟩
  · rw [← hn8, go_end hsz f _ _ hJK]
    exact fin_spec hmem _ _ (by omega) (by omega) _ hf3 (by rw [hr83]; exact hI''.r8)
      (by rw [hr93]; exact hI''.r9)
  · exact (ih (n - (i + 8)) (by omega) (i + 8) K J s3 rfl hlt (by omega) hJK hf3
      ⟨by rw [hd3]; exact hI''.rdi, by rw [hs3]; exact hI''.rsi, by rw [hc3]; exact hI''.rcx,
        hrax3, by rw [h83]; exact hI''.r8, by rw [h93]; exact hI''.r9, by rw [h103]; exact hI''.r10,
        by rw [hz3]; exact hI''.zmm0⟩ f (by omega)).2

end
end Track3.SpCheapautom2
