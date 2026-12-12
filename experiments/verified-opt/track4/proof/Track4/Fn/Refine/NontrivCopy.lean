import Track4.Fn.Refine.NontrivPlace
import Track4.Fn.Refine1.PlaceTail

/-!
# The nontrivial pass: the copy back `L408301`

`lab[cell1 .. cell2] = workperm[cell1 .. cell2]`: by 16-byte blocks then up to three cells
(`L408360`), or one cell at a time (`L408690`) when the arrays are close or the cell is short.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

/-- `lab` after the first `k` cells of `[c1, …]` are copied from `workperm`. -/
def cpL (V : BV) (c1 k : Nat) : Nat → Int := fun q => if c1 ≤ q ∧ q < c1 + k then V.wp q else V.lab q

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L408301`: the overlap and length tests. -/
theorem nt_c375 (P : RP) (V : BV) (c1 e : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hc1e : c1 < e) (hen : e < P.n)
    (h90 : BitVec.ofInt 64 (V.fr .s90) = BitVec.ofNat 64 (4 * c1 + 4))
    (h78 : BitVec.ofInt 64 (V.fr .s78) = P.pW)
    (h88 : BitVec.ofInt 64 (V.fr .s88) = cellAddr 4 P.pl c1)
    (h9c : BitVec.ofInt 32 (V.fr .s9c) = BitVec.ofNat 32 (e - 1 - c1))
    (hk1 : ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rax, .rbx, .rcx, .rdx, .r10] s s1 → s1.regs.r10.toBitVec = P.pW →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 612⟩)
    (hk2 : 2 < e - c1 → ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rax, .rbx, .rcx, .rdx, .r10] s s1 → s1.regs.r10.toBitVec = P.pW →
      s1.regs.rbx.toBitVec = cellAddr 4 P.pl c1 →
      s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (e - 1 - c1) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 387⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 375⟩ := by
  have hk1' := Wrap.mk hk1
  have hk2' := Wrap.mk hk2
  clear hk1 hk2
  obtain ⟨F90, hF90⟩ := fr_load hm .s90
  obtain ⟨F78, hF78⟩ := fr_load hm .s78
  obtain ⟨F88, hF88⟩ := fr_load hm .s88
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF90 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h90]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF78 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h78]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF88 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h88]
  sym =>
  kstep 4
  tactic =>
  refine gen_status (q := refineProg) _ _ fun st hst => ?_
  clear hst
  sym =>
  kstep 1
  tactic =>
  by_cases hb : (st.cf || st.zf) = true
  · simp only [hb, ↓reduceIte, Kraken.Effects.All]
    exact hk1'.out _ rfl rfl rfl (by regk) rfl
  · simp only [Bool.not_eq_true] at hb
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    obtain ⟨F9c, hF9c⟩ := fr_load hm .s9c
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF9c ?_
      kaddr; rw [hrsp]; congr 1; try decide
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h9c]
    sym =>
    kstep 2
    tactic =>
    refine gen_status (q := refineProg) _ _ fun st2 hst2 => ?_
    have hc2 : (st2.cf || st2.zf) = decide (e - c1 ≤ 2) := by
      rw [← hst2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      have hX : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.ofInt 64 (BitVec.setWidth 64 (BitVec.ofNat 32 (e - 1 - c1))).toInt +
            BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)))) = BitVec.ofNat 32 (e - c1) := by
        rw [show Int64.toInt 1 = 1 from rfl, BitVec.ofInt_toInt]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
        omega
      rw [hX]
      erw [cond_b32, cond_z32]
      by_cases h2 : e - c1 ≤ 2
      · by_cases h3 : e - c1 = 2
        · simp [h3]
        · have : e - c1 < 2 := by omega
          simp [BitVec.toNat_ofNat, h2, Nat.mod_eq_of_lt (show e - c1 < 2 ^ 32 by omega), this]
      · have hne : BitVec.ofNat 32 (e - c1) ≠ 2#32 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this; omega
        simp [BitVec.toNat_ofNat, h2, hne, Nat.mod_eq_of_lt (show e - c1 < 2 ^ 32 by omega)]
        omega
    clear hst2
    sym =>
    kstep 1
    tactic =>
    simp only [hc2]
    by_cases h2 : e - c1 ≤ 2
    · simp only [h2, decide_true, ↓reduceIte, Kraken.Effects.All]
      exact hk1'.out _ rfl rfl rfl (by regk) rfl
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
      exact hk2'.out (by omega) _ rfl rfl rfl (by regk) rfl rfl
        (by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega), BitVec.setWidth_eq])

end

theorem cpL_succ (V : BV) (c1 k : Nat) :
    upd (cpL V c1 k) (c1 + k) (V.wp (c1 + k)) = cpL V c1 (k + 1) := by
  funext q; simp only [upd, cpL]
  by_cases h : q = c1 + k
  · rw [if_pos h, if_pos (by omega), h]
  · rw [if_neg h]
    by_cases h2 : c1 ≤ q ∧ q < c1 + k
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem nt_lst {m : Mem 64} {P : RP} {V : BV} (hm : m =⋆ Body P V)
    (habs : Absent bitTbl 512 m) {i : Nat} (hi : i < P.n) {a : BitVec 64}
    (ha : a = cellAddr 4 P.pl i) {k : Nat} (hk : k = 4) (v : Int) :
    (m.storeInt a k v =⋆ Body P { V with lab := upd V.lab i v }) ∧
      Absent bitTbl 512 (m.storeInt a k v) := by
  subst ha hk
  obtain ⟨F, hF⟩ := lab_load hm hi
  exact ⟨lab_store hm hi v, habs.store hF (Int.toBytes_length _ _) v⟩

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L408694`: one cell copied, then `L408690` or out. -/
theorem nt_s620 (P : RP) (V : BV) (q E u : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem) (hnlt : P.n < 1073741824)
    (hq : q < P.n) (hE : E ≤ P.n) (hwp : V.wp q = (u : Int)) (hu : u < 2147483648)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 q) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (q + 1))
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 E) (hrcx : s.regs.rcx.toBitVec = P.pW)
    (hrsi : s.regs.rsi.toBitVec = P.pl)
    (hk : ∀ s1 : MachineData, (s1.dmem =⋆ Body P { V with lab := upd V.lab q (u : Int) }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.rax, .rdx, .r8] s s1 →
      s1.regs.rax.toBitVec = BitVec.ofNat 64 (q + 1) →
      (q + 1 ≠ E → s1.regs.r8.toBitVec = BitVec.ofNat 64 (q + 2)) →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if q + 1 = E then 426 else 620)⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 620⟩ := by
  generalize hA : refineProg.toExecutable.addrOf (if q + 1 = E then 426 else 620) = A at hk
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨Fw, hFw⟩ := wp_load hm hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hrcx, hrax, idx_addrK 4 q (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hwp, BitVec.ofInt_natCast]
  obtain ⟨Fl, hFl⟩ := lab_load hm hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    tsimp
    rw [hrsi, hrax, idx_addrK 4 q (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  rw [nt_u_val u hu] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with lab := upd V.lab q (u : Int) }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm]
    exact nt_lst hm habs hq (by tsimp; rw [hrsi, hrax, idx_addrK 4 q (by omega), cellAddr]) rfl _
  clear hdm
  sym =>
  kstep 2
  tactic =>
  refine gen_status (q := refineProg) _ _ fun st hst => ?_
  have hz : st.zf = decide (E = q + 1) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [hrdi, hr8, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact nt_sub_beq (by omega) (by omega)
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases h : q + 1 = E
  · simp only [show E = q + 1 from h.symm, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Kraken.Effects.All]
    simp only [h, ↓reduceIte] at hA
    subst hA
    sym =>
    kstep 1
    tactic =>
    exact hk'.out _ hm1 habs1 rfl rfl (by regk) hr8 (fun h' => absurd h h')
  · simp only [show ¬ (E = q + 1) by omega, decide_false, Bool.not_false, ↓reduceIte,
      Kraken.Effects.All]
    simp only [h, ↓reduceIte] at hA
    subst hA
    sym =>
    kstep 1
    tactic =>
    rename_i v8 st8
    have hv8 : v8 = BitVec.ofNat 64 (q + 2) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hr8]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    clear_value v8 st8
    subst hv8
    exact hk'.out _ hm1 habs1 rfl rfl (by regk) hr8 (fun _ => rfl)


set_option maxHeartbeats 4000000 in
/-- `L408678`: the one-cell copy's setup. -/
theorem nt_s612 (P : RP) (V : BV) (c1 : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (hrsp : s.regs.rsp.toBitVec = P.r - 248#64)
    (h68 : BitVec.ofInt 64 (V.fr .s68) = BitVec.ofNat 64 c1)
    (h48 : BitVec.ofInt 64 (V.fr .s48) = P.pl) (hr10 : s.regs.r10.toBitVec = P.pW)
    (hk : ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rax, .rcx, .rsi] s s1 → s1.regs.rax.toBitVec = BitVec.ofNat 64 c1 →
      s1.regs.rcx.toBitVec = P.pW → s1.regs.rsi.toBitVec = P.pl →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 620⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 612⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F68, hF68⟩ := fr_load hm .s68
  obtain ⟨F48, hF48⟩ := fr_load hm .s48
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF68 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h68]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF48 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h48]
  sym =>
  kstep 2
  tactic =>
  exact hk'.out _ rfl rfl rfl (by regk) rfl (by exact hr10) rfl

/-- **The one-cell copy** `L408694`, by induction: `lab[c1 + k ..] = workperm[c1 + k ..]`. -/
theorem nt_sloop {P : RP} {V0 : BV} {c1 e : Nat} {s0 : MachineData} (Q : MachineState → Prop)
    (hnlt : P.n < 1073741824) (hen : e < P.n)
    (hwp : ∀ q, c1 ≤ q → q ≤ e → ∃ u : Nat, V0.wp q = (u : Int) ∧ u < 2147483648)
    (hrdi : s0.regs.rdi.toBitVec = BitVec.ofNat 64 (e + 1)) (hrcx : s0.regs.rcx.toBitVec = P.pW)
    (hrsi : s0.regs.rsi.toBitVec = P.pl)
    (hk : ∀ s1 : MachineData, (s1.dmem =⋆ Body P { V0 with lab := cpL V0 c1 (e + 1 - c1) }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s0.rom → s1.df = s0.df → RegK [.rax, .rdx, .r8] s0 s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 426⟩) :
    ∀ (d k : Nat) (s : MachineData), e + 1 - (c1 + k) = d → c1 + k ≤ e →
      (s.dmem =⋆ Body P { V0 with lab := cpL V0 c1 k }) → Absent bitTbl 512 s.dmem →
      s.rom = s0.rom → s.df = s0.df → RegK [.rax, .rdx, .r8] s0 s →
      s.regs.rax.toBitVec = BitVec.ofNat 64 (c1 + k) →
      s.regs.r8.toBitVec = BitVec.ofNat 64 (c1 + k + 1) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 620⟩ := by
  intro d
  induction d with
  | zero => intro k s hd hk; omega
  | succ d ih =>
    intro k s hd hke hm habs hro hdf hrg hrax hr8
    obtain ⟨u, hu, hu2⟩ := hwp (c1 + k) (by omega) hke
    have hreg : ∀ r : Reg64, r ∉ [Reg64.rax, .rdx, .r8] → s.regs.get64 r = s0.regs.get64 r := hrg
    refine nt_s620 P _ (c1 + k) (e + 1) u s Q hm habs hnlt (by omega) (by omega) hu hu2 hrax hr8
      (by rw [show s.regs.rdi.toBitVec = s0.regs.rdi.toBitVec from hreg .rdi (by simp)]; exact hrdi)
      (by rw [show s.regs.rcx.toBitVec = s0.regs.rcx.toBitVec from hreg .rcx (by simp)]; exact hrcx)
      (by rw [show s.regs.rsi.toBitVec = s0.regs.rsi.toBitVec from hreg .rsi (by simp)]; exact hrsi) ?_
    intro s1 hm1 habs1 hro1 hdf1 hrg1 hrax1 hr81
    have e1 : upd (cpL V0 c1 k) (c1 + k) (u : Int) = cpL V0 c1 (k + 1) := by
      rw [← hu]; exact cpL_succ V0 c1 k
    simp only [e1] at hm1
    have hrg' : RegK [.rax, .rdx, .r8] s0 s1 := RegK.trans hrg hrg1
    by_cases hend : c1 + k + 1 = e + 1
    · rw [if_pos hend]
      have : k + 1 = e + 1 - c1 := by omega
      rw [this] at hm1
      exact hk s1 hm1 habs1 (by rw [hro1, hro]) (by rw [hdf1, hdf]) hrg'
    · rw [if_neg hend]
      exact ih (k + 1) s1 (by omega) (by omega) hm1 habs1 (by rw [hro1, hro]) (by rw [hdf1, hdf])
        hrg' hrax1 (by rw [hr81 hend]; congr 1)


set_option maxHeartbeats 4000000 in
/-- `L40833c`: the vectorised copy's setup. -/
theorem nt_c387 (P : RP) (V : BV) (c1 e : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hc1e : c1 < e) (hen : e < P.n)
    (h40 : BitVec.ofInt 64 (V.fr .s40) = BitVec.ofNat 64 (4 * c1))
    (hrbx : s.regs.rbx.toBitVec = cellAddr 4 P.pl c1) (hr10 : s.regs.r10.toBitVec = P.pW)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (e - 1 - c1))
    (hk : ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rax, .rcx, .rdx, .rsi, .rdi] s s1 → s1.regs.rax.toBitVec = BitVec.ofNat 64 0 →
      s1.regs.rcx.toBitVec = cellAddr 4 P.pW c1 → s1.regs.rdi.toBitVec = cellAddr 4 P.pl c1 →
      s1.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * ((e + 1 - c1) / 4)) →
      s1.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (e + 1 - c1) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 397⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 387⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F40, hF40⟩ := fr_load hm .s40
  sym =>
  kstep 4
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF40 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h40]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  have hrcxN := congrArg BitVec.toNat hrcx
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hrcxN
  refine hk'.out _ rfl rfl rfl (by regk) ?_ ?_ ?_ ?_ ?_
  all_goals simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, hr10, BitVec.xor_self, BitVec.ushiftRight_eq]
  all_goals first
    | rfl
    | (apply BitVec.eq_of_toNat_eq
       simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
         BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
         Nat.shiftRight_eq_div_pow, cellAddr, BitVec.toNat_ofNatLT, BitVec.toNat_xor, Nat.xor_self,
         Nat.reducePow]
       omega)

end

open Track4.Fn.Refine1.Place (quadB quadB_length cells_quad store_quad' absent_quad qx_val ckpt'
  ofN64_inj)

theorem nt_qaddr (a : BitVec 64) (c j : Nat) :
    cellAddr 4 a c + BitVec.ofNat 64 (16 * j) = cellAddr 4 a (c + 4 * j) := by
  rw [cellAddr, cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

theorem nt_wq_load {m : Mem 64} {P : RP} {V : BV} (hm : m =⋆ Body P V) {i : Nat}
    (hi : i + 4 ≤ P.n) : ∃ F, m =⋆ Eq ((quadB V.wp i).At (cellAddr 4 P.pW i)) ⋆ F := by
  have h : m =⋆ CellsAt 4 P.pW V.wp P.n ⋆ rest P V 10 := body_get hm 10 (by decide)
  rw [cells_quad _ _ hi, sep_assoc] at h
  exact ⟨_, h⟩

theorem nt_lq_load {m : Mem 64} {P : RP} {V : BV} (hm : m =⋆ Body P V) {i : Nat}
    (hi : i + 4 ≤ P.n) : ∃ F, m =⋆ Eq ((quadB V.lab i).At (cellAddr 4 P.pl i)) ⋆ F := by
  have h : m =⋆ CellsAt 4 P.pl V.lab P.n ⋆ rest P V 4 := body_get hm 4 (by decide)
  rw [cells_quad _ _ hi, sep_assoc] at h
  exact ⟨_, h⟩

theorem nt_lq_store {m : Mem 64} {P : RP} {V : BV} (hm : m =⋆ Body P V)
    (habs : Absent bitTbl 512 m) {i : Nat} (hi : i + 4 ≤ P.n) (wF : Nat → Int) {a : BitVec 64}
    (ha : a = cellAddr 4 P.pl i) {k : Nat} (hk : k = 16) (v : Int)
    (hv : Int.toBytes 16 v = quadB wF i) :
    (m.storeInt a k v =⋆
        Body P { V with lab := fun q => if i ≤ q ∧ q < i + 4 then wF q else V.lab q }) ∧
      Absent bitTbl 512 (m.storeInt a k v) := by
  have h : m =⋆ CellsAt 4 P.pl V.lab P.n ⋆ rest P V 4 := body_get hm 4 (by decide)
  refine ⟨?_, absent_quad habs h hi ha hk v⟩
  rw [body_focus _ _ 4 (by decide), rest_lab]
  exact store_quad' h hi wF ha hk v hv

theorem cpL_quad (V : BV) (c1 k : Nat) :
    (fun q => if c1 + k ≤ q ∧ q < c1 + k + 4 then V.wp q else cpL V c1 k q) = cpL V c1 (k + 4) := by
  funext q; simp only [cpL]
  by_cases h1 : c1 + k ≤ q ∧ q < c1 + k + 4
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : c1 ≤ q ∧ q < c1 + k
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem nt_lq_cp {m : Mem 64} {P : RP} {V : BV} {c1 k : Nat}
    (hm : m =⋆ Body P { V with lab := cpL V c1 k }) (habs : Absent bitTbl 512 m)
    (hi : c1 + k + 4 ≤ P.n) {a : BitVec 64} (ha : a = cellAddr 4 P.pl (c1 + k)) {w : Nat}
    (hw : w = 16) (v : Int) (hv : Int.toBytes 16 v = quadB V.wp (c1 + k)) :
    (m.storeInt a w v =⋆ Body P { V with lab := cpL V c1 (k + 4) }) ∧
      Absent bitTbl 512 (m.storeInt a w v) := by
  have := nt_lq_store hm habs hi V.wp ha hw v hv
  rw [cpL_quad] at this
  exact this

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L408360`: one 16-byte block of `workperm` copied to `lab`. -/
theorem nt_q397 (P : RP) (V : BV) (c1 L j : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P { V with lab := cpL V c1 (4 * j) }) (habs : Absent bitTbl 512 s.dmem)
    (hnlt : P.n < 1073741824) (hj : j < L / 4) (hL : c1 + L ≤ P.n)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j))
    (hrcx : s.regs.rcx.toBitVec = cellAddr 4 P.pW c1) (hrdi : s.regs.rdi.toBitVec = cellAddr 4 P.pl c1)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * (L / 4)))
    (hk : ∀ s1 : MachineData, (s1.dmem =⋆ Body P { V with lab := cpL V c1 (4 * (j + 1)) }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.rax] s s1 →
      s1.regs.rax.toBitVec = BitVec.ofNat 64 (16 * (j + 1)) →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if j + 1 < L / 4 then 397 else 403)⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 397⟩ := by
  generalize hA : refineProg.toExecutable.addrOf (if j + 1 < L / 4 then 397 else 403) = A at hk
  have hk' := Wrap.mk hk
  clear hk
  have hq : c1 + 4 * j + 4 ≤ P.n := by omega
  obtain ⟨Fw, hWq⟩ := nt_wq_load hm hq
  obtain ⟨Fl, hLq⟩ := nt_lq_load hm hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hWq ?_
    kaddr
    rw [hrcx, hrax, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one, nt_qaddr]
  case h_len => exact quadB_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hLq ?_
    kaddr
    rw [hrdi, hrax, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one, nt_qaddr]
  case h_len => exact quadB_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s' hs => ?_
  obtain ⟨hm1, habs1⟩ : (s'.dmem =⋆ Body P { V with lab := cpL V c1 (4 * (j + 1)) }) ∧
      Absent bitTbl 512 s'.dmem := by
    subst hs
    rw [show 4 * (j + 1) = 4 * j + 4 by omega]
    exact nt_lq_cp hm habs hq (by
      kaddr
      rw [hrdi, hrax, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one,
        nt_qaddr]) rfl _ (qx_val _ _ (quadB_length _ _))
  have hra : s'.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j) := by subst hs; exact hrax
  have hrdx' : s'.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * (L / 4)) := by subst hs; exact hrdx
  have hrg : RegK [] s s' := by subst hs; intro r _; rfl
  have e1 : s'.df = s.df := by subst hs; rfl
  have e2 : s'.rom = s.rom := by subst hs; rfl
  clear hs hWq hLq hm habs
  sym =>
  kstep 3
  tactic =>
  rename_i x _ v _
  have hx : x = BitVec.ofNat 64 (16 * (j + 1)) := by
    knorm
    rw [hra, show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add, BitVec.add_comm]
  clear_value x; subst hx
  have hv : v = BitVec.ofNat 64 (16 * (L / 4)) - BitVec.ofNat 64 (16 * (j + 1)) := by
    knorm; rw [hrdx']
  clear_value v; subst hv
  simp only [cond_z64, ofN64_inj (show 16 * (L / 4) < 2 ^ 64 by omega)
    (show 16 * (j + 1) < 2 ^ 64 by omega)]
  by_cases hlt : j + 1 < L / 4
  · simp only [decide_eq_false (show ¬16 * (L / 4) = 16 * (j + 1) by omega),
      Bool.not_false, ↓reduceIte]
    simp only [hlt, ↓reduceIte] at hA
    subst hA
    sym => kstep 0; tactic =>
    exact hk'.out _ hm1 habs1 e2 e1 (RegK.trans (RegK.mono hrg (by intro r hr; cases hr)) (by regk)) rfl
  · simp only [decide_eq_true (show 16 * (L / 4) = 16 * (j + 1) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    simp only [hlt, ↓reduceIte] at hA
    subst hA
    sym => kstep 0; tactic =>
    exact hk'.out _ hm1 habs1 e2 e1 (RegK.trans (RegK.mono hrg (by intro r hr; cases hr)) (by regk)) rfl

end

theorem nt_lea1 (x : UInt64) {k : Nat} (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 k)
    (hk : k + 1 < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 1)))) = BitVec.ofNat 32 (k + 1) := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at h'
  rw [show Int64.toInt 1 = 1 from rfl, BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  rw [show ((1 : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 1 from rfl]
  omega

theorem nt_lea4 {q : Nat} (hq : q < 2 ^ 60) :
    0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 q).toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (4 * q) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, toInt_ofNat64 (by omega),
    show Int64.toInt 0 = 0 from rfl, show (q : Int) * ((4 : Nat) : Int) = ((4 * q : Nat) : Int) by omega,
    BitVec.ofInt_natCast, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]

open Track4.Fn.Refine1.Place (and_m4 ofN32_inj)

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L408372`: `eax = cell1 + 4 (len / 4)`; out to `L4083bf` when `len` is a multiple of 4. -/
theorem nt_t403 (P : RP) (V : BV) (c1 L : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (hrsp : s.regs.rsp.toBitVec = P.r - 248#64)
    (hnlt : P.n < 1073741824) (hL : c1 + L ≤ P.n)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 L)
    (hk1 : 4 * (L / 4) = L → ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom →
      s1.df = s.df → RegK [.rax, .rdx] s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 426⟩)
    (hk2 : 4 * (L / 4) ≠ L → ∀ s1 : MachineData, s1.dmem = s.dmem → s1.rom = s.rom →
      s1.df = s.df → RegK [.rax, .rdx] s s1 →
      s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (c1 + 4 * (L / 4)) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 409⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 403⟩ := by
  have hk1' := Wrap.mk hk1
  have hk2' := Wrap.mk hk2
  clear hk1 hk2
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h18]
  sym =>
  kstep 4
  tactic =>
  rename_i vd _ va _ vc st
  have hM : 4 * (L / 4) ≤ L := by omega
  have hl32 : L < 2 ^ 32 := by omega
  have hvd : vd = BitVec.ofNat 32 (4 * (L / 4)) := by
    knorm; simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq, hrsi]
    exact and_m4 _ hl32
  have hva : va = BitVec.ofNat 32 (c1 + 4 * (L / 4)) := by
    knorm
    simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq, hrsi]
    rw [and_m4 _ hl32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  have hzf : st.zf = decide (4 * (L / 4) = L) := by
    knorm
    simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq, hrsi]
    rw [and_m4 _ hl32, cond_z32, ofN32_inj (by omega) (by omega)]
  clear_value st vc va vd
  subst hva hvd
  sym =>
  kstep 1
  tactic =>
  simp only [hzf]
  by_cases he : 4 * (L / 4) = L
  · simp only [decide_eq_true he, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hk1'.out he _ rfl rfl rfl (by regk)
  · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hk2'.out he _ rfl rfl rfl (by regk)
      (by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq])


set_option maxHeartbeats 4000000 in
/-- `L408381`: `lab[p] = workperm[p]`, then out to `L4083bf` when `p = cell2`. -/
theorem nt_t409 (P : RP) (V : BV) (c1 k p e u : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P { V with lab := cpL V c1 k }) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hp : p = c1 + k) (hpe : p ≤ e) (hen : e < P.n) (hc1e : c1 < e)
    (hwp : V.wp p = (u : Int)) (hu : u < 2147483648)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 p)
    (h78 : BitVec.ofInt 64 (V.fr .s78) = P.pW) (h48 : BitVec.ofInt 64 (V.fr .s48) = P.pl)
    (h5c : BitVec.ofInt 32 (V.fr .s5c) = BitVec.ofNat 32 (e - 1))
    (hk : ∀ s1 : MachineData, (s1.dmem =⋆ Body P { V with lab := cpL V c1 (k + 1) }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rax, .rbx, .rcx, .rdx, .rdi, .r8] s s1 → s1.regs.rdi.toBitVec = P.pW →
      s1.regs.rbx.toBitVec = P.pl → s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (p + 1) →
      s1.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (e - 1) →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if e - 1 < p then 426 else 418)⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 409⟩ := by
  generalize hA : refineProg.toExecutable.addrOf (if e - 1 < p then 426 else 418) = A at hk
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F78, hF78⟩ := fr_load hm .s78
  obtain ⟨F48, hF48⟩ := fr_load hm .s48
  obtain ⟨F5c, hF5c⟩ := fr_load hm .s5c
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF78 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h78]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF48 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 64 8 rfl, h48]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF5c ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, h5c]
  simp only [nt_u32, hrax, nt_sx64 (show p < 2147483648 by omega)]
  obtain ⟨Fw, hFw⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 (V.wp p)).At (cellAddr 4 P.pW p)) ⋆ F :=
    wp_load hm (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [idx_addrK 4 p (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hwp, BitVec.ofInt_natCast]
  obtain ⟨Fl, hFl⟩ := lab_load hm (show p < P.n by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    tsimp
    rw [idx_addrK 4 p (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  rw [nt_u_val u hu] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with lab := cpL V c1 (k + 1) }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm, show cpL V c1 (k + 1) = upd (cpL V c1 k) p (u : Int) by rw [← cpL_succ, ← hp, hwp]]
    exact nt_lst hm habs (by omega) (by tsimp; rw [idx_addrK 4 p (by omega), cellAddr]) rfl _
  clear hdm
  sym =>
  kstep 2
  tactic =>
  refine gen_status (q := refineProg) _ _ fun st hst => ?_
  have hc : (st.sf != st.of) = decide (e - 1 < p) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), hrax]
    rw [cond_l32, toInt_ofNat32 (show e - 1 < 2 ^ 31 by omega),
      toInt_ofNat32 (show p < 2 ^ 31 by omega)]
    simp only [decide_eq_decide]
    omega
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hc]
  by_cases hlt : e - 1 < p
  · simp only [hlt, decide_true, ↓reduceIte, Kraken.Effects.All]
    simp only [hlt, ↓reduceIte] at hA
    subst hA
    exact hk'.out _ hm1 habs1 rfl rfl (by regk) rfl rfl (nt_lea1 _ hrax (by omega))
      (by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq])
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    simp only [hlt, ↓reduceIte] at hA
    subst hA
    exact hk'.out _ hm1 habs1 rfl rfl (by regk) rfl rfl (nt_lea1 _ hrax (by omega))
      (by simp only [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_eq])


set_option maxHeartbeats 4000000 in
/-- `L4083a1`: `lab[q] = workperm[q]`, then out to `L4083bf` when `q = cell2`. -/
theorem nt_t418 (P : RP) (V : BV) (c1 k q e u : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P { V with lab := cpL V c1 k }) (habs : Absent bitTbl 512 s.dmem)
    (hnlt : P.n < 1073741824)
    (hq : q = c1 + k) (hqe : q ≤ e) (hen : e < P.n) (hc1e : c1 < e)
    (hwp : V.wp q = (u : Int)) (hu : u < 2147483648)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 q)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (e - 1))
    (hrdi : s.regs.rdi.toBitVec = P.pW) (hrbx : s.regs.rbx.toBitVec = P.pl)
    (hk : ∀ s1 : MachineData, (s1.dmem =⋆ Body P { V with lab := cpL V c1 (k + 1) }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df →
      RegK [.rax, .rcx, .rsi] s s1 → s1.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * q) →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if e - 1 < q then 426 else 424)⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 418⟩ := by
  generalize hA : refineProg.toExecutable.addrOf (if e - 1 < q then 426 else 424) = A at hk
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  simp only [nt_u32, hrdx, nt_sx64 (show q < 2147483648 by omega)]
  obtain ⟨Fw, hFw⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 (V.wp q)).At (cellAddr 4 P.pW q)) ⋆ F :=
    wp_load hm (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hrdi, idx_addrK 4 q (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hwp, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  obtain ⟨Fl, hFl⟩ := lab_load hm (show q < P.n by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    tsimp
    rw [hrbx, idx_addrK 4 q (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  rw [nt_u_val u hu] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with lab := cpL V c1 (k + 1) }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm, show cpL V c1 (k + 1) = upd (cpL V c1 k) q (u : Int) by rw [← cpL_succ, ← hq, hwp]]
    exact nt_lst hm habs (by omega) (by tsimp; rw [hrbx, idx_addrK 4 q (by omega), cellAddr]) rfl _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  refine gen_status (q := refineProg) _ _ fun st hst => ?_
  have hc : (!st.zf && st.sf == st.of) = decide (e - 1 < q) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), hrdx, hr8]
    rw [cond_g32, toInt_ofNat32 (show e - 1 < 2 ^ 31 by omega),
      toInt_ofNat32 (show q < 2 ^ 31 by omega)]
    simp only [decide_eq_decide]
    omega
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hc]
  by_cases hlt : e - 1 < q
  · simp only [hlt, decide_true, ↓reduceIte, Kraken.Effects.All]
    simp only [hlt, ↓reduceIte] at hA
    subst hA
    exact hk'.out _ hm1 habs1 rfl rfl (by regk) (nt_lea4 (by omega))
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    simp only [hlt, ↓reduceIte] at hA
    subst hA
    exact hk'.out _ hm1 habs1 rfl rfl (by regk) (nt_lea4 (by omega))


set_option maxHeartbeats 4000000 in
/-- `L4083b7`: `lab[q + 1] = workperm[q + 1]`. -/
theorem nt_t424 (P : RP) (V : BV) (c1 k q u : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P { V with lab := cpL V c1 k }) (habs : Absent bitTbl 512 s.dmem)
    (hnlt : P.n < 1073741824) (hq : q + 1 = c1 + k) (hqn : q + 1 < P.n)
    (hwp : V.wp (q + 1) = (u : Int)) (hu : u < 2147483648)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * q))
    (hrdi : s.regs.rdi.toBitVec = P.pW) (hrbx : s.regs.rbx.toBitVec = P.pl)
    (hk : ∀ s1 : MachineData, (s1.dmem =⋆ Body P { V with lab := cpL V c1 (k + 1) }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK [.rax] s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 426⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 424⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have ea : ∀ a : BitVec 64, a + BitVec.ofNat 64 (4 * q) * 1#64 +
      BitVec.ofInt 64 (Int64.toInt 4) = cellAddr 4 a (q + 1) := by
    intro a
    rw [BitVec.mul_one, show BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 4 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, cellAddr, show 4 * q + 4 = 4 * (q + 1) by omega]
  obtain ⟨Fw, hFw⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 (V.wp (q + 1))).At (cellAddr 4 P.pW (q + 1))) ⋆ F :=
    wp_load hm hqn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    kaddr
    rw [hrdi, hrcx, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hwp, BitVec.ofInt_natCast]
  obtain ⟨Fl, hFl⟩ := lab_load hm hqn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    rw [hrbx, hrcx, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  rw [nt_u_val u hu] at hdm
  obtain ⟨hm1, habs1⟩ : (dm1 =⋆ Body P { V with lab := cpL V c1 (k + 1) }) ∧
      Absent bitTbl 512 dm1 := by
    rw [← hdm, show cpL V c1 (k + 1) = upd (cpL V c1 k) (q + 1) (u : Int) by
      rw [← cpL_succ, ← hq, hwp]]
    exact nt_lst hm habs hqn (by
      kaddr; rw [hrbx, hrcx, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, ea]) rfl _
  clear hdm
  sym =>
  kstep 0
  tactic =>
  exact hk'.out _ hm1 habs1 rfl rfl (by regk)


end

theorem cpL_zero (V : BV) (c1 : Nat) : cpL V c1 0 = V.lab := by
  funext q; simp only [cpL, Nat.add_zero]; rw [if_neg (by omega)]

theorem rk_bv {l : List Reg64} {a b : MachineData} (h : RegK l a b) (r : Reg64) (hr : r ∉ l)
    {x : BitVec 64} (hx : a.regs.get64 r = x) : b.regs.get64 r = x := by
  rw [h r hr]; exact hx

theorem rk_refl (l : List Reg64) (a : MachineData) : RegK l a a := fun _ _ => rfl

/-- The registers the copy may change. -/
abbrev cpK : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r10]

macro "cpk" : tactic => `(tactic| (intro r hr; cases r <;> simp_all))

section
variable [WellFormedLayout refineProg]

/-- **The vectorised copy** `L408360`, by induction on the blocks left. -/
theorem nt_qloop {P : RP} {V : BV} {c1 L : Nat} {s0 : MachineData} (Q : MachineState → Prop)
    (hnlt : P.n < 1073741824) (hL : c1 + L ≤ P.n)
    (hrcx : s0.regs.rcx.toBitVec = cellAddr 4 P.pW c1) (hrdi : s0.regs.rdi.toBitVec = cellAddr 4 P.pl c1)
    (hrdx : s0.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * (L / 4)))
    (hk : ∀ s1 : MachineData, (s1.dmem =⋆ Body P { V with lab := cpL V c1 (4 * (L / 4)) }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s0.rom → s1.df = s0.df → RegK [.rax] s0 s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 403⟩) :
    ∀ (d j : Nat) (s : MachineData), L / 4 - j = d → j < L / 4 →
      (s.dmem =⋆ Body P { V with lab := cpL V c1 (4 * j) }) → Absent bitTbl 512 s.dmem →
      s.rom = s0.rom → s.df = s0.df → RegK [.rax] s0 s →
      s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 397⟩ := by
  intro d
  induction d with
  | zero => intro j s hd hj; omega
  | succ d ih =>
    intro j s hd hj hm habs hro hdf hrg hrax
    refine nt_q397 P V c1 L j s Q hm habs hnlt hj hL hrax (rk_bv hrg .rcx (by simp) hrcx)
      (rk_bv hrg .rdi (by simp) hrdi) (rk_bv hrg .rdx (by simp) hrdx) ?_
    intro s1 hm1 habs1 hro1 hdf1 hrg1 hrax1
    by_cases hlt : j + 1 < L / 4
    · rw [if_pos hlt]
      exact ih (j + 1) s1 (by omega) hlt hm1 habs1 (by rw [hro1, hro]) (by rw [hdf1, hdf])
        (RegK.trans hrg hrg1) hrax1
    · rw [if_neg hlt]
      have e : j + 1 = L / 4 := by omega
      rw [e] at hm1
      exact hk s1 hm1 habs1 (by rw [hro1, hro]) (by rw [hdf1, hdf]) (RegK.trans hrg hrg1)

set_option maxHeartbeats 4000000 in
/-- **The copy back** `L408301` to `L4083bf`: `lab[cell1 .. cell2] = workperm[cell1 .. cell2]`. -/
theorem nt_copy (P : RP) (V : BV) (c1 e : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hc1e : c1 < e) (hen : e < P.n)
    (hwp : ∀ q, c1 ≤ q → q ≤ e → ∃ u : Nat, V.wp q = (u : Int) ∧ u < 2147483648)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (e + 1))
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (c1 + 1))
    (h90 : BitVec.ofInt 64 (V.fr .s90) = BitVec.ofNat 64 (4 * c1 + 4))
    (h78 : BitVec.ofInt 64 (V.fr .s78) = P.pW)
    (h88 : BitVec.ofInt 64 (V.fr .s88) = cellAddr 4 P.pl c1)
    (h9c : BitVec.ofInt 32 (V.fr .s9c) = BitVec.ofNat 32 (e - 1 - c1))
    (h40 : BitVec.ofInt 64 (V.fr .s40) = BitVec.ofNat 64 (4 * c1))
    (h68 : BitVec.ofInt 64 (V.fr .s68) = BitVec.ofNat 64 c1)
    (h48 : BitVec.ofInt 64 (V.fr .s48) = P.pl)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1)
    (h5c : BitVec.ofInt 32 (V.fr .s5c) = BitVec.ofNat 32 (e - 1))
    (hk : ∀ s1 : MachineData, (s1.dmem =⋆ Body P { V with lab := cpL V c1 (e + 1 - c1) }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK cpK s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 426⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 375⟩ := by
  have hV : { V with lab := cpL V c1 0 } = V := by rw [cpL_zero]
  refine nt_c375 P V c1 e s Q hm habs hrsp hnlt hc1e hen h90 h78 h88 h9c ?_ ?_
  · -- one cell at a time
    intro s1 hd1 hro1 hdf1 hrg1 hr10
    have hm1 : s1.dmem =⋆ Body P V := by rw [hd1]; exact hm
    refine nt_s612 P V c1 s1 Q hm1 (rk_bv hrg1 .rsp (by simp) hrsp) h68 h48 hr10 ?_
    intro s2 hd2 hro2 hdf2 hrg2 hrax2 hrcx2 hrsi2
    have hrg12 : RegK cpK s s2 := RegK.trans (RegK.mono hrg1 (by cpk)) (RegK.mono hrg2 (by cpk))
    refine nt_sloop (V0 := V) (s0 := s2) Q hnlt hen hwp
      (rk_bv hrg2 .rdi (by simp) (rk_bv hrg1 .rdi (by simp) hrdi)) hrcx2 hrsi2 ?_
      (e + 1 - (c1 + 0)) 0 s2 rfl (by omega) (by rw [hV, hd2, hd1]; exact hm)
      (by rw [hd2, hd1]; exact habs) rfl rfl (rk_refl _ _) (by rw [hrax2, Nat.add_zero])
      (rk_bv hrg2 .r8 (by simp) (rk_bv hrg1 .r8 (by simp) hr8))
    · intro s3 hm3 habs3 hro3 hdf3 hrg3
      exact hk s3 hm3 habs3 (by rw [hro3, hro2, hro1]) (by rw [hdf3, hdf2, hdf1])
        (RegK.trans hrg12 (RegK.mono hrg3 (by cpk)))
  · -- by 16-byte blocks
    intro h2 s1 hd1 hro1 hdf1 hrg1 hr10 hrbx hrcx
    have hm1 : s1.dmem =⋆ Body P V := by rw [hd1]; exact hm
    have hL : c1 + (e + 1 - c1) ≤ P.n := by omega
    have hL4 : 0 < (e + 1 - c1) / 4 := by omega
    refine nt_c387 P V c1 e s1 Q hm1 (rk_bv hrg1 .rsp (by simp) hrsp) hnlt hc1e hen h40 hrbx hr10
      hrcx ?_
    intro s2 hd2 hro2 hdf2 hrg2 hrax2 hrcx2 hrdi2 hrdx2 hrsi2
    have hrg12 : RegK cpK s s2 := RegK.trans (RegK.mono hrg1 (by cpk)) (RegK.mono hrg2 (by cpk))
    refine nt_qloop (V := V) (s0 := s2) Q hnlt hL hrcx2 hrdi2 hrdx2 ?_ ((e + 1 - c1) / 4) 0 s2
      (by omega) hL4 (by rw [Nat.mul_zero, hV, hd2, hd1]; exact hm) (by rw [hd2, hd1]; exact habs)
      rfl rfl (rk_refl _ _) (by rw [hrax2])
    intro s3 hm3 habs3 hro3 hdf3 hrg3
    have hrg13 : RegK cpK s s3 := RegK.trans hrg12 (RegK.mono hrg3 (by cpk))
    have hro13 : s3.rom = s.rom := by rw [hro3, hro2, hro1]
    have hdf13 : s3.df = s.df := by rw [hdf3, hdf2, hdf1]
    refine nt_t403 P { V with lab := cpL V c1 (4 * ((e + 1 - c1) / 4)) } c1 (e + 1 - c1) s3 Q hm3
      (rk_bv hrg13 .rsp (by simp) hrsp) hnlt hL h18
      (by rw [show s3.regs.rsi.toBitVec = s2.regs.rsi.toBitVec from hrg3 .rsi (by simp)]; exact hrsi2)
      ?_ ?_
    · intro he s4 hd4 hro4 hdf4 hrg4
      rw [he] at hm3
      exact hk s4 (by rw [hd4]; exact hm3) (by rw [hd4]; exact habs3) (by rw [hro4, hro13])
        (by rw [hdf4, hdf13]) (RegK.trans hrg13 (RegK.mono hrg4 (by cpk)))
    · intro hne s4 hd4 hro4 hdf4 hrg4 hrax4
      have hrg14 : RegK cpK s s4 := RegK.trans hrg13 (RegK.mono hrg4 (by cpk))
      have hro14 : s4.rom = s.rom := by rw [hro4, hro13]
      have hdf14 : s4.df = s.df := by rw [hdf4, hdf13]
      have hpe : c1 + 4 * ((e + 1 - c1) / 4) ≤ e := by omega
      obtain ⟨u, hu, hu2⟩ := hwp (c1 + 4 * ((e + 1 - c1) / 4)) (by omega) hpe
      refine nt_t409 P V c1 (4 * ((e + 1 - c1) / 4)) (c1 + 4 * ((e + 1 - c1) / 4)) e u s4 Q
        (by rw [hd4]; exact hm3) (by rw [hd4]; exact habs3) (rk_bv hrg14 .rsp (by simp) hrsp) hnlt
        rfl hpe hen hc1e hu hu2 hrax4 h78 h48 h5c ?_
      intro s5 hm5 habs5 hro5 hdf5 hrg5 hrdi5 hrbx5 hrdx5 hr85
      have hrg15 : RegK cpK s s5 := RegK.trans hrg14 (RegK.mono hrg5 (by cpk))
      have hro15 : s5.rom = s.rom := by rw [hro5, hro14]
      have hdf15 : s5.df = s.df := by rw [hdf5, hdf14]
      by_cases hlt : e - 1 < c1 + 4 * ((e + 1 - c1) / 4)
      · rw [if_pos hlt]
        rw [show 4 * ((e + 1 - c1) / 4) + 1 = e + 1 - c1 by omega] at hm5
        exact hk s5 hm5 habs5 hro15 hdf15 hrg15
      · rw [if_neg hlt]
        obtain ⟨u', hu', hu2'⟩ := hwp (c1 + 4 * ((e + 1 - c1) / 4) + 1) (by omega) (by omega)
        refine nt_t418 P V c1 (4 * ((e + 1 - c1) / 4) + 1) (c1 + 4 * ((e + 1 - c1) / 4) + 1) e u' s5
          Q hm5 habs5 hnlt (by omega) (by omega) hen hc1e hu' hu2' hrdx5 hr85 hrdi5 hrbx5 ?_
        intro s6 hm6 habs6 hro6 hdf6 hrg6 hrcx6
        have hrg16 : RegK cpK s s6 := RegK.trans hrg15 (RegK.mono hrg6 (by cpk))
        have hro16 : s6.rom = s.rom := by rw [hro6, hro15]
        have hdf16 : s6.df = s.df := by rw [hdf6, hdf15]
        by_cases hlt2 : e - 1 < c1 + 4 * ((e + 1 - c1) / 4) + 1
        · rw [if_pos hlt2]
          rw [show 4 * ((e + 1 - c1) / 4) + 1 + 1 = e + 1 - c1 by omega] at hm6
          exact hk s6 hm6 habs6 hro16 hdf16 hrg16
        · rw [if_neg hlt2]
          obtain ⟨u'', hu'', hu2''⟩ := hwp (c1 + 4 * ((e + 1 - c1) / 4) + 1 + 1) (by omega) (by omega)
          refine nt_t424 P V c1 (4 * ((e + 1 - c1) / 4) + 1 + 1) (c1 + 4 * ((e + 1 - c1) / 4) + 1) u''
            s6 Q hm6 habs6 hnlt (by omega) (by omega) hu'' hu2'' hrcx6
            (rk_bv hrg6 .rdi (by simp) hrdi5) (rk_bv hrg6 .rbx (by simp) hrbx5) ?_
          intro s7 hm7 habs7 hro7 hdf7 hrg7
          rw [show 4 * ((e + 1 - c1) / 4) + 1 + 1 + 1 = e + 1 - c1 by omega] at hm7
          exact hk s7 hm7 habs7 (by rw [hro7, hro16]) (by rw [hdf7, hdf16])
            (RegK.trans hrg16 (RegK.mono hrg7 (by cpk)))

end

end Track4.Fn.RefineP
