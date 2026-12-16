import Track4.Fn.T3NvWrite.Body
import Track4.Fn.T3Nvw.Digits
import Track4.Fn.T3Nvw.Prog

/-!
# `t3_nvw`: the entry (`outlen` test and the sign), directives 0..10

`n_entry`: `outlen > 65504` goes to `.Lnw_old` (127); otherwise `r9 = outbuf + L (+1)`,
`r10 = |x|`, and `'-'` stored at `outbuf + L` when `x < 0`; continues at 11.
-/

namespace Track3.Nvw
open Kraken (WellFormedLayout Layout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell)
open Track4.IO
open Track4.Fn (ovw nvw_swap nvw_rot3 byte_focus store_byte45 msb_ofInt64 ofInt_natAbs_neg
  ofInt_natAbs_pos ofNat_toNat_u64 ofNat_toNat_bv ofInt_zero64 ofInt_disp_zero)
open Track3.NvWrite (Hid Fx Fr ja_cond bv_ofNat_toNat bv_mul bv_add bv_ushr bv_shl bv_and at_eq)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- What every path keeps of the entry state. -/
structure Fk (s s' : MachineData) : Prop where
  rsp : s'.regs.rsp = s.regs.rsp
  df : s'.df = s.df
  rom : s'.rom = s.rom
  saved : SavedRegs s s'

theorem Fk.trans {a b c : MachineData} (h1 : Fk a b) (h2 : Fk b c) : Fk a c :=
  ⟨h2.rsp.trans h1.rsp, h2.df.trans h1.df, h2.rom.trans h1.rom,
    Track3.NvWrite.saved_trans h1.saved h2.saved⟩

/-- `1` when `x < 0` (the `'-'`). -/
abbrev sg (x : Int) : Nat := if x < 0 then 1 else 0

/-- The buffer after the sign. -/
abbrev buf1 (buf : List UInt8) (L : Nat) (x : Int) : List UInt8 := if x < 0 then ovw buf L [45] else buf

section
variable {kq kh kt kc km kd kw kM kA kp kr : Int64} [WellFormedLayout (nvwProgK kq kh kt kc km kd kw kM kA kp kr)]
local notation "NP" => nvwProgK kq kh kt kc km kd kw kM kA kp kr
local notation "nA " k:max => nvA kq kh kt kc km kd kw kM kA kp kr k


set_option maxHeartbeats 4000000 in
/-- `x < 0`: `'-'` at `outbuf + L`, `++r9`, `r10 = -r10`, to 10. -/
theorem n_neg (d : MachineData) (x : Int) (L : Nat) (hL : L ≤ 65504) (buf : List UInt8)
    (hb : buf.length = 65536) (R : Mem 64 → Prop) (hneg : x < 0) (hx1 : -2 ^ 63 ≤ x)
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 L)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofInt 64 x)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ R)) (Q : MachineState → Prop)
    (K : Hid <| ∀ d', Fk d d' → d'.regs.rdi = d.regs.rdi →
      d'.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 (L + 1) →
      d'.regs.r10.toBitVec = BitVec.ofNat 64 x.natAbs →
      (d'.dmem =⋆ cell 8 outlenA L ⋆ (Eq ((ovw buf L [45]).At outbufA) ⋆ R)) → SameKeys d.dmem d'.dmem →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 10⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 7⟩ := by
  have hm2 := nvw_swap hm
  obtain ⟨G2, hG2⟩ := byte_focus hm2 L (by omega) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hG2 ?_
    kaddr
    rw [hr9]
  case h_len => exact rfl
  kstep 2
  tactic =>
  rename_i v1 st1 v2 st2
  have e1 : v1 = outbufA + BitVec.ofNat 64 (L + 1) := by
    simp (config := { zetaDelta := true }) only [v1, hr9, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    bv_omega
  have e2 : v2 = BitVec.ofNat 64 x.natAbs := by
    simp (config := { zetaDelta := true }) only [v2, hr10, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact ofInt_natAbs_neg x hneg
  have hS : Mem.storeInt d.dmem (d.regs.r9.toBitVec + BitVec.ofInt 64 (Int64.toInt 0)) 1 45 =
      d.dmem.storeBytes (outbufA + BitVec.ofNat 64 L) [45] := by
    apply store_byte45
    rw [ofInt_disp_zero, BitVec.add_zero, hr9]
  refine K.out _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl e1 e2 ?_ ?_
  · dsimp only
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
      BitVec.setWidth_eq]
    rw [hS]
    exact nvw_swap (Track4.IO.bytes_store hm2 L [45] (by simp; omega) (by omega))
  · dsimp only
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero,
      BitVec.setWidth_eq]
    rw [hS]
    exact Track4.IO.bytes_sameKeys hm2 L [45] (by simp; omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem n_entry (s : MachineData) (x : Int) (L : Nat) (hL : L ≤ 65536) (buf : List UInt8)
    (hb : buf.length = 65536) (R : Mem 64 → Prop)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ R)) (Q : MachineState → Prop)
    (Kf : Hid <| ∀ s', Fk s s' → L ≤ 65504 →
      s'.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 (L + sg x) →
      s'.regs.r10.toBitVec = BitVec.ofNat 64 x.natAbs →
      (s'.dmem =⋆ cell 8 outlenA L ⋆ (Eq ((buf1 buf L x).At outbufA) ⋆ R)) → SameKeys s.dmem s'.dmem →
      Eventually (step1 (NP).toExecutable) Q ⟨s', nA 10⟩)
    (Ko : Hid <| ∀ s', Fx s s' → 65504 < L → Eventually (step1 (NP).toExecutable) Q ⟨s', nA 127⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨s, nA 0⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    kaddr
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  nws [Track4.IO.ofInt_cell8, ja_cond, bv_ofNat_toNat L (by omega), show (65504#64).toNat = 65504 from rfl]
  by_cases hle : L ≤ 65504
  · nws [show decide (65504 < L) = false by simp; omega]
    sym => kstep 3; tactic =>
    rename_i a af
    simp (config := { zetaDelta := true }) only [a, hrdi, BitVec.and_self, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [msb_ofInt64 x hx1 hx2]
    have hA : BitVec.ofNat 64 L + BitVec.ofInt 64 (Int64.toInt 4325728) = outbufA + BitVec.ofNat 64 L := by
      rw [show BitVec.ofInt 64 (Int64.toInt 4325728) = 4325728#64 from by decide]; bv_omega
    by_cases hneg : x < 0
    · have hd : decide (x < 0) = true := by simp [hneg]
      rw [hd]
      sym => kstep 1; tactic =>
      simp only [↓reduceIte]
      refine n_neg _ x L hle buf hb R hneg hx1 ?_ ?_ ?_ Q ⟨fun d' hk _ h9 h10 hm' hsk => ?_⟩
      · exact hA
      · rfl
      · exact hm
      refine Kf.out d' ⟨hk.rsp, hk.df, hk.rom, hk.saved⟩ hle
        (by simp only [sg, hneg, ↓reduceIte]; exact h9) h10 (by simp only [buf1, hneg, ↓reduceIte]; exact hm') hsk
    · have hd : decide (x < 0) = false := by simp [hneg]
      rw [hd]
      sym => kstep 1; tactic =>
      simp only [↓reduceIte]
      refine Kf.out _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ hle
        (by simp only [sg, hneg, ↓reduceIte, Nat.add_zero]; exact hA) ?_
        (by simp only [buf1, hneg, ↓reduceIte]; exact hm) (sameKeys_refl _)
      show BitVec.ofInt 64 x = _
      exact ofInt_natAbs_pos x (by omega)
  · nws [show decide (65504 < L) = true by simp; omega]
    exact Ko.out _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ (by omega)

end
end Track3.Nvw
