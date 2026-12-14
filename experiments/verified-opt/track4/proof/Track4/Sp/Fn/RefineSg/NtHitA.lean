import Track4.Sp.Fn.RefineSg.NtCntL

/-!
# `refine_sg`'s nontrivial pass, part 2a: the hit count (510-518)

`nh_510`: from `OX` (510), slot `0x74 := r8d` (the number of touched cells `k`), slot `0x08 :=
MASH(longcode, k)`; `k = 0`: to `L40b4fa` (683); `k = 1`: to `L40b288` (519); `k > 1`: to the
`sortints` call `L40bbea` (1147). All three with `HX`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.IO (rip_addr)

/-- **After the hit count** (683 / 519 / 1147): slot `0x74` = the number of touched cells,
slot `0x08` = `rax` = `MASH(longcode, k)`. -/
structure HX (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (ntC P st V0.w3 split).2.2.size
  crel : CR P V0 V (ntC P st V0.w3 split)
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 (mash st.longcode (ntC P st V0.w3 split).2.2.size)
  s74 : V.fr .s74 = ((ntC P st V0.w3 split).2.2.size : Int)
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (mash st.longcode (ntC P st V0.w3 split).2.2.size)

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
theorem nh_510 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV)
    (s : MachineData) (hX : OX t P st split V0 V s)
    (hcode : BitVec.ofInt 64 (V0.fr .s28) = BitVec.ofNat 64 st.longcode)
    (hlc : st.longcode < 2 ^ 31) (hT : (ntC P st V0.w3 split).2.2.size < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      ∃ x74 x08, HX t P st split V0 { V with fr := setF (setF V.fr .s74 x74) .s08 x08 } m.data ∧
        ((m.pc = refineSgProg.toExecutable.addrOf (min 683 1555) ∧
            (ntC P st V0.w3 split).2.2.size = 0) ∨
          (m.pc = refineSgProg.toExecutable.addrOf (min 519 1555) ∧
            (ntC P st V0.w3 split).2.2.size = 1) ∨
          (m.pc = refineSgProg.toExecutable.addrOf (min 1147 1555) ∧
            1 < (ntC P st V0.w3 split).2.2.size)))
      ⟨s, refineSgProg.toExecutable.addrOf 510⟩ := by
  have hC := hX.nc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  generalize hk : (ntC P st V0.w3 split).2.2.size = k at hT
  have hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 k := by rw [hX.r8, hk]
  have e28 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s28.width (V.fr .s28))) =
      BitVec.ofNat 64 st.longcode := by
    rw [show RSF.s28.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hC.fr28]; exact hcode
  obtain ⟨F28, h28⟩ := fr_load hm .s28
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h28 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e28]
  obtain ⟨F74, h74⟩ := fr_load hm .s74
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h74 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 116) = 116#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX1 : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s74 hX1
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 116) = 116#64 from rfl]; rfl) rfl
  clear hX1
  obtain ⟨F08, h08⟩ := fr_load hm1 .s08
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq h08 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX2 : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s08 hX2
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX2
  sym =>
  kstep 1
  tactic =>
  rename_i x5 _ x3 _ x2 _ xc _
  have hr8n : s.regs.r8.toBitVec.toNat = k := by
    rw [hr8, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hr8u : s.regs.r8.toNat = k := hr8n
  have hk64 : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlc64 : (BitVec.ofNat 64 st.longcode).toNat = st.longcode := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx2 : BitVec.setWidth 64 x2 = BitVec.ofNat 64 (mash st.longcode k) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, hr8n, hk64, hlc64,
      ofNat_toNat_bv, BitVec.ofNat_toNat]
    rw [BitVec.add_comm]; exact pk_mash_bv _ _ hlc hT
  have hfl := pk_sub_flags k 1 hT (by omega)
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = decide (k = 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, hr8n, hk64]
    exact hfl.2.2
  have hs : sf.sf = decide (k < 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, hr8n, hk64]
    exact hfl.1
  have ho : sf.of = false := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, hr8n, hk64]
    exact hfl.2.1
  clear hsf
  have hfr : FrOk t P (setF (setF V.fr .s74 (BitVec.ofNat 32 s.regs.r8.toNat).toInt) .s08
      (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.setWidth 64 x2).toNat).toNat).toInt) :=
    frOk_set (frOk_set hC.at_.fr (by decide) _) (by decide) _
  have hH : ∀ md : MachineData, md.df = s.df → md.rom = s.rom → md.regs.rsp = s.regs.rsp →
      md.regs.r15 = s.regs.r15 → md.regs.r12 = s.regs.r12 → md.regs.r11 = s.regs.r11 →
      md.regs.r14 = s.regs.r14 → md.regs.r10 = s.regs.r10 → md.regs.rbx = s.regs.rbx →
      md.regs.r13 = s.regs.r13 → md.regs.r9 = s.regs.r9 → md.regs.r8 = s.regs.r8 →
      md.regs.rax.toBitVec = BitVec.setWidth 64 x2 → md.dmem = dm2 →
      HX t P st split V0 { V with fr := setF (setF V.fr .s74 (BitVec.ofNat 32 s.regs.r8.toNat).toInt) .s08 (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.setWidth 64 x2).toNat).toNat).toInt } md := by
    intro md e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    refine ⟨NC.store hC e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 (by rw [e14]; exact hm2)
      (by rw [e14]; exact hab2) hfr rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp only [setF]; rfl) (by simp only [setF]; rfl) (by simp only [setF]; rfl)
      (by simp only [setF]; rfl), by rw [e12]; exact hX.r8, hX.crel, ?_, ?_, ?_⟩
    · simp only [setF_self, BitVec.ofInt_toInt, ofNat_toNat_bv]
      rw [hx2, hk]
    · simp only [setF_ne _ _ (show RSF.s74 ≠ RSF.s08 by decide), setF_self]
      rw [hr8u, hk, toInt_ofNat32 hT]
    · rw [e13, hx2, hk]
  sym =>
  kstep 1
  tactic =>
  by_cases h1 : 1 < k
  · simp only [hz, hs, ho, decide_eq_false (show ¬ k = 1 by omega),
      decide_eq_false (show ¬ k < 1 by omega), Bool.not_false, Bool.true_and, beq_self_eq_true,
      ↓reduceIte]
    exact .done _ ⟨_, _, hH _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      Or.inr (Or.inr ⟨rfl, h1⟩)⟩
  · rcases (show k = 0 ∨ k = 1 by omega) with h0 | h0
    · subst h0
      simp (config := { decide := true }) only [hz, hs, ho, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      simp (config := { decide := true }) only [hz, ↓reduceIte]
      exact .done _ ⟨_, _, hH _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        Or.inl ⟨by first | rfl | trivial, by first | rfl | trivial⟩⟩
    · subst h0
      simp (config := { decide := true }) only [hz, hs, ho, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      simp (config := { decide := true }) only [hz, ↓reduceIte]
      exact .done _ ⟨_, _, hH _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        Or.inr (Or.inl ⟨by first | rfl | trivial, by first | rfl | trivial⟩)⟩

end
end Track4.Sp.Fn.RefineSg
