import Track4.Sp.Fn.Nauty.Seg3
import Track4.Sp.Fn.Nauty.Dyn
import Track4.Sp.Fn.Nauty.BackDefs

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn
open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- A pointer static, loaded. -/
theorem st_q8 (p : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr p))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl]; simp [ptr]

/-- The 4-byte store to `stats->invarsuclevel`. -/
theorem st_store4 {m : Mem 64} {sb : BitVec 64} {sv : StatsF → Int} {F : Mem 64 → Prop}
    (h : m =⋆ (statsR sb).At sv ⋆ F) {a : BitVec 64} (ha : a = (statsR sb).addr .invarsuclevel)
    (v : Int) : Mem.storeInt m a 4 v =⋆ (statsR sb).At (setF sv .invarsuclevel v) ⋆ F := by
  subst ha; exact (statsR sb).store h .invarsuclevel v

/-- 16 bytes are their two halves. -/
theorem st_split16 (w : Int) :
    Int.toBytes 16 w = Int.toBytes 8 (Int.ofBytes ((Int.toBytes 16 w).take 8)) ++
      Int.toBytes 8 (Int.ofBytes ((Int.toBytes 16 w).drop 8)) := by
  have hl := Int.toBytes_length 16 w
  have e1 := Int.toBytes_ofBytes_all ((Int.toBytes 16 w).take 8)
  have e2 := Int.toBytes_ofBytes_all ((Int.toBytes 16 w).drop 8)
  rw [show ((Int.toBytes 16 w).take 8).length = 8 by simp [hl]] at e1
  rw [show ((Int.toBytes 16 w).drop 8).length = 8 by simp [hl]] at e2
  rw [e1, e2, List.take_append_drop]

/-- The 16-byte store to `stats->invapplics`, `stats->invsuccesses`. -/
theorem st_store16 {m : Mem 64} {sb : BitVec 64} {sv : StatsF → Int} {F : Mem 64 → Prop}
    (h : m =⋆ (statsR sb).At sv ⋆ F) {a : BitVec 64} (ha : a = (statsR sb).addr .invapplics)
    (w : Int) : Mem.storeInt m a 16 w =⋆ (statsR sb).At (setF (setF sv .invapplics
      (Int.ofBytes ((Int.toBytes 16 w).take 8))) .invsuccesses
      (Int.ofBytes ((Int.toBytes 16 w).drop 8))) ⋆ F := by
  subst ha
  exact pair_store (statsR sb) h (f := .invapplics) (g := .invsuccesses) (by decide) rfl rfl
    (by simp only [statsR]; rw [BitVec.add_assoc]; rfl) w _ _ (st_split16 w)

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- Indices 654 to 664: `stats->invarsuclevel`, `invapplics`, `invsuccesses` from nauty.c's
statics (`invarsuclevel` is `0` when it is `NAUTY_INFINITY`). -/
theorem st654 (s : MachineData) (b : NautyF → Int) (sv : StatsF → Int) (X : Mem 64 → Prop)
    (sb : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((statsR sb).At sv ⋆ X)) (hbs : b .stats = ptr sb) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 664 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.regs.r9 = s.regs.r9 ∧
      ∃ sv', (∀ f, f ≠ .invarsuclevel → f ≠ .invapplics → f ≠ .invsuccesses → sv' f = sv f) ∧
        (st.data.dmem =⋆ nautyR.At b ⋆ ((statsR sb).At sv' ⋆ X))) ⟨s, A 654⟩ := by
  have h1 := nautyR.load hm .invarsuclevel
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h2 := nautyR.load hm .invapplics
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h3 := nautyR.load hm .invsuccesses
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i vs
  clear_value vs
  sym =>
  kstep 1
  tactic =>
  have h4 := nautyR.load hm .stats
  rw [hbs] at h4
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h4 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.stats = 8 from rfl, st_q8]
  have hm1 := sep_swap hm
  have h5 := (statsR sb).load hm1 .invarsuclevel
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h5 ?_
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofInt_zero64, BitVec.add_zero, statsR, StatsF.off]
    rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
  obtain ⟨v5, hm2⟩ : ∃ v, dm =⋆ (statsR sb).At (setF sv .invarsuclevel v) ⋆ (nautyR.At b ⋆ X) :=
    ⟨_, by
      rw [← hdm]
      refine st_store4 hm1 ?_ _
      simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ofInt_zero64, BitVec.add_zero, statsR, StatsF.off]
      rfl⟩
  clear hdm
  have h6 := pair_load (statsR sb) hm2 (f := .invapplics) (g := .invsuccesses) (by decide) rfl rfl
    (by simp only [statsR]; rw [BitVec.add_assoc]; rfl)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h6 ?_
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofInt_zero64, BitVec.add_zero, statsR, StatsF.off]
    rfl
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  kstep 0
  tactic =>
  generalize hdm2 : Mem.storeInt dm _ 16 _ = dm2
  obtain ⟨w, hm3⟩ : ∃ w, dm2 =⋆ (statsR sb).At (setF (setF (setF sv .invarsuclevel v5) .invapplics
      (Int.ofBytes ((Int.toBytes 16 w).take 8))) .invsuccesses
      (Int.ofBytes ((Int.toBytes 16 w).drop 8))) ⋆ (nautyR.At b ⋆ X) :=
    ⟨_, by
      rw [← hdm2]
      refine st_store16 hm2 ?_ _
      simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ofInt_zero64, BitVec.add_zero, statsR, StatsF.off]
      rfl⟩
  clear hdm2
  exact .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, _,
    fun f h1 h2 h3 => by simp [setF, h1, h2, h3], sep_swap hm3⟩
end

end Track4.Sp.Fn.NautyBody
