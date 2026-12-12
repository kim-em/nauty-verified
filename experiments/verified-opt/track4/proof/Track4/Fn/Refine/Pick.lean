import Track4.Fn.Refine.Loop
import Track4.Fn.DenseNextelement
import NautyVerified.Spec.VSet

/-!
# `refine`'s loop guard: `L407e5b` (`pickSplit`)

`ISELEMENT(active, hint)` (index 66 to 75): on to `L407e81` with `split1 = hint`; otherwise
`nextelement(active, m, hint)` (`L4086a7`) and, if that finds nothing, `nextelement(active, m, -1)`;
a found element goes to `L4086c5` (its word of `active` and `bit[split1 % 64]`), then
`L407e81`; nothing found, `rax = *numcells` and `L40871a`.

The blocks here are on `refineProg`; `PickSeg.lean` puts them together with `nextelement`'s
contract in the dense program.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open Track4.RefineC (StackArgs)
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open NautyVerified.Proofs.Nextelement (InSet NextSpec)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

/-! ## `pickSplit` from `nextelement`'s results -/

theorem pk_hrep {n M : Nat} {aw : Nat → BitVec 64} {s : VSet n} (h : SetRep aw M s) :
    ∀ v, s.mem v = decide (InSet aw M v) := by
  intro v
  by_cases hv : v < 64 * M
  · rw [← h.2 v hv]; simp [SetwordsMem, InSet, hv]
  · rw [Hex.GraphIso.Nauty.VSet.mem_of_ge (by have := h.1; omega)]; simp [InSet, hv]

/-- nauty's result determines `VSet.nextElem` (as `nextElem_of_nextSpec` in the Clight proof). -/
theorem pk_nextElem {nv : Nat} {s : VSet nv} {ws : Nat → BitVec 64}
    {n : Nat} (hrep : ∀ v, s.mem v = decide (InSet ws n v)) (hnv : nv ≤ 64 * n)
    {pos : Option Nat} {r : Int} (h : NextSpec ws n (NautyVerified.Spec.posOf pos) r) :
    s.nextElem pos = if r = -1 then none else some r.toNat := by
  rcases h with ⟨rfl, hnone⟩ | ⟨v, rfl, hv, hin, hmin⟩
  · rw [ite_eq_left rfl]
    exact NautyVerified.Spec.nextElem_eq_none hrep hnv
      (fun u hu1 _ => by simpa using hnone u hu1)
  · rw [ite_eq_right (by omega)]
    rw [NautyVerified.Spec.nextElem_eq_some hrep ⟨hv, by simpa using hin,
      fun u hu1 hu2 => by simpa using hmin u hu1 hu2⟩]
    simp

theorem pk_sw3264 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega

theorem pk_pick_mem {n : Nat} {s : VSet n} {hint : Nat} (h : s.mem hint = true) :
    Hex.GraphIso.Nauty.pickSplit s hint = some hint := by
  simp [Hex.GraphIso.Nauty.pickSplit, h]

theorem pk_pick_first {n M : Nat} {aw : Nat → BitVec 64} {s : VSet n} {hint : Nat} {r : Int}
    (hrep : SetRep aw M s) (hm : s.mem hint = false) (h1 : NextSpec aw M hint r)
    (hr : r ≠ -1) : Hex.GraphIso.Nauty.pickSplit s hint = some r.toNat := by
  have e := pk_nextElem (pk_hrep hrep) hrep.1
    (pos := some hint) h1
  simp only [Hex.GraphIso.Nauty.pickSplit, hm, Bool.false_eq_true, ↓reduceIte, e, hr]

theorem pk_pick_second {n M : Nat} {aw : Nat → BitVec 64} {s : VSet n} {hint : Nat} {r : Int}
    (hrep : SetRep aw M s) (hm : s.mem hint = false) (h1 : NextSpec aw M hint (-1))
    (h2 : NextSpec aw M (-1) r) :
    Hex.GraphIso.Nauty.pickSplit s hint = if r = -1 then none else some r.toNat := by
  have e1 := pk_nextElem (pk_hrep hrep) hrep.1
    (pos := some hint) h1
  have e2 := pk_nextElem (pk_hrep hrep) hrep.1
    (pos := none) h2
  simp only [Hex.GraphIso.Nauty.pickSplit, hm, Bool.false_eq_true, ↓reduceIte, e1, e2]

/-- `nextelement`'s result is `-1` or a member below `64 m`. -/
theorem pk_next_range {aw : Nat → BitVec 64} {M : Nat} {pos r : Int} (h : NextSpec aw M pos r)
    (hp : -1 ≤ pos) : r = -1 ∨ (0 ≤ r ∧ r < 64 * M ∧ InSet aw M r.toNat) := by
  rcases h with ⟨rfl, -⟩ | ⟨v, rfl, hv, hin, -⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨by omega, by have := hin.1; omega, by simpa using hin⟩

/-! ## Memory around the calls -/

/-- The body but the return-address slot `r - 256` and `active`. -/
def PkR (P : RP) (V : BV) : Mem 64 → Prop :=
  Owned 24 (P.r - 280#64) ⋆ sepList (((items P V).eraseIdx 0).eraseIdx 7)

theorem pk_body_eq (P : RP) (V : BV) :
    Body P V = Owned 8 (P.r - 256#64) ⋆ (CellsAt 8 P.pact (words V.aw) P.M ⋆ PkR P V) := by
  rw [body_focus P V 0 (by decide)]
  have e1 : rest P V 0 = CellsAt 8 P.pact (words V.aw) P.M ⋆
      sepList (((items P V).eraseIdx 0).eraseIdx 7) :=
    sepList_focus _ 7 (by simp [items])
  have e0 : (items P V)[0]'(by simp [items]) = Owned 32 (P.r - 280#64) := rfl
  rw [e1, e0, show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show P.r - 280#64 + BitVec.ofNat 64 24 = P.r - 256#64 by bv_omega]
  unfold PkR; ac_rfl

/-- The pointer `active` among the stack arguments (`rsp + 0x100` in the body). -/
theorem pk_pact_load {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr P.pact)).At (P.r + 8#64)) ⋆ F := by
  have h14 := body_get h 14 (by decide)
  rw [lp_stack_eq, StackArgs] at h14
  refine ⟨cell 8 (P.r + 16#64) (ptr P.pcode) ⋆ StackInt (P.r + 24#64) P.M ⋆
    StackInt (P.r + 32#64) P.n ⋆ rest P V 14, ?_⟩
  have e2 : cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 24) P.M ⋆ StackInt (P.r + 32) P.n ⋆ rest P V 14 =
      cell 8 (P.r + 8#64) (ptr P.pact) ⋆ (cell 8 (P.r + 16#64) (ptr P.pcode) ⋆
        StackInt (P.r + 24#64) P.M ⋆ StackInt (P.r + 32#64) P.n ⋆ rest P V 14) := by
    ac_rfl
  rw [e2] at h14; exact h14

/-- Back from a call: the return-address slot owned again, the body. -/
theorem pk_pop {m : Mem 64} {P : RP} {V : BV}
    (h : m =⋆ Owned 8 (P.r - 256#64) ⋆ (Reserve 0 (P.r - 256#64) ⋆
      (Fn.WordsAt P.pact V.aw P.M ⋆ PkR P V))) : m =⋆ Body P V := by
  rw [Reserve, Owned.zero, emp_sep, wordsAt_eq] at h
  rw [pk_body_eq]; exact h

/-! ## Values -/

theorem pk_ptr (p : BitVec 64) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr p))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem pk_word (w : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 w.toInt)) = w := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

theorem pk_sar6 {x : Nat} (hx : x < 2147483648) :
    (BitVec.ofNat 32 x).sshiftRight 6 = BitVec.ofNat 32 (x / 64) := by
  rw [BitVec.sshiftRight_eq_of_msb_false (by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem pk_lea8 {a : BitVec 64} {q : Nat} (hq : q < 2 ^ 40) :
    a + BitVec.ofInt 64 ((BitVec.ofNat 64 q).toInt * ((8 : Nat) : Int)) = cellAddr 8 a q := by
  rw [toInt_ofNat64 (by omega)]
  have e : ((q : Int) * ((8 : Nat) : Int)) = ((8 * q : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]

theorem pk_msb32 (x : BitVec 32) : x.msb = decide (x.toInt < 0) := by
  rw [BitVec.msb_eq_decide]
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  by_cases h : 2 ^ 31 ≤ x.toNat
  · simp only [h, decide_true]
    split <;> simp <;> omega
  · simp only [h, decide_false]
    split <;> simp <;> omega

/-! ## The blocks -/

/-- Where the head (66 to 75) goes, at the addresses `A`. -/
def PKH (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (A : Nat → Int64)
    (st' : MachineState) : Prop :=
  (st'.pc = A 76 ∧ st.active.mem st.hint = true ∧ At t P V st'.data ∧
    st'.data.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 st.hint ∧
    st'.data.regs.rdx.toBitVec = cellAddr 8 P.pact (st.hint / 64) ∧
    st'.data.regs.rcx.toBitVec = V.aw (st.hint / 64) ∧
    st'.data.regs.rax.toBitVec = bitAt (st.hint % 64) ∧
    st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) ∨
  (st'.pc = A 627 ∧ st.active.mem st.hint = false ∧ At t P V st'.data ∧
    st'.data.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 st.hint ∧
    st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L407e5b`: `ISELEMENT(active, hint)`. -/
theorem pk_head (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s : MachineData) (hF : Fixed t P ctx) (hH : Head t P st V s) :
    Eventually (step1 refineProg.toExecutable)
      (PKH t P st V fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 66⟩ := by
  have hat := hH.at_
  have hrsp := hat.mach.rsp
  have hh := hH.sti.hint
  have hq : st.hint / 64 < P.M := by have := hF.nM; omega
  have hh31 : st.hint < 2147483648 := by have := hF.nlt; omega
  obtain ⟨F1, h1⟩ := fr_load hat.mem .s70
  obtain ⟨F2, h2⟩ := pk_pact_load hat.mem
  obtain ⟨F3, h3⟩ := aw_load hat.mem hq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  refine lp_ckpt fun s1 hs1 => ?_
  have hrdx : s1.regs.rdx.toBitVec = cellAddr 8 P.pact (st.hint / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl,
      hH.rep.hint, pk_ptr, ofNat_toNat_bv, BitVec.setWidth_eq, ofNat_toNat_shr0, lp_sw32',
      address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero,
      lp_sw32, pk_sar6 hh31, lp_sext (show st.hint / 64 < 2147483648 by omega)]
    first | exact pk_lea8 (by omega)
  have hr14 : s1.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 st.hint := by
    subst hs1
    simp (config := { zetaDelta := true }) only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl,
      hH.rep.hint, pk_sw3264]
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = s.dmem ∧
      s1.regs.r15 = s.regs.r15 ∧ s1.regs.rax = s.regs.rax := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (e1.2.2.2.1 ▸ h3) ?_
    kaddr; first | exact hrdx | (rw [hrdx])
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  refine lp_ckpt fun s2 hs2 => ?_
  have hrcx : s2.regs.rcx.toBitVec = V.aw (st.hint / 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [words, pk_word]
  have hj : st.hint % 64 < 64 := Nat.mod_lt _ (by decide)
  have hzf : s2.status.zf = !(V.aw (st.hint / 64)).getMsbD (st.hint % 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [words, pk_word, e1.2.2.2.2.2, hH.rax,
      ofNat_toNat_shr0', ofNat_toNat_bv]
    exact Iso.and_bitAt hj
  have e2 : s2.regs.rsp = s1.regs.rsp ∧ s2.df = s1.df ∧ s2.rom = s1.rom ∧ s2.dmem = s1.dmem ∧
      s2.regs.r15 = s1.regs.r15 ∧ s2.regs.rax = s1.regs.rax ∧ s2.regs.rdx = s1.regs.rdx ∧
      s2.regs.r14 = s1.regs.r14 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  have hmem : st.active.mem st.hint = (V.aw (st.hint / 64)).getMsbD (st.hint % 64) :=
    (hH.rep.act.2 st.hint (by have := hF.nM; omega)).symm
  have hat2 : At t P V s2 :=
    ⟨⟨by rw [e2.1, e1.1]; exact hrsp, by rw [e2.2.1, e1.2.1]; exact hat.mach.df,
      by rw [e2.2.2.1, e1.2.2.1]; exact hat.mach.rom,
      by rw [e2.2.2.2.1, e1.2.2.2.1]; exact hat.mach.absent⟩,
      hat.fr, by rw [e2.2.2.2.1, e1.2.2.2.1]; exact hat.mem⟩
  have hr15 : s2.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1) := by
    rw [e2.2.2.2.2.1, e1.2.2.2.2.1]; exact hH.r15
  have hr14' : s2.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 st.hint := by
    rw [e2.2.2.2.2.2.2.2]; exact hr14
  cases hb : (V.aw (st.hint / 64)).getMsbD (st.hint % 64)
  · rw [hb] at hzf hmem
    sym => kstep 1; tactic =>
    simp only [hzf, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨rfl, hmem, hat2, hr14', hr15⟩)
  · rw [hb] at hzf hmem
    sym => kstep 1; tactic =>
    simp only [hzf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inl ⟨rfl, hmem, hat2, hr14', by rw [e2.2.2.2.2.2.2.1]; exact hrdx, hrcx,
      by rw [e2.2.2.2.2.2.1, e1.2.2.2.2.2]; exact hH.rax, hr15⟩)

end A

end Track4.Fn.RefineP
