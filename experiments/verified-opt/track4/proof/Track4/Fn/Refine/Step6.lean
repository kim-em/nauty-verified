import Track4.Fn.Refine.Step5

/-!
# `refine`'s step: the loop `L407f20` around the `bit[]` load
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF setF_self setF_ne NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt)

theorem sp_ws_add {m : Mem 64} {P : RP} {W : BV} (h : m =⋆ Body P W) (habs : Absent bitTbl 512 m)
    {v : Nat} (hi : v / 64 < P.M) (a : BitVec 64) (ha : a = cellAddr 8 P.pS (v / 64)) (x : Int)
    (hx : x = (W.ws (v / 64) ||| bitAt (v % 64)).toInt) :
    (m.storeInt a 8 x =⋆ Body P { W with ws := addW W.ws v }) ∧
      Absent bitTbl 512 (m.storeInt a 8 x) := by
  subst ha hx
  obtain ⟨F, hF⟩ := ws_load h hi
  refine ⟨?_, habs.store hF (Int.toBytes_length _ _) _⟩
  have := ws_store h hi (W.ws (v / 64) ||| bitAt (v % 64))
  have e : (fun w => if w = v / 64 then W.ws (v / 64) ||| bitAt (v % 64) else W.ws w) =
      addW W.ws v := by
    funext w; by_cases hw : w = v / 64 <;> simp [addW, hw]
  rw [e] at this; exact this

theorem sp_ofNat_add1 (k : Nat) : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem sp_ca4' (p : BitVec 64) (j : Nat) (hj : j < 2 ^ 62) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) = cellAddr 4 p j := by
  rw [sp_i4 hj, cellAddr]

theorem sp_ca_mul (p : BitVec 64) (k j : Nat) :
    p + BitVec.ofNat 64 j * BitVec.ofInt 64 ((k : Nat) : Int) = cellAddr k p j := by
  rw [cellAddr, BitVec.ofInt_natCast, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem sp_or_val (ws : Nat → BitVec 64) (i : Nat) (x : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (words ws i))) ||| x = ws i ||| x := by
  rw [words, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem sp_lea_m1 (x : BitVec 64) (k : Nat) (hx : x = BitVec.ofNat 64 (k + 1)) :
    BitVec.ofNat 32 ((BitVec.setWidth 64 (BitVec.setWidth 32
      (x + BitVec.ofInt 64 (Int64.toInt (-1))))).toNat >>> 0) = BitVec.ofNat 32 k := by
  have e1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := rfl
  rw [Nat.shiftRight_zero, lp_sw32', e1, BitVec.setWidth_add _ _ (by omega), hx, sp_sw6432,
    show BitVec.setWidth 32 (-1#64) = -1#32 from rfl, BitVec.ofNat_add, BitVec.add_assoc,
    show (BitVec.ofNat 32 1) + -1#32 = 0#32 from rfl, BitVec.add_zero]

theorem sp_lea_m1' (x : BitVec 64) (k : Nat) (hx : x = BitVec.ofNat 64 (k + 1)) (hk : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (x + BitVec.ofInt 64 (Int64.toInt (-1)))) =
      BitVec.ofNat 64 k := by
  have e1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := rfl
  rw [e1, BitVec.setWidth_add _ _ (by omega), hx, sp_sw6432,
    show BitVec.setWidth 32 (-1#64) = -1#32 from rfl, BitVec.ofNat_add, BitVec.add_assoc,
    show (BitVec.ofNat 32 1) + -1#32 = 0#32 from rfl, BitVec.add_zero, sp_zext32 hk]

theorem sp_r12lo (x : BitVec 64) (a : Nat) (hx : x = BitVec.ofNat 64 a) :
    BitVec.ofNat 32 (x.toNat >>> 0) = BitVec.ofNat 32 a := by
  subst hx; rw [Nat.shiftRight_zero, lp_sw32]

theorem sp_ca8' (p : BitVec 64) (j : Nat) (hj : j < 2 ^ 62) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) = cellAddr 8 p j := by
  rw [toInt_ofNat64 (by omega)]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- Index 114 to the `bit[]` load: `lab[k]`, its word and bit. -/
theorem sp_or1 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s1 e k : Nat) (w : Nat → BitVec 64) (s : MachineData) (hF : Fixed t P ctx)
    (hrep : Rep P V st) (hsti : StI P st) (hen : e < P.n) (h : sp_Or t P st V s1 e k w s) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf 120 ∧
        sp_O120 t P st V s1 e k w st'.data)
      ⟨s, refineProg.toExecutable.addrOf 114⟩ := by
  have hn := hF.nlt
  have hkn : k < P.n := by have := h.ke; omega
  have hlk := hsti.labSmall k hkn
  obtain ⟨F1, h1⟩ := lab_load h.mem hkn
  have hl : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 ((sp_W V s1 st.longcode e w).lab k))) =
      BitVec.ofNat 32 st.lab[k]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]
    show BitVec.ofInt 32 (V.lab k) = _
    rw [hrep.lab k hkn, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr
    try sp_nz
    first | (rw [h.rcx, h.rbp, sp_ca_mul])
  case h_len => exact Int.toBytes_length _ _
  kstep 4
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, ofNat_toNat_bv,
    Kraken.Effects.All]
  intros
  first | (refine lp_ckpt fun s2 hs2 => ?_)
  have hrbp : s2.regs.rbp.toBitVec = BitVec.ofNat 64 (k + 1) := by
    subst hs2; sp_nz
    first | (rw [h.rbp, BitVec.add_comm, sp_ofNat_add1])
  have hrdx : s2.regs.rdx.toBitVec = BitVec.ofNat 64 (st.lab[k]! % 64) := by
    subst hs2; sp_nz
    first
      | (rw [hl, and63_ofNat32, sp_zext32 (by omega)]; apply BitVec.eq_of_toNat_eq;
         simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_zero, Nat.zero_mod];
         omega)
  have hrax : s2.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (st.lab[k]! / 64) := by
    subst hs2; sp_nz
    first
      | (rw [hl, lp_sw32', lp_sw32', sar6_ofNat32 (by omega)]; apply BitVec.eq_of_toNat_eq;
         simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega)
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = s.dmem ∧
      s2.regs.rcx = s.regs.rcx ∧ s2.regs.rbx = s.regs.rbx ∧ s2.regs.r12 = s.regs.r12 ∧
      s2.regs.r13 = s.regs.r13 ∧ s2.regs.r14 = s.regs.r14 ∧ s2.regs.r15 = s.regs.r15 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  refine .done _ ⟨rfl, ⟨⟨by rw [e2.1]; exact h.mach.rsp, by rw [e2.2.1]; exact h.mach.df,
    by rw [e2.2.2.1]; exact h.mach.rom, by rw [e2.2.2.2.1]; exact h.mach.absent⟩,
    by rw [e2.2.2.2.1]; exact h.mem, h.ws, by rw [e2.2.2.2.2.1]; exact h.rcx, hrbp, hrdx, hrax,
    ⟨by rw [e2.2.2.2.2.2.1]; exact h.keep.rbx, by rw [e2.2.2.2.2.2.2.1]; exact h.keep.r12,
      by rw [e2.2.2.2.2.2.2.2.1]; exact h.keep.r13, by rw [e2.2.2.2.2.2.2.2.2.1]; exact h.keep.r14,
      by rw [e2.2.2.2.2.2.2.2.2.2]; exact h.keep.r15⟩,
    h.le, h.ke⟩⟩

/-- The loop's exit (index 126): `workset` holds `lab[split1 .. e]`. -/
structure sp_O126 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 e : Nat)
    (w : Nat → BitVec 64) (s : MachineData) : Prop where
  mach : Mach t P s
  mem : s.dmem =⋆ Body P (sp_W V s1 st.longcode e w)
  ws : SetRep w P.M (Hex.GraphIso.Nauty.worksetOf P.n st.lab s1 e)
  keep : sp_K5 P s1 e s

/-- At index 123, after `ADDELEMENT(workset, lab[k])`. -/
structure sp_O123 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 e k : Nat)
    (w : Nat → BitVec 64) (s : MachineData) : Prop where
  mach : Mach t P s
  mem : s.dmem =⋆ Body P (sp_W V s1 st.longcode e w)
  ws : SetRep w P.M (sp_wsPart P.n st.lab s1 (k + 1))
  rcx : s.regs.rcx.toBitVec = P.pl
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (k + 1)
  keep : sp_K5 P s1 e s
  le : s1 ≤ k
  ke : k ≤ e

set_option maxHeartbeats 4000000 in
/-- Index 122: `workset[lab[k] / 64] |= bit[lab[k] % 64]`. -/
theorem sp_or2 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s1 e k : Nat) (w : Nat → BitVec 64) (s : MachineData) (hF : Fixed t P ctx)
    (hsti : StI P st) (hen : e < P.n) (h : sp_O122 t P st V s1 e k w s) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf 123 ∧
        sp_O123 t P st V s1 e k (addW w st.lab[k]!) st'.data)
      ⟨s, refineProg.toExecutable.addrOf 122⟩ := by
  have hn := hF.nlt
  have hkn : k < P.n := by have := h.ke; omega
  have hlk := hsti.labSmall k hkn
  have hiM : st.lab[k]! / 64 < P.M := by
    have := hF.nM; have := hsti.labSmall k hkn; omega
  obtain ⟨F1, h1⟩ := ws_load h.mem hiM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr
    try sp_nz
    first | (rw [h.keep.r13, h.rax, sp_ca_mul])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr
    try sp_nz
    first | (rw [h.keep.r13, h.rax, sp_ca_mul])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [h.keep.r13, h.rax, sp_ca_mul, sp_or_val, h.rdx]
  have hm2 := sp_ws_add h.mem h.mach.absent hiM _ rfl _ rfl
  generalize Mem.storeInt s.dmem (cellAddr 8 P.pS (st.lab[k]! / 64)) 8
    ((sp_W V s1 st.longcode e w).ws (st.lab[k]! / 64) ||| bitAt (st.lab[k]! % 64)).toInt = dm at hm2 ⊢
  refine lp_ckpt fun s' hs' => ?_
  have e1 : s'.regs = s.regs ∧ s'.dmem = dm ∧ s'.df = s.df ∧ s'.rom = s.rom := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hs'
  obtain ⟨er, ed, edf, erom⟩ := e1
  have hws : SetRep (addW w st.lab[k]!) P.M (sp_wsPart P.n st.lab s1 (k + 1)) := by
    rw [sp_wsPart_succ _ _ h.le]; exact setRep_addW h.ws hlk
  exact .done _ ⟨rfl, ⟨by rw [er]; exact h.mach.rsp, by rw [edf]; exact h.mach.df,
    by rw [erom]; exact h.mach.rom, by rw [ed]; exact hm2.2⟩, by rw [ed]; exact hm2.1, hws,
    by rw [er]; exact h.rcx, by rw [er]; exact h.rbp,
    ⟨by rw [er]; exact h.keep.rbx, by rw [er]; exact h.keep.r12, by rw [er]; exact h.keep.r13,
      by rw [er]; exact h.keep.r14, by rw [er]; exact h.keep.r15⟩, h.le, h.ke⟩

set_option maxHeartbeats 4000000 in
/-- Indices 123 to 125: `k + 1 <= e`, back to `L407f20` or out. -/
theorem sp_or3 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 e k : Nat)
    (w : Nat → BitVec 64) (s : MachineData) (hn : P.n < 1073741824) (hen : e < P.n)
    (hlt : s1 < e) (h : sp_O123 t P st V s1 e k w s) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => (st'.pc = refineProg.toExecutable.addrOf 114 ∧ k < e ∧
          sp_Or t P st V s1 e (k + 1) w st'.data) ∨
        (st'.pc = refineProg.toExecutable.addrOf 126 ∧ k = e ∧
          sp_O126 t P st V s1 e w st'.data))
      ⟨s, refineProg.toExecutable.addrOf 123⟩ := by
  have hke := h.ke
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_toInt_mul, ofNat_toNat_bv,
    ofInt_disp_zero, BitVec.add_zero]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, sp_lea_m1' _ _ h.rbp (by omega)]
  sym =>
  kstep 1
  tactic =>
  refine lp_ckpt fun s2 hs2 => ?_
  have hfl := sp_sub_flags (e - 1) k (by omega) (by omega)
  have hsf : s2.status.sf = decide (e - 1 < k) := by
    subst hs2
    sp_nz
    first | (rw [sp_r12lo _ _ h.keep.r12, sp_r12lo _ _ rfl]; exact hfl.1)
  have hof : s2.status.of = false := by
    subst hs2
    sp_nz
    first | (rw [sp_r12lo _ _ h.keep.r12, sp_r12lo _ _ rfl]; exact hfl.2.1)
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = s.dmem ∧
      s2.regs.rcx = s.regs.rcx ∧ s2.regs.rbp = s.regs.rbp ∧
      s2.regs.rbx = s.regs.rbx ∧ s2.regs.r12 = s.regs.r12 ∧
      s2.regs.r13 = s.regs.r13 ∧ s2.regs.r14 = s.regs.r14 ∧ s2.regs.r15 = s.regs.r15 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨e1, e2, e3, e4, e5, e6, e8, e9, e10, e11, e12⟩ := e2
  have hK : sp_K5 P s1 e s2 := ⟨by rw [e8]; exact h.keep.rbx, by rw [e9]; exact h.keep.r12,
    by rw [e10]; exact h.keep.r13, by rw [e11]; exact h.keep.r14, by rw [e12]; exact h.keep.r15⟩
  have hM2 : Mach t P s2 := ⟨by rw [e1]; exact h.mach.rsp, by rw [e2]; exact h.mach.df,
    by rw [e3]; exact h.mach.rom, by rw [e4]; exact h.mach.absent⟩
  have hmem : s2.dmem =⋆ Body P (sp_W V s1 st.longcode e w) := by rw [e4]; exact h.mem
  by_cases hk : k < e
  · rw [decide_eq_false (by omega)] at hsf
    sym => kstep 1; tactic =>
    simp only [hsf, hof, show (false == false) = true from rfl, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, hk, hM2, hmem, h.ws, by rw [e5]; exact h.rcx,
      by rw [e6]; exact h.rbp, hK, by have := h.le; omega, hk⟩)
  · rw [decide_eq_true (by omega)] at hsf
    have hke : k = e := by omega
    sym => kstep 1; tactic =>
    simp only [hsf, hof, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine .done _ (Or.inr ⟨rfl, hke, hM2, hmem, ?_, hK⟩)
    rw [← sp_wsPart_end, ← hke]; exact h.ws

end A

end Track4.Fn.RefineP
