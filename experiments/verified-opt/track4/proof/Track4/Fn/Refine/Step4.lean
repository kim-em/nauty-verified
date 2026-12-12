import Track4.Fn.Refine.Step3

/-!
# `refine`'s step: `EMPTYSET(workset)`, to `memset`'s entry

From index 103: `workset` (naugraph.c's static, `rip`-relative), gcc's guard `workset <
workset + 8 m` (the `jae` at index 106, `0x407efc`, to `L408770`, is not taken: `Fixed.pS`,
`Fixed.M0`), then `call memset(workset, 0, 8 m)`.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF setF_self setF_ne NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-- The `rip`-relative operands of the step (naugraph.c's statics), for the layout `A`. -/
structure sp_Rip (A : Nat → Int64) : Prop where
  r103 : (A 104 + 165081).toBitVec = 0x4303c8#64
  r136 : (A 137 + 164925).toBitVec = 0x4303b8#64
  r138 : (A 139 + 164894).toBitVec = 0x4303a8#64

/-! ## The body around `workset` and the return-address slot -/

/-- The body without `workset` and the callees' stack. -/
def sp_R9 (P : RP) (V : BV) : Mem 64 → Prop := sepList (((items P V).eraseIdx 9).drop 1)

theorem sp_R9_ws (P : RP) (V : BV) (x : Nat → BitVec 64) : sp_R9 P { V with ws := x } = sp_R9 P V := by
  simp only [sp_R9, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.drop]

theorem sp_own32 (r : BitVec 64) :
    Owned 32 (r - 280#64) = Owned 24 (r - 280#64) ⋆ Owned 8 (r - 256#64) := by
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show r - 280#64 + BitVec.ofNat 64 24 = r - 256#64 by bv_omega]

theorem sp_body_call (P : RP) (V : BV) : Body P V = Owned 8 (P.r - 256#64) ⋆
    (CellsAt 8 P.pS (words V.ws) P.M ⋆ (Owned 24 (P.r - 280#64) ⋆ sp_R9 P V)) := by
  rw [body_focus P V 9 (by decide)]
  have e : rest P V 9 = Owned 32 (P.r - 280#64) ⋆ sp_R9 P V := rfl
  rw [e, sp_own32]
  show CellsAt 8 P.pS (words V.ws) P.M ⋆ ((Owned 24 (P.r - 280#64) ⋆ Owned 8 (P.r - 256#64)) ⋆
    sp_R9 P V) = _
  ac_rfl

/-- At `memset`'s entry (return address `ret`): the call's arguments. -/
structure sp_Call (t : MachineData) (P : RP) (W : BV) (ret : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 256#64
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent bitTbl 512 s.dmem
  mem : s.dmem =⋆ RetCell ret s.regs.rsp.toBitVec ⋆ (Reserve 0 s.regs.rsp.toBitVec ⋆
    (CellsAt 8 P.pS (words W.ws) P.M ⋆ (Owned 24 (P.r - 280#64) ⋆ sp_R9 P W)))
  rdi : s.regs.rdi.toBitVec = P.pS
  rsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8
  rdx : s.regs.rdx.toBitVec.toNat = 8 * P.M

/-- The registers the callee keeps, as the step needs them after it. -/
structure sp_Keep (P : RP) (s1 e : Nat) (s : MachineData) : Prop where
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 e
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (e - 1)
  r13 : s.regs.r13.toBitVec = P.pS
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 s1
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 s1
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

theorem sp_ptr (p : BitVec 64) : BitVec.ofInt 64 (ptr p) = p := by
  simp [ptr]

theorem sp_cf (p : BitVec 64) (K : Nat) (hK : 0 < K) (hp : p.toNat + K < 2 ^ 64) :
    ((p - (p + BitVec.ofNat 64 K)).unsigned != p.unsigned - (p + BitVec.ofNat 64 K).unsigned) =
      true := by
  rw [bne_iff_ne, ne_eq]
  intro h
  simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt (by omega : K < 2 ^ 64), Nat.mod_eq_of_lt hp] at h
  omega

theorem sp_rip_addr (A d : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 A.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 d.toInt) =
      (A + d).toBitVec := by
  simp

theorem sp_mul1 (x : BitVec 64) : BitVec.ofInt 64 (x.toInt * ((1 : Nat) : Int)) = x := by
  rw [ofInt_toInt_mul, BitVec.ofInt_natCast, BitVec.mul_one]

/-- The `call`'s push of the return address into the callees' stack. -/
theorem sp_push {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) (habs : Absent bitTbl 512 m)
    (a : BitVec 64) (ha : a = P.r - 256#64) (ret : Int64) (v : Int) (hv : v = ret.toBitVec.toInt) :
    (m.storeInt a 8 v =⋆ RetCell ret a ⋆ (Reserve 0 a ⋆ (CellsAt 8 P.pS (words V.ws) P.M ⋆
      (Owned 24 (P.r - 280#64) ⋆ sp_R9 P V)))) ∧ Absent bitTbl 512 (m.storeInt a 8 v) := by
  subst ha hv
  rw [sp_body_call] at h
  obtain ⟨bs, hl, h⟩ := Owned.elim h
  have e : ∀ X : Mem 64 → Prop, Reserve 0 (P.r - 256#64) ⋆ X = X := fun X => by
    simp only [Reserve, Owned.zero, emp_sep]
  rw [e]
  exact ⟨Mem.storeInt_sep _ 8 _ _ m ⟨h, hl⟩ _, habs.store h hl _⟩

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- Index 103 to `memset`'s entry. -/
theorem sp_103 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s1 e : Nat) (s : MachineData) (hF : Fixed t P ctx)
    (hrip : sp_Rip fun j => refineProg.toExecutable.addrOf j)
    (h : sp_N103 t P st V s1 e s) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf 112 + -26132 ∧
        sp_Call t P (sp_V2 V s1 st.longcode e) (refineProg.toExecutable.addrOf 112) st'.data ∧
        sp_Keep P s1 e st'.data)
      ⟨s, refineProg.toExecutable.addrOf 103⟩ := by
  have hm := h.at_.mem
  have hrsp := h.at_.mach.rsp
  obtain ⟨F1, h1⟩ := nb_load hm .workset
  obtain ⟨F2, h2⟩ := fr_load hm .s28
  obtain ⟨F3, h3⟩ := fr_load hm .sb8
  have r103 := hrip.r103
  have hnS : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (naugraphR.width NaugraphF.workset)
      (P.nb NaugraphF.workset))) = P.pS := by
    rw [show naugraphR.width .workset = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hF.nbS, sp_ptr]
  have h8M : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RF.s28.width
      ((sp_V2 V s1 st.longcode e).fr RF.s28))) = BitVec.ofNat 64 (8 * P.M) := by
    rw [show RF.s28.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, h.at_.fr.m8]
  have h8M' : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RF.sb8.width
      ((sp_V2 V s1 st.longcode e).fr RF.sb8))) = BitVec.ofNat 64 (8 * P.M) := by
    rw [show RF.sb8.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, h.at_.fr.m8']
  have hpS := hF.pS
  have hM0 := hF.M0
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, sp_rip_addr, r103]
    exact at_eq h1 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  refine lp_ckpt fun s2 hs2 => ?_
  have hr13 : s2.regs.r13.toBitVec = P.pS := by
    subst hs2
    sp_nz
    first | exact hnS
  have hcf : s2.status.cf = true := by
    subst hs2
    sp_nz
    rw [hnS, h8M, sp_mul1]
    exact sp_cf _ _ (by omega) (by omega)
  have hrdi : s2.regs.rdi.toBitVec = P.pS + BitVec.ofNat 64 (8 * P.M) := by
    subst hs2
    sp_nz
    rw [hnS, h8M, sp_mul1]
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = s.dmem ∧
      s2.regs.rbx = s.regs.rbx ∧ s2.regs.r12 = s.regs.r12 ∧ s2.regs.r14 = s.regs.r14 ∧
      s2.regs.rbp = s.regs.rbp ∧ s2.regs.r15 = s.regs.r15 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  have hrsp2 : s2.regs.rsp.toBitVec = P.r - 248#64 := by rw [e2.1]; exact hrsp
  have hm2 : s2.dmem =⋆ Body P (sp_V2 V s1 st.longcode e) := by rw [e2.2.2.2.1]; exact hm
  have habs2 : Absent bitTbl 512 s2.dmem := by rw [e2.2.2.2.1]; exact h.at_.mach.absent
  obtain ⟨F4, h4⟩ := fr_load hm2 .sb8
  sym => kstep 1; tactic =>
  simp only [hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4 ?_
    kaddr; rw [hrsp2]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  obtain ⟨bs, hbl, hbs⟩ := Owned.elim (show s2.dmem =⋆ Owned 8 (P.r - 256#64) ⋆ _ by
    rw [sp_body_call] at hm2; exact hm2)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hbs ?_
    first | (sp_nz; rw [hrsp2]; bv_omega)
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  refine lp_ckpt fun s3 hs3 => ?_
  have hrsp3 : s3.regs.rsp.toBitVec = P.r - 256#64 := by
    subst hs3
    first | (sp_nz; rw [hrsp2]; bv_omega)
  have hm3 := sp_push hm2 habs2 (s3.regs.rsp.toBitVec) hrsp3
    (refineProg.toExecutable.addrOf 112) _ rfl
  have hd3 : s3.dmem = Mem.storeInt s2.dmem s3.regs.rsp.toBitVec 8
      (refineProg.toExecutable.addrOf 112).toBitVec.toInt := by
    subst hs3
    first | rfl
  have hrdi3 : s3.regs.rdi.toBitVec = P.pS := by
    subst hs3
    sp_nz
    rw [hrdi, h8M', BitVec.add_sub_cancel]
  have hrsi3 : s3.regs.rsi.toBitVec.setWidth 8 = 0#8 := by
    subst hs3
    first | (sp_nz; rfl) | (sp_nz; simp)
  have hrdx3 : s3.regs.rdx.toBitVec.toNat = 8 * P.M := by
    subst hs3
    sp_nz
    first | (rw [h8M']; simp; omega)
  have e3 : s3.df = s2.df ∧ s3.rom = s2.rom ∧ s3.regs.rbx = s2.regs.rbx ∧
      s3.regs.r12 = s2.regs.r12 ∧ s3.regs.r14 = s2.regs.r14 ∧ s3.regs.rbp = s2.regs.rbp ∧
      s3.regs.r15 = s2.regs.r15 ∧ s3.regs.r13 = s2.regs.r13 := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  rw [← hd3] at hm3
  first
    | refine .done _ ⟨rfl, ⟨hrsp3, by rw [e3.1, e2.2.1]; exact h.at_.mach.df,
        by rw [e3.2.1, e2.2.2.1]; exact h.at_.mach.rom, hm3.2, hm3.1, hrdi3, hrsi3,
        hrdx3⟩, ⟨by rw [e3.2.2.1, e2.2.2.2.2.1]; exact h.rbx, by rw [e3.2.2.2.1, e2.2.2.2.2.2.1]; exact h.r12,
        by rw [e3.2.2.2.2.2.2.2]; exact hr13, by rw [e3.2.2.2.2.1, e2.2.2.2.2.2.2.1]; exact h.r14,
        by rw [e3.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.1]; exact h.rbp,
        by rw [e3.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.2]; exact h.r15⟩⟩

end A

end Track4.Fn.RefineP
