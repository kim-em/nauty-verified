import Track4.Fn.T3Isautom.ExCount

/-!
# `t3_iaex`: the pushes and phase 1's setup (indices 17..28) (Tier A, any layout)

`.Lex_cntd: push %rbx .. push %r15; sub $8, %rsp` (18..24): the frame `FrT t (Owned 8 (r - 56))`;
`mov %ecx, %r9d; mov %r8d, %r8d; xor %r12d, %r12d; lea (%rdi,%r9,8), %rbp` (25..28): phase 1's
Map R at `.Lex_row` (29), row 0. The register maps of phase 1 (`MapR`, `MapB`) are the old ones
over phase 1's frame `Ex.Fix`.
-/

namespace Track3.Isautom.Ex

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)
open Track3.Isautom (IRest Done Hid shr0_bv addr_mul)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- Map R (`.Lex_row`, index 29), row `i`: `r12 = i`, `rbp = pgend = g + 8 M (i + 1)`. -/
structure MapR (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (i : Nat) (s : MachineData) : Prop where
  fx : Fix t ra Rest s
  rdi : s.regs.rdi.toBitVec = g
  rsi : s.regs.rsi.toBitVec = pp
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i
  rbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * (i + 1))

/-- Map B (`.Lex_bits`, index 49, `x ≠ 0`; `.Lex_word`, index 65, `x = 0`). -/
structure MapB (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (i pi w : Nat) (x : BitVec 64) (s : MachineData) : Prop where
  fx : Fix t ra Rest s
  rdi : s.regs.rdi.toBitVec = g
  rsi : s.regs.rsi.toBitVec = pp
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 i
  rbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * (i + 1))
  r10 : s.regs.r10.toBitVec = cellAddr 8 g (M * pi)
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 w - BitVec.ofNat 64 M
  r11 : s.regs.r11.toBitVec = cellAddr 4 pp (64 * w)
  rax : s.regs.rax.toBitVec = x

theorem push_first {m : Mem 64} {a : BitVec 64} {Y : Mem 64 → Prop} (h : m =⋆ Owned 8 a ⋆ Y) :
    ∃ bs : List UInt8, bs.length = 8 ∧ (m =⋆ Eq (bs.At a) ⋆ Y) ∧
      ∀ v, m.storeInt a 8 v =⋆ cell 8 a v ⋆ Y := by
  obtain ⟨bs, hl, h1⟩ := Owned.elim h
  exact ⟨bs, hl, h1, fun v => Mem.storeInt_sep _ 8 _ _ _ ⟨h1, hl⟩ v⟩

theorem push_next {m : Mem 64} {a : BitVec 64} {X Y : Mem 64 → Prop}
    (h : m =⋆ X ⋆ (Owned 8 a ⋆ Y)) :
    ∃ bs : List UInt8, bs.length = 8 ∧ (m =⋆ Eq (bs.At a) ⋆ (X ⋆ Y)) ∧
      ∀ v, m.storeInt a 8 v =⋆ (cell 8 a v ⋆ X) ⋆ Y := by
  rw [sep_comm_l] at h
  obtain ⟨bs, hl, h1⟩ := Owned.elim h
  refine ⟨bs, hl, h1, fun v => ?_⟩
  have h2 := Mem.storeInt_sep _ 8 _ _ _ ⟨h1, hl⟩ v
  rw [← sep_assoc] at h2; exact h2

section
variable [WellFormedLayout iaexProg]

set_option maxHeartbeats 8000000 in
/-- The six pushes and `sub $8, %rsp` (17..24). -/
theorem push_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (Q : MachineState → Prop)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 96 t.regs.rsp.toBitVec ⋆ Rest))
    (hdf : t.df = false) (s : MachineData) (he : Ent t s)
    (hK : Hid <| ∀ s' : MachineData, Fix t ra Rest s' →
      s'.regs.rdi = t.regs.rdi → s'.regs.rsi = t.regs.rsi → s'.regs.rcx = t.regs.rcx →
      s'.regs.r8 = t.regs.r8 →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 25⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 17⟩ := by
  have h0 := fr_entry hm
  rw [← he.dmem] at h0
  have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [he.rsp]
  generalize hr : t.regs.rsp.toBitVec = r at h0 hrsp
  obtain ⟨bs0, hl0, hb0, hs0⟩ := push_first h0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb0 (by simp (config := { zetaDelta := true }) only [hrsp])
  case h_len => exact hl0
  tactic =>
  rename_i a0
  have ha0 : a0 = r - 8#64 := by simp (config := { zetaDelta := true }) [hrsp]
  clear_value a0; subst ha0
  have hm0 := hs0 s.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt s.dmem _ 8 _ = dm0 at hm0 ⊢
  obtain ⟨bs1, hl1, hb1, hs1⟩ := push_next hm0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb1 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hl1
  tactic =>
  rename_i a1
  have ha1 : a1 = r - 16#64 := by simp (config := { zetaDelta := true }) [hrsp]; bv_omega
  clear_value a1; subst ha1
  have hm1 := hs1 s.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt dm0 _ 8 _ = dm1 at hm1 ⊢
  obtain ⟨bs2, hl2, hb2, hs2⟩ := push_next hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb2 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hl2
  tactic =>
  rename_i a2
  have ha2 : a2 = r - 24#64 := by simp (config := { zetaDelta := true }) [hrsp]; bv_omega
  clear_value a2; subst ha2
  have hm2 := hs2 s.regs.r12.toBitVec.toInt
  generalize Mem.storeInt dm1 _ 8 _ = dm2 at hm2 ⊢
  obtain ⟨bs3, hl3, hb3, hs3⟩ := push_next hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb3 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hl3
  tactic =>
  rename_i a3
  have ha3 : a3 = r - 32#64 := by simp (config := { zetaDelta := true }) [hrsp]; bv_omega
  clear_value a3; subst ha3
  have hm3 := hs3 s.regs.r13.toBitVec.toInt
  generalize Mem.storeInt dm2 _ 8 _ = dm3 at hm3 ⊢
  obtain ⟨bs4, hl4, hb4, hs4⟩ := push_next hm3
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb4 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hl4
  tactic =>
  rename_i a4
  have ha4 : a4 = r - 40#64 := by simp (config := { zetaDelta := true }) [hrsp]; bv_omega
  clear_value a4; subst ha4
  have hm4 := hs4 s.regs.r14.toBitVec.toInt
  generalize Mem.storeInt dm3 _ 8 _ = dm4 at hm4 ⊢
  obtain ⟨bs5, hl5, hb5, hs5⟩ := push_next hm4
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb5 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hl5
  tactic =>
  rename_i a5
  have ha5 : a5 = r - 48#64 := by simp (config := { zetaDelta := true }) [hrsp]; bv_omega
  clear_value a5; subst ha5
  have hm5 := hs5 s.regs.r15.toBitVec.toInt
  generalize Mem.storeInt dm4 _ 8 _ = dm5 at hm5 ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = r - 56#64 := by simp (config := { zetaDelta := true }) [hrsp]; bv_omega
  clear_value v; subst hv
  rw [he.rbx, he.rbp, he.r12, he.r13, he.r14, he.r15] at hm5
  refine hK.out _ ⟨by show r - 56#64 = _; rw [hr], by rw [he.df]; exact hdf, ?_, he.r13, he.r14,
    he.r15⟩ he.rdi he.rsi he.rcx he.r8
  show dm5 =⋆ FrS _ _ _ _ _ _ _ _ _ _
  rw [hr]; unfold FrS
  refine sep_of_eq ?_ hm5; ac_rfl

set_option maxHeartbeats 4000000 in
/-- `mov %ecx, %r9d; mov %r8d, %r8d; xor %r12d, %r12d; lea (%rdi,%r9,8), %rbp` (25..28). -/
theorem movs_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (Q : MachineState → Prop) (s : MachineData) (hfx : Fix t ra Rest s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 32) (hM : M < 2 ^ 32)
    (hK : Hid <| ∀ s', MapR t ra Rest n M g pp 0 s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 29⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 25⟩ := by
  have h9 := zx32' _ M hM hrcx
  sym =>
  kstep 4
  tactic =>
  rename_i v12 _
  have h12 : v12 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v12; subst h12
  exact hK.out _ ⟨⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14, hfx.r15⟩, hrdi, hrsi,
    zx32' _ n hn hr8, h9, rfl, by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_toInt_mul, Track4.Fn.ofInt_zero64,
        Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hrdi, h9]
      rw [addr_mul, Nat.zero_add, Nat.mul_one]⟩

/-- `.Lex_cntd` to `.Lex_row` (17..28), row 0. -/
theorem pro_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (Q : MachineState → Prop)
    (hcall : SysV.Call 96 Rest ra t)
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 32) (hM : M < 2 ^ 32) (s : MachineData) (he : Ent t s)
    (hK : Hid <| ∀ s', MapR t ra Rest n M g pp 0 s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 29⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 17⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  refine push_spec t ra Rest Q hmem hdf s he ⟨fun s' hfx h4 h5 h6 h7 => ?_⟩
  exact movs_spec t ra Rest n M g pp Q s' hfx (by rw [h4]; exact hrdi) (by rw [h5]; exact hrsi)
    (by rw [h6]; exact hrcx) (by rw [h7]; exact hr8) hn hM hK

end

end Track3.Isautom.Ex
