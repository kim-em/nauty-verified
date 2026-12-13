import Track4.Sp.Fn.Harness.SparsenautyEntry

/-!
# `sparsenauty`'s allocation, `nauty()` call and return (chunk 69, directives 53..96)

`L40d61f`: `snwork_sz = 0 < 1000 m`, so `snwork` is allocated (the `jbe L40d6eb` reuse and the
`free` at `L40d6b4` are not reached): `nauty_zalloc(8000 m)` with `orbits`, `n` and `1000 m`
spilled; the block is not `NULL` (so `alloc_error` at `L40d725` is not reached); `nauty()`'s six
stack arguments are pushed and it is called; then `options->digraph = 0`, the frame is popped,
`ret`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.SN
open Track4.Sparse Track4.Sp.NautyState Track4.Sp.Fn Track4.Sp.NautyTop
open Track4.SparseDispatch (NausparseF nausparseR SgLoc SgAt)

/-- `omega` through `setwords`. -/
macro "som" : tactic => `(tactic| ((try simp only [setwords] at *); omega))

/-- Transport a separation fact along a generalised store. -/
theorem sep_eq_rw {P : Mem 64 → Prop} {m m' : Mem 64} (hp : m =⋆ P) (h : m = m') : m' =⋆ P :=
  h ▸ hp

section Call
attribute [local instance] chunk069_layout

/-- At `nauty_zalloc(8000 m)`'s entry, inside `sparsenauty`. -/
structure ZPre (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 112
  df : s.df = false
  rom : s.rom = t.rom
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * (1000 * setwords n))
  mem : ∃ f : FV, SavedVc t f.vc ∧ f.sv = t.regs.r9.toBitVec.toInt ∧
    f.vc 0 = t.regs.rcx.toBitVec.toInt ∧ f.c = (n : Int) ∧ f.b = ((1000 * setwords n : Nat) : Int) ∧
    s.dmem =⋆ Mm L { f with vz := upd f.vz 3 (chunk069.toExecutable.addrOf 68).toBitVec.toInt } ov
      (setF nb .snworkSz ((1000 * setwords n : Nat) : Int)) Z
  rbx : s.regs.rbx = t.regs.r8
  rbp : s.regs.rbp.toBitVec = 0
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (setwords n)
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx

set_option maxHeartbeats 4000000 in
/-- `L40d61f`: `edx = rax = 1000 m`; `snwork_sz = 0`, so neither `jbe L40d6eb` (reuse) nor
`jne L40d6b4` (`free`) is taken. -/
theorem alloc_a (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n : Nat) (s : MachineData) (hm : Mid t L ov nb Z n s)
    (hnb : nb .snworkSz = 0) (hn0 : 0 < n) (hn : n ≤ 65536) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 61 ∧ Mid t L ov nb Z n st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (1000 * setwords n) ∧
        st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (1000 * setwords n))
      ⟨s, chunk069.toExecutable.addrOf 53⟩ := by
  obtain ⟨f, hsav, hsv, hmA⟩ := id hm.base.mem
  have hrsp := hm.base.rsp
  have hr12 := hm.r12
  have hM : setwords n ≤ 1024 := by som
  obtain ⟨Fn, hFn⟩ : ∃ F, s.dmem =⋆ nausparseR.At nb ⋆ F := by snfocus hmA
  have hsz := nausparseR.load hFn .snworkSz
  rw [hnb] at hsz
  sym =>
  kstep 2
  tactic =>
  rename_i vi _ _ _ _ _
  have hvi : vi = BitVec.ofNat 32 (1000 * setwords n) := by
    simp (config := { zetaDelta := true }) only [ofNat_u64, hr12, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; som
  clear_value vi; subst hvi
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hsz (by simp (config := { zetaDelta := true }) only [address_size]; exact rip56.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [show nausparseR.width NausparseF.snworkSz = 8 from rfl,
    Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl]
  sym =>
  kstep 2
  tactic =>
  rename_i vax stc
  have hvax : vax = BitVec.ofNat 64 (1000 * setwords n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sw32_64, BitVec.sub_zero]
    exact sext_small (j := 1000 * setwords n) (by som)
  have hcf : stc.cf = false ∧ stc.zf = false := by
    simp (config := { zetaDelta := true }) only [hvax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sw32_64, sext_small (j := 1000 * setwords n) (by som)]
    refine ⟨by simp [BitVec.unsigned], ?_⟩
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; som
  clear_value vax stc; subst hvax
  sym =>
  kstep 1
  tactic =>
  simp only [hcf.1, hcf.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only
  clear_value vt; subst hvt
  simp only [show (!(0#64 == BitVec.zero 64)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  refine .done _ ⟨rfl, ⟨⟨hm.base.rsp, hm.base.df, hm.base.rom, hm.base.mem⟩, hm.rbx, hm.rbp,
    hm.r12, hm.r13, hm.r14, hm.r15, hm.r10, hm.r8⟩, ?_, ?_⟩
  · show BitVec.signExtend 64 _ = _
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sw32_64]
    exact sext_small (by som)
  have h1 : 1000 * setwords n < 2 ^ 32 := by som
  have h2 : 1000 * setwords n < 2 ^ 64 := by som
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

set_option maxHeartbeats 4000000 in
/-- `L40d63e`: `lea 0(,%rax,8), %rdi`. -/
theorem lea62 (s : MachineData) (X : Nat) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 X)
    (hX : X < 2 ^ 31) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 63 ∧ ∃ v : UInt64,
        v.toBitVec = BitVec.ofNat 64 (8 * X) ∧ st.data = { s with regs := { s.regs with rdi := v } })
      ⟨s, chunk069.toExecutable.addrOf 61⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, _, ?_, rfl⟩
  simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, hrax,
    Nat.shiftRight_zero, BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Sp.Fn.ofInt_disp_zero,
    BitVec.add_zero, ofInt0]
  rw [Track4.Sp.toInt_ofNat64 (by omega)]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega

/-- After the three spills of `orbits`, `n` and `1000 m`. -/
structure B1 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 104
  df : s.df = false
  rom : s.rom = t.rom
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (1000 * setwords n)
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * (1000 * setwords n))
  mem : ∃ f : FV, SavedVc t f.vc ∧ f.sv = t.regs.r9.toBitVec.toInt ∧
    f.vc 0 = t.regs.rcx.toBitVec.toInt ∧ f.c = (n : Int) ∧ f.b = ((1000 * setwords n : Nat) : Int) ∧
    s.dmem =⋆ Mm L f ov nb Z
  rbx : s.regs.rbx = t.regs.r8
  rbp : s.regs.rbp.toBitVec = 0
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (setwords n)
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx

set_option maxHeartbeats 4000000 in
/-- `0x40d646`: `orbits`, `n` and `1000 m` are spilled. -/
theorem alloc_b1 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n : Nat) (s : MachineData) (hm : Mid t L ov nb Z n s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (1000 * setwords n))
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (1000 * setwords n))
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * (1000 * setwords n)))
    (hn0 : 0 < n) (hn : n ≤ 65536) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 66 ∧ B1 t L ov nb Z n st.data)
      ⟨s, chunk069.toExecutable.addrOf 63⟩ := by
  obtain ⟨f, hsav, hsv, hmA⟩ := hm.base.mem
  have hrsp := hm.base.rsp
  have hM : setwords n ≤ 1024 := by som
  obtain ⟨F0, hF0⟩ := vc_load hmA (i := 0) (by som)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF0 (by snaddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := sep_eq_rw (mm_vc_store hmA (i := 0) (by som) (by snaddr [hrsp]) _) hA1
  clear hA1
  obtain ⟨Fc, hFc⟩ : ∃ F, dm1 =⋆ cell 4 (L.r - 80) f.c ⋆ F := by snfocus hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFc (by snaddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 4 _ = dm2
  have hm2 := sep_eq_rw (mm_c_store hm1 (by snaddr [hrsp]) _) hA2
  clear hA2
  obtain ⟨Fb, hFb⟩ : ∃ F, dm2 =⋆ cell 4 (L.r - 84) f.b ⋆ F := by snfocus hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFb (by snaddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 4 _ = dm3
  have hm3 := sep_eq_rw (mm_b_store hm2 (by snaddr [hrsp]) _) hA3
  clear hA3
  obtain ⟨g, hm4, hgs, hgsv, hg0, hgc, hgb⟩ : ∃ g : FV, (dm3 =⋆ Mm L g ov nb Z) ∧ SavedVc t g.vc ∧
      g.sv = t.regs.r9.toBitVec.toInt ∧ g.vc 0 = t.regs.rcx.toBitVec.toInt ∧ g.c = (n : Int) ∧
      g.b = ((1000 * setwords n : Nat) : Int) := by
    refine ⟨_, hm3, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨h3, h4, h5, h6, h7, h8⟩ := hsav
      exact ⟨h3, h4, h5, h6, h7, h8⟩
    · exact hsv
    · simp [upd, hm.r10]
    · show (BitVec.ofNat 32 _).toInt = _
      have h8 := hm.r8
      (first | rw [← UInt64.toNat_toBitVec, h8] | rw [h8])
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by som)]
      exact toInt_ofNat32 (by som)
    · show (BitVec.ofNat 32 _).toInt = _
      (first | rw [← UInt64.toNat_toBitVec, hrdx] | rw [hrdx])
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by som)]
      exact toInt_ofNat32 (by som)
  refine .done _ ⟨rfl, ⟨hrsp, hm.base.df, hm.base.rom, hrax, hrdi, ⟨g, hgs, hgsv, hg0, hgc, hgb, hm4⟩,
    hm.rbx, hm.rbp, hm.r12, hm.r13, hm.r14, hm.r15⟩⟩

set_option maxHeartbeats 4000000 in
/-- `0x40d652`: `snwork_sz = 1000 m`, then `nauty_zalloc(8000 m)` is called. -/
theorem alloc_b2 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n : Nat) (s : MachineData) (hb : B1 t L ov nb Z n s)
    (hn0 : 0 < n) (hn : n ≤ 65536) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 68 + -46576 ∧ ZPre t L ov nb Z n st.data)
      ⟨s, chunk069.toExecutable.addrOf 66⟩ := by
  obtain ⟨g0, hgs, hgsv, hg0, hgc, hgb, hm3⟩ := hb.mem
  have hrsp := hb.rsp
  have hrax := hb.rax
  have hM : setwords n ≤ 1024 := by som
  obtain ⟨Fn3, hFn3⟩ : ∃ F, s.dmem =⋆ nausparseR.At nb ⋆ F := by snfocus hm3
  have hsz3 := nausparseR.load hFn3 .snworkSz
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hsz3 (by simp (config := { zetaDelta := true }) only [address_size]; exact rip67.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA4 : Mem.storeInt s.dmem _ 8 _ = dm4
  have hm4 : dm4 =⋆ Mm L g0 ov (setF nb .snworkSz ((1000 * setwords n : Nat) : Int)) Z := by
    rw [← hA4]
    refine mm_nb_store (k := 8) hm3 .snworkSz
      (by simp (config := { zetaDelta := true }) only [address_size]; exact rip67) rfl ?_
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, hrax]
    exact Track4.Sp.toInt_ofNat64 (by som)
  clear hA4
  obtain ⟨Fz, hFz⟩ : ∃ F, dm4 =⋆ CellsAt 8 (L.r - 136) g0.vz 4 ⋆ F := by snfocus hm4
  obtain ⟨Fz3, hFz3⟩ := CellsAt.load hFz (i := 3) (by som)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFz3 (by snaddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA5 : Mem.storeInt dm4 _ 8 _ = dm5
  rename_i ars
  have hars : ars = cellAddr 8 (L.r - 136) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value ars; subst hars
  have hm5 := sep_eq_rw (mm_vz_store hm4 (i := 3) (by som) rfl
    (chunk069.toExecutable.addrOf 68).toBitVec.toInt) hA5
  clear hA5
  refine .done _ ⟨rfl, ?_, hb.df, hb.rom, ?_, ⟨g0, hgs, hgsv, hg0, hgc, hgb, hm5⟩,
    hb.rbx, hb.rbp, hb.r12, hb.r13, hb.r14, hb.r15⟩
  · show (cellAddr 8 (L.r - 136) 3) = _; simp only [cellAddr]; bv_omega
  · exact hb.rdi

/-- Back from `nauty_zalloc`: the block `p` of `8000 m` zero bytes is `Z`'s. -/
structure APost (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n p : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 104
  df : s.df = false
  rom : s.rom = t.rom
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 p
  p0 : 0 < p
  p47 : p + 8 * (1000 * setwords n) ≤ 2 ^ 47
  mem : ∃ f : FV, SavedVc t f.vc ∧ f.sv = t.regs.r9.toBitVec.toInt ∧
    f.vc 0 = t.regs.rcx.toBitVec.toInt ∧ f.c = (n : Int) ∧ f.b = ((1000 * setwords n : Nat) : Int) ∧
    s.dmem =⋆ Mm L f ov (setF nb .snworkSz ((1000 * setwords n : Nat) : Int)) Z
  rbx : s.regs.rbx = t.regs.r8
  rbp : s.regs.rbp.toBitVec = 0
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (setwords n)
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx

/-- At `nauty()`'s entry, called from `sparsenauty`. -/
structure NPre (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n p : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 160
  df : s.df = false
  rom : s.rom = t.rom
  rdi : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec
  rsi : s.regs.rsi.toBitVec = t.regs.rsi.toBitVec
  rdx : s.regs.rdx.toBitVec = t.regs.rdx.toBitVec
  rcx : s.regs.rcx.toBitVec = 0
  r8 : s.regs.r8.toBitVec = t.regs.rcx.toBitVec
  r9 : s.regs.r9.toBitVec = t.regs.r8.toBitVec
  mem : ∃ f : FV, SavedVc t f.vc ∧
    s.dmem =⋆ RetCell (chunk069.toExecutable.addrOf 88) (L.r - 160) ⋆
      (NautyArgs (L.r - 160) t.regs.r9.toBitVec (BitVec.ofNat 64 p) L.pc (setwords n) n ⋆
        (Reserve L.K (L.r - 160) ⋆ (optR.At ov ⋆
          (nausparseR.At (setF (setF nb .snworkSz ((1000 * setwords n : Nat) : Int)) .snwork (p : Int)) ⋆
            (Z ⋆ NFr L f)))))
  rbx : s.regs.rbx = t.regs.r8
  rbp : s.regs.rbp.toBitVec = 0

/-- At `L40d67e`: `snwork = p`, `edx = 1000 m`, `r8d = n`, `r10 = orbits`. -/
structure CP1 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n p : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 104
  df : s.df = false
  rom : s.rom = t.rom
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 p
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (1000 * setwords n)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n
  r10 : s.regs.r10.toBitVec = t.regs.rcx.toBitVec
  p47 : p + 8 * (1000 * setwords n) ≤ 2 ^ 47
  mem : ∃ f : FV, SavedVc t f.vc ∧ f.sv = t.regs.r9.toBitVec.toInt ∧
    s.dmem =⋆ Mm L f ov (setF (setF nb .snworkSz ((1000 * setwords n : Nat) : Int)) .snwork (p : Int)) Z
  rbx : s.regs.rbx = t.regs.r8
  rbp : s.regs.rbp.toBitVec = 0
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (setwords n)
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx

set_option maxHeartbeats 4000000 in
/-- `0x40d660`..: `snwork = p`, not `NULL`, so `alloc_error` is not called. -/
theorem call_1 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n p : Nat) (s : MachineData) (ha : APost t L ov nb Z n p s)
    (hn0 : 0 < n) (hn : n ≤ 65536) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 74 ∧ CP1 t L ov nb Z n p st.data)
      ⟨s, chunk069.toExecutable.addrOf 68⟩ := by
  obtain ⟨f, hsav, hsv, hv0, hvc, hvb, hm0⟩ := ha.mem
  have hrsp := ha.rsp
  have hM : setwords n ≤ 1024 := by som
  have hp64 : p < 2 ^ 64 := by have := ha.p47; som
  obtain ⟨Fb, hFb⟩ : ∃ F, s.dmem =⋆ cell 4 (L.r - 84) f.b ⋆ F := by snfocus hm0
  obtain ⟨Fc, hFc⟩ : ∃ F, s.dmem =⋆ cell 4 (L.r - 80) f.c ⋆ F := by snfocus hm0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFb (by snaddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFc (by snaddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [hvb, hvc]
  rw [nv_val (show 1000 * setwords n < 2 ^ 31 by som), nv_val (show n < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hzf : (vt == BitVec.zero 64) = false := by
    simp (config := { zetaDelta := true }) only [ha.rax]
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt hp64] at this; have := ha.p0; som
  clear_value vt
  obtain ⟨Fn1, hFn1⟩ : ∃ F, s.dmem =⋆ nausparseR.At (setF nb .snworkSz ((1000 * setwords n : Nat) : Int)) ⋆ F := by
    snfocus hm0
  have hw1 := nausparseR.load hFn1 .snwork
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hw1 (by simp (config := { zetaDelta := true }) only [address_size]; exact rip72.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 : dm1 =⋆ Mm L f ov
      (setF (setF nb .snworkSz ((1000 * setwords n : Nat) : Int)) .snwork (p : Int)) Z := by
    rw [← hA1]
    refine mm_nb_store (k := 8) hm0 .snwork
      (by simp (config := { zetaDelta := true }) only [address_size]; exact rip72) rfl ?_
    rw [ha.rax]; exact Track4.Sp.toInt_ofNat64 (by have := ha.p47; som)
  clear hA1
  obtain ⟨F0, hF0⟩ := vc_load hm1 (i := 0) (by som)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF0 (by snaddr [hrsp])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  simp only [hzf, Bool.false_eq_true, ↓reduceIte, Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, hv0,
    BitVec.ofInt_toInt]
  refine .done _ ⟨rfl, ⟨hrsp, ha.df, ha.rom, ha.rax, rfl, rfl, rfl, ha.p47, ⟨f, hsav, hsv, hm1⟩,
    ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩⟩

/-- At `0x40d68f`: `h` pushed, `r9 = options`, `rsi = lab`, `rdi = g`, `n` pushed. -/
structure CP2 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n p : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = L.r - 120
  df : s.df = false
  rom : s.rom = t.rom
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 p
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (1000 * setwords n)
  r10 : s.regs.r10.toBitVec = t.regs.rcx.toBitVec
  r9 : s.regs.r9 = t.regs.r8
  rsi : s.regs.rsi = t.regs.rsi
  rdi : s.regs.rdi = t.regs.rdi
  p47 : p + 8 * (1000 * setwords n) ≤ 2 ^ 47
  mem : ∃ f : FV, (s.dmem =⋆ Mm L f ov (setF (setF nb .snworkSz ((1000 * setwords n : Nat) : Int)) .snwork (p : Int)) Z) ∧ SavedVc t f.vc ∧
    f.sv = t.regs.r9.toBitVec.toInt ∧
    f.vz 3 = (BitVec.ofInt 64 (L.pc.toNat : Int)).toInt ∧ f.vz 2 = (BitVec.ofNat 64 n).toInt
  rbx : s.regs.rbx = t.regs.r8
  rbp : s.regs.rbp.toBitVec = 0
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (setwords n)
  r13 : s.regs.r13 = t.regs.rdi
  r14 : s.regs.r14 = t.regs.rsi
  r15 : s.regs.r15 = t.regs.rdx

set_option maxHeartbeats 4000000 in
/-- `L40d67e`: `push 0x70(%rsp)` (`h`), `r9 = options`, `rsi = lab`, `rdi = g`, `push r8`
(`n`). -/
theorem call_2 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n p : Nat) (s : MachineData) (ha : CP1 t L ov nb Z n p s)
    (hn0 : 0 < n) (hn : n ≤ 65536) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 80 ∧ CP2 t L ov nb Z n p st.data)
      ⟨s, chunk069.toExecutable.addrOf 74⟩ := by
  obtain ⟨f, hsav, hsv, hm1⟩ := ha.mem
  have hrsp := ha.rsp
  have hM : setwords n ≤ 1024 := by som
  have hr8 := ha.r8
  -- 74/75: `push 0x70(%rsp)` (`h`)
  obtain ⟨Fp, hFp⟩ : ∃ F, s.dmem =⋆ cell 8 (L.r + 8) (ptr L.pc) ⋆ F := by snfocus hm1
  obtain ⟨Fz, hFz⟩ : ∃ F, s.dmem =⋆ CellsAt 8 (L.r - 136) f.vz 4 ⋆ F := by snfocus hm1
  obtain ⟨Fz3, hFz3⟩ := CellsAt.load hFz (i := 3) (by som)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hFp (by snaddr [hrsp, dsp112])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at_eq hFz3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r1
  have hr1 : r1 = cellAddr 8 (L.r - 136) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value r1; subst hr1
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl]
  generalize hA2 : Mem.storeInt s.dmem _ 8 _ = dm2
  have hm2 := sep_eq_rw (mm_vz_store hm1 (i := 3) (by som) rfl
    (BitVec.ofInt 64 (L.pc.toNat : Int)).toInt) hA2
  clear hA2
  -- 76..79: `r9 = options`, `rsi = lab`, `rdi = g`, `push r8` (`n`)
  obtain ⟨Fz2, hFz2⟩ : ∃ F, dm2 =⋆ CellsAt 8 (L.r - 136)
      (upd f.vz 3 (BitVec.ofInt 64 (L.pc.toNat : Int)).toInt) 4 ⋆ F := by snfocus hm2
  obtain ⟨Fz2', hFz2'⟩ := CellsAt.load hFz2 (i := 2) (by som)
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at_eq hFz2' (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r2
  have hr2 : r2 = cellAddr 8 (L.r - 136) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r2; subst hr2
  generalize hA3 : Mem.storeInt dm2 _ 8 _ = dm3
  have hm3 := sep_eq_rw (mm_vz_store hm2 (i := 2) (by som) rfl _) hA3
  clear hA3
  refine .done _ ⟨rfl, ⟨?_, ha.df, ha.rom, ha.rax, ha.rdx, ha.r10, ha.rbx, ha.r14, ha.r13, ha.p47,
    ⟨_, hm3, ?_, hsv, ?_, ?_⟩, ha.rbx, ha.rbp, ha.r12, ha.r13, ha.r14, ha.r15⟩⟩
  · show cellAddr 8 (L.r - 136) 2 = _
    simp only [cellAddr]; bv_omega
  · obtain ⟨h3, h4, h5, h6, h7, h8⟩ := hsav
    exact ⟨h3, h4, h5, h6, h7, h8⟩
  · simp [upd]
  · simp [upd, hr8]

theorem toInt_ofInt_ptr {a : BitVec 64} (h : a.toNat < 2 ^ 63) :
    (BitVec.ofInt 64 (a.toNat : Int)).toInt = ptr a := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.toInt_eq_toNat_of_lt (by omega)]

set_option maxHeartbeats 4000000 in
/-- `0x40d68f`..: `ecx = 0`, `r8 = orbits`; `m`, `worksize`, `ws`, `stats` pushed; `nauty()`
called. -/
theorem call_3 (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n p : Nat) (s : MachineData) (ha : CP2 t L ov nb Z n p s)
    (hn0 : 0 < n) (hn : n ≤ 65536) (hpc : L.pc.toNat < 2 ^ 63) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 88 + -39090 ∧ NPre t L ov nb Z n p st.data)
      ⟨s, chunk069.toExecutable.addrOf 80⟩ := by
  obtain ⟨f, hm3, hsav, hsv, hz3, hz2⟩ := ha.mem
  have hrsp := ha.rsp
  have hM : setwords n ≤ 1024 := by som
  -- 80..82: `ecx = 0`, `r8 = orbits`, `push r12` (`m`)
  obtain ⟨Fz1, hFz1⟩ : ∃ F, s.dmem =⋆ CellsAt 8 (L.r - 136) f.vz 4 ⋆ F := by snfocus hm3
  obtain ⟨Fz1', hFz1'⟩ := CellsAt.load hFz1 (i := 1) (by som)
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hFz1' (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vx _ r3
  have hvx : vx = 0#32 := by simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vx; subst hvx
  have hr3 : r3 = cellAddr 8 (L.r - 136) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value r3; subst hr3
  generalize hA4 : Mem.storeInt s.dmem _ 8 _ = dm4
  have hm4 := sep_eq_rw (mm_vz_store hm3 (i := 1) (by som) rfl _) hA4
  clear hA4
  -- 83: `push rdx` (`worksize`)
  generalize hg4 : upd f.vz 1 _ = vz4 at hm4
  obtain ⟨Fz0, hFz0⟩ : ∃ F, dm4 =⋆ CellsAt 8 (L.r - 136) vz4 4 ⋆ F := by snfocus hm4
  obtain ⟨Fz0', hFz0'⟩ := CellsAt.load hFz0 (i := 0) (by som)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFz0' (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r4
  have hr4 : r4 = cellAddr 8 (L.r - 136) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r4; subst hr4
  generalize hA5 : Mem.storeInt dm4 _ 8 _ = dm5
  have hm5 := sep_eq_rw (mm_vz_store hm4 (i := 0) (by som) rfl _) hA5
  clear hA5
  generalize hg5 : upd vz4 0 _ = vz5 at hm5
  -- 84/85: `rdx = ptn`, `push rax` (`ws`)
  obtain ⟨Fa, hFa⟩ : ∃ F, dm5 =⋆ CellsAt 8 (L.r - 152) f.va 2 ⋆ F := by snfocus hm5
  obtain ⟨Fa1, hFa1⟩ := CellsAt.load hFa (i := 1) (by som)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hFa1 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r5
  have hr5 : r5 = cellAddr 8 (L.r - 152) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r5; subst hr5
  generalize hA6 : Mem.storeInt dm5 _ 8 _ = dm6
  have hm6 := sep_eq_rw (mm_va_store hm5 (i := 1) (by som) rfl _) hA6
  clear hA6
  generalize hg6 : upd f.va 1 _ = va6 at hm6
  -- 86: `push 0x30(%rsp)` (`stats`)
  obtain ⟨Fs, hFs⟩ : ∃ F, dm6 =⋆ cell 8 (L.r - 96) f.sv ⋆ F := by snfocus hm6
  obtain ⟨Fa', hFa'⟩ : ∃ F, dm6 =⋆ CellsAt 8 (L.r - 152) va6 2 ⋆ F := by snfocus hm6
  obtain ⟨Fa0, hFa0⟩ := CellsAt.load hFa' (i := 0) (by som)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFs (by simp (config := { zetaDelta := true }) only [cellAddr, address_size,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, ofInt0,
      BitVec.add_zero, dsp48]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at_eq hFa0 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i r6
  have hr6 : r6 = cellAddr 8 (L.r - 152) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r6; subst hr6
  generalize hA7 : Mem.storeInt dm6 _ 8 _ = dm7
  have hm7 := sep_eq_rw (mm_va_store hm6 (i := 0) (by som) rfl _) hA7
  clear hA7
  generalize hg7 : upd va6 0 _ = va7 at hm7
  -- 87: `call nauty`
  obtain ⟨bsr, hbsr, hmr⟩ := Owned.elim (mm_owned160 hm7)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hmr (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact hbsr
  kstep 0
  tactic =>
  rename_i r7
  have hr7 : r7 = L.r - 160 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value r7; subst hr7
  have hp63 : p < 2 ^ 63 := by have := ha.p47; som
  have h0 : va7 0 = t.regs.r9.toBitVec.toInt := by
    rw [← hg7]; simp [upd, Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, hsv]
  have h1 : va7 1 = ptr (BitVec.ofNat 64 p) := by
    rw [← hg7, ← hg6]
    simp only [upd, show (1 : Nat) ≠ 0 by decide, if_false, if_true]
    rw [ha.rax, Track4.Sp.toInt_ofNat64 hp63]
    simp only [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega)]
  have hz0 : vz5 0 = (BitVec.ofNat 64 (1000 * setwords n)).toInt := by
    rw [← hg5]; simp only [upd, if_true]; rw [ha.rdx]
  have hz1 : vz5 1 = s.regs.r12.toBitVec.toInt := by
    rw [← hg5, ← hg4]; simp only [upd, show (1 : Nat) ≠ 0 by decide, if_false, if_true]
  have hz2' : vz5 2 = (BitVec.ofNat 64 n).toInt := by
    rw [← hg5, ← hg4]
    simp only [upd, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, if_false]
    exact hz2
  have hz3' : vz5 3 = ptr L.pc := by
    rw [← hg5, ← hg4]
    simp only [upd, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, if_false]
    rw [hz3]; exact toInt_ofInt_ptr hpc
  have hv0 : (BitVec.ofNat 64 (1000 * setwords n)).setWidth 32 =
      BitVec.ofInt 32 ((2 * wsPairs * setwords n : Nat) : Int) := by
    rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp only [wsPairs]; simp
  have hv1 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofInt 32 ((setwords n : Nat) : Int) := by
    rw [ha.r12]; exact sw_ofNat (by som)
  have hv2 : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofInt 32 ((n : Nat) : Int) :=
    sw_ofNat (by som)
  have hm8 := sep_mono (fun _ h => h) (fun _ h => nargs_mem h (sb := t.regs.r9.toBitVec)
      (ws := BitVec.ofNat 64 p) (M := setwords n) (n := n) h0 h1 hz0 hv0 hz1 hv1 hz2' hv2 hz3')
    (Mem.storeInt_sep _ 8 _ _ dm7 ⟨hmr, hbsr⟩ (chunk069.toExecutable.addrOf 88).toBitVec.toInt)
  refine .done _ ⟨rfl, ⟨rfl, ha.df, ha.rom, congrArg UInt64.toBitVec ha.rdi,
    congrArg UInt64.toBitVec ha.rsi, congrArg UInt64.toBitVec ha.r15, rfl, ha.r10,
    congrArg UInt64.toBitVec ha.r9, ⟨_, ?_, hm8⟩, ha.rbx, ha.rbp⟩⟩
  exact hsav

set_option maxHeartbeats 4000000 in
/-- `0x40d660`..: `snwork = p` (not `NULL`, so `alloc_error` is not called), then `nauty()`'s
arguments are pushed and it is called. -/
theorem call_seg (t : MachineData) (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int)
    (Z : Mem 64 → Prop) (n p : Nat) (s : MachineData) (ha : APost t L ov nb Z n p s)
    (hn0 : 0 < n) (hn : n ≤ 65536) (hpc : L.pc.toNat < 2 ^ 63) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = chunk069.toExecutable.addrOf 88 + -39090 ∧ NPre t L ov nb Z n p st.data)
      ⟨s, chunk069.toExecutable.addrOf 68⟩ := by
  refine eventually_trans _ _ _ _ (call_1 t L ov nb Z n p s ha hn0 hn)
    fun ⟨d, pc'⟩ ⟨hpc', h1⟩ => ?_
  simp only at hpc'
  subst hpc'
  refine eventually_trans _ _ _ _ (call_2 t L ov nb Z n p d h1 hn0 hn)
    fun ⟨d1, pc1⟩ ⟨hpc1, h2⟩ => ?_
  simp only at hpc1
  subst hpc1
  exact call_3 t L ov nb Z n p d1 h2 hn0 hn hpc

set_option maxHeartbeats 4000000 in
/-- `0x40d6a2`..: `options->digraph = 0` again, the frame is popped, `ret`. -/
theorem ret_seg (t : MachineData) (L : Loc) (ov : OptF → Int) (f : FV)
    (W : Mem 64 → Prop) (s : MachineData) (hrsp : s.regs.rsp.toBitVec = L.r - 152)
    (hdf : s.df = false) (hrbx : s.regs.rbx.toBitVec = optA) (hrbp : s.regs.rbp.toBitVec = 0)
    (hsav : SavedVc t f.vc) (hmem : s.dmem =⋆ optR.At ov ⋆ (NFr L f ⋆ W)) :
    Eventually (step1 chunk069.toExecutable)
      (fun st => st.pc = L.ra ∧ st.data.regs.rsp.toBitVec = L.r + 8 ∧ st.data.df = false ∧
        SysV.SavedRegs t st.data ∧ st.data.rom = s.rom ∧
        st.data.dmem =⋆ optR.At (setF ov .digraph 0) ⋆ (NFr L f ⋆ W))
      ⟨s, chunk069.toExecutable.addrOf 88⟩ := by
  have hdg := optR.load hmem .digraph
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hdg (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, hrbx, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero, dsp4]
      rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ optR.At (setF ov .digraph 0) ⋆ (NFr L f ⋆ W) := by
    rw [← hA]
    refine optR_store' hmem .digraph (by
      simp (config := { zetaDelta := true }) only [ofNat_u64, hrbx, BitVec.setWidth_eq,
        BitVec.ofInt_toInt, ofInt0, BitVec.add_zero, dsp4, address_size]
      rfl) rfl ?_
    have : s.regs.rbp.toNat = 0 := by
      rw [← UInt64.toNat_toBitVec, hrbp]; rfl
    rw [this]; rfl
  clear hA
  obtain ⟨Fc, hFc⟩ : ∃ F, dm1 =⋆ CellsAt 8 (L.r - 72) f.vc 9 ⋆ F := by
    have h' := hm1; unfold NFr at h'; refine ⟨?F, ?h⟩; case h => ecancel
  obtain ⟨F3, hF3⟩ := CellsAt.load hFc (i := 3) (by som)
  obtain ⟨F4, hF4⟩ := CellsAt.load hFc (i := 4) (by som)
  obtain ⟨F5, hF5⟩ := CellsAt.load hFc (i := 5) (by som)
  obtain ⟨F6, hF6⟩ := CellsAt.load hFc (i := 6) (by som)
  obtain ⟨F7, hF7⟩ := CellsAt.load hFc (i := 7) (by som)
  obtain ⟨F8, hF8⟩ := CellsAt.load hFc (i := 8) (by som)
  obtain ⟨Fr, hFr⟩ : ∃ F, dm1 =⋆ RetCell L.ra L.r ⋆ F := ⟨_, by
    have e : (optR.At (setF ov .digraph 0) ⋆ (NFr L f ⋆ W)) = RetCell L.ra L.r ⋆
        (optR.At (setF ov .digraph 0) ⋆ (CellsAt 8 (L.r - 72) f.vc 9 ⋆ (cell 4 (L.r - 80) f.c ⋆
          (cell 4 (L.r - 84) f.b ⋆ (cell 8 (L.r - 96) f.sv ⋆ (Owned 4 (L.r - 76) ⋆
            (Owned 4 (L.r - 88) ⋆ (Owned 8 (L.r - 104) ⋆ (SArgs L.r L.pc ⋆ W))))))))) := by
      unfold NFr; ac_rfl
    rw [← e]; exact hm1⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF8 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hFr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i rr
  have hrr : rr = L.r := by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value rr; subst hrr
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := hsav
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, h3, h4, h5, h6, h7, h8, BitVec.ofInt_toInt]
  exact .done _ ⟨rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hm1⟩

end Call

end Track4.Sp.Fn.Harness.SN
