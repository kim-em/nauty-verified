import Track4.Sp.Fn.Search.Othernode.Frame
import Track4.Sp.Fn.Search.Firstpath.Run

/-!
# `othernode0`: the entry block

* `run019`: a `chunk019` segment (its own layout) in the sparse process, keeping `Tabs`.
* `oseg_entry` (`0x402250`, index 0, to the `je` at `0x402270`): the six `push`es, `lab` to
  `r12`, `ptn` to `rbp`, `level` to `ebx`, `sub $0x58, %rsp`, `tcnode_this =
  tcnode_parent->next` into `r14` (the cell `pp`, value `v`, which `X` holds: `hx`), `numcells`
  to slot `0x2c`. Exit `OAtTest`: at `L402b0c` (index 576, the allocation of a new `tcnode`)
  when `BitVec.ofInt 64 v = 0`, else at index 14 (`tcell = tcnode_this->tcellptr`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse
open Track4.Sp.Search.Firstpath (Env Outer)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- **A `chunk019` segment in the process, keeping `Tabs`.** -/
theorem run019 {Q : MachineState → Prop} {G : Proc → Prop} {m : MachineState} {os : OS}
    (h : letI := chunk019_layout; Eventually (step1 chunk019.toExecutable) Q m)
    (hs : Tabs m.data)
    (hQ : ∀ m', Q m' → Tabs m'.data → Eventually (Proc.step sparseImage) G ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨m, os, none⟩ := by
  have h0 := lift (img := sparseImage) (P := fun σ => σ.exit = none ∧ σ.os = os ∧ Q σ.m)
    (by rw [sparseImage_exe]; exact chunk019_eventually' h) fun m' hm' => .done _ ⟨rfl, rfl, hm'⟩
  obtain ⟨t1, t2, t3, t4⟩ := hs
  have h1 := eventually_romInv sparse_revMask_inRom (eventually_romInv sparse_sparseBit_inRom
    (eventually_romInv sparse_nautilBit_inRom (eventually_romInv sparse_nautyBit_inRom h0 t1) t2)
      t3) t4
  refine eventually_trans _ _ _ _ h1 fun ⟨m', os', e⟩ ⟨⟨⟨⟨⟨he, hos, hq⟩, r1⟩, r2⟩, r3⟩, r4⟩ => ?_
  simp only at he hos hq r1 r2 r3 r4
  subst he hos
  exact hQ m' hq ⟨r1, r2, r3, r4⟩

/-- After the entry block: the slots `b` (saved registers, `numcells`), `rsp` at the body's,
the arguments where the body keeps them, `r14 = tcnode_parent->next = v`. -/
structure OAtTest (E : Env) (b : OP → Int) (v : Int) (X : Mem 64 → Prop) (s : MachineData) :
    Prop where
  mem : OBody E b X s
  saved : OSaved E b
  rsp : s.regs.rsp.toBitVec = E.a
  df : s.df = E.t.df
  nc : b .nc = (BitVec.ofNat 32 E.t.regs.rcx.toNat).toInt
  r14 : s.regs.r14.toBitVec = BitVec.ofInt 64 v
  r12 : s.regs.r12 = E.t.regs.rdi
  rbp : s.regs.rbp = E.t.regs.rsi
  ebx : s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32
  r13 : s.regs.r13 = E.t.regs.r13
  r15 : s.regs.r15 = E.t.regs.r15
  r8 : s.regs.r8 = E.t.regs.r8

section Entry
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The entry block, `0x402250` to the `je` at `0x402270`. -/
theorem oseg_entry (E : Env) (b : OP → Int) (pp : BitVec 64) (v : Int) (X : Mem 64 → Prop)
    (hr8 : E.t.regs.r8.toBitVec = pp) (hm : OBody E b X E.t)
    (hx : ∀ (m : Mem 64) (F : Mem 64 → Prop), (m =⋆ X ⋆ F) → ∃ F', m =⋆ cell 8 pp v ⋆ F') :
    Eventually (step1 chunk019.toExecutable) (fun st =>
      ∃ b', OAtTest E b' v X st.data ∧
        st.pc = (if BitVec.ofInt 64 v = 0 then chunk019.toExecutable.addrOf 576
          else chunk019.toExecutable.addrOf 14))
      ⟨E.t, chunk019.toExecutable.addrOf 0⟩ := by
  have hm0 : E.t.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X) := hm
  clear hm
  obtain ⟨F0, h0⟩ : ∃ F, E.t.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .sR15⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h0 (by simp (config := { zetaDelta := true }) only [OP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have ha0 : a0 = E.a + BitVec.ofNat 64 0x80 := by
    simp (config := { zetaDelta := true }) only [OP.off]; bv_omega
  clear_value a0; subst ha0
  have hm1 := oframe_store hm0 .sR15 E.t.regs.r15.toBitVec.toInt
  rw [show OP.sR15.width = 8 from rfl, show OP.sR15.off = 0x80 from rfl] at hm1
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  obtain ⟨F1, h1⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, oframe_load hm1 .sR14⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h1 (by simp (config := { zetaDelta := true }) only [OP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = E.a + BitVec.ofNat 64 0x78 := by
    simp (config := { zetaDelta := true }) only [OP.off]; bv_omega
  clear_value a1; subst ha1
  have hm2 := oframe_store hm1 .sR14 E.t.regs.r14.toBitVec.toInt
  rw [show OP.sR14.width = 8 from rfl, show OP.sR14.off = 0x78 from rfl] at hm2
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  obtain ⟨F2, h2⟩ : ∃ F, dm2 =⋆ _ ⋆ F := ⟨_, oframe_load hm2 .sR13⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by simp (config := { zetaDelta := true }) only [OP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = E.a + BitVec.ofNat 64 0x70 := by
    simp (config := { zetaDelta := true }) only [OP.off]; bv_omega
  clear_value a2; subst ha2
  have hm3 := oframe_store hm2 .sR13 E.t.regs.r13.toBitVec.toInt
  rw [show OP.sR13.width = 8 from rfl, show OP.sR13.off = 0x70 from rfl] at hm3
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  obtain ⟨F3, h3⟩ : ∃ F, dm3 =⋆ _ ⋆ F := ⟨_, oframe_load hm3 .sR12⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by simp (config := { zetaDelta := true }) only [OP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = E.a + BitVec.ofNat 64 0x68 := by
    simp (config := { zetaDelta := true }) only [OP.off]; bv_omega
  clear_value a3; subst ha3
  have hm4 := oframe_store hm3 .sR12 E.t.regs.r12.toBitVec.toInt
  rw [show OP.sR12.width = 8 from rfl, show OP.sR12.off = 0x68 from rfl] at hm4
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  obtain ⟨F4, h4⟩ : ∃ F, dm4 =⋆ _ ⋆ F := ⟨_, oframe_load hm4 .sRbp⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h4 (by simp (config := { zetaDelta := true }) only [OP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = E.a + BitVec.ofNat 64 0x60 := by
    simp (config := { zetaDelta := true }) only [OP.off]; bv_omega
  clear_value a4; subst ha4
  have hm5 := oframe_store hm4 .sRbp E.t.regs.rbp.toBitVec.toInt
  rw [show OP.sRbp.width = 8 from rfl, show OP.sRbp.off = 0x60 from rfl] at hm5
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  obtain ⟨F5, h5⟩ : ∃ F, dm5 =⋆ _ ⋆ F := ⟨_, oframe_load hm5 .sRbx⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h5 (by simp (config := { zetaDelta := true }) only [OP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = E.a + BitVec.ofNat 64 0x58 := by
    simp (config := { zetaDelta := true }) only [OP.off]; bv_omega
  clear_value a5; subst ha5
  have hm6 := oframe_store hm5 .sRbx E.t.regs.rbx.toBitVec.toInt
  rw [show OP.sRbx.width = 8 from rfl, show OP.sRbx.off = 0x58 from rfl] at hm6
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  generalize hb6 : setF _ OP.sRbx _ = b6 at hm6
  obtain ⟨Fx, hx⟩ : ∃ F, dm6 =⋆ Eq ((Int.toBytes 8 v).At pp) ⋆ F := by
    have e : ((oframeR E.a).At b6 ⋆ (Outer E ⋆ X)) = (X ⋆ ((oframeR E.a).At b6 ⋆ Outer E)) := by
      ac_rfl
    rw [e] at hm6
    have hm6' := hm6
    rw [← e] at hm6
    exact hx _ _ hm6'
  obtain ⟨Fn, hn⟩ : ∃ F, dm6 =⋆ _ ⋆ F := ⟨_, oframe_load hm6 .nc⟩
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hx (by rw [← hr8]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hn (by simp only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA7 : Mem.storeInt dm6 _ 4 _ = dm7
  have hm7 : dm7 =⋆ (oframeR E.a).At (setF b6 .nc (BitVec.ofNat 32 E.t.regs.rcx.toNat).toInt) ⋆
      (Outer E ⋆ X) := by
    rw [← hA7]
    exact store_at (by simp only [OP.off]; daddr) (oframe_store hm6 .nc _)
  sym =>
  kstep 2
  tactic =>
  rename_i tv af
  have htv : tv = BitVec.ofInt 64 v := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', BitVec.and_self,
      ofInt_bytes8]
  clear_value tv; subst htv
  have hS : OSaved E (setF b6 .nc (BitVec.ofNat 32 E.t.regs.rcx.toNat).toInt) := by
    subst hb6
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hz : BitVec.ofInt 64 v = 0
  · have hc : (BitVec.ofInt 64 v == BitVec.zero 64) = true := by
      rw [hz]; rfl
    simp only [hc, ↓reduceIte, hz]
    exact .done _ ⟨_, ⟨hm7, hS,
      by simp (config := { zetaDelta := true }) only [OP.off]; bv_omega, rfl, rfl,
      by simp only [ofInt_bytes8], rfl, rfl,
      by rw [Track4.Sp.IO.ofNat32_toNat]; simp, rfl, rfl, rfl⟩, rfl⟩
  · have hc : (BitVec.ofInt 64 v == BitVec.zero 64) = false := by
      rw [beq_eq_false_iff_ne]; exact hz
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hz]
    exact .done _ ⟨_, ⟨hm7, hS,
      by simp (config := { zetaDelta := true }) only [OP.off]; bv_omega, rfl, rfl,
      by simp only [ofInt_bytes8], rfl, rfl,
      by rw [Track4.Sp.IO.ofNat32_toNat]; simp, rfl, rfl, rfl⟩, rfl⟩

end Entry

end Track4.Sp.Search.Othernode
