import Track4.Sp.Fn.Search.Firstpath.Frame

/-!
# `firstpathnode0`: the entry block

* `body_of_call`: on entry (`SysV.Call D X`, `D ≥ 136`) the memory is the frame (unknown slots),
  the stack outside it and `X`.
* `seg_entry` (`0x403000`, index 0, to the `je` at `0x403025`): the six `push`es, `lab` and
  `ptn` to `r13`/`r14`, `level` to `ebx`, `sub $0x58, %rsp`, `tcnode_this = tcnode_parent->next`
  (the cell `pp`, value `v`, which `X` holds: `hx`), `numcells` and `tcnode_this` to their slots. Exit
  `AtTest`: at `L403520` (index 356, the allocation of a new `tcnode`) when
  `BitVec.ofInt 64 v = 0`, else at index 15 (`tcell = tcnode_this->tcellptr`).
* `sep_pull3`, `body_load`, `body_store`, `body_x_load`: frame and `X` accesses.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

theorem body_of_call {E : Env} {X : Mem 64 → Prop} (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (h : E.t.dmem =⋆ RetCell E.ra E.r ⋆ (Reserve E.D E.r ⋆ X)) : ∃ b, Body E b X E.t := by
  rw [reserve_split _ hD hD'] at h
  have e : (RetCell E.ra E.r ⋆ ((Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆
      Owned 136 (E.r - 136#64)) ⋆ X)) =
      (Owned 136 E.a ⋆ ((Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆ RetCell E.ra E.r) ⋆ X)) :=
    by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨b, hb⟩ := frame_of_owned h1
  exact ⟨b, m1, m2, hu, hd, hb, h2⟩

/-- After the entry block: the slots `b` (saved registers, `numcells`, `tcnode_this = v`),
`rsp` at the body's, the arguments where the body keeps them. -/
structure AtTest (E : Env) (b : FP → Int) (v : Int) (X : Mem 64 → Prop) (s : MachineData) :
    Prop where
  mem : Body E b X s
  saved : Saved E b
  rsp : s.regs.rsp.toBitVec = E.a
  df : s.df = E.t.df
  nc : b .nc = (BitVec.ofNat 32 E.t.regs.rcx.toNat).toInt
  tc : b .tcThis = (BitVec.ofInt 64 v).toInt
  rax : s.regs.rax.toBitVec = BitVec.ofInt 64 v
  r13 : s.regs.r13 = E.t.regs.rdi
  r14 : s.regs.r14 = E.t.regs.rsi
  ebx : s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32
  rbp : s.regs.rbp = E.t.regs.rbp
  r12 : s.regs.r12 = E.t.regs.r12
  r15 : s.regs.r15 = E.t.regs.r15
  r8 : s.regs.r8 = E.t.regs.r8

theorem body_x_load {E : Env} {b : FP → Int} {pp : BitVec 64} {v : Int} {Y : Mem 64 → Prop}
    {s : MachineData} (h : Body E b (cell 8 pp v ⋆ Y) s) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 v).At pp) ⋆ F := by
  have e : ((frameR E.a).At b ⋆ (Outer E ⋆ (cell 8 pp v ⋆ Y))) =
      (cell 8 pp v ⋆ ((frameR E.a).At b ⋆ (Outer E ⋆ Y))) := by ac_rfl
  have h' := h
  unfold Body at h'
  rw [e] at h'
  exact ⟨_, h'⟩

theorem body_load {E : Env} {b : FP → Int} {X : Mem 64 → Prop} {s : MachineData}
    (h : Body E b X s) (f : FP) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes f.width (b f)).At (E.a + BitVec.ofNat 64 f.off)) ⋆ F :=
  ⟨_, frame_load h f⟩

theorem body_store {E : Env} {b : FP → Int} {X : Mem 64 → Prop} {s : MachineData}
    (h : Body E b X s) (f : FP) (v : Int) :
    s.dmem.storeInt (E.a + BitVec.ofNat 64 f.off) f.width v =⋆
      (frameR E.a).At (setF b f v) ⋆ (Outer E ⋆ X) :=
  frame_store h f v

theorem sep_pull3 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ D))) :
    m =⋆ C ⋆ (A ⋆ (B ⋆ D)) := by
  have e : (A ⋆ (B ⋆ (C ⋆ D))) = (C ⋆ (A ⋆ (B ⋆ D))) := by ac_rfl
  rw [e] at h; exact h

section Entry
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The entry block, `0x403000` to the `je` at `0x403025`. -/
theorem seg_entry (E : Env) (b : FP → Int) (pp : BitVec 64) (v : Int) (X : Mem 64 → Prop)
    (hr8 : E.t.regs.r8.toBitVec = pp) (hm : Body E b X E.t)
    (hx : ∀ (m : Mem 64) (F : Mem 64 → Prop), (m =⋆ X ⋆ F) → ∃ F', m =⋆ cell 8 pp v ⋆ F') :
    Eventually (step1 chunk020.toExecutable) (fun st =>
      ∃ b', AtTest E b' v X st.data ∧
        st.pc = (if BitVec.ofInt 64 v = 0 then chunk020.toExecutable.addrOf 356
          else chunk020.toExecutable.addrOf 15))
      ⟨E.t, chunk020.toExecutable.addrOf 0⟩ := by
  have hm0 : E.t.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X) := hm
  clear hm
  obtain ⟨F0, h0⟩ : ∃ F, E.t.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .sR15⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h0 (by simp (config := { zetaDelta := true }) only [FP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have ha0 : a0 = E.a + BitVec.ofNat 64 0x80 := by
    simp (config := { zetaDelta := true }) only [FP.off]; bv_omega
  clear_value a0; subst ha0
  have hm1 := frame_store hm0 .sR15 E.t.regs.r15.toBitVec.toInt
  rw [show FP.sR15.width = 8 from rfl, show FP.sR15.off = 0x80 from rfl] at hm1
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  obtain ⟨F1, h1⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm1 .sR14⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h1 (by simp (config := { zetaDelta := true }) only [FP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = E.a + BitVec.ofNat 64 0x78 := by
    simp (config := { zetaDelta := true }) only [FP.off]; bv_omega
  clear_value a1; subst ha1
  have hm2 := frame_store hm1 .sR14 E.t.regs.r14.toBitVec.toInt
  rw [show FP.sR14.width = 8 from rfl, show FP.sR14.off = 0x78 from rfl] at hm2
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  obtain ⟨F2, h2⟩ : ∃ F, dm2 =⋆ _ ⋆ F := ⟨_, frame_load hm2 .sR13⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h2 (by simp (config := { zetaDelta := true }) only [FP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = E.a + BitVec.ofNat 64 0x70 := by
    simp (config := { zetaDelta := true }) only [FP.off]; bv_omega
  clear_value a2; subst ha2
  have hm3 := frame_store hm2 .sR13 E.t.regs.r13.toBitVec.toInt
  rw [show FP.sR13.width = 8 from rfl, show FP.sR13.off = 0x70 from rfl] at hm3
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  obtain ⟨F3, h3⟩ : ∃ F, dm3 =⋆ _ ⋆ F := ⟨_, frame_load hm3 .sR12⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h3 (by simp (config := { zetaDelta := true }) only [FP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = E.a + BitVec.ofNat 64 0x68 := by
    simp (config := { zetaDelta := true }) only [FP.off]; bv_omega
  clear_value a3; subst ha3
  have hm4 := frame_store hm3 .sR12 E.t.regs.r12.toBitVec.toInt
  rw [show FP.sR12.width = 8 from rfl, show FP.sR12.off = 0x68 from rfl] at hm4
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  obtain ⟨F4, h4⟩ : ∃ F, dm4 =⋆ _ ⋆ F := ⟨_, frame_load hm4 .sRbp⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h4 (by simp (config := { zetaDelta := true }) only [FP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = E.a + BitVec.ofNat 64 0x60 := by
    simp (config := { zetaDelta := true }) only [FP.off]; bv_omega
  clear_value a4; subst ha4
  have hm5 := frame_store hm4 .sRbp E.t.regs.rbp.toBitVec.toInt
  rw [show FP.sRbp.width = 8 from rfl, show FP.sRbp.off = 0x60 from rfl] at hm5
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  obtain ⟨F5, h5⟩ : ∃ F, dm5 =⋆ _ ⋆ F := ⟨_, frame_load hm5 .sRbx⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h5 (by simp (config := { zetaDelta := true }) only [FP.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = E.a + BitVec.ofNat 64 0x58 := by
    simp (config := { zetaDelta := true }) only [FP.off]; bv_omega
  clear_value a5; subst ha5
  have hm6 := frame_store hm5 .sRbx E.t.regs.rbx.toBitVec.toInt
  rw [show FP.sRbx.width = 8 from rfl, show FP.sRbx.off = 0x58 from rfl] at hm6
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  generalize hb6 : setF _ FP.sRbx _ = b6 at hm6
  obtain ⟨Fx, hx⟩ : ∃ F, dm6 =⋆ Eq ((Int.toBytes 8 v).At pp) ⋆ F := by
    have e : ((frameR E.a).At b6 ⋆ (Outer E ⋆ X)) = (X ⋆ ((frameR E.a).At b6 ⋆ Outer E)) := by
      ac_rfl
    rw [e] at hm6
    have hm6' := hm6
    rw [← e] at hm6
    exact hx _ _ hm6'
  obtain ⟨Fn, hn⟩ : ∃ F, dm6 =⋆ _ ⋆ F := ⟨_, frame_load hm6 .nc⟩
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hx (by rw [← hr8]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hn (by simp only [FP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA7 : Mem.storeInt dm6 _ 4 _ = dm7
  have hm7 : dm7 =⋆ (frameR E.a).At (setF b6 .nc (BitVec.ofNat 32 E.t.regs.rcx.toNat).toInt) ⋆
      (Outer E ⋆ X) := by
    rw [← hA7]
    exact store_at (by simp only [FP.off]; daddr) (frame_store hm6 .nc _)
  obtain ⟨Ft, ht⟩ : ∃ F, dm7 =⋆ _ ⋆ F := ⟨_, frame_load hm7 .tcThis⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at ht (by simp only [FP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA8 : Mem.storeInt dm7 _ 8 _ = dm8
  have hm8 : dm8 =⋆ (frameR E.a).At (setF (setF b6 .nc (BitVec.ofNat 32 E.t.regs.rcx.toNat).toInt)
      .tcThis (BitVec.ofInt 64 v).toInt) ⋆ (Outer E ⋆ X) := by
    rw [← hA8]
    simp only [ofInt_bytes8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact store_at (by simp only [FP.off]; daddr) (frame_store hm7 .tcThis _)
  sym =>
  kstep 2
  tactic =>
  rename_i tv af
  have htv : tv = BitVec.ofInt 64 v := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', BitVec.and_self,
      ofInt_bytes8]
  clear_value tv; subst htv
  have hS : Saved E (setF (setF b6 .nc (BitVec.ofNat 32 E.t.regs.rcx.toNat).toInt)
      .tcThis (BitVec.ofInt 64 v).toInt) := by
    subst hb6
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hz : BitVec.ofInt 64 v = 0
  · have hc : (BitVec.ofInt 64 v == BitVec.zero 64) = true := by
      rw [hz]; rfl
    simp only [hc, ↓reduceIte, hz]
    exact .done _ ⟨_, ⟨hm8, hS,
      by simp (config := { zetaDelta := true }) only [FP.off]; bv_omega, rfl, rfl, rfl,
      by simp only [ofInt_bytes8], rfl, rfl,
      by rw [Track4.Sp.IO.ofNat32_toNat]; simp, rfl, rfl, rfl, rfl⟩, rfl⟩
  · have hc : (BitVec.ofInt 64 v == BitVec.zero 64) = false := by
      rw [beq_eq_false_iff_ne]; exact hz
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hz]
    exact .done _ ⟨_, ⟨hm8, hS,
      by simp (config := { zetaDelta := true }) only [FP.off]; bv_omega, rfl, rfl, rfl,
      by simp only [ofInt_bytes8], rfl, rfl,
      by rw [Track4.Sp.IO.ofNat32_toNat]; simp, rfl, rfl, rfl, rfl⟩, rfl⟩

end Entry

end Track4.Sp.Search.Firstpath
