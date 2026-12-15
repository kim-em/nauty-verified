import Track4.Fn.T3Refa.GrowDefs

/-!
# `t3_refa`'s grow path: the pushes and the pops (Tier A)

`g_push` (directives 10 to 17): `push %rdi … push %r9; sub $8, %rsp`, the six argument registers
saved below the entry `rsp` (`SavedF`). `g_pop` (directives 70 to 78): `add $8, %rsp; pop %r9 …
pop %rdi; jmp t3_refine`, the six registers restored from `SavedF`.
-/

namespace Track3.Refa

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Fn

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- The six saved argument registers of `t` below `r`. -/
def SavedF (r : BitVec 64) (t : MachineData) : Mem 64 → Prop :=
  Track4.cell 8 (r - 8#64) t.regs.rdi.toBitVec.toInt ⋆
  (Track4.cell 8 (r - 16#64) t.regs.rsi.toBitVec.toInt ⋆
  (Track4.cell 8 (r - 24#64) t.regs.rdx.toBitVec.toInt ⋆
  (Track4.cell 8 (r - 32#64) t.regs.rcx.toBitVec.toInt ⋆
  (Track4.cell 8 (r - 40#64) t.regs.r8.toBitVec.toInt ⋆
    Track4.cell 8 (r - 48#64) t.regs.r9.toBitVec.toInt))))

/-- The owned 48 bytes the pushes fill. -/
def Slots (r : BitVec 64) : Mem 64 → Prop :=
  Owned 8 (r - 8#64) ⋆ (Owned 8 (r - 16#64) ⋆ (Owned 8 (r - 24#64) ⋆ (Owned 8 (r - 32#64) ⋆
    (Owned 8 (r - 40#64) ⋆ Owned 8 (r - 48#64)))))

/-- The slot a push writes, from the remaining owned slots. -/
theorem push_pre {m : Mem 64} {a : BitVec 64} {A F : Mem 64 → Prop}
    (h : m =⋆ A ⋆ (Owned 8 a ⋆ F)) :
    ∃ bs : List UInt8, bs.length = 8 ∧ (m =⋆ Eq (bs.At a) ⋆ (A ⋆ F)) := by
  have e : A ⋆ (Owned 8 a ⋆ F) = Owned 8 a ⋆ (A ⋆ F) := by ac_rfl
  rw [e] at h
  exact Owned.elim h

/-- After the push: the done cells `A` grow by one. -/
theorem push_post {m : Mem 64} {a : BitVec 64} {bs : List UInt8} {A F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ (A ⋆ F)) (hl : bs.length = 8) (v : Int) :
    m.storeInt a 8 v =⋆ (A ⋆ Track4.cell 8 a v) ⋆ F := by
  have := Mem.storeInt_sep _ 8 bs _ _ ⟨h, hl⟩ v
  have e2 : (A ⋆ Track4.cell 8 a v) ⋆ F = Track4.cell 8 a v ⋆ (A ⋆ F) := by ac_rfl
  rw [e2]; exact this

/-- Move the part `B` of the right-hand side to the front. -/
theorem dig {m : Mem 64} {A G B C : Mem 64 → Prop} (h : m =⋆ A ⋆ G)
    (k : ∀ m', G m' → (B ⋆ C) m') : m =⋆ B ⋆ (A ⋆ C) := by
  have h' : m =⋆ A ⋆ (B ⋆ C) := sep_mono (fun _ h => h) k h
  have e : A ⋆ (B ⋆ C) = B ⋆ (A ⋆ C) := by ac_rfl
  rw [e] at h'; exact h'

theorem pop_val (x : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt)) = x.toBitVec := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

/-- Each saved cell in front. -/
theorem savedF_pick {r : BitVec 64} {t : MachineData} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ SavedF r t ⋆ F) :
    (∃ F, m =⋆ Track4.cell 8 (r - 8#64) t.regs.rdi.toBitVec.toInt ⋆ F) ∧ (∃ F, m =⋆ Track4.cell 8 (r - 16#64) t.regs.rsi.toBitVec.toInt ⋆ F) ∧
    (∃ F, m =⋆ Track4.cell 8 (r - 24#64) t.regs.rdx.toBitVec.toInt ⋆ F) ∧ (∃ F, m =⋆ Track4.cell 8 (r - 32#64) t.regs.rcx.toBitVec.toInt ⋆ F) ∧
    (∃ F, m =⋆ Track4.cell 8 (r - 40#64) t.regs.r8.toBitVec.toInt ⋆ F) ∧ (∃ F, m =⋆ Track4.cell 8 (r - 48#64) t.regs.r9.toBitVec.toInt ⋆ F) := by
  have e1 : SavedF r t ⋆ F = Track4.cell 8 (r - 8#64) t.regs.rdi.toBitVec.toInt ⋆ ((Track4.cell 8 (r - 16#64) t.regs.rsi.toBitVec.toInt ⋆ Track4.cell 8 (r - 24#64) t.regs.rdx.toBitVec.toInt ⋆ Track4.cell 8 (r - 32#64) t.regs.rcx.toBitVec.toInt ⋆ Track4.cell 8 (r - 40#64) t.regs.r8.toBitVec.toInt ⋆ Track4.cell 8 (r - 48#64) t.regs.r9.toBitVec.toInt) ⋆ F) := by
    unfold SavedF; ac_rfl
  have e2 : SavedF r t ⋆ F = Track4.cell 8 (r - 16#64) t.regs.rsi.toBitVec.toInt ⋆ ((Track4.cell 8 (r - 8#64) t.regs.rdi.toBitVec.toInt ⋆ Track4.cell 8 (r - 24#64) t.regs.rdx.toBitVec.toInt ⋆ Track4.cell 8 (r - 32#64) t.regs.rcx.toBitVec.toInt ⋆ Track4.cell 8 (r - 40#64) t.regs.r8.toBitVec.toInt ⋆ Track4.cell 8 (r - 48#64) t.regs.r9.toBitVec.toInt) ⋆ F) := by
    unfold SavedF; ac_rfl
  have e3 : SavedF r t ⋆ F = Track4.cell 8 (r - 24#64) t.regs.rdx.toBitVec.toInt ⋆ ((Track4.cell 8 (r - 8#64) t.regs.rdi.toBitVec.toInt ⋆ Track4.cell 8 (r - 16#64) t.regs.rsi.toBitVec.toInt ⋆ Track4.cell 8 (r - 32#64) t.regs.rcx.toBitVec.toInt ⋆ Track4.cell 8 (r - 40#64) t.regs.r8.toBitVec.toInt ⋆ Track4.cell 8 (r - 48#64) t.regs.r9.toBitVec.toInt) ⋆ F) := by
    unfold SavedF; ac_rfl
  have e4 : SavedF r t ⋆ F = Track4.cell 8 (r - 32#64) t.regs.rcx.toBitVec.toInt ⋆ ((Track4.cell 8 (r - 8#64) t.regs.rdi.toBitVec.toInt ⋆ Track4.cell 8 (r - 16#64) t.regs.rsi.toBitVec.toInt ⋆ Track4.cell 8 (r - 24#64) t.regs.rdx.toBitVec.toInt ⋆ Track4.cell 8 (r - 40#64) t.regs.r8.toBitVec.toInt ⋆ Track4.cell 8 (r - 48#64) t.regs.r9.toBitVec.toInt) ⋆ F) := by
    unfold SavedF; ac_rfl
  have e5 : SavedF r t ⋆ F = Track4.cell 8 (r - 40#64) t.regs.r8.toBitVec.toInt ⋆ ((Track4.cell 8 (r - 8#64) t.regs.rdi.toBitVec.toInt ⋆ Track4.cell 8 (r - 16#64) t.regs.rsi.toBitVec.toInt ⋆ Track4.cell 8 (r - 24#64) t.regs.rdx.toBitVec.toInt ⋆ Track4.cell 8 (r - 32#64) t.regs.rcx.toBitVec.toInt ⋆ Track4.cell 8 (r - 48#64) t.regs.r9.toBitVec.toInt) ⋆ F) := by
    unfold SavedF; ac_rfl
  have e6 : SavedF r t ⋆ F = Track4.cell 8 (r - 48#64) t.regs.r9.toBitVec.toInt ⋆ ((Track4.cell 8 (r - 8#64) t.regs.rdi.toBitVec.toInt ⋆ Track4.cell 8 (r - 16#64) t.regs.rsi.toBitVec.toInt ⋆ Track4.cell 8 (r - 24#64) t.regs.rdx.toBitVec.toInt ⋆ Track4.cell 8 (r - 32#64) t.regs.rcx.toBitVec.toInt ⋆ Track4.cell 8 (r - 40#64) t.regs.r8.toBitVec.toInt) ⋆ F) := by
    unfold SavedF; ac_rfl
  rw [e1] at h; have h1 := h; rw [← e1, e2] at h; have h2 := h; rw [← e2, e3] at h; have h3 := h
  rw [← e3, e4] at h; have h4 := h; rw [← e4, e5] at h; have h5 := h; rw [← e5, e6] at h
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h⟩⟩

set_option maxHeartbeats 4000000 in
/-- **The pushes**, from `.Lra_grow` to the body (directive 18). -/
theorem g_push [WellFormedLayout refaProg] (t : MachineData) {F : Mem 64 → Prop}
    (h : t.dmem =⋆ Slots t.regs.rsp.toBitVec ⋆ F) :
    Eventually (step1 refaProg.toExecutable)
      (fun st => st.pc = refaProg.toExecutable.addrOf 18 ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ st.data.df = t.df ∧
        SavedRegs t st.data ∧ st.data.rom = t.rom ∧
        (st.data.dmem =⋆ SavedF t.regs.rsp.toBitVec t ⋆ F))
      ⟨t, refaProg.toExecutable.addrOf 10⟩ := by
  have h0 : t.dmem =⋆ emp ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 16#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 24#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 32#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 40#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 48#64) ⋆ F)))))) := by
    unfold Slots at h
    rw [emp_sep]
    have e : (Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 16#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 24#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 32#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 40#64) ⋆ Owned 8 (t.regs.rsp.toBitVec - 48#64)))))) ⋆ F =
      Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 16#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 24#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 32#64) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 40#64) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 48#64) ⋆ F))))) := by
      ac_rfl
    rw [e] at h; exact h
  obtain ⟨b1, hl1, hb1⟩ := push_pre h0
  sym =>
  kstep 1
  tactic =>
  rename_i v1
  have hv1 : v1 = t.regs.rsp.toBitVec - 8#64 := by
    simp (config := { zetaDelta := true }) only <;> bv_omega
  clear_value v1; subst hv1
  have hm1 := push_post hb1 hl1 t.regs.rdi.toBitVec.toInt
  generalize Mem.storeInt t.dmem _ 8 _ = dm1 at hm1 ⊢
  obtain ⟨b2, hl2, hb2⟩ := push_pre hm1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb2 (by simp (config := { zetaDelta := true }) only <;> bv_omega)
  case h_len => exact hl2
  kstep 0
  tactic =>
  rename_i v2
  have hv2 : v2 = t.regs.rsp.toBitVec - 16#64 := by
    simp (config := { zetaDelta := true }) only <;> bv_omega
  clear_value v2; subst hv2
  have hm2 := push_post hb2 hl2 t.regs.rsi.toBitVec.toInt
  generalize Mem.storeInt dm1 _ 8 _ = dm2 at hm2 ⊢
  obtain ⟨b3, hl3, hb3⟩ := push_pre hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb3 (by simp (config := { zetaDelta := true }) only <;> bv_omega)
  case h_len => exact hl3
  kstep 0
  tactic =>
  rename_i v3
  have hv3 : v3 = t.regs.rsp.toBitVec - 24#64 := by
    simp (config := { zetaDelta := true }) only <;> bv_omega
  clear_value v3; subst hv3
  have hm3 := push_post hb3 hl3 t.regs.rdx.toBitVec.toInt
  generalize Mem.storeInt dm2 _ 8 _ = dm3 at hm3 ⊢
  obtain ⟨b4, hl4, hb4⟩ := push_pre hm3
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb4 (by simp (config := { zetaDelta := true }) only <;> bv_omega)
  case h_len => exact hl4
  kstep 0
  tactic =>
  rename_i v4
  have hv4 : v4 = t.regs.rsp.toBitVec - 32#64 := by
    simp (config := { zetaDelta := true }) only <;> bv_omega
  clear_value v4; subst hv4
  have hm4 := push_post hb4 hl4 t.regs.rcx.toBitVec.toInt
  generalize Mem.storeInt dm3 _ 8 _ = dm4 at hm4 ⊢
  obtain ⟨b5, hl5, hb5⟩ := push_pre hm4
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb5 (by simp (config := { zetaDelta := true }) only <;> bv_omega)
  case h_len => exact hl5
  kstep 0
  tactic =>
  rename_i v5
  have hv5 : v5 = t.regs.rsp.toBitVec - 40#64 := by
    simp (config := { zetaDelta := true }) only <;> bv_omega
  clear_value v5; subst hv5
  have hm5 := push_post hb5 hl5 t.regs.r8.toBitVec.toInt
  generalize Mem.storeInt dm4 _ 8 _ = dm5 at hm5 ⊢
  obtain ⟨b6, hl6, hb6⟩ := push_pre hm5
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hb6 (by simp (config := { zetaDelta := true }) only <;> bv_omega)
  case h_len => exact hl6
  kstep 0
  tactic =>
  rename_i v6
  have hv6 : v6 = t.regs.rsp.toBitVec - 48#64 := by
    simp (config := { zetaDelta := true }) only <;> bv_omega
  clear_value v6; subst hv6
  have hm6 := push_post hb6 hl6 t.regs.r9.toBitVec.toInt
  generalize Mem.storeInt dm5 _ 8 _ = dm6 at hm6 ⊢
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · simp (config := { zetaDelta := true }) only <;> bv_omega
  · have e : ((((((emp ⋆ Track4.cell 8 (t.regs.rsp.toBitVec - 8#64) t.regs.rdi.toBitVec.toInt) ⋆
        Track4.cell 8 (t.regs.rsp.toBitVec - 16#64) t.regs.rsi.toBitVec.toInt) ⋆
        Track4.cell 8 (t.regs.rsp.toBitVec - 24#64) t.regs.rdx.toBitVec.toInt) ⋆
        Track4.cell 8 (t.regs.rsp.toBitVec - 32#64) t.regs.rcx.toBitVec.toInt) ⋆
        Track4.cell 8 (t.regs.rsp.toBitVec - 40#64) t.regs.r8.toBitVec.toInt) ⋆
        Track4.cell 8 (t.regs.rsp.toBitVec - 48#64) t.regs.r9.toBitVec.toInt) ⋆ F =
        SavedF t.regs.rsp.toBitVec t ⋆ F := by
      unfold SavedF; rw [emp_sep]; ac_rfl
    rw [e] at hm6; exact hm6

set_option maxHeartbeats 4000000 in
/-- **The pops**, from `.Lra_done` (directive 70) to the `jmp t3_refine`'s target. -/
theorem g_pop [WellFormedLayout refaProg] (t s : MachineData) {F : Mem 64 → Prop}
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64)
    (h : s.dmem =⋆ SavedF t.regs.rsp.toBitVec t ⋆ F) :
    Eventually (step1 refaProg.toExecutable)
      (fun st => st.pc = refaProg.toExecutable.addrOf 79 + -3451 ∧
        st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec ∧
        st.data.regs.rdi = t.regs.rdi ∧ st.data.regs.rsi = t.regs.rsi ∧
        st.data.regs.rdx = t.regs.rdx ∧ st.data.regs.rcx = t.regs.rcx ∧
        st.data.regs.r8 = t.regs.r8 ∧ st.data.regs.r9 = t.regs.r9 ∧ SavedRegs s st.data ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.rom = s.rom)
      ⟨s, refaProg.toExecutable.addrOf 70⟩ := by
  obtain ⟨⟨F1, hc1⟩, ⟨F2, hc2⟩, ⟨F3, hc3⟩, ⟨F4, hc4⟩, ⟨F5, hc5⟩, ⟨F6, hc6⟩⟩ := savedF_pick h
  unfold Track4.cell at hc1 hc2 hc3 hc4 hc5 hc6
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hc6 (by simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hc5 (by simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hc4 (by simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hc3 (by simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hc2 (by simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hc1 (by simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym => kstep 1; tactic =>
  refine .done _ ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega
  all_goals (simp (config := { zetaDelta := true }) only [pop_val])

end Track3.Refa
