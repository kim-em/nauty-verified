import Track4.Sp.Lib.IO

/-!
# `exit` and the end of `nv_start` in the sparse image

Both flush the output buffer (`flush_out`, inlined: a `write_all(1, outbuf, outlen)` loop) and
then make the `exit` system call (`sys_exit`, inlined) with the low 32 bits of the status
sign-extended.

* `sparse_exit_spec`: `exit(status)` (chunk 9). From `OutState os.out O`, every execution ends
  with exit status `status mod 256`, having written exactly `O`, all to standard output.
* `sparse_nv_start_tail_spec`: the code of `nv_start` (chunk 15) after `call main` returns (the
  return address `sparseNvStartRet`), with `main`'s result in `eax`. The same conclusion.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn
open Track4.Sparse Track4.Dense Track4.Sp.IO

section exitC
attribute [local instance] chunk009_layout

theorem exitC_sys9 : sparseProg[996 + 9]? = some syscallD := by
  have := sparseProg_getElem? 9 (by decide) 9 (by decide)
  rw [chunk009_off] at this
  rw [this]; decide

theorem exitC_sys26 : sparseProg[996 + 26]? = some syscallD := by
  have := sparseProg_getElem? 9 (by decide) 26 (by decide)
  rw [chunk009_off] at this
  rw [this]; decide

theorem run009 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat} {Q : MachineState → Prop}
    (hk : k ≤ 39)
    (h : Eventually (step1 chunk009.toExecutable) Q ⟨s, chunk009.toExecutable.addrOf k⟩)
    (hQ : ∀ m, Q m → Eventually (Proc.step sparseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, sparseProg.toExecutable.addrOf (996 + k)⟩, os, none⟩ := by
  rw [← chunk009_addrOf' k hk]
  exact lift (by rw [sparseImage_exe]; exact chunk009_eventually' h) hQ

theorem pc009 {k : Nat} (hk : k ≤ 39) {m : MachineState} (h : m.pc = chunk009.toExecutable.addrOf k) :
    m = ⟨m.data, sparseProg.toExecutable.addrOf (996 + k)⟩ := by
  rw [← chunk009_addrOf' k hk, ← h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem exitC_pre_sys (st : BitVec 32) (m0 : Mem 64) (s : MachineData) (len w : Nat)
    (hinv : FlushInv st len w s m0) :
    Eventually (step1 chunk009.toExecutable)
      (fun st' => st'.pc = chunk009.toExecutable.addrOf 9 ∧ FlushInv st len w st'.data m0 ∧
        st'.data.regs.rax.toNat = 1)
      ⟨s, chunk009.toExecutable.addrOf 7⟩ := by
  obtain ⟨hrdi, hrsi, hrdx, hr8, hdm⟩ := hinv
  sym =>
  kstep 2
  tactic =>
  exact .done _ ⟨rfl, ⟨hrdi, hrsi, hrdx, hr8, hdm⟩, by simp [hrdi]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem exitC_post_sys (st : BitVec 32) (m0 : Mem 64) (s : MachineData) (len w c : Nat)
    (hinv : FlushInv st len w s m0) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c) (hc : 1 ≤ c)
    (hc' : c ≤ len - w) (hlen : len ≤ 65536) :
    Eventually (step1 chunk009.toExecutable)
      (fun st' => (w + c < len ∧ st'.pc = chunk009.toExecutable.addrOf 7 ∧
          FlushInv st len (w + c) st'.data m0) ∨
        (w + c = len ∧ st'.pc = chunk009.toExecutable.addrOf 17 ∧
          st'.data.regs.r8.toBitVec.setWidth 32 = st ∧ st'.data.dmem = m0))
      ⟨s, chunk009.toExecutable.addrOf 10⟩ := by
  obtain ⟨hrdi, hrsi, hrdx, hr8, hdm⟩ := hinv
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : (v == BitVec.zero 64) = false := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_sub] at this; omega
  clear_value v
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  rename_i v2 _
  have hv2 : v2 = BitVec.ofNat 64 c := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value v2; subst hv2
  have h1 : (BitVec.ofNat 64 c == BitVec.zero 64) = false := bv_ne_zero (by simp; omega)
  have h2 : (BitVec.ofNat 64 c).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [h1, h2]
  sym => kstep 1; tactic =>
  simp only [ite_False']
  sym => kstep 0; kstep 3; tactic =>
  rename_i v3 _
  have hv3 : v3 = BitVec.ofNat 64 (len - (w + c)) := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, hrdx]; omega
  clear_value v3; subst hv3
  by_cases hd : w + c = len
  · have h3 : (BitVec.ofNat 64 (len - (w + c)) == BitVec.zero 64) = true := by
      rw [hd, Nat.sub_self]; rfl
    simp only [h3]
    sym => kstep 0; tactic =>
    simp only [ite_False']
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨hd, rfl, hr8, hdm⟩)
  · have h3 : (BitVec.ofNat 64 (len - (w + c)) == BitVec.zero 64) = false :=
      bv_ne_zero (by simp; omega)
    simp only [h3]
    sym => kstep 0; tactic =>
    simp only [ite_True']
    sym => kstep 0; tactic =>
    rename_i v4 _ _
    have hv4 : v4 = outbufA + BitVec.ofNat 64 (w + c) := by
      simp (config := { zetaDelta := true }) only [hrax, hrsi, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [BitVec.ofNat_add]; bv_omega
    clear_value v4; subst hv4
    exact .done _ (Or.inl ⟨by omega, rfl, ⟨hrdi, rfl, by simp, hr8, hdm⟩⟩)

/-- The `write_all(1, outbuf, len)` loop: from the loop head it writes the rest of the buffer
and reaches `L17`. -/
theorem exitC_loop (st : BitVec 32) (m0 : Mem 64) (len : Nat) (buf : List UInt8)
    (F : Mem 64 → Prop) (hbuf : m0 =⋆ Eq (buf.At outbufA) ⋆ F) (hlen : len ≤ buf.length)
    (hlen' : len ≤ 65536) (hbl : buf.length ≤ 2 ^ 64) (O0 : List UInt8) (Q : Proc → Prop)
    (k : ∀ (s : MachineData) (os : OS), s.regs.r8.toBitVec.setWidth 32 = st → s.dmem = m0 →
      os.out.flatMap (·.2) = O0 ++ buf.take len → (∀ x ∈ os.out, x.1 = 1) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseProg.toExecutable.addrOf (996 + 17)⟩, os, none⟩) :
    ∀ (d w : Nat) (s : MachineData) (os : OS), len - w = d → w < len → FlushInv st len w s m0 →
      os.out.flatMap (·.2) = O0 ++ buf.take w → (∀ x ∈ os.out, x.1 = 1) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseProg.toExecutable.addrOf (996 + 7)⟩, os, none⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro w s os hd hw hinv hout hfd
  refine run009 (by omega) (exitC_pre_sys st m0 s len w hinv) fun m ⟨hpc, hinv', hrax⟩ => ?_
  rw [pc009 (by omega) hpc]
  obtain ⟨hrdi, hrsi, hrdx, hr8, hdm⟩ := hinv'
  refine sparse_sys_write exitC_sys9 (hdm ▸ hbuf) hbl w (len - w) (by omega) (by omega) hrax
    (by rw [toNat_of_toBitVec hrdi]; rfl) hrsi (by rw [toNat_of_toBitVec hrdx, BitVec.toNat_ofNat]; omega)
    fun rcx r11 c hc1 hc2 => ?_
  obtain ⟨hout', hfd'⟩ := out_snoc (c := c) hout hfd
  have hinv2 : FlushInv st len w
      { m.data with regs := sysRegs m.data.regs rcx r11 (BitVec.ofNat 64 c) } m0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [sysRegs, Reg64s.set64, *]
  refine run009 (k := 10) (by omega)
    (exitC_post_sys st m0 _ len w c hinv2 (by simp [sysRegs, Reg64s.set64]) hc1 hc2 hlen') ?_
  rintro m' (⟨hlt, hpc', hinv3⟩ | ⟨heq, hpc', hr8', hdm'⟩)
  · rw [pc009 (by omega) hpc']
    exact ih (len - (w + c)) (by omega) (w + c) _ _ rfl hlt hinv3 hout' hfd'
  · rw [pc009 (by omega) hpc']
    exact k _ _ hr8' hdm' (heq ▸ hout') hfd'

end exitC

section exitC
attribute [local instance] chunk009_layout

theorem c9a1 : chunk009.toExecutable.addrOf 1 = 0x401e87 := by decide
theorem c9a19 : chunk009.toExecutable.addrOf 19 = 0x401ec3 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `exit` from its entry to the loop head (`outlen > 0`) or past the loop (`outlen = 0`). -/
theorem exitC_entry (t : MachineData) (len : Nat) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ cell 8 outlenA len ⋆ R) (hl' : len ≤ 65536) :
    Eventually (step1 chunk009.toExecutable)
      (fun st => (0 < len ∧ st.pc = chunk009.toExecutable.addrOf 7 ∧
          FlushInv (t.regs.rdi.toBitVec.setWidth 32) len 0 st.data t.dmem) ∨
        (len = 0 ∧ st.pc = chunk009.toExecutable.addrOf 17 ∧
          st.data.regs.r8.toBitVec.setWidth 32 = t.regs.rdi.toBitVec.setWidth 32 ∧
          st.data.dmem = t.dmem))
      ⟨t, chunk009.toExecutable.addrOf 0⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c9a1]
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep 5
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 len := by
    simp (config := { zetaDelta := true }) [ofInt_cell8]
    apply BitVec.eq_of_toNat_eq; simp
  clear_value v; subst hv
  by_cases hl : len = 0
  · subst hl
    simp only [show (BitVec.ofNat 64 0 == BitVec.zero 64) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inr ⟨by simp, rfl, ?_, rfl⟩)
    simp [ofNat32_toNat]
  · have hc : (BitVec.ofNat 64 len == BitVec.zero 64) = false := bv_ne_zero (by simp; omega)
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine .done _ (Or.inl ⟨by omega, rfl, ⟨rfl, by simp, ?_, ?_, rfl⟩⟩)
    · simp (config := { zetaDelta := true }) [ofInt_cell8]
    · simp [ofNat32_toNat]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- From `L401e68`: `outlen = 0`, then the `exit` system call with `rdi` the sign-extended
status. -/
theorem exitC_tail (st : BitVec 32) (s : MachineData) (len : Nat) (R : Mem 64 → Prop)
    (hm : s.dmem =⋆ cell 8 outlenA len ⋆ R) (hr8 : s.regs.r8.toBitVec.setWidth 32 = st) :
    Eventually (step1 chunk009.toExecutable)
      (fun st' => st'.pc = chunk009.toExecutable.addrOf 26 ∧ st'.data.regs.rax.toNat = 60 ∧
        st'.data.regs.rdi.toBitVec = BitVec.signExtend 64 st)
      ⟨s, chunk009.toExecutable.addrOf 17⟩ := by
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c9a19]
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep 7
  tactic =>
  refine .done _ ⟨rfl, by simp; rfl, ?_⟩
  simp [ofNat32_toNat, hr8]

end exitC

/-- `exit`'s entry in the sparse image. -/
noncomputable def sparseExit : Int64 := sparseProg.toExecutable.addrOf 996

/-- **`exit(status)`** in the sparse image: from `OutState os.out O`, every execution ends with
exit status `status mod 256` (`status` in `edi`; only its low byte matters), having written
exactly `O`, all to standard output. -/
theorem sparse_exit_spec (os : OS) (t : MachineData) (O : List UInt8) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ OutState os.out O ⋆ R) :
    Eventually (Proc.step sparseImage)
      (fun σ => σ.exit = some (t.regs.rdi.toNat % 256) ∧ WroteExactly σ.os O)
      ⟨⟨t, sparseExit⟩, os, none⟩ := by
  obtain ⟨len, buf, hbl, hlen, hfd, hO, hm⟩ := OutState.elim hm
  have hcap : bufCap = 65536 := rfl
  have hm1 : t.dmem =⋆ cell 8 outlenA len ⋆ (Eq (buf.At outbufA) ⋆ R) := by
    rw [← sep_assoc]; exact hm
  have hm2 : t.dmem =⋆ Eq (buf.At outbufA) ⋆ (cell 8 outlenA len ⋆ R) := by ecancel
  have tail : ∀ (s : MachineData) (os' : OS),
      s.regs.r8.toBitVec.setWidth 32 = t.regs.rdi.toBitVec.setWidth 32 → s.dmem = t.dmem →
      os'.out.flatMap (·.2) = os.out.flatMap (·.2) ++ buf.take len → (∀ x ∈ os'.out, x.1 = 1) →
      Eventually (Proc.step sparseImage)
        (fun σ => σ.exit = some (t.regs.rdi.toNat % 256) ∧ WroteExactly σ.os O)
        ⟨⟨s, sparseProg.toExecutable.addrOf (996 + 17)⟩, os', none⟩ := by
    intro s os' hr8 hdm hout hfd'
    refine run009 (by omega) (exitC_tail _ s len _ (hdm ▸ hm1) hr8) fun m ⟨hpc, hrax, hrdi⟩ => ?_
    rw [pc009 (by omega) hpc]
    refine exitC_sys26 |> fun h => sparse_sys_exit h hrax fun _ _ => ⟨?_, hfd', ?_⟩
    · dsimp only; rw [toNat_of_toBitVec hrdi, sext_mod256 _ _ rfl, UInt64.toNat_toBitVec]
    · rw [hout, hO]
  unfold sparseExit
  refine run009 (k := 0) (by omega) (exitC_entry t len _ hm1 (by omega)) ?_
  rintro m (⟨hpos, hpc, hinv⟩ | ⟨hz, hpc, hr8, hdm⟩)
  · rw [pc009 (by omega) hpc]
    exact exitC_loop _ _ len buf _ hm2 (by omega) (by omega) (by omega) _ _ tail _ 0 _ _ rfl hpos
      hinv (by simp) hfd
  · rw [pc009 (by omega) hpc]
    exact tail _ _ hr8 hdm (by simp [hz]) hfd

section startC
attribute [local instance] chunk015_layout

theorem startC_sys11 : sparseProg[1085 + 11]? = some syscallD := by
  have := sparseProg_getElem? 15 (by decide) 11 (by decide)
  rw [chunk015_off] at this
  rw [this]; decide

theorem startC_sys28 : sparseProg[1085 + 28]? = some syscallD := by
  have := sparseProg_getElem? 15 (by decide) 28 (by decide)
  rw [chunk015_off] at this
  rw [this]; decide

theorem run015 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat} {Q : MachineState → Prop}
    (hk : k ≤ 41)
    (h : Eventually (step1 chunk015.toExecutable) Q ⟨s, chunk015.toExecutable.addrOf k⟩)
    (hQ : ∀ m, Q m → Eventually (Proc.step sparseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, sparseProg.toExecutable.addrOf (1085 + k)⟩, os, none⟩ := by
  rw [← chunk015_addrOf' k hk]
  exact lift (by rw [sparseImage_exe]; exact chunk015_eventually' h) hQ

theorem pc015 {k : Nat} (hk : k ≤ 41) {m : MachineState} (h : m.pc = chunk015.toExecutable.addrOf k) :
    m = ⟨m.data, sparseProg.toExecutable.addrOf (1085 + k)⟩ := by
  rw [← chunk015_addrOf' k hk, ← h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem startC_pre_sys (st : BitVec 32) (m0 : Mem 64) (s : MachineData) (len w : Nat)
    (hinv : FlushInv st len w s m0) :
    Eventually (step1 chunk015.toExecutable)
      (fun st' => st'.pc = chunk015.toExecutable.addrOf 11 ∧ FlushInv st len w st'.data m0 ∧
        st'.data.regs.rax.toNat = 1)
      ⟨s, chunk015.toExecutable.addrOf 9⟩ := by
  obtain ⟨hrdi, hrsi, hrdx, hr8, hdm⟩ := hinv
  sym =>
  kstep 2
  tactic =>
  exact .done _ ⟨rfl, ⟨hrdi, hrsi, hrdx, hr8, hdm⟩, by simp [hrdi]; rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem startC_post_sys (st : BitVec 32) (m0 : Mem 64) (s : MachineData) (len w c : Nat)
    (hinv : FlushInv st len w s m0) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c) (hc : 1 ≤ c)
    (hc' : c ≤ len - w) (hlen : len ≤ 65536) :
    Eventually (step1 chunk015.toExecutable)
      (fun st' => (w + c < len ∧ st'.pc = chunk015.toExecutable.addrOf 9 ∧
          FlushInv st len (w + c) st'.data m0) ∨
        (w + c = len ∧ st'.pc = chunk015.toExecutable.addrOf 19 ∧
          st'.data.regs.r8.toBitVec.setWidth 32 = st ∧ st'.data.dmem = m0))
      ⟨s, chunk015.toExecutable.addrOf 12⟩ := by
  obtain ⟨hrdi, hrsi, hrdx, hr8, hdm⟩ := hinv
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : (v == BitVec.zero 64) = false := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_sub] at this; omega
  clear_value v
  simp only [hv, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  rename_i v2 _
  have hv2 : v2 = BitVec.ofNat 64 c := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value v2; subst hv2
  have h1 : (BitVec.ofNat 64 c == BitVec.zero 64) = false := bv_ne_zero (by simp; omega)
  have h2 : (BitVec.ofNat 64 c).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [h1, h2]
  sym => kstep 1; tactic =>
  simp only [ite_False']
  sym => kstep 0; kstep 3; tactic =>
  rename_i v3 _
  have hv3 : v3 = BitVec.ofNat 64 (len - (w + c)) := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, hrdx]; omega
  clear_value v3; subst hv3
  by_cases hd : w + c = len
  · have h3 : (BitVec.ofNat 64 (len - (w + c)) == BitVec.zero 64) = true := by
      rw [hd, Nat.sub_self]; rfl
    simp only [h3]
    sym => kstep 0; tactic =>
    simp only [ite_False']
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨hd, rfl, hr8, hdm⟩)
  · have h3 : (BitVec.ofNat 64 (len - (w + c)) == BitVec.zero 64) = false :=
      bv_ne_zero (by simp; omega)
    simp only [h3]
    sym => kstep 0; tactic =>
    simp only [ite_True']
    sym => kstep 0; tactic =>
    rename_i v4 _ _
    have hv4 : v4 = outbufA + BitVec.ofNat 64 (w + c) := by
      simp (config := { zetaDelta := true }) only [hrax, hrsi, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [BitVec.ofNat_add]; bv_omega
    clear_value v4; subst hv4
    exact .done _ (Or.inl ⟨by omega, rfl, ⟨hrdi, rfl, by simp, hr8, hdm⟩⟩)

/-- The `write_all(1, outbuf, len)` loop: from the loop head it writes the rest of the buffer
and reaches `L19`. -/
theorem startC_loop (st : BitVec 32) (m0 : Mem 64) (len : Nat) (buf : List UInt8)
    (F : Mem 64 → Prop) (hbuf : m0 =⋆ Eq (buf.At outbufA) ⋆ F) (hlen : len ≤ buf.length)
    (hlen' : len ≤ 65536) (hbl : buf.length ≤ 2 ^ 64) (O0 : List UInt8) (Q : Proc → Prop)
    (k : ∀ (s : MachineData) (os : OS), s.regs.r8.toBitVec.setWidth 32 = st → s.dmem = m0 →
      os.out.flatMap (·.2) = O0 ++ buf.take len → (∀ x ∈ os.out, x.1 = 1) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseProg.toExecutable.addrOf (1085 + 19)⟩, os, none⟩) :
    ∀ (d w : Nat) (s : MachineData) (os : OS), len - w = d → w < len → FlushInv st len w s m0 →
      os.out.flatMap (·.2) = O0 ++ buf.take w → (∀ x ∈ os.out, x.1 = 1) →
      Eventually (Proc.step sparseImage) Q ⟨⟨s, sparseProg.toExecutable.addrOf (1085 + 9)⟩, os, none⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro w s os hd hw hinv hout hfd
  refine run015 (by omega) (startC_pre_sys st m0 s len w hinv) fun m ⟨hpc, hinv', hrax⟩ => ?_
  rw [pc015 (by omega) hpc]
  obtain ⟨hrdi, hrsi, hrdx, hr8, hdm⟩ := hinv'
  refine sparse_sys_write startC_sys11 (hdm ▸ hbuf) hbl w (len - w) (by omega) (by omega) hrax
    (by rw [toNat_of_toBitVec hrdi]; rfl) hrsi (by rw [toNat_of_toBitVec hrdx, BitVec.toNat_ofNat]; omega)
    fun rcx r11 c hc1 hc2 => ?_
  obtain ⟨hout', hfd'⟩ := out_snoc (c := c) hout hfd
  have hinv2 : FlushInv st len w
      { m.data with regs := sysRegs m.data.regs rcx r11 (BitVec.ofNat 64 c) } m0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [sysRegs, Reg64s.set64, *]
  refine run015 (k := 12) (by omega)
    (startC_post_sys st m0 _ len w c hinv2 (by simp [sysRegs, Reg64s.set64]) hc1 hc2 hlen') ?_
  rintro m' (⟨hlt, hpc', hinv3⟩ | ⟨heq, hpc', hr8', hdm'⟩)
  · rw [pc015 (by omega) hpc']
    exact ih (len - (w + c)) (by omega) (w + c) _ _ rfl hlt hinv3 hout' hfd'
  · rw [pc015 (by omega) hpc']
    exact k _ _ hr8' hdm' (heq ▸ hout') hfd'

end startC

section startC
attribute [local instance] chunk015_layout

theorem c15a5 : chunk015.toExecutable.addrOf 5 = 0x401fba := by decide
theorem c15a21 : chunk015.toExecutable.addrOf 21 = 0x401feb := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `nv_start` after `call main`, to the loop head (`outlen > 0`) or past the loop. -/
theorem startC_entry (t : MachineData) (len : Nat) (R : Mem 64 → Prop)
    (hm : t.dmem =⋆ cell 8 outlenA len ⋆ R) (hl' : len ≤ 65536) :
    Eventually (step1 chunk015.toExecutable)
      (fun st => (0 < len ∧ st.pc = chunk015.toExecutable.addrOf 9 ∧
          FlushInv (t.regs.rax.toBitVec.setWidth 32) len 0 st.data t.dmem) ∨
        (len = 0 ∧ st.pc = chunk015.toExecutable.addrOf 19 ∧
          st.data.regs.r8.toBitVec.setWidth 32 = t.regs.rax.toBitVec.setWidth 32 ∧
          st.data.dmem = t.dmem))
      ⟨t, chunk015.toExecutable.addrOf 2⟩ := by
  sym =>
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c15a5]
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 len := by
    simp (config := { zetaDelta := true }) [ofInt_cell8]
    apply BitVec.eq_of_toNat_eq; simp
  clear_value v; subst hv
  by_cases hl : len = 0
  · subst hl
    simp only [show (BitVec.ofNat 64 0 == BitVec.zero 64) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine .done _ (Or.inr ⟨by simp, rfl, ?_, rfl⟩)
    simp [ofNat32_toNat]
  · have hc : (BitVec.ofNat 64 len == BitVec.zero 64) = false := bv_ne_zero (by simp; omega)
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine .done _ (Or.inl ⟨by omega, rfl, ⟨rfl, by simp, ?_, ?_, rfl⟩⟩)
    · simp (config := { zetaDelta := true }) [ofInt_cell8]
    · simp [ofNat32_toNat]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- From `L401f90`: `outlen = 0`, then the `exit` system call. -/
theorem startC_tail (st : BitVec 32) (s : MachineData) (len : Nat) (R : Mem 64 → Prop)
    (hm : s.dmem =⋆ cell 8 outlenA len ⋆ R) (hr8 : s.regs.r8.toBitVec.setWidth 32 = st) :
    Eventually (step1 chunk015.toExecutable)
      (fun st' => st'.pc = chunk015.toExecutable.addrOf 28 ∧ st'.data.regs.rax.toNat = 60 ∧
        st'.data.regs.rdi.toBitVec = BitVec.signExtend 64 st)
      ⟨s, chunk015.toExecutable.addrOf 19⟩ := by
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c15a21]
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep 7
  tactic =>
  refine .done _ ⟨rfl, by simp; rfl, ?_⟩
  simp [ofNat32_toNat, hr8]

end startC

/-- The return address of `nv_start`'s `call main`. -/
noncomputable def sparseNvStartRet : Int64 := sparseProg.toExecutable.addrOf (1085 + 2)

/-- **The end of `nv_start`** in the sparse image: once `main` returns (to `sparseNvStartRet`)
with its status in `eax` and `OutState os.out O`, every execution ends with exit status
`status mod 256`, having written exactly `O`, all to standard output. -/
theorem sparse_nv_start_tail_spec (os : OS) (t : MachineData) (O : List UInt8)
    (R : Mem 64 → Prop) (hm : t.dmem =⋆ OutState os.out O ⋆ R) :
    Eventually (Proc.step sparseImage)
      (fun σ => σ.exit = some (t.regs.rax.toNat % 256) ∧ WroteExactly σ.os O)
      ⟨⟨t, sparseNvStartRet⟩, os, none⟩ := by
  obtain ⟨len, buf, hbl, hlen, hfd, hO, hm⟩ := OutState.elim hm
  have hcap : bufCap = 65536 := rfl
  have hm1 : t.dmem =⋆ cell 8 outlenA len ⋆ (Eq (buf.At outbufA) ⋆ R) := by
    rw [← sep_assoc]; exact hm
  have hm2 : t.dmem =⋆ Eq (buf.At outbufA) ⋆ (cell 8 outlenA len ⋆ R) := by ecancel
  have tail : ∀ (s : MachineData) (os' : OS),
      s.regs.r8.toBitVec.setWidth 32 = t.regs.rax.toBitVec.setWidth 32 → s.dmem = t.dmem →
      os'.out.flatMap (·.2) = os.out.flatMap (·.2) ++ buf.take len → (∀ x ∈ os'.out, x.1 = 1) →
      Eventually (Proc.step sparseImage)
        (fun σ => σ.exit = some (t.regs.rax.toNat % 256) ∧ WroteExactly σ.os O)
        ⟨⟨s, sparseProg.toExecutable.addrOf (1085 + 19)⟩, os', none⟩ := by
    intro s os' hr8 hdm hout hfd'
    refine run015 (by omega) (startC_tail _ s len _ (hdm ▸ hm1) hr8) fun m ⟨hpc, hrax, hrdi⟩ => ?_
    rw [pc015 (by omega) hpc]
    refine startC_sys28 |> fun h => sparse_sys_exit h hrax fun _ _ => ⟨?_, hfd', ?_⟩
    · dsimp only; rw [toNat_of_toBitVec hrdi, sext_mod256 _ _ rfl, UInt64.toNat_toBitVec]
    · rw [hout, hO]
  unfold sparseNvStartRet
  refine run015 (k := 2) (by omega) (startC_entry t len _ hm1 (by omega)) ?_
  rintro m (⟨hpos, hpc, hinv⟩ | ⟨hz, hpc, hr8, hdm⟩)
  · rw [pc015 (by omega) hpc]
    exact startC_loop _ _ len buf _ hm2 (by omega) (by omega) (by omega) _ _ tail _ 0 _ _ rfl hpos
      hinv (by simp) hfd
  · rw [pc015 (by omega) hpc]
    exact tail _ _ hr8 hdm (by simp [hz]) hfd

end Track4.Sp.Fn
