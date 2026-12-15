import Track4.Fn.Harness.MainAddr

/-!
# `main` (chunk 0): from the entry to the first `nauty_zalloc`'s return

`head_seg`: the prologue (`pro_seg`), `nv_read()` for `n`, `s8_seg`, `nauty_zalloc(4 n)`.
The frame below the saved registers is `sp = rsp₀ - 232`; the memory is described by
`Stat` (the statics `densenauty` needs), `Top` (the return address, the saved registers, the
caller's frame) and `Low` (the stack below `main`'s frame, for callees).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Entry

/-- The statics `main` passes on to `densenauty`, as a fresh image has them. -/
def Stat : Mem 64 → Prop :=
  optR.At optInit ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆
    (NautilAt ⋆ NaugraphAt 0 0))))

/-- Above `main`'s frame `sp`: the return address, the saved registers, the caller's frame. -/
def Top (sp : BitVec 64) (t0 : MachineData) (ra : Int64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  RetCell ra (sp + 232) ⋆ (Saved (sp + 232) t0 ⋆ R)

/-- The stack below `main`'s frame and its callees' return-address slot. -/
abbrev Low (n : Nat) (sp : BitVec 64) : Mem 64 → Prop := Reserve (mainStack n - 240) (sp - 8)

theorem mainStack_lt {n : Nat} (hn : n ≤ 65536) : mainStack n < 2 ^ 61 := by
  have := nautyStack_lt hn; simp only [mainStack]; omega

theorem reserve_cut (L e : Nat) (x : BitVec 64) (h : e ≤ L) (hL : L < 2 ^ 64) :
    Reserve L x = Reserve e x ⋆ Reserve (L - e) (x - BitVec.ofNat 64 e) := by
  obtain ⟨j, rfl⟩ : ∃ j, L = j + e := ⟨L - e, by omega⟩
  rw [Nat.add_sub_cancel]
  simp only [Reserve]
  rw [Owned.split j e _ (by omega), sep_comm]
  have e1 : x - BitVec.ofNat 64 (j + e) + BitVec.ofNat 64 j = x - BitVec.ofNat 64 e := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e2 : x - BitVec.ofNat 64 e - BitVec.ofNat 64 j = x - BitVec.ofNat 64 (j + e) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2]

/-- `main`'s stack at entry (`R = rsp₀`). -/
theorem main_stack_split (R : BitVec 64) (n : Nat) (hn : n ≤ 65536) :
    Reserve (mainStack n) R = Owned 8 (R - 8) ⋆ (Owned 8 (R - 16) ⋆ (Owned 8 (R - 24) ⋆
      (Owned 8 (R - 32) ⋆ (Owned 8 (R - 40) ⋆ (Owned 8 (R - 48) ⋆ (Owned 8 (R - 240) ⋆
      (Owned 184 (R - 232) ⋆ Reserve (mainStack n - 240) (R - 240)))))))) := by
  have hL := mainStack_lt hn
  have hL0 : 240 ≤ mainStack n := by simp only [mainStack]; omega
  rw [reserve_cut _ 240 _ hL0 (by omega), show R - BitVec.ofNat 64 240 = R - 240 from rfl]
  have h240 : Reserve 240 R = Owned 8 (R - 240) ⋆ (Owned 184 (R - 232) ⋆ (Owned 8 (R - 48) ⋆
      (Owned 8 (R - 40) ⋆ (Owned 8 (R - 32) ⋆ (Owned 8 (R - 24) ⋆ (Owned 8 (R - 16) ⋆
      Owned 8 (R - 8))))))) := by
    rw [Reserve, show (240 : Nat) = 8 + (184 + (8 + (8 + (8 + (8 + (8 + 8)))))) from rfl,
      Owned.split 8 _ _ (by omega), Owned.split 184 _ _ (by omega), Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega)]
    have a1 : R - BitVec.ofNat 64 (8 + (184 + (8 + (8 + (8 + (8 + (8 + 8))))))) = R - 240 := by
      bv_omega
    have a2 : R - 240 + BitVec.ofNat 64 8 = R - 232 := by bv_omega
    have a3 : R - 232 + BitVec.ofNat 64 184 = R - 48 := by bv_omega
    have a4 : R - 48 + BitVec.ofNat 64 8 = R - 40 := by bv_omega
    have a5 : R - 40 + BitVec.ofNat 64 8 = R - 32 := by bv_omega
    have a6 : R - 32 + BitVec.ofNat 64 8 = R - 24 := by bv_omega
    have a7 : R - 24 + BitVec.ofNat 64 8 = R - 16 := by bv_omega
    have a8 : R - 16 + BitVec.ofNat 64 8 = R - 8 := by bv_omega
    rw [a1, a2, a3, a4, a5, a6, a7, a8]
  rw [h240]
  ac_rfl

/-- `main`'s 184-byte frame at `sp`, as the prologue's stores use it. -/
theorem frame_split (sp : BitVec 64) :
    Owned 184 sp = Owned 8 sp ⋆ (Owned 32 (sp + 8) ⋆ (Owned 4 (sp + 40) ⋆ (Owned 4 (sp + 44) ⋆
      Owned 136 (sp + 48)))) := by
  rw [show (184 : Nat) = 8 + (32 + (4 + (4 + 136))) from rfl, Owned.split 8 _ _ (by omega),
    Owned.split 32 _ _ (by omega), Owned.split 4 _ _ (by omega), Owned.split 4 _ _ (by omega)]
  have a1 : sp + BitVec.ofNat 64 8 + BitVec.ofNat 64 32 = sp + 40 := by bv_omega
  have a2 : sp + 40 + BitVec.ofNat 64 4 = sp + 44 := by bv_omega
  have a3 : sp + 44 + BitVec.ofNat 64 4 = sp + 48 := by bv_omega
  rw [a1, a2, a3]; rfl

theorem reserve0 (x : BitVec 64) : Reserve 0 x = emp := by simp [Reserve]

/-- `main`'s frame after the prologue's stores: `n`, `m = (n - 1) / 64 + 1` and `n - 1`. -/
def Fr0 (n : Nat) (sp : BitVec 64) : Mem 64 → Prop :=
  cell 8 sp (n : Int) ⋆ (Owned 32 (sp + 8) ⋆ (cell 4 (sp + 40) (((n - 1) / 64 + 1 : Nat) : Int) ⋆
    (cell 4 (sp + 44) ((n - 1 : Nat) : Int) ⋆ Owned 136 (sp + 48))))

section Head
attribute [local instance] chunk000_layout

/-- After `nauty_zalloc(4 n)` returns (`pc = addrOf 22`): the colour array `p` (zeroed). -/
def Z1 (n : Nat) (xs : List Int) (sp : BitVec 64) (t0 : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (out0 : List (Nat × List UInt8)) (os : OS) (s : MachineData) : Prop :=
  ∃ (p : Nat) (I : List UInt8),
    s.regs.rsp.toBitVec = sp ∧ s.df = false ∧
    s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧ 0 < p ∧ p + 4 * n ≤ 2 ^ 47 ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 (4 * n) ∧ s.regs.rbp.toBitVec = BitVec.ofNat 64 n ∧
    s.regs.r15.toBitVec = BitVec.ofNat 64 (n - 1) ∧ os.out = out0 ∧ LinesLeft xs I ∧
    (s.dmem =⋆ Heap ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ (Fr0 n sp ⋆
      (Owned 8 (sp - 8) ⋆ (Low n sp ⋆ (InState os.stdin I ⋆ (OutState out0 [] ⋆
      (Stat ⋆ Top sp t0 ra R))))))))

set_option maxHeartbeats 4000000 in
/-- `main` from its entry to the return of `nauty_zalloc(4 n)`: the prologue, `nv_read()`
returning `n` (the `jle` at `0x40101c` is not taken: `0 < n`), the first allocation. -/
theorem head_seg {n k : Nat} (G : Hex.GraphIso.Colored n k) (xs : List Int) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (hn0 : 0 < n) (hn : n ≤ 65536)
    (hpre : MainPre G ((n : Int) :: xs) R ra os t) {P : Proc → Prop}
    (hk : ∀ os' s, Z1 n xs (t.regs.rsp.toBitVec - 232) t ra R os.out os' s → TT s →
      Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 22⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨t, denseMain⟩, os, none⟩ := by
  obtain ⟨⟨hal, hdf, hm⟩, htt⟩ := hpre
  obtain ⟨r, hr⟩ : ∃ r, t.regs.rsp.toBitVec = r := ⟨_, rfl⟩
  rw [hr, main_stack_split r n hn] at hm
  have hal0 : r.toNat % 16 = 8 := by rw [← hr]; exact hal
  rw [hr] at hk
  have hL := mainStack_lt hn
  have hL0 : 264 ≤ mainStack n := by simp only [mainStack]; omega
  rw [← c0_main]
  refine lift_tt (by
    rw [denseImage_exe]
    exact chunk000_eventually' (pro_seg t (Owned 184 (r - 232) ⋆ (Reserve (mainStack n - 240) (r - 240) ⋆
      (RetCell ra r ⋆ MainMem os.stdin (decimalLines ((n : Int) :: xs)) os.out R))) (by rw [hr]; ecancel)))
    htt ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf1, -, hm1⟩ htt1
  simp only at hpc hrsp hdf1 hm1 htt1 ⊢
  subst hpc
  rw [hr] at hrsp hm1
  rw [c0_read8]
  obtain ⟨hra, hll⟩ := readsAs_lines (x := (n : Int)) (xs := xs) (Or.inl rfl) (by omega) (by omega)
  refine ProcSpec.call (ProcSpec.tt (Track3.NvRead.t3_nv_read_spec _ _ _ (Saved r t ⋆ (Owned 184 (r - 232) ⋆
    (Reserve (mainStack n - 240) (r - 240) ⋆ (RetCell ra r ⋆ (Heap ⋆ (Stat ⋆ (OutState os.out [] ⋆ R)))))))
    (chunk000.toExecutable.addrOf 8))) ⟨⟨⟨?_, by rw [hdf1, hdf], ?_⟩, hra⟩, htt1⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; have := hal0; bv_omega
  · rw [hrsp, reserve0, emp_sep]
    unfold MainMem at hm1; unfold Stat; ecancel
  rintro os1 s ⟨⟨hout, ⟨hrsp2, hdf2, -, hm2⟩, hrax, -, -⟩, htt2⟩
  have hsp : s.regs.rsp.toBitVec = r - 232 := by rw [hrsp2, hrsp]; bv_omega
  rw [hrsp, reserve0, emp_sep, frame_split, reserve_cut _ 24 _ (by omega) (by omega)] at hm2
  have hm3 : s.dmem =⋆ Owned 8 s.regs.rsp.toBitVec ⋆ (Owned 4 (s.regs.rsp.toBitVec + 40) ⋆
      (Owned 4 (s.regs.rsp.toBitVec + 44) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (Owned 32 (r - 232 + 8) ⋆ (Owned 136 (r - 232 + 48) ⋆ (Reserve 24 (r - 240) ⋆
      (Reserve (mainStack n - 240 - 24) (r - 240 - BitVec.ofNat 64 24) ⋆
      (InState os1.stdin (10 :: decimalLines xs) ⋆ (Saved r t ⋆ (RetCell ra r ⋆
      (Heap ⋆ (Stat ⋆ (OutState os.out [] ⋆ R))))))))))))) := by
    rw [hsp, show r - 232 - 8 = r - 240 by bv_omega]; ecancel
  refine lift_tt (by
    rw [denseImage_exe]
    exact chunk000_eventually' (s8_seg s n _ hn0 hn hrax hm3)) htt2 ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hrsp3, hdf3, hrdi, hr12, hrbp, hr15, -, -, -, hm4⟩ htt3
  simp only at hpc2 hrsp3 hdf3 hrdi hr12 hrbp hr15 hm4 htt3 ⊢
  subst hpc2
  rw [hsp, show r - 232 - 8 = r - 240 by bv_omega] at hrsp3 hm4
  rw [c0_z22]
  refine ProcSpec.call (ProcSpec.tt (dense_nauty_zalloc_cells 4 n (cell 8 (r - 232) (n : Int) ⋆
      (cell 4 (r - 232 + 40) (((n - 1) / 64 + 1 : Nat) : Int) ⋆
      (cell 4 (r - 232 + 44) ((n - 1 : Nat) : Int) ⋆
      (Owned 32 (r - 232 + 8) ⋆ (Owned 136 (r - 232 + 48) ⋆
      (Reserve (mainStack n - 240 - 24) (r - 240 - BitVec.ofNat 64 24) ⋆
      (InState os1.stdin (10 :: decimalLines xs) ⋆ (Saved r t ⋆ (RetCell ra r ⋆
      (Stat ⋆ (OutState os.out [] ⋆ R))))))))))) (chunk000.toExecutable.addrOf 22)))
    ⟨⟨⟨?_, by rw [hdf3, hdf2], ?_⟩, ?_, by omega⟩, htt3⟩ ?_
  · show d2.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp3]; have := hal0; bv_omega
  · rw [hrsp3]; ecancel
  · rw [← UInt64.toNat_toBitVec, hrdi, BitVec.toNat_ofNat]; omega
  rintro os2 s2 ⟨⟨hos2, p, hrax2, -, hp0, hp, hrsp4, hdf4, hsav4, hm5⟩, htt4⟩
  rw [hos2]
  refine hk os1 s2 ⟨p, 10 :: decimalLines xs, by rw [hrsp4, hrsp3]; bv_omega, hdf4, hrax2, hp0, hp,
    by rw [hsav4.2.2.1]; exact hr12, by rw [hsav4.2.1]; exact hrbp,
    by rw [hsav4.2.2.2.2.2]; exact hr15, hout, hll, ?_⟩ htt4
  rw [hrsp3] at hm5
  have e1 : r - 232 + 232 = r := by bv_omega
  have e2 : r - 232 - 8 = r - 240 := by bv_omega
  unfold Top Fr0 Low
  rw [e1, e2, reserve_cut _ 24 _ (by omega) (by omega)]
  exact sep_cast hm5 (by ac_rfl)

end Head

end Track4.Fn.Harness.Main
