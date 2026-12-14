import Track4.Sp.Fn.Harness.MainA
import Track4.Sp.Fn.Harness.MainAddr

/-!
# The sparse `main` (chunk 0): from the entry to the first `nauty_zalloc`'s return

`head_seg`: the prologue (`pro_seg`), `nv_read()` for `n`, `s8_seg`, `nauty_zalloc(4 n)` (the
colour array). The frame below the saved registers is `sp = rsp₀ - 376` (six pushes and
`sub $0x148`); the memory is described by `Stat` (the statics `sparsenauty` needs), `Top` (the
return address, the saved registers, the caller's frame) and `Low` (the stack below `main`'s
frame, for callees).

The 328-byte frame at `sp` (`frame_split`): `0x10` (`n`, then the loops' index), `0x1c`
(`n - 1`, 4 bytes), `0x20` (`orbits`), `0x28` (`n`), `0x30` (`4 n`), `0x38` (`n`), `0x8`
(loop bounds), `sg` at `0x40` (80 bytes), `canong` at `0x90` (80), `stats` at `0xe0` (88).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN Track4.Sp.Fn.Harness.Entry
open Track4.SparseDispatch (NausparseAt)

theorem sep_cast {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (e : P = Q) : Q m := e ▸ h

/-- The statics `main` passes on to `sparsenauty`, as a fresh image has them. -/
def Stat : Mem 64 → Prop :=
  optR.At optInit ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆
    (NautilAt ⋆ NausparseAt 0 0))))

/-- Above `main`'s frame `sp`: the return address, the saved registers, the caller's frame. -/
def Top (sp : BitVec 64) (t0 : MachineData) (ra : Int64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  RetCell ra (sp + 376) ⋆ (Saved (sp + 376) t0 ⋆ R)

/-- The stack below `main`'s frame and its callees' return-address slot. -/
abbrev Low (n : Nat) (sp : BitVec 64) : Mem 64 → Prop := Reserve (mainStackS n - 384) (sp - 8)

theorem nautyStack_lt {n : Nat} (h : n ≤ 65536) : nautyStack n < 2 ^ 60 := by
  simp only [nautyStack, Track4.Sp.Search.nodeStack, Track4.Sp.Search.nodeK,
    Track4.Sp.Dispatch.dispatchDepth, Track4.SparseDispatch.refineSgD, Track4.SparseDispatch.sortD]; omega

theorem mainStackS_lt {n : Nat} (hn : n ≤ 65536) : mainStackS n < 2 ^ 61 := by
  have := nautyStack_lt hn; simp only [mainStackS, sparsenautyStack]; omega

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
    Reserve (mainStackS n) R = Owned 8 (R - 8) ⋆ (Owned 8 (R - 16) ⋆ (Owned 8 (R - 24) ⋆
      (Owned 8 (R - 32) ⋆ (Owned 8 (R - 40) ⋆ (Owned 8 (R - 48) ⋆ (Owned 8 (R - 384) ⋆
      (Owned 328 (R - 376) ⋆ Reserve (mainStackS n - 384) (R - 384)))))))) := by
  have hL := mainStackS_lt hn
  have hL0 : 384 ≤ mainStackS n := by simp only [mainStackS, sparsenautyStack]; omega
  rw [reserve_cut _ 384 _ hL0 (by omega), show R - BitVec.ofNat 64 384 = R - 384 from rfl]
  have h384 : Reserve 384 R = Owned 8 (R - 384) ⋆ (Owned 328 (R - 376) ⋆ (Owned 8 (R - 48) ⋆
      (Owned 8 (R - 40) ⋆ (Owned 8 (R - 32) ⋆ (Owned 8 (R - 24) ⋆ (Owned 8 (R - 16) ⋆
      Owned 8 (R - 8))))))) := by
    rw [Reserve, show (384 : Nat) = 8 + (328 + (8 + (8 + (8 + (8 + (8 + 8)))))) from rfl,
      Owned.split 8 _ _ (by omega), Owned.split 328 _ _ (by omega), Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega)]
    have a1 : R - BitVec.ofNat 64 (8 + (328 + (8 + (8 + (8 + (8 + (8 + 8))))))) = R - 384 := by
      bv_omega
    have a2 : R - 384 + BitVec.ofNat 64 8 = R - 376 := by bv_omega
    have a3 : R - 376 + BitVec.ofNat 64 328 = R - 48 := by bv_omega
    have a4 : R - 48 + BitVec.ofNat 64 8 = R - 40 := by bv_omega
    have a5 : R - 40 + BitVec.ofNat 64 8 = R - 32 := by bv_omega
    have a6 : R - 32 + BitVec.ofNat 64 8 = R - 24 := by bv_omega
    have a7 : R - 24 + BitVec.ofNat 64 8 = R - 16 := by bv_omega
    have a8 : R - 16 + BitVec.ofNat 64 8 = R - 8 := by bv_omega
    rw [a1, a2, a3, a4, a5, a6, a7, a8]
  rw [h384]
  ac_rfl

/-- `main`'s 328-byte frame at `sp`, as the prologue's stores use it. -/
theorem frame_split (sp : BitVec 64) :
    Owned 328 sp = Owned 16 sp ⋆ (Owned 8 (sp + 16) ⋆ (Owned 16 (sp + 24) ⋆ (Owned 8 (sp + 40) ⋆
      (Owned 8 (sp + 48) ⋆ Owned 272 (sp + 56))))) := by
  rw [show (328 : Nat) = 16 + (8 + (16 + (8 + (8 + 272)))) from rfl, Owned.split 16 _ _ (by omega),
    Owned.split 8 _ _ (by omega), Owned.split 16 _ _ (by omega), Owned.split 8 _ _ (by omega),
    Owned.split 8 _ _ (by omega)]
  have a1 : sp + BitVec.ofNat 64 16 = sp + 16 := rfl
  have a2 : sp + 16 + BitVec.ofNat 64 8 = sp + 24 := by bv_omega
  have a3 : sp + 24 + BitVec.ofNat 64 16 = sp + 40 := by bv_omega
  have a4 : sp + 40 + BitVec.ofNat 64 8 = sp + 48 := by bv_omega
  have a5 : sp + 48 + BitVec.ofNat 64 8 = sp + 56 := by bv_omega
  rw [a1, a2, a3, a4, a5]

theorem reserve0 (x : BitVec 64) : Reserve 0 x = emp := by simp [Reserve]

/-- `main`'s frame after the prologue's stores: `n` (`0x10`, `0x28`) and `4 n` (`0x30`). -/
def Fr0 (n : Nat) (sp : BitVec 64) : Mem 64 → Prop :=
  Owned 16 sp ⋆ (cell 8 (sp + 16) (n : Int) ⋆ (Owned 16 (sp + 24) ⋆ (cell 8 (sp + 40) (n : Int) ⋆
    (cell 8 (sp + 48) ((4 * n : Nat) : Int) ⋆ Owned 272 (sp + 56)))))

section Head
attribute [local instance] chunk000_layout

/-- After `nauty_zalloc(4 n)` returns (`pc = addrOf 20`): the colour array `p` (zeroed). -/
def Z1 (n : Nat) (xs : List Int) (sp : BitVec 64) (t0 : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (out0 : List (Nat × List UInt8)) (os : OS) (s : MachineData) : Prop :=
  ∃ (p : Nat) (I : List UInt8),
    s.regs.rsp.toBitVec = sp ∧ s.df = false ∧
    s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧ 0 < p ∧ p + 4 * n ≤ 2 ^ 47 ∧
    s.regs.r14.toBitVec = BitVec.ofNat 64 (4 * n) ∧ s.regs.rbp.toBitVec = 0#64 ∧
    s.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1) ∧ os.out = out0 ∧ LinesLeft xs I ∧
    (s.dmem =⋆ Heap ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ (Fr0 n sp ⋆
      (Owned 8 (sp - 8) ⋆ (Low n sp ⋆ (InState os.stdin I ⋆ (OutState out0 [] ⋆
      (Stat ⋆ Top sp t0 ra R))))))))

set_option maxHeartbeats 4000000 in
/-- `main` from its entry to the return of `nauty_zalloc(4 n)`: the prologue, `nv_read()`
returning `n` (the `jle` at `0x40101d` is not taken: `0 < n`), the first allocation. -/
theorem head_seg {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (xs : List Int)
    (R : Mem 64 → Prop) (ra : Int64) (os : OS) (t : MachineData) (hn0 : 0 < n) (hn : n ≤ 65536)
    (hpre : MainPre G ((n : Int) :: xs) R ra os t) {P : Proc → Prop}
    (hk : ∀ os' s, Z1 n xs (t.regs.rsp.toBitVec - 376) t ra R os.out os' s → TT s →
      Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 20⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨t, sparseMain⟩, os, none⟩ := by
  obtain ⟨⟨hal, hdf, hm⟩, htt⟩ := hpre
  obtain ⟨r, hr⟩ : ∃ r, t.regs.rsp.toBitVec = r := ⟨_, rfl⟩
  rw [hr, main_stack_split r n hn] at hm
  have hal0 : r.toNat % 16 = 8 := by rw [← hr]; exact hal
  rw [hr] at hk
  have hL := mainStackS_lt hn
  have hL0 : 408 ≤ mainStackS n := by simp only [mainStackS, sparsenautyStack]; omega
  rw [← c0_main]
  refine lift_tt (by
    rw [sparseImage_exe]
    exact chunk000_eventually' (pro_seg t (Owned 328 (r - 376) ⋆ (Reserve (mainStackS n - 384) (r - 384) ⋆
      (RetCell ra r ⋆ MainMem os.stdin (decimalLines ((n : Int) :: xs)) os.out R))) (by rw [hr]; ecancel)))
    htt ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf1, -, hm1⟩ htt1
  simp only at hpc hrsp hdf1 hm1 htt1 ⊢
  subst hpc
  rw [hr] at hrsp hm1
  rw [c0_read8]
  obtain ⟨hra, hll⟩ := readsAs_lines (x := (n : Int)) (xs := xs) (Or.inl rfl) (by omega) (by omega)
  refine ProcSpec.call (ProcSpec.tt (Track3.SpNvRead.t3s_nv_read_spec _ _ _ (Saved r t ⋆ (Owned 328 (r - 376) ⋆
    (Reserve (mainStackS n - 384) (r - 384) ⋆ (RetCell ra r ⋆ (Heap ⋆ (Stat ⋆ (OutState os.out [] ⋆ R)))))))
    (chunk000.toExecutable.addrOf 8))) ⟨⟨⟨?_, by rw [hdf1, hdf], ?_⟩, hra⟩, htt1⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; have := hal0; bv_omega
  · rw [hrsp, reserve0, emp_sep]
    unfold MainMem at hm1; unfold Stat; ecancel
  rintro os1 s ⟨⟨hout, ⟨hrsp2, hdf2, -, hm2⟩, hrax, -, -⟩, htt2⟩
  have hsp : s.regs.rsp.toBitVec = r - 376 := by rw [hrsp2, hrsp]; bv_omega
  rw [hrsp, reserve0, emp_sep, frame_split, reserve_cut _ 24 _ (by omega) (by omega)] at hm2
  have hm3 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 16) ⋆ (Owned 8 (s.regs.rsp.toBitVec + 40) ⋆
      (Owned 8 (s.regs.rsp.toBitVec + 48) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (Owned 16 (r - 376) ⋆ (Owned 16 (r - 376 + 24) ⋆ (Owned 272 (r - 376 + 56) ⋆
      (Reserve 24 (r - 384) ⋆
      (Reserve (mainStackS n - 384 - 24) (r - 384 - BitVec.ofNat 64 24) ⋆
      (InState os1.stdin (10 :: decimalLines xs) ⋆ (Saved r t ⋆ (RetCell ra r ⋆
      (Heap ⋆ (Stat ⋆ (OutState os.out [] ⋆ R)))))))))))))) := by
    rw [hsp, show r - 376 - 8 = r - 384 by bv_omega]; ecancel
  refine lift_tt (by
    rw [sparseImage_exe]
    exact chunk000_eventually' (s8_seg s n _ hn0 hn hrax hm3)) htt2 ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hrsp3, hdf3, hrdi, hr14, hrbp, hr13, -, -, -, hm4⟩ htt3
  simp only at hpc2 hrsp3 hdf3 hrdi hr14 hrbp hr13 hm4 htt3 ⊢
  subst hpc2
  rw [hsp, show r - 376 - 8 = r - 384 by bv_omega] at hrsp3 hm4
  rw [c0_z20]
  refine ProcSpec.call (ProcSpec.tt (sparse_nauty_zalloc_cells 4 n (cell 8 (r - 376 + 16) (n : Int) ⋆
      (cell 8 (r - 376 + 40) (n : Int) ⋆
      (cell 8 (r - 376 + 48) ((4 * n : Nat) : Int) ⋆
      (Owned 16 (r - 376) ⋆ (Owned 16 (r - 376 + 24) ⋆ (Owned 272 (r - 376 + 56) ⋆
      (Reserve (mainStackS n - 384 - 24) (r - 384 - BitVec.ofNat 64 24) ⋆
      (InState os1.stdin (10 :: decimalLines xs) ⋆ (Saved r t ⋆ (RetCell ra r ⋆
      (Stat ⋆ (OutState os.out [] ⋆ R)))))))))))) (chunk000.toExecutable.addrOf 20)))
    ⟨⟨⟨?_, by rw [hdf3, hdf2], ?_⟩, ?_, by omega⟩, htt3⟩ ?_
  · show d2.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp3]; have := hal0; bv_omega
  · rw [hrsp3]; ecancel
  · rw [← UInt64.toNat_toBitVec, hrdi, BitVec.toNat_ofNat]; omega
  rintro os2 s2 ⟨⟨hos2, p, hrax2, -, hp0, hp, hrsp4, hdf4, hsav4, hm5⟩, htt4⟩
  rw [hos2]
  refine hk os1 s2 ⟨p, 10 :: decimalLines xs, by rw [hrsp4, hrsp3]; bv_omega, hdf4, hrax2, hp0, hp,
    by rw [hsav4.2.2.2.2.1]; exact hr14, by rw [hsav4.2.1]; exact hrbp,
    by rw [hsav4.2.2.2.1]; exact hr13, hout, hll, ?_⟩ htt4
  rw [hrsp3] at hm5
  have e1 : r - 376 + 376 = r := by bv_omega
  have e2 : r - 376 - 8 = r - 384 := by bv_omega
  unfold Top Fr0 Low
  rw [e1, e2, reserve_cut _ 24 _ (by omega) (by omega)]
  exact sep_cast hm5 (by ac_rfl)

end Head

end Track4.Sp.Fn.Harness.Main
