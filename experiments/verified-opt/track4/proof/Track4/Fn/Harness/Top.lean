import Track4.Fn.Harness.Entry
import Track4.Fn.Harness.Start
import Track4.Fn.Harness.Densenauty
import Track4.Statement
import Track4.Fn.Harness.MainBit

/-!
# From `main`'s contract to the end-to-end statement

`MainContract` is the contract `main` (chunk 0, `0x401000`) must meet: called as `nv_start`
calls it, with the memory `dense_entry_mem` gives (`MainMem`), standard input encoding `G`
(`Encodes G ins`), it returns 0 with the output `decimalLines (expected G)` buffered.

`dense_correct_of_main`: `MainContract → DenseCorrect denseImage denseStackNeed`, composing
`_start` (`start_seg`), `nv_start`'s head (`nvstart_head`), `main`, and the end of `nv_start`
(`dense_nv_start_tail_spec`: flush, `exit`). This is a segment lemma: the end-to-end theorem
is `dense_correct_of_main dense_main_spec` once `main` is proved.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Top
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.Entry Track4.Fn.Harness.Start Track4.Fn.Harness.DN
open NautyVerified.Statement Hex.GraphIso

/-! ## Read-only memory at entry -/

/-- At entry, data memory holds no byte of the read-only segment `[0x40d000, 0x40f168)`. -/
theorem entry_absent {stdin : List UInt8} {sb : Nat} {σ : Proc}
    (h : EntryState denseImage stdin sb σ) (b : BitVec 64) (n : Nat)
    (hb : 0x40d000 ≤ b.toNat) (hbn : b.toNat + n ≤ 0x40f168) : Absent b n σ.m.data.dmem := by
  obtain ⟨stack, hsl, hmem⟩ := h.mem
  have hrseg : (0x40d000, densePiece_d000 ++ (densePiece_e000 ++ densePiece_f000)) ∈
      denseImage.segments ++ denseImage.romSegments := by
    rw [dense_romSegments]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hap := h.stackApartData _ hrseg
  have hlow := h.stackLow
  have hhigh := h.stackHigh
  simp only [List.length_append, densePiece_d000_length, densePiece_e000_length,
    densePiece_f000_length, Apart] at hap
  unfold userTop at hhigh
  rw [← UInt64.toNat_toBitVec] at hap hlow hhigh
  generalize σ.m.data.regs.rsp.toBitVec = rsp at hmem hlow hhigh hap
  have hsaN : (rsp - BitVec.ofNat 64 sb).toNat = rsp.toNat - sb := by
    have hs : (BitVec.ofNat 64 sb).toNat = sb := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs]; omega), hs]
  have hp := densePiece_10000_length
  intro i hi hk
  have hbi : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hmem, dense_dataMem] at hk
  simp only [Mem.storeBytes, union_eq, mem_union_iff] at hk
  rcases hk with hk | hk
  · have := at_key hk (by simp only [List.length_append, List.length_replicate, hp]; decide)
    simp only [List.length_append, List.length_replicate, hp, hbi] at this
    simp at this; omega
  · have := at_key hk (by rw [hsl, hsaN]; omega)
    rw [hsl, hsaN, hbi] at this; omega

/-- The read-only tables are readable at entry. -/
theorem entry_tt {stdin : List UInt8} {sb : Nat} {σ : Proc}
    (h : EntryState denseImage stdin sb σ) : TT σ.m.data :=
  ⟨⟨⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩,
    ⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩,
    ⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩,
    ⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩⟩,
    ⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩,
    ⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩⟩

/-! ## `main`'s contract -/

/-- The stack `main` needs below its return address: its 232-byte frame and pushes, the 32
bytes of `densenauty`'s arguments and padding, `densenauty`'s return address, and
`densenauty`'s need (with slack; the other callees need less). -/
abbrev mainStack (n : Nat) : Nat := 512 + (144 + nautyStack n)

/-- The process stack the end-to-end theorem needs: `main`'s, and the 24 bytes of `_start`'s
and `nv_start`'s return addresses and padding. -/
abbrev denseStackNeed (n : Nat) : Nat := mainStack n + 24

/-- `main`'s entry in the dense image (chunk 0, `0x401000`). -/
noncomputable def denseMain : Int64 := denseProg.toExecutable.addrOf 0

/-- The memory at `main`'s entry besides the stack: the options as `.data` has them,
`dispatch_graph`, `stdout`, the empty heap, the fresh statics, the input (logical input `I`),
the output (nothing buffered), and a frame. -/
def MainMem (stdin I : List UInt8) (out : List (Nat × List UInt8)) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  optR.At optInit ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Heap ⋆ (nautyR.At (fun _ => 0) ⋆
    (NautilAt ⋆ (NaugraphAt 0 0 ⋆ (InState stdin I ⋆ (OutState out [] ⋆ R))))))))

/-- `main`'s precondition: called with `mainStack n` bytes of stack, the input `ins`, the
read-only tables readable. -/
def MainPre {n k : Nat} (_G : Colored n k) (ins : List Int) (R : Mem 64 → Prop) (ra : Int64)
    (os : OS) (t : MachineData) : Prop :=
  SysV.Call (mainStack n) (MainMem os.stdin (decimalLines ins) os.out R) ra t ∧ TT t

/-- `main`'s postcondition: it returns 0, with `expected G` written to the output stream. -/
def MainPost {n k : Nat} (G : Colored n k) (ra : Int64) (_os : OS) (t : MachineData) (os' : OS)
    (s : MachineData) : Prop :=
  SysV.Ret (mainStack n) (OutState os'.out (decimalLines (expected G)) ⋆ Junk) ra t s ∧
    s.regs.rax.toBitVec = 0

/-- **`main`'s contract**, for every coloured graph in the domain and every input encoding it.
Besides `MainPre` and the readable `bit[]` table, the precondition places the stack: `main`'s
`rsp` at entry lies in `[mainStack n, 2^47]` (a stack-placement fact the caller discharges from
the entry state, not a correctness hypothesis; `densenauty` needs `&stats` below `2^47`). -/
def MainContract : Prop :=
  ∀ {n k : Nat} (G : Colored n k) (ins : List Int) (R : Mem 64 → Prop) (ra : Int64),
    Encodes G ins → 0 < n → n ≤ maxN → k ≤ maxN →
    ProcSpec denseImage denseMain ra
      (fun os t => MainPre G ins R ra os t ∧ RomInv denseImage.romMem MainBit.mainBitA 512 t ∧
        mainStack n ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat ≤ 2 ^ 47)
      (MainPost G ra)

/-! ## Addresses -/

section A1
attribute [local instance] chunk001_layout
theorem c1a0 : chunk001.toExecutable.addrOf 0 = 0x4013b0 := by decide
theorem c1a3 : chunk001.toExecutable.addrOf 3 + 2965 = 0x401f50 := by decide
end A1

section A15
attribute [local instance] chunk015_layout
theorem c15a0 : chunk015.toExecutable.addrOf 0 = 0x401f50 := by decide
theorem c15a2 : chunk015.toExecutable.addrOf 2 + (-3929) = 0x401000 := by decide
end A15

section A0
attribute [local instance] chunk000_layout
theorem c0a0 : chunk000.toExecutable.addrOf 0 = 0x401000 := by decide
end A0

theorem entry_eq : denseImage.entry = denseProg.toExecutable.addrOf (253 + 0) := by
  rw [← chunk001_addrOf' 0 (by decide), c1a0]; rfl

theorem nvstart_eq : (0x401f50 : Int64) = denseProg.toExecutable.addrOf (1087 + 0) := by
  rw [← chunk015_addrOf' 0 (by decide), c15a0]

theorem main_eq : (0x401000 : Int64) = denseMain := by
  rw [denseMain, ← chunk000_addrOf' 0 (by decide), c0a0]

theorem nvret_eq : (letI := chunk015_layout; chunk015.toExecutable.addrOf 2) = denseNvStartRet := by
  rw [denseNvStartRet, chunk015_addrOf' 2 (by decide)]

/-! ## The stack at entry -/

theorem owned_split_at (a b : BitVec 64) (i j : Nat) (hb : b = a + BitVec.ofNat 64 i)
    (h : i + j ≤ 2 ^ 64) : Owned (i + j) a = Owned i a ⋆ Owned j b := by
  rw [hb]; exact Owned.split i j a h

/-- The entry stack as `_start`, `nv_start` and `main` use it. -/
theorem stack_split (r : BitVec 64) (sb K : Nat) (hK : K + 24 ≤ sb) (hr : sb ≤ r.toNat)
    (hr' : r.toNat < 2 ^ 64) :
    Owned sb (r - BitVec.ofNat 64 sb) =
      Owned (sb - (K + 24)) (r - BitVec.ofNat 64 sb) ⋆ (Reserve K (r - 24) ⋆
        (Owned 8 (r - 24) ⋆ (Owned 8 (r - 16) ⋆ Owned 8 (r - 8)))) := by
  have e : sb = (sb - (K + 24)) + (K + (8 + (8 + 8))) := by omega
  rw [congrArg (Owned · (r - BitVec.ofNat 64 sb)) e]
  rw [owned_split_at _ ((r - 24) - BitVec.ofNat 64 K) _ _ (by bv_omega) (by omega),
    owned_split_at _ (r - 24) _ _ (by bv_omega) (by omega),
    owned_split_at _ (r - 16) _ _ (by bv_omega) (by omega),
    owned_split_at _ (r - 8) _ _ (by bv_omega) (by omega)]

theorem mainMem_frame (s I : List UInt8) (o : List (Nat × List UInt8)) (R : Mem 64 → Prop) :
    MainMem s I o R = MainMem s I o emp ⋆ R := by
  simp only [MainMem, sep_assoc, emp_sep]

/-! ## The composition -/

/-- **The end-to-end property from `main`'s contract** (a segment lemma: `_start`, `nv_start`
and the exit path proved here, `main` assumed). -/
theorem dense_correct_of_main (hmain : MainContract) : DenseCorrect denseImage denseStackNeed := by
  intro n k G hn hmax hk ins henc sb σ hsb hent
  obtain ⟨hm, -⟩ := dense_entry_mem _ _ σ hent
  have htt := entry_tt hent
  have hri : RomInv denseImage.romMem MainBit.mainBitA 512 σ.m.data :=
    ⟨hent.rom, entry_absent hent _ _ (by decide) (by decide)⟩
  have hal := hent.aligned
  have hlow := hent.stackLow
  have hhigh := hent.stackHigh
  have hdf := hent.df
  have hpc := hent.pc
  have hos := hent.os
  have hex := hent.running
  rw [← UInt64.toNat_toBitVec] at hal hlow hhigh
  obtain ⟨⟨t, pc⟩, os, ex⟩ := σ
  simp only at hm htt hri hal hlow hhigh hdf hpc hos hex ⊢
  subst hpc hos hex
  simp only at hm
  generalize hr : t.regs.rsp.toBitVec = r at hm hal hlow hhigh
  rw [stack_split r sb (mainStack n) (by omega) hlow r.isLt] at hm
  have hm1 : t.dmem =⋆ Owned 8 (r - 8) ⋆ (Owned 8 (r - 24) ⋆ (Reserve (mainStack n) (r - 24) ⋆
      (MainMem (decimalLines ins) (decimalLines ins) [] emp ⋆
        (Junk ⋆ (Owned (sb - (mainStack n + 24)) (r - BitVec.ofNat 64 sb) ⋆
          Owned 8 (r - 16)))))) := by
    simp only [MainMem, sep_assoc, emp_sep]; ecancel
  rw [← hr] at hm1 hal
  rw [entry_eq]
  rw [← chunk001_addrOf' 0 (by decide)]
  refine MainBit.lift_tt_ri (by rw [denseImage_exe]; exact chunk001_eventually' (start_seg t _ hal hm1)) htt hri ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hm2⟩ htt1 hri1
  simp only at hpc1 hrsp1 hdf1 hm2 htt1 hri1 ⊢
  rw [c1a3] at hpc1
  subst hpc1
  rw [hr] at hrsp1 hm2
  rw [nvstart_eq]
  have hm3 : d1.dmem =⋆ Owned 8 (d1.regs.rsp.toBitVec - 16) ⋆
      (RetCell (letI := chunk001_layout; chunk001.toExecutable.addrOf 3) (r - 8) ⋆
        (Reserve (mainStack n) (r - 24) ⋆
        (MainMem (decimalLines ins) (decimalLines ins) [] emp ⋆
          (Junk ⋆ (Owned (sb - (mainStack n + 24)) (r - BitVec.ofNat 64 sb) ⋆
            Owned 8 (r - 16)))))) := by
    rw [hrsp1, show r - 8 - 16 = r - 24 by bv_omega]; ecancel
  rw [← chunk015_addrOf' 0 (by decide)]
  refine MainBit.lift_tt_ri (by rw [denseImage_exe]; exact chunk015_eventually' (nvstart_head d1 _ hm3)) htt1 hri1 ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hm4⟩ htt2 hri2
  simp only at hpc2 hrsp2 hdf2 hm4 htt2 hri2 ⊢
  rw [c15a2, main_eq] at hpc2
  subst hpc2
  rw [hrsp1, show r - 8 - 16 = r - 24 by bv_omega] at hrsp2 hm4
  rw [nvret_eq] at hm4
  refine ProcSpec.call (hmain G ins (RetCell (letI := chunk001_layout; chunk001.toExecutable.addrOf 3)
    (r - 8) ⋆ (Junk ⋆ (Owned (sb - (mainStack n + 24)) (r - BitVec.ofNat 64 sb) ⋆ Owned 8 (r - 16))))
    denseNvStartRet henc hn hmax hk) ⟨⟨⟨?_, ?_, ?_⟩, htt2⟩, hri2, ?_, ?_⟩ ?_
  · show d2.regs.rsp.toBitVec.toNat % 16 = 8
    have h24 : 24 ≤ r.toNat := by
      have : 24 ≤ denseStackNeed n := by simp only [denseStackNeed]; omega
      omega
    have hal' : r.toNat % 16 = 0 := hr ▸ hal
    rw [hrsp2]
    have : (r - 24).toNat = r.toNat - 24 := by bv_omega
    rw [this]; omega
  · rw [hdf2, hdf1, hdf]
  · rw [hrsp2, mainMem_frame]
    simp only
    ecancel
  · have h24 : mainStack n + 24 ≤ r.toNat := by simp only [denseStackNeed] at hsb; omega
    rw [hrsp2, show (r - 24).toNat = r.toNat - 24 by bv_omega]; omega
  · have h24 : mainStack n + 24 ≤ r.toNat := by simp only [denseStackNeed] at hsb; omega
    simp only [userTop] at hhigh
    rw [hrsp2, show (r - 24).toNat = r.toNat - 24 by bv_omega]; omega
  · rintro os' s ⟨⟨-, -, -, hm5⟩, hrax⟩
    have hm6 : s.dmem =⋆ OutState os'.out (decimalLines (expected G)) ⋆
        (Owned 8 d2.regs.rsp.toBitVec ⋆ (Reserve (mainStack n) d2.regs.rsp.toBitVec ⋆ Junk)) := by
      ecancel
    refine eventually_weaken _ _ _ _ ?_ (dense_nv_start_tail_spec os' s _ _ hm6)
    rintro σ ⟨hx, hw⟩
    refine ⟨?_, hw⟩
    rw [hx, toNat_of_toBitVec hrax]; rfl

end Track4.Fn.Harness.Top
