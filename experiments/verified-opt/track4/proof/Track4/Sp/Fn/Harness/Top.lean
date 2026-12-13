import Track4.Sp.Fn.Harness.Entry
import Track4.Sp.Fn.Harness.Start
import Track4.Sp.Fn.Harness.SparsenautyDefs
import Track4.Statement

/-!
# From `main`'s contract to the end-to-end statement

`MainContract` is the contract the sparse harness's `main` (`sparse_main.c`, chunk 0,
`0x401000`, 1025 bytes) must meet: called as `nv_start` calls it, with the memory
`sparse_entry_mem` gives (`MainMem`), standard input encoding `G` (`SparseEncodes G ins`), it
returns 0 with the output `decimalLines (expectedSparse G)` buffered.

`sparse_correct_of_main`: `MainContract → SparseCorrect sparseImage sparseStackNeed`, composing
`_start` (`start_seg`), `nv_start`'s head (`nvstart_head`), `main`, and the end of `nv_start`
(`sparse_nv_start_tail_spec`: flush, `exit`). This is a segment lemma: the end-to-end theorem
is `sparse_correct_of_main sparse_main_spec` once `main` is proved.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Top
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.SparseDispatch (NausparseAt)
open Track4.Sp.Fn.Harness.Entry Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.SN
open NautyVerified.Statement Hex.GraphIso

/-! ## Read-only memory at entry -/

/-- At entry, data memory holds no byte of the read-only segment `[0x411000, 0x4135b0)`. -/
theorem entry_absent {stdin : List UInt8} {sb : Nat} {σ : Proc}
    (h : EntryState sparseImage stdin sb σ) (b : BitVec 64) (n : Nat)
    (hb : 0x411000 ≤ b.toNat) (hbn : b.toNat + n ≤ 0x4135b0) : Absent b n σ.m.data.dmem := by
  obtain ⟨stack, hsl, hmem⟩ := h.mem
  have hrseg : (0x411000, sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)) ∈
      sparseImage.segments ++ sparseImage.romSegments := by
    rw [sparse_romSegments]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hap := h.stackApartData _ hrseg
  have hlow := h.stackLow
  have hhigh := h.stackHigh
  simp only [List.length_append, sparsePiece_11000_length, sparsePiece_12000_length,
    sparsePiece_13000_length, Apart] at hap
  unfold userTop at hhigh
  rw [← UInt64.toNat_toBitVec] at hap hlow hhigh
  generalize σ.m.data.regs.rsp.toBitVec = rsp at hmem hlow hhigh hap
  have hsaN : (rsp - BitVec.ofNat 64 sb).toNat = rsp.toNat - sb := by
    have hs : (BitVec.ofNat 64 sb).toNat = sb := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs]; omega), hs]
  have hp := sparsePiece_14000_length
  intro i hi hk
  have hbi : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hmem, sparse_dataMem] at hk
  simp only [Mem.storeBytes, union_eq, mem_union_iff] at hk
  rcases hk with hk | hk
  · have := at_key hk (by simp only [List.length_append, List.length_replicate, hp]; decide)
    simp only [List.length_append, List.length_replicate, hp, hbi] at this
    simp at this; omega
  · have := at_key hk (by rw [hsl, hsaN]; omega)
    rw [hsl, hsaN, hbi] at this; omega

/-- The read-only tables are readable at entry. -/
theorem entry_tt {stdin : List UInt8} {sb : Nat} {σ : Proc}
    (h : EntryState sparseImage stdin sb σ) : TT σ.m.data :=
  ⟨⟨⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩,
    ⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩,
    ⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩,
    ⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩⟩,
    ⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩,
    ⟨h.rom, entry_absent h _ _ (by decide) (by decide)⟩⟩

/-! ## `main`'s contract -/

/-- The stack the sparse `main` needs below its return address: its 376-byte frame and pushes
(six pushes, `sub $0x148`), the 16 bytes of `sparsenauty`'s argument and padding (`sub $8`,
`push`), `sparsenauty`'s return address, and `sparsenauty`'s need (the other callees,
`nv_read` 0, `nauty_zalloc` 24, `nv_write` 40, need less). -/
abbrev mainStackS (n : Nat) : Nat := 376 + 16 + 8 + sparsenautyStack n

/-- The process stack the end-to-end theorem needs: `main`'s, and the 24 bytes of `_start`'s
and `nv_start`'s return addresses and padding. -/
abbrev sparseStackNeed (n : Nat) : Nat := mainStackS n + 24

/-- `main`'s entry in the sparse image (chunk 0, `0x401000`). -/
noncomputable def sparseMain : Int64 := sparseProg.toExecutable.addrOf 0

/-- The memory at `main`'s entry besides the stack: the options as `.data` has them,
`dispatch_sparse`, `stdout`, the empty heap, the fresh statics (nausparse.c's with the two
`vmark` stamps `.data` holds), the input (logical input `I`), the output (nothing buffered),
and a frame. -/
def MainMem (stdin I : List UInt8) (out : List (Nat × List UInt8)) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  optR.At optInit ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Heap ⋆ (nautyR.At (fun _ => 0) ⋆
    (NautilAt ⋆ (NausparseAt 0 0 ⋆ (InState stdin I ⋆ (OutState out [] ⋆ R))))))))

/-- `main`'s precondition: called with `mainStackS n` bytes of stack, the input `ins`, the
read-only tables readable. -/
def MainPre {n k : Nat} (_G : Sparse.Colored n k) (ins : List Int) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) : Prop :=
  SysV.Call (mainStackS n) (MainMem os.stdin (decimalLines ins) os.out R) ra t ∧ TT t

/-- `main`'s postcondition: it returns 0, with `expectedSparse G` written to the output
stream. -/
def MainPost {n k : Nat} (G : Sparse.Colored n k) (ra : Int64) (_os : OS) (t : MachineData)
    (os' : OS) (s : MachineData) : Prop :=
  SysV.Ret (mainStackS n) (OutState os'.out (decimalLines (expectedSparse G)) ⋆ Junk) ra t s ∧
    s.regs.rax.toBitVec = 0

/-- **The sparse `main`'s contract**, for every coloured sparse graph in the domain and every
input encoding it. Besides `MainPre`, the precondition places the stack: `main`'s `rsp` at
entry lies in `[mainStackS n, 2^47]` (a stack-placement fact the caller discharges from the
entry state, not a correctness hypothesis). `main` reads no `.rodata`. -/
def MainContract : Prop :=
  ∀ {n k : Nat} (G : Sparse.Colored n k) (ins : List Int) (R : Mem 64 → Prop) (ra : Int64),
    SparseEncodes G ins → 0 < n → n ≤ maxN → k ≤ maxN →
    ProcSpec sparseImage sparseMain ra
      (fun os t => MainPre G ins R ra os t ∧
        mainStackS n ≤ t.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat ≤ 2 ^ 47)
      (MainPost G ra)

/-! ## Addresses -/

section A1
attribute [local instance] chunk001_layout
theorem c1a0 : chunk001.toExecutable.addrOf 0 = 0x401401 := by decide
theorem c1a3 : chunk001.toExecutable.addrOf 3 + 2964 = 0x401fa0 := by decide
end A1

section A15
attribute [local instance] chunk015_layout
theorem c15a0 : chunk015.toExecutable.addrOf 0 = 0x401fa0 := by decide
theorem c15a2 : chunk015.toExecutable.addrOf 2 + (-4009) = 0x401000 := by decide
end A15

section A0
attribute [local instance] chunk000_layout
theorem c0a0 : chunk000.toExecutable.addrOf 0 = 0x401000 := by decide
end A0

theorem entry_eq : sparseImage.entry = sparseProg.toExecutable.addrOf (251 + 0) := by
  rw [← chunk001_addrOf' 0 (by decide), c1a0]; rfl

theorem nvstart_eq : (0x401fa0 : Int64) = sparseProg.toExecutable.addrOf (1085 + 0) := by
  rw [← chunk015_addrOf' 0 (by decide), c15a0]

theorem main_eq : (0x401000 : Int64) = sparseMain := by
  rw [sparseMain, ← chunk000_addrOf' 0 (by decide), c0a0]

theorem nvret_eq : (letI := chunk015_layout; chunk015.toExecutable.addrOf 2) = sparseNvStartRet := by
  rw [sparseNvStartRet, chunk015_addrOf' 2 (by decide)]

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
theorem sparse_correct_of_main (hmain : MainContract) : SparseCorrect sparseImage sparseStackNeed := by
  intro n k G hn hmax hk ins henc sb σ hsb hent
  obtain ⟨hm, -⟩ := sparse_entry_mem _ _ σ hent
  have htt := entry_tt hent
  have hal := hent.aligned
  have hlow := hent.stackLow
  have hhigh := hent.stackHigh
  have hdf := hent.df
  have hpc := hent.pc
  have hos := hent.os
  have hex := hent.running
  rw [← UInt64.toNat_toBitVec] at hal hlow hhigh
  obtain ⟨⟨t, pc⟩, os, ex⟩ := σ
  simp only at hm htt hal hlow hhigh hdf hpc hos hex ⊢
  subst hpc hos hex
  simp only at hm
  generalize hr : t.regs.rsp.toBitVec = r at hm hal hlow hhigh
  rw [stack_split r sb (mainStackS n) (by omega) hlow r.isLt] at hm
  have hm1 : t.dmem =⋆ Owned 8 (r - 8) ⋆ (Owned 8 (r - 24) ⋆ (Reserve (mainStackS n) (r - 24) ⋆
      (MainMem (decimalLines ins) (decimalLines ins) [] emp ⋆
        (Junk ⋆ (Owned (sb - (mainStackS n + 24)) (r - BitVec.ofNat 64 sb) ⋆
          Owned 8 (r - 16)))))) := by
    simp only [MainMem, sep_assoc, emp_sep]; ecancel
  rw [← hr] at hm1 hal
  rw [entry_eq]
  rw [← chunk001_addrOf' 0 (by decide)]
  refine lift_tt (by rw [sparseImage_exe]; exact chunk001_eventually' (start_seg t _ hal hm1)) htt ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hm2⟩ htt1
  simp only at hpc1 hrsp1 hdf1 hm2 htt1 ⊢
  rw [c1a3] at hpc1
  subst hpc1
  rw [hr] at hrsp1 hm2
  rw [nvstart_eq]
  have hm3 : d1.dmem =⋆ Owned 8 (d1.regs.rsp.toBitVec - 16) ⋆
      (RetCell (letI := chunk001_layout; chunk001.toExecutable.addrOf 3) (r - 8) ⋆
        (Reserve (mainStackS n) (r - 24) ⋆
        (MainMem (decimalLines ins) (decimalLines ins) [] emp ⋆
          (Junk ⋆ (Owned (sb - (mainStackS n + 24)) (r - BitVec.ofNat 64 sb) ⋆
            Owned 8 (r - 16)))))) := by
    rw [hrsp1, show r - 8 - 16 = r - 24 by bv_omega]; ecancel
  rw [← chunk015_addrOf' 0 (by decide)]
  refine lift_tt (by rw [sparseImage_exe]; exact chunk015_eventually' (nvstart_head d1 _ hm3)) htt1 ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hm4⟩ htt2
  simp only at hpc2 hrsp2 hdf2 hm4 htt2 ⊢
  rw [c15a2, main_eq] at hpc2
  subst hpc2
  rw [hrsp1, show r - 8 - 16 = r - 24 by bv_omega] at hrsp2 hm4
  rw [nvret_eq] at hm4
  refine ProcSpec.call (hmain G ins (RetCell (letI := chunk001_layout; chunk001.toExecutable.addrOf 3)
    (r - 8) ⋆ (Junk ⋆ (Owned (sb - (mainStackS n + 24)) (r - BitVec.ofNat 64 sb) ⋆ Owned 8 (r - 16))))
    sparseNvStartRet henc hn hmax hk) ⟨⟨⟨?_, ?_, ?_⟩, htt2⟩, ?_, ?_⟩ ?_
  · show d2.regs.rsp.toBitVec.toNat % 16 = 8
    have h24 : 24 ≤ r.toNat := by
      have : 24 ≤ sparseStackNeed n := by simp only [sparseStackNeed]; omega
      omega
    have hal' : r.toNat % 16 = 0 := hr ▸ hal
    rw [hrsp2]
    have : (r - 24).toNat = r.toNat - 24 := by bv_omega
    rw [this]; omega
  · rw [hdf2, hdf1, hdf]
  · rw [hrsp2, mainMem_frame]
    simp only
    ecancel
  · have h24 : mainStackS n + 24 ≤ r.toNat := by simp only [sparseStackNeed] at hsb; omega
    rw [hrsp2, show (r - 24).toNat = r.toNat - 24 by bv_omega]; omega
  · have h24 : mainStackS n + 24 ≤ r.toNat := by simp only [sparseStackNeed] at hsb; omega
    simp only [userTop] at hhigh
    rw [hrsp2, show (r - 24).toNat = r.toNat - 24 by bv_omega]; omega
  · rintro os' s ⟨⟨-, -, -, hm5⟩, hrax⟩
    have hm6 : s.dmem =⋆ OutState os'.out (decimalLines (expectedSparse G)) ⋆
        (Owned 8 d2.regs.rsp.toBitVec ⋆ (Reserve (mainStackS n) d2.regs.rsp.toBitVec ⋆ Junk)) := by
      ecancel
    refine eventually_weaken _ _ _ _ ?_ (sparse_nv_start_tail_spec os' s _ _ hm6)
    rintro σ ⟨hx, hw⟩
    refine ⟨?_, hw⟩
    rw [hx, toNat_of_toBitVec hrax]; rfl

end Track4.Sp.Fn.Harness.Top
