import Track4.Sp.Fn.Malloc

/-!
# `calloc` and `nauty_zalloc`

`calloc(cnt, size)` (`freestanding.c`) multiplies (failing on overflow), takes a block of
`allocSize (cnt * size)` bytes from the current chunk or from a fresh `mmap`ed one (as `malloc`
does), and zeroes the `cnt * size` bytes it returns: bytewise up to 8-byte alignment, then 16-byte
`movups` stores, an 8-byte store and an unrolled byte tail. `nauty_zalloc(sz)` is the tail jump
`calloc(sz, 1)`.

* `Calloc.entry0_spec`: the body up to the `mmap` system call (or the return), for
  `cnt * size ≤ 2^40`; `Calloc.fresh34_spec`: the rest after `mmap` returned.
* `sparse_calloc_spec`, `sparse_nauty_zalloc_spec`: the process contracts in the sparse image:
  a nonzero, 16-byte-aligned `p` with `cnt * size` (`sz`) zero bytes, and the heap.
* `sparse_nauty_zalloc_cells`: the same with the zero bytes as an array of zero cells.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

set_option linter.unusedSimpArgs false

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense Track4.Sp.IO

namespace Calloc

/-! ## The frame -/

/-- The three registers `calloc` pushes (`r12`, `rbp`, `rbx`) and the return address. -/
def Stk (t : MachineData) (ra : Int64) : Mem 64 → Prop :=
  cell 8 (t.regs.rsp.toBitVec - 24) t.regs.rbx.toBitVec.toInt ⋆
    (cell 8 (t.regs.rsp.toBitVec - 16) t.regs.rbp.toBitVec.toInt ⋆
      (cell 8 (t.regs.rsp.toBitVec - 8) t.regs.r12.toBitVec.toInt ⋆ RetCell ra t.regs.rsp.toBitVec))

/-- What the body preserves: the stack pointer below the three pushes, the direction flag and
the callee-saved registers it does not push. -/
abbrev CF (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24 ∧ s.df = false ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15

/-- The block's address facts. -/
abbrev PF (p N : Nat) : Prop := p % 16 = 0 ∧ 0 < p ∧ p + N ≤ 2 ^ 47

/-- Returned with `p` in `rax` and `N` zero bytes at `p`. -/
def Post (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (N : Nat) (st : MachineState) :
    Prop :=
  st.pc = ra ∧ ∃ p : Nat, st.data.regs.rax.toBitVec = BitVec.ofNat 64 p ∧ p % 16 = 0 ∧ 0 < p ∧
    p + N ≤ 2 ^ 47 ∧ SysV.Ret 24 (Heap ⋆ (Zeros N (BitVec.ofNat 64 p) ⋆ R)) ra t st.data

theorem reserve24_eq (r : BitVec 64) :
    Reserve 24 r = Owned 8 (r - 24) ⋆ (Owned 8 (r - 16) ⋆ Owned 8 (r - 8)) := by
  rw [Reserve, show (24 : Nat) = 8 + (8 + 8) from rfl, Owned.split 8 (8 + 8) _ (by omega),
    Owned.split 8 8 _ (by omega)]
  congr 2
  · congr 1; bv_omega
  · congr 2 <;> bv_omega

theorem cell8_owned {a : BitVec 64} {v : Int} {m : Mem 64} (h : cell 8 a v m) : Owned 8 a m :=
  ⟨_, Int.toBytes_length _ _, h⟩

theorem stk_release {t : MachineData} {ra : Int64} {Q : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Stk t ra ⋆ Q) :
    m =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 24 t.regs.rsp.toBitVec ⋆ Q) := by
  unfold Stk at h
  have h1 : m =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (cell 8 (t.regs.rsp.toBitVec - 24) t.regs.rbx.toBitVec.toInt ⋆
        (cell 8 (t.regs.rsp.toBitVec - 16) t.regs.rbp.toBitVec.toInt ⋆
          (cell 8 (t.regs.rsp.toBitVec - 8) t.regs.r12.toBitVec.toInt ⋆ Q))) := by ecancel
  have h2 := sep_mono (fun _ h => cell8_owned h) (fun _ h => sep_mono (fun _ h => cell8_owned h)
    (fun _ h => sep_mono (fun _ h => cell8_owned h)
      (fun _ h => sep_mono (fun _ h => cell8_owned h) (fun _ h => h) h) h) h) h1
  rw [reserve24_eq]
  simpa only [sep_assoc] using h2

section
attribute [local instance] chunk007_layout

set_option maxRecDepth 100000 in
theorem c7a1 : chunk007.toExecutable.addrOf 1 = 0x401c67 := by decide
set_option maxRecDepth 100000 in
theorem c7a2 : chunk007.toExecutable.addrOf 2 = 0x401c6e := by decide

variable {t : MachineData} {R : Mem 64 → Prop} {ra : Int64} {N p : Nat}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401cf3: pop %rbx; pop %rbp; pop %r12; ret` (and its copy at the end), every byte zero. -/
theorem ret_spec (k : Nat) (hk : k = 60 ∨ k = 143) (s : MachineData) (hf : CF t s)
    (hp : PF p N) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) N ⋆ (Stk t ra ⋆ (Heap ⋆ R))) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N) ⟨s, chunk007.toExecutable.addrOf k⟩ := by
  obtain ⟨hrsp, hdf, h13, h14, h15⟩ := hf
  have hdone := Prefix.done (List.replicate N (0 : UInt8)) (BitVec.ofNat 64 p)
  rw [List.length_replicate] at hdone
  rw [hdone] at hm
  have hfin : s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 24 t.regs.rsp.toBitVec ⋆
      (Heap ⋆ (Zeros N (BitVec.ofNat 64 p) ⋆ R))) := by
    refine stk_release (ra := ra) ?_
    unfold Zeros
    generalize Heap = H at hm ⊢
    ecancel
  unfold Stk at hm
  generalize Heap = H at hm
  have e1 : t.regs.rsp.toBitVec - 24 = s.regs.rsp.toBitVec := hrsp.symm
  have e2 : t.regs.rsp.toBitVec - 16 = s.regs.rsp.toBitVec + 8#64 := by rw [hrsp]; bv_omega
  have e3 : t.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec + 8#64 + 8#64 := by rw [hrsp]; bv_omega
  have e4 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64 := by
    rw [hrsp]; bv_omega
  rw [e1, e2, e3, e4] at hm
  unfold cell at hm
  have m1 : s.dmem =⋆ Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Eq ((Int.toBytes 8 t.regs.rbp.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64)) ⋆
        (Eq ((Int.toBytes 8 t.regs.r12.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64 + 8#64)) ⋆
          (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64)) ⋆
            (Eq ((List.replicate N 0).At (BitVec.ofNat 64 p)) ⋆ (H ⋆ R))))) := by ecancel
  have m2 : s.dmem =⋆ Eq ((Int.toBytes 8 t.regs.rbp.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64)) ⋆
      (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
        (Eq ((Int.toBytes 8 t.regs.r12.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64 + 8#64)) ⋆
          (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64)) ⋆
            (Eq ((List.replicate N 0).At (BitVec.ofNat 64 p)) ⋆ (H ⋆ R))))) := by ecancel
  have m3 : s.dmem =⋆ Eq ((Int.toBytes 8 t.regs.r12.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64 + 8#64)) ⋆
      (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
        (Eq ((Int.toBytes 8 t.regs.rbp.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64)) ⋆
          (Eq ((Int.toBytes 8 ra.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64)) ⋆
            (Eq ((List.replicate N 0).At (BitVec.ofNat 64 p)) ⋆ (H ⋆ R))))) := by ecancel
  have m4 : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64 + 8#64 + 8#64)) ⋆
      (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
        (Eq ((Int.toBytes 8 t.regs.rbp.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64)) ⋆
          (Eq ((Int.toBytes 8 t.regs.r12.toBitVec.toInt).At (s.regs.rsp.toBitVec + 8#64 + 8#64)) ⋆
            (Eq ((List.replicate N 0).At (BitVec.ofNat 64 p)) ⋆ (H ⋆ R))))) := by ecancel
  clear hm e1 e2 e3
  rcases hk with rfl | rfl <;>
  · sym =>
    kstep
    tactic =>
    refine .done _ ⟨?_, p, by simpa using hrax, hp.1, hp.2.1, hp.2.2, ?_, hdf,
      ⟨?_, ?_, ?_, h13, h14, h15⟩, hfin⟩
    · simp only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
      bv_omega
    all_goals simp only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

/-- The frame of the fill. -/
abbrev K (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) : Mem 64 → Prop := Stk t ra ⋆ (Heap ⋆ R)

theorem zstep (k : Nat) {m : Mem 64} {Q : Mem 64 → Prop} {l : Nat}
    (hm : m =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) l ⋆ Q) (hl : l + k ≤ N)
    (hN : N < 2 ^ 64) {addr : BitVec 64} (haddr : addr = BitVec.ofNat 64 p + BitVec.ofNat 64 l)
    {v : Int} (hv : Int.toBytes k v = List.replicate k 0) :
    Mem.storeInt m addr k v =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (l + k) ⋆ Q :=
  Prefix.step hm (by simp; omega) (by simp; omega) haddr
    (by rw [hv, drop_take_replicate _ (by omega)])

theorem disp_eq (x : BitVec 64) (p i j : Nat) (j' : Int64) (hj : j'.toInt = j)
    (hx : x = BitVec.ofNat 64 p + BitVec.ofNat 64 i) :
    x + BitVec.ofInt 64 j'.toInt = BitVec.ofNat 64 p + BitVec.ofNat 64 (i + j) := by
  rw [hx, addr_disp _ _ j _ hj]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The last tail byte: `movb $0, 6(%rdx)`, then return. -/
theorem tail6_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i : Nat) (hi : i + 7 = N)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 6) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 142⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    exact (disp_eq _ _ _ 6 6 (by decide) hrdx).symm
  case h_len => exact hol
  kstep 0
  tactic =>
  refine ret_spec 143 (by simp) _ hf hp hrax ?_
  have e : Prefix (List.replicate N 0) (BitVec.ofNat 64 p) N =
      Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 6 + 1) := by rw [show i + 6 + 1 = N by omega]
  rw [e]
  exact zstep 1 hm (by omega) (by omega) (by kaddr; exact disp_eq _ _ _ 6 6 (by decide) hrdx)
    (toBytes_zero 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem tail5_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i r : Nat) (hi : i + r = N) (hr : 6 ≤ r ∧ r ≤ 7)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i) (hrbx : s.regs.rbx.toBitVec.toNat = r - 5)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 5) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 139⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  have hm' : ∀ k, (i + 5) + 1 = k → Mem.storeInt s.dmem (s.regs.rdx.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 5)) 1 0 =⋆
      Prefix (List.replicate N 0) (BitVec.ofNat 64 p) k ⋆ K t ra R := by
    rintro k rfl
    exact zstep 1 hm (by omega) (by omega) (disp_eq _ _ _ 5 5 (by decide) hrdx) (toBytes_zero 1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    exact (disp_eq _ _ _ 5 5 (by decide) hrdx).symm
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rbx.toBitVec - 1#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases hstop : r = 6
  · have hc : (s.regs.rbx.toBitVec - 1#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 60 (by simp) _ hf hp hrax (hm' N (by omega))
  · have hc : (s.regs.rbx.toBitVec - 1#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail6_spec _ hf hp hrax i (by omega) hrdx (hm' _ rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem tail4_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i r : Nat) (hi : i + r = N) (hr : 5 ≤ r ∧ r ≤ 7)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i) (hrbx : s.regs.rbx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 4) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 136⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  have hm' : ∀ k, (i + 4) + 1 = k → Mem.storeInt s.dmem (s.regs.rdx.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 4)) 1 0 =⋆
      Prefix (List.replicate N 0) (BitVec.ofNat 64 p) k ⋆ K t ra R := by
    rintro k rfl
    exact zstep 1 hm (by omega) (by omega) (disp_eq _ _ _ 4 4 (by decide) hrdx) (toBytes_zero 1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    exact (disp_eq _ _ _ 4 4 (by decide) hrdx).symm
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rbx.toBitVec - 5#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases hstop : r = 5
  · have hc : (s.regs.rbx.toBitVec - 5#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 60 (by simp) _ hf hp hrax (hm' N (by omega))
  · have hc : (s.regs.rbx.toBitVec - 5#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tail5_spec _ hf hp hrax i r hi (by omega) hrdx ?_ (hm' _ rfl)
    show (s.regs.rbx.toBitVec - 5#64).toNat = r - 5
    bv_omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem tail3_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i r : Nat) (hi : i + r = N) (hr : 4 ≤ r ∧ r ≤ 7)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i) (hrbx : s.regs.rbx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 3) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 133⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  have hm' : ∀ k, (i + 3) + 1 = k → Mem.storeInt s.dmem (s.regs.rdx.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 3)) 1 0 =⋆
      Prefix (List.replicate N 0) (BitVec.ofNat 64 p) k ⋆ K t ra R := by
    rintro k rfl
    exact zstep 1 hm (by omega) (by omega) (disp_eq _ _ _ 3 3 (by decide) hrdx) (toBytes_zero 1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    exact (disp_eq _ _ _ 3 3 (by decide) hrdx).symm
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rbx.toBitVec - 4#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases hstop : r = 4
  · have hc : (s.regs.rbx.toBitVec - 4#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 60 (by simp) _ hf hp hrax (hm' N (by omega))
  · have hc : (s.regs.rbx.toBitVec - 4#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail4_spec _ hf hp hrax i r hi (by omega) hrdx hrbx (hm' _ rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem tail2_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i r : Nat) (hi : i + r = N) (hr : 3 ≤ r ∧ r ≤ 7)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i) (hrbx : s.regs.rbx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 2) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 130⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  have hm' : ∀ k, (i + 2) + 1 = k → Mem.storeInt s.dmem (s.regs.rdx.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 2)) 1 0 =⋆
      Prefix (List.replicate N 0) (BitVec.ofNat 64 p) k ⋆ K t ra R := by
    rintro k rfl
    exact zstep 1 hm (by omega) (by omega) (disp_eq _ _ _ 2 2 (by decide) hrdx) (toBytes_zero 1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    exact (disp_eq _ _ _ 2 2 (by decide) hrdx).symm
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rbx.toBitVec - 3#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases hstop : r = 3
  · have hc : (s.regs.rbx.toBitVec - 3#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 60 (by simp) _ hf hp hrax (hm' N (by omega))
  · have hc : (s.regs.rbx.toBitVec - 3#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail3_spec _ hf hp hrax i r hi (by omega) hrdx hrbx (hm' _ rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem tail1_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i r : Nat) (hi : i + r = N) (hr : 2 ≤ r ∧ r ≤ 7)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i) (hrbx : s.regs.rbx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 1) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 127⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  have hm' : ∀ k, (i + 1) + 1 = k → Mem.storeInt s.dmem (s.regs.rdx.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 1)) 1 0 =⋆
      Prefix (List.replicate N 0) (BitVec.ofNat 64 p) k ⋆ K t ra R := by
    rintro k rfl
    exact zstep 1 hm (by omega) (by omega) (disp_eq _ _ _ 1 1 (by decide) hrdx) (toBytes_zero 1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    exact (disp_eq _ _ _ 1 1 (by decide) hrdx).symm
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rbx.toBitVec - 2#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases hstop : r = 2
  · have hc : (s.regs.rbx.toBitVec - 2#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 60 (by simp) _ hf hp hrax (hm' N (by omega))
  · have hc : (s.regs.rbx.toBitVec - 2#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail2_spec _ hf hp hrax i r hi (by omega) hrdx hrbx (hm' _ rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem tail0_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i r : Nat) (hi : i + r = N) (hr : 1 ≤ r ∧ r ≤ 7)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i) (hrbx : s.regs.rbx.toBitVec.toNat = r)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) i ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 123⟩ := by
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  have hm' : ∀ k, i + 1 = k → Mem.storeInt s.dmem (s.regs.rdx.toBitVec +
      BitVec.ofInt 64 (Int64.toInt 0)) 1 0 =⋆
      Prefix (List.replicate N 0) (BitVec.ofNat 64 p) k ⋆ K t ra R := by
    rintro k rfl
    exact zstep 1 hm (by omega) (by omega) (by rw [ofInt_disp_zero, BitVec.add_zero]; exact hrdx) (toBytes_zero 1)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    exact hrdx.symm
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = s.regs.rbx.toBitVec - 1#64 := by simp (config := { zetaDelta := true })
  clear_value v; subst hv
  by_cases hstop : r = 1
  · have hc : (s.regs.rbx.toBitVec - 1#64 == BitVec.zero 64) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 60 (by simp) _ hf hp hrax (hm' N (by omega))
  · have hc : (s.regs.rbx.toBitVec - 1#64 == BitVec.zero 64) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail1_spec _ hf hp hrax i r hi (by omega) hrdx hrbx (hm' _ rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401da3: lea (%rdx,%rdi,8), %rdx; and $7, %ebx; je L401cf3`: after the `q` words. -/
theorem after_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i m q : Nat) (hi : i + m = N)
    (hq : q = m / 8) (hm8 : 8 ≤ m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i)
    (hrbx : s.regs.rbx.toBitVec.toNat = m) (hrdi : s.regs.rdi.toBitVec.toNat = q)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 8 * q) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 119⟩ := by
  sym =>
  kstep 4
  tactic =>
  rename_i v _
  have hv : v.toNat = m % 8 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, BitVec.setWidth_eq]
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show (7 : Nat) % 2 ^ 32 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value v
  have hrdx' : ∀ x : BitVec 64, x = s.regs.rdx.toBitVec + s.regs.rdi.toBitVec * BitVec.ofInt 64 (↑(8 : Nat)) + BitVec.ofInt 64 (Int64.toInt 0) → x = BitVec.ofNat 64 p + BitVec.ofNat 64 (i + 8 * q) := by
    intro x hx
    rw [hx, hrdx, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero, ← ofNat_add_add]
    have : q < 2 ^ 61 := by omega
    bv_omega
  by_cases h0 : m % 8 = 0
  · have hc : (v == BitVec.zero 32) = true := by
      simp only [beq_iff_eq, BitVec.zero]; apply BitVec.eq_of_toNat_eq; simp [hv, h0]
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec 60 (by simp) _ hf hp hrax ?_
    rwa [show i + 8 * q = N by omega] at hm
  · have hc : (v == BitVec.zero 32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]; intro h; rw [h] at hv; simp at hv; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tail0_spec _ hf hp hrax (i + 8 * q) (m % 8) (by omega) (by omega) ?_ ?_ hm
    · refine hrdx' _ ?_
      kaddr
    · simp [hv]; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401d9c: movq $0, (%rcx)`, the last odd word. -/
theorem store8_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i m q : Nat) (hi : i + m = N)
    (hq : q = m / 8) (hm8 : 8 ≤ m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 (i + 8 * (q - 1)))
    (hrbx : s.regs.rbx.toBitVec.toNat = m) (hrdi : s.regs.rdi.toBitVec.toNat = q)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 8 * (q - 1)) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 117⟩ := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 8) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrcx]
  case h_len => exact hol
  kstep 0
  tactic =>
  refine after_spec _ hf hp hrax i m q hi hq hm8 hrdx hrbx hrdi ?_
  rw [show i + 8 * q = i + 8 * (q - 1) + 8 by omega]
  exact zstep 8 hm (by omega) (by omega) (by kaddr; rw [hrcx]) (toBytes_zero 8)

theorem replaceLow_low128 (r : BitVec 512) (b : BitVec 128) :
    BitVec.ofNat 128 (r.replaceLow b).toNat = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  change (r.replaceLow b).getLsbD i = b.getLsbD i
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth,
    show i < 512 by omega, decide_true, Bool.true_and]
  rw [show (r.drop 128).append b = r.drop 128 ++ b from rfl, BitVec.getLsbD_append]
  simp [hi]

/-- `pxor %xmm0, %xmm0` zeroes the low 128 bits. -/
theorem pxor_zero (r : BitVec 512) (x : BitVec 128) :
    (BitVec.ofNat 128 (r.replaceLow (x ^^^ x)).toNat).toNat = 0 := by
  rw [replaceLow_low128, BitVec.xor_self]; rfl

theorem ite_both {c : Prop} [Decidable c] {α : Sort _} {Q : α → Prop} (a b : α) (ha : Q a)
    (hb : Q b) : Q (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- The `ja` condition after `cmp $k, %x` (no carry and not zero): `k < x`, unsigned. -/
theorem ja_cond (x : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) :
    (!(x - BitVec.ofNat 64 k).unsigned != x.unsigned - (BitVec.ofNat 64 k).unsigned &&
      !(x - BitVec.ofNat 64 k == BitVec.zero 64)) = decide (k < x.toNat) := by
  rw [show ∀ a b : Bool, (!a && !b) = !(a || b) by decide, jbe_cond x k hk]
  by_cases h : x.toNat ≤ k <;> simp [h] <;> omega

theorem and_neg2 (x : BitVec 64) :
    (x &&& 18446744073709551614#64).toNat = 2 * (x.toNat / 2) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hx := x.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero => simp only [Nat.testBit_zero]; simp
  | succ j =>
    rw [Nat.testBit_add_one, Nat.testBit_add_one, Nat.testBit_add_one,
      show 18446744073709551614 % 2 ^ 64 / 2 = 2 ^ 63 - 1 from rfl, Nat.testBit_two_pow_sub_one,
      show 2 * (x.toNat / 2) / 2 = x.toNat / 2 by omega]
    by_cases hj : j < 63
    · simp [hj]
    · rw [← Nat.testBit_add_one, Nat.testBit_lt_two_pow (by
        calc x.toNat < 2 ^ 64 := hx
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega))]
      simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After the 16-byte loop: `mov %rdi, %rsi; and $-2, %rsi; lea (%rdx,%rsi,8), %rcx;
cmp %rsi, %rdi; je L401da3`, storing one more word when `q` is odd. -/
theorem wexit_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i m q : Nat) (hi : i + m = N)
    (hq : q = m / 8) (hq2 : 2 ≤ q)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i)
    (hrbx : s.regs.rbx.toBitVec.toNat = m) (hrdi : s.regs.rdi.toBitVec.toNat = q)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 16 * (q / 2)) ⋆
      K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 112⟩ := by
  sym =>
  kstep 5
  tactic =>
  rename_i y _ v _
  have hy : y.toNat = 2 * (q / 2) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
    rw [and_neg2, hrdi]
  have hv : v = s.regs.rdi.toBitVec - y := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v y
  subst hv
  have hrcx : ∀ x : BitVec 64, x = s.regs.rdx.toBitVec + y * BitVec.ofInt 64 (↑(8 : Nat)) +
      BitVec.ofInt 64 (Int64.toInt 0) →
      x = BitVec.ofNat 64 p + BitVec.ofNat 64 (i + 16 * (q / 2)) := by
    intro x hx
    rw [hx, hrdx, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl, ofInt_disp_zero,
      BitVec.add_zero, ← ofNat_add_add]
    have : q < 2 ^ 61 := by omega
    bv_omega
  by_cases hev : q % 2 = 0
  · have hc : (s.regs.rdi.toBitVec - y == BitVec.zero 64) = true := by
      have : s.regs.rdi.toBitVec = y := BitVec.eq_of_toNat_eq (by omega)
      rw [this, BitVec.sub_self]; rfl
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine after_spec _ hf hp hrax i m q hi hq (by omega) hrdx hrbx hrdi ?_
    rwa [show i + 8 * q = i + 16 * (q / 2) by omega]
  · have hc : (s.regs.rdi.toBitVec - y == BitVec.zero 64) = false := by
      simp only [BitVec.zero, beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub, hrdi, hy] at this
      simp at this
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine store8_spec _ hf hp hrax i m q hi hq (by omega) hrdx ?_ hrbx hrdi ?_
    · rw [show i + 8 * (q - 1) = i + 16 * (q / 2) by omega]
      exact hrcx _ (by kaddr)
    · rwa [show i + 8 * (q - 1) = i + 16 * (q / 2) by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401d80`, the loop of 16-byte stores: `movups %xmm0, (%rcx); add $16, %rcx;
cmp %rcx, %rsi; jne L401d80`, with `j` of the `q / 2` double words stored. -/
theorem vloop_spec (hp : PF p N) (i m q : Nat) (hi : i + m = N) (hq : q = m / 8)
    (hq2 : 2 ≤ q) :
    ∀ k j (s : MachineData), q / 2 - j = k → j < q / 2 → CF t s →
    s.regs.rax.toBitVec = BitVec.ofNat 64 p →
    s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i →
    s.regs.rcx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 (i + 16 * j) →
    s.regs.rsi.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 (i + 16 * (q / 2)) →
    (BitVec.ofNat 128 s.zmms.zmm0.toNat).toNat = 0 →
    s.regs.rbx.toBitVec.toNat = m → s.regs.rdi.toBitVec.toNat = q →
    (s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) (i + 16 * j) ⋆ K t ra R) →
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 107⟩ := by
  intro k
  induction k with
  | zero => intro j s hk hj; omega
  | succ k ih =>
  intro j s hk hj hf hrax hrdx hrcx hrsi hx0 hrbx hrdi hm
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 16) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrcx]
  case h_len => exact hol
  kstep 3
  tactic =>
  rename_i x _ v _
  have hx : x = BitVec.ofNat 64 p + BitVec.ofNat 64 (i + 16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq, hrcx]
    rw [BitVec.add_comm, BitVec.add_assoc, ofNat_add16]
  have hv : v = s.regs.rsi.toBitVec - x := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v
  subst hv
  clear_value x
  subst hx
  have hm' : ∀ k, i + 16 * j + 16 = k → Mem.storeInt s.dmem
      (s.regs.rcx.toBitVec + BitVec.ofInt 64 (Int64.toInt 0)) 16
      (BitVec.ofNat 128 s.zmms.zmm0.toNat).toInt =⋆
      Prefix (List.replicate N 0) (BitVec.ofNat 64 p) k ⋆ K t ra R := by
    rintro k rfl
    exact zstep 16 hm (by omega) (by omega) (by rw [ofInt_disp_zero, BitVec.add_zero, hrcx])
      (toBytes_replicate (n := 16) _ 0 (by rw [hx0]; rfl))
  by_cases hlast : j + 1 = q / 2
  · have hc : (!(s.regs.rsi.toBitVec - (BitVec.ofNat 64 p + BitVec.ofNat 64 (i + 16 * (j + 1))) ==
        BitVec.zero 64)) = false := by
      simp only [hrsi, hlast, BitVec.sub_self, BitVec.zero]; rfl
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact wexit_spec _ hf hp hrax i m q hi hq hq2 hrdx hrbx hrdi (hm' _ (by omega))
  · have hc : (!(s.regs.rsi.toBitVec - (BitVec.ofNat 64 p + BitVec.ofNat 64 (i + 16 * (j + 1))) ==
        BitVec.zero 64)) = true := by
      simp only [hrsi, BitVec.zero]
      simp
      have : q < 2 ^ 61 := by omega
      bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ih (j + 1) _ (by omega) (by omega) hf hrax hrdx rfl hrsi hx0 hrbx hrdi
      (hm' _ (by omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `mov %rdi, %rsi; pxor %xmm0, %xmm0; shr %rsi; shl $4, %rsi; add %rdx, %rsi`: set up the
16-byte loop. -/
theorem vsetup_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i m q : Nat) (hi : i + m = N)
    (hq : q = m / 8) (hq2 : 2 ≤ q)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i)
    (hrbx : s.regs.rbx.toBitVec.toNat = m) (hrdi : s.regs.rdi.toBitVec.toNat = q)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) i ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 101⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 1 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 p + BitVec.ofNat 64 (i + 16 * (q / 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_bv,
      BitVec.setWidth_eq, hrdx]
    rw [← ofNat_add_add]
    congr 1
    have h1 : (s.regs.rdi.toBitVec.ushiftRight 1).toNat = q / 2 := by
      rw [show s.regs.rdi.toBitVec.ushiftRight 1 = s.regs.rdi.toBitVec >>> 1 from rfl,
        BitVec.toNat_ushiftRight, hrdi, Nat.shiftRight_eq_div_pow]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  clear_value v; subst hv
  exact vloop_spec hp i m q hi hq hq2 _ 0 _ rfl (by omega) hf hrax hrdx
    (by simpa using hrcx) rfl (pxor_zero _ _) hrbx hrdi (by simpa using hm)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401d50: cmp $7, %rbx; jbe L401db0; lea -8(%rbx), %rcx; mov %rcx, %rdi; shr $3, %rdi;
add $1, %rdi; cmp $7, %rcx; mov %rdx, %rcx; jbe L401d9c`, with `m` bytes left. -/
theorem mid_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (i m : Nat) (hi : i + m = N) (hm1 : 1 ≤ m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i)
    (hrbx : s.regs.rbx.toBitVec.toNat = m)
    (hm : s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) i ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 91⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i v _
  have hv : v = s.regs.rbx.toBitVec - 7#64 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v; subst hv
  rw [jbe_cond _ 7 (by decide), hrbx]
  by_cases h7 : m ≤ 7
  · simp only [h7, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail0_spec _ hf hp hrax i m hi ⟨hm1, h7⟩ hrdx hrbx hm
  · simp only [h7, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    kaddr
    generalize hv : s.regs.rbx.toBitVec + BitVec.ofInt 64 (Int64.toInt (-8)) = v
    have hv' : v.toNat = m - 8 := by
      rw [← hv, show BitVec.ofInt 64 (Int64.toInt (-8)) = 18446744073709551608#64 from rfl]
      bv_omega
    clear hv
    sym => kstep 2; tactic =>
    rename_i cnt
    have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
    clear_value cnt; subst hcnt
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
    sym => kstep 4; tactic =>
    rename_i r10v _ cv _
    have hr10 : r10v.toNat = m / 8 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.ofNat_toNat]
      have h3 : (v.ushiftRight 3).toNat = v.toNat / 8 := by
        rw [show v.ushiftRight 3 = v >>> 3 from rfl, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
      rw [BitVec.toNat_add, h3, hv']
      simp only [BitVec.toNat_ofNat]
      all_goals omega
    have hcv : cv = v - 7#64 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.ofNat_toNat]
    clear_value r10v cv; subst hcv
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [jbe_cond _ 7 (by decide), hv']
    by_cases h15 : m - 8 ≤ 7
    · simp only [h15, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact store8_spec _ hf hp hrax i m 1 hi (by omega) (by omega) hrdx (by simpa using hrdx)
        hrbx (by rw [hr10]; omega) (by simpa using hm)
    · simp only [h15, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact vsetup_spec _ hf hp hrax i m (m / 8) hi rfl (by omega) hrdx hrdx hrbx hr10 hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The byte loop to an 8-byte boundary: `L401ce5: add $1, %rdx; movb $0, -1(%rdx);
sub $1, %rbx; jne L401ce0`, and `L401ce0: test $7, %dl; je L401d50`. -/
theorem bloop_spec (hp : PF p N) :
    ∀ m i (s : MachineData), i + m = N → 1 ≤ m → CF t s →
    s.regs.rax.toBitVec = BitVec.ofNat 64 p →
    s.regs.rdx.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 i →
    s.regs.rbx.toBitVec.toNat = m →
    (s.dmem =⋆ Prefix (List.replicate N 0) (BitVec.ofNat 64 p) i ⋆ K t ra R) →
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 55⟩ := by
  intro m
  induction m with
  | zero => intro i s _ h; omega
  | succ m ih =>
  intro i s hi hm1 hf hrax hrdx hrbx hm
  obtain ⟨old, hol, F, hF⟩ := Prefix.owned (k := 1) hm (by simp; omega) (by simp; omega)
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 p + BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq, hrdx]
    rw [BitVec.add_comm, ofNat_add_add]
  clear_value v
  have haddr : v + BitVec.ofInt 64 (Int64.toInt (-1)) = BitVec.ofNat 64 p + BitVec.ofNat 64 i := by
    rw [hv, show BitVec.ofInt 64 (Int64.toInt (-1)) = 18446744073709551615#64 from rfl,
      ← ofNat_add_add]
    bv_omega
  have hm' : ∀ k, i + 1 = k → Mem.storeInt s.dmem (v + BitVec.ofInt 64 (Int64.toInt (-1))) 1 0 =⋆
      Prefix (List.replicate N 0) (BitVec.ofNat 64 p) k ⋆ K t ra R := by
    rintro k rfl
    exact zstep 1 hm (by omega) (by omega) haddr (toBytes_zero 1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    exact haddr.symm
  case h_len => exact hol
  kstep 2
  tactic =>
  rename_i w _
  have hw : w = s.regs.rbx.toBitVec - 1#64 := by simp (config := { zetaDelta := true })
  clear_value w; subst hw
  kaddr
  by_cases h1 : m = 0
  · subst h1
    have hc : (!(s.regs.rbx.toBitVec - 1#64 == BitVec.zero 64)) = false := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ret_spec 60 (by simp) _ hf hp hrax (hm' N (by omega))
  · have hc : (!(s.regs.rbx.toBitVec - 1#64 == BitVec.zero 64)) = true := by
      simp [BitVec.zero]; bv_omega
    simp only [hc, ↓reduceIte]
    sym => kstep 3; tactic =>
    refine ite_both (Q := Kraken.Effects.All _) _ _ ?_ ?_
    · sym => kstep 0; tactic =>
      exact mid_spec _ hf hp hrax (i + 1) m (by omega) (by omega) hv
        (by show (s.regs.rbx.toBitVec - 1#64).toNat = m; bv_omega)
        (hm' _ rfl)
    · sym => kstep 0; tactic =>
      exact ih (i + 1) _ (by omega) (by omega) hf hrax hv
        (by show (s.regs.rbx.toBitVec - 1#64).toNat = m; bv_omega) (hm' _ rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401cd2: mov %rax, %rdx; test $7, %al; jne L401ce5; jmp L401d50`: zero the `N` bytes at
`p` and return. -/
theorem fill_spec (s : MachineData) (hf : CF t s) (hp : PF p N) (hN : 1 ≤ N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hrbx : s.regs.rbx.toBitVec.toNat = N)
    (hm : s.dmem =⋆ Owned N (BitVec.ofNat 64 p) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 46⟩ := by
  rw [Prefix.start' (bs := List.replicate N 0) _ (List.length_replicate ..)] at hm
  have hrdx : s.regs.rax.toBitVec = BitVec.ofNat 64 p + BitVec.ofNat 64 0 := by
    rw [hrax]; simp
  sym =>
  kstep 4
  tactic =>
  refine ite_both (Q := Kraken.Effects.All _) _ _ ?_ ?_
  · sym => kstep 0; tactic =>
    exact bloop_spec hp N 0 _ (by omega) hN hf hrax hrdx hrbx hm
  · sym => kstep 1; tactic =>
    exact mid_spec _ hf hp hrax 0 N (by omega) hN hrdx hrbx hm

/-! ## Taking the block -/

set_option maxRecDepth 100000 in
theorem c7a42 : chunk007.toExecutable.addrOf 42 = 0x401d18 := by decide
set_option maxRecDepth 100000 in
theorem c7a69 : chunk007.toExecutable.addrOf 69 = 0x401d5a := by decide
set_option maxRecDepth 100000 in
theorem c7a39 : chunk007.toExecutable.addrOf 39 = 0x401d0e := by decide

theorem rip42 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk007.toExecutable.addrOf 42).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 74792)) = arenaAddr := by
  rw [rip_addr, c7a42]; decide

theorem rip69 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk007.toExecutable.addrOf 69).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 74726)) = arenaAddr := by
  rw [rip_addr, c7a69]; decide

theorem rip39 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk007.toExecutable.addrOf 39).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 74794)) = arenaEndAddr := by
  rw [rip_addr, c7a39]; decide

/-- Storing the new `arena` gives the heap back, with the block separate. -/
theorem arena_mem {m : Mem 64} {F : Mem 64 → Prop} {old : Int} {e' : Nat}
    (hF : m =⋆ cell 8 arenaAddr old ⋆ F)
    (hk : ∀ m', (m' =⋆ cell 8 arenaAddr ((p + allocSize N : Nat) : Int) ⋆ F) →
      m' =⋆ HeapAt (p + allocSize N) e' ⋆ (Owned N (BitVec.ofNat 64 p) ⋆ (Stk t ra ⋆ R)))
    (hpa : p % 16 = 0) (hp0 : 0 < p) (hpe : p + allocSize N ≤ e') (he : e' ≤ 2 ^ 47)
    {addr : BitVec 64} (hA : addr = arenaAddr) {x : BitVec 64} (hx : x.toNat = p + allocSize N) :
    Mem.storeInt m addr 8 x.toInt =⋆ Owned N (BitVec.ofNat 64 p) ⋆ K t ra R := by
  subst hA
  have h1 := Mem.storeInt_sep _ 8 _ F m ⟨hF, Int.toBytes_length _ _⟩ x.toInt
  have h2 : Mem.storeInt m arenaAddr 8 x.toInt =⋆
      cell 8 arenaAddr ((p + allocSize N : Nat) : Int) ⋆ F := by
    rw [← cell_toInt arenaAddr x hx]; exact h1
  have h3 := Heap.intro (hk _ h2) hpe he (by have := allocSize_mod N; omega) (by omega)
  unfold K
  generalize Heap = H at h3 ⊢
  rw [sep_comm_l] at h3
  exact sep_mono (fun _ h => h) (fun _ h => by rwa [sep_comm_l] at h) h3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `test %rax, %rax; je L401d0f; test %rbx, %rbx; je L401cf3`, then the fill. -/
theorem arena42_spec (s : MachineData) (hf : CF t s) (hp : PF p N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hrbx : s.regs.rbx.toBitVec.toNat = N)
    (hm : s.dmem =⋆ Owned N (BitVec.ofNat 64 p) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 42⟩ := by
  sym => kstep 2; tactic =>
  rename_i w _
  have hw : w = s.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self]
  clear_value w; subst hw
  have hc : (s.regs.rax.toBitVec == BitVec.zero 64) = false :=
    bv_ne_zero (by rw [hrax, BitVec.toNat_ofNat]; omega)
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 2; tactic =>
  rename_i w _
  have hw : w = s.regs.rbx.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self]
  clear_value w; subst hw
  by_cases hN : N = 0
  · subst hN
    have hc : (s.regs.rbx.toBitVec == BitVec.zero 64) = true := by
      simp only [beq_iff_eq, BitVec.zero]; exact BitVec.eq_of_toNat_eq (by rw [hrbx]; rfl)
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ret_spec 60 (by simp) _ hf hp hrax ?_
    rw [← Prefix.start' (bs := List.replicate 0 0) _ rfl]
    exact hm
  · have hc : (s.regs.rbx.toBitVec == BitVec.zero 64) = false :=
      bv_ne_zero (by rw [hrbx]; exact hN)
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact fill_spec _ hf hp (by omega) hrax hrbx hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401cbe: add %rax, %rbp; mov %rbp, arena`, then `arena42_spec`: the block at `p` is
taken. -/
theorem arena39_spec (s : MachineData) (hf : CF t s) (e' : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hrbp : s.regs.rbp.toBitVec.toNat = allocSize N) (hrbx : s.regs.rbx.toBitVec.toNat = N)
    (hpa : p % 16 = 0) (hp0 : 0 < p) (hpe : p + allocSize N ≤ e') (he : e' ≤ 2 ^ 47)
    {old : Int} {F : Mem 64 → Prop} (hF : s.dmem =⋆ cell 8 arenaAddr old ⋆ F)
    (hk : ∀ m', (m' =⋆ cell 8 arenaAddr ((p + allocSize N : Nat) : Int) ⋆ F) →
      m' =⋆ HeapAt (p + allocSize N) e' ⋆ (Owned N (BitVec.ofNat 64 p) ⋆ (Stk t ra ⋆ R))) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 39⟩ := by
  have hp : PF p N := ⟨hpa, hp0, by have := allocSize_ge N; omega⟩
  have hF' : s.dmem =⋆ Eq ((Int.toBytes 8 old).At (BitVec.setWidth 64
      (BitVec.ofInt 64 (chunk007.toExecutable.addrOf 42).toInt +
        BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 74792)))) ⋆ F := by
    rw [rip42]; exact hF
  sym =>
  kstep 3
  case h_mem => tactic =>
    simp only [address_size]
    exact hF'
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v _
  have hv : v = s.regs.rax.toBitVec + s.regs.rbp.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v
  have hv' : v.toNat = p + allocSize N := by
    rw [hv, hrax]
    have := allocSize_le N
    bv_omega
  refine arena42_spec _ hf hp hrax hrbx ?_
  simp only [address_size, rip42]
  exact arena_mem (addr := arenaAddr) hF hk hpa hp0 hpe he rfl
    (by rw [ofNat_toNat_bv, ofNat_toNat_bv]; exact hv')

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `test %rax, %rax; jne L401cd2`, then the fill. -/
theorem arena69_spec (s : MachineData) (hf : CF t s) (hp : PF p N) (hN : 1 ≤ N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hrbx : s.regs.rbx.toBitVec.toNat = N)
    (hm : s.dmem =⋆ Owned N (BitVec.ofNat 64 p) ⋆ K t ra R) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 69⟩ := by
  sym => kstep 2; tactic =>
  rename_i w _
  have hw : w = s.regs.rax.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self]
  clear_value w; subst hw
  have hc : (!(s.regs.rax.toBitVec == BitVec.zero 64)) = true := by
    rw [bv_ne_zero (by rw [hrax, BitVec.toNat_ofNat]; omega)]; rfl
  simp only [hc, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact fill_spec _ hf hp hN hrax hrbx hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401d00: add %rax, %rbp; mov %rbp, arena`, then `arena69_spec`: the block at `p` is taken
from the current chunk. -/
theorem arena66_spec (s : MachineData) (hf : CF t s) (e' : Nat) (hN : 1 ≤ N)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hrbp : s.regs.rbp.toBitVec.toNat = allocSize N) (hrbx : s.regs.rbx.toBitVec.toNat = N)
    (hpa : p % 16 = 0) (hp0 : 0 < p) (hpe : p + allocSize N ≤ e') (he : e' ≤ 2 ^ 47)
    {old : Int} {F : Mem 64 → Prop} (hF : s.dmem =⋆ cell 8 arenaAddr old ⋆ F)
    (hk : ∀ m', (m' =⋆ cell 8 arenaAddr ((p + allocSize N : Nat) : Int) ⋆ F) →
      m' =⋆ HeapAt (p + allocSize N) e' ⋆ (Owned N (BitVec.ofNat 64 p) ⋆ (Stk t ra ⋆ R))) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 66⟩ := by
  have hp : PF p N := ⟨hpa, hp0, by have := allocSize_ge N; omega⟩
  have hF' : s.dmem =⋆ Eq ((Int.toBytes 8 old).At (BitVec.setWidth 64
      (BitVec.ofInt 64 (chunk007.toExecutable.addrOf 69).toInt +
        BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 74726)))) ⋆ F := by
    rw [rip69]; exact hF
  sym =>
  kstep 3
  case h_mem => tactic =>
    simp only [address_size]
    exact hF'
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v _
  have hv : v = s.regs.rax.toBitVec + s.regs.rbp.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value v
  have hv' : v.toNat = p + allocSize N := by
    rw [hv, hrax]
    have := allocSize_le N
    bv_omega
  refine arena69_spec _ hf hp hN hrax hrbx ?_
  simp only [address_size, rip69]
  exact arena_mem (addr := arenaAddr) hF hk hpa hp0 hpe he rfl
    (by rw [ofNat_toNat_bv, ofNat_toNat_bv]; exact hv')

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After `mmap` returned `p`: `lea 4095(%rax), %rdx; cmp $4094, %rdx; jbe L401d0f;
add %rax, %r12; mov %r12, arena_end`, then `arena39_spec`. -/
theorem fresh34_spec (s : MachineData) (hf : CF t s) (a e : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hrbp : s.regs.rbp.toBitVec.toNat = allocSize N) (hrbx : s.regs.rbx.toBitVec.toNat = N)
    (hr12 : s.regs.r12.toBitVec.toNat = chunkLen (allocSize N))
    (hpa : p % 4096 = 0) (hp0 : 0 < p) (hpl : p + chunkLen (allocSize N) ≤ 2 ^ 47)
    (hm : s.dmem =⋆ Zeros (chunkLen (allocSize N)) (BitVec.ofNat 64 p) ⋆
      (Stk t ra ⋆ (HeapAt a e ⋆ R))) :
    Eventually (step1 chunk007.toExecutable) (Post t R ra N)
      ⟨s, chunk007.toExecutable.addrOf 34⟩ := by
  sym => kstep 3; tactic =>
  rename_i v _
  have hv : v = s.regs.rax.toBitVec + BitVec.ofInt 64 (Int64.toInt 4095) - 4094#64 := by
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_zero64, ofNat_toNat_bv, BitVec.add_zero, ofNat_toNat_shr0',
      ofInt_disp_zero]
  clear_value v; subst hv
  kaddr
  generalize hx : s.regs.rax.toBitVec + BitVec.ofInt 64 (Int64.toInt 4095) = x
  have hx' : x.toNat = p + 4095 := by
    rw [← hx, hrax, show BitVec.ofInt 64 (Int64.toInt 4095) = 4095#64 from rfl]
    bv_omega
  clear hx
  rw [jbe_cond _ 4094 (by decide), hx']
  simp only [show ¬ (p + 4095 ≤ 4094) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  have h0 : s.dmem =⋆ Zeros (chunkLen (allocSize N)) (BitVec.ofNat 64 p) ⋆
      (HeapAt a e ⋆ (Stk t ra ⋆ R)) := by ecancel
  obtain ⟨F, hF, hk⟩ := HeapAt.refill h0 (allocSize_ge N) (chunkLen_ge _) hpl
  have hF' : s.dmem =⋆ Eq ((Int.toBytes 8 (e : Int)).At (BitVec.setWidth 64
      (BitVec.ofInt 64 (chunk007.toExecutable.addrOf 39).toInt +
        BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 74794)))) ⋆
      (cell 8 arenaAddr (a : Int) ⋆ F) := by
    rw [rip39]; exact hF
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size]
    exact hF'
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i w _
  have hw : w = s.regs.rax.toBitVec + s.regs.r12.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value w
  have hw' : w.toNat = p + chunkLen (allocSize N) := by
    rw [hw, hrax]
    bv_omega
  refine arena39_spec (F := cell 8 arenaEndAddr ((p + chunkLen (allocSize N) : Nat) : Int) ⋆ F)
    (old := (a : Int)) _ hf (p + chunkLen (allocSize N)) hrax hrbp hrbx (by omega) hp0
    (by have := chunkLen_ge (allocSize N); omega) hpl ?_
    (fun m' h => hk m' (by rw [sep_comm_l]; exact h))
  simp only [address_size, rip39, ofNat_toNat_bv]
  have h1 := Mem.storeInt_sep _ 8 _ _ _ ⟨hF, Int.toBytes_length _ _⟩ w.toInt
  rw [sep_comm_l]
  unfold cell at h1 ⊢
  rw [toBytes_toInt (n := 8) w, hw'] at h1
  exact h1

/-! ## Choosing the block -/

/-- At the `mmap` system call: its arguments, with the block size in `rbp`, the byte count in
`rbx` and the chunk length in `r12`. -/
def MmapPre (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (N a e : Nat) (s : MachineData) :
    Prop :=
  s.regs.rax.toNat = 9 ∧ s.regs.rdi.toNat = 0 ∧ s.regs.rsi.toNat = chunkLen (allocSize N) ∧
    s.regs.rdx.toNat = 3 ∧ s.regs.r10.toNat = 0x22 ∧ s.regs.r8.toNat = 2 ^ 64 - 1 ∧
    s.regs.r9.toNat = 0 ∧ s.regs.rbp.toBitVec.toNat = allocSize N ∧
    s.regs.rbx.toBitVec.toNat = N ∧ s.regs.r12.toBitVec.toNat = chunkLen (allocSize N) ∧
    CF t s ∧ (s.dmem =⋆ Stk t ra ⋆ (HeapAt a e ⋆ R))

/-- Returned, or at the `mmap` system call. -/
def PreSys (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (N a e : Nat) (st : MachineState) :
    Prop :=
  Post t R ra N st ∨ (st.pc = chunk007.toExecutable.addrOf 33 ∧ MmapPre t ra R N a e st.data)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401c86`: the arguments of `mmap(0, len, 3, 0x22, -1, 0)`. -/
theorem mmap26_spec (s : MachineData) (hf : CF t s) (a e : Nat)
    (hrbp : s.regs.rbp.toBitVec.toNat = allocSize N) (hrbx : s.regs.rbx.toBitVec.toNat = N)
    (hrsi : s.regs.rsi.toBitVec.toNat = chunkLen (allocSize N))
    (hr12 : s.regs.r12.toBitVec.toNat = chunkLen (allocSize N))
    (hm : s.dmem =⋆ Stk t ra ⋆ (HeapAt a e ⋆ R)) :
    Eventually (step1 chunk007.toExecutable) (PreSys t R ra N a e)
      ⟨s, chunk007.toExecutable.addrOf 26⟩ := by
  sym => kstep 7; tactic =>
  refine .done _ (Or.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrbp, hrbx, hr12, hf, hm⟩)
  · rfl
  · simp (config := { zetaDelta := true })
  · rw [← UInt64.toNat_toBitVec]; exact hrsi
  · rfl
  · rfl
  · rfl
  · simp (config := { zetaDelta := true })

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401d20`, no bytes: `mov %rsi, %rbx; sub %rcx, %rdx; mov %rcx, %rax; mov $16, %ebp;
imul %rdi, %rbx; cmp $15, %rdx; ja L401cbe`, else a 4 MiB chunk. -/
theorem zero78_spec (s : MachineData) (hf : CF t s) (a e : Nat) (hN : N = 0)
    (hae : a ≤ e) (he : e ≤ 2 ^ 47) (ha : a % 16 = 0) (ha0 : a = 0 → e = 0)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 a) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 e)
    (hmul : s.regs.rsi.toNat * s.regs.rdi.toNat = N)
    (hm : s.dmem =⋆ Stk t ra ⋆ (HeapAt a e ⋆ R)) :
    Eventually (step1 chunk007.toExecutable) (PreSys t R ra N a e)
      ⟨s, chunk007.toExecutable.addrOf 78⟩ := by
  sym => kstep 8; tactic =>
  rename_i dv _ bv _ _ _ _ _ cv _
  have hdv : dv = s.regs.rdx.toBitVec - s.regs.rcx.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  have hcv : cv = dv - 15#64 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat]
  have hbv : bv.toNat = N := by
    simp (config := { zetaDelta := true })
    have := hmul
    omega
  clear_value dv bv cv
  subst hcv
  have hdv' : dv.toNat = e - a := by rw [hdv, hrdx, hrcx]; bv_omega
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ja_cond _ 15 (by decide), hdv']
  subst hN
  by_cases h15 : 15 < e - a
  · simp only [h15, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have h0 : s.dmem =⋆ HeapAt a e ⋆ (Stk t ra ⋆ R) := by ecancel
    obtain ⟨F, hF, hk⟩ := HeapAt.alloc (sz := 0) (size := allocSize 0) h0 (Nat.zero_le _)
      (by show a + 16 ≤ e; omega) he
    have ha1 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · have := ha0 h; omega
      · exact h
    exact eventually_weaken _ _ _ _ (fun _ h => Or.inl h)
      (arena39_spec _ hf e hrcx rfl hbv ha ha1 (by show a + 16 ≤ e; omega) he hF hk)
  · simp only [h15, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 4; tactic =>
    apply mmap26_spec (a := a) (e := e)
    · exact hf
    · rfl
    · exact hbv
    · rfl
    · rfl
    · exact hm

set_option maxRecDepth 100000 in
theorem c7a11 : chunk007.toExecutable.addrOf 11 = 0x401c8e := by decide
set_option maxRecDepth 100000 in
theorem c7a14 : chunk007.toExecutable.addrOf 14 = 0x401c9c := by decide

/-- `cmp b, a; jnc`: `b ≤ a` unsigned. -/
theorem nc_cond (a b : BitVec 64) :
    (!((a - b).unsigned != a.unsigned - b.unsigned)) = decide (b.toNat ≤ a.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : b.toNat ≤ a.toNat
  · have h1 : (a - b).unsigned = a.unsigned - b.unsigned := by
      simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    simp [h1, h]
  · have h1 : (a - b).unsigned ≠ a.unsigned - b.unsigned := by
      simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    simp [h1, h]

theorem pos_of_fit {a e k : Nat} (ha0 : a = 0 → e = 0) (h : a + k ≤ e) (hk : 0 < k) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with h' | h'
  · have := ha0 h'; omega
  · exact h'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `cmp %rbp, %r8; jnc L401d00; cmp $0x400000, %rbp; jbe L401e0c; …`: from the current chunk
when the block fits, else set up a new one. -/
theorem cmp19_spec (s : MachineData) (hf : CF t s) (a e : Nat)
    (hae : a ≤ e) (he : e ≤ 2 ^ 47) (ha : a % 16 = 0) (ha0 : a = 0 → e = 0)
    (hN1 : 1 ≤ N) (hN : N ≤ 2 ^ 40)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a)
    (hrbp : s.regs.rbp.toBitVec.toNat = allocSize N) (hrbx : s.regs.rbx.toBitVec.toNat = N)
    (hr8 : s.regs.r8.toBitVec.toNat = e - a)
    (hm : s.dmem =⋆ Stk t ra ⋆ (HeapAt a e ⋆ R)) :
    Eventually (step1 chunk007.toExecutable) (PreSys t R ra N a e)
      ⟨s, chunk007.toExecutable.addrOf 19⟩ := by
  have hle := allocSize_le N
  have h16 := allocSize_pos N
  sym => kstep 2; tactic =>
  rename_i cv _
  have hcv : cv = s.regs.r8.toBitVec - s.regs.rbp.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat]
  clear_value cv; subst hcv
  rw [nc_cond, hr8, hrbp]
  by_cases hfit : allocSize N ≤ e - a
  · simp only [hfit, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have h0 : s.dmem =⋆ HeapAt a e ⋆ (Stk t ra ⋆ R) := by rw [sep_comm_l] at hm; exact hm
    obtain ⟨F, hF, hk⟩ := HeapAt.alloc (sz := N) (size := allocSize N) h0 (allocSize_ge N)
      (by omega) he
    exact eventually_weaken _ _ _ _ (fun _ h => Or.inl h)
      (arena66_spec _ hf e hN1 hrax hrbp hrbx ha (pos_of_fit ha0 (by omega : a + 16 ≤ e) (by omega))
        (by omega) he hF hk)
  · simp only [hfit, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i cv _
    have hcv : cv = s.regs.rbp.toBitVec - 4194304#64 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.ofNat_toNat]
    clear_value cv; subst hcv
    rw [jbe_cond _ 4194304 (by decide), hrbp]
    have hlen : chunkLen (allocSize N) = if allocSize N ≤ 0x400000 then 0x400000
        else (allocSize N + 4095) / 4096 * 4096 := rfl
    by_cases hsmall : allocSize N ≤ 4194304
    · simp only [hsmall, decide_true, ↓reduceIte]
      sym => kstep 4; tactic =>
      apply mmap26_spec (a := a) (e := e)
      · exact hf
      · exact hrbp
      · exact hrbx
      · rw [hlen, if_pos hsmall]; rfl
      · rw [hlen, if_pos hsmall]; rfl
      · exact hm
    · simp only [hsmall, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 2; tactic =>
      rename_i v _
      have hv : v = (s.regs.rbp.toBitVec + 4095#64) &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ 12) := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
          BitVec.ofNat_toNat, address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_disp_zero,
          ofInt_zero64, BitVec.add_zero, ofNat_toNat_bv]
        rfl
      clear_value v; subst hv
      have hvn : ((s.regs.rbp.toBitVec + 4095#64) &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ 12)).toNat =
          chunkLen (allocSize N) := by
        rw [and_mask _ 12 (by decide), BitVec.toNat_add, hrbp, hlen, if_neg hsmall]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]
      sym => kstep 1; tactic =>
      apply mmap26_spec (a := a) (e := e)
      · exact hf
      · exact hrbp
      · exact hrbx
      · first
          | (simp only [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hvn)
          | (rw [← hvn]; rfl)
      · first
          | (simp only [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hvn)
          | (rw [← hvn]; rfl)
      · exact hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `mov arena_end, %rdx; mov %rax, %rbx; lea 15(%rax), %rbp; mov arena, %rax; mov %rdx, %r8;
mov %rax, %rcx; sub %rax, %r8; and $-16, %rbp; jz L401d20`. -/
theorem nz10_spec (s : MachineData) (hf : CF t s) (a e : Nat)
    (hae : a ≤ e) (he : e ≤ 2 ^ 47) (ha : a % 16 = 0) (ha0 : a = 0 → e = 0)
    (hrax : s.regs.rax.toBitVec.toNat = N) (hmul : s.regs.rsi.toNat * s.regs.rdi.toNat = N)
    (hN : N ≤ 2 ^ 40)
    (hm : s.dmem =⋆ Stk t ra ⋆ (HeapAt a e ⋆ R)) :
    Eventually (step1 chunk007.toExecutable) (PreSys t R ra N a e)
      ⟨s, chunk007.toExecutable.addrOf 10⟩ := by
  have hmA : s.dmem =⋆ cell 8 arenaAddr (a : Int) ⋆ (cell 8 arenaEndAddr (e : Int) ⋆
      (HeapRest a e ⋆ (Stk t ra ⋆ R))) := by
    rw [HeapAt_eq] at hm
    rw [sep_comm_l] at hm
    simpa only [sep_assoc] using hm
  have hmE := sep_rot2 hmA
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c7a11]
    exact hmE
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c7a14]
    exact hmA
  case h_len => exact Int.toBytes_length _ _
  kstep 5
  tactic =>
  rename_i dv _ bv _
  have hdv : dv.toNat = e - a := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat, ofInt_cell8]
    rw [BitVec.toNat_sub_of_le (by simp; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have hbv' : bv = (s.regs.rax.toBitVec + 15#64) &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ 4) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat, address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_disp_zero,
      ofInt_zero64, BitVec.add_zero, ofNat_toNat_bv]
    rfl
  have hbv : bv.toNat = (N + 15) / 16 * 16 := by
    rw [hbv', and_mask _ 4 (by decide), BitVec.toNat_add, hrax]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  clear_value dv bv
  have hrcx : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (a : Int)))).toNat).toNat = BitVec.ofNat 64 a := by
    simp only [ofNat_toNat_bv, ofInt_cell8]
  by_cases hz : N = 0
  · have hc : (bv == BitVec.zero 64) = true := by
      simp only [beq_iff_eq, BitVec.zero]; apply BitVec.eq_of_toNat_eq; rw [hbv, hz]; rfl
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    apply zero78_spec (a := a) (e := e)
    · exact hf
    · exact hz
    · exact hae
    · exact he
    · exact ha
    · exact ha0
    · exact hrcx
    · exact ofInt_cell8 e
    · exact hmul
    · exact hm
  · have hc : (bv == BitVec.zero 64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro h; have := congrArg BitVec.toNat h; rw [hbv] at this; simp at this; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    apply cmp19_spec (a := a) (e := e)
    · exact hf
    · exact hae
    · exact he
    · exact ha
    · exact ha0
    · omega
    · exact hN
    · exact ofInt_cell8 a
    · rw [hbv]; unfold allocSize; rw [if_neg hz]
    · exact hrax
    · exact hdv
    · exact hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `mov %rdi, %rax; mul %rsi; jo L401d0f`: `N = cnt * size` bytes, no overflow. -/
theorem nz7_spec (s : MachineData) (hf : CF t s) (a e : Nat)
    (hae : a ≤ e) (he : e ≤ 2 ^ 47) (ha : a % 16 = 0) (ha0 : a = 0 → e = 0)
    (hmul : s.regs.rdi.toNat * s.regs.rsi.toNat = N) (hN : N ≤ 2 ^ 40)
    (hm : s.dmem =⋆ Stk t ra ⋆ (HeapAt a e ⋆ R)) :
    Eventually (step1 chunk007.toExecutable) (PreSys t R ra N a e)
      ⟨s, chunk007.toExecutable.addrOf 7⟩ := by
  sym => kstep 3; tactic =>
  rename_i av v vn st _ _ _ _
  have hv : v = s.regs.rdi.toBitVec * s.regs.rsi.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hvn : vn = (s.regs.rdi.toNat : Int) * (s.regs.rsi.toNat : Int) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_u64,
      UInt64.toNat_toBitVec, BitVec.unsigned]
  have hvN : v.toNat = N := by
    rw [hv, BitVec.toNat_mul, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, hmul]
    omega
  have hc : (v.unsigned != vn) = false := by
    rw [hvn, BitVec.unsigned, hvN, ← hmul]
    simp
  have hw : (Width.W64 == Width.W8) = false := by decide
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  apply nz10_spec (a := a) (e := e)
  · simp (config := { zetaDelta := true }) only [hw, Bool.false_eq_true, ↓reduceIte]
    exact hf
  · exact hae
  · exact he
  · exact ha
  · exact ha0
  · simp (config := { zetaDelta := true }) [hw]
    have := hmul
    omega
  · simp (config := { zetaDelta := true }) only [hw, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.mul_comm]; exact hmul
  · exact hN
  · simp (config := { zetaDelta := true }) only [hw, Bool.false_eq_true, ↓reduceIte]
    exact hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `calloc`'s entry: load `arena` and `arena_end`, push `r12`, `rbp`, `rbx`; `test %rsi, %rsi;
jz L401d20`. -/
theorem entry0_spec (a e : Nat)
    (hae : a ≤ e) (he : e ≤ 2 ^ 47) (ha : a % 16 = 0) (ha0 : a = 0 → e = 0)
    (hmul : t.regs.rdi.toNat * t.regs.rsi.toNat = N) (hN : N ≤ 2 ^ 40) (hdf : t.df = false)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 24 t.regs.rsp.toBitVec ⋆ (HeapAt a e ⋆ R))) :
    Eventually (step1 chunk007.toExecutable) (PreSys t R ra N a e)
      ⟨t, chunk007.toExecutable.addrOf 0⟩ := by
  rw [reserve24_eq] at hm
  have hmA : t.dmem =⋆ cell 8 arenaAddr (a : Int) ⋆ (cell 8 arenaEndAddr (e : Int) ⋆
      (HeapRest a e ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        ((Owned 8 (t.regs.rsp.toBitVec - 24) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 16) ⋆
          Owned 8 (t.regs.rsp.toBitVec - 8))) ⋆ R)))) := by
    rw [HeapAt_eq] at hm; ecancel
  have hmE := sep_rot2 hmA
  have h1 : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 16) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (HeapAt a e ⋆ R)))) := by ecancel
  clear hm
  obtain ⟨b8, hb8, h1⟩ := Owned.elim h1
  obtain ⟨b16, hb16, h2⟩ := Owned.elim (sep_rot2 h1)
  clear h1
  obtain ⟨b24, hb24, h3⟩ := Owned.elim (sep_rot3 h2)
  clear h2
  have key1 : ∀ A x, A = t.regs.rsp.toBitVec - 8 → x = t.regs.r12.toBitVec →
      Mem.storeInt t.dmem A 8 x.toInt =⋆
        cell 8 (t.regs.rsp.toBitVec - 8) t.regs.r12.toBitVec.toInt ⋆
          (Eq (b24.At (t.regs.rsp.toBitVec - 24)) ⋆ (Eq (b16.At (t.regs.rsp.toBitVec - 16)) ⋆
            (RetCell ra t.regs.rsp.toBitVec ⋆ (HeapAt a e ⋆ R)))) := by
    rintro A x rfl rfl
    exact Mem.storeInt_sep _ 8 b8 _ t.dmem ⟨sep_rot3 h3, hb8⟩ _
  have key2 : ∀ A x B y, A = t.regs.rsp.toBitVec - 8 → x = t.regs.r12.toBitVec →
      B = t.regs.rsp.toBitVec - 16 → y = t.regs.rbp.toBitVec →
      Mem.storeInt (Mem.storeInt t.dmem A 8 x.toInt) B 8 y.toInt =⋆
        cell 8 (t.regs.rsp.toBitVec - 16) t.regs.rbp.toBitVec.toInt ⋆
          (cell 8 (t.regs.rsp.toBitVec - 8) t.regs.r12.toBitVec.toInt ⋆
            (Eq (b24.At (t.regs.rsp.toBitVec - 24)) ⋆
              (RetCell ra t.regs.rsp.toBitVec ⋆ (HeapAt a e ⋆ R)))) := by
    rintro A x B y hA hx rfl rfl
    exact Mem.storeInt_sep _ 8 b16 _ _ ⟨sep_rot3 (key1 A x hA hx), hb16⟩ _
  have key3 : ∀ A x B y C z, A = t.regs.rsp.toBitVec - 8 → x = t.regs.r12.toBitVec →
      B = t.regs.rsp.toBitVec - 16 → y = t.regs.rbp.toBitVec →
      C = t.regs.rsp.toBitVec - 24 → z = t.regs.rbx.toBitVec →
      Mem.storeInt (Mem.storeInt (Mem.storeInt t.dmem A 8 x.toInt) B 8 y.toInt) C 8 z.toInt =⋆
        Stk t ra ⋆ (HeapAt a e ⋆ R) := by
    rintro A x B y C z hA hx hB hy rfl rfl
    have := Mem.storeInt_sep _ 8 b24 _ _ ⟨sep_rot3 (key2 A x B y hA hx hB hy), hb24⟩
      t.regs.rbx.toBitVec.toInt
    unfold Stk; simp only [sep_assoc]; exact this
  have h3' := sep_rot3 h3
  clear h3
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c7a1]
    exact hmA
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c7a2]
    exact hmE
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3' ?_
    simp (config := { zetaDelta := true })
  case h_len => exact hb8
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (sep_rot3 (key1 _ _ ?_ ?_)) ?_
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }); bv_omega
  case h_len => exact hb16
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (sep_rot3 (key2 _ _ _ _ ?_ ?_ ?_ ?_)) ?_
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }); bv_omega
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }); bv_omega
  case h_len => exact hb24
  kstep 0
  tactic =>
  sym => kstep 2; tactic =>
  rename_i r1 r2 r3 tv _
  have hr1 : r1 = t.regs.rsp.toBitVec - 8 := by simp (config := { zetaDelta := true })
  have hr2 : r2 = t.regs.rsp.toBitVec - 16 := by
    simp (config := { zetaDelta := true }); bv_omega
  have hr3 : r3 = t.regs.rsp.toBitVec - 24 := by
    simp (config := { zetaDelta := true }); bv_omega
  have htv : tv = t.regs.rsi.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self]
  clear_value r1 r2 r3 tv
  subst hr1 hr2 hr3 htv
  have hm2 := key3 _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  have hf : CF t { t with
      regs := { t.regs with rsp := { toBitVec := t.regs.rsp.toBitVec - 24 } } } :=
    ⟨rfl, hdf, rfl, rfl, rfl⟩
  by_cases hz : t.regs.rsi.toNat = 0
  · have hc : (t.regs.rsi.toBitVec == BitVec.zero 64) = true := by
      simp only [beq_iff_eq, BitVec.zero]; apply BitVec.eq_of_toNat_eq
      simp only [UInt64.toNat_toBitVec, hz]; rfl
    simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    apply zero78_spec (a := a) (e := e)
    · exact hf
    · rw [← hmul, hz, Nat.mul_zero]
    · exact hae
    · exact he
    · exact ha
    · exact ha0
    · exact ofInt_cell8 a
    · exact ofInt_cell8 e
    · rw [Nat.mul_comm]; exact hmul
    · exact hm2
  · have hc : (t.regs.rsi.toBitVec == BitVec.zero 64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    apply nz7_spec (a := a) (e := e)
    · exact hf
    · exact hae
    · exact he
    · exact ha
    · exact ha0
    · exact hmul
    · exact hN
    · exact hm2

end
end Calloc

/-! ## `calloc` in the sparse image -/

section callocDense
attribute [local instance] chunk007_layout

set_option maxRecDepth 100000 in
theorem calloc_sys33 : sparseProg[841 + 33]? = some syscallD := by
  have := sparseProg_getElem? 7 (by decide) 33 (by decide)
  rw [chunk007_off] at this
  rw [this]; decide

theorem Calloc.run007 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat}
    {Q : MachineState → Prop} (hk : k ≤ 152)
    (h : Eventually (step1 chunk007.toExecutable) Q ⟨s, chunk007.toExecutable.addrOf k⟩)
    (hQ : ∀ m, Q m → Eventually (Proc.step sparseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, sparseProg.toExecutable.addrOf (841 + k)⟩, os, none⟩ := by
  rw [← chunk007_addrOf' k hk]
  exact lift (by rw [sparseImage_exe]; exact chunk007_eventually' h) hQ

theorem Calloc.pc007 {k : Nat} (hk : k ≤ 152) {m : MachineState}
    (h : m.pc = chunk007.toExecutable.addrOf k) :
    m = ⟨m.data, sparseProg.toExecutable.addrOf (841 + k)⟩ := by
  rw [← chunk007_addrOf' k hk, ← h]

end callocDense

/-- `calloc`'s entry in the sparse image. -/
noncomputable def sparseCalloc : Int64 := sparseProg.toExecutable.addrOf 841

set_option maxHeartbeats 4000000 in
/-- **`calloc(cnt, size)`** in the sparse image, for `cnt * size ≤ 2^40`: from the heap, it
returns a nonzero, 16-byte-aligned `p` with `cnt * size` zero bytes there, below `2^47`, and the
heap; it leaves the operating system alone (its `mmap`s change only memory). -/
theorem sparse_calloc_spec (cnt size : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseCalloc ra
      (fun _ t => SysV.Call 24 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = cnt ∧
        t.regs.rsi.toNat = size ∧ cnt * size ≤ 2 ^ 40)
      (fun os t os' s => os' = os ∧ ∃ p : Nat, s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧
        p % 16 = 0 ∧ 0 < p ∧ p + cnt * size ≤ 2 ^ 47 ∧
        SysV.Ret 24 (Heap ⋆ (Zeros (cnt * size) (BitVec.ofNat 64 p) ⋆ R)) ra t s) := by
  rintro os t ⟨⟨-, hdf, hm⟩, hrdi, hrsi, hN⟩
  obtain ⟨a, e, hae, he, ha16, ha0, hm1⟩ := Heap.elim (sep_rot3 hm)
  have hm2 := sep_rot3 (sep_rot3 hm1)
  clear hm hm1
  unfold sparseCalloc
  refine Calloc.run007 (k := 0) (by decide)
    (Calloc.entry0_spec (t := t) (R := R) (ra := ra) (N := cnt * size) a e hae he ha16 ha0
      (by rw [hrdi, hrsi]) hN hdf hm2) ?_
  rintro m (⟨hpc, hpost⟩ | ⟨hpc, hpre⟩)
  · exact .done _ ⟨rfl, hpc, rfl, hpost⟩
  rw [Calloc.pc007 (by decide) hpc]
  obtain ⟨hrax, hrdi', hrsi', hrdx, hr10, hr8, hr9, hrbp, hrbx, hr12, ⟨hrsp, hdf', h13, h14, h15⟩,
    hm⟩ := hpre
  have hlen := chunkLen_pos (allocSize (cnt * size))
  refine sparse_sys_mmap calloc_sys33 (chunkLen (allocSize (cnt * size))) (by omega) hrax hrdi'
    hrsi' hrdx hr10 hr8 hr9 fun rcx r11 p hp => ?_
  have hmz := mmap_mem hm hp (chunkLen_mod _)
  obtain ⟨hp4096, hp0, hpl, -, -⟩ := hp
  rw [pageRound_of_mod (chunkLen_mod _)] at hpl
  exact Calloc.run007 (k := 34) (by decide)
    (Calloc.fresh34_spec (t := t) (R := R) (ra := ra) (N := cnt * size) (p := p) _
      ⟨by first | exact hrsp | simpa [sysRegs, Reg64s.set64] using hrsp, hdf',
        by first | exact h13 | simpa [sysRegs, Reg64s.set64] using h13,
        by first | exact h14 | simpa [sysRegs, Reg64s.set64] using h14,
        by first | exact h15 | simpa [sysRegs, Reg64s.set64] using h15⟩ a e
      (by first | rfl | simp [sysRegs, Reg64s.set64])
      (by first | exact hrbp | simpa [sysRegs, Reg64s.set64] using hrbp)
      (by first | exact hrbx | simpa [sysRegs, Reg64s.set64] using hrbx)
      (by first | exact hr12 | simpa [sysRegs, Reg64s.set64] using hr12)
      (by simpa [pageSize] using hp4096) hp0 (by simpa [userTop] using hpl) hmz)
    fun m h => .done _ ⟨rfl, h.1, rfl, h.2⟩

section zallocDense
attribute [local instance] chunk017_layout

set_option maxRecDepth 100000 in
theorem c7a0' : (letI := chunk007_layout; chunk007.toExecutable.addrOf 0) = 0x401c60 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `nauty_zalloc`: `mov $1, %esi; jmp calloc`. -/
theorem Calloc.zalloc_step (t : MachineData) :
    Eventually (step1 chunk017.toExecutable)
      (fun st => st.pc = sparseCalloc ∧ ∃ x : UInt64, x.toNat = 1 ∧
        st.data = { t with regs := { t.regs with rsi := x } })
      ⟨t, chunk017.toExecutable.addrOf 0⟩ := by
  have h := chunk007_addrOf' 0 (by decide)
  rw [c7a0'] at h
  sym => kstep 2; tactic =>
  refine .done _ ⟨?_, ⟨1#64⟩, rfl, rfl⟩
  show _ = sparseProg.toExecutable.addrOf (841 + 0)
  rw [← h]
  show (chunk017.toExecutable.addrOf 2 + -1050 : Int64) = 0x401c60
  decide

end zallocDense

/-- `nauty_zalloc`'s entry in the sparse image. -/
noncomputable def sparseNautyZalloc : Int64 := sparseProg.toExecutable.addrOf 1149

set_option maxHeartbeats 4000000 in
/-- **`nauty_zalloc(sz)`** in the sparse image, for `sz ≤ 2^40`: `calloc(sz, 1)`. -/
theorem sparse_nauty_zalloc_spec (sz : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseNautyZalloc ra
      (fun _ t => SysV.Call 24 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = sz ∧ sz ≤ 2 ^ 40)
      (fun os t os' s => os' = os ∧ ∃ p : Nat, s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧
        p % 16 = 0 ∧ 0 < p ∧ p + sz ≤ 2 ^ 47 ∧
        SysV.Ret 24 (Heap ⋆ (Zeros sz (BitVec.ofNat 64 p) ⋆ R)) ra t s) := by
  rintro os t ⟨hcall, hrdi, hsz⟩
  unfold sparseNautyZalloc
  rw [← chunk017_addrOf' 0 (by decide)]
  refine lift (by rw [sparseImage_exe]; exact chunk017_eventually' (Calloc.zalloc_step t)) ?_
  rintro ⟨d, pc⟩ ⟨hpc, x, hx, hd⟩
  simp only at hpc hd
  subst hpc hd
  refine ProcSpec.call (sparse_calloc_spec sz 1 R ra) ⟨hcall, hrdi, hx, by omega⟩ ?_
  rintro os' s ⟨rfl, p, hp⟩
  rw [Nat.mul_one] at hp
  exact .done _ ⟨rfl, rfl, rfl, p, hp⟩

/-- `nauty_zalloc(k * n)` gives an array of `n` zero cells of `k` bytes. -/
theorem sparse_nauty_zalloc_cells (k n : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseNautyZalloc ra
      (fun _ t => SysV.Call 24 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = k * n ∧ k * n ≤ 2 ^ 40)
      (fun os t os' s => os' = os ∧ ∃ p : Nat, s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧
        p % 16 = 0 ∧ 0 < p ∧ p + k * n ≤ 2 ^ 47 ∧
        SysV.Ret 24 (Heap ⋆ (CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ R)) ra t s) := by
  intro os t hpre
  have hz : ∀ a, Zeros (k * n) a = CellsAt k a (fun _ => 0) n :=
    fun a => CellsAt.zeros k n a (by have := hpre.2.2; omega)
  have := sparse_nauty_zalloc_spec (k * n) R ra os t hpre
  simp only [hz] at this
  exact this

end Track4.Sp.Fn
