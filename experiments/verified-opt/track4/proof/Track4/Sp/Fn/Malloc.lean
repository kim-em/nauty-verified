import Track4.Sp.Lib.Heap
import Track4.Sp.Lib.IO
import Track4.Sp.Fn.KStep
import Track4.Sparse.All
import Track4.Contract

/-!
# `malloc`

`malloc(sz)` (`freestanding.c`) is a bump allocator: it rounds `sz` up to a multiple of 16 (16
for 0), takes that many bytes from the current chunk `[arena, arena_end)` when they fit, and
otherwise maps a new chunk (4 MiB, or the block rounded up to whole pages) with `mmap` and
allocates from that. It never frees.

* `allocSize`, `chunkLen`: the block size and the size of a new chunk.
* `sparse_sys_mmap`: the `mmap` system call in the sparse image.
* `sparse_malloc_spec`: from `Heap ⋆ R`, `malloc(sz)` for `sz ≤ 2^40` returns a nonzero,
  16-byte-aligned `p` with `Heap ⋆ Owned sz p ⋆ R`, and leaves the operating system alone.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

set_option linter.unusedSimpArgs false

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense Track4.Sp.IO

/-! ## Sizes -/

/-- The block `malloc` and `calloc` take for `sz` bytes: `sz` rounded up to a multiple of 16,
and 16 for 0. -/
def allocSize (sz : Nat) : Nat := if sz = 0 then 16 else (sz + 15) / 16 * 16

/-- The chunk they map when the block does not fit: 4 MiB, or the block rounded up to pages. -/
def chunkLen (size : Nat) : Nat := if size ≤ 0x400000 then 0x400000 else (size + 4095) / 4096 * 4096

theorem allocSize_ge (sz : Nat) : sz ≤ allocSize sz := by unfold allocSize; split <;> omega
theorem allocSize_pos (sz : Nat) : 16 ≤ allocSize sz := by unfold allocSize; split <;> omega
theorem allocSize_mod (sz : Nat) : allocSize sz % 16 = 0 := by unfold allocSize; split <;> omega
theorem allocSize_le (sz : Nat) : allocSize sz ≤ sz + 16 := by unfold allocSize; split <;> omega

theorem chunkLen_ge (size : Nat) : size ≤ chunkLen size := by unfold chunkLen; split <;> omega
theorem chunkLen_mod (size : Nat) : chunkLen size % 4096 = 0 := by unfold chunkLen; split <;> omega
theorem chunkLen_pos (size : Nat) : 0x400000 ≤ chunkLen size := by unfold chunkLen; split <;> omega
theorem chunkLen_le (size : Nat) : chunkLen size ≤ size + 0x400000 := by
  unfold chunkLen; split <;> omega

theorem pageRound_of_mod {n : Nat} (h : n % 4096 = 0) : pageRound n = n := by
  unfold pageRound pageSize; omega

/-! ## `mmap` -/

/-- `mmap` adds the `len` zero bytes it maps (`len` a whole number of pages) as a separate part. -/
theorem mmap_mem {img : Image} {s : MachineData} {P : Mem 64 → Prop} {p len : Nat}
    (hm : s.dmem =⋆ P) (hf : img.Fresh s p len) (hl : len % 4096 = 0) :
    Mem.storeBytes s.dmem (BitVec.ofNat 64 p) (List.replicate (pageRound len) 0) =⋆
      Zeros len (BitVec.ofNat 64 p) ⋆ P := by
  rw [pageRound_of_mod hl]
  refine storeZeros_fresh hm fun i hi => (hf.2.2.2.2 i ?_).1
  rw [pageRound_of_mod hl]; exact hi

theorem sys_mmap_core {img : Image} {os : OS} {s : MachineData} {R : OS → MachineData → Prop}
    {E : Nat → Prop} (rcx r11 : BitVec 64) (len : Nat) (hlen : 0 < len)
    (hrax : s.regs.rax.toNat = 9) (hrdi : s.regs.rdi.toNat = 0) (hrsi : s.regs.rsi.toNat = len)
    (hrdx : s.regs.rdx.toNat = 3) (hr10 : s.regs.r10.toNat = 0x22)
    (hr8 : s.regs.r8.toNat = 2 ^ 64 - 1) (hr9 : s.regs.r9.toNat = 0)
    (h : ∀ p : Nat, img.Fresh s p len →
      R os { s with regs := sysRegs s.regs rcx r11 (BitVec.ofNat 64 p),
                    dmem := Mem.storeBytes s.dmem (BitVec.ofNat 64 p)
                      (List.replicate (pageRound len) 0) }) :
    Syscall img os { s with regs := exitRegs s.regs rcx r11 } R E := by
  unfold Syscall
  simp only [exitRegs, Reg64s.set64, hrax]
  refine ⟨hrdi, by rw [hrsi]; exact hlen, hrdx, hr10, hr8, hr9, fun a ha => ?_⟩
  rw [hrsi] at ha ⊢
  have := h a ha
  simp only [sysRegs, Reg64s.set64] at this
  exact this

/-- `mmap(0, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0)` in the sparse
image: the process continues with any fresh `p` in `rax` and the mapped bytes zero. -/
theorem sparse_sys_mmap {k : Nat} (hk : sparseProg[k]? = some syscallD) {P : Proc → Prop}
    {os : OS} {s : MachineData} (len : Nat) (hlen : 0 < len)
    (hrax : s.regs.rax.toNat = 9) (hrdi : s.regs.rdi.toNat = 0) (hrsi : s.regs.rsi.toNat = len)
    (hrdx : s.regs.rdx.toNat = 3) (hr10 : s.regs.r10.toNat = 0x22)
    (hr8 : s.regs.r8.toNat = 2 ^ 64 - 1) (hr9 : s.regs.r9.toNat = 0)
    (h : ∀ (rcx r11 : BitVec 64) (p : Nat), sparseImage.Fresh s p len →
      Eventually (Proc.step sparseImage) P
        ⟨⟨{ s with regs := sysRegs s.regs rcx r11 (BitVec.ofNat 64 p),
                   dmem := Mem.storeBytes s.dmem (BitVec.ofNat 64 p)
                     (List.replicate (pageRound len) 0) },
          sparseProg.toExecutable.addrOf (k + 1)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, sparseProg.toExecutable.addrOf k⟩, os, none⟩ :=
  eventually_syscall sparseImage_exe hk fun r11 =>
    sys_mmap_core _ r11 len hlen hrax hrdi hrsi hrdx hr10 hr8 hr9 fun p hp => h _ r11 p hp

/-! ## `malloc` in its chunk -/

/-- What `malloc(sz)` returns: a nonzero, 16-byte-aligned `p` with `sz` owned bytes there, the
heap and the frame. -/
def MallocPost (sz : Nat) (R : Mem 64 → Prop) (ra : Int64) (t s : MachineData) : Prop :=
  ∃ p : Nat, s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧ p % 16 = 0 ∧ 0 < p ∧ p + sz ≤ 2 ^ 47 ∧
    SysV.Ret 16 (Heap ⋆ (Owned sz (BitVec.ofNat 64 p) ⋆ R)) ra t s

/-- The stack while `malloc` runs: `rbx` and `rbp` pushed below the return address. -/
abbrev MallocStack (t : MachineData) (ra : Int64) : Mem 64 → Prop :=
  cell 8 (t.regs.rsp.toBitVec - 16) t.regs.rbx.toBitVec.toInt ⋆
    (cell 8 (t.regs.rsp.toBitVec - 8) t.regs.rbp.toBitVec.toInt ⋆ RetCell ra t.regs.rsp.toBitVec)

theorem reserve16_eq (r : BitVec 64) :
    Reserve 16 r = Owned 8 (r - 16) ⋆ Owned 8 (r - 8) := by
  rw [Reserve, show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega)]
  congr 2; bv_omega


/-- `x & -2^k` rounds down to a multiple of `2^k`. -/
theorem and_mask (x : BitVec 64) (k : Nat) (hk : k ≤ 64) :
    (x &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ k)).toNat = x.toNat / 2 ^ k * 2 ^ k := by
  have hx := x.isLt
  have hpow : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : 2 ^ 64 - 2 ^ k = (2 ^ (64 - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [h2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases hki : k ≤ i
  · simp only [hki, decide_true, Bool.true_and, Nat.sub_add_cancel hki]
    by_cases hi : i < 64
    · simp [show i - k < 64 - k by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [hki]

theorem sep_rot2 {A B C Y : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ Y))) :
    m =⋆ B ⋆ (A ⋆ (C ⋆ Y)) := by rw [sep_comm_l]; exact h

theorem sep_rot3 {A B C Y : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ Y))) :
    m =⋆ C ⋆ (A ⋆ (B ⋆ Y)) := by rw [sep_comm_l B C Y] at h; rw [sep_comm_l] at h; exact h

/-- Popping the two saved registers and returning gives back the stack `Ret 16` expects. -/
theorem stack_ret {r : BitVec 64} {x y : Int} {ra : Int64} {Y : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ cell 8 (r - 16) x ⋆ (cell 8 (r - 8) y ⋆ (RetCell ra r ⋆ Y))) :
    m =⋆ Owned 8 r ⋆ (Reserve 16 r ⋆ Y) := by
  rw [reserve16_eq]
  have h2 := Owned.intro (sep_rot3 h) (Int.toBytes_length _ _)
  refine sep_mono (fun _ h => h) (fun m h => ?_) h2
  rw [sep_assoc]
  exact Owned.intro (sep_mono (fun _ h => h) (fun m h => Owned.intro h (Int.toBytes_length _ _)) h)
    (Int.toBytes_length _ _)

section malloc
attribute [local instance] chunk006_layout

theorem c6a1 : chunk006.toExecutable.addrOf 1 = 0x401ba7 := by decide
theorem c6a2 : chunk006.toExecutable.addrOf 2 = 0x401bae := by decide
theorem c6a27 : chunk006.toExecutable.addrOf 27 = 0x401c0f := by decide
theorem c6a30 : chunk006.toExecutable.addrOf 30 = 0x401c19 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401bbf: add %rax, %rbx; mov %rbx, arena; pop %rbx; pop %rbp; ret`: the block at `p = rax`
of `size = rbx` bytes is taken. -/
theorem malloc_tail (t s : MachineData) (R F : Mem 64 → Prop) (ra : Int64) (sz p size : Nat)
    (old : Int) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hrbx : s.regs.rbx.toBitVec.toNat = size)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16) (hdf : s.df = false)
    (h12 : s.regs.r12 = t.regs.r12) (h13 : s.regs.r13 = t.regs.r13)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hps : p + size < 2 ^ 64) (hp16 : p % 16 = 0) (hp0 : 0 < p) (hpsz : p + sz ≤ 2 ^ 47)
    (hm : s.dmem =⋆ cell 8 arenaAddr old ⋆ F)
    (hk : ∀ m', (m' =⋆ cell 8 arenaAddr ((p + size : Nat) : Int) ⋆ F) →
      m' =⋆ MallocStack t ra ⋆ (Heap ⋆ (Owned sz (BitVec.ofNat 64 p) ⋆ R))) :
    Eventually (step1 chunk006.toExecutable) (fun st => st.pc = ra ∧ MallocPost sz R ra t st.data)
      ⟨s, chunk006.toExecutable.addrOf 27⟩ := by
  sym =>
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c6a30]
    exact hm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v _
  have hv : v.toNat = p + size := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.toNat_add, hrax, hrbx, BitVec.toNat_ofNat]
    omega
  clear_value v
  have key : ∀ A x, A = arenaAddr → x = v → Mem.storeInt s.dmem A 8 x.toInt =⋆
      cell 8 (t.regs.rsp.toBitVec - 16) t.regs.rbx.toBitVec.toInt ⋆
        (cell 8 (t.regs.rsp.toBitVec - 8) t.regs.rbp.toBitVec.toInt ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ (Heap ⋆ (Owned sz (BitVec.ofNat 64 p) ⋆ R)))) := by
    rintro A x rfl rfl
    have hm1 := Mem.storeInt_sep _ 8 _ F s.dmem ⟨hm, Int.toBytes_length _ _⟩ x.toInt
    have := hk _ (by rw [← cell_toInt arenaAddr x hv]; exact hm1)
    simpa only [MallocStack, sep_assoc] using this
  clear hk hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq (key _ _ ?_ ?_) ?_
    · simp only [address_size, rip_addr, c6a30]; decide
    · simp
    · simp (config := { zetaDelta := true }) [hrsp]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (sep_rot2 (key _ _ ?_ ?_)) ?_
    · simp only [address_size, rip_addr, c6a30]; decide
    · simp
    · simp (config := { zetaDelta := true }) [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (sep_rot3 (key _ _ ?_ ?_)) ?_
    · simp only [address_size, rip_addr, c6a30]; decide
    · simp
    · simp (config := { zetaDelta := true }) [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hreg : ∀ x : UInt64, ({ toBitVec := BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt)) } : UInt64) = x := by
    intro x; rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  refine .done _ ⟨?_, p, ?_, hp16, hp0, hpsz, ?_, hdf, ⟨hreg _, hreg _, h12, h13, h14, h15⟩, ?_⟩
  · dsimp only; rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · first | exact hrax | simpa using hrax
  · simp (config := { zetaDelta := true }) [hrsp]
    bv_omega
  · refine stack_ret (key _ _ ?_ ?_)
    · simp only [address_size, rip_addr, c6a30]; decide
    · simp

/-- The rest of the current chunk and the junk, as one part (so the two cells stand apart). -/
def HeapRest (a e : Nat) : Mem 64 → Prop := Owned (e - a) (BitVec.ofNat 64 a) ⋆ Junk

theorem HeapAt_eq (a e : Nat) :
    HeapAt a e = cell 8 arenaAddr (a : Int) ⋆ (cell 8 arenaEndAddr (e : Int) ⋆ HeapRest a e) := by
  unfold HeapAt HeapRest; simp only [sep_assoc]

/-- The heap's invariants. -/
def HeapInv (a e : Nat) : Prop := a ≤ e ∧ e ≤ 2 ^ 47 ∧ a % 16 = 0 ∧ (a = 0 → e = 0)

/-- `malloc` after its two pushes, with the heap at `a`, `e`. -/
def Pushed (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (a e : Nat) (s : MachineData) :
    Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16 ∧ s.df = false ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    (s.dmem =⋆ MallocStack t ra ⋆ (HeapAt a e ⋆ R))

/-- `malloc` at its `mmap` system call: the block does not fit, and the arguments are set. -/
def MmapPre (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (a e sz : Nat) (s : MachineData) :
    Prop :=
  HeapInv a e ∧ e - a < allocSize sz ∧ s.regs.rax.toNat = 9 ∧ s.regs.rdi.toNat = 0 ∧
    s.regs.rsi.toNat = chunkLen (allocSize sz) ∧ s.regs.rdx.toNat = 3 ∧
    s.regs.r10.toNat = 0x22 ∧ s.regs.r8.toNat = 2 ^ 64 - 1 ∧ s.regs.r9.toNat = 0 ∧
    s.regs.rbx.toNat = allocSize sz ∧ s.regs.rbp.toNat = chunkLen (allocSize sz) ∧
    Pushed t ra R a e s

/-- Where `malloc`'s code before the system call leads: returned, or at the `mmap`. -/
def MallocQ (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (a e sz : Nat)
    (st : MachineState) : Prop :=
  (st.pc = ra ∧ MallocPost sz R ra t st.data) ∨
    (st.pc = (letI := chunk006_layout; chunk006.toExecutable.addrOf 21) ∧ MmapPre t ra R a e sz st.data)

theorem ja_cond (x : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) :
    (!(x - BitVec.ofNat 64 k).unsigned != x.unsigned - (BitVec.ofNat 64 k).unsigned &&
      !x - BitVec.ofNat 64 k == BitVec.zero 64) = decide (k < x.toNat) := by
  rw [← Bool.not_or, jbe_cond x k hk]
  by_cases h : x.toNat ≤ k <;> simp [h] <;> omega

theorem jbe_cond_reg (x y : BitVec 64) :
    ((x - y).unsigned != x.unsigned - y.unsigned || x - y == BitVec.zero 64) =
      decide (x.toNat ≤ y.toNat) := by
  have := jbe_cond x y.toNat y.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401bbf` from the arena: the block fits in `[a, e)`. -/
theorem malloc_arena (t s : MachineData) (R : Mem 64 → Prop) (ra : Int64) (sz a e : Nat)
    (hP : Pushed t ra R a e s) (hinv : HeapInv a e)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a)
    (hrbx : s.regs.rbx.toBitVec.toNat = allocSize sz) (hfit : allocSize sz ≤ e - a) :
    Eventually (step1 chunk006.toExecutable) (fun st => st.pc = ra ∧ MallocPost sz R ra t st.data)
      ⟨s, chunk006.toExecutable.addrOf 27⟩ := by
  obtain ⟨hrsp, hdf, h12, h13, h14, h15, hm⟩ := hP
  obtain ⟨hae, he, ha16, ha0⟩ := hinv
  have h16 := allocSize_pos sz
  have hge := allocSize_ge sz
  have hmod := allocSize_mod sz
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · have := ha0 h; omega
    · exact h
  rw [sep_comm_l] at hm
  obtain ⟨F, hF, hk⟩ := HeapAt.alloc hm hge (by omega) he
  refine malloc_tail t s R F ra sz a (allocSize sz) a hrax hrbx hrsp hdf h12 h13 h14 h15
    (by omega) ha16 ha (by omega) hF fun m' h => ?_
  have := Heap.intro (hk m' h) (by omega) he (by omega) (by omega)
  exact sep_rot3 this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401b87`: set up `mmap(0, len, 3, 0x22, -1, 0)` for a new chunk. -/
theorem malloc_map (t s : MachineData) (R : Mem 64 → Prop) (ra : Int64) (sz a e : Nat)
    (hP : Pushed t ra R a e s) (hinv : HeapInv a e) (hfit : e - a < allocSize sz)
    (hrbx : s.regs.rbx.toNat = allocSize sz) (hrsi : s.regs.rsi.toNat = chunkLen (allocSize sz))
    (hrbp : s.regs.rbp.toNat = chunkLen (allocSize sz)) :
    Eventually (step1 chunk006.toExecutable) (MallocQ t ra R a e sz)
      ⟨s, chunk006.toExecutable.addrOf 14⟩ := by
  sym => kstep 7; tactic =>
  obtain ⟨hrsp, hdf, h12, h13, h14, h15, hm⟩ := hP
  refine .done _ (Or.inr ⟨rfl, hinv, hfit, ?_, ?_, hrsi, ?_, ?_, ?_, ?_, hrbx, hrbp,
    hrsp, hdf, h12, h13, h14, h15, hm⟩)
  all_goals first | rfl | decide | simp (config := { zetaDelta := true }) | skip

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `mov $16, %ebx; cmp $15, %rdx; ja L401bbf; …`: `malloc(0)` takes 16 bytes. -/
theorem malloc_zero (t s : MachineData) (R : Mem 64 → Prop) (ra : Int64) (a e : Nat)
    (hP : Pushed t ra R a e s) (hinv : HeapInv a e)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a) (hrdx : s.regs.rdx.toBitVec.toNat = e - a) :
    Eventually (step1 chunk006.toExecutable) (MallocQ t ra R a e 0)
      ⟨s, chunk006.toExecutable.addrOf 8⟩ := by
  sym => kstep 3; tactic =>
  rename_i cv _
  have hcv : cv = s.regs.rdx.toBitVec - 15#64 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq]
  clear_value cv; subst hcv
  rw [ja_cond _ 15 (by decide), hrdx]
  by_cases h : 15 < e - a
  · simp only [h, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact eventually_trans _ _ _ _ (malloc_arena t _ R ra 0 a e hP hinv (by simpa using hrax)
      (by first | rfl | simp [allocSize]) (by simp [allocSize]; omega))
      fun st h => .done _ (Or.inl h)
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 3; tactic =>
    exact malloc_map t _ R ra 0 a e hP hinv (by simp [allocSize]; omega)
      (by first | rfl | simp [allocSize]) (by first | rfl | simp [allocSize, chunkLen])
      (by first | rfl | simp [allocSize, chunkLen])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L401bd0: cmp %rdx, %rbx; jbe L401bbf; cmp $0x400000, %rbx; jbe L401bf8; …`: a nonzero
block, from the arena when it fits, else from a new chunk. -/
theorem malloc_big (t s : MachineData) (R : Mem 64 → Prop) (ra : Int64) (sz a e : Nat)
    (hP : Pushed t ra R a e s) (hinv : HeapInv a e) (hsz : sz ≤ 2 ^ 40)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a) (hrdx : s.regs.rdx.toBitVec.toNat = e - a)
    (hrbx : s.regs.rbx.toBitVec.toNat = allocSize sz) :
    Eventually (step1 chunk006.toExecutable) (MallocQ t ra R a e sz)
      ⟨s, chunk006.toExecutable.addrOf 35⟩ := by
  have hle := allocSize_le sz
  sym => kstep 3; tactic =>
  rename_i cv _
  have hcv : cv = s.regs.rbx.toBitVec - s.regs.rdx.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat]
  clear_value cv; subst hcv
  rw [jbe_cond_reg, hrdx, hrbx]
  by_cases hfit : allocSize sz ≤ e - a
  · simp only [hfit, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact eventually_trans _ _ _ _ (malloc_arena t _ R ra sz a e hP hinv (by simpa using hrax)
      (by simpa using hrbx) hfit) fun st h => .done _ (Or.inl h)
  · simp only [hfit, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    rename_i cv _
    have hcv : cv = s.regs.rbx.toBitVec - 4194304#64 := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
        BitVec.ofNat_toNat]
    clear_value cv; subst hcv
    rw [jbe_cond _ 4194304 (by decide), hrbx]
    have hlen : chunkLen (allocSize sz) = if allocSize sz ≤ 0x400000 then 0x400000
        else (allocSize sz + 4095) / 4096 * 4096 := rfl
    by_cases hsmall : allocSize sz ≤ 4194304
    · simp only [hsmall, decide_true, ↓reduceIte]
      sym => kstep 4; tactic =>
      exact malloc_map t _ R ra sz a e hP hinv (by omega) (by simpa using hrbx)
        (by rw [hlen, if_pos hsmall]; rfl) (by rw [hlen, if_pos hsmall]; rfl)
    · simp only [hsmall, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 2; tactic =>
      rename_i v _
      have hv : v = (s.regs.rbx.toBitVec + 4095#64) &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ 12) := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
          BitVec.ofNat_toNat, address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_disp_zero,
          ofInt_zero64, BitVec.add_zero, ofNat_toNat_bv]
        rfl
      clear_value v; subst hv
      have hvn : ((s.regs.rbx.toBitVec + 4095#64) &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ 12)).toNat =
          chunkLen (allocSize sz) := by
        rw [and_mask _ 12 (by decide), BitVec.toNat_add, hrbx, hlen, if_neg hsmall]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]
      sym => kstep 2; tactic =>
      exact malloc_map t _ R ra sz a e hP hinv (by omega) (by simpa using hrbx)
        (by first
          | (simp only [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hvn)
          | (rw [← hvn]; rfl))
        (by first
          | (simp only [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hvn)
          | (rw [← hvn]; rfl))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `malloc`'s entry: load `arena` and `arena_end`, push `rbp` and `rbx`, round the size. -/
theorem malloc_entry (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (sz a e : Nat)
    (hinv : HeapInv a e) (hsz : sz ≤ 2 ^ 40) (hrdi : t.regs.rdi.toNat = sz) (hdf : t.df = false)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 16 t.regs.rsp.toBitVec ⋆ (HeapAt a e ⋆ R))) :
    Eventually (step1 chunk006.toExecutable) (MallocQ t ra R a e sz)
      ⟨t, chunk006.toExecutable.addrOf 0⟩ := by
  rw [reserve16_eq] at hm
  have hmA : t.dmem =⋆ cell 8 arenaAddr (a : Int) ⋆ (cell 8 arenaEndAddr (e : Int) ⋆
      (HeapRest a e ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        ((Owned 8 (t.regs.rsp.toBitVec - 16) ⋆ Owned 8 (t.regs.rsp.toBitVec - 8)) ⋆ R)))) := by
    rw [HeapAt_eq] at hm; ecancel
  have hmE := sep_rot2 hmA
  have h1 : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 16) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (HeapAt a e ⋆ R))) := by ecancel
  clear hm
  obtain ⟨b8, hb8, h1⟩ := Owned.elim h1
  obtain ⟨b16, hb16, h2⟩ := Owned.elim (sep_rot2 h1)
  clear h1
  have key1 : ∀ A x, A = t.regs.rsp.toBitVec - 8 → x = t.regs.rbp.toBitVec →
      Mem.storeInt t.dmem A 8 x.toInt =⋆ Eq (b16.At (t.regs.rsp.toBitVec - 16)) ⋆
        (cell 8 (t.regs.rsp.toBitVec - 8) t.regs.rbp.toBitVec.toInt ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ (HeapAt a e ⋆ R))) := by
    rintro A x rfl rfl
    exact sep_rot2 (Mem.storeInt_sep _ 8 b8 _ t.dmem ⟨sep_rot2 h2, hb8⟩ _)
  have key2 : ∀ A x B y, A = t.regs.rsp.toBitVec - 8 → x = t.regs.rbp.toBitVec →
      B = t.regs.rsp.toBitVec - 16 → y = t.regs.rbx.toBitVec →
      Mem.storeInt (Mem.storeInt t.dmem A 8 x.toInt) B 8 y.toInt =⋆
        MallocStack t ra ⋆ (HeapAt a e ⋆ R) := by
    rintro A x B y hA hx rfl rfl
    have := Mem.storeInt_sep _ 8 b16 _ _ ⟨key1 A x hA hx, hb16⟩ t.regs.rbx.toBitVec.toInt
    unfold MallocStack; rw [sep_assoc, sep_assoc]; exact this
  have h2' := sep_rot2 h2
  clear h2
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c6a1]
    exact hmA
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c6a2]
    exact hmE
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2' ?_
    simp (config := { zetaDelta := true })
  case h_len => exact hb8
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq (key1 _ _ ?_ ?_) ?_
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }); bv_omega
  case h_len => exact hb16
  kstep 0
  tactic =>
  sym => kstep 4; tactic =>
  rename_i r1 r0 dv _ bv _
  obtain ⟨hae, he, ha16, ha0⟩ := hinv
  have hr1 : r1 = t.regs.rsp.toBitVec - 8 := by simp (config := { zetaDelta := true })
  have hr0 : r0 = t.regs.rsp.toBitVec - 16 := by
    simp (config := { zetaDelta := true }); bv_omega
  have hrax : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (a : Int))) = BitVec.ofNat 64 a :=
    ofInt_cell8 a
  have hdv : dv.toNat = e - a := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat, ofInt_cell8]
    rw [BitVec.toNat_sub_of_le (by simp; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have hbv' : bv = (t.regs.rdi.toBitVec + 15#64) &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ 4) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.ofNat_toNat, address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_disp_zero,
      ofInt_zero64, BitVec.add_zero, ofNat_toNat_bv]
    rfl
  have hbv : bv.toNat = (sz + 15) / 16 * 16 := by
    rw [hbv', and_mask _ 4 (by decide), BitVec.toNat_add, UInt64.toNat_toBitVec, hrdi]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  clear_value r1 r0 dv bv
  subst hr1 hr0
  have hm2 := key2 _ _ _ _ rfl rfl rfl rfl
  by_cases hz : sz = 0
  · subst hz
    have hc : (bv == BitVec.zero 64) = true := by
      simp only [beq_iff_eq, BitVec.zero]; apply BitVec.eq_of_toNat_eq; rw [hbv]; rfl
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact malloc_zero t _ R ra a e ⟨rfl, hdf, rfl, rfl, rfl, rfl, hm2⟩ ⟨hae, he, ha16, ha0⟩ hrax hdv
  · have hc : (bv == BitVec.zero 64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro h; have := congrArg BitVec.toNat h; rw [hbv] at this; simp at this; omega
    simp only [hc, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact malloc_big t _ R ra sz a e ⟨rfl, hdf, rfl, rfl, rfl, rfl, hm2⟩ ⟨hae, he, ha16, ha0⟩ hsz hrax hdv
      (by rw [hbv]; unfold allocSize; rw [if_neg hz])

theorem jbe_not (cv X : BitVec 64) (k : Nat) (hcv : cv = X - BitVec.ofNat 64 k) (hk : k < 2 ^ 64)
    (hX : k < X.toNat) :
    (cv.unsigned != X.unsigned - (BitVec.ofNat 64 k).unsigned || cv == BitVec.zero 64) = false := by
  subst hcv; rw [jbe_cond X k hk]; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After `mmap` returned `p`: `lea 4095(%rax), %rdx; cmp $4094, %rdx; jbe …` (not taken, as `p`
is a nonzero page), `add %rax, %rbp; mov %rbp, arena_end`, then the block at `p`. -/
theorem malloc_resume (t s : MachineData) (R : Mem 64 → Prop) (ra : Int64) (sz a e p size len : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hrbx : s.regs.rbx.toBitVec.toNat = size) (hrbp : s.regs.rbp.toBitVec.toNat = len)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16) (hdf : s.df = false)
    (h12 : s.regs.r12 = t.regs.r12) (h13 : s.regs.r13 = t.regs.r13)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hp0 : 0 < p) (hp : p % 4096 = 0) (hpl : p + len ≤ 2 ^ 47) (hs : sz ≤ size)
    (hl : size ≤ len) (hsz16 : size % 16 = 0)
    (hm : s.dmem =⋆ Zeros len (BitVec.ofNat 64 p) ⋆ (MallocStack t ra ⋆ (HeapAt a e ⋆ R))) :
    Eventually (step1 chunk006.toExecutable) (fun st => st.pc = ra ∧ MallocPost sz R ra t st.data)
      ⟨s, chunk006.toExecutable.addrOf 22⟩ := by
  have hm' : s.dmem =⋆ Zeros len (BitVec.ofNat 64 p) ⋆ (HeapAt a e ⋆ (MallocStack t ra ⋆ R)) :=
    sep_mono (fun _ h => h) (fun _ h => by rw [sep_comm_l]; exact h) hm
  obtain ⟨F, hF, hk⟩ := HeapAt.refill hm' hs hl hpl
  clear hm hm'
  have hp16 : p % 16 = 0 := by omega
  sym => kstep 3; tactic =>
  rename_i cv _
  rw [jbe_not cv _ 4094 (by first | rfl | simp (config := { zetaDelta := true })) (by decide) (by
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_disp_zero, ofInt_zero64,
      BitVec.add_zero, ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, hrax]
    simp; omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c6a27]
    exact hF
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v _
  have hv : v.toNat = p + len := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.toNat_add, hrax, hrbp, BitVec.toNat_ofNat]
    omega
  clear_value v
  have key : ∀ A x, A = arenaEndAddr → x = v → Mem.storeInt s.dmem A 8 x.toInt =⋆
      cell 8 arenaAddr (a : Int) ⋆ (cell 8 arenaEndAddr ((p + len : Nat) : Int) ⋆ F) := by
    rintro A x rfl rfl
    have hm1 := Mem.storeInt_sep _ 8 _ _ s.dmem ⟨hF, Int.toBytes_length _ _⟩ x.toInt
    rw [← cell_toInt arenaEndAddr x hv, sep_comm_l]
    exact hm1
  refine malloc_tail t _ R _ ra sz p size a (by simpa using hrax) (by simpa using hrbx)
    (by simpa using hrsp) hdf h12 h13 h14 h15 (by omega) hp16 hp0 (by omega)
    (key _ _ (by simp only [address_size, rip_addr, c6a27]; decide) (by simp)) fun m' h => ?_
  have := Heap.intro (hk m' (by rw [sep_comm_l]; exact h)) (by omega) (by omega) (by omega) (by omega)
  exact sep_rot3 this

end malloc

/-! ## `malloc` in the sparse image -/

section mallocDense
attribute [local instance] chunk006_layout

theorem malloc_sys21 : sparseProg[787 + 21]? = some syscallD := by
  have := sparseProg_getElem? 6 (by decide) 21 (by decide)
  rw [chunk006_off] at this
  rw [this]; decide

theorem run006 {P : Proc → Prop} {os : OS} {s : MachineData} {k : Nat} {Q : MachineState → Prop}
    (hk : k ≤ 54)
    (h : Eventually (step1 chunk006.toExecutable) Q ⟨s, chunk006.toExecutable.addrOf k⟩)
    (hQ : ∀ m, Q m → Eventually (Proc.step sparseImage) P ⟨m, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, sparseProg.toExecutable.addrOf (787 + k)⟩, os, none⟩ := by
  rw [← chunk006_addrOf' k hk]
  exact lift (by rw [sparseImage_exe]; exact chunk006_eventually' h) hQ

theorem pc006 {k : Nat} (hk : k ≤ 54) {m : MachineState} (h : m.pc = chunk006.toExecutable.addrOf k) :
    m = ⟨m.data, sparseProg.toExecutable.addrOf (787 + k)⟩ := by
  rw [← chunk006_addrOf' k hk, ← h]

end mallocDense

/-- `malloc`'s entry in the sparse image. -/
noncomputable def sparseMalloc : Int64 := sparseProg.toExecutable.addrOf 787

set_option maxHeartbeats 4000000 in
/-- **`malloc(sz)`** in the sparse image, for `sz ≤ 2^40`: from the heap, it returns a nonzero,
16-byte-aligned `p` with `sz` owned bytes there, below `2^47`, and the heap; it leaves the
operating system alone (its `mmap`s change only memory). -/
theorem sparse_malloc_spec (sz : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseMalloc ra
      (fun _ t => SysV.Call 16 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = sz ∧ sz ≤ 2 ^ 40)
      (fun os t os' s => os' = os ∧ MallocPost sz R ra t s) := by
  rintro os t ⟨⟨-, hdf, hm⟩, hrdi, hsz⟩
  obtain ⟨a, e, hae, he, ha16, ha0, hm1⟩ := Heap.elim (sep_rot3 hm)
  have hm2 := sep_rot3 (sep_rot3 hm1)
  clear hm hm1
  unfold sparseMalloc
  refine run006 (k := 0) (by decide)
    (@malloc_entry t R ra sz a e ⟨hae, he, ha16, ha0⟩ hsz hrdi hdf hm2) ?_
  rintro m (⟨hpc, hpost⟩ | ⟨hpc, hpre⟩)
  · exact .done _ ⟨rfl, hpc, rfl, hpost⟩
  rw [pc006 (by decide) hpc]
  obtain ⟨hinv, hfit, hrax, hrdi', hrsi, hrdx, hr10, hr8, hr9, hrbx, hrbp, hrsp, hdf', h12, h13,
    h14, h15, hm⟩ := hpre
  have hlen := chunkLen_pos (allocSize sz)
  refine sparse_sys_mmap malloc_sys21 (chunkLen (allocSize sz)) (by omega) hrax hrdi' hrsi hrdx
    hr10 hr8 hr9 fun rcx r11 p hp => ?_
  have hmz := mmap_mem hm hp (chunkLen_mod _)
  obtain ⟨hp4096, hp0, hpl, -, -⟩ := hp
  rw [pageRound_of_mod (chunkLen_mod _)] at hpl
  have hsl := chunkLen_ge (allocSize sz)
  exact run006 (k := 22) (by decide)
    (@malloc_resume t _ R ra sz a e p (allocSize sz) (chunkLen (allocSize sz))
      (by first | rfl | simp [sysRegs, Reg64s.set64])
      (by first | exact hrbx | simpa [sysRegs, Reg64s.set64] using hrbx)
      (by first | exact hrbp | simpa [sysRegs, Reg64s.set64] using hrbp)
      (by first | exact hrsp | simpa [sysRegs, Reg64s.set64] using hrsp) hdf'
      (by first | exact h12 | simpa [sysRegs, Reg64s.set64] using h12)
      (by first | exact h13 | simpa [sysRegs, Reg64s.set64] using h13)
      (by first | exact h14 | simpa [sysRegs, Reg64s.set64] using h14)
      (by first | exact h15 | simpa [sysRegs, Reg64s.set64] using h15)
      hp0 (by simpa [pageSize] using hp4096) (by simpa [userTop] using hpl) (allocSize_ge sz) hsl
      (allocSize_mod sz) hmz)
    fun m h => .done _ ⟨rfl, h.1, rfl, h.2⟩

end Track4.Sp.Fn
