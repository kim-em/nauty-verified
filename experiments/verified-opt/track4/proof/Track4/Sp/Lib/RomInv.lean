import Track4.Sp.Lib.Memset
import Track4.Syscall
import Track4.Sp.Fn.Calloc
import Track4.Sp.Fn.Malloc

/-!
# Read-only tables stay readable across the whole process

nauty's `bit[]` tables are in `.rodata` (Kraken's read-only memory `rom`), and loads from them
work only while data memory holds none of their bytes (`Absent`). Kraken-level callees keep both
facts (`eventually_rom`, `Absent.post`), but a callee proved at the process level, such as
`malloc`, `calloc` or `nauty_zalloc` (whose `mmap`s add data memory), says nothing about them, and
its postcondition cannot give them back by separation (`Heap` holds `Junk`).

They hold anyway, for every execution of any image: no step changes `rom`; a store is carried out
only where data memory already holds every byte (`MachineData.store`), so it adds no address;
`read` stores into bytes that are mapped already; and `mmap` returns bytes that are in neither data
nor read-only memory, so not the table's (`InRom`).

* `RomInv r b n s`: `rom = r` and data memory holds none of the `n` bytes at `b`.
* `eventually_romInv`: every process execution keeps `RomInv r b n` when `r` holds the bytes.
* `ProcSpec.romInv`: so any process contract may be strengthened with it, with no change to the
  callee's contract.
* `RomCells.inRom`, `sparse_nautilBit_inRom`: tables in the sparse image's read-only memory.
* `sparse_malloc_romInv`, `sparse_calloc_romInv`, `sparse_nauty_zalloc_romInv`,
  `sparse_nauty_zalloc_cells_romInv`: the allocators' contracts with `RomInv`.
-/

namespace Track4.Sp

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.Dense

/-- Read-only memory `r` holds the `n` bytes at `b`. -/
def InRom (r : DataMem) (b : BitVec 64) (n : Nat) : Prop := ∀ i < n, b + BitVec.ofNat 64 i ∈ r

/-- The machine's read-only memory is `r`, and its data memory holds none of the `n` bytes at
`b`. -/
def RomInv (r : DataMem) (b : BitVec 64) (n : Nat) (s : MachineData) : Prop :=
  s.rom = r ∧ Absent b n s.dmem

/-! ## Memory facts -/

theorem isSome_of_mapM_id {l : List (Option UInt8)} (h : (l.mapM id).isSome) :
    ∀ x ∈ l, x.isSome := by
  induction l with
  | nil => simp
  | cons y l ih =>
    cases y with
    | none => simp [List.mapM_cons] at h
    | some v =>
      intro x hx
      simp only [List.mapM_cons, id] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · apply ih _ x hx
        cases e : l.mapM id <;> simp_all

theorem mem_of_loadBytes_isSome {m : DataMem} {a : BitVec 64} {k : Nat}
    (h : (Mem.loadBytes m a k).isSome) : ∀ i < k, a + BitVec.ofNat 64 i ∈ m := by
  intro i hi
  have := isSome_of_mapM_id h (m.get? (a + BitVec.ofNat 64 i))
    (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  rw [Std.ExtHashMap.get?_eq_getElem?] at this
  exact Std.ExtHashMap.mem_iff_isSome_getElem?.2 this

theorem mem_storeBytes {m : DataMem} {a x : BitVec 64} {bs : List UInt8}
    (hx : x ∈ Mem.storeBytes m a bs) : x ∈ m ∨ ∃ i < bs.length, x = a + BitVec.ofNat 64 i := by
  simp only [Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hx
  rcases hx with hx | hx
  · exact .inl hx
  · exact .inr ((mem_At_iff _ _ _).1 hx)

/-- A store where every byte is held adds no address. -/
theorem Absent.storeInt_of_some {m : DataMem} {a b : BitVec 64} {n k : Nat} {v : Int}
    (habs : Absent b n m) (h : (Mem.loadInt m a k).isSome) : Absent b n (Mem.storeInt m a k v) := by
  have hb : (Mem.loadBytes m a k).isSome := by
    unfold Mem.loadInt at h; cases e : Mem.loadBytes m a k <;> simp_all
  intro i hi hx
  rcases mem_storeBytes hx with hx | ⟨j, hj, he⟩
  · exact habs i hi hx
  · rw [Int.toBytes_length] at hj
    exact habs i hi (he ▸ mem_of_loadBytes_isSome hb j hj)

/-! ## Effects that keep the invariant -/

/-- Every outcome of `e` in the process (with its system calls) satisfies `RomInv r b n`. -/
structure SysSafe (img : Image) (r : DataMem) (b : BitVec 64) (n : Nat) (e : Effects) :
    Prop where
  sys : ∀ (P : Proc → Prop) (os : OS), Sys img P os e →
    Sys img (fun σ => P σ ∧ RomInv r b n σ.m.data) os e

/-- A system call keeps the invariant. -/
theorem Syscall.romInv {img : Image} {os : OS} {s : MachineData} {r : DataMem} {b : BitVec 64}
    {n : Nat} {R : OS → MachineData → Prop} {E : Nat → Prop} (hb : InRom r b n)
    (hs : RomInv r b n s) (h : Syscall img os s R E) :
    Syscall img os s (fun os' s' => R os' s' ∧ RomInv r b n s') E := by
  obtain ⟨hrom, habs⟩ := hs
  revert h
  unfold Syscall
  dsimp only
  split <;> intro h
  · obtain ⟨h0, hmap, hk⟩ := h
    refine ⟨h0, hmap, fun c hc => ⟨hk c hc, hrom, ?_⟩⟩
    intro i hi hx
    rcases mem_storeBytes hx with hx | ⟨j, hj, he⟩
    · exact habs i hi hx
    · have hc' : c ≤ s.regs.rdx.toNat := by
        unfold ReadCount at hc; split at hc <;> omega
      simp only [List.length_take] at hj
      exact habs i hi (he ▸ mem_of_loadBytes_isSome hmap j (by omega))
  · obtain ⟨h1, bs, h2, h3⟩ := h
    exact ⟨h1, bs, h2, fun c hc => ⟨h3 c hc, hrom, habs⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    refine ⟨h1, h2, h3, h4, h5, h6, fun a ha => ⟨h7 a ha, hrom, ?_⟩⟩
    intro i hi hx
    rcases mem_storeBytes hx with hx | ⟨j, hj, he⟩
    · exact habs i hi hx
    · simp only [List.length_replicate] at hj
      have hn := (ha.2.2.2.2 j hj).2
      rw [BitVec.ofNat_add, ← he, hrom] at hn
      have := hb i hi
      rw [Std.ExtHashMap.mem_iff_isSome_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, hn] at this
      exact absurd this (by simp)
  · exact h
  · exact h
  · exact h

namespace SysSafe
variable {img : Image} {r : DataMem} {b : BitVec 64} {n : Nat}

theorem done {st : MachineState} (h : RomInv r b n st.data) : SysSafe img r b n (.done st) :=
  ⟨fun _ _ hp => ⟨hp, h⟩⟩
theorem unimplemented (m : String) : SysSafe img r b n (.unimplemented m) := ⟨fun _ _ h => h⟩
theorem gp_unaligned (a : BitVec 64) (w : Nat) : SysSafe img r b n (.gp_unaligned a w) :=
  ⟨fun _ _ h => h⟩
theorem divide_error : SysSafe img r b n .divide_error := ⟨fun _ _ h => h⟩
theorem unaligned_sp (a : BitVec 64) : SysSafe img r b n (.unaligned_sp a) := ⟨fun _ _ h => h⟩
theorem nonmem_load {d a b' k} : SysSafe img r b n (.nonmem_load d a b' k) := ⟨fun _ _ h => h⟩
theorem nonmem_store {d a b' v k} :
    SysSafe img r b n (@Kraken.Effects.nonmem_store _ d a b' v k) := ⟨fun _ _ h => h⟩
theorem syscall {s : MachineData} {k : MachineData → Effects} (hb : InRom r b n)
    (hs : RomInv r b n s) (hk : ∀ s', RomInv r b n s' → SysSafe img r b n (k s')) :
    SysSafe img r b n (.syscall s k) := by
  refine ⟨fun P os h => ?_⟩
  simp only [Sys] at h ⊢
  exact Syscall.mono (fun os' s' h => (hk s' h.2).sys P os' h.1) (fun c h => ⟨h, hs⟩)
    (Syscall.romInv hb hs h)
theorem undefined {α : Type} [Kraken.NondetSupportingType α] {k : α → Effects}
    (h : ∀ v, SysSafe img r b n (k v)) : SysSafe img r b n (.undefined k) :=
  ⟨fun P os hq v => (h v).sys P os (hq v)⟩
theorem read {sp ok} (h : SysSafe img r b n (ok ())) :
    SysSafe img r b n (.require_read_access sp ok) := ⟨fun P os hq => h.sys P os hq⟩
theorem write {sp ok} (h : SysSafe img r b n (ok ())) :
    SysSafe img r b n (.require_write_access sp ok) := ⟨fun P os hq => h.sys P os hq⟩
theorem exec {sp ok} (h : SysSafe img r b n (ok ())) :
    SysSafe img r b n (.require_exec_access sp ok) := ⟨fun P os hq => h.sys P os hq⟩
theorem access {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    {a : BitVec 64} {k : UInt64} {ok : Unit → Effects}
    (hacc : ∀ sp (c : Unit → Effects), SysSafe img r b n (c ()) → SysSafe img r b n (acc sp c))
    (h : SysSafe img r b n (ok ())) : SysSafe img r b n (Kraken.require_access acc a k ok) := by
  unfold Kraken.require_access
  dsimp only
  split
  · exact hacc _ _ h
  · exact hacc _ _ (hacc _ _ h)
theorem ite {c : Prop} [Decidable c] {x y : Effects} (hx : c → SysSafe img r b n x)
    (hy : ¬c → SysSafe img r b n y) : SysSafe img r b n (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem load {s : MachineData} {a : BitVec 64} {w : Width} {ret : w.type → MachineData → Effects}
    (hs : RomInv r b n s) (hk : ∀ v s', RomInv r b n s' → SysSafe img r b n (ret v s')) :
    SysSafe img r b n (s.load a w ret) := by
  unfold MachineData.load
  refine access (fun _ _ h => read h) ?_
  split
  · exact hk _ _ hs
  · split
    · exact hk _ _ hs
    · exact nonmem_load

theorem loadAvx {s : MachineData} {a : BitVec 64} {w : AvxWidth}
    {ret : w.type → MachineData → Effects} {c : Bool}
    (hs : RomInv r b n s) (hk : ∀ v s', RomInv r b n s' → SysSafe img r b n (ret v s')) :
    SysSafe img r b n (s.loadAvx a w ret c) := by
  unfold MachineData.loadAvx
  split
  · exact gp_unaligned _ _
  · refine access (fun _ _ h => read h) ?_
    split
    · exact hk _ _ hs
    · split
      · exact hk _ _ hs
      · exact unimplemented _

theorem store {s : MachineData} {a : BitVec 64} {w : Width} {v : w.type}
    {ret : MachineData → Effects}
    (hs : RomInv r b n s) (hk : ∀ s', RomInv r b n s' → SysSafe img r b n (ret s')) :
    SysSafe img r b n (s.store a v ret) := by
  unfold MachineData.store
  refine access (fun _ _ h => write h) ?_
  split
  · rename_i heq
    exact hk _ ⟨hs.1, hs.2.storeInt_of_some (by rw [heq]; rfl)⟩
  · exact nonmem_store

theorem storeAvx {s : MachineData} {a : BitVec 64} {w : AvxWidth} {v : w.type}
    {ret : MachineData → Effects} {c : Bool}
    (hs : RomInv r b n s) (hk : ∀ s', RomInv r b n s' → SysSafe img r b n (ret s')) :
    SysSafe img r b n (s.storeAvx a v ret c) := by
  unfold MachineData.storeAvx
  split
  · exact gp_unaligned _ _
  · refine access (fun _ _ h => write h) ?_
    split
    · rename_i heq
      exact hk _ ⟨hs.1, hs.2.storeInt_of_some (by rw [heq]; rfl)⟩
    · exact unimplemented _

theorem set [Kraken.Labels] [AddressSize] {s : MachineData} {w : Width} {d : Dst w} {v : w.type}
    {p : Std.Rco Int64} {ret : MachineData → Effects}
    (hs : RomInv r b n s) (hk : ∀ s', RomInv r b n s' → SysSafe img r b n (ret s')) :
    SysSafe img r b n (s.set d v p ret) := by
  cases d with
  | reg => exact hk _ hs
  | mem a => exact store hs hk

theorem setAvx [Kraken.Labels] [AddressSize] {s : MachineData} {w : AvxWidth} {d : AvxDst w}
    {v : w.type} {p : Std.Rco Int64} {ret : MachineData → Effects} {c : Bool}
    (hs : RomInv r b n s) (hk : ∀ s', RomInv r b n s' → SysSafe img r b n (ret s')) :
    SysSafe img r b n (s.setAvx d v p ret c) := by
  cases d with
  | avx => exact hk _ hs
  | mem a => exact storeAvx hs hk

theorem setAvxLegacy [Kraken.Labels] [AddressSize] {s : MachineData} {w : AvxWidth}
    {d : AvxDst w} {v : w.type} {p : Std.Rco Int64} {ret : MachineData → Effects} {c : Bool}
    (hs : RomInv r b n s) (hk : ∀ s', RomInv r b n s' → SysSafe img r b n (ret s')) :
    SysSafe img r b n (s.setAvxLegacy d v p ret c) := by
  cases d with
  | avx => exact hk _ hs
  | mem a => exact storeAvx hs hk

theorem regOrMem [Kraken.Labels] [AddressSize] {s : MachineData} {w : Width} {o : RegOrMem w}
    {p : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    (hs : RomInv r b n s) (hk : ∀ v s', RomInv r b n s' → SysSafe img r b n (ret v s')) :
    SysSafe img r b n (o.interp s p ret) := by
  cases o with
  | reg => exact hk _ _ hs
  | mem a => exact load hs hk

theorem operand [Kraken.Labels] [AddressSize] {s : MachineData} {w : Width} {o : Operand w}
    {p : Std.Rco Int64} {ret : w.type → MachineData → Effects}
    (hs : RomInv r b n s) (hk : ∀ v s', RomInv r b n s' → SysSafe img r b n (ret v s')) :
    SysSafe img r b n (o.interp s p ret) := by
  cases o with
  | regOrMem o => exact regOrMem hs hk
  | imm => exact hk _ _ hs

theorem relRegOrMem [Kraken.Labels] [AddressSize] {s : MachineData} {o : RelRegOrMem}
    {p : Std.Rco Int64} {ret : BitVec 64 → MachineData → Effects}
    (hs : RomInv r b n s) (hk : ∀ v s', RomInv r b n s' → SysSafe img r b n (ret v s')) :
    SysSafe img r b n (o.interp s p ret) := by
  cases o with
  | rel => exact hk _ _ hs
  | reg => exact hk _ _ hs
  | mem a => exact load hs hk

theorem avxRegOrMem [Kraken.Labels] [AddressSize] {s : MachineData} {w : AvxWidth}
    {o : AvxRegOrMem w} {p : Std.Rco Int64} {ret : w.type → MachineData → Effects} {c : Bool}
    (hs : RomInv r b n s) (hk : ∀ v s', RomInv r b n s' → SysSafe img r b n (ret v s')) :
    SysSafe img r b n (o.interp s p ret c) := by
  cases o with
  | avx => exact hk _ _ hs
  | mem a => exact loadAvx hs hk

theorem avxRegOrMemLow [Kraken.Labels] [AddressSize] {s : MachineData} {w : AvxWidth}
    {o : AvxRegOrMem w} {k : Width} {p : Std.Rco Int64} {ret : k.type → MachineData → Effects}
    (hs : RomInv r b n s) (hk : ∀ v s', RomInv r b n s' → SysSafe img r b n (ret v s')) :
    SysSafe img r b n (o.interpLow k s p ret) := by
  cases o with
  | avx => exact hk _ _ hs
  | mem a => exact load hs hk

theorem repeatString [AddressSize] {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ s k, RomInv r b n s → (∀ s', RomInv r b n s' → SysSafe img r b n (k s')) →
      SysSafe img r b n (step s k)) :
    ∀ (c : Nat) (s : MachineData) (k : MachineData → Effects), RomInv r b n s →
      (∀ s', RomInv r b n s' → SysSafe img r b n (k s')) →
      SysSafe img r b n (MachineData.repeatString step c s k)
  | 0, s, k, hs, hk => hk s hs
  | c + 1, s, k, hs, hk => by
    unfold MachineData.repeatString
    exact hstep s _ hs fun s' hs' => repeatString hstep c _ k hs' hk

theorem foldl_stepString_romInv [AddressSize] :
    ∀ (l : List Reg64) (s : MachineData),
      RomInv r b n s → RomInv r b n (l.foldl (fun s r => s.stepString r 0) s)
  | [], _, h => h
  | x :: xs, s, h => by rw [List.foldl]; exact foldl_stepString_romInv xs _ h

theorem repString [AddressSize] {step : MachineData → (MachineData → Effects) → Effects}
    {rs : List Reg64} {s : MachineData} {k : MachineData → Effects}
    (hstep : ∀ s k, RomInv r b n s → (∀ s', RomInv r b n s' → SysSafe img r b n (k s')) →
      SysSafe img r b n (step s k))
    (hs : RomInv r b n s) (hk : ∀ s', RomInv r b n s' → SysSafe img r b n (k s')) :
    SysSafe img r b n (MachineData.repString step rs s k) := by
  unfold MachineData.repString
  dsimp only
  split
  · refine undefined fun c => hk _ ?_
    split
    · exact foldl_stepString_romInv _ _ hs
    · exact hs
  · exact repeatString hstep _ s k hs hk

end SysSafe

set_option hygiene false in
macro "sys_safe" : tactic => `(tactic| repeat' (first
  | (intro _)
  | (dsimp only)
  | assumption
  | exact SysSafe.done ‹_›
  | (apply hn; assumption) | (apply hj; assumption)
  | apply SysSafe.load | apply SysSafe.loadAvx | apply SysSafe.store | apply SysSafe.storeAvx
  | apply SysSafe.set | apply SysSafe.setAvx | apply SysSafe.setAvxLegacy
  | apply SysSafe.regOrMem | apply SysSafe.operand | apply SysSafe.relRegOrMem
  | apply SysSafe.avxRegOrMem | apply SysSafe.avxRegOrMemLow | apply SysSafe.repString
  | apply SysSafe.undefined | apply SysSafe.ite
  | exact SysSafe.divide_error | exact SysSafe.unimplemented _ | exact SysSafe.gp_unaligned _ _
  | exact SysSafe.unaligned_sp _ | apply SysSafe.syscall hb
  | split
  | solve_by_elim))

set_option maxHeartbeats 4000000 in
theorem SysSafe.operation [Kraken.Labels] [AddressSize] {img : Image} {r : DataMem}
    {b : BitVec 64} {n : Nat} (hb : InRom r b n) {w : Width} (op : Operation w)
    (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (hs : RomInv r b n s)
    (hn : ∀ s', RomInv r b n s' → SysSafe img r b n (next s'))
    (hj : ∀ a s', RomInv r b n s' → SysSafe img r b n (jmp a s')) :
    SysSafe img r b n (op.interp p s next jmp) := by
  cases op <;> simp only [Operation.interp] <;> sys_safe
  done

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem SysSafe.avxOperation [Kraken.Labels] [AddressSize] {img : Image} {r : DataMem}
    {b : BitVec 64} {n : Nat} (hb : InRom r b n) {w : AvxWidth} (op : AvxOperation w)
    (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects) (hs : RomInv r b n s)
    (hn : ∀ s', RomInv r b n s' → SysSafe img r b n (next s')) :
    SysSafe img r b n (op.interp p s next) := by
  cases op <;> simp only [AvxOperation.interp] <;> sys_safe
  done

theorem SysSafe.instr [Kraken.Labels] {img : Image} {r : DataMem} {b : BitVec 64} {n : Nat}
    (hb : InRom r b n) (i : Instr) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) (hs : RomInv r b n s)
    (hn : ∀ s', RomInv r b n s' → SysSafe img r b n (next s'))
    (hj : ∀ a s', RomInv r b n s' → SysSafe img r b n (jmp a s')) :
    SysSafe img r b n (i.interp s p next jmp) := by
  unfold Instr.interp
  refine SysSafe.exec ?_
  cases i with
  | regular a _ op => exact @SysSafe.operation _ ⟨a⟩ _ _ _ _ hb _ op p s next jmp hs hn hj
  | avx a _ op => exact @SysSafe.avxOperation _ ⟨a⟩ _ _ _ _ hb _ op p s next hs hn

theorem SysSafe.directive [Kraken.Labels] {img : Image} {r : DataMem} {b : BitVec 64} {n : Nat}
    (hb : InRom r b n) (d : Directive) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) (hs : RomInv r b n s)
    (hn : ∀ s', RomInv r b n s' → SysSafe img r b n (next s'))
    (hj : ∀ a s', RomInv r b n s' → SysSafe img r b n (jmp a s')) :
    SysSafe img r b n (d.interp s p next jmp) := by
  cases d with
  | label => exact hn s hs
  | instr i => exact SysSafe.instr hb i s p next jmp hs hn hj
  | byteArray bs =>
    simp only [Directive.interp]
    split
    · exact hn s hs
    · exact SysSafe.unimplemented _
  | word k _ =>
    cases k with
    | zero => exact hn s hs
    | succ => exact SysSafe.unimplemented _

theorem SysSafe.directives [Kraken.Labels] {img : Image} {r : DataMem} {b : BitVec 64} {n : Nat}
    (hb : InRom r b n) :
    ∀ (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64)
      (ret : Int64 → MachineData → Effects), RomInv r b n s →
      (∀ a s', RomInv r b n s' → SysSafe img r b n (ret a s')) →
      SysSafe img r b n (Directives.interp ds s pc ret)
  | [], s, pc, _, hs, hr => hr pc s hs
  | c :: ds, s, pc, ret, hs, hr => by
    unfold Directives.interp
    exact SysSafe.directive hb _ s _ _ _ hs
      (fun s' hs' => SysSafe.directives hb ds s' _ ret hs' hr) hr

/-! ## Executions keep the invariant -/

/-- **A process step keeps `RomInv`.** -/
theorem proc_step_romInv {img : Image} {r : DataMem} {b : BitVec 64} {n : Nat}
    (hb : InRom r b n) {σ : Proc} {Q : Proc → Prop} (h : Proc.step img σ Q)
    (hs : RomInv r b n σ.m.data) :
    Proc.step img σ (fun σ' => Q σ' ∧ RomInv r b n σ'.m.data) := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  unfold Executable.step at h2 ⊢
  exact @SysSafe.directives img.exe.labels img r b n hb _ σ.m.data σ.m.pc _ hs
    (fun a s' hs' => SysSafe.done (st := ⟨s', a⟩) hs') |>.sys Q σ.os h2

/-- **Process executions keep `RomInv`**, when read-only memory holds the table: whatever an
execution reaches, it reaches with the same read-only memory and with data memory still holding
none of the table's bytes. -/
theorem eventually_romInv {img : Image} {r : DataMem} {b : BitVec 64} {n : Nat}
    (hb : InRom r b n) {P : Proc → Prop} {σ : Proc} (h : Eventually (Proc.step img) P σ)
    (hs : RomInv r b n σ.m.data) :
    Eventually (Proc.step img) (fun σ' => P σ' ∧ RomInv r b n σ'.m.data) σ := by
  induction h with
  | done σ hp => exact .done _ ⟨hp, hs⟩
  | step σ mid ht _ ih =>
    exact .step _ _ (proc_step_romInv hb ht hs) fun σ' ⟨hm, hr⟩ => ih σ' hm hr

/-- **Any process contract keeps `RomInv`**: from a state with read-only memory `r` (holding the
`n` bytes at `b`) and data memory without them, the callee returns in such a state. -/
theorem ProcSpec.romInv {img : Image} {entry ra : Int64} {Pre : OS → MachineData → Prop}
    {Post : OS → MachineData → OS → MachineData → Prop} (h : ProcSpec img entry ra Pre Post)
    {r : DataMem} {b : BitVec 64} {n : Nat} (hb : InRom r b n) :
    ProcSpec img entry ra (fun os t => Pre os t ∧ RomInv r b n t)
      (fun os t os' s => Post os t os' s ∧ RomInv r b n s) := by
  rintro os t ⟨hpre, hinv⟩
  exact eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩)
    (eventually_romInv hb (h os t hpre) hinv)

/-! ## Tables in the sparse image's read-only memory -/

theorem mem_of_loadInt {m : DataMem} {a : BitVec 64} {k : Nat} {v : Int}
    (h : Mem.loadInt m a k = some v) : ∀ i < k, a + BitVec.ofNat 64 i ∈ m :=
  mem_of_loadBytes_isSome (by unfold Mem.loadInt at h; cases e : Mem.loadBytes m a k <;> simp_all)

/-- A table of `n` cells of `k` bytes in read-only memory holds its `k * n` bytes. -/
theorem RomCells.inRom {k : Nat} {a : BitVec 64} {vs : Nat → Int} {n : Nat} {rom : DataMem}
    (h : RomCells k a vs n rom) : InRom rom a (k * n) := by
  intro i hi
  have hq : i / k < n := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hi
    · exact (Nat.div_lt_iff_lt_mul hk).2 (by rw [Nat.mul_comm]; exact hi)
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have := mem_of_loadInt (h _ hq) (i % k) (Nat.mod_lt _ hk)
  rwa [cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- nautil.c's `bit[]` is in the sparse image's read-only memory. -/
theorem sparse_nautilBit_inRom : InRom sparseImage.romMem nautilBit 512 :=
  RomCells.inRom sparse_nautilBit

/-! ## The allocators keep the invariant -/

open Fn in
/-- `malloc`, keeping `RomInv`. -/
theorem sparse_malloc_romInv (b : BitVec 64) (n : Nat) (hb : InRom sparseImage.romMem b n)
    (sz : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseMalloc ra
      (fun _ t => (SysV.Call 16 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = sz ∧ sz ≤ 2 ^ 40) ∧
        RomInv sparseImage.romMem b n t)
      (fun os t os' s => (os' = os ∧ MallocPost sz R ra t s) ∧
        RomInv sparseImage.romMem b n s) :=
  ProcSpec.romInv (sparse_malloc_spec sz R ra) hb

open Fn in
/-- `calloc`, keeping `RomInv`. -/
theorem sparse_calloc_romInv (b : BitVec 64) (n : Nat) (hb : InRom sparseImage.romMem b n)
    (cnt size : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseCalloc ra
      (fun _ t => (SysV.Call 24 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = cnt ∧
        t.regs.rsi.toNat = size ∧ cnt * size ≤ 2 ^ 40) ∧ RomInv sparseImage.romMem b n t)
      (fun os t os' s => (os' = os ∧ ∃ p : Nat, s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧
        p % 16 = 0 ∧ 0 < p ∧ p + cnt * size ≤ 2 ^ 47 ∧
        SysV.Ret 24 (Heap ⋆ (Zeros (cnt * size) (BitVec.ofNat 64 p) ⋆ R)) ra t s) ∧
        RomInv sparseImage.romMem b n s) :=
  ProcSpec.romInv (sparse_calloc_spec cnt size R ra) hb

open Fn in
/-- `nauty_zalloc`, keeping `RomInv`. -/
theorem sparse_nauty_zalloc_romInv (b : BitVec 64) (n : Nat) (hb : InRom sparseImage.romMem b n)
    (sz : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseNautyZalloc ra
      (fun _ t => (SysV.Call 24 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = sz ∧ sz ≤ 2 ^ 40) ∧
        RomInv sparseImage.romMem b n t)
      (fun os t os' s => (os' = os ∧ ∃ p : Nat, s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧
        p % 16 = 0 ∧ 0 < p ∧ p + sz ≤ 2 ^ 47 ∧
        SysV.Ret 24 (Heap ⋆ (Zeros sz (BitVec.ofNat 64 p) ⋆ R)) ra t s) ∧
        RomInv sparseImage.romMem b n s) :=
  ProcSpec.romInv (sparse_nauty_zalloc_spec sz R ra) hb

open Fn in
/-- `nauty_zalloc(k * c)` as `c` zero cells of `k` bytes, keeping `RomInv`. -/
theorem sparse_nauty_zalloc_cells_romInv (b : BitVec 64) (n : Nat)
    (hb : InRom sparseImage.romMem b n) (k c : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage sparseNautyZalloc ra
      (fun _ t => (SysV.Call 24 (Heap ⋆ R) ra t ∧ t.regs.rdi.toNat = k * c ∧ k * c ≤ 2 ^ 40) ∧
        RomInv sparseImage.romMem b n t)
      (fun os t os' s => (os' = os ∧ ∃ p : Nat, s.regs.rax.toBitVec = BitVec.ofNat 64 p ∧
        p % 16 = 0 ∧ 0 < p ∧ p + k * c ≤ 2 ^ 47 ∧
        SysV.Ret 24 (Heap ⋆ (CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ R)) ra t s) ∧
        RomInv sparseImage.romMem b n s) :=
  ProcSpec.romInv (sparse_nauty_zalloc_cells k c R ra) hb

end Track4.Sp
