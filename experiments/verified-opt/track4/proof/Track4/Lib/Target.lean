import Track4.Lib.NautyStateSpec
import Track4.Lib.Memset
import Track4.Fn.Calloc
import Track4.Fn.Free
import NautyVerified.Spec.Bestcell
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Contracts of `targetcell` and `maketargetcell`

The dense-image contracts of naugraph.c's `targetcell` (chunk 52, `0x4091b0`, with `bestcell`
inlined) and nautil.c's `maketargetcell` (chunk 33, `0x406020`), and the interface between the
parts of `targetcell`'s proof.

* `targetcellContract`: `NautyStateSpec.lean`'s template `targetcellSpec` with `Heap := Track4.Heap`
  and three corrections: the reservation is fixed at `200` bytes (the function's 168-byte frame,
  a return address and `nauty_zalloc`'s 24 bytes; a caller with more stack puts the rest in `R`);
  the precondition asks that data memory not shadow naugraph.c's `bit[]` (`Absent naugraphBit
  512`, as every reader of a `.rodata` table does); the `digraph` register is not constrained (gcc
  never reads it). The postcondition's memory is the precondition's: `Junk` is absorbed into the
  heap (`Heap.absorb`).
* `maketargetcellContract`: `maketargetcell(g, lab, ptn, level, tcell, tcellsize, cellpos,
  tc_level, digraph, hint, targetcell, m, n)` with `targetcell = targetcellA`: `tcell` holds the
  target cell, `*tcellsize` its size and `*cellpos` its position (HexGraphIso's
  `maketargetcell`). The partition must have a nontrivial cell (nauty calls it only when
  `numcells < n`): otherwise gcc reads `ptn[n]`.
* The frame of `targetcell` (entry `rsp` `r`): the six pushes (`Saved`: `rbx` at `r - 48` … `r15`
  at `r - 8`), the 120 bytes of locals from `r - 168` (`Locals`, a byte list: gcc stores 1-, 4-
  and 8-byte values into them), and below, 32 bytes for a callee's return address and
  `nauty_zalloc`'s reservation.
* `CoreAt`: the state at `L4092ec` (index 93), after the three `DYNALLOC`s, where `bestcell`'s
  loops start; `CoreDone`: the return from there.
-/

namespace Track4.NautyState

open Std Std.ExtHashMap
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Kraken.Stack (Owned)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet)
open Track4.Dense

/-! ## naugraph.c's `bit[]` -/

/-- naugraph.c's `bit[]` table, in `.rodata`. -/
abbrev naugraphBit : BitVec 64 := 0x40dba0#64

/-! ## `targetcell` -/

/-- `targetcell`'s arguments in memory (entry `rsp` `r`): the three stack `int`s and the data. -/
def TArgs {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆ (ArgInt (r + 24) n ⋆
    (GraphAt g M gw rows ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NaugraphAt dnSz dn ⋆
      (Heap ⋆ R))))))

/-- The size facts of `targetcell`'s precondition. -/
structure TBounds (n M level tcLevel : Nat) (hint : Int) : Prop where
  n0 : 0 < n
  nlt : n < 1073741824
  nM : n ≤ 64 * M
  M0 : 0 < M
  Mlt : M < 33554432
  levlt : level < 2147483648
  hintlt : hint < n
  hintge : -2147483648 ≤ hint
  tclt : tcLevel < 2147483648

/-- `targetcell(g, lab, ptn, level, tc_level, digraph, hint, m, n)` in the dense image (the
corrected `targetcellSpec`) at the entry `entry`: returns HexGraphIso's
`targetcell ⟨rows⟩ labv ptnv level tcLevel hint` and changes nothing but naugraph.c's work arrays
and the heap. -/
def targetcellContractAt (entry : Int64) {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec denseImage entry ra
    (fun _ t =>
      SysV.Call 200 (TArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M dnSz dn R)
        ra t ∧
      t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = lab ∧ t.regs.rdx.toBitVec = ptn ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tcLevel ∧
      t.rom = denseImage.romMem ∧ Absent naugraphBit 512 t.dmem ∧
      TBounds n M level tcLevel hint)
    (fun os t os' s => os' = os ∧
      SysV.Ret 200 (TArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M dnSz dn R)
        ra t s ∧
      s.regs.rax.toBitVec.setWidth 32 =
        BitVec.ofNat 32 (Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint))

/-- `targetcellContractAt` at gcc's `targetcell` (`denseTargetcell`). -/
abbrev targetcellContract {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  targetcellContractAt denseTargetcell rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra

/-! ### `targetcell`'s frame -/

/-- The saved registers: `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15` from `r - 48`. -/
def Saved (r : BitVec 64) (vs : Nat → Int) : Mem 64 → Prop := CellsAt 8 (r - 48) vs 6

/-- The saved registers hold `t`'s. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 0 = t.regs.rbx.toBitVec.toInt ∧ vs 1 = t.regs.rbp.toBitVec.toInt ∧
  vs 2 = t.regs.r12.toBitVec.toInt ∧ vs 3 = t.regs.r13.toBitVec.toInt ∧
  vs 4 = t.regs.r14.toBitVec.toInt ∧ vs 5 = t.regs.r15.toBitVec.toInt

/-- The 120 bytes of locals from `r - 168`. -/
def Locals (r : BitVec 64) (bs : List UInt8) : Mem 64 → Prop := Eq (bs.At (r - 168))

/-- The `k` bytes of `bs` from offset `o`. -/
def window (bs : List UInt8) (o k : Nat) : List UInt8 := (bs.drop o).take k

/-- The whole stack below the return address at a point of `targetcell`'s body: 32 bytes for a
callee, the locals, the saved registers and the return address; then the arguments. -/
def TFrame (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (A : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 32 (r - 200) ⋆ (Locals r bs ⋆ (Saved r vs ⋆ (RetCell ra r ⋆ A)))

/-- naugraph.c's statics `b` and its three work arrays, as `NaugraphAt` opens them. -/
def NgOpen (b : NaugraphF → Int) : Mem 64 → Prop :=
  naugraphR.At b ⋆ (DynBlock 4 (b .bucketSz) (b .bucket) ⋆
    (DynBlock 4 (b .workpermSz) (b .workperm) ⋆ DynBlock 8 (b .worksetSz) (b .workset)))

/-- `TArgs` with naugraph.c's statics open (`b`) and the heap and frame as `F`. -/
def CArgs {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (b : NaugraphF → Int) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆ (ArgInt (r + 24) n ⋆
    (GraphAt g M gw rows ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NgOpen b ⋆ F)))))

/-- At `L4092ec` (index 93 of `chunk052`): the three work arrays are large enough
(`workperm` `n` ints, `workset` `M` words, `bucket` `n + 2` ints), the locals hold the
sign-extended `m` at offset 8, and the registers hold `g` (`rbp`), `lab` (`r9`), `ptn` (`r14`),
`level` (`r15d`) and `n` (`ebx`). -/
structure CoreAt {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (b : NaugraphF → Int) (F : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 168
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent naugraphBit 512 s.dmem
  bsLen : bs.length = 120
  saved : SavedOk t vs
  mloc : window bs 8 8 = Int.toBytes 8 (M : Int)
  mem : s.dmem =⋆ TFrame t.regs.rsp.toBitVec bs vs ra
    (CArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M b F)
  capP : (n : Int) ≤ b .workpermSz
  capS : (M : Int) ≤ b .worksetSz
  capB : (n : Int) + 2 ≤ b .bucketSz
  rbp : s.regs.rbp.toBitVec = g
  r9 : s.regs.r9.toBitVec = lab
  r14 : s.regs.r14.toBitVec = ptn
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n

/-- Returned from `bestcell`'s part: HexGraphIso's `bestcell` in `eax`, the statics `b` as they
were (the arrays' contents changed). -/
def CoreDone {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (b : NaugraphF → Int) (F : Mem 64 → Prop) (st : MachineState) :
    Prop :=
  st.pc = ra ∧ st.data.rom = t.rom ∧
  SysV.Ret 200 (CArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M b F) ra t
    st.data ∧
  st.data.regs.rax.toBitVec.setWidth 32 =
    BitVec.ofNat 32 (Hex.GraphIso.Nauty.bestcell ⟨rows⟩ labv ptnv level)

/-! ## `maketargetcell` -/

/-- `maketargetcell`'s entry in the dense image (chunk 33, `0x406020`). -/
noncomputable def denseMaketargetcell : Int64 := denseProg.toExecutable.addrOf 5447

/-- `maketargetcell`'s arguments in memory (entry `rsp` `r`): the seven stack arguments
(`cellpos`, `tc_level`, `digraph`, `hint`, the `targetcell` pointer, `m`, `n`), the two result
cells holding `sz` and `pos`, the target-cell words `tw` and `targetcell`'s data. -/
def MArgs {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (dg hint : Int)
    (tcell : BitVec 64) (tw : Nat → BitVec 64) (psz ppos : BitVec 64) (sz pos : Int) (M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell 8 (r + 8) (ptr ppos) ⋆ (ArgInt (r + 16) tcLevel ⋆ (ArgInt (r + 24) dg ⋆
    (ArgInt (r + 32) hint ⋆ (cell 8 (r + 40) targetcellA ⋆ (ArgInt (r + 48) M ⋆
    (ArgInt (r + 56) n ⋆ (CellsAt 8 tcell (words tw) M ⋆ (cell 4 psz sz ⋆ (cell 4 ppos pos ⋆
    (GraphAt g M gw rows ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NaugraphAt dnSz dn ⋆
      (Heap ⋆ R)))))))))))))

/-- `maketargetcell(g, lab, ptn, level, tcell, tcellsize, cellpos, tc_level, digraph, hint,
targetcell, m, n)` with `targetcell` naugraph.c's: `(i, W, k) = maketargetcell ⟨rows⟩ labv ptnv
level tcLevel hint`; `tcell` ends as words representing `W`, `*tcellsize = k`, `*cellpos = i`.
The partition has a nontrivial cell. -/
def maketargetcellContract {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (dg hint : Int) (tcell : BitVec 64) (tw : Nat → BitVec 64) (psz ppos : BitVec 64)
    (sz pos : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec denseImage denseMaketargetcell ra
    (fun _ t =>
      SysV.Call 312 (MArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level tcLevel dg hint
        tcell tw psz ppos sz pos M dnSz dn R) ra t ∧
      t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = lab ∧ t.regs.rdx.toBitVec = ptn ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.r8.toBitVec = tcell ∧ t.regs.r9.toBitVec = psz ∧
      t.rom = denseImage.romMem ∧ Absent naugraphBit 512 t.dmem ∧
      Absent nautilBit 512 t.dmem ∧
      TBounds n M level tcLevel hint ∧ tcell.toNat + 8 * M < 2 ^ 64 ∧
      ∃ x < n, level < ptnv[x]!)
    (fun os t os' s => os' = os ∧
      let r := Hex.GraphIso.Nauty.maketargetcell ⟨rows⟩ labv ptnv level tcLevel hint
      ∃ tw' : Nat → BitVec 64, SetRep tw' M r.2.1 ∧
        SysV.Ret 312 (MArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level tcLevel dg hint
          tcell tw' psz ppos r.2.2 r.1 M dnSz dn R) ra t s)

end Track4.NautyState

/-! # `targetcell`'s frame: shared lemmas -/

namespace Track4.Targetcell

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense Track4.NautyState Track4.Fn

/-! ## The frame -/

theorem reserve200 (r : BitVec 64) :
    Reserve 200 r = Owned 32 (r - 200) ⋆ (Owned 120 (r - 168) ⋆ Owned 48 (r - 48)) := by
  rw [Reserve, show (200 : Nat) = 32 + (120 + 48) from rfl, Owned.split 32 (120 + 48) _ (by omega),
    Owned.split 120 48 _ (by omega)]
  congr 2
  · congr 1; bv_omega
  · congr 2 <;> bv_omega

/-- The caller's view at the entry, as the frame with unknown contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {A : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 200 r ⋆ A)) :
    ∃ bs vs, bs.length = 120 ∧ m =⋆ TFrame r bs vs ra A := by
  rw [reserve200] at h
  have h' : m =⋆ Owned 48 (r - 48) ⋆ (Owned 120 (r - 168) ⋆ (Owned 32 (r - 200) ⋆
      (RetCell ra r ⋆ A))) := by ecancel
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h'
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 48) 6 m1 (by omega) h1
  obtain ⟨bs, hbl, hbs⟩ := Owned.elim h2
  refine ⟨bs, vs, hbl, ?_⟩
  have h3 : m =⋆ CellsAt 8 (r - 48) vs 6 ⋆ (Eq (bs.At (r - 168)) ⋆ (Owned 32 (r - 200) ⋆
      (RetCell ra r ⋆ A))) := ⟨m1, m2, hu, hd, hvs, hbs⟩
  simp only [TFrame, Locals, Saved]
  rw [show (Owned 32 (r - 200) ⋆ (Eq (bs.At (r - 168)) ⋆ (CellsAt 8 (r - 48) vs 6 ⋆
    (RetCell ra r ⋆ A)))) = (CellsAt 8 (r - 48) vs 6 ⋆ (Eq (bs.At (r - 168)) ⋆ (Owned 32 (r - 200) ⋆
      (RetCell ra r ⋆ A)))) by ac_rfl]
  exact h3

/-- Back to the caller's view after the `ret`. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (hbl : bs.length = 120) (h : m =⋆ TFrame r bs vs ra A) :
    m =⋆ Owned 8 r ⋆ (Reserve 200 r ⋆ A) := by
  rw [reserve200]
  unfold TFrame Locals Saved at h
  have h' := sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => (⟨bs, hbl, h⟩ : Owned 120 _ _))
    (fun _ h => sep_mono (fun m' h => CellsAt.owned 8 _ vs 6 m' (by omega) h)
      (fun _ h => sep_mono (fun _ h => (⟨_, Int.toBytes_length _ _, h⟩ : Owned 8 r _))
        (fun _ h => h) h) h) h) h
  have h'' : m =⋆ Owned 32 (r - 200) ⋆ (Owned 120 (r - 168) ⋆ (Owned 48 (r - 48) ⋆
      (Owned 8 r ⋆ A))) := h'
  rw [show (Owned 8 r ⋆ ((Owned 32 (r - 200) ⋆ (Owned 120 (r - 168) ⋆ Owned 48 (r - 48))) ⋆ A)) =
    (Owned 32 (r - 200) ⋆ (Owned 120 (r - 168) ⋆ (Owned 48 (r - 48) ⋆ (Owned 8 r ⋆ A)))) by
    ac_rfl]
  exact h''


theorem sep_at_eq' {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- A part of the arguments to the front, the frame behind. -/
theorem TFrame.pull {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A X B : Mem 64 → Prop} (h : A = X ⋆ B) :
    TFrame r bs vs ra A = X ⋆ TFrame r bs vs ra B := by
  subst h; unfold TFrame; ac_rfl

theorem saved_load {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFrame r bs vs ra A) {i : Nat} (hi : i < 6) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 48) i)) ⋆ F := by
  unfold TFrame Saved at h
  rw [show (Owned 32 (r - 200) ⋆ (Locals r bs ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (RetCell ra r ⋆ A)))) =
    (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 32 (r - 200) ⋆ (Locals r bs ⋆ (RetCell ra r ⋆ A)))) by
    ac_rfl] at h
  exact CellsAt.load h hi

theorem saved_store {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFrame r bs vs ra A) {i : Nat} (hi : i < 6) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 48) i) (v : Int) :
    m.storeInt a 8 v =⋆ TFrame r bs (upd vs i v) ra A := by
  subst ha
  unfold TFrame Saved at h ⊢
  have e : ∀ ws : Nat → Int, (Owned 32 (r - 200) ⋆ (Locals r bs ⋆ (CellsAt 8 (r - 48) ws 6 ⋆
      (RetCell ra r ⋆ A)))) =
      (CellsAt 8 (r - 48) ws 6 ⋆ (Owned 32 (r - 200) ⋆ (Locals r bs ⋆ (RetCell ra r ⋆ A)))) :=
    fun _ => by ac_rfl
  rw [e] at h ⊢
  exact CellsAt.store h hi v

/-- The window `[o, o + k)` of the locals, for a load. -/
theorem locals_load {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFrame r bs vs ra A) (hbl : bs.length = 120) {o k : Nat}
    (hok : o + k ≤ 120) :
    ∃ F, m =⋆ Eq ((window bs o k).At (r - 168 + BitVec.ofNat 64 o)) ⋆ F := by
  unfold TFrame Locals at h
  rw [sep_comm_l, eqAt_window bs (r - 168) o k (by omega) (by omega), sep_assoc] at h
  exact ⟨_, h⟩

/-- `bs` with the bytes `xs` at offset `o`. -/
def setW (bs : List UInt8) (o : Nat) (xs : List UInt8) : List UInt8 :=
  bs.take o ++ (xs ++ bs.drop (o + xs.length))

theorem setW_length {bs : List UInt8} {o : Nat} {xs : List UInt8} (h : o + xs.length ≤ bs.length) :
    (setW bs o xs).length = bs.length := by
  simp [setW]; omega

theorem window_setW_self {bs : List UInt8} {o : Nat} {xs : List UInt8}
    (h : o + xs.length ≤ bs.length) : window (setW bs o xs) o xs.length = xs := by
  simp [window, setW, show (bs.take o).length = o by simp; omega]

theorem window_setW_ne {bs : List UInt8} {o : Nat} {xs : List UInt8} {o' k : Nat}
    (h : o + xs.length ≤ bs.length) (hd : o' + k ≤ o ∨ o + xs.length ≤ o') :
    window (setW bs o xs) o' k = window bs o' k := by
  unfold window setW
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    rw [List.getElem?_append]
    have ht : (bs.take o).length = o := by simp; omega
    rw [ht]
    by_cases h1 : o' + i < o
    · simp [h1, List.getElem?_take]
    · rw [ite_eq_right h1, List.getElem?_append]
      rcases hd with hd | hd
      · omega
      · rw [ite_eq_right (by omega), List.getElem?_drop]
        congr 1; omega
  · simp [hi]

/-- A `k`-byte store into the locals at offset `o`. -/
theorem locals_store {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFrame r bs vs ra A) (hbl : bs.length = 120) {o k : Nat}
    (hok : o + k ≤ 120) {a : BitVec 64} (ha : a = r - 168 + BitVec.ofNat 64 o) (v : Int) :
    m.storeInt a k v =⋆ TFrame r (setW bs o (Int.toBytes k v)) vs ra A := by
  subst ha
  unfold TFrame Locals at h ⊢
  rw [sep_comm_l, eqAt_window bs (r - 168) o k (by omega) (by omega), sep_assoc] at h
  have hs := Mem.storeInt_sep _ k _ _ m ⟨h, by simp; omega⟩ v
  rw [sep_comm_l]
  have hl : (Int.toBytes k v).length = k := Int.toBytes_length _ _
  have e : setW bs o (Int.toBytes k v) = bs.take o ++ (Int.toBytes k v ++ bs.drop (o + k)) := by
    rw [setW, hl]
  rw [e, eqAt_append _ _ _ (by simp; omega), eqAt_append _ _ _ (by simp; omega),
    show (bs.take o).length = o by simp; omega, hl, ofNat_add_add]
  rw [show (Eq ((bs.take o).At (r - 168)) ⋆ (Eq ((Int.toBytes k v).At (r - 168 + BitVec.ofNat 64 o)) ⋆
    Eq ((bs.drop (o + k)).At (r - 168 + BitVec.ofNat 64 (o + k))))) =
    (Eq ((Int.toBytes k v).At (r - 168 + BitVec.ofNat 64 o)) ⋆ (Eq ((bs.take o).At (r - 168)) ⋆
    Eq ((bs.drop (o + k)).At (r - 168 + BitVec.ofNat 64 (o + k))))) by ac_rfl]
  rw [sep_assoc]
  exact hs



/-! ## Returning -/

section
attribute [local instance] chunk052_layout

theorem ofInt_toInt_bytes' (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 0)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 1)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 2)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 3)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 4)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 5)))) = t.regs.r15 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  rw [h0, h1, h2, h3, h4, h5]
  exact ⟨ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _,
    ofInt_toInt_bytes' _, ofInt_toInt_bytes' _⟩

theorem ret_load {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} (h : m =⋆ TFrame r bs vs ra A) : ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold TFrame at h
  rw [show (Owned 32 (r - 200) ⋆ (Locals r bs ⋆ (Saved r vs ⋆ (RetCell ra r ⋆ A)))) =
    (RetCell ra r ⋆ (Owned 32 (r - 200) ⋆ (Locals r bs ⋆ (Saved r vs ⋆ A)))) by ac_rfl] at h
  exact ⟨_, h⟩

set_option maxHeartbeats 4000000 in
/-- `add $0x78, %rsp`, the six `pop`s and `ret` from index `k` (`L409214`, 36, or the copy
in the core), with `eax` holding `v`. -/
theorem exit_spec (k : Nat) (hk : k = 37 ∨ k = 306) (t : MachineData) (ra : Int64) (A : Mem 64 → Prop)
    (bs : List UInt8) (vs : Nat → Int) (hbl : bs.length = 120) (hsl : SavedOk t vs)
    (s : MachineData) (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 168) (hdf : s.df = false)
    (hmem : s.dmem =⋆ TFrame t.regs.rsp.toBitVec bs vs ra A) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = ra ∧ st.data.rom = s.rom ∧
      SysV.Ret 200 A ra t st.data ∧ st.data.regs.rax = s.regs.rax)
      ⟨s, chunk052.toExecutable.addrOf k⟩ := by
  obtain ⟨F0, h0⟩ := saved_load hmem (i := 0) (by omega)
  obtain ⟨F1, h1⟩ := saved_load hmem (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := saved_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := saved_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := saved_load hmem (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := saved_load hmem (i := 5) (by omega)
  obtain ⟨Fr, hr⟩ := ret_load hmem
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := slots_regs hsl
  rcases hk with rfl | rfl <;>
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' h0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h4 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h5 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hr (by
      simp (config := { zetaDelta := true }) only [hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, rfl, ⟨?_, hdf, ⟨e0, e1, e2, e3, e4, e5⟩, ret_mem hbl hmem⟩, rfl⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp, ofNat_toNat_shr0']; bv_omega

end

end Track4.Targetcell
