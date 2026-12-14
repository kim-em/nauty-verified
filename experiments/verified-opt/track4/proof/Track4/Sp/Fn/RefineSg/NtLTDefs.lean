import Track4.Sp.Fn.RefineSg.NtLDefs
import Track4.Sp.Fn.RefineSg.PickC

/-!
# `NtTailSeg`'s program points (998-1139, 1154-1164, 1267-1273)

* `LtTK` at `sortindirect`'s entry (from 1013, returning to `ret`): the body but the return
  address slot as `SB`; `LtTR` (1014) back from it, `lab` sorted.
* the fragment loop `L40ba70` (1045): `TC` (what holds in the whole loop) with `FH`; the run loop
  `L40baf8` (1083, `RH`), the run's end `L40bb04` (1088, `RE`), the fragment's end `L40bb2f`
  (1100, `FE`), the loop's exit (1104, `FX`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash cleanup IsCell)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitCounts)
open NautyVerified.Proofs.Sparse.Refine.Count (install2 tail big fragStep runStep fragLit replace)
open NautyVerified.Spec.SortC (iterF)

/-- The body but the return-address slot `r - 192`. -/
def SB (P : RP) (V : BV) : Mem 64 → Prop := Owned 720 (P.r - 912#64) ⋆ rest P V 0

theorem sb_body_eq (P : RP) (V : BV) : Body P V = Owned 8 (P.r - 192#64) ⋆ SB P V := by
  rw [body_focus P V 0 (by decide)]
  have e0 : (items P V)[0]'(by simp [items]) = Owned 728 (P.r - 912#64) := rfl
  rw [e0, show (728 : Nat) = 720 + 8 from rfl, Owned.split 720 8 _ (by omega),
    show P.r - 912#64 + BitVec.ofNat 64 720 = P.r - 192#64 by bv_omega]
  unfold SB; ac_rfl

theorem lt_sub32 {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem lt_lea4 (a : BitVec 64) {x : Nat} (hx : x < 2 ^ 31) :
    a + BitVec.ofInt 64 ((BitVec.signExtend 64 (BitVec.ofNat 32 x)).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = a + BitVec.ofNat 64 (4 * x) := by
  rw [pk_sext hx, toInt_ofNat64 (by omega), show (Int64.toInt 0) = 0 from rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    show ((x : Int) * ((4 : Nat) : Int)) = ((4 * x : Nat) : Int) by rw [Int.natCast_mul, Int.mul_comm],
    BitVec.ofInt_natCast]

/-- Evaluate `setF` chains at literal fields. -/
macro "lt_fs" : tactic => `(tactic| simp only [setF, reduceCtorEq, ↓reduceIte, if_true, if_false])

theorem lt_rep {P : RP} {V V' : BV} {st : RefineSt P.n} (h : Rep P V st)
    (e : V' = { V with fr := V'.fr }) (h24 : V'.fr .s24 = V.fr .s24) : Rep P V' st := by
  rw [e]
  exact ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, by show BitVec.ofInt 32 (V'.fr .s24) = _; rw [h24]; exact h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

theorem lt_frOk {t : MachineData} {P : RP} {fr fr' : RSF → Int} (h : FrOk t P fr)
    (e : ∀ g ∈ [RSF.rbx, .rbp, .r12, .r13, .r14, .r15, .s50, .s58, .s60, .s68], fr' g = fr g) :
    FrOk t P fr' :=
  ⟨⟨by rw [e _ (by decide)]; exact h.saved.rbx, by rw [e _ (by decide)]; exact h.saved.rbp,
    by rw [e _ (by decide)]; exact h.saved.r12, by rw [e _ (by decide)]; exact h.saved.r13,
    by rw [e _ (by decide)]; exact h.saved.r14, by rw [e _ (by decide)]; exact h.saved.r15⟩,
    by rw [e _ (by decide)]; exact h.v, by rw [e _ (by decide)]; exact h.d,
    by rw [e _ (by decide)]; exact h.nc, by rw [e _ (by decide)]; exact h.e⟩

/-- The sorted `lab` of the tail. -/
abbrev ltL {n : Nat} (σ : RefineSt n) (v3 last : Nat) : Array Nat :=
  Hex.GraphIso.Nauty.Sparse.Sort.indirect σ.lab σ.hits v3 (last - v3)

/-- The state after `sortindirect` (before `v2` is queued). -/
abbrev ltS {n : Nat} (σ : RefineSt n) (v3 last : Nat) : RefineSt n :=
  { σ.hash v3 with lab := ltL σ v3 last }

/-- **At `sortindirect`'s entry** (called from 1013, back to `ret`). -/
structure LtTK (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (σ : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (ret : Int64) (m : MachineData) : Prop where
  rsp : m.regs.rsp.toBitVec = P.r - 192#64
  df : m.df = false
  fr : FrOk t P V.fr
  mem : m.dmem =⋆ RetCell ret (P.r - 192#64) ⋆ SB P V
  rep : Rep P V σ
  hits : ∀ v < P.n, V.w3 v = (σ.hits[v]! : Int)
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 (mash σ.longcode v3)
  cells : ∀ j < T.size, V.w4 j = (T[j]! : Int)
  s74 : V.fr .s74 = (T.size : Int)
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.p4
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.pp
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 first
  s78 : BitVec.ofInt 64 (V.fr .s78) = P.p1
  s48 : BitVec.ofInt 32 (V.fr .s48) = BitVec.ofNat 32 (σ.queue.size + 1)
  s38 : BitVec.ofInt 32 (V.fr .s38) = BitVec.ofNat 32 (v2 - first)
  s28 : BitVec.ofInt 64 (V.fr .s28) = P.p2 + BitVec.ofNat 64 (4 * σ.queue.size)
  lab : m.regs.r15.toBitVec = P.pl
  hitsp : m.regs.rbx.toBitVec = P.p3
  level : m.regs.r12.toBitVec = BitVec.ofNat 64 P.level
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v3
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - 1)
  rdi : m.regs.rdi.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3)
  rsi : m.regs.rsi.toBitVec = P.p3
  rdx : m.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - v3)

/-- **Back from `sortindirect` (1014)**: `lab` sorted (`ltS`). -/
structure LtTR (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (σ : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) : Prop where
  at_ : At t P V m
  rep : Rep P V (ltS σ v3 last)
  hits : ∀ v < P.n, V.w3 v = (σ.hits[v]! : Int)
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 (mash σ.longcode v3)
  cells : ∀ j < T.size, V.w4 j = (T[j]! : Int)
  s74 : V.fr .s74 = (T.size : Int)
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.p4
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.pp
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 first
  s78 : BitVec.ofInt 64 (V.fr .s78) = P.p1
  s48 : BitVec.ofInt 32 (V.fr .s48) = BitVec.ofNat 32 (σ.queue.size + 1)
  s38 : BitVec.ofInt 32 (V.fr .s38) = BitVec.ofNat 32 (v2 - first)
  s28 : BitVec.ofInt 64 (V.fr .s28) = P.p2 + BitVec.ofNat 64 (4 * σ.queue.size)
  lab : m.regs.r15.toBitVec = P.pl
  hitsp : m.regs.rbx.toBitVec = P.p3
  level : m.regs.r12.toBitVec = BitVec.ofNat 64 P.level
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v3
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - 1)

/-- `Rep` but slot `0x24`. -/
structure RepQ (P : RP) (V : BV) (t : RefineSt P.n) : Prop where
  lab : ∀ i < P.n, V.lab i = (t.lab[i]! : Int)
  ptn : ∀ i < P.n, V.ptn i = (t.ptn[i]! : Int)
  nc : V.nc = (t.numcells : Int)
  act : NautyVerified.Spec.SetRep V.aw P.M t.active
  starts : ∀ v < P.n, V.w1 v = (t.cellstart[v]! : Int)
  queue : ∀ i < t.queue.size, V.w2 i = (t.queue[i]! : Int)
  marks : MarksOk P V
  ptnSmall : ∀ i < P.n, t.ptn[i]! < 2147483648

theorem Rep.q {P : RP} {V : BV} {t : RefineSt P.n} (h : Rep P V t) : RepQ P V t :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.marks, h.ptnSmall⟩

theorem RepQ.rep {P : RP} {V : BV} {t : RefineSt P.n} (h : RepQ P V t)
    (h24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 t.queue.size) : Rep P V t :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h24, h.marks, h.ptnSmall⟩

/-- A frame-only change keeps `RepQ`. -/
theorem RepQ.fr {P : RP} {V V' : BV} {t : RefineSt P.n} (h : RepQ P V t)
    (e : V' = { V with fr := V'.fr }) : RepQ P V' t := by
  rw [e]
  exact ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

/-- The C's `bigpos` (`-1` for none). -/
def ltBp : Option Nat → Int
  | none => -1
  | some p => p

/-- What holds from 1021 to the join: the machine holds `s` (but slot `0x24`). -/
structure TC (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (V : BV) (m : MachineData) : Prop where
  at_ : At t P V m
  rq : RepQ P V s
  hits : ∀ v < P.n, V.w3 v = (s.hits[v]! : Int)
  cells : ∀ j < T.size, V.w4 j = (T[j]! : Int)
  s74 : V.fr .s74 = (T.size : Int)
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.p4
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.pp
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 first
  lab : m.regs.r15.toBitVec = P.pl
  hitsp : m.regs.rbx.toBitVec = P.p3
  r11 : m.regs.r11.toBitVec = P.p1
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - 1)

/-- **At 1033 / 1154**: `v2` queued (`s = ltS2 …`), `eax = v3 - v2` (slot `0x28`),
`ebp = v3 - 1`; slot `0x24` still `σ.queue.size` (`qs`). -/
structure TB (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (qs v2 v3 : Nat) (V : BV) (m : MachineData) : Prop where
  tc : TC t P T i first last s V m
  s24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 qs
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 s.longcode
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 (v3 - v2)
  r9 : m.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first)
  r8 : m.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (qs + 1)
  rax : m.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 - v2)
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 - 1)
  level : m.regs.r12.toBitVec = BitVec.ofNat 64 P.level

/-- **At `L40ba50` (1037)**: the loop's first state `(s, bp, bs, v3 - 1)`, `r14d = bp`. -/
structure TJ (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) : Prop where
  tc : TC t P T i first last s V m
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 s.longcode
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 bs
  r8 : m.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 s.queue.size
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 k
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofInt 32 (ltBp bp)
  level : m.regs.r12.toBitVec = BitVec.ofNat 64 P.level

/-- **The fragment loop's head `L40ba70` (1045)** at `(s, bp, bs, k)`: `rdi = |queue|`,
`r8 = longcode`, `ebp = k`, slots `0x48 = bp`, `0x28 = bs`, `0x38 = level`; `r12 = active`,
`r10 = numcells`. -/
structure FH (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) : Prop where
  tc : TC t P T i first last s V m
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 s.queue.size
  r8 : m.regs.r8.toBitVec = BitVec.ofNat 64 s.longcode
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 k
  s48 : BitVec.ofInt 32 (V.fr .s48) = BitVec.ofInt 32 (ltBp bp)
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 bs
  s38 : BitVec.ofInt 32 (V.fr .s38) = BitVec.ofNat 32 P.level
  r12 : m.regs.r12.toBitVec = P.pact
  r10 : m.regs.r10.toBitVec = P.pnc

/-- What holds inside one fragment (`l = k + 1` its start, queued at `|queue| - 1`; `w3` its key):
`ecx = l`, `r9 = &lab[l]`, `esi = w3` (in the run), `rdi = r14d = |queue| - 1`, `r8 = longcode`,
slot `0x24 = |queue|`. -/
structure TI (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs l : Nat) (V : BV) (m : MachineData) : Prop where
  tc : TC t P T i first last s V m
  s24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 s.queue.size
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 (s.queue.size - 1)
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.queue.size - 1)
  r8 : m.regs.r8.toBitVec = BitVec.ofNat 64 s.longcode
  rcx : m.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 l
  r9 : m.regs.r9.toBitVec = P.pl + BitVec.ofNat 64 (4 * l)
  s48 : BitVec.ofInt 32 (V.fr .s48) = BitVec.ofInt 32 (ltBp bp)
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 bs
  s38 : BitVec.ofInt 32 (V.fr .s38) = BitVec.ofNat 32 P.level
  r12 : m.regs.r12.toBitVec = P.pact
  r10 : m.regs.r10.toBitVec = P.pnc

/-- **The run loop's head `L40baf8` (1083)** at `k`: `rax = k`, `esi = w3`. -/
structure RH (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs l w3 k : Nat) (V : BV) (m : MachineData) : Prop where
  ti : TI t P T i first last s bp bs l V m
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 k
  rsi : m.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 w3

/-- **The run's end `L40bb04` (1088)** at `k`: `ebp = k`. -/
structure RE (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs l k : Nat) (V : BV) (m : MachineData) : Prop where
  ti : TI t P T i first last s bp bs l V m
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 k

/-- **A one-vertex fragment at `L40bbbf` (1136)**: `rdx = 4 lab[l]`, `ebp = l`. -/
structure R1 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs l : Nat) (V : BV) (m : MachineData) : Prop where
  ti : TI t P T i first last s bp bs l V m
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 l
  rdx : m.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * s.lab[l]!)

/-- **A fragment's end `L40bb2f` (1100)** at `(s, bp, bs, k)`: `rdi = |queue| - 1`, `ebp = k`. -/
structure FE (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) : Prop where
  tc : TC t P T i first last s V m
  s24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 s.queue.size
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 (s.queue.size - 1)
  r8 : m.regs.r8.toBitVec = BitVec.ofNat 64 s.longcode
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 k
  s48 : BitVec.ofInt 32 (V.fr .s48) = BitVec.ofInt 32 (ltBp bp)
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 bs
  s38 : BitVec.ofInt 32 (V.fr .s38) = BitVec.ofNat 32 P.level
  r12 : m.regs.r12.toBitVec = P.pact
  r10 : m.regs.r10.toBitVec = P.pnc

/-- **The loop's exit (1104)** with `(s, bp)`. -/
structure FX (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (V : BV) (m : MachineData) : Prop where
  tc : TC t P T i first last s V m
  s24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 s.queue.size
  r8 : m.regs.r8.toBitVec = BitVec.ofNat 64 s.longcode
  s48 : BitVec.ofInt 32 (V.fr .s48) = BitVec.ofInt 32 (ltBp bp)
  s38 : BitVec.ofInt 32 (V.fr .s38) = BitVec.ofNat 32 P.level

end Track4.Sp.Fn.RefineSg
