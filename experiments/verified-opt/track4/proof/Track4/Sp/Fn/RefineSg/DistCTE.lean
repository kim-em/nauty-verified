import Track4.Sp.Fn.RefineSg.DistCTD

/-!
# `TailSeg`, part E: a later fragment's start (1411-1443)

`ptn[k] = level`, `MASH(k)`, `++*numcells`, `ACTIVE[nactive++] = l = k + 1`,
`ADDELEMENT(active, l)`, `w = HITS[lab[l]]`; to the run loop (1452) or, when `l = last - 1`,
to the singleton store (1507).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- `addl $1` to a 4-byte cell: the bytes of `x + 1`. -/
theorem dt_inc_bytes (x : Int) :
    Int.toBytes 4 ((BitVec.ofInt 32 x + 1#32).toInt) = Int.toBytes 4 (x + 1) := by
  rw [← Int.toBytes_emod 4 ((BitVec.ofInt 32 x + 1#32).toInt), ← Int.toBytes_emod 4 (x + 1)]
  congr 1
  have e : BitVec.ofInt 32 x + 1#32 = BitVec.ofInt 32 (x + 1) := by
    rw [BitVec.ofInt_add]; rfl
  rw [e, BitVec.toInt_ofInt]
  simp only [Int.take]
  exact Int.bmod_emod

theorem dt_body_nc {P : RP} {V : BV} {v w : Int} (h : Int.toBytes 4 v = Int.toBytes 4 w) :
    Body P { V with nc := v } = Body P { V with nc := w } := by
  rw [body_focus _ _ 6 (by decide), body_focus _ _ 6 (by decide)]
  show (cell 4 P.pnc v ⋆ _) = (cell 4 P.pnc w ⋆ _)
  rw [cell, cell, h]
  simp only [rest_nc]

/-- The body values after 1411-1422. -/
abbrev bvP1 (V : BV) (k lv : Nat) (x : Int) : BV :=
  { V with ptn := upd V.ptn k (lv : Int), fr := setF V.fr .s08 x, nc := V.nc + 1 }

/-- The body values after `ADDELEMENT(active, v)`. -/
abbrev bvIns (V : BV) (v : Nat) : BV :=
  { V with aw := fun w => if w = v / 64 then V.aw (v / 64) ||| bitAt (v % 64) else V.aw w }

/-- The state at 1423: `ptn[k]` closed, counted, hashed. -/
abbrev dtP1 {n : Nat} (level : Nat) (s : RefineSt n) (k : Nat) : RefineSt n :=
  { s with ptn := s.ptn.set! k level, numcells := s.numcells + 1 }.hash k

/-- **At 1423** (`ptn[k] = level`, `MASH(k)`, `++numcells` done): `rdi = k`, `r11d = rsi =`
the queue's size. -/
structure G1423 (t : MachineData) (P : RP) (first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) : Prop where
  dq : DQ t P (dtP1 P.level s k) V m
  fr : FRegs P first last bp bs V m
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 k
  rsi : m.regs.rsi.toBitVec = BitVec.ofNat 64 s.queue.size
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 k
  r11 : m.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 s.queue.size

theorem FRegs.mv {P : RP} {first last : Nat} {bp : Option Nat} {bs : Nat} {V V' : BV}
    {m m' : MachineData} (h : FRegs P first last bp bs V m)
    (h28 : V'.fr .s28 = V.fr .s28) (h38 : V'.fr .s38 = V.fr .s38) (h10 : V'.fr .s10 = V.fr .s10)
    (hbp : m'.regs.rbp = m.regs.rbp) (h13 : m'.regs.r13 = m.regs.r13)
    (h14 : m'.regs.r14 = m.regs.r14) : FRegs P first last bp bs V' m' :=
  ⟨by rw [hbp]; exact h.rbp, by rw [h28]; exact h.s28, by rw [h38]; exact h.s38,
    by rw [h10]; exact h.s10, by rw [h13]; exact h.r13, by rw [h14]; exact h.r14⟩

/-- `DQ` after `ptn[k] = level`, `MASH(k)` into slot `0x08`, `++numcells`. -/
theorem DQ.pre1 {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DQ t P s V m) {k : Nat} (hk : k < P.n) (hps : s.ptn.size = P.n)
    (hlv : P.level < 2147483648) (x : Int)
    (hx : BitVec.ofInt 64 x = BitVec.ofNat 64 (mash s.longcode k)) (m' : MachineData)
    (hmem : m'.dmem =⋆ Body P (bvP1 V k P.level x))
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DQ t P (dtP1 P.level s k) (bvP1 V k P.level x) m' := by
  have k8 : ∀ g, g ≠ RSF.s08 → setF V.fr .s08 x g = V.fr g := fun g hg => setF_ne _ _ hg
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, pk_frOk h.at_.fr .s08 x (by decide), hmem⟩,
    ⟨h.rep.lab, fun y hy => ?_, ?_, h.rep.act, h.rep.starts, h.rep.queue, ?_,
      ⟨h.rep.marks.st1, h.rep.marks.st2, h.rep.marks.mk1, h.rep.marks.mk2, h.rep.marks.hits⟩,
      fun y hy => ?_⟩,
    h.hits, ?_, ?_, by rw [h12]; exact h.lab, by rw [h15]; exact h.act, by rw [h8]; exact h.level,
    by rw [hcx]; exact h.hitsp, ?_, ?_⟩
  · show upd V.ptn k (P.level : Int) y = ((s.ptn.set! k P.level)[y]! : Int)
    by_cases e : y = k
    · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ (by omega)]
    · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.rep.ptn y hy
  · show V.nc + 1 = ((s.numcells + 1 : Nat) : Int)
    rw [h.rep.nc]; push_cast; rfl
  · simp only [setF, ↓reduceIte, pk_ofInt32_nat]
  · show (s.ptn.set! k P.level)[y]! < _
    by_cases e : y = k
    · subst e; rw [Array.getElem!_set!_self _ _ _ (by omega)]; exact hlv
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.rep.ptnSmall y hy
  · show BitVec.ofInt 64 (setF V.fr .s08 x .s08) = _; rw [setF_self]; exact hx
  · exact Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide)
  · show BitVec.ofInt 64 (setF V.fr .s08 x .s18) = _; rw [k8 _ (by decide)]; exact h.s18
  · show BitVec.ofInt 64 (setF V.fr .s08 x .s30) = _; rw [k8 _ (by decide)]; exact h.s30

/-- The state at 1434: `l = k + 1` in `active`, slot `0x24` = the queue's size + 1. -/
abbrev dtP2 {n : Nat} (level : Nat) (s : RefineSt n) (k : Nat) : RefineSt n :=
  { dtP1 level s k with active := (dtP1 level s k).active.insert (k + 1) }

/-- **At 1434**: `eax = l`, `rbx = ACTIVE`, `rsi =` the queue's size, `rdi = k`. -/
structure H1434 (t : MachineData) (P : RP) (first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) : Prop where
  dq : DQ t P (dtP2 P.level s k) V m
  fr : FRegs P first last bp bs V m
  s24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 (s.queue.size + 1)
  rax : m.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1)
  rbx : m.regs.rbx.toBitVec = P.p2
  rsi : m.regs.rsi.toBitVec = BitVec.ofNat 64 s.queue.size
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 k
  r11 : m.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 s.queue.size

/-- `ADDELEMENT(active, v)` keeps `DQ`. -/
theorem DQ.ins {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DQ t P s V m) {v : Nat} (hv : v < P.n) (m' : MachineData)
    (hmem : m'.dmem =⋆ Body P (bvIns V v))
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DQ t P { s with active := s.active.insert v } (bvIns V v) m' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, h.at_.fr, hmem⟩,
    ⟨h.rep.lab, h.rep.ptn, h.rep.nc, dt_aw_insert h.rep.act hv, h.rep.starts, h.rep.queue,
      h.rep.nactive, ⟨h.rep.marks.st1, h.rep.marks.st2, h.rep.marks.mk1, h.rep.marks.mk2,
        h.rep.marks.hits⟩, h.rep.ptnSmall⟩,
    h.hits, h.code, h.lc, by rw [h12]; exact h.lab, by rw [h15]; exact h.act,
    by rw [h8]; exact h.level, by rw [hcx]; exact h.hitsp, h.s18, h.s30⟩

/-- `ACTIVE[|queue|] = v` (the insert into `active` already done) and slot `0x24` = the new
size: `DM` of the push. -/
theorem DQ.push {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData} {v : Nat}
    (h : DQ t P { s with active := s.active.insert v } V m)
    (h24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 (s.queue.size + 1)) (m' : MachineData)
    (hmem : m'.dmem =⋆ Body P { V with w2 := upd V.w2 s.queue.size (v : Int) })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DM t P (s.push v) { V with w2 := upd V.w2 s.queue.size (v : Int) } m' := by
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, h.at_.fr, hmem⟩,
    ⟨h.rep.lab, h.rep.ptn, h.rep.nc, h.rep.act, h.rep.starts, ?_, ?_,
      ⟨h.rep.marks.st1, h.rep.marks.st2, h.rep.marks.mk1, h.rep.marks.mk2,
        h.rep.marks.hits⟩, h.rep.ptnSmall⟩,
    h.hits, h.code, h.lc, by rw [h12]; exact h.lab, by rw [h15]; exact h.act,
    by rw [h8]; exact h.level, by rw [hcx]; exact h.hitsp, h.s18, h.s30⟩
  · intro i hi
    replace hi : i < s.queue.size + 1 := by simpa [RefineSt.push] using hi
    show upd V.w2 s.queue.size (v : Int) i = ((s.queue.push v)[i]! : Int)
    rw [push_get! _ _ _ hi, upd]
    by_cases e : i = s.queue.size
    · subst e; simp
    · rw [if_neg e, if_pos (by omega)]
      exact h.rep.queue i (by show i < s.queue.size; omega)
  · show BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 (s.queue.push v).size
    rw [h24, Array.size_push]

end Track4.Sp.Fn.RefineSg
