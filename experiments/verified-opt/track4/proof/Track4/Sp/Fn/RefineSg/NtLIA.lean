import Track4.Sp.Fn.RefineSg.NtLR1
import Track4.Sp.Fn.RefineSg.DistCTR

/-!
# `refine_sg`'s cell loop, `NtInsSeg`: model, program points, `Rep` lemmas

The install (614-672, 736-747, 982-997) of the first two fragments `[first, v2)`, `[v2, v3)`:
`niH` = the insertion's state hashed with `w1`, `v2`; `niA`/`niB` = the cell starts after the
first and the second fragment (the two `if`s of `install2`); `niL k` = the second fragment's
starts loop (982-997) after positions `[v2, k)`. `ni_fin1`/`ni_fin2`: `finish` when the cell is
one or two fragments.

Points: `IS` (627-640: `NlM` + `IRg`), `IS4` (633-640: `rcx = 4 v2`), `NiIL` (the loop head 992),
`ID` (655-747: after `numcells`/`ptn`; `rax = &ACTIVE[nactive]`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (install2 tail startsLit startsLit_eq finish_split)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## Model -/

/-- The insertion's state hashed with `w1` and `v2`. -/
abbrev niH {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt) : RefineSt n :=
  ((mstate b first st.2.2.2.2).hash st.1).hash st.2.1

/-- The starts after the first fragment (`v2 = first + 1`: a singleton). -/
abbrev niA {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt) : Array Nat :=
  if st.2.1 == first + 1 then (niH b first st).cellstart.set! (niH b first st).lab[first]! n
  else (niH b first st).cellstart

/-- The second fragment's starts loop after `[v2, k)`. -/
abbrev niL {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt) (k : Nat) : Array Nat :=
  (List.range' st.2.1 (k - st.2.1)).foldl (fun a q => a.set! (niH b first st).lab[q]! st.2.1)
    (niA b first st)

/-- The starts after the second fragment. -/
abbrev niB {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt) : Array Nat :=
  if st.2.2.2.1 == st.2.1 + 1 then (niA b first st).set! (niH b first st).lab[st.2.1]! n
  else startsLit (niH b first st).lab (niA b first st) st.2.1 st.2.2.2.1

theorem ni_ins_eq {n : Nat} (level : Nat) (b : RefineSt n) (first : Nat) (st : MinSt) :
    nlIns level b first st = { niH b first st with cellstart := niB b first st, numcells := (niH b first st).numcells + 1, cellend := ((niH b first st).cellend.set! first (st.2.1 - 1)).set! st.2.1 (st.2.2.2.1 - 1), ptn := (niH b first st).ptn.set! (st.2.1 - 1) level } := rfl

theorem niL_succ {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt) {k : Nat}
    (hk : st.2.1 ≤ k) :
    niL b first st (k + 1) = (niL b first st k).set! (niH b first st).lab[k]! st.2.1 := by
  simp only [niL]
  rw [show k + 1 - st.2.1 = (k - st.2.1) + 1 by omega, List.range'_concat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, show st.2.1 + 1 * (k - st.2.1) = k by omega]

theorem niL_self {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt) :
    niL b first st st.2.1 = niA b first st := by simp [niL]

theorem niL_end {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt) :
    niL b first st st.2.2.2.1 = startsLit (niH b first st).lab (niA b first st) st.2.1 st.2.2.2.1 := by
  rw [startsLit_eq]

/-- One fragment. -/
theorem ni_fin1 {n : Nat} (level first last : Nat) (b : RefineSt n) (st : MinSt)
    (h : last = st.2.1) :
    Hex.GraphIso.Nauty.Sparse.CountSort.finish level first last false
      (mstate b first st.2.2.2.2) st.1 st.2.1 st.2.2.1 st.2.2.2.1 = niH b first st := by
  rw [finish_split]; simp [h]

/-- Two fragments. -/
theorem ni_fin2 {n : Nat} (level first last : Nat) (b : RefineSt n) (st : MinSt)
    (h1 : last ≠ st.2.1) (h2 : last = st.2.2.2.1) :
    Hex.GraphIso.Nauty.Sparse.CountSort.finish level first last false
      (mstate b first st.2.2.2.2) st.1 st.2.1 st.2.2.1 st.2.2.2.1 =
      if st.2.1 - first ≤ st.2.2.2.1 - st.2.1 ∧ (nlIns level b first st).active.mem first = false
      then (nlIns level b first st).push first else (nlIns level b first st).push st.2.1 := by
  rw [finish_split, if_neg (by simpa using h1)]
  unfold tail
  rw [if_pos (by simp [h2])]
  by_cases c1 : st.2.1 - first ≤ st.2.2.2.1 - st.2.1 <;>
    by_cases c2 : (nlIns level b first st).active.mem first = false <;>
    simp_all <;> rfl

/-! ## Bits -/

theorem ni_and_bitAt {x : BitVec 64} {j : Nat} (hj : j < 64) :
    (x &&& bitAt j == BitVec.zero 64) = !x.getMsbD j := by
  by_cases h : x.getMsbD j = true
  · have : x &&& bitAt j ≠ 0#64 := fun h0 => by
      have := congrArg (·.getMsbD j) h0
      simp only [BitVec.getMsbD_and, NautyVerified.Spec.getMsbD_bitAt hj hj, h,
        decide_true, Bool.and_self, BitVec.getMsbD_zero] at this
      exact absurd this (by decide)
    simp only [h, Bool.not_true, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    exact this
  · have h' : x.getMsbD j = false := by simpa using h
    have : x &&& bitAt j = 0#64 := by
      apply BitVec.eq_of_getMsbD_eq
      intro i hi
      simp only [BitVec.getMsbD_and, NautyVerified.Spec.getMsbD_bitAt hj hi, BitVec.getMsbD_zero]
      by_cases hij : i = j
      · subst hij; simp [h']
      · simp [hij]
    rw [this, h']; rfl

theorem ni_aw_insert {M n : Nat} {aw : Nat → BitVec 64} {A : VSet n} (h : SetRep aw M A) {v : Nat}
    (hv : v < n) :
    SetRep (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) M (A.insert v) := by
  have e : (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) =
      (fun w => if w = v / 64 then aw w ||| bitAt (v % 64) else aw w) :=
    funext fun w => by by_cases hw : w = v / 64 <;> simp [hw]
  rw [e]; exact NautyVerified.Spec.setRep_insert h hv

theorem ni_mem_bit {M n : Nat} {aw : Nat → BitVec 64} {A : VSet n} (h : SetRep aw M A) {v : Nat}
    (hv : v < n) : A.mem v = (aw (v / 64)).getMsbD (v % 64) :=
  (h.2 v (by have := h.1; omega)).symm

theorem ni_and63 (x : Nat) (r : BitVec 32) (hr : r = BitVec.ofNat 32 x) :
    BitVec.setWidth 64 (r &&& 63#32) = BitVec.ofNat 64 (x % 64) := by
  subst hr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## `numcells` -/

theorem ni_inc_bytes (x : Int) :
    Int.toBytes 4 ((BitVec.ofInt 32 x + 1#32).toInt) = Int.toBytes 4 (x + 1) := by
  rw [← Int.toBytes_emod 4 ((BitVec.ofInt 32 x + 1#32).toInt), ← Int.toBytes_emod 4 (x + 1)]
  congr 1
  have e : BitVec.ofInt 32 x + 1#32 = BitVec.ofInt 32 (x + 1) := by
    rw [BitVec.ofInt_add]; rfl
  rw [e, BitVec.toInt_ofInt]
  simp only [Int.take]
  exact Int.bmod_emod

theorem ni_body_nc {P : RP} {V : BV} {v w : Int} (h : Int.toBytes 4 v = Int.toBytes 4 w) :
    Body P { V with nc := v } = Body P { V with nc := w } := by
  rw [body_focus _ _ 6 (by decide), body_focus _ _ 6 (by decide)]
  show (cell 4 P.pnc v ⋆ _) = (cell 4 P.pnc w ⋆ _)
  rw [cell, cell, h]
  simp only [rest_nc]

/-! ## `Rep` -/

theorem ni_rep_cs {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) {x : Nat} (hx : x < P.n)
    (hsz : s.cellstart.size = P.n) (v : Nat) :
    Rep P { V with w1 := upd V.w1 x (v : Int) } { s with cellstart := s.cellstart.set! x v } := by
  refine ⟨h.lab, h.ptn, h.nc, h.act, fun y hy => ?_, h.queue, h.nactive, h.marks.setw1 _,
    h.ptnSmall⟩
  show upd V.w1 x (v : Int) y = ((s.cellstart.set! x v)[y]! : Int)
  by_cases e : y = x
  · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ (by omega)]
  · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.starts y hy

theorem ni_rep_ins {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) {k : Nat} (hk : k < P.n)
    (hsz : s.ptn.size = P.n) (hlv : P.level < 2147483648) (ce : Array Nat) :
    Rep P { V with ptn := upd V.ptn k (P.level : Int), nc := ((s.numcells + 1 : Nat) : Int) }
      { s with ptn := s.ptn.set! k P.level, numcells := s.numcells + 1, cellend := ce } := by
  have hlev := h.ptnSmall
  refine ⟨h.lab, fun y hy => ?_, rfl, h.act, h.starts, h.queue, h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, fun y hy => ?_⟩
  · show upd V.ptn k (P.level : Int) y = ((s.ptn.set! k P.level)[y]! : Int)
    by_cases e : y = k
    · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ (by omega)]
    · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.ptn y hy
  · show (s.ptn.set! k P.level)[y]! < 2147483648
    by_cases e : y = k
    · subst e; rw [Array.getElem!_set!_self _ _ _ (by omega)]
      exact hlv
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact hlev y hy

theorem ni_rep_push {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) {x : Nat} (hx : x < P.n)
    (y : Int) (hy : BitVec.ofInt 32 y = BitVec.ofNat 32 (s.queue.size + 1)) :
    Rep P { V with fr := setF V.fr .s24 y, w2 := upd V.w2 s.queue.size (x : Int), aw := fun w => if w = x / 64 then V.aw (x / 64) ||| bitAt (x % 64) else V.aw w } (s.push x) := by
  refine ⟨h.lab, h.ptn, h.nc, ni_aw_insert h.act hx, h.starts, fun i hi => ?_, ?_,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩
  · replace hi : i < s.queue.size + 1 := by simpa [RefineSt.push] using hi
    show upd V.w2 s.queue.size (x : Int) i = ((s.queue.push x)[i]! : Int)
    rw [push_get! _ _ _ hi, upd]
    by_cases e : i = s.queue.size
    · subst e; simp
    · rw [if_neg e, if_pos (by omega)]; exact h.queue i (by omega)
  · show BitVec.ofInt 32 (setF V.fr RSF.s24 y RSF.s24) = BitVec.ofNat 32 (s.queue.push x).size
    rw [setF_self, hy, Array.size_push]

theorem ni_rep_hash {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) (v : Nat) :
    Rep P V (s.hash v) :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive, h.marks, h.ptnSmall⟩

/-- `NlM` rebuilt after stores. -/
theorem NlM.re {t : MachineData} {P : RP} {T : Array Nat} {b : RefineSt P.n} {V : BV}
    {m : MachineData} (h : NlM t P T b V m) {b' : RefineSt P.n} {V' : BV} {m' : MachineData}
    (hmem : m'.dmem =⋆ Body P V') (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) (hfr : FrOk t P V'.fr) (hrep : Rep P V' b')
    (hw3 : V'.w3 = V.w3) (hw4 : V'.w4 = V.w4) (hhits : b'.hits = b.hits)
    (hcode : BitVec.ofInt 64 (V'.fr .s08) = BitVec.ofNat 64 b'.longcode)
    (hlc : b'.longcode < 2 ^ 31) (h74 : V'.fr .s74 = V.fr .s74) (h18 : V'.fr .s18 = V.fr .s18)
    (h30 : V'.fr .s30 = V.fr .s30) (h40 : V'.fr .s40 = V.fr .s40) : NlM t P T b' V' m' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, hfr, hmem⟩,
    hrep, by rw [hw3, hhits]; exact h.hits, hcode, hlc, by rw [hw4]; exact h.cells,
    by rw [h74]; exact h.s74, by rw [h18]; exact h.s18, by rw [h30]; exact h.s30,
    by rw [h40]; exact h.s40, by rw [h15]; exact h.lab, by rw [hbx]; exact h.hitsp,
    by rw [h12]; exact h.level⟩

/-! ## Program points -/

/-- The registers and slots from 627 to 640. -/
structure IRg (P : RP) (i first v2 v3 last : Nat) (V : BV) (m : MachineData) : Prop where
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 first
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 (first + 1)
  r11 : m.regs.r11.toBitVec = P.p1
  r10 : m.regs.r10.toBitVec = P.pl + BitVec.ofNat 64 (4 * first)
  r8 : m.regs.r8.toBitVec = BitVec.ofNat 64 v2
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v3
  rsi : m.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 last
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - 1)

/-- **627-640**: the model `s` (`niH` with some starts). -/
structure IS (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) : Prop where
  cm : NlM t P T s V m
  rg : IRg P i first v2 v3 last V m

/-- **633-640** (after 634): `rcx = 4 v2`. -/
structure IS4 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) : Prop where
  cm : NlM t P T s V m
  rg : IRg P i first v2 v3 last V m
  rcx : m.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * v2)

/-- **The starts loop's head `L40b998` (992)** at `k`: `rax = &lab[k]`, `rdi = &lab[v3]`. -/
structure NiIL (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first last : Nat) (st : MinSt) (k : Nat) (V : BV) (m : MachineData) : Prop where
  is : IS4 t P T i { niH b first st with cellstart := niL b first st k } first st.2.1 st.2.2.2.1
    last V m
  rax : m.regs.rax.toBitVec = P.pl + BitVec.ofNat 64 (4 * k)
  rdi : m.regs.rdi.toBitVec = P.pl + BitVec.ofNat 64 (4 * st.2.2.2.1)

/-- **655-747**: the two fragments installed (`s`), the cell is the two (`v3 = last`):
`rax = &ACTIVE[nactive]`, `r8d = nactive + 1`, `r9d = v2 - first`, `edi = first`. -/
structure ID (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 : Nat) (V : BV) (m : MachineData) : Prop where
  cm : NlM t P T s V m
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  r11 : m.regs.r11.toBitVec = P.p1
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  r9 : m.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first)
  rax : m.regs.rax.toBitVec = P.p2 + BitVec.ofNat 64 (4 * s.queue.size)
  rdi : m.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  r8 : m.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.queue.size + 1)

theorem IRg.mv {P : RP} {i first v2 v3 last : Nat} {V : BV} {m m' : MachineData}
    (h : IRg P i first v2 v3 last V m) (h11 : m'.regs.r11 = m.regs.r11)
    (h10 : m'.regs.r10 = m.regs.r10) (h8 : m'.regs.r8 = m.regs.r8)
    (h14 : m'.regs.r14 = m.regs.r14) (hbp : m'.regs.rbp = m.regs.rbp)
    (hsi : m'.regs.rsi = m.regs.rsi) (h13 : m'.regs.r13 = m.regs.r13) :
    IRg P i first v2 v3 last V m' :=
  ⟨h.s10, h.s70, h.s28, by rw [h11]; exact h.r11, by rw [h10]; exact h.r10, by rw [h8]; exact h.r8,
    by rw [h14]; exact h.r14, by rw [hbp]; exact h.rbp, by rw [hsi]; exact h.rsi,
    by rw [h13]; exact h.r13⟩

theorem IRg.setw1 {P : RP} {i first v2 v3 last : Nat} {V : BV} {m : MachineData}
    (h : IRg P i first v2 v3 last V m) (x : Nat → Int) :
    IRg P i first v2 v3 last { V with w1 := x } m :=
  ⟨h.s10, h.s70, h.s28, h.r11, h.r10, h.r8, h.r14, h.rbp, h.rsi, h.r13⟩

theorem IS.recs {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {s : RefineSt P.n}
    {first v2 v3 last : Nat} {V : BV} {m : MachineData} (h : IS t P T i s first v2 v3 last V m)
    (cs : Array Nat) (hcs : cs = s.cellstart) :
    IS t P T i { s with cellstart := cs } first v2 v3 last V m := by
  subst hcs; exact h

/-- A `CELLSTART` store keeps `NlM`, the model's starts `set!`. -/
theorem NlM.w1st {t : MachineData} {P : RP} {T : Array Nat} {s : RefineSt P.n} {V : BV}
    {m : MachineData} (h : NlM t P T s V m) (hsz : s.cellstart.size = P.n) (hc1 : P.n ≤ P.c1)
    {x : Nat} (hx : x < P.n) (v : Nat) (m' : MachineData)
    (hmem : m'.dmem = m.dmem.storeInt (cellAddr 4 P.p1 x) 4 (v : Int)) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) :
    NlM t P T { s with cellstart := s.cellstart.set! x v } { V with w1 := upd V.w1 x (v : Int) } m' := by
  have hm := h.at_.mem
  have hx1 : x < P.c1 := by omega
  obtain ⟨hm', hab'⟩ := bw1_st hm h.at_.mach.rom.2 hx1 hmem.symm rfl
  exact h.re hm' hab' hrom hrsp hdf h12 h15 hbx h.at_.fr (ni_rep_cs h.rep hx hsz v) rfl rfl rfl
    h.code h.lc rfl rfl rfl rfl

end Track4.Sp.Fn.RefineSg
