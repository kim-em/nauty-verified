import Track4.Sp.Fn.RefineSg.DistCTDefs
import Track4.Sp.Fn.RefineSg.DistCTR

/-!
# `InstSeg` (1292-1366, 1527-1542): model, `DM` lemmas, program points

The install of the first two fragments `[first, v2)`, `[v2, v3)` of the distance split:
`iaH` = the insertion's state hashed with `w2`, `v2`; `iaA`/`iaB` = the cell starts after the
first and the second fragment (the two `if`s of `install2`); `iaL k` = the second fragment's
starts loop (1537-1541) after positions `[v2, k)`. `ia_fin2`: `finish` when the cell is the two
fragments; `ia_qlt`: the queue has room for the tail's push of `v2`.

Points: `DiIP` (1302-1314: `DM` + `DiIR`), `DiIP4` (1315, 1527: `rdi = 4 v2`), `DiIL` (the loop head
1537), `DiI19` (1319).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (install2 tail startsLit startsLit_eq finish_split
  replace big fragStep)
open NautyVerified.Spec (SetRep bitAt)
open NautyVerified.Spec.SortC (iterF)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## Model -/

/-- The insertion's state hashed with `w2` and `v2`. -/
abbrev iaH {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) : RefineSt n :=
  ((mstate s first st.2.2.2.2).hash st.2.2.1).hash st.2.1

/-- The starts after the first fragment (`v2 = first + 1`: a singleton). -/
abbrev iaA {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) : Array Nat :=
  if st.2.1 == first + 1 then (iaH s first st).cellstart.set! (iaH s first st).lab[first]! n
  else (iaH s first st).cellstart

/-- The second fragment's starts loop after `[v2, k)`. -/
abbrev iaL {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) (k : Nat) : Array Nat :=
  (List.range' st.2.1 (k - st.2.1)).foldl (fun a q => a.set! (iaH s first st).lab[q]! st.2.1)
    (iaA s first st)

/-- The starts after the second fragment. -/
abbrev iaB {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) : Array Nat :=
  if st.2.2.2.1 == st.2.1 + 1 then (iaA s first st).set! (iaH s first st).lab[st.2.1]! n
  else startsLit (iaH s first st).lab (iaA s first st) st.2.1 st.2.2.2.1

/-- `iaH` with other starts. -/
abbrev iaS {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) (c : Array Nat) : RefineSt n :=
  { iaH s first st with cellstart := c }

/-- The installed state. -/
abbrev iaI {n : Nat} (level : Nat) (s : RefineSt n) (first : Nat) (st : MinSt) : RefineSt n :=
  install2 level first (iaH s first st) st.2.1 st.2.2.2.1

theorem ia_ins_eq {n : Nat} (level : Nat) (s : RefineSt n) (first : Nat) (st : MinSt) :
    iaI level s first st = { iaH s first st with
      cellstart := iaB s first st
      numcells := (iaH s first st).numcells + 1
      cellend := ((iaH s first st).cellend.set! first (st.2.1 - 1)).set! st.2.1 (st.2.2.2.1 - 1)
      ptn := (iaH s first st).ptn.set! (st.2.1 - 1) level } := rfl

theorem iaL_succ {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) {k : Nat}
    (hk : st.2.1 ≤ k) :
    iaL s first st (k + 1) = (iaL s first st k).set! (iaH s first st).lab[k]! st.2.1 := by
  simp only [iaL]
  rw [show k + 1 - st.2.1 = (k - st.2.1) + 1 by omega, List.range'_concat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, show st.2.1 + 1 * (k - st.2.1) = k by omega]

theorem iaL_self {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) :
    iaL s first st st.2.1 = iaA s first st := by simp [iaL]

theorem iaB_lit {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt)
    (h : st.2.2.2.1 ≠ st.2.1 + 1) : iaB s first st = iaL s first st st.2.2.2.1 := by
  simp only [iaB]
  rw [if_neg (by simpa using h), startsLit_eq]

theorem iaB_one {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt)
    (h : st.2.2.2.1 = st.2.1 + 1) :
    iaB s first st = (iaA s first st).set! (iaH s first st).lab[st.2.1]! n := by
  simp only [iaB]; rw [if_pos (by simpa using h)]

theorem iaA_one {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) (h : st.2.1 = first + 1) :
    iaA s first st = (iaH s first st).cellstart.set! (iaH s first st).lab[first]! n := by
  simp only [iaA]; rw [if_pos (by simpa using h)]

theorem iaA_ne {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) (h : st.2.1 ≠ first + 1) :
    iaA s first st = (iaH s first st).cellstart := by
  simp only [iaA]; rw [if_neg (by simpa using h)]

theorem ia_size_set {a : Array Nat} {i x : Nat} : (a.set! i x).size = a.size := by simp

theorem iaA_size {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) :
    (iaA s first st).size = s.cellstart.size := by
  simp only [iaA]; split <;> simp [mstate, RefineSt.hash]

theorem ia_foldl_size (f : Nat → Nat) (v : Nat) : ∀ (l : List Nat) (b : Array Nat),
    (l.foldl (fun a q => a.set! (f q) v) b).size = b.size
  | [], _ => rfl
  | c :: l, b => by simp only [List.foldl_cons]; rw [ia_foldl_size f v l]; simp

theorem iaL_size {n : Nat} (s : RefineSt n) (first : Nat) (st : MinSt) (k : Nat) :
    (iaL s first st k).size = s.cellstart.size := by
  simp only [iaL]
  rw [ia_foldl_size (fun q => (iaH s first st).lab[q]!) st.2.1, iaA_size]

/-- Two fragments: `finish`. -/
theorem ia_fin2 {n : Nat} (level first last : Nat) (s : RefineSt n) (st : MinSt)
    (h1 : last ≠ st.2.1) (h2 : last = st.2.2.2.1) :
    Hex.GraphIso.Nauty.Sparse.CountSort.finish level first last true
      (mstate s first st.2.2.2.2) st.1 st.2.1 st.2.2.1 st.2.2.2.1 =
      if st.2.1 - first ≤ st.2.2.2.1 - st.2.1 ∧ (iaI level s first st).active.mem first = false
      then (iaI level s first st).push first else (iaI level s first st).push st.2.1 := by
  rw [finish_split, if_neg (by simpa using h1)]
  simp only [if_true]
  unfold tail
  rw [if_pos (by simp [h2])]
  by_cases c1 : st.2.1 - first ≤ st.2.2.2.1 - st.2.1 <;>
    by_cases c2 : (iaI level s first st).active.mem first = false <;>
    simp_all <;> rfl

theorem ia_replace_q {n : Nat} (first : Nat) (s : RefineSt n) (bp : Option Nat) :
    (replace first true s bp).queue.size = s.queue.size := by
  unfold replace
  cases bp with
  | none => rfl
  | some p =>
    by_cases h : s.active.mem first <;> simp [h, Id.run] <;>
      first | rfl | (show (s.queue.setIfInBounds p first).size = _; simp)

theorem ia_dtB1 {n : Nat} (first : Nat) (σ : RefineSt n) (v2 v3 last : Nat) :
    (dtB first σ v2 v3 last).1 = dtS σ v2 v3 last := by
  unfold dtB big; split <;> rfl

/-- The queue before the tail has room (more than two fragments). -/
theorem ia_qlt {n : Nat} (level first last : Nat) (σ : RefineSt n) (v2 v3 : Nat) (h : last ≠ v3)
    (hq : (tail level first last true σ v2 v3).queue.size ≤ n) : σ.queue.size < n := by
  rw [dt_tail_eq level first last σ v2 v3 h, ia_replace_q] at hq
  unfold dtR at hq
  have := dt_frag_qmono level last (last - v3) (dtB first σ v2 v3 last)
  rw [ia_dtB1] at this
  simp only [RefineSt.push, Array.size_push] at this
  omega

/-! ## `DM` lemmas -/

theorem ia_rep_cs {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) {x : Nat} (hx : x < P.n)
    (hsz : s.cellstart.size = P.n) (v : Nat) :
    Rep P { V with w1 := upd V.w1 x (v : Int) } { s with cellstart := s.cellstart.set! x v } := by
  refine ⟨h.lab, h.ptn, h.nc, h.act, fun y hy => ?_, h.queue, h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩
  show upd V.w1 x (v : Int) y = ((s.cellstart.set! x v)[y]! : Int)
  by_cases e : y = x
  · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ (by omega)]
  · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.starts y hy

/-- A `CELLSTART` store keeps `DM`, the model's starts `set!`. -/
theorem DM.di_w1st {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P s V m) (hsz : s.cellstart.size = P.n) (hc1 : P.n ≤ P.c1)
    {x : Nat} (hx : x < P.n) (v : Nat) (m' : MachineData)
    (hmem : m'.dmem = m.dmem.storeInt (cellAddr 4 P.p1 x) 4 (v : Int)) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DM t P { s with cellstart := s.cellstart.set! x v } { V with w1 := upd V.w1 x (v : Int) } m' := by
  have hm := h.at_.mem
  obtain ⟨hm', hab'⟩ := bw1_st hm h.at_.mach.rom.2 (show x < P.c1 by omega) hmem.symm rfl
  exact ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab'⟩⟩, h.at_.fr, hm'⟩,
    ia_rep_cs h.rep hx hsz v, h.hits, h.code, h.lc,
    by rw [h12]; exact h.lab, by rw [h15]; exact h.act, by rw [h8]; exact h.level,
    by rw [hcx]; exact h.hitsp, h.s18, h.s30⟩

/-- The two `MASH`es into slot `0x08` keep `DM` (of the twice-hashed state). -/
theorem DM.di_sethash2 {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P s V m) (a b : Nat) (x : Int)
    (hx : BitVec.ofInt 64 x = BitVec.ofNat 64 (mash (mash s.longcode a) b)) (m' : MachineData)
    (hmem : m'.dmem =⋆ Body P { V with fr := setF V.fr .s08 x })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DM t P ((s.hash a).hash b) { V with fr := setF V.fr .s08 x } m' := by
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, pk_frOk h.at_.fr .s08 x (by decide), hmem⟩,
    rep_hash (rep_hash (pk_rep_fr h.rep .s08 x (by decide)) a) b, h.hits, ?_, ?_,
    by rw [h12]; exact h.lab, by rw [h15]; exact h.act, by rw [h8]; exact h.level,
    by rw [hcx]; exact h.hitsp, ?_, ?_⟩
  · show BitVec.ofInt 64 (setF V.fr .s08 x .s08) = _; rw [setF_self]; exact hx
  · exact Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide)
  · show BitVec.ofInt 64 (setF V.fr .s08 x .s18) = _; rw [setF_ne _ _ (by decide)]; exact h.s18
  · show BitVec.ofInt 64 (setF V.fr .s08 x .s30) = _; rw [setF_ne _ _ (by decide)]; exact h.s30

/-- `DM` of a state with the same fields the memory holds (only `cellend` etc. differ). -/
theorem DM.di_restate {t : MachineData} {P : RP} {s s' : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P s V m) (hr : Rep P V s') (hh : s'.hits = s.hits) (hl : s'.longcode = s.longcode) :
    DM t P s' V m :=
  ⟨h.at_, hr, by rw [hh]; exact h.hits, by rw [hl]; exact h.code, by rw [hl]; exact h.lc, h.lab,
    h.act, h.level, h.hitsp, h.s18, h.s30⟩

/-- `addl $1` to a 4-byte cell: the bytes of `x + 1`. -/
theorem ia_inc_bytes (x : Int) :
    Int.toBytes 4 ((BitVec.ofInt 32 x + 1#32).toInt) = Int.toBytes 4 (x + 1) := by
  rw [← Int.toBytes_emod 4 ((BitVec.ofInt 32 x + 1#32).toInt), ← Int.toBytes_emod 4 (x + 1)]
  congr 1
  have e : BitVec.ofInt 32 x + 1#32 = BitVec.ofInt 32 (x + 1) := by
    rw [BitVec.ofInt_add]; rfl
  rw [e, BitVec.toInt_ofInt]
  simp only [Int.take]
  exact Int.bmod_emod

theorem ia_body_nc {P : RP} {V : BV} {v w : Int} (h : Int.toBytes 4 v = Int.toBytes 4 w) :
    Body P { V with nc := v } = Body P { V with nc := w } := by
  rw [body_focus _ _ 6 (by decide), body_focus _ _ 6 (by decide)]
  show (cell 4 P.pnc v ⋆ _) = (cell 4 P.pnc w ⋆ _)
  rw [cell, cell, h]
  simp only [rest_nc]

theorem ia_rep_ins {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) {k : Nat} (hk : k < P.n)
    (hsz : s.ptn.size = P.n) (hlv : P.level < 2147483648) (ce : Array Nat) :
    Rep P { V with
      ptn := upd V.ptn k (P.level : Int)
      nc := ((s.numcells + 1 : Nat) : Int) }
      { s with
        ptn := s.ptn.set! k P.level
        numcells := s.numcells + 1
        cellend := ce } := by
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

theorem ia_rep_push {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) {x : Nat} (hx : x < P.n)
    (y : Int) (hy : BitVec.ofInt 32 y = BitVec.ofNat 32 (s.queue.size + 1)) :
    Rep P { V with
      fr := setF V.fr .s24 y
      w2 := upd V.w2 s.queue.size (x : Int)
      aw := fun w => if w = x / 64 then V.aw (x / 64) ||| bitAt (x % 64) else V.aw w } (s.push x) := by
  refine ⟨h.lab, h.ptn, h.nc, dt_aw_insert' h.act hx, h.starts, fun i hi => ?_, ?_,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩
  · replace hi : i < s.queue.size + 1 := by simpa [RefineSt.push] using hi
    show upd V.w2 s.queue.size (x : Int) i = ((s.queue.push x)[i]! : Int)
    rw [push_get! _ _ _ hi, upd]
    by_cases e : i = s.queue.size
    · subst e; simp
    · rw [if_neg e, if_pos (by omega)]; exact h.queue i (by omega)
  · show BitVec.ofInt 32 (setF V.fr RSF.s24 y RSF.s24) = BitVec.ofNat 32 (s.queue.push x).size
    rw [setF_self, hy, Array.size_push]
where
  dt_aw_insert' {M n : Nat} {aw : Nat → BitVec 64} {A : VSet n} (h : SetRep aw M A) {v : Nat}
      (hv : v < n) :
      SetRep (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) M
        (A.insert v) := by
    have e : (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) =
        (fun w => if w = v / 64 then aw w ||| bitAt (v % 64) else aw w) :=
      funext fun w => by by_cases hw : w = v / 64 <;> simp [hw]
    rw [e]; exact NautyVerified.Spec.setRep_insert h hv

theorem ia_mem_bit {M n : Nat} {aw : Nat → BitVec 64} {A : VSet n} (h : SetRep aw M A) {v : Nat}
    (hv : v < n) : A.mem v = (aw (v / 64)).getMsbD (v % 64) :=
  (h.2 v (by have := h.1; omega)).symm

theorem ia_and_bitAt {x : BitVec 64} {j : Nat} (hj : j < 64) :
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

/-- The low half of a sum only depends on the low half of the summands. -/
theorem ia_lo_add (a r : BitVec 64) (w : Nat) (h : r.setWidth 32 = BitVec.ofNat 32 w) :
    (a + r).setWidth 32 = (a + BitVec.ofNat 64 w).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
  omega

/-! ## Program points -/

/-- The registers and slots of the install from 1302. -/
structure DiIR (P : RP) (first v2 v3 last : Nat) (V : BV) (m : MachineData) : Prop where
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 v3
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  r11 : m.regs.r11.toBitVec = P.pl + BitVec.ofNat 64 (4 * first)
  rdx : m.regs.rdx.toBitVec = BitVec.ofNat 64 v2
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 (first + 1)
  s10 : BitVec.ofInt 32 (V.fr .s10) = BitVec.ofNat 32 (last - 1)

/-- **1302-1314**: the model `σ` (`iaH` with some starts). -/
structure DiIP (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (m : MachineData) : Prop where
  dm : DM t P σ V m
  rg : DiIR P first v2 v3 last V m

/-- **1315, 1527**: `rdi = 4 v2`. -/
structure DiIP4 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (m : MachineData) : Prop where
  dm : DM t P σ V m
  rg : DiIR P first v2 v3 last V m
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * v2)

/-- **1319**: the starts installed (`σ`). -/
structure DiI19 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (m : MachineData) : Prop where
  dm : DM t P σ V m
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  rbx : m.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 v3
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  s10 : BitVec.ofInt 32 (V.fr .s10) = BitVec.ofNat 32 (last - 1)
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * v2)

/-- **The starts loop's head `L40c1b0` (1537)** at `k`: `rsi = &lab[k]`, `rdx = &lab[v3]`,
`r10 = CELLSTART`. -/
structure DiIL (t : MachineData) (P : RP) (s : RefineSt P.n) (first last : Nat) (st : MinSt)
    (k : Nat) (V : BV) (m : MachineData) : Prop where
  i19 : DiI19 t P (iaS s first st (iaL s first st k)) first st.2.1 st.2.2.2.1 last V m
  rsi : m.regs.rsi.toBitVec = P.pl + BitVec.ofNat 64 (4 * k)
  rdx : m.regs.rdx.toBitVec = P.pl + BitVec.ofNat 64 (4 * st.2.2.2.1)
  r10 : m.regs.r10.toBitVec = P.p1

theorem DiIR.mv {P : RP} {first v2 v3 last : Nat} {V : BV} {m m' : MachineData}
    (h : DiIR P first v2 v3 last V m) (hbp : m'.regs.rbp = m.regs.rbp)
    (hbx : m'.regs.rbx = m.regs.rbx) (h14 : m'.regs.r14 = m.regs.r14)
    (h13 : m'.regs.r13 = m.regs.r13) (h11 : m'.regs.r11 = m.regs.r11)
    (hdx : m'.regs.rdx = m.regs.rdx) : DiIR P first v2 v3 last V m' :=
  ⟨by rw [hbp]; exact h.rbp, by rw [hbx]; exact h.rbx, by rw [h14]; exact h.r14,
    by rw [h13]; exact h.r13, by rw [h11]; exact h.r11, by rw [hdx]; exact h.rdx, h.s28, h.s10⟩

theorem DiIR.setw1 {P : RP} {first v2 v3 last : Nat} {V : BV} {m : MachineData}
    (h : DiIR P first v2 v3 last V m) (x : Nat → Int) :
    DiIR P first v2 v3 last { V with w1 := x } m :=
  ⟨h.rbp, h.rbx, h.r14, h.r13, h.r11, h.rdx, h.s28, h.s10⟩

end Track4.Sp.Fn.RefineSg
