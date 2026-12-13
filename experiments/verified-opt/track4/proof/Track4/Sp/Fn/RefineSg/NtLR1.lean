import Track4.Sp.Fn.RefineSg.NtLR0

/-!
# `refine_sg`'s cell loop, `NtRunSeg` part 1: the first run (552-557, 548-551)

`R557`: after the key compare at `v` (`ebp = v`, `edx = v + 1`). `nr_552`: load `lab[v]`,
compare `HITS[lab[v]]` with `w1` (to 548 when equal, 558 when not). `nr_548`: the next `ptn` test
(to the join 674 when the run is the whole cell, else 552 at `v + 1`). Also the `NlM` helpers
(`NlM.mv`, `NlM.relab`, `NlM.labst`) and the arithmetic of the insertion steps.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem nr_hash_lab {n : Nat} (s : RefineSt n) (v : Nat) : (s.hash v).lab = s.lab := rfl
theorem nr_hash_hits {n : Nat} (s : RefineSt n) (v : Nat) : (s.hash v).hits = s.hits := rfl
theorem nr_hash_ptn {n : Nat} (s : RefineSt n) (v : Nat) : (s.hash v).ptn = s.ptn := rfl
theorem nr_mstate_lab {n : Nat} (s : RefineSt n) (f : Nat) (l : Array Nat) :
    (mstate s f l).lab = l := rfl
theorem nr_mstate_hits {n : Nat} (s : RefineSt n) (f : Nat) (l : Array Nat) :
    (mstate s f l).hits = s.hits := rfl
theorem nr_mstate_ptn {n : Nat} (s : RefineSt n) (f : Nat) (l : Array Nat) :
    (mstate s f l).ptn = s.ptn := rfl

/-- `NlM` across register-only steps. -/
theorem NlM.mv {t : MachineData} {P : RP} {T : Array Nat} {b : RefineSt P.n} {V : BV}
    {m m' : MachineData} (h : NlM t P T b V m) (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) : NlM t P T b V m' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, by rw [hmem]; exact h.at_.mach.rom.2⟩⟩,
    h.at_.fr, by rw [hmem]; exact h.at_.mem⟩,
    h.rep, h.hits, h.code, h.lc, h.cells, h.s74, h.s18, h.s30, h.s40,
    by rw [h15]; exact h.lab, by rw [hbx]; exact h.hitsp, by rw [h12]; exact h.level⟩

theorem nr_rep_lab {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) (lab : Array Nat)
    (hl : ∀ i < P.n, V.lab i = (lab[i]! : Int)) : Rep P V { s with lab := lab } :=
  ⟨hl, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive, h.marks, h.ptnSmall⟩

/-- `NlM` of the same state with the `lab` the memory holds. -/
theorem NlM.relab {t : MachineData} {P : RP} {T : Array Nat} {b : RefineSt P.n} {V : BV}
    {m : MachineData} (h : NlM t P T b V m) (lab : Array Nat)
    (hl : ∀ i < P.n, V.lab i = (lab[i]! : Int)) : NlM t P T { b with lab := lab } V m :=
  ⟨h.at_, nr_rep_lab h.rep lab hl, h.hits, h.code, h.lc, h.cells, h.s74, h.s18, h.s30, h.s40,
    h.lab, h.hitsp, h.level⟩

/-- A `lab` store keeps `NlM` of the insertion's state. -/
theorem NlM.labst {t : MachineData} {P : RP} {T : Array Nat} {b : RefineSt P.n} {first : Nat}
    {lab : Array Nat} {V : BV} {m : MachineData} (h : NlM t P T (mstate b first lab) V m)
    (hsz : lab.size = P.n) {i : Nat} (hi : i < P.n) (x : Nat) (m' : MachineData)
    (hmem : m'.dmem = m.dmem.storeInt (cellAddr 4 P.pl i) 4 (x : Int)) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) :
    NlM t P T (mstate b first (lab.set! i x)) { V with lab := upd V.lab i (x : Int) } m' := by
  have hm := h.at_.mem
  obtain ⟨F, hF⟩ := lab_load hm hi
  have hm' := lab_store hm hi (x : Int)
  have hab' := h.at_.mach.rom.2.store hF (Int.toBytes_length _ _) (x : Int)
  rw [← hmem] at hm' hab'
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab'⟩⟩, h.at_.fr, hm'⟩,
    ⟨fun q hq => ?_, h.rep.ptn, h.rep.nc, h.rep.act, h.rep.starts, h.rep.queue, h.rep.nactive,
      ⟨h.rep.marks.st1, h.rep.marks.st2, h.rep.marks.mk1, h.rep.marks.mk2, h.rep.marks.hits⟩,
      h.rep.ptnSmall⟩, h.hits, h.code, h.lc, h.cells, h.s74, h.s18, h.s30, h.s40,
    by rw [h15]; exact h.lab, by rw [hbx]; exact h.hitsp, by rw [h12]; exact h.level⟩
  show upd V.lab i (x : Int) q = ((lab.set! i x)[q]! : Int)
  by_cases e : q = i
  · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ (by omega)]
  · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]
    exact h.rep.lab q hq

/-! ## Arithmetic -/

theorem nr_ld32 {x : Nat} (v : Int) (hv : v = (x : Int)) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v)) = BitVec.ofNat 32 x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, hv, BitVec.ofInt_natCast]

theorem nr_lea4 {v : Nat} (hv : v < 2 ^ 62) :
    BitVec.ofInt 64 ((BitVec.ofNat 64 v).toInt * ((4 : Nat) : Int)) = BitVec.ofNat 64 (4 * v) := by
  rw [toInt_ofNat64 (by omega)]
  have e : ((v : Int) * ((4 : Nat) : Int)) = ((4 * v : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast]

theorem nr_lea1 (r : UInt64) (a : Nat) (hr : r.toBitVec.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 r.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (a + 1) := by
  have hrn : r.toBitVec.toNat % 2 ^ 32 = a % 2 ^ 32 := by
    have := congrArg BitVec.toNat hr
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using this
  rw [BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 32 (BitVec.ofNat 64 r.toBitVec.toNat + 0#64 + 1#64)).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem nr_lea1' (r : UInt64) (a : Nat) (hr : r.toBitVec.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.setWidth 32 (r.toBitVec + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (a + 1) := by
  have hrn : r.toBitVec.toNat % 2 ^ 32 = a % 2 ^ 32 := by
    have := congrArg BitVec.toNat hr
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using this
  rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem nr_mov32 (r : UInt64) (a : Nat) (hr : r.toBitVec.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 r.toNat)) = BitVec.ofNat 32 a := by
  rw [Track4.Fn.RefineP.pk_sw3264]
  show BitVec.ofNat 32 r.toBitVec.toNat = _
  rw [BitVec.ofNat_toNat]; exact hr

theorem nr_lo32 (r : UInt64) (a : Nat) (hr : r.toBitVec.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.ofNat 32 r.toNat = BitVec.ofNat 32 a := by
  show BitVec.ofNat 32 r.toBitVec.toNat = _
  rw [BitVec.ofNat_toNat]; exact hr

theorem nr_lo64 (r : UInt64) (a : Nat) (ha : a < 2 ^ 32) (hr : r.toBitVec = BitVec.ofNat 64 a) :
    BitVec.ofNat 32 r.toNat = BitVec.ofNat 32 a := by
  show BitVec.ofNat 32 r.toBitVec.toNat = _
  rw [hr, BitVec.toNat_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem nr_cmp_eq32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ((BitVec.ofNat 32 a - BitVec.ofNat 32 b) == BitVec.zero 32) = decide (a = b) := by
  rw [cond_z32]
  by_cases h : a = b
  · simp [h]
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro h'
    apply h
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- An 8-byte frame store, the stored value named. -/
theorem nr_bfr8 {P : RP} {V : BV} {m m' : Mem 64} (h : m =⋆ Body P V)
    (hab : Absent sparseBit 512 m) (f : RSF) (hw : f.width = 8) {x : BitVec 64} {v : Int}
    (hm' : m.storeInt x 8 v = m') (hx : x = P.r - 184#64 + BitVec.ofNat 64 f.off)
    {w : BitVec 64} (hv : BitVec.ofInt 64 v = w) :
    ∃ y, (m' =⋆ Body P { V with fr := setF V.fr f y }) ∧ Absent sparseBit 512 m' ∧
      BitVec.ofInt 64 y = w :=
  ⟨v, (bfr_st h hab f hm' hx hw).1, (bfr_st h hab f hm' hx hw).2, hv⟩

/-- The registers and slots of the insertion loop: `ecx = w1` (`rcx` zero-extended),
`r9d = cw w2`, `r14d = v2`, `r8 = v2`, `ebp = v3`, `r11 = ptn`; slots `0x10 = i`,
`0x70 = first`, `0x28` (low half) and `0x48` = `first + 1`, `0x38 = &lab[first]`,
`0x78 = CELLSTART`. -/
structure NRegs (P : RP) (i first : Nat) (st : MinSt) (V : BV) (m : MachineData) : Prop where
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 first
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 (first + 1)
  s38 : BitVec.ofInt 64 (V.fr .s38) = P.pl + BitVec.ofNat 64 (4 * first)
  s48 : BitVec.ofInt 64 (V.fr .s48) = BitVec.ofNat 64 (first + 1)
  s78 : BitVec.ofInt 64 (V.fr .s78) = P.p1
  rcx : m.regs.rcx.toBitVec = BitVec.ofNat 64 st.1
  r9 : m.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (cw P.n st.2.2.1)
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 st.2.1
  r8 : m.regs.r8.toBitVec = BitVec.ofNat 64 st.2.1
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 st.2.2.2.1
  r11 : m.regs.r11.toBitVec = P.pp

/-- **The insertion's head `L40b39b` (591)** at `j` with state `st`: `rax = j`. -/
structure NH (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) : Prop where
  cm : NlM t P T (mstate b first st.2.2.2.2) V m
  regs : NRegs P i first st V m
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 j

/-- **After the key load (599 / 569)**: `esi = r13d = j`, `rdi = lab[j]`, `edx = HITS[lab[j]]`. -/
structure NJ (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) : Prop where
  cm : NlM t P T (mstate b first st.2.2.2.2) V m
  regs : NRegs P i first st V m
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 j
  rsi : m.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 j
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 j
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 st.2.2.2.2[j]!
  rdx : m.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 b.hits[st.2.2.2.2[j]!]!

/-- **The insertion's join `L40b38d` (586)** after the step at `j` (`st` already stepped). -/
structure NS (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) : Prop where
  cm : NlM t P T (mstate b first st.2.2.2.2) V m
  regs : NRegs P i first st V m
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 j
  rsi : m.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 j
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 j

/-- **After the key compare (548 / 558)** at `v`: `ebp = v`, `edx = v + 1`. -/
structure R557 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first v : Nat) (V : BV) (m : MachineData) : Prop where
  cm : NlM t P T (b.hash first) V m
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 first
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 (first + 1)
  r11 : m.regs.r11.toBitVec = P.p1
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 (4 * v)
  rdx : m.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v + 1)
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v
  rcx : m.regs.rcx.toBitVec = BitVec.ofNat 64 b.hits[b.lab[first]!]!
  rdi : m.regs.rdi.toBitVec = P.pp - 4#64
  r10 : m.regs.r10.toBitVec = P.pl + BitVec.ofNat 64 (4 * first)

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **552-557**: `HITS[lab[v]] = w1`? -/
theorem nr_552 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first v : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hR : R552 t P T i b first v V m) (hv : v < P.n) (hlab : b.lab[v]! < P.n)
    (hw : b.hits[b.lab[v]!]! ≤ P.n) (hw1 : b.hits[b.lab[first]!]! ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => R557 t P T i b first v V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 548 1555) ∧
            b.hits[b.lab[v]!]! = b.hits[b.lab[first]!]!) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 558 1555) ∧
            b.hits[b.lab[v]!]! ≠ b.hits[b.lab[first]!]!)))
      ⟨m, refineSgProg.toExecutable.addrOf 552⟩ := by
  have hC := hR.cm
  have hm := hC.at_.mem
  have hn1 := hF.nm.nlt
  have hl3 : b.lab[v]! < P.c3 := by have := hF.c3; omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hv
  obtain ⟨Fw, hFw⟩ := w3_load hm hl3
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab v)))) =
      BitVec.ofNat 64 b.lab[v]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.lab _ hv, nr_hash_lab, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  have hwv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 b.lab[v]!))) =
      BitVec.ofNat 32 b.hits[b.lab[v]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.hits _ hlab, nr_hash_hits, BitVec.ofInt_natCast]
  have hcx : BitVec.ofNat 32 m.regs.rcx.toNat = BitVec.ofNat 32 b.hits[b.lab[first]!]! :=
    nr_lo64 _ _ (by omega) hR.rcx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hC.lab, hR.rax, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one,
      BitVec.ofInt_toInt, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 1 = 1#64 from rfl, BitVec.mul_one]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    kaddr
    simp only [cellAddr, hC.hitsp, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hwv, hcx]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (b.hits[b.lab[v]!]! = b.hits[b.lab[first]!]!) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32]
    exact nr_cmp_eq32 (by omega) (by omega)
  refine pk_ckpt fun s1 hs1 => ?_
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r11 = m.regs.r11 ∧ s1.regs.rax = m.regs.rax ∧ s1.regs.rcx = m.regs.rcx ∧
      s1.regs.rdi = m.regs.rdi ∧ s1.regs.r10 = m.regs.r10 ∧
      s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v + 1) ∧
      s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v ∧ s1.status = sf := by
    subst hs1
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
    · simp only [Track4.Fn.RefineP.pk_sw3264]
      first
        | exact nr_lea1 _ _ hR.rdx
        | exact nr_lea1' _ _ hR.rdx
        | (simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
            ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hR.rdx,
            Track4.Fn.RefineP.pk_sw3264]; try bv_omega)
    · first
        | exact nr_mov32 _ _ hR.rdx
        | (simp only [Track4.Fn.RefineP.pk_sw3264, ofNat_toNat_bv, pk_lo32]; exact hR.rdx)
  clear hs1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := e1
  have hR' : ∀ (d : MachineData), d.dmem = s1.dmem → d.rom = s1.rom →
      d.regs = s1.regs → d.df = s1.df → R557 t P T i b first v V d := fun d a c r e =>
    ⟨hC.mv (a.trans f4) (c.trans f3) (by rw [r, f1]) (e.trans f2) (by rw [r, f6]) (by rw [r, f5])
      (by rw [r, f7]), hR.s10, hR.s70, hR.s28, by rw [r, f8]; exact hR.r11,
      by rw [r, f9]; exact hR.rax, by rw [r]; exact f13, by rw [r]; exact f14,
      by rw [r, f10]; exact hR.rcx, by rw [r, f11]; exact hR.rdi, by rw [r, f12]; exact hR.r10⟩
  sym =>
  kstep 1
  tactic =>
  by_cases he : b.hits[b.lab[v]!]! = b.hits[b.lab[first]!]!
  · simp only [f15, hcnd, decide_eq_true he, ↓reduceIte]
    exact .done _ ⟨hR' _ rfl rfl rfl rfl, Or.inl ⟨rfl, he⟩⟩
  · simp only [f15, hcnd, decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hR' _ rfl rfl rfl rfl, Or.inr ⟨rfl, he⟩⟩

set_option maxHeartbeats 8000000 in
/-- **548-551**: `ptn[v] ≤ level`? To the join (the run is the whole cell) or 552 at `v + 1`. -/
theorem nr_548 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first v : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hR : R557 t P T i b first v V m) (hv : v < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => (m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧
          b.ptn[v]! ≤ P.level ∧ NlE t P T i (b.hash first) V m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 552 1555) ∧ P.level < b.ptn[v]! ∧
          R552 t P T i b first (v + 1) V m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 548⟩ := by
  have hC := hR.cm
  have hm := hC.at_.mem
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hps : b.ptn[v]! < 2147483648 := hC.rep.ptnSmall v hv
  obtain ⟨Fp, hFp⟩ := ptn_load hm hv
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn v))) =
      BitVec.ofNat 32 b.ptn[v]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.ptn _ hv, nr_hash_ptn, BitVec.ofInt_natCast]
  have h12 : BitVec.ofNat 32 m.regs.r12.toNat = BitVec.ofNat 32 P.level :=
    nr_lo64 _ _ (by omega) hC.level
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (v + 1)) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hR.rax]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rdx = m.regs.rdx ∧ s1.regs.rdi = m.regs.rdi ∧
      s1.regs.r10 = m.regs.r10 ∧ s1.regs.r11 = m.regs.r11 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := e1
  have h12' : BitVec.ofNat 32 s1.regs.r12.toNat = BitVec.ofNat 32 P.level := by rw [e6]; exact h12
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (e4 ▸ hFp) ?_
    kaddr
    simp only [cellAddr, e10, hR.rdi, hrax, show ((1 : Nat) : Int) = 1 from rfl,
      Int.mul_one, BitVec.ofInt_toInt,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 1 = 1#64 from rfl, BitVec.mul_one]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpa, h12']
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (b.ptn[v]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264]
    rw [cond_le32, toInt_ofNat32 hps, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.regs = s1.regs ∧ s2.dmem = s1.dmem ∧ s2.rom = s1.rom ∧ s2.df = s1.df ∧
      s2.status = sf := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5⟩ := e2
  have hN : NlM t P T (b.hash first) V s2 :=
    hC.mv (f2.trans e4) (f3.trans e3) (by rw [f1, e1]) (f4.trans e2) (by rw [f1, e6])
      (by rw [f1, e5]) (by rw [f1, e7])
  sym =>
  kstep 1
  tactic =>
  by_cases hp : b.ptn[v]! ≤ P.level
  · simp only [f5, hcnd, decide_eq_true hp, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, hp, ⟨hN, by rw [f1, e12]; exact hR.r11, hR.s10⟩⟩)
  · simp only [f5, hcnd, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, by omega, ⟨hN, hR.s10, hR.s70, hR.s28,
      by rw [f1, e12]; exact hR.r11, by rw [f1]; exact hrax, by rw [f1, e9]; exact hR.rdx,
      by rw [f1, e8]; exact hR.rcx, by rw [f1, e10]; exact hR.rdi,
      by rw [f1, e11]; exact hR.r10⟩⟩)

set_option maxHeartbeats 8000000 in
/-- **558-567**: a second key at `u = v`; the insertion's head (591) at `j = u` with
`(w1, u, n + 2, u, lab)`. -/
theorem nr_558 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first u : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hR : R557 t P T i b first u V m) (hu : u < P.n) (hfu : first < u) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 591 1555) ∧ ∃ V',
        NH t P T i b first u (b.hits[b.lab[first]!]!, u, P.n + 2, u, b.lab) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 558⟩ := by
  have hC := hR.cm
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  obtain ⟨F28, hF28⟩ := fr_load4 hm .s28 rfl
  have h28 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s28)))) =
      BitVec.ofNat 64 (first + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hR.s28]; exact pk_sext (by omega)
  have hbp : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbp.toNat) = BitVec.ofNat 64 u := by
    rw [nr_lo32 _ _ hR.rbp]; exact pk_sext (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF28 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h28]
  sym =>
  kstep 1
  tactic =>
  simp only [hbp]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s78).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 120) = 120#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨y1, hm1, hab1, hy1⟩ := nr_bfr8 hm hab .s78 rfl hX
    (by (try kaddr); rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 120) = 120#64 from rfl]; rfl)
    (w := P.p1) (by
      simp only [ofNat_toNat_bv, ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.ofInt_toInt]
      exact hR.r11)
  clear hX
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s38).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨y2, hm2, hab2, hy2⟩ := nr_bfr8 hm1 hab1 .s38 rfl hX
    (by (try kaddr); rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl)
    (w := P.pl + BitVec.ofNat 64 (4 * first)) (by
      simp only [ofNat_toNat_bv, ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.ofInt_toInt]
      exact hR.r10)
  clear hX
  have h30 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s30.width
      (setF (setF V.fr .s78 y1) .s38 y2 .s30))) = P.pp := by
    rw [show RSF.s30.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, setF_ne _ _ (by decide),
      setF_ne _ _ (by decide)]
    exact hC.s30
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm2 .s30).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h30]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm2 .s48).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm3
  obtain ⟨y3, hm3, hab3, hy3⟩ := nr_bfr8 hm2 hab2 .s48 rfl hX
    (by (try kaddr); rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl)
    (w := BitVec.ofNat 64 (first + 1)) (by
      simp only [ofNat_toNat_bv, ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.ofInt_toInt])
  clear hX
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm3 ∧ s2.rom = m.rom ∧ s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧
      s2.regs.r12 = m.regs.r12 ∧ s2.regs.r15 = m.regs.r15 ∧ s2.regs.rbx = m.regs.rbx ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.rbp = m.regs.rbp ∧
      s2.regs.rax.toBitVec = BitVec.ofNat 64 u ∧ s2.regs.r8.toBitVec = BitVec.ofNat 64 u ∧
      s2.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 u ∧
      s2.regs.r11.toBitVec = P.pp ∧
      s2.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (cw P.n (P.n + 2)) := by
    subst hs2
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ofNat_toNat_bv]
    · simp only [ofNat_toNat_bv]
    · exact nr_mov32 _ _ hR.rbp
    · simp only [ofNat_toNat_bv]
    · rw [show cw P.n (P.n + 2) = 2000000002 by simp [cw]]
      simp only [ofNat_toNat_bv, Track4.Fn.RefineP.pk_sw3264]; rfl
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ := e2
  have hN1 := hC.setfr .s78 y1 (by decide) { m with dmem := dm1 } hm1 hab1 rfl rfl rfl rfl rfl rfl
  have hN2 := hN1.setfr .s38 y2 (by decide) { m with dmem := dm2 } hm2 hab2 rfl rfl rfl rfl rfl rfl
  have hm3' : s2.dmem =⋆ Body P { { { V with fr := setF V.fr .s78 y1 } with
      fr := setF (setF V.fr .s78 y1) .s38 y2 } with
      fr := setF (setF (setF V.fr .s78 y1) .s38 y2) .s48 y3 } := by rw [f1]; exact hm3
  have hab3' : Absent sparseBit 512 s2.dmem := by rw [f1]; exact hab3
  have hN3 := hN2.setfr .s48 y3 (by decide) s2 hm3' hab3' f2 f3 f4 f5 f6 f7
  refine .done _ ⟨rfl, _, ⟨hN3.relab b.lab (fun q hq => by rw [hC.rep.lab q hq, nr_hash_lab]),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [f8]; exact hR.rcx, f14, f12, f11, by rw [f9]; exact hR.rbp,
      f13⟩, f10⟩⟩
  · show BitVec.ofInt 64 (setF (setF (setF V.fr .s78 y1) .s38 y2) .s48 y3 .s10) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hR.s10
  · show BitVec.ofInt 32 (setF (setF (setF V.fr .s78 y1) .s38 y2) .s48 y3 .s70) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hR.s70
  · show BitVec.ofInt 32 (setF (setF (setF V.fr .s78 y1) .s38 y2) .s48 y3 .s28) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hR.s28
  · show BitVec.ofInt 64 (setF (setF (setF V.fr .s78 y1) .s38 y2) .s48 y3 .s38) = _
    rw [setF_ne _ _ (by decide), setF_self]; exact hy2
  · show BitVec.ofInt 64 (setF (setF (setF V.fr .s78 y1) .s38 y2) .s48 y3 .s48) = _
    rw [setF_self]; exact hy3
  · show BitVec.ofInt 64 (setF (setF (setF V.fr .s78 y1) .s38 y2) .s48 y3 .s78) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self]; exact hy1

end

end Track4.Sp.Fn.RefineSg
