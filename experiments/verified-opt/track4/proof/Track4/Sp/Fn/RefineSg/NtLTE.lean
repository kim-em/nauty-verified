import Track4.Sp.Fn.RefineSg.NtLTR
import Track4.Sp.Fn.RefineSg.NtLTPure
import Track4.Sp.Fn.RefineSg.DistH

/-!
# `NtTailSeg`, part E: a later fragment's start (1045-1058)

`ptn[k] = level`; `ecx = ebp = l = k + 1`, `r9 = &lab[l]`, `r8 = longcode ^ 0x6b1d`,
`r14d = |queue|`, `eax = l / 64`, `esi = l % 64` (the state `F1` at 1059).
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

/-- **At 1059** (`ptn[k]` set): `s` the model so far, `lc`/`q` the fragment's start's longcode and
queue size, `l = k + 1`. -/
structure F1 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (lc q : Nat) (bp : Option Nat) (bs l : Nat) (V : BV) (m : MachineData) : Prop where
  tc : TC t P T i first last s V m
  r8 : m.regs.r8.toBitVec = BitVec.ofNat 64 lc ^^^ 27421#64
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 q
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 q
  rcx : m.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 l
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 l
  r9 : m.regs.r9.toBitVec = P.pl + BitVec.ofNat 64 (4 * l)
  rax : m.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (l / 64)
  rsi : m.regs.rsi.toBitVec = BitVec.ofNat 64 (l % 64)
  s48 : BitVec.ofInt 32 (V.fr .s48) = BitVec.ofInt 32 (ltBp bp)
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 bs
  s38 : BitVec.ofInt 32 (V.fr .s38) = BitVec.ofNat 32 P.level
  r12 : m.regs.r12.toBitVec = P.pact
  r10 : m.regs.r10.toBitVec = P.pnc

/-- The 4-byte value a 32-bit register holding a small natural stores. -/
theorem lt_st32 {x : Nat} (hx : x < 2 ^ 31) (r : UInt64)
    (h : r.toBitVec.setWidth 32 = BitVec.ofNat 32 x) :
    (BitVec.ofNat 32 r.toNat).toInt = (x : Int) := by
  show (BitVec.ofNat 32 r.toBitVec.toNat).toInt = _
  rw [BitVec.ofNat_toNat, h, toInt_ofNat32 hx]

theorem lt_lea4p (a : BitVec 64) {x : Nat} (hx : x < 2 ^ 31) :
    a + BitVec.ofInt 64 ((BitVec.signExtend 64 (BitVec.ofNat 32 x)).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4) = a + BitVec.ofNat 64 (4 * (x + 1)) := by
  rw [pk_sext hx, toInt_ofNat64 (by omega), show (Int64.toInt 4) = 4 from rfl,
    show ((x : Int) * ((4 : Nat) : Int)) = ((4 * x : Nat) : Int) by rw [Int.natCast_mul, Int.mul_comm],
    BitVec.ofInt_natCast, show BitVec.ofInt 64 4 = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add, show 4 * x + 4 = 4 * (x + 1) by omega]

theorem lt_and63 (x : Nat) (r : BitVec 32) (hr : r = BitVec.ofNat 32 x) :
    BitVec.setWidth 64 (r &&& 63#32) = BitVec.ofNat 64 (x % 64) := by
  subst hr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem lt_ptn_rep {P : RP} {V : BV} {s : RefineSt P.n} (h : RepQ P V s) {k : Nat} (hk : k < P.n)
    (hps : s.ptn.size = P.n) (hlv : P.level < 2147483648) :
    RepQ P { V with ptn := upd V.ptn k (P.level : Int) } { s with ptn := s.ptn.set! k P.level } := by
  refine ⟨h.lab, fun y hy => ?_, h.nc, h.act, h.starts, h.queue,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, fun y hy => ?_⟩
  · show upd V.ptn k (P.level : Int) y = ((s.ptn.set! k P.level)[y]! : Int)
    by_cases e : y = k
    · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ (by omega)]
    · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.ptn y hy
  · show (s.ptn.set! k P.level)[y]! < _
    by_cases e : y = k
    · subst e; rw [Array.getElem!_set!_self _ _ _ (by omega)]; exact hlv
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.ptnSmall y hy

/-- `TC` across a change of the model and of the non-frame values (`RepQ` given). -/
theorem TC.mvq {t : MachineData} {P : RP} {T : Array Nat} {i first last : Nat}
    {s s' : RefineSt P.n} {V V' : BV} {m m' : MachineData} (h : TC t P T i first last s V m)
    (hq : RepQ P V' s') (hfr : V'.fr = V.fr) (hw3 : V'.w3 = V.w3) (hw4 : V'.w4 = V.w4)
    (hhits : s'.hits = s.hits)
    (hmem : m'.dmem =⋆ Body P V') (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) (h11 : m'.regs.r11 = m.regs.r11)
    (h13 : m'.regs.r13 = m.regs.r13) : TC t P T i first last s' V' m' where
  at_ := ⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, by rw [hfr]; exact h.at_.fr, hmem⟩
  rq := hq
  hits := by rw [hw3, hhits]; exact h.hits
  cells := by rw [hw4]; exact h.cells
  s74 := by rw [hfr]; exact h.s74
  s18 := by rw [hfr]; exact h.s18
  s30 := by rw [hfr]; exact h.s30
  s40 := by rw [hfr]; exact h.s40
  s10 := by rw [hfr]; exact h.s10
  s70 := by rw [hfr]; exact h.s70
  lab := by rw [h15]; exact h.lab
  hitsp := by rw [hbx]; exact h.hitsp
  r11 := by rw [h11]; exact h.r11
  r13 := by rw [h13]; exact h.r13

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **1045-1058**. -/
theorem lt_1045 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hH : FH t P T i first last s bp bs k V m) (hk : k + 1 < last) (hl : last ≤ P.n)
    (hq : s.queue.size ≤ P.n) (hps : s.ptn.size = P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1059 1555) ∧
        ∃ V', F1 t P T i first last { s with ptn := s.ptn.set! k P.level } s.longcode
          s.queue.size bp bs (k + 1) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1045⟩ := by
  have hC := hH.tc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hkn : k < P.n := by omega
  have h30 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s30.width (V.fr .s30))) = P.pp := by
    rw [show RSF.s30.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s30
  have h38 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s38))) =
      BitVec.ofNat 32 P.level := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hH.s38
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s30).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s38 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h30, h38]
  sym =>
  kstep 6
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdx : s1.regs.rdx.toBitVec = BitVec.ofNat 64 k := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hH.rbp,
      pk_sext (show k < 2147483648 by omega)]
  have hrax : s1.regs.rax.toBitVec = P.pp := by subst hs1; rfl
  have hrb := congrArg BitVec.toNat hH.rbp
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at hrb
  have hdi : m.regs.rdi.toNat = s.queue.size := by
    have := congrArg BitVec.toNat hH.rdi
    simp only [BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at this; omega
  have hrcx : s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    simp only [UInt64.toNat_toBitVec] at *
    simp
    omega
  have hrbp : s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1) := by
    rw [← hrcx]; subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  have hr9 : s1.regs.r9.toBitVec = P.pl + BitVec.ofNat 64 (4 * (k + 1)) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, pk_lo32, hH.rbp,
      hC.lab]
    exact lt_lea4p _ (by omega)
  have hrsi : s1.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level := by
    subst hs1
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have hr14 : s1.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 s.queue.size := by
    subst hs1
    apply BitVec.eq_of_toNat_eq
    simp [hdi]
  have hr8 : s1.regs.r8.toBitVec = BitVec.ofNat 64 s.longcode ^^^ 27421#64 := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hH.r8]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rdi = m.regs.rdi ∧ s1.regs.r10 = m.regs.r10 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.r13 = m.regs.r13 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := e1
  rw [← e4] at hm hab
  -- 1054: ptn[k] = level
  obtain ⟨Fp, hFp⟩ := ptn_load hm hkn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
    simp only [cellAddr, hrax, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.pp k) 4 (P.level : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, hrax, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · exact lt_st32 hF.levlt _ hrsi
  clear hX
  have hm1 := ptn_store hm hkn (P.level : Int)
  have hab1 := hab.store hFp (Int.toBytes_length _ _) (P.level : Int)
  rw [← hX'] at hm1 hab1
  sym =>
  kstep 2
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, { V with ptn := upd V.ptn k (P.level : Int) }, ?_⟩
  exact
    { tc := TC.mvq hC (lt_ptn_rep hC.rq hkn hps hF.levlt) rfl rfl rfl rfl hm1 hab1 e3 e1 e2 e5 e7
        e10 e11
      r8 := hr8
      rdi := by rw [e8]; exact hH.rdi
      r14 := hr14
      rcx := hrcx
      rbp := hrbp
      r9 := hr9
      rax := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
          ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), hrcx]
        exact pk_sar6 (by omega)
      rsi := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
          ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
        exact lt_and63 _ _ hrcx
      s48 := hH.s48
      s28 := hH.s28
      s38 := hH.s38
      r12 := by rw [e6]; exact hH.r12
      r10 := by rw [e9]; exact hH.r10 }

end
end Track4.Sp.Fn.RefineSg
