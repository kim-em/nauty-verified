import Track4.Sp.Fn.RefineSg.Finish

/-!
# `refine_sg`'s main-loop bottom test: directives 683-691 (`SegBottom`)

From `PassEnd` (683: `xor $0x6b1d, %rax; mov %rax, 0x28(%rsp)`) or `BotIn` (686):
`eax = *numcells`, `edx = nactive`, `test %edx, %edx; jne L40af60` (the loop head, 335), else
fall through to the finish (692).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)

/-- The bottom test's exits, at the addresses `A`. -/
def BotOut (t : MachineData) (P : RP) (st : RefineSt P.n) (A : Nat → Int64) (s' : MachineState) :
    Prop :=
  (s'.pc = A 335 ∧ 0 < st.queue.size ∧ ∃ V', Head t P st V' s'.data) ∨
  (s'.pc = A 692 ∧ st.queue.size = 0 ∧ ∃ V', FinEntry t P st V' s'.data)

/-- Writing slot `0x28` keeps the constant slots. -/
theorem frOk_s28 {t : MachineData} {P : RP} {fr : RSF → Int} (h : FrOk t P fr) (v : Int) :
    FrOk t P (setF fr .s28 v) :=
  ⟨⟨by rw [setF_ne _ _ (by decide)]; exact h.saved.rbx, by rw [setF_ne _ _ (by decide)]; exact h.saved.rbp,
    by rw [setF_ne _ _ (by decide)]; exact h.saved.r12, by rw [setF_ne _ _ (by decide)]; exact h.saved.r13,
    by rw [setF_ne _ _ (by decide)]; exact h.saved.r14, by rw [setF_ne _ _ (by decide)]; exact h.saved.r15⟩,
   by rw [setF_ne _ _ (by decide)]; exact h.v, by rw [setF_ne _ _ (by decide)]; exact h.d,
   by rw [setF_ne _ _ (by decide)]; exact h.nc, by rw [setF_ne _ _ (by decide)]; exact h.e⟩

/-- Writing slot `0x28` keeps `Rep`. -/
theorem rep_s28 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (v : Int) :
    Rep P { V with fr := setF V.fr .s28 v } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue,
    by show BitVec.ofInt 32 (setF V.fr .s28 v .s24) = _; rw [setF_ne _ _ (by decide)]; exact h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 1000000 in
/-- `L40b505` (686) to the head or the finish, in `refineSgProg`. -/
theorem bot686_prog (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hA : At t P V s) (hrep : Rep P V st) (hsti : StI P st)
    (hregs : LoopRegs P s)
    (hcode : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 st.longcode)
    (hcode' : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)) :
    Eventually (step1 refineSgProg.toExecutable)
      (BotOut t P st fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 686⟩ := by
  have hm := hA.mem
  have hrsp := hA.mach.rsp
  obtain ⟨F1, hF1⟩ := fr_load hm .s60
  obtain ⟨F2, hF2⟩ := fr_load hm .s24
  have hF3 := nc_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr
    rw [show RSF.s60.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hA.fr.nc]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 st.queue.size := by
    simp (config := { zetaDelta := true }) only [vt, show RSF.s24.width = 4 from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, hrep.nactive]
    apply BitVec.eq_of_toNat_eq
    simp
  clear_value vt
  subst hvt
  have hrax : (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc)))).setWidth 32 =
      BitVec.ofNat 32 st.numcells := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hrep.nc, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp
  have hqn : st.queue.size < 2 ^ 30 := by have := hsti.qle; have := hF.nm.nlt; omega
  by_cases hq : st.queue.size = 0
  · have hz : (BitVec.ofNat 32 st.queue.size == BitVec.zero 32) = true := by rw [hq]; rfl
    simp only [hz]
    sym =>
    kstep 1
    tactic =>
    refine .done _ (Or.inr ⟨rfl, hq, V, ⟨⟨hA.mach.rsp, hA.mach.df, hA.mach.rom⟩, hA.fr, hA.mem⟩,
      hrep, hsti.code, ?_, hcode', hrax⟩)
    have := hsti.budget
    have := Hex.GraphIso.Nauty.bcount_le st.ptn P.level P.n
    omega
  · have hz : (BitVec.ofNat 32 st.queue.size == BitVec.zero 32) = false := by
      rw [beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact hq (by simpa using this)
    simp only [hz]
    sym =>
    kstep 1
    tactic =>
    refine .done _ (Or.inl ⟨rfl, by omega, V, ⟨⟨hA.mach.rsp, hA.mach.df, hA.mach.rom⟩, hA.fr, hA.mem⟩,
      hrep, hsti, by omega, ⟨hregs.lab, hregs.ptn, hregs.level⟩, hcode, hrax⟩)

set_option maxHeartbeats 1000000 in
/-- `L40b4fa` (683) to the head or the finish, in `refineSgProg`. -/
theorem bot683_prog (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hA : At t P V s) (hrep : Rep P V st) (hsti : StI P st)
    (hregs : LoopRegs P s)
    (hcode : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 st.longcode)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 st.longcode) :
    Eventually (step1 refineSgProg.toExecutable)
      (BotOut t P st fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 683⟩ := by
  have hm := hA.mem
  have hrsp := hA.mach.rsp
  obtain ⟨F1, hF1⟩ := fr_load hm .s28
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  rename_i vx _
  have hvx : vx = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d) := by
    simp (config := { zetaDelta := true }) only [vx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
    rw [← Nat.xor_mod_two_pow]
  clear_value vx
  subst hvx
  have hA' : BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rsp.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 40)) =
      P.r - 184#64 + BitVec.ofNat 64 RSF.s28.off := by
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  rw [hA']
  have hm' := fr_store hm .s28 (BitVec.ofNat 64 (BitVec.ofNat 64
    (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toNat).toNat).toInt
  generalize hX : (BitVec.ofNat 64 (BitVec.ofNat 64
    (BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)).toNat).toNat).toInt = X at hm' ⊢
  refine bot686_prog t P st { V with fr := setF V.fr .s28 X } _ hF ⟨⟨hrsp, hA.mach.df, hA.mach.rom.1, hA.mach.rom.2.store hF1
      (Int.toBytes_length _ _) _⟩, frOk_s28 hA.fr _, hm'⟩ (rep_s28 hrep X) hsti
    ⟨hregs.lab, hregs.ptn, hregs.level⟩ ?_ ?_
  · show BitVec.ofInt 64 (setF V.fr .s28 X .s08) = _
    rw [setF_ne _ _ (by decide)]; exact hcode
  · show BitVec.ofInt 64 (setF V.fr .s28 X .s28) = _
    rw [setF_self, ← hX, BitVec.ofInt_toInt, ofNat_toNat_bv, ofNat_toNat_bv]

end

/-- **The loop's bottom test** in the sparse program. -/
theorem segBottom : SegBottom := by
  intro t P st V s k hF hk hsti
  rcases hk with ⟨rfl, hE⟩ | ⟨rfl, hE⟩
  · exact xfer (BotOut t P st) 683 (by omega) s fun {_} _ =>
      bot683_prog t P st V s hF hE.at_ hE.rep hsti hE.regs hE.code hE.rax
  · exact xfer (BotOut t P st) 686 (by omega) s fun {_} _ =>
      bot686_prog t P st V s hF hE.at_ hE.rep hsti hE.regs hE.code hE.code'

end Track4.Sp.Fn.RefineSg
