import Track4.Sp.Fn.RefineSg.DistCTH

/-!
# `TailSeg`, part K: the replace (1487-1506)

`MASH(bigpos)`, `DELELEMENT(active, ACTIVE[bigpos])`, `ADDELEMENT(active, first)`,
`ACTIVE[bigpos] = first`, `r13d = last`; back to 226.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (replace)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The `active` words after the replace: `w1` at `q / 64`, then `first`'s bit. -/
abbrev awRepl (aw : Nat → BitVec 64) (q first : Nat) (W1 : BitVec 64) : Nat → BitVec 64 :=
  fun w => if w = first / 64 then
    (fun w => if w = q / 64 then W1 else aw w) (first / 64) ||| bitAt (first % 64)
  else (fun w => if w = q / 64 then W1 else aw w) w

/-- The body values after the replace. -/
abbrev bvRepl (V : BV) (p first q : Nat) (y : Int) (W1 : BitVec 64) : BV :=
  { V with fr := setF V.fr .s08 y, aw := awRepl V.aw q first W1, w2 := upd V.w2 p (first : Int) }

theorem DM.repl {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P s V m) {p first : Nat} (hp : p < s.queue.size) (hq : s.queue[p]! < P.n)
    (hf : first < P.n) (y : Int) (hy : BitVec.ofInt 64 y = BitVec.ofNat 64 (mash s.longcode p))
    (W1 : BitVec 64) (hW : W1 = ~~~bitAt (s.queue[p]! % 64) &&& V.aw (s.queue[p]! / 64))
    (m' : MachineData) (hmem : m'.dmem =⋆ Body P (bvRepl V p first s.queue[p]! y W1))
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DM t P { s.hash p with
      active := (s.active.erase s.queue[p]!).insert first, queue := s.queue.set! p first }
      (bvRepl V p first s.queue[p]! y W1) m' := by
  have k8 : ∀ g, g ≠ RSF.s08 → setF V.fr .s08 y g = V.fr g := fun g hg => setF_ne _ _ hg
  have hA1 := pk_setRep_erase h.rep.act W1 hW
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, pk_frOk h.at_.fr .s08 y (by decide), hmem⟩,
    ⟨h.rep.lab, h.rep.ptn, h.rep.nc, dt_aw_insert hA1 hf, h.rep.starts, ?_, ?_,
      ⟨h.rep.marks.st1, h.rep.marks.st2, h.rep.marks.mk1, h.rep.marks.mk2, h.rep.marks.hits⟩,
      h.rep.ptnSmall⟩,
    h.hits, ?_, ?_, by rw [h12]; exact h.lab, by rw [h15]; exact h.act, by rw [h8]; exact h.level,
    by rw [hcx]; exact h.hitsp, ?_, ?_⟩
  · intro i hi
    replace hi : i < s.queue.size := by simpa using hi
    show upd V.w2 p (first : Int) i = ((s.queue.set! p first)[i]! : Int)
    by_cases e : i = p
    · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ hp]
    · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.rep.queue i hi
  · show BitVec.ofInt 32 (setF V.fr .s08 y .s24) = BitVec.ofNat 32 (s.queue.set! p first).size
    rw [k8 _ (by decide), h.rep.nactive]; simp
  · show BitVec.ofInt 64 (setF V.fr .s08 y .s08) = _; rw [setF_self]; exact hy
  · exact Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide)
  · show BitVec.ofInt 64 (setF V.fr .s08 y .s18) = _; rw [k8 _ (by decide)]; exact h.s18
  · show BitVec.ofInt 64 (setF V.fr .s08 y .s30) = _; rw [k8 _ (by decide)]; exact h.s30

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 16000000 in
/-- **1487-1506**. -/
theorem dt_1487 (t : MachineData) (P : RP) (first last : Nat) (s : RefineSt P.n) (p : Nat)
    (V : BV) (m : MachineData) (hF : Fixed t P)
    (hJ : J1487 t P first last s p V m) (hfn : first < P.n) (hp : p < s.queue.size)
    (hqn : s.queue.size ≤ P.n) (hqe : s.queue[p]! < P.n) (hmf : s.active.mem first = false) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 226 1555) ∧ ∃ V',
        DM t P (replace first true s (some p)) V' m'.data ∧
        m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last)
      ⟨m, refineSgProg.toExecutable.addrOf 1487⟩ := by
  have hD := hJ.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 s.longcode := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.code
  have h30 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s30.width (V.fr .s30))) = P.p2 := by
    rw [show RSF.s30.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.s30
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s08).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h08]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s30).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h30]
  sym =>
  kstep 4
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 p := by
    subst hs1
    have hx : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbp.toNat) = BitVec.ofNat 64 p := by
      show BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbp.toBitVec.toNat) = _
      rw [BitVec.ofNat_toNat, hJ.rbp]; exact pk_sext (by omega)
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hx]
  have hrdx1 : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (mash s.longcode p) := by
    subst hs1
    have hx : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbp.toNat) = BitVec.ofNat 64 p := by
      show BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbp.toBitVec.toNat) = _
      rw [BitVec.ofNat_toNat, hJ.rbp]; exact pk_sext (by omega)
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hx]
    first
      | (with_reducible exact pk_mash_bv _ _ hD.lc (by omega))
      | (rw [BitVec.add_comm]; with_reducible exact pk_mash_bv _ _ hD.lc (by omega))
  have hr101 : s1.regs.r10.toBitVec = cellAddr 4 P.p2 p := by
    subst hs1
    have hx : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbp.toNat) = BitVec.ofNat 64 p := by
      show BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbp.toBitVec.toNat) = _
      rw [BitVec.ofNat_toNat, hJ.rbp]; exact pk_sext (by omega)
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hx, BitVec.ofInt_toInt]
    rw [toInt_ofNat64 (by omega), cellAddr,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show ((p : Int) * ((4 : Nat) : Int)) = ((4 * p : Nat) : Int) by
        rw [Int.natCast_mul, Int.mul_comm], BitVec.ofInt_natCast]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbp = m.regs.rbp ∧
      s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.rsi = m.regs.rsi ∧
      s1.regs.rdi = m.regs.rdi := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e1
  rw [← e4] at hm hab
  -- 1494: slot 0x08 = MASH(longcode, p)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s08).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX
    (by kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  generalize hY : s1.regs.rdx.toBitVec.toInt = y at hm1
  have hy : BitVec.ofInt 64 y = BitVec.ofNat 64 (mash s.longcode p) := by
    rw [← hY, BitVec.ofInt_toInt, hrdx1]
  clear hY
  obtain ⟨V1, hV1, hm1'⟩ : ∃ V1, V1 = { V with fr := setF V.fr .s08 y } ∧ Body P V1 dm1 :=
    ⟨_, rfl, hm1⟩
  clear hm1
  -- 1495: edx = ACTIVE[p]
  have hpc : p < P.c2 := by have := hF.c2; omega
  obtain ⟨Fq, hFq⟩ := w2_load hm1' hpc
  have hqv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V1.w2 p))) = BitVec.ofNat 32 s.queue[p]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hV1]
    show BitVec.ofInt 32 (V.w2 p) = _
    rw [hD.rep.queue p hp, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFq ?_
    kaddr; first | exact hr101 | exact hr101.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hqv]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hrdx2 : s2.regs.rdx.toBitVec = BitVec.ofNat 64 (s.queue[p]! % 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    first
      | exact dt_and63 _ _ rfl
      | exact dt_and63 _ _ (by simp [pk_sw32, Track4.Fn.RefineP.pk_sw3264])
  have hrax2 : s2.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 s.queue[p]! := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm1 ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧
      s2.regs.r8 = m.regs.r8 ∧ s2.regs.rcx = m.regs.rcx ∧ s2.regs.rbp = m.regs.rbp ∧
      s2.regs.r13 = m.regs.r13 ∧ s2.regs.r14 = m.regs.r14 ∧ s2.regs.rsi = m.regs.rsi ∧
      s2.regs.rdi = m.regs.rdi ∧ s2.regs.r10 = s1.regs.r10 := by
    subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e7, e8, e9, e10, e11, e12, e13, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ := f1
  rw [← f4] at hm1' hab1
  refine dt_rom1498 _ (s.queue[p]! % 64) (Nat.mod_lt _ (by decide))
    (by rw [f3]; exact hD.at_.mach.rom.1) hab1 hrdx2 ?_
  -- 1499-1502: active[q / 64] &= ~bit
  sym =>
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s3 hs3 => ?_
  have hrax3 : s3.regs.rax.toBitVec = BitVec.ofNat 64 (s.queue[p]! / 64) := by
    subst hs3
    simp (config := { zetaDelta := true }) only [pk_lo32, hrax2,
      pk_sar6 (show s.queue[p]! < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show s.queue[p]! / 64 < 2147483648 by omega)]
  have hrdx3 : s3.regs.rdx.toBitVec = ~~~bitAt (s.queue[p]! % 64) := by
    subst hs3
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have g1 : s3.regs.rsp = m.regs.rsp ∧ s3.df = m.df ∧ s3.rom = m.rom ∧ s3.dmem = s2.dmem ∧
      s3.regs.r15 = m.regs.r15 ∧ s3.regs.r12 = m.regs.r12 ∧
      s3.regs.r8 = m.regs.r8 ∧ s3.regs.rcx = m.regs.rcx ∧ s3.regs.rbp = m.regs.rbp ∧
      s3.regs.r13 = m.regs.r13 ∧ s3.regs.r14 = m.regs.r14 ∧ s3.regs.rsi = m.regs.rsi ∧
      s3.regs.rdi = m.regs.rdi ∧ s3.regs.r10 = s1.regs.r10 := by
    subst hs3; exact ⟨f1, f2, f3, rfl, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := g1
  rw [← g4] at hm1' hab1
  have hq64 : s.queue[p]! / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fa, ha⟩ := aw_load hm1' hq64
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [g5, hD.act, hrax3, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [g5, hD.act, hrax3, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hAa : s3.regs.r15.toBitVec + BitVec.ofInt 64 (s3.regs.rax.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (s.queue[p]! / 64) := by
    rw [g5, hD.act, hrax3, pk_idx8 (by omega)]
  have hX8 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V1.aw (s.queue[p]! / 64)))) =
      V1.aw (s.queue[p]! / 64) := by rw [Track4.words, pk_word]
  simp only [hAa, hX8, hrdx3]
  generalize hW : (V1.aw (s.queue[p]! / 64) &&& ~~~bitAt (s.queue[p]! % 64)) = W1
  have hW' : W1 = ~~~bitAt (s.queue[p]! % 64) &&& V.aw (s.queue[p]! / 64) := by
    subst hW hV1; exact BitVec.and_comm _ _
  have hm2 := aw_store hm1' hq64 W1
  have hab2 := hab1.store ha (Int.toBytes_length _ _) W1.toInt
  generalize Mem.storeInt s3.dmem (cellAddr 8 P.pact (s.queue[p]! / 64)) 8 W1.toInt = dm2 at hm2 hab2 ⊢
  obtain ⟨V2, hV2, hm2'⟩ : ∃ V2, V2 = { V1 with
      aw := fun w => if w = s.queue[p]! / 64 then W1 else V1.aw w } ∧ Body P V2 dm2 :=
    ⟨_, rfl, hm2⟩
  clear hm2
  -- 1503: active[first / 64] |= bit
  have hf64 : first / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fb, hb⟩ := aw_load hm2' hf64
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hb ?_
    kaddr
    first | (rw [g12, hJ.rsi]) | (rw [g12, hJ.rsi]; rfl) | (simp only [g12, hJ.rsi])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hb ?_
    kaddr
    first | (rw [g12, hJ.rsi]) | (rw [g12, hJ.rsi]; rfl) | (simp only [g12, hJ.rsi])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  simp only [Track4.words, pk_word, g13, hJ.rdi, g12, hJ.rsi,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
  try rw [BitVec.or_comm (bitAt (first % 64))]
  have hm3 := aw_store hm2' hf64 (V2.aw (first / 64) ||| bitAt (first % 64))
  have hab3 := hab2.store hb (Int.toBytes_length _ _) (V2.aw (first / 64) ||| bitAt (first % 64)).toInt
  generalize Mem.storeInt dm2 (cellAddr 8 P.pact (first / 64)) 8
    (V2.aw (first / 64) ||| bitAt (first % 64)).toInt = dm3 at hm3 hab3 ⊢
  obtain ⟨V3, hV3, hm3'⟩ : ∃ V3, V3 = { V2 with
      aw := fun w => if w = first / 64 then V2.aw (first / 64) ||| bitAt (first % 64) else V2.aw w } ∧
      Body P V3 dm3 := ⟨_, rfl, hm3⟩
  clear hm3
  -- 1504: ACTIVE[p] = first
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm3' hpc).choose_spec ?_
    kaddr; first | (rw [g14, hr101]) | (rw [g14, hr101]; rfl) | (simp only [g14, hr101])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm4
  have hX' : dm4 = Mem.storeInt dm3 (cellAddr 4 P.p2 p) 4 (first : Int) := by
    rw [← hX]; congr 1
    · kaddr; first | (rw [g14, hr101]) | (rw [g14, hr101]; rfl) | (simp only [g14, hr101])
    · rw [g10]; exact st32_val (by omega) _ hJ.r13
  clear hX
  obtain ⟨hm4, hab4⟩ := bw2_st hm3' hab3 hpc hX'.symm rfl
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s4 hs4 => ?_
  have h13 : s4.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last := by
    subst hs4
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264, g11, hJ.r14]
  have k1 : s4.regs.rsp = m.regs.rsp ∧ s4.df = m.df ∧ s4.rom = m.rom ∧ s4.dmem = dm4 ∧
      s4.regs.r15 = m.regs.r15 ∧ s4.regs.r12 = m.regs.r12 ∧
      s4.regs.r8 = m.regs.r8 ∧ s4.regs.rcx = m.regs.rcx := by
    subst hs4; exact ⟨g1, g2, g3, rfl, g5, g6, g7, g8⟩
  clear hs4
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := k1
  rw [← k4] at hm4 hab4
  subst hV3 hV2 hV1
  have hdm := hD.repl hp hqe hfn y hy W1 hW' s4 hm4 hab4 k3 k1 k2 k6 k5 k7 k8
  rw [dt_replace_some first s p hmf]
  exact .done _ ⟨rfl, _, hdm, h13⟩

end
end Track4.Sp.Fn.RefineSg
