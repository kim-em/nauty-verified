import Track4.Sp.Fn.RefineSg.NtLTL

/-!
# `NtTailSeg`, part M: the replace (1122-1135)

`DELELEMENT(active, ACTIVE[bigpos])`, `ADDELEMENT(active, first)`, `ACTIVE[bigpos] = first`;
to the join (674).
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

section Replace
variable {n : Nat}

theorem lt_replace_none (first : Nat) (s : RefineSt n) : replace first false s none = s := rfl

theorem lt_replace_mem (first : Nat) (s : RefineSt n) (p : Nat) (h : s.active.mem first = true) :
    replace first false s (some p) = s := by
  simp [replace, h, Id.run] <;> rfl

theorem lt_replace_some (first : Nat) (s : RefineSt n) (p : Nat) (h : s.active.mem first = false) :
    replace first false s (some p) = { s with
      active := (s.active.erase s.queue[p]!).insert first, queue := s.queue.set! p first } := by
  simp [replace, h, Id.run] <;> rfl

end Replace

/-- The `active` words after the replace: `W1` at `q / 64`, then `first`'s bit. -/
abbrev ltAw (aw : Nat → BitVec 64) (q first : Nat) (W1 : BitVec 64) : Nat → BitVec 64 :=
  fun w => if w = first / 64 then
    (fun w => if w = q / 64 then W1 else aw w) (first / 64) ||| bitAt (first % 64)
  else (fun w => if w = q / 64 then W1 else aw w) w

theorem NlE.repl {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {s : RefineSt P.n}
    {V : BV} {m : MachineData} (h : NlE t P T i s V m) {p first : Nat} (hp : p < s.queue.size)
    (hf : first < P.n) (W1 : BitVec 64)
    (hW : W1 = ~~~bitAt (s.queue[p]! % 64) &&& V.aw (s.queue[p]! / 64))
    (m' : MachineData)
    (hmem : m'.dmem =⋆ Body P { V with aw := ltAw V.aw s.queue[p]! first W1, w2 := upd V.w2 p (first : Int) })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) (h11 : m'.regs.r11 = m.regs.r11) :
    NlE t P T i { s with active := (s.active.erase s.queue[p]!).insert first, queue := s.queue.set! p first }
      { V with aw := ltAw V.aw s.queue[p]! first W1, w2 := upd V.w2 p (first : Int) } m' := by
  have hD := h.cm
  have hA1 := pk_setRep_erase hD.rep.act W1 hW
  refine ⟨⟨⟨⟨by rw [hrsp]; exact hD.at_.mach.rsp, by rw [hdf]; exact hD.at_.mach.df,
      ⟨by rw [hrom]; exact hD.at_.mach.rom.1, hab⟩⟩, hD.at_.fr, hmem⟩,
    ⟨hD.rep.lab, hD.rep.ptn, hD.rep.nc, lt_aw_insert hA1 hf, hD.rep.starts, ?_, ?_,
      ⟨hD.rep.marks.st1, hD.rep.marks.st2, hD.rep.marks.mk1, hD.rep.marks.mk2, hD.rep.marks.hits⟩,
      hD.rep.ptnSmall⟩,
    hD.hits, hD.code, hD.lc, hD.cells, hD.s74, hD.s18, hD.s30, hD.s40,
    by rw [h15]; exact hD.lab, by rw [hbx]; exact hD.hitsp, by rw [h12]; exact hD.level⟩,
    by rw [h11]; exact h.r11, h.s10⟩
  · intro j hj
    replace hj : j < s.queue.size := by simpa using hj
    show upd V.w2 p (first : Int) j = ((s.queue.set! p first)[j]! : Int)
    by_cases e : j = p
    · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ hp]
    · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact hD.rep.queue j hj
  · show BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 (s.queue.set! p first).size
    rw [hD.rep.nactive]; simp

/-- **At 1132**: the replace's registers set up. -/
structure K1132 (t : MachineData) (P : RP) (T : Array Nat) (i first : Nat) (s : RefineSt P.n)
    (p : Nat) (V : BV) (m : MachineData) : Prop where
  ne : NlE t P T i s V m
  r10 : m.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  rsi : m.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64)
  rdi : m.regs.rdi.toBitVec = bitAt (first % 64)
  rcx : m.regs.rcx.toBitVec = cellAddr 4 P.p2 p
  r14 : m.regs.r14.toBitVec = P.pact
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 (s.queue[p]! / 64)
  rdx : m.regs.rdx.toBitVec = ~~~bitAt (s.queue[p]! % 64)

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 16000000 in
/-- **1122-1131**. -/
theorem lt_1122 (t : MachineData) (P : RP) (T : Array Nat) (i first : Nat) (s : RefineSt P.n)
    (p : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hK : K1122 t P T i first s p V m) (hfn : first < P.n) (hp : p < s.queue.size)
    (hqn : s.queue.size ≤ P.n) (hqe : s.queue[p]! < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf 1132 ∧ K1132 t P T i first s p V m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1122⟩ := by
  have hE := hK.ne
  have hD := hE.cm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have h40 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s40.width (V.fr .s40))) = P.p2 := by
    rw [show RSF.s40.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.s40
  obtain ⟨Fa, ha⟩ := pk_pact_load hm
  have epa : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr P.pact))) = P.pact := by
    rw [ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
  have hpc : p < P.c2 := by have := hF.c2; omega
  obtain ⟨Fq, hFq⟩ := w2_load hm hpc
  have hqv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w2 p))) = BitVec.ofNat 32 s.queue[p]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.queue p hp, BitVec.ofInt_natCast]
  have hcp : m.regs.rax.toBitVec = m.regs.rax.toBitVec := rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s40).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h40]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [epa]
  refine pk_ckpt fun s1 hs1 => ?_
  have hrcx1 : s1.regs.rcx.toBitVec = cellAddr 4 P.p2 p := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hK.r14, BitVec.ofInt_toInt]
    first
      | (rw [toInt_ofNat64 (by omega), cellAddr,
          show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
          show ((p : Int) * ((4 : Nat) : Int)) = ((4 * p : Nat) : Int) by
            rw [Int.natCast_mul, Int.mul_comm], BitVec.ofInt_natCast])
      | (rw [lt_mul4]; rfl)
  have hr141 : s1.regs.r14.toBitVec = P.pact := by subst hs1; rfl
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r11 = m.regs.r11 ∧ s1.regs.r10 = m.regs.r10 ∧ s1.regs.rsi = m.regs.rsi ∧
      s1.regs.rdi = m.regs.rdi := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := e1
  rw [← e4] at hFq hm hab
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFq ?_
    kaddr; first | exact hrcx1 | exact hrcx1.symm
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
      | exact lt_and63 _ _ rfl
      | exact lt_and63 _ _ (by simp [pk_sw32, Track4.Fn.RefineP.pk_sw3264])
  have hrax2 : s2.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 s.queue[p]! := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = s1.dmem ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.rbx = m.regs.rbx ∧
      s2.regs.r11 = m.regs.r11 ∧ s2.regs.r10 = m.regs.r10 ∧ s2.regs.rsi = m.regs.rsi ∧
      s2.regs.rdi = m.regs.rdi ∧ s2.regs.rcx = s1.regs.rcx ∧ s2.regs.r14 = s1.regs.r14 := by
    subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e7, e8, e9, e10, e11, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := f1
  rw [← f4] at hm hab
  refine lt_rom1128 _ (s.queue[p]! % 64) (Nat.mod_lt _ (by decide))
    (by rw [f3]; exact hD.at_.mach.rom.1) hab hrdx2 ?_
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
      s3.regs.r15 = m.regs.r15 ∧ s3.regs.r12 = m.regs.r12 ∧ s3.regs.rbx = m.regs.rbx ∧
      s3.regs.r11 = m.regs.r11 ∧ s3.regs.r10 = m.regs.r10 ∧ s3.regs.rsi = m.regs.rsi ∧
      s3.regs.rdi = m.regs.rdi ∧ s3.regs.rcx = s1.regs.rcx ∧ s3.regs.r14 = s1.regs.r14 := by
    subst hs3; exact ⟨f1, f2, f3, rfl, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := g1
  exact .done _ ⟨rfl, hE.mv (by rw [g4, f4, e4]) g3 g1 g2 g5 g7 g8 g6,
    by rw [g9]; exact hK.r10, by rw [g10]; exact hK.rsi, by rw [g11]; exact hK.rdi,
    by rw [g12]; exact hrcx1, by rw [g13]; exact hr141, hrax3, hrdx3⟩

set_option maxHeartbeats 16000000 in
/-- **1132-1135**. -/
theorem lt_1132 (t : MachineData) (P : RP) (T : Array Nat) (i first : Nat) (s : RefineSt P.n)
    (p : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hK : K1132 t P T i first s p V m) (hfn : first < P.n) (hp : p < s.queue.size)
    (hqn : s.queue.size ≤ P.n) (hqe : s.queue[p]! < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V', m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧
        NlE t P T i { s with active := (s.active.erase s.queue[p]!).insert first, queue := s.queue.set! p first } V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1132⟩ := by
  have hE := hK.ne
  have hD := hE.cm
  have hm := hD.at_.mem
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hpc : p < P.c2 := by have := hF.c2; omega
  have hq64 : s.queue[p]! / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fw, hw⟩ := aw_load hm hq64
  have hr14 := hK.r14
  have hrax3 := hK.rax
  have hrdx3 := hK.rdx
  have h0 : BitVec.ofInt 64 (Int64.toInt 0) = 0#64 := rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw ?_
    kaddr
    rw [hr14, hrax3, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hw ?_
    kaddr
    rw [hr14, hrax3, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hAa : m.regs.r14.toBitVec + BitVec.ofInt 64 (m.regs.rax.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (s.queue[p]! / 64) := by
    rw [hr14, hrax3, pk_idx8 (by omega)]
  have hX8 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V.aw (s.queue[p]! / 64)))) =
      V.aw (s.queue[p]! / 64) := by rw [Track4.words, pk_word]
  simp only [hAa, hX8, hrdx3]
  have hW1 : V.aw (s.queue[p]! / 64) &&& ~~~bitAt (s.queue[p]! % 64) =
      ~~~bitAt (s.queue[p]! % 64) &&& V.aw (s.queue[p]! / 64) := BitVec.and_comm _ _
  generalize hWd : V.aw (s.queue[p]! / 64) &&& ~~~bitAt (s.queue[p]! % 64) = W1
  rw [hW1] at hWd
  have hm2 := aw_store hm hq64 W1
  have hab2 := hab.store hw (Int.toBytes_length _ _) W1.toInt
  generalize Mem.storeInt m.dmem (cellAddr 8 P.pact (s.queue[p]! / 64)) 8 W1.toInt = dm2
    at hm2 hab2 ⊢
  obtain ⟨V2, hV2, hm2'⟩ : ∃ V2, V2 = _ ∧ Body P V2 dm2 := ⟨_, rfl, hm2⟩
  clear hm2
  have hfM : first / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fv, hv⟩ := aw_load hm2' hfM
  have hrsi3 := hK.rsi
  have hrdi3 := hK.rdi
  have hrsi0 : cellAddr 8 P.pact (first / 64) =
      m.regs.rsi.toBitVec + BitVec.ofInt 64 (Int64.toInt 0) := by rw [hrsi3, h0, BitVec.add_zero]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hv ?_
    kaddr
    first | exact hrsi0 | exact hrsi0.symm | exact hrsi3.symm | exact hrsi3
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hv ?_
    kaddr
    first | exact hrsi0 | exact hrsi0.symm | exact hrsi3.symm | exact hrsi3
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hY8 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V2.aw (first / 64)))) =
      V2.aw (first / 64) := by rw [Track4.words, pk_word]
  simp only [hrsi3, hY8, hrdi3, h0, BitVec.add_zero]
  have hm3 := aw_store hm2' hfM (V2.aw (first / 64) ||| bitAt (first % 64))
  have hab3 := hab2.store hv (Int.toBytes_length _ _) (V2.aw (first / 64) ||| bitAt (first % 64)).toInt
  generalize Mem.storeInt dm2 (cellAddr 8 P.pact (first / 64)) 8
    (V2.aw (first / 64) ||| bitAt (first % 64)).toInt = dm3 at hm3 hab3 ⊢
  obtain ⟨V3, hV3, hm3'⟩ : ∃ V3, V3 = _ ∧ Body P V3 dm3 := ⟨_, rfl, hm3⟩
  clear hm3
  have hrcx3 := hK.rcx
  have hrcx0 : cellAddr 4 P.p2 p = m.regs.rcx.toBitVec + BitVec.ofInt 64 (Int64.toInt 0) := by
    rw [hrcx3, h0, BitVec.add_zero]
  obtain ⟨Fq3, hFq3⟩ := w2_load hm3' hpc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFq3 ?_
    kaddr; first | exact hrcx0 | exact hrcx0.symm | exact hrcx3.symm | exact hrcx3
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm4
  have hX' : dm4 = Mem.storeInt dm3 (cellAddr 4 P.p2 p) 4 (first : Int) := by
    rw [← hX]; congr 1
    · kaddr; first | exact hrcx0.symm | exact hrcx0 | exact hrcx3 | exact hrcx3.symm
    · exact lt_st32 (by omega) _ hK.r10
  clear hX
  obtain ⟨hm4, hab4⟩ := bw2_st hm3' hab3 hpc hX'.symm rfl
  sym =>
  kstep 1
  tactic =>
  subst hV2 hV3
  refine .done _ ⟨{ V with aw := ltAw V.aw s.queue[p]! first W1, w2 := upd V.w2 p (first : Int) },
    rfl, ?_⟩
  exact hE.repl hp hfn W1 hWd.symm _ hm4 hab4 rfl rfl rfl rfl rfl rfl rfl

end
end Track4.Sp.Fn.RefineSg
