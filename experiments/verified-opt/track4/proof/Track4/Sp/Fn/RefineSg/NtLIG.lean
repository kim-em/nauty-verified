import Track4.Sp.Fn.RefineSg.NtLIF

/-!
# `refine_sg`'s cell loop, `NtInsSeg` part G: the push (669-673, 736-747)

`ni_669`: `first` queued (`ADDELEMENT` with the word already loaded); `ni_736`: `v2` queued. Both
to the join (674).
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

/-- `NlE` after the push of `x` (the stores to slot `0x24`, the word, `ACTIVE[nactive]`). -/
theorem ni_push_nle {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {s : RefineSt P.n}
    {first v2 : Nat} {V : BV} {m : MachineData} (hD : ID t P T i s first v2 V m) {x : Nat}
    (hx : x < P.n) (y : Int) (hy : BitVec.ofInt 32 y = BitVec.ofNat 32 (s.queue.size + 1))
    (m' : MachineData)
    (hmem : m'.dmem =⋆ Body P { V with fr := setF V.fr .s24 y, w2 := upd V.w2 s.queue.size (x : Int), aw := fun w => if w = x / 64 then V.aw (x / 64) ||| bitAt (x % 64) else V.aw w })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) (h11 : m'.regs.r11 = m.regs.r11) :
    NlE t P T i (s.push x) { V with fr := setF V.fr .s24 y, w2 := upd V.w2 s.queue.size (x : Int), aw := fun w => if w = x / 64 then V.aw (x / 64) ||| bitAt (x % 64) else V.aw w } m' := by
  have hC := hD.cm
  refine ⟨hC.re (V' := { V with fr := setF V.fr .s24 y, w2 := upd V.w2 s.queue.size (x : Int), aw := fun w => if w = x / 64 then V.aw (x / 64) ||| bitAt (x % 64) else V.aw w }) (b' := s.push x) hmem hab hrom hrsp hdf h12 h15 hbx (pk_frOk hC.at_.fr .s24 y (by decide))
    (ni_rep_push hC.rep hx y hy) rfl rfl rfl ?_ hC.lc
    (setF_ne (f := RSF.s24) (g := RSF.s74) V.fr y (by decide))
    (setF_ne (f := RSF.s24) (g := RSF.s18) V.fr y (by decide))
    (setF_ne (f := RSF.s24) (g := RSF.s30) V.fr y (by decide))
    (setF_ne (f := RSF.s24) (g := RSF.s40) V.fr y (by decide)),
    by rw [h11]; exact hD.r11, ?_⟩
  · show BitVec.ofInt 64 (setF V.fr .s24 y .s08) = _
    rw [setF_ne _ _ (by decide)]; exact hC.code
  · show BitVec.ofInt 64 (setF V.fr .s24 y .s10) = _
    rw [setF_ne _ _ (by decide)]; exact hD.s10

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **669-673**: `first` queued. -/
theorem ni_669 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hD : ID t P T i s first v2 V m) (hfn : first < P.n) (hq : s.queue.size < P.n)
    (hcx : m.regs.rcx.toBitVec = cellAddr 8 P.pact (first / 64))
    (hdx : m.regs.rdx.toBitVec = V.aw (first / 64))
    (hsi : m.regs.rsi.toBitVec = bitAt (first % 64)) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧ ∃ V',
        NlE t P T i (s.push first) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 669⟩ := by
  have hC := hD.cm
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hiM : first / 64 < P.M := by have := hF.nm.nM; omega
  have hqc : s.queue.size < P.c2 := by have := hF.c2; omega
  have hax : m.regs.rax.toBitVec = cellAddr 4 P.p2 s.queue.size := by rw [hD.rax]; rfl
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hdx1 : s1.regs.rdx.toBitVec = V.aw (first / 64) ||| bitAt (first % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdx, hsi]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r11 = m.regs.r11 ∧ s1.regs.rax = m.regs.rax ∧ s1.regs.rcx = m.regs.rcx ∧
      s1.regs.rdi = m.regs.rdi ∧ s1.regs.r8 = m.regs.r8 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := e1
  rw [← e4] at hm hab
  have hy : BitVec.ofInt 32 (BitVec.ofNat 32 s1.regs.r8.toNat).toInt =
      BitVec.ofNat 32 (s.queue.size + 1) := by
    rw [BitVec.ofInt_toInt, pk_lo32, e12]; exact hD.r8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s24).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s24 hX
    (by (try kaddr); rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨Fa, ha⟩ : ∃ F, dm1 =⋆ Eq ((Int.toBytes 8 (Track4.words V.aw (first / 64))).At
      (cellAddr 8 P.pact (first / 64))) ⋆ F := aw_load hm1 hiM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    simp only [e10, hcx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  have hX' : dm2 = Mem.storeInt dm1 (cellAddr 8 P.pact (first / 64)) 8
      (V.aw (first / 64) ||| bitAt (first % 64)).toInt := by
    rw [← hX]; congr 1
    · kaddr
      simp only [e10, hcx]
    · rw [hdx1]
  clear hX
  have hm2 := aw_store hm1 hiM (V.aw (first / 64) ||| bitAt (first % 64))
  have hab2 := hab1.store ha (Int.toBytes_length _ _) (V.aw (first / 64) ||| bitAt (first % 64)).toInt
  rw [← hX'] at hm2 hab2
  clear hX'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm2 hqc).choose_spec ?_
    kaddr
    simp only [e9, hax]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.p2 s.queue.size) 4 (first : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [e9, hax]
    · exact st32_val (by omega) _ (by rw [e11]; exact hD.rdi)
  clear hX
  obtain ⟨hm3, hab3⟩ := bw2_st hm2 hab2 hqc hX'.symm rfl
  refine pk_ckpt fun s3 hs3 => ?_
  have hE := ni_push_nle hD hfn _ hy s3 (by subst hs3; exact hm3) (by subst hs3; exact hab3)
    (by subst hs3; exact e3) (by subst hs3; exact e1) (by subst hs3; exact e2)
    (by subst hs3; exact e6) (by subst hs3; exact e5) (by subst hs3; exact e7)
    (by subst hs3; exact e8)
  clear hs3
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, _, hE⟩

set_option maxHeartbeats 12000000 in
/-- **736-747**: `v2` queued. -/
theorem ni_736 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hD : ID t P T i s first v2 V m) (hv2 : v2 < P.n) (hq : s.queue.size < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧ ∃ V',
        NlE t P T i (s.push v2) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 736⟩ := by
  have hC := hD.cm
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hiM : v2 / 64 < P.M := by have := hF.nm.nM; omega
  have hqc : s.queue.size < P.c2 := by have := hF.c2; omega
  have hax : m.regs.rax.toBitVec = cellAddr 4 P.p2 s.queue.size := by rw [hD.rax]; rfl
  have hy : BitVec.ofInt 32 (BitVec.ofNat 32 m.regs.r8.toNat).toInt =
      BitVec.ofNat 32 (s.queue.size + 1) := by
    rw [BitVec.ofInt_toInt, pk_lo32]; exact hD.r8
  obtain ⟨Fp, hFp⟩ := pk_pact_load hm
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s24).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s24 hX
    (by (try kaddr); rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
  clear hX
  sym =>
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdx : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (v2 / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_lo32, hD.r14,
      pk_sar6 (show v2 < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show v2 / 64 < 2147483648 by omega)]
  have hrcx : s1.regs.rcx.toBitVec = BitVec.ofNat 64 (v2 % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact ni_and63 v2 _ hD.r14
  have hrdi : s1.regs.rdi.toBitVec = P.pact := by subst hs1; rfl
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = dm1 ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r11 = m.regs.r11 ∧ s1.regs.rax = m.regs.rax ∧ s1.regs.r14 = m.regs.r14 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := e1
  rw [← e4] at hm1 hab1
  refine ni_rom744 _ (v2 % 64) (Nat.mod_lt _ (by decide))
    (by rw [e3]; exact hC.at_.mach.rom.1) hab1 hrcx ?_
  obtain ⟨Fa, ha⟩ : ∃ F, s1.dmem =⋆ Eq ((Int.toBytes 8 (Track4.words V.aw (v2 / 64))).At
      (cellAddr 8 P.pact (v2 / 64))) ⋆ F := aw_load hm1 hiM
  have hAa : s1.regs.rdi.toBitVec + BitVec.ofInt 64 (s1.regs.rdx.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (v2 / 64) := by
    rw [hrdi, hrdx, pk_idx8 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [hrdi, hrdx, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [hrdi, hrdx, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hV8 : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V.aw (v2 / 64)))) |||
      bitAt (v2 % 64)) = V.aw (v2 / 64) ||| bitAt (v2 % 64) := by
    rw [Track4.words, pk_word]
  rw [hAa, hV8]
  have hm2 := aw_store hm1 hiM (V.aw (v2 / 64) ||| bitAt (v2 % 64))
  have hab2 := hab1.store ha (Int.toBytes_length _ _) (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt
  generalize Mem.storeInt s1.dmem (cellAddr 8 P.pact (v2 / 64)) 8
    (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt = dm2 at hm2 hab2 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm2 hqc).choose_spec ?_
    kaddr
    simp only [e9, hax]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.p2 s.queue.size) 4 (v2 : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [e9, hax]
    · exact st32_val (by omega) _ (by rw [e10]; exact hD.r14)
  clear hX
  obtain ⟨hm3, hab3⟩ := bw2_st hm2 hab2 hqc hX'.symm rfl
  refine pk_ckpt fun s3 hs3 => ?_
  have hE := ni_push_nle hD hv2 _ hy s3 (by subst hs3; exact hm3) (by subst hs3; exact hab3)
    (by subst hs3; exact e3) (by subst hs3; exact e1) (by subst hs3; exact e2)
    (by subst hs3; exact e6) (by subst hs3; exact e5) (by subst hs3; exact e7)
    (by subst hs3; exact e8)
  clear hs3
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, _, hE⟩

end

end Track4.Sp.Fn.RefineSg
