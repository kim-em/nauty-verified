import Track4.Sp.Fn.RefineSg.NtLIH

/-!
# `refine_sg`'s cell loop, `NtInsSeg` part E: the install (640-654)

`ni_640`: `++*numcells`, `ptn[v2 - 1] := level` (the model `nlIns`), `rax = &ACTIVE[nactive]`,
`r8d = nactive + 1`, `edi = first`, `r9d = v2 - first`; to 998 (more fragments) or 655.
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

theorem ni_bytes32 (x : Int) : Int.toBytes 4 ((BitVec.ofInt 32 x).toInt) = Int.toBytes 4 x := by
  rw [← Int.toBytes_emod 4 ((BitVec.ofInt 32 x).toInt), ← Int.toBytes_emod 4 x]
  congr 1
  rw [BitVec.toInt_ofInt]
  simp only [Int.take]
  exact Int.bmod_emod

theorem ni_sub32 {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ni_lv32 {P : RP} (r : UInt64) (h : r.toBitVec = BitVec.ofNat 64 P.level)
    (hl : P.level < 2 ^ 31) : r.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- `store_sep` for a state whose memory is `m` up to defeq. -/
theorem ni_store_sep {m : Mem 64} (s : MachineData) (addr : BitVec 64) (w : Width) (v : w.type)
    (ret : MachineData → Effects) (bs : List UInt8) (R : Mem 64 → Prop) (hd : s.dmem = m)
    (h_mem : m =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    MachineData.store s addr v ret =
      Kraken.require_access Kraken.Effects.require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret { s with dmem := Mem.storeInt m addr w.bytes v.toInt }) := by
  subst hd; exact store_sep s addr w v ret bs R h_mem h_len

theorem ni_rep_nc {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) :
    Rep P { V with nc := V.nc + 1 } { s with numcells := s.numcells + 1 } := by
  refine ⟨h.lab, h.ptn, ?_, h.act, h.starts, h.queue, h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩
  show V.nc + 1 = ((s.numcells + 1 : Nat) : Int)
  rw [h.nc]; push_cast; rfl

theorem ni_rep_ptn {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) {k : Nat} (hk : k < P.n)
    (hsz : s.ptn.size = P.n) (hlv : P.level < 2147483648) (ce : Array Nat) :
    Rep P { V with ptn := upd V.ptn k (P.level : Int) }
      { s with ptn := s.ptn.set! k P.level, cellend := ce } := by
  have hlev := h.ptnSmall
  refine ⟨h.lab, fun y hy => ?_, h.nc, h.act, h.starts, h.queue, h.nactive,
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

/-- `ptn` and `cellend` of the install. -/
def insP {n : Nat} (level : Nat) (s : RefineSt n) (first v2 v3 : Nat) : RefineSt n :=
  { s with ptn := s.ptn.set! (v2 - 1) level, cellend := (s.cellend.set! first (v2 - 1)).set! v2 (v3 - 1) }

theorem insM_eq {n : Nat} (level : Nat) (s : RefineSt n) (first v2 v3 : Nat) :
    insM level s first v2 v3 = insP level { s with numcells := s.numcells + 1 } first v2 v3 := rfl

/-- **645**: `numcells` bumped, `rdi = ACTIVE`, `r9d = v2`. -/
structure I645 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) : Prop where
  is : IS4 t P T i s first v2 v3 last V m
  rdi : m.regs.rdi.toBitVec = P.p2
  r9 : m.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 v2

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **640-644**: `++*numcells`. -/
theorem ni_640 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hS : IS4 t P T i s first v2 v3 last V m) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 645 1555) ∧
        I645 t P T i { s with numcells := s.numcells + 1 } first v2 v3 last
          { V with nc := V.nc + 1 } m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 640⟩ := by
  have hC := hS.cm
  have hg := hS.rg
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have h60 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s60.width (V.fr .s60))) = P.pnc := by
    rw [show RSF.s60.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.at_.fr.nc
  have h40 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s40.width (V.fr .s40))) = P.p2 := by
    rw [show RSF.s40.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s40
  obtain ⟨F60, hF60⟩ := fr_load hm .s60
  obtain ⟨F40, hF40⟩ := fr_load hm .s40
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF60 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF40 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h60, h40]
  have hnc := nc_load hm
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hnc ?_
    kaddr
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have ev : 1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc)) = BitVec.ofInt 32 (V.nc + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_add, BitVec.add_comm]; rfl
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev]
  rw [ni_store_sep (hd := ?hd) (h_mem := at_eq hnc ?ea) (h_len := Int.toBytes_length _ _)]
  case hd => rfl
  case ea => kaddr
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = P.pnc := by rw [← hA]; kaddr
  subst eA
  have hm1 : dm1 =⋆ Body P { V with nc := V.nc + 1 } := by
    rw [← ni_body_nc (ni_bytes32 (V.nc + 1)), ← hX]; exact nc_store hm _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store hnc (Int.toBytes_length _ _) _
  clear hX
  refine pk_ckpt fun s2 hs2 => ?_
  have hr9 : s2.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 v2 := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact hg.r14
  have hdi : s2.regs.rdi.toBitVec = P.p2 := by subst hs2; rfl
  have hcx : s2.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * v2) := by subst hs2; exact hS.rcx
  have hN : NlM t P T { s with numcells := s.numcells + 1 } { V with nc := V.nc + 1 } s2 := by
    subst hs2
    exact NlM.re (V' := { V with nc := V.nc + 1 }) (b' := { s with numcells := s.numcells + 1 })
      hC hm1 hab1 rfl rfl rfl rfl rfl rfl hC.at_.fr (ni_rep_nc hC.rep) rfl rfl rfl hC.code hC.lc
      rfl rfl rfl rfl
  have hg2 : IRg P i first v2 v3 last { V with nc := V.nc + 1 } s2 := by
    subst hs2; exact ⟨hg.s10, hg.s70, hg.s28, hg.r11, hg.r10, hg.r8, hg.r14, hg.rbp, hg.rsi, hg.r13⟩
  clear hs2
  exact .done _ ⟨rfl, ⟨hN, hg2, hcx⟩, hdi, hr9⟩

set_option maxHeartbeats 12000000 in
/-- **645-654**: `ptn[v2 - 1] := level`; `rax = &ACTIVE[nactive]`, `r8d = nactive + 1`,
`edi = first`, `r9d = v2 - first`; to 998 (`v3 ≠ last`) or 655. -/
theorem ni_645 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hS : I645 t P T i s first v2 v3 last V m) (hsz : s.ptn.size = P.n) (hf2 : first < v2)
    (h23 : v2 < v3) (h3l : v3 ≤ last) (hln : last ≤ P.n) (hq : s.queue.size < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 998 1555) ∧ last ≠ v3 ∧
          NlT998 t P T i (insP P.level s first v2 v3) first v2 v3 last V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 655 1555) ∧ last = v3 ∧
          ID t P T i (insP P.level s first v2 v3) first v2 V' m'.data ∧
          m'.data.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v3))
      ⟨m, refineSgProg.toExecutable.addrOf 645⟩ := by
  have hC := hS.is.cm
  have hg := hS.is.rg
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlv := hF.levlt
  have h30 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s30.width (V.fr .s30))) = P.pp := by
    rw [show RSF.s30.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s30
  obtain ⟨F30, hF30⟩ := fr_load hm .s30
  obtain ⟨Fp, hFp⟩ := ptn_load hm (show v2 - 1 < P.n by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF30 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h30]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
    simp only [cellAddr, hS.is.rcx, ofInt_toInt_mul,
      show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one,
      show BitVec.ofInt 64 (Int64.toInt (-4)) = 18446744073709551612#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = cellAddr 4 P.pp (v2 - 1) := by
    rw [← hA]; kaddr
    simp only [cellAddr, hS.is.rcx, ofInt_toInt_mul,
      show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one,
      show BitVec.ofInt 64 (Int64.toInt (-4)) = 18446744073709551612#64 from rfl]
    try bv_omega
  subst eA
  rw [st32_val (by omega) _ (ni_lv32 _ hC.level hlv)] at hX
  have hX' : dm1 = Mem.storeInt m.dmem (cellAddr 4 P.pp (v2 - 1)) 4 (P.level : Int) := hX.symm
  clear hX
  have hm1 : dm1 =⋆ Body P { V with ptn := upd V.ptn (v2 - 1) (P.level : Int) } := by
    rw [hX']; exact ptn_store hm (by omega) _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [hX']; exact hab.store hFp (Int.toBytes_length _ _) _
  clear hX'
  obtain ⟨F24, hF24⟩ : ∃ F, dm1 =⋆ Eq ((Int.toBytes RSF.s24.width (V.fr .s24)).At
      (P.r - 184#64 + BitVec.ofNat 64 RSF.s24.off)) ⋆ F := fr_load hm1 .s24
  obtain ⟨F70, hF70⟩ : ∃ F, dm1 =⋆ Eq ((Int.toBytes RSF.s70.width (V.fr .s70)).At
      (P.r - 184#64 + BitVec.ofNat 64 RSF.s70.off)) ⋆ F := fr_load hm1 .s70
  have h24 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s24.width
      (V.fr .s24)))) = BitVec.ofNat 64 s.queue.size := by
    rw [show RSF.s24.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.nactive]
    exact pk_sext (by omega)
  have h70 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s70.width (V.fr .s70))) =
      BitVec.ofNat 32 first := by
    rw [show RSF.s70.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]; exact hg.s70
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF24 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h24]
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 s.queue.size := by subst hs1; rfl
  have hcx1 : s1.regs.rcx.toBitVec = BitVec.ofNat 64 s.queue.size := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcx1' : s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 s.queue.size := by
    rw [hcx1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hdi1 : s1.regs.rdi.toBitVec = P.p2 := by subst hs1; exact hS.rdi
  have hr91 : s1.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 v2 := by subst hs1; exact hS.r9
  have e1 : s1.dmem = dm1 ∧ s1.rom = m.rom ∧ s1.df = m.df ∧ s1.regs.rsp = m.regs.rsp ∧
      s1.regs.r12 = m.regs.r12 ∧ s1.regs.r15 = m.regs.r15 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r11 = m.regs.r11 ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.rbp = m.regs.rbp ∧
      s1.regs.rsi = m.regs.rsi ∧ s1.regs.r13 = m.regs.r13 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := e1
  rw [← e1] at hF70
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF70 ?_
    kaddr; rw [e4, hrsp, show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h70]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hax2 : s2.regs.rax.toBitVec = P.p2 + BitVec.ofNat 64 (4 * s.queue.size) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt, hdi1, hax1]
    rw [nr_lea4 (by omega)]
  have hdi2 : s2.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 first := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
  have hr82 : s2.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.queue.size + 1) := by
    subst hs2
    simp only [Track4.Fn.RefineP.pk_sw3264]
    exact nr_lea1 _ _ hcx1'
  have hr92 : s2.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264, hr91]
    exact ni_sub32 (by omega) (by omega)
  have e2' : s2.dmem = dm1 ∧ s2.rom = m.rom ∧ s2.df = m.df ∧ s2.regs.rsp = m.regs.rsp ∧
      s2.regs.r12 = m.regs.r12 ∧ s2.regs.r15 = m.regs.r15 ∧ s2.regs.rbx = m.regs.rbx ∧
      s2.regs.r11 = m.regs.r11 ∧ s2.regs.r14 = m.regs.r14 ∧ s2.regs.rbp = m.regs.rbp ∧
      s2.regs.rsi = m.regs.rsi ∧ s2.regs.r13 = m.regs.r13 := by
    subst hs2; exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := e2'
  rw [← f1] at hm1 hab1
  have hN : NlM t P T (insP P.level s first v2 v3) { V with ptn := upd V.ptn (v2 - 1) (P.level : Int) } s2 :=
    NlM.re (V' := { V with ptn := upd V.ptn (v2 - 1) (P.level : Int) })
      (b' := insP P.level s first v2 v3) hC hm1 hab1 (by rw [f2]) (by rw [f4]) (by rw [f3])
      (by rw [f5]) (by rw [f6]) (by rw [f7]) hC.at_.fr
      (ni_rep_ptn hC.rep (by omega) hsz hlv _) rfl rfl rfl hC.code hC.lc rfl rfl rfl rfl
  have hbp : s2.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v3 := by rw [f10]; exact hg.rbp
  have hsi : s2.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 last := by rw [f11]; exact hg.rsi
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (v3 = last) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, hbp, hsi]
    exact nr_cmp_eq32 (by omega) (by omega)
  refine pk_ckpt fun s3 hs3 => ?_
  have g0 : s3.regs = s2.regs ∧ s3.dmem = s2.dmem ∧ s3.rom = s2.rom ∧ s3.df = s2.df ∧
      s3.status = sf := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5⟩ := g0
  have hN3 := hN.mv g2 g3 (by rw [g1]) g4 (by rw [g1]) (by rw [g1]) (by rw [g1])
  have hs10 : BitVec.ofInt 64 ({ V with ptn := upd V.ptn (v2 - 1) (P.level : Int) }.fr .s10) =
      BitVec.ofNat 64 i := hg.s10
  have hs70 : BitVec.ofInt 32 ({ V with ptn := upd V.ptn (v2 - 1) (P.level : Int) }.fr .s70) =
      BitVec.ofNat 32 first := hg.s70
  have h11 : s3.regs.r11.toBitVec = P.p1 := by rw [g1, f8]; exact hg.r11
  have h14 : s3.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 v2 := by rw [g1, f9]; exact hg.r14
  have h13 : s3.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - 1) := by
    rw [g1, f12]; exact hg.r13
  have hbp3 : s3.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v3 := by rw [g1]; exact hbp
  have hsi3 : s3.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 last := by rw [g1]; exact hsi
  have hax3 : s3.regs.rax.toBitVec = P.p2 + BitVec.ofNat 64 (4 * s.queue.size) := by
    rw [g1]; exact hax2
  have hdi3 : s3.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 first := by rw [g1]; exact hdi2
  have hr83 : s3.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.queue.size + 1) := by
    rw [g1]; exact hr82
  have hr93 : s3.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first) := by
    rw [g1]; exact hr92
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, g5, hcnd]
  by_cases hc : v3 = last
  · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨_, Or.inr ⟨rfl, hc.symm, ⟨hN3, hs10, h11, h14, hr93, hax3, hdi3, hr83⟩, hbp3⟩⟩
  · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨_, Or.inl ⟨rfl, fun h => hc h.symm,
      ⟨hN3, hs10, h11, hs70, hbp3, h14, hsi3, h13, hr83, hr93, hax3⟩⟩⟩

end

end Track4.Sp.Fn.RefineSg
