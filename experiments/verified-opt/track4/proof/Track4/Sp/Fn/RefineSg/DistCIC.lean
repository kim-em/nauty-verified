import Track4.Sp.Fn.RefineSg.DistCIB

/-!
# `InstSeg`, part C: the singleton starts (1306-1318)

`ia_1306`: `CELLSTART[lab[first]] := n` (to 1310). `ia_1310`: `rdi := 4 v2`, `v3 = v2 + 1`?
(1315 or 1527). `ia_1315`: `CELLSTART[lab[v2]] := n` (to 1319).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem ia_n32 {vn : BitVec 64} {n : Nat} (h : vn.setWidth 32 = BitVec.ofInt 32 (n : Int)) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)) = BitVec.ofNat 32 n := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, h, BitVec.ofInt_natCast]

theorem ia_st_eq {m : Mem 64} {a a' : BitVec 64} {k : Nat} {v v' : Int} (ha : a = a')
    (hv : v = v') : m.storeInt a k v = m.storeInt a' k v' := by subst ha hv; rfl

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **1306-1309**: `CELLSTART[lab[first]] = n`. -/
theorem ia_1306 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hS : DiIP t P σ first v2 v3 last V m) (hfn : first < P.n)
    (hlab : σ.lab[first]! < P.n) (hsz : σ.cellstart.size = P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1310 1555) ∧ ∃ V',
        DiIP t P { σ with cellstart := σ.cellstart.set! σ.lab[first]! P.n } first v2 v3 last V'
          m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1306⟩ := by
  have hD := hS.dm
  have hg := hS.rg
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have r1307 := hAd.ripA.r1307
  obtain ⟨Fl, hFl⟩ := lab_load hm hfn
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab first)))) =
      BitVec.ofNat 64 σ.lab[first]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.lab _ hfn, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  obtain ⟨F1, h1⟩ := b_load hm .work1
  rw [nausparse_width] at h1
  obtain ⟨vn, hvn, Fn, hFn⟩ := sa_n_load hm
  have hn32 := ia_n32 hvn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hg.r11]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1307]
    exact at_eq h1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hn32]
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = P.p1 := by
    subst hs1
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  have hrsi : s1.regs.rsi.toBitVec = BitVec.ofNat 64 σ.lab[first]! := by
    subst hs1; rfl
  have hrdi : s1.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n := by
    subst hs1
    simp only [Nat.shiftRight_zero, ofNat_toNat_bv, ofNat_toNat_u64, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, pk_lo32, Track4.Fn.RefineP.pk_sw3264]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbx = m.regs.rbx ∧ s1.regs.rdx = m.regs.rdx ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.r13 = m.regs.r13 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := e1
  have hD1 := hD.mv e4 e3 e1 e2 e6 e5 e7 e8
  have hm1 := hD1.at_.mem
  have hx1 : σ.lab[first]! < P.c1 := by have := hF.c1; omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w1_load hm1 hx1).choose_spec ?_
    kaddr
    simp only [cellAddr, hrax, hrsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 4 P.p1 σ.lab[first]!) 4 (P.n : Int) := by
    rw [← hX]; refine ia_st_eq ?_ ?_
    · kaddr
      simp only [cellAddr, hrax, hrsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · exact st32_val (by omega) _ hrdi
  clear hX
  have hD2 := hD1.di_w1st hsz hF.c1 hlab P.n { s1 with dmem := dm2 } hX' rfl rfl rfl rfl rfl rfl rfl
  refine .done _ ⟨rfl, _, hD2, ?_⟩
  exact (hg.setw1 _).mv (by rw [← e11]) (by rw [← e9]) (by rw [← e12]) (by rw [← e14])
    (by rw [← e13]) (by rw [← e10])

set_option maxHeartbeats 8000000 in
/-- **1310-1314**: `eax = v2 + 1`, `rdi = 4 v2`; `v3 = v2 + 1`? (1315 or 1527). -/
theorem ia_1310 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hS : DiIP t P σ first v2 v3 last V m)
    (h2 : v2 < v3) (h3 : v3 ≤ last) (hl : last ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => DiIP4 t P σ first v2 v3 last V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 1315 1555) ∧ v3 = v2 + 1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 1527 1555) ∧ v3 ≠ v2 + 1)))
      ⟨m, refineSgProg.toExecutable.addrOf 1310⟩ := by
  have hD := hS.dm
  have hg := hS.rg
  have hn1 := hF.nm.nlt
  have hbx := ia_lo32 _ _ hg.rbx
  sym =>
  kstep 3
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (v2 + 1 = v3) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, hbx, hg.rbx, Track4.Fn.RefineP.pk_sw3264,
      lea1_32 _ _ hg.rbp, lea1_32' _ _ hg.rbp]
    exact ia_cmp_eq32 (by omega) (by omega)
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdi : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hg.rdx]
    first
      | exact pk_lea4 (by omega)
      | (simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
          show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
         rw [lea4_v (by omega)])
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbx = m.regs.rbx ∧ s1.regs.rdx = m.regs.rdx ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.r13 = m.regs.r13 ∧ s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := e1
  have hI : DiIP4 t P σ first v2 v3 last V s1 :=
    ⟨hD.mv e4 e3 e1 e2 e6 e5 e7 e8, hg.mv e11 e9 e12 e14 e13 e10, hrdi⟩
  sym =>
  kstep 1
  tactic =>
  simp only [e15, hcnd]
  by_cases hc : v3 = v2 + 1
  · simp only [decide_eq_true hc.symm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hI, Or.inl ⟨rfl, hc⟩⟩
  · simp only [decide_eq_false (Ne.symm hc), Bool.not_false, ↓reduceIte]
    exact .done _ ⟨hI, Or.inr ⟨rfl, hc⟩⟩

set_option maxHeartbeats 8000000 in
/-- **1315-1318**: `CELLSTART[lab[v2]] = n`; to 1319. -/
theorem ia_1315 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hS : DiIP4 t P σ first v2 v3 last V m) (hvn : v2 < P.n)
    (hlab : σ.lab[v2]! < P.n) (hsz : σ.cellstart.size = P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1319 1555) ∧ ∃ V',
        DiI19 t P { σ with cellstart := σ.cellstart.set! σ.lab[v2]! P.n } first v2 v3 last V'
          m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1315⟩ := by
  have hD := hS.dm
  have hg := hS.rg
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have r1316 := hAd.ripA.r1316
  obtain ⟨Fl, hFl⟩ := lab_load hm hvn
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab v2)))) =
      BitVec.ofNat 64 σ.lab[v2]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.lab _ hvn, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  obtain ⟨F1, h1⟩ := b_load hm .work1
  rw [nausparse_width] at h1
  obtain ⟨vn, hvn', Fn, hFn⟩ := sa_n_load hm
  have hn32 := ia_n32 hvn'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hD.lab, hg.rdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1316]
    exact at_eq h1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hn32]
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = P.p1 := by
    subst hs1
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  have hrdx : s1.regs.rdx.toBitVec = BitVec.ofNat 64 σ.lab[v2]! := by
    subst hs1; rfl
  have hrsi : s1.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n := by
    subst hs1
    simp only [Nat.shiftRight_zero, ofNat_toNat_bv, ofNat_toNat_u64, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, pk_lo32, Track4.Fn.RefineP.pk_sw3264]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbx = m.regs.rbx ∧ s1.regs.rdi = m.regs.rdi ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.r13 = m.regs.r13 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e1
  have hD1 := hD.mv e4 e3 e1 e2 e6 e5 e7 e8
  have hm1 := hD1.at_.mem
  have hx1 : σ.lab[v2]! < P.c1 := by have := hF.c1; omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w1_load hm1 hx1).choose_spec ?_
    kaddr
    simp only [cellAddr, hrax, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 4 P.p1 σ.lab[v2]!) 4 (P.n : Int) := by
    rw [← hX]; refine ia_st_eq ?_ ?_
    · kaddr
      simp only [cellAddr, hrax, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · exact st32_val (by omega) _ hrsi
  clear hX
  have hD2 := hD1.di_w1st hsz hF.c1 hlab P.n { s1 with dmem := dm2 } hX' rfl rfl rfl rfl rfl rfl rfl
  have q1 : s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v2 := by rw [e11]; exact hg.rbp
  have q2 : s1.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 v3 := by rw [e9]; exact hg.rbx
  have q3 : s1.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last := by rw [e12]; exact hg.r14
  have q4 : s1.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first := by rw [e13]; exact hg.r13
  have q5 : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * v2) := by rw [e10]; exact hS.rdi
  exact .done _ ⟨rfl, _, ⟨hD2, q1, q2, q3, q4, hg.s10, q5⟩⟩

end

end Track4.Sp.Fn.RefineSg
