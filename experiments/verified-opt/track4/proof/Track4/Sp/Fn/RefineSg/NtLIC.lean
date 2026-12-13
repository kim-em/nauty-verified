import Track4.Sp.Fn.RefineSg.NtLIH

/-!
# `refine_sg`'s cell loop, `NtInsSeg` part C: the singleton starts (627-639)

`ni_627`: `v2 = first + 1`? `CELLSTART[lab[first]] := n` (to 633). `ni_633` (from 632): `rcx := 4 v2`,
`v3 = v2 + 1`? (637 or 982). `ni_637`: `CELLSTART[lab[v2]] := n` (to 640).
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

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **627-631**: `v2 = first + 1`? Then `CELLSTART[lab[first]] := n`. -/
theorem ni_627 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hS : IS t P T i s first v2 v3 last V m) (hsz : s.cellstart.size = P.n)
    (hfn : first < P.n) (hlf : s.lab[first]! < P.n) (hv2 : v2 < 2 ^ 30) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 632 1555) ∧ ∃ V',
        (v2 = first + 1 ∧
          IS t P T i { s with cellstart := s.cellstart.set! s.lab[first]! P.n } first v2 v3 last V'
            m'.data) ∨
        (v2 ≠ first + 1 ∧ IS t P T i s first v2 v3 last V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 627⟩ := by
  have hC := hS.cm
  have hg := hS.rg
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hl1 : s.lab[first]! < P.c1 := by have := hF.c1; omega
  obtain ⟨F28, hF28⟩ := fr_load4 hm .s28 rfl
  have h28 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s28))) =
      BitVec.ofNat 32 (first + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hg.s28
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF28 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h28]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (v2 = first + 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, hg.r14]
    exact nr_cmp_eq32 (by omega) (by omega)
  refine pk_ckpt fun s1 hs1 => ?_
  have e1 : s1.regs = m.regs ∧ s1.dmem = m.dmem ∧ s1.rom = m.rom ∧ s1.df = m.df ∧
      s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨f1, f2, f3, f4, f5⟩ := e1
  have hC1 : NlM t P T s V s1 := hC.mv f2 f3 (by rw [f1]) f4 (by rw [f1]) (by rw [f1]) (by rw [f1])
  have hg1 : IRg P i first v2 v3 last V s1 := hg.mv (by rw [f1]) (by rw [f1]) (by rw [f1])
    (by rw [f1]) (by rw [f1]) (by rw [f1]) (by rw [f1])
  clear hC hg hF28 h28 hsf
  have hm1 := hC1.at_.mem
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, f5, hcnd]
  by_cases hc : v2 = first + 1
  · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨Fl, hFl⟩ := lab_load hm1 hfn
    have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab first)))) =
        BitVec.ofNat 64 s.lab[first]! := by
      rw [ofInt_ofBytes_toBytes 32 4 rfl, hC1.rep.lab _ hfn, BitVec.ofInt_natCast]
      exact Track4.signExtend_ofNat32' (by omega)
    obtain ⟨bs, Fn, hlen, hbs, hn⟩ := pk_n_load hm1
    have hrsp1 := hC1.at_.mach.rsp
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFl ?_
      kaddr
      simp only [cellAddr, hg1.r10]
      try bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hn ?_
      kaddr; rw [hrsp1, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    case h_len => exact hlen
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hbs]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (w1_load hm1 hl1).choose_spec ?_
      kaddr
      simp only [cellAddr, hg1.r11, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      try bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.p1 s.lab[first]!) 4 (P.n : Int) := by
      rw [← hX]; congr 1
      · kaddr
        simp only [cellAddr, hg1.r11, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        try bv_omega
      · exact ni_nval (by omega)
    clear hX
    refine pk_ckpt fun s2 hs2 => ?_
    have hN : NlM t P T { s with cellstart := s.cellstart.set! s.lab[first]! P.n }
        { V with w1 := upd V.w1 s.lab[first]! (P.n : Int) } s2 := by
      subst hs2
      exact hC1.w1st hsz hF.c1 hlf P.n _ hX' rfl rfl rfl rfl rfl rfl
    have hg2 : IRg P i first v2 v3 last { V with w1 := upd V.w1 s.lab[first]! (P.n : Int) } s2 := by
      subst hs2; exact (hg1.setw1 _).mv rfl rfl rfl rfl rfl rfl rfl
    clear hs2
    exact .done _ ⟨rfl, _, Or.inl ⟨hc, hN, hg2⟩⟩
  · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, V, Or.inr ⟨hc, hC1, hg1⟩⟩

set_option maxHeartbeats 8000000 in
/-- **632-636**: `eax = v2 + 1`, `rcx = 4 v2`; `v3 = v2 + 1`? -/
theorem ni_633 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hS : IS t P T i s first v2 v3 last V m) (hv2 : v2 < 2 ^ 30) (hv3 : v3 < 2 ^ 30) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => IS4 t P T i s first v2 v3 last V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 637 1555) ∧ v3 = v2 + 1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 982 1555) ∧ v3 ≠ v2 + 1)))
      ⟨m, refineSgProg.toExecutable.addrOf 632⟩ := by
  have hC := hS.cm
  have hg := hS.rg
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + 1) := by
    subst hs1
    simp only [Track4.Fn.RefineP.pk_sw3264]
    exact nr_lea1 _ _ hg.r14
  have hrcx : s1.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, hg.r8]
    exact nr_lea4 (by omega)
  have hC1 : NlM t P T s V s1 := by subst hs1; exact hC.mv rfl rfl rfl rfl rfl rfl rfl
  have hg1 : IRg P i first v2 v3 last V s1 := by subst hs1; exact hg.mv rfl rfl rfl rfl rfl rfl rfl
  clear hs1
  have hbp : BitVec.ofNat 32 s1.regs.rbp.toNat = BitVec.ofNat 32 v3 := nr_lo32 _ _ hg1.rbp
  have hax : BitVec.ofNat 32 s1.regs.rax.toNat = BitVec.ofNat 32 (v2 + 1) := nr_lo32 _ _ hrax
  sym =>
  kstep 1
  tactic =>
  try simp only [hbp, hax]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (v2 + 1 = v3) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, hrax, hg1.rbp]
    exact nr_cmp_eq32 (by omega) (by omega)
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.regs = s1.regs ∧ s2.dmem = s1.dmem ∧ s2.rom = s1.rom ∧ s2.df = s1.df ∧
      s2.status = sf := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5⟩ := e2
  have hI : IS4 t P T i s first v2 v3 last V s2 :=
    ⟨hC1.mv f2 f3 (by rw [f1]) f4 (by rw [f1]) (by rw [f1]) (by rw [f1]),
      hg1.mv (by rw [f1]) (by rw [f1]) (by rw [f1]) (by rw [f1]) (by rw [f1]) (by rw [f1])
        (by rw [f1]), by rw [f1]; exact hrcx⟩
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, f5, hcnd]
  by_cases hc : v2 + 1 = v3
  · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hI, Or.inl ⟨rfl, hc.symm⟩⟩
  · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨hI, Or.inr ⟨rfl, fun h => hc h.symm⟩⟩

set_option maxHeartbeats 8000000 in
/-- **637-639**: `CELLSTART[lab[v2]] := n` (`v3 = v2 + 1`). -/
theorem ni_637 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hS : IS4 t P T i s first v2 v3 last V m) (hsz : s.cellstart.size = P.n)
    (hv2 : v2 < P.n) (hlv : s.lab[v2]! < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 640 1555) ∧ ∃ V',
        IS4 t P T i { s with cellstart := s.cellstart.set! s.lab[v2]! P.n } first v2 v3 last V'
          m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 637⟩ := by
  have hC := hS.cm
  have hg := hS.rg
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hl1 : s.lab[v2]! < P.c1 := by have := hF.c1; omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hv2
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab v2)))) =
      BitVec.ofNat 64 s.lab[v2]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.lab _ hv2, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  obtain ⟨bs, Fn, hlen, hbs, hn⟩ := pk_n_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hC.lab, hg.r8, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact hlen
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hbs]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w1_load hm hl1).choose_spec ?_
    kaddr
    simp only [cellAddr, hg.r11, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt m.dmem (cellAddr 4 P.p1 s.lab[v2]!) 4 (P.n : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, hg.r11, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      try bv_omega
    · exact ni_nval (by omega)
  clear hX
  refine pk_ckpt fun s2 hs2 => ?_
  have hN : NlM t P T { s with cellstart := s.cellstart.set! s.lab[v2]! P.n }
      { V with w1 := upd V.w1 s.lab[v2]! (P.n : Int) } s2 := by
    subst hs2
    exact hC.w1st hsz hF.c1 hlv P.n _ hX' rfl rfl rfl rfl rfl rfl
  have hg2 : IRg P i first v2 v3 last { V with w1 := upd V.w1 s.lab[v2]! (P.n : Int) } s2 := by
    subst hs2; exact (hg.setw1 _).mv rfl rfl rfl rfl rfl rfl rfl
  have hcx : s2.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * v2) := by subst hs2; exact hS.rcx
  clear hs2
  exact .done _ ⟨rfl, _, hN, hg2, hcx⟩

end

end Track4.Sp.Fn.RefineSg
