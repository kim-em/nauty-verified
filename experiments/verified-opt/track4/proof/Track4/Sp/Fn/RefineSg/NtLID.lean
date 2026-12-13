import Track4.Sp.Fn.RefineSg.NtLIH

/-!
# `refine_sg`'s cell loop, `NtInsSeg` part D: the second fragment's starts (982-997)

`ni_982`: the loop's set-up (`rax = &lab[v2]`, `rdi = &lab[v3]`); `ni_992`: one store
`CELLSTART[lab[k]] := v2`; `ni_sloop`: the loop, to 640 with the starts `csL s v2 v3`.
All generic in the model state `s`.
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

theorem ni_ptr_eq (pl : BitVec 64) {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) :
    decide (pl + BitVec.ofNat 64 (4 * a) = pl + BitVec.ofNat 64 (4 * b)) = decide (b = a) := by
  by_cases h : a = b
  · subst h; simp
  · have h' : pl + BitVec.ofNat 64 (4 * a) ≠ pl + BitVec.ofNat 64 (4 * b) := by
      intro e; apply h
      have e2 := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e2
      omega
    simp only [h', decide_false]
    exact (decide_eq_false (Ne.symm h)).symm

theorem ni_m1 : BitVec.ofInt 64 (Int64.toInt (-1)) = 18446744073709551615#64 := rfl

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 1000000 in
/-- **985** (`edx = v3 - 1`), alone: stepping it together with 986 in one proof makes the
kernel recurse too deeply. -/
theorem ni_985 {Q : MachineState → Prop} (s : MachineData) (v3 : Nat)
    (hbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v3) (hv : 1 ≤ v3) (hv3 : v3 < 2 ^ 30)
    (hK : ∀ d : UInt64, d.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 - 1) →
      Eventually (step1 refineSgProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rdx := d } }, refineSgProg.toExecutable.addrOf 986⟩) :
    Eventually (step1 refineSgProg.toExecutable) Q ⟨s, refineSgProg.toExecutable.addrOf 985⟩ := by
  have abp := congrArg BitVec.toNat hbp
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at abp
  sym =>
  kstep 1
  tactic =>
  refine hK _ ?_
  simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
    ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
    ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt, ni_m1,
    Track4.Fn.RefineP.pk_sw3264]
  bv_omega

set_option maxHeartbeats 8000000 in
/-- **982-990**: the loop's set-up (`v3 ≠ v2 + 1`, so `v2 < v3`). -/
theorem ni_982 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hS : IS4 t P T i s first v2 v3 last V m) (h23 : v2 < v3) (hv3 : v3 ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 991 1555) ∧
        ILg t P T i s first v2 v3 last v2 V m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 982⟩ := by
  have hC := hS.cm
  have hg := hS.rg
  have hn1 := hF.nm.nlt
  have a14 := congrArg BitVec.toNat hg.r14
  have abp := congrArg BitVec.toNat hg.rbp
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at a14 abp
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (sf.sf == sf.of) = decide (v3 ≤ v2) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, hg.r14, hg.rbp]
    rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_le]
  refine pk_ckpt fun s1 hs1 => ?_
  have e1 : s1.regs = m.regs ∧ s1.dmem = m.dmem ∧ s1.rom = m.rom ∧ s1.df = m.df ∧
      s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨f1, f2, f3, f4, f5⟩ := e1
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, f5, hcnd, decide_eq_false (show ¬ v3 ≤ v2 by omega),
    Bool.false_eq_true, ↓reduceIte]
  clear hcnd hsf
  refine pk_ckpt fun s1' hs1' => ?_
  have hbp1 : s1'.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 v3 := by
    subst hs1'; rw [f1]; exact hg.rbp
  have e1' : s1'.regs = m.regs ∧ s1'.dmem = m.dmem ∧ s1'.rom = m.rom ∧ s1'.df = m.df := by
    subst hs1'; exact ⟨f1, f2, f3, f4⟩
  clear hs1'
  clear f1 f2 f3 f4 f5
  obtain ⟨f1, f2, f3, f4⟩ := e1'
  refine ni_985 s1' v3 hbp1 (by omega) (by omega) fun d hd => ?_
  sym =>
  kstep 4
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hrax : s2.regs.rax.toBitVec = P.pl + BitVec.ofNat 64 (4 * v2) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt, f1, hC.lab, hS.rcx]
    rw [ofInt_toInt_mul, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]
  have hrdi : s2.regs.rdi.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt, f1, hC.lab, hg.r8,
      pk_lo32, Track4.Fn.RefineP.pk_sw3264]
    rw [ofInt_toInt_mul]
    clear hrax
    simp only [show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl]
    have a := congrArg BitVec.toNat hd
    have b := congrArg BitVec.toNat hg.r14
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at a b
    bv_omega
  have hC2 : NlM t P T s V s2 := by
    subst hs2; exact hC.mv f2 f3 (by rw [f1]) f4 (by rw [f1]) (by rw [f1]) (by rw [f1])
  have hg2 : IRg P i first v2 v3 last V s2 := by
    subst hs2; exact hg.mv (by rw [f1]) (by rw [f1]) (by rw [f1]) (by rw [f1]) (by rw [f1])
      (by rw [f1]) (by rw [f1])
  have hcx : s2.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * v2) := by
    subst hs2; rw [f1]; exact hS.rcx
  clear hs2
  have hI : ILg t P T i s first v2 v3 last v2 V s2 :=
    ⟨IS4.recs ⟨hC2, hg2, hcx⟩ _ (csL_self s v2), hrax, hrdi⟩
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, hI⟩

set_option maxHeartbeats 8000000 in
/-- **992-997**: `CELLSTART[lab[k]] := v2`; on (991) or out (640). -/
theorem ni_992 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last k : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hL : ILg t P T i s first v2 v3 last k V m) (hsz : s.cellstart.size = P.n)
    (hk1 : v2 ≤ k) (hk2 : k < v3) (hv3 : v3 ≤ P.n) (hlk : s.lab[k]! < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 991 1555) ∧ k + 1 < v3 ∧
          ILg t P T i s first v2 v3 last (k + 1) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 640 1555) ∧ k + 1 = v3 ∧
          IS4 t P T i { s with cellstart := csL s v2 (k + 1) } first v2 v3 last V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 991⟩ := by
  have hS := hL.is
  have hC := hS.cm
  have hg := hS.rg
  have hm := hC.at_.mem
  have hn1 := hF.nm.nlt
  have hkn : k < P.n := by omega
  have hl1 : s.lab[k]! < P.c1 := by have := hF.c1; omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hkn
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab k)))) =
      BitVec.ofNat 64 s.lab[k]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.lab _ hkn, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (show s.lab[k]! < _ by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hL.rax, hC.lab]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla]
  sym =>
  kstep 1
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
  have hX' : dm1 = Mem.storeInt m.dmem (cellAddr 4 P.p1 s.lab[k]!) 4 (v2 : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, hg.r11, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      try bv_omega
    · exact st32_val (by omega) _ hg.r14
  clear hX
  refine pk_ckpt fun s2 hs2 => ?_
  have hN : NlM t P T { s with cellstart := (csL s v2 k).set! s.lab[k]! v2 }
      { V with w1 := upd V.w1 s.lab[k]! (v2 : Int) } s2 := by
    subst hs2
    exact hC.w1st (by show (csL s v2 k).size = P.n; rw [csL_size, hsz]) hF.c1 hlk v2 _ hX'
      rfl rfl rfl rfl rfl rfl
  have hg2 : IRg P i first v2 v3 last { V with w1 := upd V.w1 s.lab[k]! (v2 : Int) } s2 := by
    subst hs2; exact (hg.setw1 _).mv rfl rfl rfl rfl rfl rfl rfl
  have hcx : s2.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * v2) := by subst hs2; exact hS.rcx
  have hdi : s2.regs.rdi.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3) := by subst hs2; exact hL.rdi
  have hax : s2.regs.rax.toBitVec = P.pl + BitVec.ofNat 64 (4 * (k + 1)) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hL.rax]
    bv_omega
  have e2 : s2.dmem = dm1 ∧ s2.rom = m.rom ∧ s2.df = m.df := by subst hs2; exact ⟨rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨e2, e3, e4⟩ := e2
  have hS2 : IS4 t P T i { s with cellstart := csL s v2 (k + 1) } first v2 v3 last
      { V with w1 := upd V.w1 s.lab[k]! (v2 : Int) } s2 :=
    IS4.cs ⟨hN, hg2, hcx⟩ _ (csL_succ s hk1).symm
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (k + 1 = v3) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hdi, hax]
    rw [cond_z64, ni_ptr_eq _ (by omega) (by omega)]
  refine pk_ckpt fun s3 hs3 => ?_
  have f0 : s3.regs = s2.regs ∧ s3.dmem = s2.dmem ∧ s3.rom = s2.rom ∧ s3.df = s2.df ∧
      s3.status = sf := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨f1, f2, f3, f4, f5⟩ := f0
  have hS3 : IS4 t P T i { s with cellstart := csL s v2 (k + 1) } first v2 v3 last
      { V with w1 := upd V.w1 s.lab[k]! (v2 : Int) } s3 :=
    ⟨hS2.cm.mv f2 f3 (by rw [f1]) f4 (by rw [f1]) (by rw [f1]) (by rw [f1]),
      hS2.rg.mv (by rw [f1]) (by rw [f1]) (by rw [f1]) (by rw [f1]) (by rw [f1]) (by rw [f1])
        (by rw [f1]), by rw [f1]; exact hS2.rcx⟩
  have hax3 : s3.regs.rax.toBitVec = P.pl + BitVec.ofNat 64 (4 * (k + 1)) := by rw [f1]; exact hax
  have hdi3 : s3.regs.rdi.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3) := by rw [f1]; exact hdi
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, f5, hcnd]
  by_cases hc : k + 1 = v3
  · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨_, Or.inr ⟨rfl, hc, hS3⟩⟩
  · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨_, Or.inl ⟨rfl, by omega, hS3, hax3, hdi3⟩⟩

/-- **The starts loop** (991-997). -/
theorem ni_sloop (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last : Nat) (hF : Fixed t P) (hsz : s.cellstart.size = P.n) (hv3 : v3 ≤ P.n)
    (hlab : ∀ k, k < P.n → s.lab[k]! < P.n) :
    ∀ (f k : Nat) (V : BV) (m : MachineData), v3 - k ≤ f → v2 ≤ k → k < v3 →
      ILg t P T i s first v2 v3 last k V m →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 640 1555) ∧ ∃ V',
          IS4 t P T i { s with cellstart := csL s v2 v3 } first v2 v3 last V' m'.data)
        ⟨m, refineSgProg.toExecutable.addrOf 991⟩ := by
  intro f
  induction f with
  | zero => intro k V m h1 h2 h3; omega
  | succ f ih =>
    intro k V m h1 h2 h3 hL
    refine eventually_trans _ _ _ _
      (ni_992 t P T i s first v2 v3 last k V m hF hL hsz h2 h3 hv3 (hlab k (by omega))) ?_
    rintro ⟨m1, pc1⟩ ⟨V1, ⟨hpc, hlt, hL1⟩ | ⟨hpc, heq, hS1⟩⟩
    · obtain rfl : pc1 = _ := hpc
      exact ih (k + 1) V1 m1 (by omega) (by omega) hlt hL1
    · obtain rfl : pc1 = _ := hpc
      rw [heq] at hS1
      exact .done _ ⟨rfl, V1, hS1⟩

end

end Track4.Sp.Fn.RefineSg
