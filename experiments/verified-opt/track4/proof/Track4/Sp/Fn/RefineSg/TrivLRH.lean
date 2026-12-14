import Track4.Sp.Fn.RefineSg.TrivLRG

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the queue slot (932-938)

`TLU`: slot `0x24` already bumped to `nactive + 1` (memory of `tlV24`), the rest as `TLC` of the
values `V`; `rax = &ACTIVE[nactive]`. `tl_932`: `TLQ` -> `TLU` at 939 (queue `first` if not
active) or 961 (queue `v2`). `TLU.fin`: after the word and `ACTIVE[nactive]` stores, `TLH` of
`w.push x`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem tl_and_bitAt {x : BitVec 64} {j : Nat} (hj : j < 64) :
    (x &&& bitAt j == BitVec.zero 64) = !x.getMsbD j := by
  by_cases h : x.getMsbD j = true
  · have : x &&& bitAt j ≠ 0#64 := fun h0 => by
      have := congrArg (·.getMsbD j) h0
      simp only [BitVec.getMsbD_and, NautyVerified.Spec.getMsbD_bitAt hj hj, h,
        decide_true, Bool.and_self, BitVec.getMsbD_zero] at this
      exact absurd this (by decide)
    simp only [h, Bool.not_true, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    exact this
  · have h' : x.getMsbD j = false := by simpa using h
    have : x &&& bitAt j = 0#64 := by
      apply BitVec.eq_of_getMsbD_eq
      intro i hi
      simp only [BitVec.getMsbD_and, NautyVerified.Spec.getMsbD_bitAt hj hi, BitVec.getMsbD_zero]
      by_cases hij : i = j
      · subst hij; simp [h']
      · simp [hij]
    rw [this, h']; rfl

theorem tl_aw_insert {M n : Nat} {aw : Nat → BitVec 64} {A : VSet n} (h : SetRep aw M A) {v : Nat}
    (hv : v < n) :
    SetRep (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) M (A.insert v) := by
  have e : (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) =
      (fun w => if w = v / 64 then aw w ||| bitAt (v % 64) else aw w) :=
    funext fun w => by by_cases hw : w = v / 64 <;> simp [hw]
  rw [e]; exact NautyVerified.Spec.setRep_insert h hv

theorem tl_mem_bit {M n : Nat} {aw : Nat → BitVec 64} {A : VSet n} (h : SetRep aw M A) {v : Nat}
    (hv : v < n) : A.mem v = (aw (v / 64)).getMsbD (v % 64) :=
  (h.2 v (by have := h.1; omega)).symm

theorem tl_and63 (x : Nat) (r : BitVec 32) (hr : r = BitVec.ofNat 32 x) :
    BitVec.setWidth 64 (r &&& 63#32) = BitVec.ofNat 64 (x % 64) := by
  subst hr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The values after the push of `x`. -/
abbrev tlVp (V : BV) (qs x : Nat) : BV :=
  { V with fr := setF V.fr .s24 ((qs + 1 : Nat) : Int), w2 := upd V.w2 qs (x : Int),
           aw := fun j => if j = x / 64 then V.aw (x / 64) ||| bitAt (x % 64) else V.aw j }

theorem tl_rep_push {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) {x : Nat} (hx : x < P.n) :
    Rep P (tlVp V s.queue.size x) (s.push x) := by
  refine ⟨h.lab, h.ptn, h.nc, tl_aw_insert h.act hx, h.starts, fun i hi => ?_, ?_,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩
  · replace hi : i < s.queue.size + 1 := by simpa [RefineSt.push] using hi
    show upd V.w2 s.queue.size (x : Int) i = ((s.queue.push x)[i]! : Int)
    rw [push_get (by omega), upd]
    by_cases e : i = s.queue.size
    · subst e; simp
    · rw [if_neg e, if_neg e]; exact h.queue i (by omega)
  · show BitVec.ofInt 32 (setF V.fr RSF.s24 ((s.queue.size + 1 : Nat) : Int) RSF.s24) =
      BitVec.ofNat 32 (s.queue.push x).size
    rw [setF_self, BitVec.ofInt_natCast, Array.size_push]

/-- **939 / 961**: slot `0x24` bumped; `rax = &ACTIVE[nactive]`. -/
structure TLU (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 : Nat) (V : BV) (s : MachineData) : Prop where
  mach : Mach t P s
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ Body P { V with fr := setF V.fr .s24 ((w.queue.size + 1 : Nat) : Int) }
  rep : Rep P V w
  regs : LoopRegs P s
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 q
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.p4
  s38 : Int.toBytes 4 (V.fr .s38) = Int.toBytes 4 (L.size : Int)
  s48 : BitVec.ofInt 64 (V.fr .s48) = P.p2
  r9 : s.regs.r9.toBitVec = P.p3
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  mk2 : MkRel P.mc2 P.n V.mk2 V.st2 w.vmarks
  w4 : W4Rel V.w4 L
  hq : q < L.size
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 w.longcode
  lc : w.longcode < 32768
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 first
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  rax : s.regs.rax.toBitVec = cellAddr 4 P.p2 w.queue.size

/-- `TLU` after register moves (memory, `rbx`, `rdx`, `rax` and the fixed registers kept). -/
theorem TLU.mv {t : MachineData} {P : RP} {L : Array Nat} {q : Nat} {w : RefineSt P.n}
    {first v2 : Nat} {V : BV} {s s' : MachineData} (h : TLU t P L q w first v2 V s)
    (hmem : s'.dmem = s.dmem) (e : TLS s' s) (hbx : s'.regs.rbx = s.regs.rbx)
    (hdx : s'.regs.rdx = s.regs.rdx) (hax : s'.regs.rax = s.regs.rax) :
    TLU t P L q w first v2 V s' :=
  ⟨⟨by rw [e.rsp]; exact h.mach.rsp, by rw [e.df]; exact h.mach.df,
      ⟨by rw [e.rom]; exact h.mach.rom.1, by rw [hmem]; exact h.mach.rom.2⟩⟩, h.fr,
    by rw [hmem]; exact h.mem, h.rep,
    ⟨by rw [e.r15]; exact h.regs.lab, by rw [e.r12]; exact h.regs.ptn, by rw [e.r11]; exact h.regs.level⟩,
    h.s10, h.s30, h.s38, h.s48, by rw [e.r9]; exact h.r9, by rw [e.r13]; exact h.r13,
    by rw [e.r14]; exact h.r14, by rw [e.rbp]; exact h.rbp, h.mk2, h.w4, h.hq, h.s08, h.lc,
    by rw [hbx]; exact h.rbx, by rw [hdx]; exact h.rdx, by rw [hax]; exact h.rax⟩

/-- `TLU` -> `TLH` of `w.push x` after the word and the queue entry. -/
theorem TLU.fin {t : MachineData} {P : RP} {L : Array Nat} {q : Nat} {w : RefineSt P.n}
    {first v2 : Nat} {V : BV} {s s' : MachineData} (h : TLU t P L q w first v2 V s) {x : Nat}
    (hx : x < P.n) (hmem : s'.dmem =⋆ Body P (tlVp V w.queue.size x))
    (hab : Absent sparseBit 512 s'.dmem) (e : TLS s' s) :
    TLH t P L q (w.push x) (tlVp V w.queue.size x) s' :=
  ⟨⟨⟨⟨by rw [e.rsp]; exact h.mach.rsp, by rw [e.df]; exact h.mach.df,
        ⟨by rw [e.rom]; exact h.mach.rom.1, hab⟩⟩, pk_frOk h.fr .s24 _ (by decide), hmem⟩,
      tl_rep_push h.rep hx,
      ⟨by rw [e.r15]; exact h.regs.lab, by rw [e.r12]; exact h.regs.ptn, by rw [e.r11]; exact h.regs.level⟩,
      by dsimp only; rw [setF_ne _ _ (by decide)]; exact h.s10,
      by dsimp only; rw [setF_ne _ _ (by decide)]; exact h.s30,
      by dsimp only; rw [setF_ne _ _ (by decide)]; exact h.s38,
      by dsimp only; rw [setF_ne _ _ (by decide)]; exact h.s48,
      by rw [e.r9]; exact h.r9, by rw [e.r13]; exact h.r13,
      by rw [e.r14]; exact h.r14, by rw [e.rbp]; exact h.rbp, h.mk2, h.w4, h.hq⟩,
    by dsimp only; rw [setF_ne _ _ (by decide)]; exact h.s08, h.lc⟩

theorem tl_lea4v {v : Nat} (hv : v < 2 ^ 62) :
    BitVec.ofInt 64 ((BitVec.ofNat 64 v).toInt * ((4 : Nat) : Int)) = BitVec.ofNat 64 (4 * v) := by
  rw [toInt_ofNat64 (by omega)]
  have e : ((v : Int) * ((4 : Nat) : Int)) = ((4 * v : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast]

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **932-938**: slot `0x24 := nactive + 1`, `rax = &ACTIVE[nactive]`; `v2 - first > h`? -/
theorem tl_932 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 h : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hS : TLQ t P L q w first v2 h V s)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first))
    (hsi : s.regs.rsi.toBitVec = P.p2) (hqn : w.queue.size < P.n) (hfv : first < v2)
    (hvh : v2 + h ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf 939 ∧ v2 - first ≤ h ∧
        TLU t P L q w first v2 V m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 961 1555) ∧ ¬ v2 - first ≤ h ∧
        TLU t P L q w first v2 V m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 932⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  obtain ⟨F24, hF24⟩ := fr_load hm .s24
  have h24 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s24.width
      (V.fr .s24)))) = BitVec.ofNat 64 w.queue.size := by
    rw [show RSF.s24.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.nactive]
    exact pk_sext (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF24 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h24]
  sym =>
  kstep 3
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hax1 : s1.regs.rax.toBitVec = cellAddr 4 P.p2 w.queue.size := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt, hsi]
    rw [tl_lea4v (by omega)]; rfl
  have hdi1 : s1.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 (w.queue.size + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt,
      Track4.Fn.RefineP.pk_sw3264, pk_lo32]
    have : w.queue.size < 2 ^ 31 := by omega
    bv_omega
  have g1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g2 : s1.dmem = s.dmem ∧ s1.regs.rbx = s.regs.rbx ∧ s1.regs.rdx = s.regs.rdx ∧
      s1.regs.r8 = s.regs.r8 ∧ s1.regs.rcx = s.regs.rcx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g2, g3, g4, g5, g6⟩ := g2
  rw [← g2] at hm hab
  rw [← g1.rsp] at hrsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s24).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s24 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
  clear hX
  rw [tc_st32 _ _ hdi1 (by omega)] at hm1
  refine pk_ckpt fun s2 hs2 => ?_
  have k1 : TLS s2 s1 := by subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k2 : s2.dmem = dm1 ∧ s2.regs.rbx = s1.regs.rbx ∧ s2.regs.rdx = s1.regs.rdx ∧
      s2.regs.r8 = s1.regs.r8 ∧ s2.regs.rcx = s1.regs.rcx ∧ s2.regs.rax = s1.regs.rax := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨k2, k3, k4, k5, k6, k7⟩ := k2
  rw [← k2] at hm1 hab1
  have e2 := k1.tr g1
  have hU : TLU t P L q w first v2 V s2 :=
    ⟨⟨by rw [e2.rsp]; exact hC.at_.mach.rsp, by rw [e2.df]; exact hC.at_.mach.df,
        ⟨by rw [e2.rom]; exact hC.at_.mach.rom.1, hab1⟩⟩, hC.at_.fr, hm1, hC.rep,
      ⟨by rw [e2.r15]; exact hC.regs.lab, by rw [e2.r12]; exact hC.regs.ptn,
        by rw [e2.r11]; exact hC.regs.level⟩,
      hC.s10, hC.s30, hC.s38, hC.s48, by rw [e2.r9]; exact hC.r9, by rw [e2.r13]; exact hC.r13,
      by rw [e2.r14]; exact hC.r14, by rw [e2.rbp]; exact hC.rbp, hC.mk2, hC.w4, hC.hq, hS.s08, hS.lc,
      by rw [k3, g3]; exact hS.rbx, by rw [k4, g4]; exact hS.rdx, by rw [k7]; exact hax1⟩
  have hcx2 : s2.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first) := by
    rw [k6, g6]; exact hcx
  have hr82 : s2.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 h := by rw [k5, g5]; exact hS.r8
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (h < v2 - first) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hcx2, hr82]
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_lt]
  refine pk_ckpt fun s3 hs3 => ?_
  have hU3 : TLU t P L q w first v2 V s3 := by
    subst hs3; exact hU.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  have f3 : s3.status = sf := by subst hs3; rfl
  clear hs3
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, f3, hcnd]
  by_cases hc : h < v2 - first
  · simp only [decide_eq_true hc, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, by omega, hU3⟩)
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, by omega, hU3⟩)

end

end Track4.Sp.Fn.RefineSg
