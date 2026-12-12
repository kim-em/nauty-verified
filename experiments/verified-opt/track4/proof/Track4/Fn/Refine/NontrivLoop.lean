import Track4.Fn.Refine.NontrivStep

/-!
# The nontrivial pass: one member of the member loop, between the `memset` calls

`L4080c0` (member `i`, count `c`) to the next member (or to the loop's exit `L4081cb`), or to
one of the two `call memset`s; and from either call's return address on.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

/-- The registers the member loop keeps, at a state `s1` relative to the loop head `s`. -/
structure NL (P : RP) (V' : BV) (lo hi i : Nat) (s s1 : MachineData) : Prop where
  mem : s1.dmem =⋆ Body P V'
  abs : Absent bitTbl 512 s1.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  rsp : s1.regs.rsp.toBitVec = P.r - 248#64
  r12 : s1.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo
  rcx : s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi
  r14 : s1.regs.r14.toBitVec = cellAddr 4 P.pl (i + 1)
  r13 : s1.regs.r13.toBitVec = P.pS
  r15 : s1.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

/-- The registers before a `call memset` (at `L408101`), relative to the loop head `s`. -/
structure CR (P : RP) (c lo hi i : Nat) (s s0 : MachineData) : Prop where
  rom : s0.rom = s.rom
  df : s0.df = s.df
  rbx : s0.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c
  r12 : s0.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo
  rcx : s0.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi
  r14 : s0.regs.r14.toBitVec = cellAddr 4 P.pl i
  r13 : s0.regs.r13.toBitVec = P.pS
  r15 : s0.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

/-- Where one member's step from `L4080c0` ends (the `A` of `xfer`). -/
def MPost (P : RP) (V : BV) (c lo hi i e : Nat) (s : MachineData) (A : Nat → Int64)
    (st' : MachineState) : Prop :=
  (st'.pc = A 217 ∧ i < e ∧ lo ≤ c ∧ c ≤ hi ∧ NL P (ntV6 V P c i) lo hi i s st'.data) ∨
  (st'.pc = A 295 ∧ e ≤ i ∧ lo ≤ c ∧ c ≤ hi ∧ NL P (ntV6 V P c i) lo hi i s st'.data) ∨
  (st'.pc = A 264 + -26726 ∧ c < lo ∧ ∃ s0, CR P c lo hi i s s0 ∧ B242 P V c lo hi (A 264) s0 st'.data) ∨
  (st'.pc = A 285 + -26797 ∧ lo ≤ c ∧ hi < c ∧ ∃ s0, CR P c lo hi i s s0 ∧
    s0.regs.rbp.toBitVec = cellAddr 4 P.pB c ∧ B272 P V c hi (A 285) s0 st'.data)

/-- After a `memset`'s return, where the rest of the member's step ends. -/
def RPost (P : RP) (V' : BV) (lo hi i e : Nat) (s : MachineData) (A : Nat → Int64)
    (st' : MachineState) : Prop :=
  (st'.pc = A 217 ∧ i < e ∧ NL P V' lo hi i s st'.data) ∨
  (st'.pc = A 295 ∧ e ≤ i ∧ NL P V' lo hi i s st'.data)

section
variable [WellFormedLayout refineProg]

theorem nt_b286' (P : RP) (V : BV) (c i e b lo hi : Nat) (s0 s : MachineData)
    (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hc : c ≤ P.n) (hie : i ≤ e) (hen : e < P.n)
    (hb : V.bk c = (b : Int)) (hbn : b + 1 < 2 ^ 31)
    (h10 : BitVec.ofInt 64 (V.fr .s10) = cellAddr 4 P.pcnt i)
    (h38 : BitVec.ofInt 64 (V.fr .s38) = cellAddr 4 P.pl (e + 1))
    (hrbp : s.regs.rbp.toBitVec = cellAddr 4 P.pB c)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hr14 : s.regs.r14.toBitVec = cellAddr 4 P.pl i)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (hr13 : s.regs.r13.toBitVec = P.pS)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hrom : s.rom = s0.rom) (hdf : s.df = s0.df)
    (hk1 : i < e → ∀ s1, NL P (ntV6 V P c i) lo hi i s0 s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 217⟩)
    (hk2 : e ≤ i → ∀ s1, NL P (ntV6 V P c i) lo hi i s0 s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 295⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 286⟩ := by
  refine nt_b286 P V c i e b s Q hm habs hrsp hnlt hc hie hen hb hbn h10 h38 hrbp hrbx hr14
    fun s1 h => ?_
  have hnl : NL P (ntV6 V P c i) lo hi i s0 s1 :=
    ⟨h.mem, h.abs, h.rom.trans hrom, h.df.trans hdf,
     by rw [show s1.regs.rsp.toBitVec = s.regs.rsp.toBitVec from h.regs .rsp (by simp)]; exact hrsp,
     by rw [show s1.regs.r12.toBitVec = s.regs.r12.toBitVec from h.regs .r12 (by simp)]; exact hr12,
     by rw [show s1.regs.rcx.toBitVec = s.regs.rcx.toBitVec from h.regs .rcx (by simp)]; exact hrcx,
     h.r14,
     by rw [show s1.regs.r13.toBitVec = s.regs.r13.toBitVec from h.regs .r13 (by simp)]; exact hr13,
     by rw [show s1.regs.r15.toBitVec = s.regs.r15.toBitVec from h.regs .r15 (by simp)]; exact hr15⟩
  by_cases hi : i < e
  · rw [if_pos hi]; exact hk1 hi s1 hnl
  · rw [if_neg hi]; exact hk2 (by omega) s1 hnl

/-- **One member from `L4080c0`**: member `i` (`v = lab[i]`), its count `c`, the window
`[lo, hi]`. -/
theorem nt_seg217 (P : RP) (V : BV) (c lo hi i e v : Nat) (s : MachineData)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hM0 : 0 < P.M) (hMlt : P.M < 33554432)
    (hie : i ≤ e) (hen : e < P.n) (hv : V.lab i = (v : Int)) (hvn : v < P.n)
    (h28 : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 (8 * P.M))
    (h30 : BitVec.ofInt 64 (V.fr .s30) = P.g)
    (h08 : BitVec.ofInt 64 (V.fr .s08) = P.pB)
    (h10 : BitVec.ofInt 64 (V.fr .s10) = cellAddr 4 P.pcnt i)
    (h38 : BitVec.ofInt 64 (V.fr .s38) = cellAddr 4 P.pl (e + 1))
    (hr14 : s.regs.r14.toBitVec = cellAddr 4 P.pl i)
    (hr13 : s.regs.r13.toBitVec = P.pS)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (hlo : lo ≤ P.n) (hhi : hi ≤ P.n)
    (hcnt : ntSum (fun u => P.gw (P.M * v + u)) V.ws P.M = c) (hcn : c ≤ P.n)
    (hb : lo ≤ c → c ≤ hi → ∃ b : Nat, V.bk c = b ∧ b + 1 < 2 ^ 31) :
    Eventually (step1 refineProg.toExecutable)
      (MPost P V c lo hi i e s fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 217⟩ := by
  refine nt_m0 P V i v s _ hm hrsp (by omega) hnlt hMlt hr14 hv hvn h28 h30 hr15 fun s1 h1 => ?_
  have k1 : Keep2 s1 s1 := Keep2.refl s1
  refine nt_pop2 P V v s1 _ (h1.dmem ▸ hm) hvn hMlt h1.rdi
    (by rw [show s1.regs.r13.toBitVec = s.regs.r13.toBitVec from h1.regs .r13 (by simp)]; exact hr13)
    (by rw [show s1.regs.r15.toBitVec = s.regs.r15.toBitVec from h1.regs .r15 (by simp)]; exact hr15)
    (fun s2 h2 hbx2 => ?_) P.M 0 s1 (by omega) hM0 k1 h1.rax (by rw [h1.rbx]; rfl)
  rw [hcnt] at hbx2
  have hm2 : s2.dmem =⋆ Body P V := by rw [h2.dmem, h1.dmem]; exact hm
  have hrsp2 : s2.regs.rsp.toBitVec = P.r - 248#64 := by
    rw [h2.rsp, show s1.regs.rsp.toBitVec = s.regs.rsp.toBitVec from h1.regs .rsp (by simp)]; exact hrsp
  have hr122 : s2.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo := by
    rw [h2.r12, show s1.regs.r12.toBitVec = s.regs.r12.toBitVec from h1.regs .r12 (by simp)]; exact hr12
  have hrcx2 : s2.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi := by
    rw [h2.rcx, show s1.regs.rcx.toBitVec = s.regs.rcx.toBitVec from h1.regs .rcx (by simp)]; exact hrcx
  have hr142 : s2.regs.r14.toBitVec = cellAddr 4 P.pl i := by
    rw [h2.r14, show s1.regs.r14.toBitVec = s.regs.r14.toBitVec from h1.regs .r14 (by simp)]; exact hr14
  have hr132 : s2.regs.r13.toBitVec = P.pS := by
    rw [h2.r13, show s1.regs.r13.toBitVec = s.regs.r13.toBitVec from h1.regs .r13 (by simp)]; exact hr13
  have hr152 : s2.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1) := by
    rw [h2.r15, show s1.regs.r15.toBitVec = s.regs.r15.toBitVec from h1.regs .r15 (by simp)]; exact hr15
  have hrom2 : s2.rom = s.rom := by rw [h2.rom, h1.rom]
  have hdf2 : s2.df = s.df := by rw [h2.df, h1.df]
  have habs2 : Absent bitTbl 512 s2.dmem := by rw [h2.dmem, h1.dmem]; exact habs
  refine nt_b237 P V c lo hi s2 _ hm2 habs2 hrsp2 hnlt hcn hlo hhi h08 hbx2 hr122 hrcx2
    (fun hlc s3 h3 => ?_) (fun hcl s3 h3 => ?_)
  · -- `lo ≤ c`
    have g : ∀ r : Reg64, r ≠ .rax → r ≠ .rdi → r ≠ .rbp → s3.regs.get64 r = s2.regs.get64 r :=
      fun r a b c' => h3.regs r (by simp [a, b, c'])
    have hm3 : s3.dmem =⋆ Body P V := by rw [h3.dmem]; exact hm2
    have habs3 : Absent bitTbl 512 s3.dmem := by rw [h3.dmem]; exact habs2
    refine nt_b272 P V c hi s3 _ hm3 habs3 (by rw [show s3.regs.rsp.toBitVec = s2.regs.rsp.toBitVec from g .rsp (by simp) (by simp) (by simp)]; exact hrsp2)
      hnlt hcn hhi h08 (by rw [show s3.regs.rbx.toBitVec = s2.regs.rbx.toBitVec from g .rbx (by simp) (by simp) (by simp)]; exact hbx2)
      (by rw [show s3.regs.rcx.toBitVec = s2.regs.rcx.toBitVec from g .rcx (by simp) (by simp) (by simp)]; exact hrcx2) (fun hch s4 e1 e2 e3 h4 => ?_)
      (fun hhc s4 h4 => ?_)
    · obtain ⟨b, hbv, hbn⟩ := hb hlc hch
      have g4 : ∀ r : Reg64, r ≠ .rax → r ≠ .rdi → r ≠ .rbp → s4.regs.get64 r = s2.regs.get64 r :=
        fun r a b c' => (h4 r (by simp)).trans (g r a b c')
      refine nt_b286' P V c i e b lo hi s s4 _ (by rw [e1]; exact hm3) (by rw [e1]; exact habs3)
        (by rw [show s4.regs.rsp.toBitVec = s2.regs.rsp.toBitVec from g4 .rsp (by simp) (by simp) (by simp)]; exact hrsp2) hnlt hcn hie hen hbv hbn h10 h38
        (by rw [show s4.regs.rbp.toBitVec = s3.regs.rbp.toBitVec from h4 .rbp (by simp)]; exact h3.rbp)
        (by rw [show s4.regs.rbx.toBitVec = s2.regs.rbx.toBitVec from g4 .rbx (by simp) (by simp) (by simp)]; exact hbx2)
        (by rw [show s4.regs.r14.toBitVec = s2.regs.r14.toBitVec from g4 .r14 (by simp) (by simp) (by simp)]; exact hr142)
        (by rw [show s4.regs.r12.toBitVec = s2.regs.r12.toBitVec from g4 .r12 (by simp) (by simp) (by simp)]; exact hr122)
        (by rw [show s4.regs.rcx.toBitVec = s2.regs.rcx.toBitVec from g4 .rcx (by simp) (by simp) (by simp)]; exact hrcx2)
        (by rw [show s4.regs.r13.toBitVec = s2.regs.r13.toBitVec from g4 .r13 (by simp) (by simp) (by simp)]; exact hr132)
        (by rw [show s4.regs.r15.toBitVec = s2.regs.r15.toBitVec from g4 .r15 (by simp) (by simp) (by simp)]; exact hr152)
        (by rw [e2, h3.rom, hrom2]) (by rw [e3, h3.df, hdf2])
        (fun hi s5 h5 => .done _ (Or.inl ⟨rfl, hi, hlc, hch, h5⟩))
        (fun hi s5 h5 => .done _ (Or.inr (Or.inl ⟨rfl, hi, hlc, hch, h5⟩)))
    · exact .done _ (Or.inr (Or.inr (Or.inr ⟨rfl, hlc, hhc, s3,
        ⟨by rw [h3.rom, hrom2], by rw [h3.df, hdf2],
         by rw [show s3.regs.rbx.toBitVec = s2.regs.rbx.toBitVec from g .rbx (by simp) (by simp) (by simp)]; exact hbx2,
         by rw [show s3.regs.r12.toBitVec = s2.regs.r12.toBitVec from g .r12 (by simp) (by simp) (by simp)]; exact hr122,
         by rw [show s3.regs.rcx.toBitVec = s2.regs.rcx.toBitVec from g .rcx (by simp) (by simp) (by simp)]; exact hrcx2,
         by rw [show s3.regs.r14.toBitVec = s2.regs.r14.toBitVec from g .r14 (by simp) (by simp) (by simp)]; exact hr142,
         by rw [show s3.regs.r13.toBitVec = s2.regs.r13.toBitVec from g .r13 (by simp) (by simp) (by simp)]; exact hr132,
         by rw [show s3.regs.r15.toBitVec = s2.regs.r15.toBitVec from g .r15 (by simp) (by simp) (by simp)]; exact hr152⟩, h3.rbp, h4⟩)))
  · -- `c < lo`: the first `call memset`
    exact .done _ (Or.inr (Or.inr (Or.inl ⟨rfl, hcl, s2,
      ⟨hrom2, hdf2, hbx2, hr122, hrcx2, hr142, hr132, hr152⟩, h3⟩)))

/-- **Back from the first `memset`** (`L408166`): `bmin = c`, then `L4081af`. -/
theorem nt_seg264 (P : RP) (V : BV) (c lo hi i e : Nat) (s : MachineData)
    (hm : s.dmem =⋆ Body P { ntVc V c lo hi with bk := ntZero V.bk c (lo - c) })
    (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hcl : c < lo) (hlh : lo ≤ hi) (hhi : hi ≤ P.n) (hie : i ≤ e) (hen : e < P.n)
    (h10 : BitVec.ofInt 64 (V.fr .s10) = cellAddr 4 P.pcnt i)
    (h38 : BitVec.ofInt 64 (V.fr .s38) = cellAddr 4 P.pl (e + 1))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (hrbp : s.regs.rbp.toBitVec = cellAddr 4 P.pB c)
    (hr14 : s.regs.r14.toBitVec = cellAddr 4 P.pl i)
    (hr13 : s.regs.r13.toBitVec = P.pS)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) :
    Eventually (step1 refineProg.toExecutable)
      (RPost P (ntV6 { ntVc V c lo hi with bk := ntZero V.bk c (lo - c) } P c i) c hi i e s
        fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 264⟩ := by
  refine nt_b264 P { ntVc V c lo hi with bk := ntZero V.bk c (lo - c) } c lo hi s _ hm hrsp hnlt hcl hlh hhi
    (by simp [ntVc, setF]) (by simp [ntVc, setF]) (by simp [ntVc, setF]) hrbx hr12 fun s1 h1 => ?_
  have g : ∀ r : Reg64, r ≠ .rax → r ≠ .rcx → r ≠ .r9 → r ≠ .r11 → r ≠ .r12 →
      s1.regs.get64 r = s.regs.get64 r := fun r a b c' d e' => h1.regs r (by simp [a, b, c', d, e'])
  refine nt_b286' P { ntVc V c lo hi with bk := ntZero V.bk c (lo - c) } c i e 0 c hi s s1 _ (by rw [h1.dmem]; exact hm) (by rw [h1.dmem]; exact habs)
    (by rw [show s1.regs.rsp.toBitVec = s.regs.rsp.toBitVec from g .rsp (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hrsp)
    hnlt (by omega) hie hen (by simp only [ntZero]; rw [if_pos (by omega)]; rfl) (by omega)
    (by simp only [ntVc, setF]; simpa using h10) (by simp only [ntVc, setF]; simpa using h38)
    (by rw [show s1.regs.rbp.toBitVec = s.regs.rbp.toBitVec from g .rbp (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hrbp)
    (by rw [show s1.regs.rbx.toBitVec = s.regs.rbx.toBitVec from g .rbx (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hrbx)
    (by rw [show s1.regs.r14.toBitVec = s.regs.r14.toBitVec from g .r14 (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hr14)
    h1.r12 h1.rcx
    (by rw [show s1.regs.r13.toBitVec = s.regs.r13.toBitVec from g .r13 (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hr13)
    (by rw [show s1.regs.r15.toBitVec = s.regs.r15.toBitVec from g .r15 (by simp) (by simp) (by simp) (by simp) (by simp)]; exact hr15)
    h1.rom h1.df (fun hi s2 h2 => .done _ (Or.inl ⟨rfl, hi, h2⟩))
    (fun hi s2 h2 => .done _ (Or.inr ⟨rfl, hi, h2⟩))

/-- **Back from the second `memset`** (`L4081ad`): `bmax = c`, then `L4081af`. -/
theorem nt_seg285 (P : RP) (V : BV) (c lo hi i e : Nat) (s : MachineData)
    (hm : s.dmem =⋆ Body P { V with bk := ntZero V.bk (hi + 1) (c - hi) })
    (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hhc : hi < c) (hcn : c ≤ P.n) (hie : i ≤ e) (hen : e < P.n)
    (h10 : BitVec.ofInt 64 (V.fr .s10) = cellAddr 4 P.pcnt i)
    (h38 : BitVec.ofInt 64 (V.fr .s38) = cellAddr 4 P.pl (e + 1))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (hrbp : s.regs.rbp.toBitVec = cellAddr 4 P.pB c)
    (hr14 : s.regs.r14.toBitVec = cellAddr 4 P.pl i)
    (hr13 : s.regs.r13.toBitVec = P.pS)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) :
    Eventually (step1 refineProg.toExecutable)
      (RPost P (ntV6 { V with bk := ntZero V.bk (hi + 1) (c - hi) } P c i) lo c i e s
        fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 285⟩ := by
  refine nt_b285 P c s _ hrbx fun s1 e1 e2 e3 h1 hcx => ?_
  have g : ∀ r : Reg64, r ≠ .rcx → s1.regs.get64 r = s.regs.get64 r := fun r a => h1 r (by simp [a])
  refine nt_b286' P { V with bk := ntZero V.bk (hi + 1) (c - hi) } c i e 0 lo c s s1 _ (by rw [e1]; exact hm) (by rw [e1]; exact habs)
    (by rw [show s1.regs.rsp.toBitVec = s.regs.rsp.toBitVec from g .rsp (by simp)]; exact hrsp)
    hnlt hcn hie hen (by simp only [ntZero]; rw [if_pos (by omega)]; rfl) (by omega) h10 h38
    (by rw [show s1.regs.rbp.toBitVec = s.regs.rbp.toBitVec from g .rbp (by simp)]; exact hrbp)
    (by rw [show s1.regs.rbx.toBitVec = s.regs.rbx.toBitVec from g .rbx (by simp)]; exact hrbx)
    (by rw [show s1.regs.r14.toBitVec = s.regs.r14.toBitVec from g .r14 (by simp)]; exact hr14)
    (by rw [show s1.regs.r12.toBitVec = s.regs.r12.toBitVec from g .r12 (by simp)]; exact hr12)
    hcx
    (by rw [show s1.regs.r13.toBitVec = s.regs.r13.toBitVec from g .r13 (by simp)]; exact hr13)
    (by rw [show s1.regs.r15.toBitVec = s.regs.r15.toBitVec from g .r15 (by simp)]; exact hr15)
    e2 e3 (fun hi s2 h2 => .done _ (Or.inl ⟨rfl, hi, h2⟩))
    (fun hi s2 h2 => .done _ (Or.inr ⟨rfl, hi, h2⟩))

end

end Track4.Fn.RefineP
