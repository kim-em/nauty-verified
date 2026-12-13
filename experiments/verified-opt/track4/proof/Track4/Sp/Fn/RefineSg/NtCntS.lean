import Track4.Sp.Fn.RefineSg.NtCount
import Track4.Sp.Fn.RefineSg.NtCntP

/-!
# `refine_sg`'s nontrivial pass: the neighbour loop's intermediate states

`sX P st W` is the pass's model state `withScrX st W`. For the neighbour `j = e[v[lab q] + r]`:
`IK` (474, `L40b1dc`): after it, the count state `cE (r + 1)`; `IJ` (472, `L40b1d8`): before
`HITS[j]++`, the count state `d` with `cE (r + 1)` its increment; `IM` (488): `j`'s cell `k` not
yet marked; `CL` (494, `L40b220`): the first-touch clearing of `k`'s cell at position `p`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open Hex.GraphIso.Nauty (IsCell)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

/-- The pass's model state. -/
abbrev sX (P : RP) (st : RefineSt P.n) (W : Nat → Int) : RefineSt P.n := withScrX st W

/-- The `r`-th neighbour of position `q`. -/
abbrev nbr (P : RP) (st : RefineSt P.n) (q r : Nat) : Nat :=
  (Graph.ofGraph P.G).neighbor (P.G.offsets[st.lab[q]!]! + r)

/-- **`L40b1dc`** (474): neighbour `r` done; `rdx` still at it. -/
structure IK (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r : Nat)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < deg P.g (sX P st V0.w3) q
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 (4 * q)
  s08 : S08L P V
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (cE P st V0.w3 split q (r + 1)).2.2.size
  crel : CR P V0 V (cE P st V0.w3 split q (r + 1))
  rdx : s.regs.rdx.toBitVec = P.L.e + 4#64 * BitVec.ofNat 64 (P.G.offsets[st.lab[q]!]! + r)
  rbp : s.regs.rbp.toBitVec = P.L.e + 4#64 *
    BitVec.ofNat 64 (P.G.offsets[st.lab[q]!]! + deg P.g (sX P st V0.w3) q)

/-- **`L40b1d8`** (472): `HITS[j]++` next, `rsi = 4 j`; `d` is the count state before it. -/
structure IJ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r : Nat)
    (d : CS) (j : Nat) (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < deg P.g (sX P st V0.w3) q
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 (4 * q)
  s08 : S08L P V
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 d.2.2.size
  crel : CR P V0 V d
  hj : j < P.n
  edge : cE P st V0.w3 split q (r + 1) = (d.1, d.2.1.set! j (d.2.1[j]! + 1), d.2.2)
  small : d.2.1[j]! + 1 < 2 ^ 31
  rsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * j)
  rdx : s.regs.rdx.toBitVec = P.L.e + 4#64 * BitVec.ofNat 64 (P.G.offsets[st.lab[q]!]! + r)
  rbp : s.regs.rbp.toBitVec = P.L.e + 4#64 *
    BitVec.ofNat 64 (P.G.offsets[st.lab[q]!]! + deg P.g (sX P st V0.w3) q)

/-- The facts about `j = nbr q r` with a fresh cell `k` (not the sentinel, not marked). -/
structure Fr (P : RP) (st : RefineSt P.n) (W : Nat → Int) (split q r : Nat) (j k : Nat) : Prop where
  hj : j < P.n
  ej : j = nbr P st q r
  hk : k < P.n
  hkj : (sX P st W).cellstart[j]! = k
  cell : IsCell st.ptn P.level k ((sX P st W).cellend[k]! + 1 - k) ∧ k < (sX P st W).cellend[k]! ∧
    (sX P st W).cellend[k]! < P.n
  fresh : (cE P st W split q r).1[k]! ≠ (sX P st W).stamp + 1
  /-- room in `HITCELL` and the hit count after the increment -/
  tsz : (cE P st W split q r).2.2.size + 1 ≤ P.n
  small : (cE P st W split q (r + 1)).2.1[j]! < 2 ^ 31

/-- **488**: `k = CELLSTART[j]` is a fresh cell; `rax = k`, `ecx = k`, `rdi = &vmark1[k]`. -/
structure IM (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r : Nat)
    (j k : Nat) (s : MachineData) : Prop where
  ih : IH t P st split V0 V q r s
  fr : Fr P st V0.w3 split q r j k
  rsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * j)
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 k
  rcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 k
  rdi : s.regs.rdi.toBitVec = cellAddr 2 P.pm1 k

/-- **`L40b220`** (494): clearing `HITS` over `k`'s cell, at position `p`; `k` marked and pushed. -/
structure CL (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r : Nat)
    (j k p : Nat) (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < deg P.g (sX P st V0.w3) q
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 (4 * q)
  s08 : S08L P V
  fr : Fr P st V0.w3 split q r j k
  hkp : k ≤ p
  hpe : p ≤ (sX P st V0.w3).cellend[k]!
  crel : CRel P V0.st1 V0.w3 ((cE P st V0.w3 split q r).1.set! k ((sX P st V0.w3).stamp + 1))
    (clearTo (sX P st V0.w3).lab (cE P st V0.w3 split q r).2.1 k p)
    ((cE P st V0.w3 split q r).2.2.push k) V.w3 V.w4 V.mk1
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (4 * p)
  rsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * j)
  rdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 ((cE P st V0.w3 split q r).2.2.size + 1)
  rdx : s.regs.rdx.toBitVec = P.L.e + 4#64 * BitVec.ofNat 64 (P.G.offsets[st.lab[q]!]! + r)
  rbp : s.regs.rbp.toBitVec = P.L.e + 4#64 *
    BitVec.ofNat 64 (P.G.offsets[st.lab[q]!]! + deg P.g (sX P st V0.w3) q)

section
variable {t : MachineData} {P : RP} {st : RefineSt P.n} {V0 V : BV}

/-- `NC` at a state with the same memory and the registers it names. -/
theorem NC.congr {s s' : MachineData} (h : NC t P st V0 V s) (hd : s'.df = s.df)
    (hm : s'.dmem = s.dmem) (ho : s'.rom = s.rom) (hsp : s'.regs.rsp = s.regs.rsp)
    (h15 : s'.regs.r15 = s.regs.r15) (h12 : s'.regs.r12 = s.regs.r12)
    (h11 : s'.regs.r11 = s.regs.r11) (h14 : s'.regs.r14 = s.regs.r14)
    (h10 : s'.regs.r10 = s.regs.r10) (hbx : s'.regs.rbx = s.regs.rbx)
    (h13 : s'.regs.r13 = s.regs.r13) (h9 : s'.regs.r9 = s.regs.r9) : NC t P st V0 V s' :=
  { h with
    at_ := ⟨⟨by rw [hsp]; exact h.at_.mach.rsp, by rw [hd]; exact h.at_.mach.df,
      ⟨by rw [ho]; exact h.at_.mach.rom.1, by rw [hm]; exact h.at_.mach.rom.2⟩⟩, h.at_.fr, by rw [hm]; exact h.at_.mem⟩
    regs := ⟨by rw [h15]; exact h.regs.lab, by rw [h12]; exact h.regs.ptn,
      by rw [h11]; exact h.regs.level⟩
    r14 := by rw [h14]; exact h.r14
    r10 := by rw [h10]; exact h.r10
    rbx := by rw [hbx]; exact h.rbx
    r13 := by rw [h13]; exact h.r13
    r9 := by rw [h9]; exact h.r9 }

/-- `NC` after a store: new memory and values `V'` agreeing with `V` on the fields `NC` fixes. -/
theorem NC.store {s s' : MachineData} {V' : BV} (h : NC t P st V0 V s) (hd : s'.df = s.df)
    (ho : s'.rom = s.rom) (hsp : s'.regs.rsp = s.regs.rsp)
    (h15 : s'.regs.r15 = s.regs.r15) (h12 : s'.regs.r12 = s.regs.r12)
    (h11 : s'.regs.r11 = s.regs.r11) (h14 : s'.regs.r14 = s.regs.r14)
    (h10 : s'.regs.r10 = s.regs.r10) (hbx : s'.regs.rbx = s.regs.rbx)
    (h13 : s'.regs.r13 = s.regs.r13) (h9 : s'.regs.r9 = s.regs.r9)
    (hm : s'.dmem =⋆ Body P V') (hab : Track4.Absent sparseBit 512 s'.dmem)
    (hfr : FrOk t P V'.fr) (e1 : V'.lab = V.lab) (e2 : V'.ptn = V.ptn) (e3 : V'.nc = V.nc)
    (e4 : V'.aw = V.aw) (e5 : V'.w1 = V.w1) (e6 : V'.w2 = V.w2) (e7 : V'.st1 = V.st1)
    (e8 : V'.mk2 = V.mk2) (e9 : V'.st2 = V.st2) (f24 : V'.fr .s24 = V.fr .s24)
    (f28 : V'.fr .s28 = V.fr .s28) (f40 : V'.fr .s40 = V.fr .s40) (f18 : V'.fr .s18 = V.fr .s18) :
    NC t P st V0 V' s' :=
  ⟨⟨⟨by rw [hsp]; exact h.at_.mach.rsp, by rw [hd]; exact h.at_.mach.df,
      ⟨by rw [ho]; exact h.at_.mach.rom.1, hab⟩⟩, hfr, hm⟩,
    e1.trans h.vlab, e2.trans h.vptn, e3.trans h.vnc, e4.trans h.vaw, e5.trans h.vw1,
    e6.trans h.vw2, e7.trans h.vst1, e8.trans h.vmk2, e9.trans h.vst2, h.rep,
    ⟨by rw [h15]; exact h.regs.lab, by rw [h12]; exact h.regs.ptn, by rw [h11]; exact h.regs.level⟩,
    f24.trans h.fr24, f28.trans h.fr28, f40.trans h.fr40, by rw [f18]; exact h.s18,
    by rw [h14]; exact h.r14, by rw [h10]; exact h.r10, by rw [hbx]; exact h.rbx,
    by rw [h13]; exact h.r13, by rw [h9]; exact h.r9⟩

end

end Track4.Sp.Fn.RefineSg
