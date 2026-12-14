import Track4.Sp.Fn.Search.Firstpath.Child

/-!
# `firstpathnode0`: the child call (index 186 or 336) through the node contracts

* `seg_oc`, `seg_fc`: the `call`s to `othernode0` (186) and `firstpathnode0` (336).
* `AtCh`: after the child returns (index 187 or 337).
* `child_proc`: `AtFx` to `AtCh`, through `NodesAt dR G S (level + 1)` (the induction
  hypothesis of `nodes_spec`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep bitAt)
open Track4.Sp.IO (OutState)

section C
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`call othernode0`** (index 186). -/
theorem seg_oc (E : Env) (b : FP → Int) (s : MachineData) (X : Mem 64 → Prop) (D : Nat)
    (hD : 144 + D ≤ E.D) (hED' : E.D < 2 ^ 64) (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 187 + -4258 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.r8 = s.regs.r8 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 187) (E.a - BitVec.ofNat 64 8) ⋆
        (Reserve D (E.a - BitVec.ofNat 64 8) ⋆ ((frameR E.a).At b ⋆ (Low E 0 D ⋆ X)))))
      ⟨s, chunk020.toExecutable.addrOf 186⟩ := by
  rw [body_call E 0 D (by omega) hED', Owned.zero, emp_sep] at hm
  have hm' : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (Reserve D (E.a - BitVec.ofNat 64 8) ⋆
      ((frameR E.a).At b ⋆ (Low E 0 D ⋆ X))) := hm
  obtain ⟨bs, hl, h0⟩ := owned_pull hm'
  sym =>
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 8 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`call firstpathnode0`** (index 335, the label `L4034b8`, and 336). -/
theorem seg_fc (E : Env) (b : FP → Int) (s : MachineData) (X : Mem 64 → Prop) (D : Nat)
    (hD : 144 + D ≤ E.D) (hED' : E.D < 2 ^ 64) (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 337 + -1293 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.r8 = s.regs.r8 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 337) (E.a - BitVec.ofNat 64 8) ⋆
        (Reserve D (E.a - BitVec.ofNat 64 8) ⋆ ((frameR E.a).At b ⋆ (Low E 0 D ⋆ X)))))
      ⟨s, chunk020.toExecutable.addrOf 335⟩ := by
  rw [body_call E 0 D (by omega) hED', Owned.zero, emp_sep] at hm
  have hm' : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (Reserve D (E.a - BitVec.ofNat 64 8) ⋆
      ((frameR E.a).At b ⋆ (Low E 0 D ⋆ X))) := hm
  obtain ⟨bs, hl, h0⟩ := owned_pull hm'
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 8 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩

end C

section targets
set_option maxRecDepth 100000

/-- The return address of the `call othernode0` (index 186). -/
noncomputable abbrev oret : Int64 := (letI := chunk020_layout; chunk020.toExecutable.addrOf 187)
/-- The return address of the `call firstpathnode0` (index 336). -/
noncomputable abbrev fret : Int64 := (letI := chunk020_layout; chunk020.toExecutable.addrOf 337)

set_option maxHeartbeats 0 in
theorem oret_target : oret + -4258 = sparseOthernode0 := by
  rw [sparseOthernode0, ← chunk019_addrOf' 0 (by decide)]
  decide +kernel

set_option maxHeartbeats 0 in
theorem fret_target : fret + -1293 = sparseFirstpathnode0 := by
  rw [sparseFirstpathnode0, ← chunk020_addrOf' 0 (by decide)]
  decide +kernel

end targets

/-- The child's result: `hexNode (tv == tv1) … (level + 1) (ncv + 1) (child true level tc tv s')`. -/
abbrev chR {n : Nat} (ctx : Hex.SparseGraph n) (level ncv tc tv1 tv : Nat) (s' : Search n) :
    Hex.GraphIso.Nauty.Exit × Search n :=
  hexNode (tv == tv1) ctx (level + 1) (ncv + 1) (Track4SpSweep.childP true level tc tv s')

/-- After the child returns (index 187 or 337): the statics hold the child's result state, the
output has the child's emissions appended, `eax` is the child's return value. -/
def AtCh (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (chain0 : List TcNode)
    (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (O : List UInt8) (R : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat) (os0 os : OS) (s : MachineData) : Prop :=
  os.stdin = os0.stdin ∧
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    level + 1 ≤ chain.length ∧
    Body E (fxB b tv) (NautyStatics S ctx (chR ctx level ncv tc.toNat tv1 tv s').2 false
      (exitValue (level + 1) (chR ctx level ncv tc.toNat tv1 tv s').1).2 chain ⋆
      (Heap ⋆ (OutState os.out (O ++ decimalLines
        (emWords ctx (tv == tv1) (level + 1) (ncv + 1)
          (Track4SpSweep.childP true level tc.toNat tv s'))) ⋆ R))) s ∧
    Saved E b ∧
    b .nc = ncv ∧ b .tcThis = nd.1.toInt ∧ b .v08 = tv1 ∧ b .labS = E.t.regs.rdi.toBitVec.toInt ∧
    b .lvl1 = ((level + 1 : Nat) : Int) ∧ b .tc = tc ∧ b .tcsz = tcsz ∧
    SetRep tw S.M cl ∧ nd.2.2 = words tw ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 idx ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 tv ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 tv ∧
    s.regs.rax.toBitVec.setWidth 32 =
      BitVec.ofInt 32 (exitValue (level + 1) (chR ctx level ncv tc.toNat tv1 tv s').1).1 ∧
    (∀ tg sh, (chR ctx level ncv tc.toNat tv1 tv s').1 = .unwind tg sh → tg < level + 1)

theorem tcParent_succ {chain : List TcNode} {level : Nat} {nd : TcNode} (h1 : 1 ≤ level)
    (h : chain[level - 1]? = some nd) : tcParent chain (level + 1) = nd.1 := by
  simp only [tcParent, show ¬ (level + 1 ≤ 1) by omega, ite_false,
    show level + 1 - 2 = level - 1 by omega, h]
  rfl

theorem chain_keep {chain chain' : List TcNode} {level : Nat} {nd : TcNode} (h1 : 1 ≤ level)
    (h : chain[level - 1]? = some nd) (ht : chain'.take level = chain.take level) :
    chain'[level - 1]? = some nd ∧ chain'.take (level - 1) = chain.take (level - 1) := by
  constructor
  · have e := congrArg (fun l : List TcNode => l[level - 1]?) ht
    simp only [List.getElem?_take, show level - 1 < level by omega, if_true] at e
    rw [e, h]
  · have e := congrArg (List.take (level - 1)) ht
    simp only [List.take_take, show min (level - 1) level = level - 1 by omega] at e
    exact e

set_option maxHeartbeats 4000000 in
/-- **The child call through the node contracts**: from the callee's entry (after the `call`)
to its return at `ra`, through `NodesAt dR G S (level + 1)`. -/
theorem node_call (dR : Nat) (E : Env) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc)
    (ra : Int64) (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat)
    (O : List UInt8) (R : Mem 64 → Prop) (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat)
    (b : FP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64)
    (t : MachineData) (os : OS) (Gp : Proc → Prop)
    (hD : E.D = nodeStack n level dR) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hN : NodesAt dR G S (level + 1))
    (hsw : Track4SpSweep.SweepOkFirst G level ncv tc.toNat tv1 cl (some tv) s')
    (hnd : chain[level - 1]? = some nd) (hok : ChainOk S.M chain)
    (htake : chain.take (level - 1) = chain0.take (level - 1))
    (hsv : Saved E b) (hbnc : b .nc = ncv) (hbtc : b .tcThis = nd.1.toInt) (hbv8 : b .v08 = tv1)
    (hblab : b .labS = E.t.regs.rdi.toBitVec.toInt) (hblv : b .lvl1 = ((level + 1 : Nat) : Int))
    (hbtc' : b .tc = tc) (hbtcsz : b .tcsz = tcsz) (hrep : SetRep tw S.M cl) (hnd2 : nd.2.2 = words tw)
    (hrsp : t.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8) (hdf : t.df = false)
    (hr15 : t.regs.r15.toBitVec = nd.2.1) (hr14 : t.regs.r14 = E.t.regs.rsi)
    (hrbx : t.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32)
    (hrbp : t.regs.rbp.toBitVec = BitVec.ofNat 64 idx)
    (hr12 : t.regs.r12.toBitVec = BitVec.ofNat 64 tv) (hr13 : t.regs.r13.toBitVec = BitVec.ofNat 64 tv)
    (hrsi : t.regs.rsi = E.t.regs.rsi) (hrdi : t.regs.rdi.toBitVec = E.t.regs.rdi.toBitVec)
    (hr8 : t.regs.r8.toBitVec = nd.1)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (level + 1))
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (ncv + 1))
    (hm : t.dmem =⋆ RetCell ra (E.a - BitVec.ofNat 64 8) ⋆
      (Reserve (nodeStack n (level + 1) dR) (E.a - BitVec.ofNat 64 8) ⋆
        ((frameR E.a).At (fxB b tv) ⋆ (Low E 0 (nodeStack n (level + 1) dR) ⋆
          (NautyStatics S (ctxOf G) (Track4SpSweep.childP true level tc.toNat tv s') (tv == tv1)
            false chain ⋆ (Heap ⋆ (OutState os.out O ⋆ R)))))))
    (hT : Tabs t)
    (hk : ∀ os1 s1, AtCh E S (ctxOf G) chain0 level ncv tc tv1 tcsz O R tv cl s' idx os os1 s1 →
      Tabs s1 → Eventually (Proc.step sparseImage) Gp ⟨⟨s1, ra⟩, os1, none⟩) :
    Eventually (Proc.step sparseImage) Gp ⟨⟨t, nodeEntry (tv == tv1)⟩, os, none⟩ := by
  have hS : S.Ok n := (NautyStatics.open (fp_conv (by ac_rfl) hm :
    t.dmem =⋆ NautyStatics S (ctxOf G) (Track4SpSweep.childP true level tc.toNat tv s') (tv == tv1)
      false chain ⋆ (RetCell ra (E.a - BitVec.ofNat 64 8) ⋆
      (Reserve (nodeStack n (level + 1) dR) (E.a - BitVec.ofNat 64 8) ⋆
        ((frameR E.a).At (fxB b tv) ⋆ (Low E 0 (nodeStack n (level + 1) dR) ⋆
          (Heap ⋆ (OutState os.out O ⋆ R)))))))).2.1
  have hNO := Track4SpSweep.sparseNodeOk_child hS.n0 hsw
  obtain ⟨hlv, hncn⟩ := Track4SpSweep.nodeOk_bounds hNO.1
  have h1 : 1 ≤ level := by obtain ⟨⟨_, _, _, h1, _⟩, _⟩ := hsw; exact h1
  have hlen : level ≤ chain.length := by
    have := (List.getElem?_eq_some_iff.1 hnd).1; omega
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine ProcSpec.call (hN (tv == tv1) (Track4SpSweep.childP true level tc.toNat tv s') (ncv + 1)
    chain O ((frameR E.a).At (fxB b tv) ⋆ (Low E 0 (nodeStack n (level + 1) dR) ⋆ R)) ra)
    ⟨⟨?_, hdf, ?_⟩, by rw [hrdi, hlab], by rw [hrsi, hptn], hrdx, hrcx,
      by rw [hr8, tcParent_succ h1 hnd], hT, by omega, hok, by omega, hlv, hncn, hNO⟩ ?_
  · show t.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; simp only [Env.a]; bv_omega
  · rw [hrsp]; exact fp_conv (by ac_rfl) hm
  rintro os' s2 ⟨hstdin, ⟨chain', hlen', hok', htake', hrsp2, hdf2, ⟨sbx, sbp, s12, s13, s14, s15⟩,
    hm2⟩, hrax, hunw, hT2⟩
  obtain ⟨hnd', htake''⟩ := chain_keep h1 hnd htake'
  refine hk os' s2 ⟨hstdin, b, chain', nd, tw, hnd', hok', htake''.trans htake, hlen', ?_, hsv,
    hbnc, hbtc, hbv8, hblab, hblv, hbtc', hbtcsz, hrep, hnd2, ?_, hdf2,
    by rw [s15, hr15], by rw [s14, hr14], by rw [sbx, hrbx], by rw [sbp, hrbp], by rw [s12, hr12],
    by rw [s13, hr13], hrax, hunw⟩ hT2
  · unfold Body
    rw [body_call E 0 (nodeStack n (level + 1) dR) (by rw [hD]; simp only [nodeStack, nodeK]; omega) hED', Owned.zero, emp_sep]
    rw [hrsp] at hm2
    exact fp_conv (by ac_rfl) hm2
  · rw [hrsp2, hrsp]; bv_omega

set_option maxHeartbeats 4000000 in
/-- **The child call** (index 186 or 336 to its return at 187 or 337). -/
theorem child_proc (dR : Nat) (E : Env) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat)
    (O : List UInt8) (R : Mem 64 → Prop) (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat)
    (s : MachineData) (os : OS) (Gp : Proc → Prop)
    (hD : E.D = nodeStack n level dR) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hN : NodesAt dR G S (level + 1))
    (hsw : Track4SpSweep.SweepOkFirst G level ncv tc.toNat tv1 cl (some tv) s')
    (hA : AtFx E S (ctxOf G) (tv == tv1) false chain0 level ncv tc tv1 tcsz (OutState os.out O ⋆ R)
      tv cl s' idx s) (hT : Tabs s)
    (hk : ∀ os1 s1, AtCh E S (ctxOf G) chain0 level ncv tc tv1 tcsz O R tv cl s' idx os os1 s1 →
      Tabs s1 → Eventually (Proc.step sparseImage) Gp
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf
          (if tv = tv1 then 337 else 187))⟩, os1, none⟩) :
    Eventually (Proc.step sparseImage) Gp
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf
        (if tv = tv1 then 335 else 186))⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc', hbtcsz,
    hrep, hnd2, hrsp, hdf, hr15, hr14, hrbx, hrbp, hr12, hr13, hrsi, hrdi, hr8, hrdx, hrcx⟩ := hA
  rw [Track4SpSweep.NautyStatics_childP] at hB
  have hS : S.Ok n := by
    have h : s.dmem =⋆ (frameR E.a).At (fxB b tv) ⋆ (Outer E ⋆ (NautyStatics S (ctxOf G)
      (Track4SpSweep.childP true level tc.toNat tv s') (tv == tv1) false chain ⋆
      (Heap ⋆ (OutState os.out O ⋆ R)))) := hB
    exact (NautyStatics.open (fp_conv (by ac_rfl) h : s.dmem =⋆ NautyStatics S (ctxOf G)
      (Track4SpSweep.childP true level tc.toNat tv s') (tv == tv1) false chain ⋆
      ((frameR E.a).At (fxB b tv) ⋆ (Outer E ⋆ (Heap ⋆ (OutState os.out O ⋆ R)))))).2.1
  have hlv := (Track4SpSweep.nodeOk_bounds (Track4SpSweep.sparseNodeOk_child hS.n0 hsw).1).1
  by_cases h : tv = tv1
  · rw [if_pos h] at hk ⊢
    refine run020 (seg_fc E (fxB b tv) s _ (nodeStack n (level + 1) dR)
      (by rw [hD]; simp only [nodeStack, nodeK]; omega) hED' hrsp hB) hT ?_
    rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrcx1, hr81, hrbx1, hrbp1, hr121, hr131, hr141,
      hr151, hdf1, hm1⟩ hT1
    simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrcx1 hr81 hrbx1 hrbp1 hr121 hr131 hr141 hr151 hdf1 hm1 hT1
    subst hpc1
    show Eventually (Proc.step sparseImage) Gp (⟨⟨t1, fret + -1293⟩, os, none⟩ : Proc)
    rw [fret_target, show sparseFirstpathnode0 = nodeEntry (tv == tv1) by simp [nodeEntry, h]]
    refine node_call dR E G S fret chain0 level ncv tc tv1 tcsz O R tv cl s' idx b chain nd tw t1 os Gp
      hD hED' hal hlab hptn hN hsw hnd hok htake hsv hbnc hbtc hbv8 hblab hblv hbtc' hbtcsz hrep hnd2
      hrsp1 (by rw [hdf1, hdf]) (by rw [hr151, hr15]) (by rw [hr141, hr14]) (by rw [hrbx1, hrbx])
      (by rw [hrbp1, hrbp]) (by rw [hr121, hr12]) (by rw [hr131, hr13]) (by rw [hrsi1, hrsi])
      (by rw [hrdi1, hrdi]) (by rw [hr81, hr8]) (by rw [hrdx1, hrdx]) (by rw [hrcx1, hrcx]) hm1 hT1 ?_
    intro os1 s1 hC hT1'
    exact hk os1 s1 hC hT1'
  · rw [if_neg h] at hk ⊢
    refine run020 (seg_oc E (fxB b tv) s _ (nodeStack n (level + 1) dR)
      (by rw [hD]; simp only [nodeStack, nodeK]; omega) hED' hrsp hB) hT ?_
    rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrcx1, hr81, hrbx1, hrbp1, hr121, hr131, hr141,
      hr151, hdf1, hm1⟩ hT1
    simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrcx1 hr81 hrbx1 hrbp1 hr121 hr131 hr141 hr151 hdf1 hm1 hT1
    subst hpc1
    show Eventually (Proc.step sparseImage) Gp (⟨⟨t1, oret + -4258⟩, os, none⟩ : Proc)
    rw [oret_target, show sparseOthernode0 = nodeEntry (tv == tv1) by simp [nodeEntry, h]]
    refine node_call dR E G S oret chain0 level ncv tc tv1 tcsz O R tv cl s' idx b chain nd tw t1 os Gp
      hD hED' hal hlab hptn hN hsw hnd hok htake hsv hbnc hbtc hbv8 hblab hblv hbtc' hbtcsz hrep hnd2
      hrsp1 (by rw [hdf1, hdf]) (by rw [hr151, hr15]) (by rw [hr141, hr14]) (by rw [hrbx1, hrbx])
      (by rw [hrbp1, hrbp]) (by rw [hr121, hr12]) (by rw [hr131, hr13]) (by rw [hrsi1, hrsi])
      (by rw [hrdi1, hrdi]) (by rw [hr81, hr8]) (by rw [hrdx1, hrdx]) (by rw [hrcx1, hrcx]) hm1 hT1 ?_
    intro os1 s1 hC hT1'
    exact hk os1 s1 hC hT1'

end Track4.Sp.Search.Firstpath
