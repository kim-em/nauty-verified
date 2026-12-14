import Track4.Sp.Fn.Search.Firstpath.TailProc
import Track4.Sp.Fn.Search.Firstpath.BodyPure

/-!
# `firstpathnode0`: the body composition

* `NodeK`: the continuation `nodeSpec`'s postcondition asks for, at the node's return;
* `int_proc`: off the leaf (`numcells != n`), from the hooks' exit (`AtTgt`, index 120 or 295)
  through `loop_entry`, `nx0_proc`, `l1_proc`, the child loop `loop_proc` and its two exits
  (`tail_proc`, `unwind_proc`) to the return;
* `LeafObl`: the leaf path's obligation (index 383, `numcells == n`), the one piece not yet
  proved;
* `body_first`: `nodeSpec dR G true …` at `level` from `NodesAt dR G S (level + 1)`, the dispatch
  bundle and `LeafObl`, via `head_proc`, `refproc`, `code_proc`, `choose_proc`, `hook_proc`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
set_option maxRecDepth 10000

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (OutState)

/-- What `nodeSpec`'s postcondition asks of the node's return (with `E.ra`), for the
continuation `Gp`. -/
def NodeK (E : Env) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc) (st : Search n)
    (level nc : Nat) (chain0 : List TcNode) (O : List UInt8) (R : Mem 64 → Prop) (os : OS)
    (Gp : Proc → Prop) : Prop :=
  ∀ (os1 : OS) (s1 : MachineData) (chain' : List TcNode), os1.stdin = os.stdin →
    level ≤ chain'.length → ChainOk S.M chain' → chain'.take (level - 1) = chain0.take (level - 1) →
    SysV.Ret E.D (NautyStatics S (ctxOf G) (hexNode true (ctxOf G) level nc st).2 false
        (exitValue level (hexNode true (ctxOf G) level nc st).1).2 chain' ⋆
      (Heap ⋆ (OutState os1.out (O ++ decimalLines (emWords (ctxOf G) true level nc st)) ⋆ R)))
      E.ra E.t s1 →
    s1.regs.rax.toBitVec.setWidth 32 =
      BitVec.ofInt 32 (exitValue level (hexNode true (ctxOf G) level nc st).1).1 →
    (∀ tg sh, (hexNode true (ctxOf G) level nc st).1 = .unwind tg sh → tg < level) →
    Tabs s1 → Eventually (Proc.step sparseImage) Gp ⟨⟨s1, E.ra⟩, os1, none⟩

section I
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
/-- **Off the leaf** (`numcells != n`): from the hooks' exit to the node's return. -/
theorem int_proc {UA : Prop} (dR : Nat) (hDB : Dispatch.DispatchBundle UA dR dR) (E : Env) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc)
    (st : Search n) (level nc : Nat) (chain0 : List TcNode) (O : List UInt8) (R : Mem 64 → Prop)
    (s : MachineData) (os : OS) (Gp : Proc → Prop)
    (hD : E.D = nodeStack n level dR) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (h1 : 1 ≤ level) (hln : level ≤ n) (hnok : sparseNodeOk G true level nc st)
    (hpf : Track4.Sp.NautyState.PartFacts n level (ncvOf (ctxOf G) level nc st)
      (st3 (ctxOf G) level nc st))
    (hN : NodesAt dR G S (level + 1)) (hnc : ncvOf (ctxOf G) level nc st ≠ n)
    (hA : AtTgt E S (ctxOf G) st true false chain0 level nc (OutState os.out O ⋆ R) s)
    (hT : Tabs s) (hk : NodeK E G S st level nc chain0 O R os Gp) :
    Eventually (Proc.step sparseImage) Gp
      ⟨⟨s, chunk020.toExecutable.addrOf (tgtIdx (ctxOf G) level nc st)⟩, os, none⟩ := by
  have hSok : S.Ok n := by
    obtain ⟨b, chain, nd, -, -, -, hm, -⟩ := hA
    exact (NautyStatics.open (body_ns hm)).2.1
  have hn0 := hSok.n0
  have hnl := hSok.nlt
  have hED144 : 144 ≤ E.D := by rw [hD]; simp only [nodeStack, nodeK]; omega
  have hED136 : 136 ≤ E.D := by omega
  have hbr := loop_bridge G hn0 hnl hnok
  have e1 : ncvOf (ctxOf G) level nc st = (vP (ctxOf G) level nc st).1 := hbr.1
  have e2 : (ctOf (ctxOf G) level nc st).1 = (ctP (ctxOf G) level nc st).1 := hbr.2.1
  have e3 : (ctOf (ctxOf G) level nc st).2.1 = (ctP (ctxOf G) level nc st).2.1 := hbr.2.2.1
  have e4 : (ctOf (ctxOf G) level nc st).2.2.1 = (ctP (ctxOf G) level nc st).2.2.1 := hbr.2.2.2.1
  have hsame : Same (st6 (ctxOf G) level nc st) (st6P (ctxOf G) level nc st) := hbr.2.2.2.2.1
  have hncP : (vP (ctxOf G) level nc st).1 ≠ n := fun h => hnc (e1.trans h)
  obtain ⟨tv1, hne, hsw⟩ := sweep_start G hn0 hnl hnok hncP
  have hne' : (ctOf (ctxOf G) level nc st).2.1.nextElem none = some tv1 := by rw [e3]; exact hne
  have htv1 : tv1 < n := VSet.mem_lt (VSet.nextElem_some hne).1
  have htc0 : 0 ≤ (ctP (ctxOf G) level nc st).1 := by
    rw [← e2]; exact ctOf_tc_nonneg hnc (ctx := ctxOf G) (level := level) (nc := nc) (st := st)
  have htc : (ctP (ctxOf G) level nc st).2.2.1 ≤ n := by
    rw [← e4]; exact ctOf_size_le (ctxOf G) level nc st h1 hpf hnc
  refine loop_entry hDB E S (ctxOf G) st true false chain0 level nc _ s os Gp hED144 hED' hal hrdx hptn
    h1 hln hnc hA hT ?_
  intro s1 hA1 hT1
  refine nx0_proc E S (ctxOf G) st true false chain0 level nc _ s1 os Gp hED144 hED' hal hA1 hT1 ?_
  intro s2 hA2 hT2
  refine l1_proc E S (ctxOf G) st true false chain0 level nc _ s2 os Gp tv1 hrdx hln hne' hA2 hT2 ?_
  intro s3 hA3 hT3
  have hA3' : AtHead E S (ctxOf G) (tv1 == tv1) false chain0 level (vP (ctxOf G) level nc st).1
      (ctP (ctxOf G) level nc st).1 tv1 (ctP (ctxOf G) level nc st).2.2.1 (OutState os.out O ⋆ R)
      tv1 (ctP (ctxOf G) level nc st).2.1 (st6P (ctxOf G) level nc st) 0 s3 := by
    rw [beq_self_eq_true, ← e1, ← e2, ← e3, ← e4]
    unfold AtHead at hA3 ⊢
    simp only [← NautyStatics_same hsame]
    exact hA3
  have hr := hexNode_int (ctxOf G) level nc st tv1 hln hncP hne
  have he := emWords_int (ctxOf G) level nc st tv1 h1 hln hncP hne
  simp only [nodeSw] at hr
  refine loop_proc dR E G S chain0 level (vP (ctxOf G) level nc st).1 (ctP (ctxOf G) level nc st).1
    tv1 (ctP (ctxOf G) level nc st).2.2.1 R Gp hD hED' hal hlab hptn hrdx htc0 h1 htv1 hN (n + 1) tv1
    (ctP (ctxOf G) level nc st).2.1 (st6P (ctxOf G) level nc st) 0 O os s3 (by omega) (by omega) hsw
    hA3' hT3 ?_ ?_
  · intro os1 s4 hdone hstdin ⟨x, cl', hA4⟩ hT4
    have hidx := sweep_index_le (ctxOf G) nautyInf 100 (nodeFuel n (level + 1)) level
      (vP (ctxOf G) level nc st).1 (ctP (ctxOf G) level nc st).1.toNat tv1 (n + 1) (some tv1)
      (ctP (ctxOf G) level nc st).2.1 0 (st6P (ctxOf G) level nc st)
    refine tail_proc E S (ctxOf G) chain0 level _ _ tv1 _ _ x cl' _ _ s4 os1 Gp hED136 hED' hrdx h1
      (by omega) (by omega) (by simp only [swR] at hidx ⊢; omega) hA4 hT4 ?_
    intro chain s5 hlen hok htk hret hrax hT5
    simp only [hdone] at hr
    rw [Track4SpSweep.NautyStatics_afterSweepP] at hret
    refine hk os1 s5 chain hstdin hlen hok htk ?_ ?_ ?_ hT5
    · rw [hr, he]; exact hret
    · rw [hr]
      show _ = BitVec.ofInt 32 ((level - 1 : Nat) : Int)
      rw [BitVec.ofInt_natCast]; exact hrax
    · rw [hr]; intro tg sh h
      simp only [Hex.GraphIso.Nauty.Generic.Exit.unwind.injEq] at h
      omega
  · intro os1 s4 tg sh hunw hstdin ⟨x, cl', idx', hA4⟩ hT4
    refine unwind_proc E S (ctxOf G) chain0 level _ _ tv1 _ _ x cl' _ sh idx' (tg : Int) s4 os1 Gp
      hED136 hED' hA4 hT4 ?_
    intro chain s5 hlen hok htk hret hrax hT5
    have hlt := sweep_unwind_lt (ctxOf G) nautyInf 100 (nodeFuel n (level + 1)) level
      (vP (ctxOf G) level nc st).1 (ctP (ctxOf G) level nc st).1.toNat tv1 (n + 1) (some tv1)
      (ctP (ctxOf G) level nc st).2.1 0 (st6P (ctxOf G) level nc st) tg sh hunw
    simp only [hunw] at hr
    refine hk os1 s5 chain hstdin hlen hok htk ?_ ?_ ?_ hT5
    · rw [hr, he]; exact hret
    · rw [hr]; exact hrax
    · rw [hr]; intro tg' sh' h
      simp only [Hex.GraphIso.Nauty.Generic.Exit.unwind.injEq] at h
      omega

end I


/-- **The leaf path's obligation** (index 383, `numcells == n`: `firstterminal`, the
`usercanonproc` test and `return level - 1`). Not yet proved; `body_first` takes it as a
hypothesis. -/
def LeafObl (dR : Nat) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc) (level : Nat) : Prop :=
  ∀ (E : Env) (st : Search n) (nc : Nat) (chain0 : List TcNode) (O : List UInt8)
    (R : Mem 64 → Prop) (s : MachineData) (os : OS) (Gp : Proc → Prop),
    E.D = nodeStack n level dR → E.D < 2 ^ 64 → E.r.toNat % 16 = 8 →
    E.t.regs.rdi.toBitVec = S.lab → E.t.regs.rsi.toBitVec = S.ptn →
    E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
    1 ≤ level → level ≤ n → sparseNodeOk G true level nc st →
    Track4.Sp.NautyState.PartFacts n level (ncvOf (ctxOf G) level nc st)
      (st3 (ctxOf G) level nc st) →
    ncvOf (ctxOf G) level nc st = n →
    AtTgt E S (ctxOf G) st true false chain0 level nc (OutState os.out O ⋆ R) s → Tabs s →
    NodeK E G S st level nc chain0 O R os Gp →
    Eventually (Proc.step sparseImage) Gp
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 383)⟩, os, none⟩

theorem ret_conv {d : Nat} {A B C D : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (h : SysV.Ret d (A ⋆ (B ⋆ (C ⋆ D))) ra t s) : SysV.Ret d (A ⋆ (C ⋆ (B ⋆ D))) ra t s :=
  ⟨h.1, h.2.1, h.2.2.1, fp_conv (by ac_rfl) h.2.2.2⟩

set_option maxHeartbeats 4000000 in
/-- **`firstpathnode0`'s body** (the `first` half of `nodes_spec`'s `hbody`): its contract at
`level` from both node contracts at `level + 1`, the dispatch bundle, and the leaf obligation. -/
theorem body_first {UA : Prop} (dR : Nat) (hdR : dR < 2 ^ 32)
    (hDB : Dispatch.DispatchBundle UA dR dR) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k)
    (S : SLoc) (level : Nat) (hN : NodesAt dR G S (level + 1)) (hleaf : LeafObl dR G S level)
    (st : Search n) (nc : Nat) (chain : List TcNode) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) : nodeSpec dR G true S st level nc chain O R ra := by
  intro os t hpre
  obtain ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hT, hlc, hok, h1, hln, hnc, hnok⟩ := hpre
  have hm0 : t.dmem =⋆ NautyStatics S (ctxOf G) st true false chain ⋆
      ((OutState os.out O ⋆ (Heap ⋆ R)) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        Reserve (nodeStack n level dR) t.regs.rsp.toBitVec)) :=
    fp_conv (by ac_rfl) hcall.2.2
  obtain ⟨hsiSt, hSok, -⟩ := NautyStatics.open hm0
  have hn0 := hSok.n0
  have hnl := hSok.nlt
  have hcall' : SysV.Call (nodeStack n level dR)
      (NautyStatics S (ctxOf G) st true false chain ⋆ (Heap ⋆ (OutState os.out O ⋆ R))) ra t :=
    ⟨hcall.1, hcall.2.1, fp_conv (by ac_rfl) hcall.2.2⟩
  have hED' : nodeStack n level dR < 2 ^ 64 := by simp only [nodeStack, nodeK]; omega
  have hsi : SInv (st2 (ctxOf G) level nc st) := sinv_st2 hn0 hnl hsiSt hnok
  have hpf : Track4.Sp.NautyState.PartFacts n level (ncvOf (ctxOf G) level nc st)
      (st3 (ctxOf G) level nc st) := pf_st3 hn0 hnl hnok
  have hncn : ncvOf (ctxOf G) level nc st ≤ n := hpf.numcellsLe
  refine head_proc dR hdR S (ctxOf G) st level chain (OutState os.out O ⋆ R) ra os t _ hcall' hr8 hT
    hlc hok h1 ?_
  intro s1 hA1 hT1
  refine refproc dR hdR hDB ⟨t, ra, nodeStack n level dR⟩ S (ctxOf G) st true false chain level nc _
    s1 os _ (by simp only [nodeStack, nodeK]; omega) hED' hcall.1 hcall.2.1 hrdi hrsi hrdx hrcx h1 hln
    hnc hsi ⟨sp_lab_perm hsiSt.labSize hsiSt.labSurj, hnok.2.1.1, hnok.2.1.2⟩ hA1 hT1 ?_
  intro s2 hA2 hT2
  refine code_proc ⟨t, ra, nodeStack n level dR⟩ S (ctxOf G) st true false chain level nc _ s2 os _
    hrdx hln hA2 hT2 ?_
  intro s3 hA3 hT3
  refine choose_proc hDB ⟨t, ra, nodeStack n level dR⟩ S (ctxOf G) st true false chain level nc _ s3 os _
    (by simp only [nodeStack, nodeK]; omega) hED' hcall.1 hrdi hrsi hrdx h1 hln hpf hA3 hT3 ?_
  intro s4 hA4 hT4
  refine hook_proc ⟨t, ra, nodeStack n level dR⟩ S (ctxOf G) st true false chain level nc _ s4 os _
    hrdx hln hncn hA4 hT4 ?_
  intro s5 hA5 hT5
  have hK : NodeK ⟨t, ra, nodeStack n level dR⟩ G S st level nc chain O R os
      (fun σ => σ.exit = none ∧ σ.m.pc = ra ∧
        (fun os t os' s =>
          let r := hexNode true (ctxOf G) level nc st
          os'.stdin = os.stdin ∧
          (∃ chain' : List TcNode, level ≤ chain'.length ∧ ChainOk S.M chain' ∧
            chain'.take (level - 1) = chain.take (level - 1) ∧
            SysV.Ret (nodeStack n level dR)
              (NautyStatics S (ctxOf G) r.2 false (exitValue level r.1).2 chain' ⋆
                (OutState os'.out (O ++ decimalLines (emWords (ctxOf G) true level nc st)) ⋆
                  (Heap ⋆ R)))
              ra t s) ∧
          s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (exitValue level r.1).1 ∧
          (∀ tg sh, r.1 = .unwind tg sh → tg < level) ∧
          Tabs s) os t σ.os σ.m.data) := by
    intro os1 s1 chain' hstdin hlen hok' htk hret hrax hunw hT1
    exact .done _ ⟨rfl, rfl, hstdin, ⟨chain', hlen, hok', htk, ret_conv hret⟩, hrax, hunw, hT1⟩
  by_cases hncv : ncvOf (ctxOf G) level nc st = n
  · have e : tgtIdx (ctxOf G) level nc st = 383 := by simp only [tgtIdx, hncv, ite_true]
    rw [e]
    exact hleaf ⟨t, ra, nodeStack n level dR⟩ st nc chain O R s5 os _ rfl hED' hcall.1 hrdi hrsi hrdx
      h1 hln hnok hpf hncv hA5 hT5 hK
  · exact int_proc dR hDB ⟨t, ra, nodeStack n level dR⟩ G S st level nc chain O R s5 os _ rfl hED' hcall.1
      hrdi hrsi hrdx h1 hln hnok hpf hN hncv hA5 hT5 hK

/-- **`nodes_spec`'s `hbody`, `firstpathnode0` half**: the `first = true` contracts at every
level `≤ n`, from `NodesAt (level + 1)`, given the leaf obligation at that level. -/
theorem body_first_at {UA : Prop} (dR : Nat) (hdR : dR < 2 ^ 32)
    (hDB : Dispatch.DispatchBundle UA dR dR) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k)
    (S : SLoc) (hleaf : ∀ level, level ≤ n → LeafObl dR G S level) :
    ∀ level, level ≤ n → NodesAt dR G S (level + 1) →
      ∀ st nc chain O R ra, nodeSpec dR G true S st level nc chain O R ra :=
  fun level hl hN => body_first dR hdR hDB G S level hN (hleaf level hl)

end Track4.Sp.Search.Firstpath
