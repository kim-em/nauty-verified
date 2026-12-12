import Track4.Fn.Search.Othernode.Entry

/-!
# `othernode0`: a new `tcnode` (`L402b0c`)

When `tcnode_parent->next == NULL` the node allocates its `tcnode` and target cell:

```
L402b0c: mov $0x10,%edi; mov %r8,%r15; call nauty_zalloc        # tcnode_this
         mov %rax,%r14; test %rax,%rax; je L402fa2               # alloc_error: not taken
         movslq alloc_m,%rdi; shl $3,%rdi; call nauty_zalloc     # tcellptr
         mov %rax,0x8(%r14); mov %rax,%r13
         test %rax,%rax; je L402fa2                              # alloc_error: not taken
         mov %r14,(%r15); movq $0,(%r14); jmp L40222a
```

* `oseg_a1` (index 576 to `nauty_zalloc`'s entry);
* `oseg_a2` (after the first call to the second's entry): `alloc_error` (`0x402fa7`) is not
  reached since the block is not `NULL` (`nauty_zalloc`'s `0 < p`);
* `oseg_a3` (after the second call to `L40222a`, index 15): again `0 < c`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer Low owned_pull node_cells fp_conv tc_single' cellAddr_one
  ptr_ofNat storeInt_same storeInt_toInt8 cell_store_sep parent_load chain_extend nautyStatics_tc
  tc_next)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section Alloc
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
theorem c19a580 : chunk019.toExecutable.addrOf 580 = 0x402b19 := by decide
set_option maxHeartbeats 4000000 in
theorem c19a584 : chunk019.toExecutable.addrOf 584 = 0x402b2c := by decide
set_option maxHeartbeats 4000000 in
theorem c19a586 : chunk019.toExecutable.addrOf 586 = 0x402b35 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402b0c: mov $0x10,%edi; mov %r8,%r15; call nauty_zalloc`. -/
theorem oseg_a1 (E : Env) (b : OP → Int) (X : Mem 64 → Prop) (s : MachineData)
    (hD : 168 ≤ E.D) (hD' : E.D < 2 ^ 64) (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : OBody E b X s) :
    Eventually (step1 chunk019.toExecutable) (fun st =>
      st.pc = chunk019.toExecutable.addrOf 580 + -2809 ∧
      st.data.regs.rsp.toBitVec = E.a - 8 ∧ st.data.df = s.df ∧
      st.data.regs.rdi.toNat = 16 ∧ st.data.regs.r15 = s.regs.r8 ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
      st.data.regs.r12 = s.regs.r12 ∧
      (st.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 580) (E.a - 8) ⋆
        (Reserve 24 (E.a - 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 24 ⋆ X)))))
      ⟨s, chunk019.toExecutable.addrOf 576⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X) := hm
  rw [obody_call E 0 24 (by omega) hD' b X, Owned.zero, emp_sep] at hm0
  obtain ⟨bs, hl, h0⟩ := owned_pull hm0
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at h0 (by simp (config := { zetaDelta := true }) only [hrsp])
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i rsp0
  have hr : rsp0 = E.a - 8 := by simp (config := { zetaDelta := true }) only [hrsp]; rfl
  clear_value rsp0; subst hr
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After the first `nauty_zalloc`: `tcnode_this = p` (`r14`); `p ≠ 0`, so the `je` to
`alloc_error` is not taken; `movslq alloc_m,%rdi; shl $3,%rdi; call nauty_zalloc`. -/
theorem oseg_a2 (E : Env) (b : OP → Int) (X : Mem 64 → Prop) (s : MachineData) (p M : Nat)
    (hD : 168 ≤ E.D) (hD' : E.D < 2 ^ 64) (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp : p < 2 ^ 47)
    (hM : M < 2 ^ 31) (hm : OBody E b X s)
    (hx : ∀ (m : Mem 64) (F : Mem 64 → Prop), (m =⋆ X ⋆ F) →
      ∃ F', m =⋆ cell 4 (nautyR.addr .allocM) M ⋆ F') :
    Eventually (step1 chunk019.toExecutable) (fun st =>
      st.pc = chunk019.toExecutable.addrOf 586 + -2837 ∧
      st.data.regs.rsp.toBitVec = E.a - 8 ∧ st.data.df = s.df ∧
      st.data.regs.rdi.toNat = 8 * M ∧ st.data.regs.r14.toBitVec = BitVec.ofNat 64 p ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
      st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r15 = s.regs.r15 ∧
      (st.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 586) (E.a - 8) ⋆
        (Reserve 24 (E.a - 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 24 ⋆ X)))))
      ⟨s, chunk019.toExecutable.addrOf 580⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X) := hm
  sym =>
  kstep 3
  tactic =>
  rename_i tv _
  have htv : tv = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', BitVec.and_self, hrax]
  clear_value tv; subst htv
  have hc : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.zero] at this; omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Fa, ha⟩ : ∃ F, s.dmem =⋆ cell 4 (nautyR.addr .allocM) M ⋆ F := by
    have e : ((oframeR E.a).At b ⋆ (Outer E ⋆ X)) = (X ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
      ac_rfl
    rw [e] at hm0
    have hm0' := hm0
    rw [← e] at hm0
    exact hx _ _ hm0'
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a584]
    exact sep_at ha (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.IO.ofInt_cell4, Track4.Fn.signExtend_ofNat32 hM]
  have hm1c := hm0
  rw [obody_call E 0 24 (by omega) hD' _ X, Owned.zero, emp_sep] at hm1c
  obtain ⟨bs, hl, h0⟩ := owned_pull hm1c
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [ite_True', ite_False']
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at h0 (by simp (config := { zetaDelta := true }) only [hrsp])
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i rsp0
  have hr : rsp0 = E.a - 8 := by simp (config := { zetaDelta := true }) only [hrsp]; try rfl
  clear_value rsp0; subst hr
  refine .done _ ⟨rfl, rfl, rfl, ?_, hrax, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩
  show (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat).toNat <<< 3).toNat = 8 * M
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : M < 2 ^ 64)]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After the second `nauty_zalloc` (the target cell `c`): `tcnode_this->tcellptr = c`,
`r13 = c`; `c ≠ 0`, so `alloc_error` (`0x402fa7`) is not reached;
`tcnode_parent->next = tcnode_this; tcnode_this->next = NULL; jmp L40222a`. -/
theorem oseg_a3 (E : Env) (b : OP → Int) (s : MachineData) (p c : Nat) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (level : Nat) (F : Mem 64 → Prop)
    (h1 : 1 ≤ level) (hlen : chain.length = level - 1)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 p)
    (hc0 : 0 < c) (hc : c < 2 ^ 47) (hp : p < 2 ^ 47)
    (hr15 : s.regs.r15.toBitVec = tcParent chain level)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆
        (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ F))) s) :
    Eventually (step1 chunk019.toExecutable) (fun st' =>
      st'.pc = chunk019.toExecutable.addrOf 15 ∧ st'.data.regs.rsp = s.regs.rsp ∧
      st'.data.df = s.df ∧ st'.data.regs.r13.toBitVec = BitVec.ofNat 64 c ∧
      st'.data.regs.r14 = s.regs.r14 ∧ st'.data.regs.rbp = s.regs.rbp ∧
      st'.data.regs.rbx = s.regs.rbx ∧ st'.data.regs.r12 = s.regs.r12 ∧
      OBody E b (NautyStatics S ctx st pre nsp
        (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)]) ⋆ F) st'.data)
      ⟨s, chunk019.toExecutable.addrOf 586⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆
        (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ F)))) := hm
  rw [node_cells] at hm0
  have e1 : ((oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      ((cell 8 (BitVec.ofNat 64 p) 0 ⋆ cell 8 (cellAddr 8 (BitVec.ofNat 64 p) 1) 0) ⋆
        (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ F))))) =
      (cell 8 (cellAddr 8 (BitVec.ofNat 64 p) 1) 0 ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆
        (NautyStatics S ctx st pre nsp chain ⋆ (cell 8 (BitVec.ofNat 64 p) 0 ⋆
          (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ F)))))) := by ac_rfl
  rw [e1] at hm0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm0 (by simp only [cellAddr]; rw [← hr14]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt s.dmem _ 8 _ = dm2
  have hm2 : dm2 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (TcChainAt S.M [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)] ⋆
        (F ⋆ ((oframeR E.a).At b ⋆ Outer E))) := by
    rw [← hA2]
    refine store_at (a' := cellAddr 8 (BitVec.ofNat 64 p) 1)
      (by simp only [cellAddr]; rw [← hr14]; daddr) ?_
    refine fp_conv ?_ (cell_store_sep hm0 _)
    rw [cell_toInt _ _ (show s.regs.rax.toBitVec.toNat = c by rw [hrax]; simp; omega),
      cellAddr_one, tc_single', ptr_ofNat (show c < 2 ^ 64 by omega)]
    ac_rfl
  clear hA2 hm0
  sym =>
  kstep 3
  tactic =>
  rename_i tv _
  have htv : tv = BitVec.ofNat 64 c := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', BitVec.and_self, hrax]
  clear_value tv; subst htv
  have hc' : (BitVec.ofNat 64 c == BitVec.zero 64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.zero] at this; omega
  simp only [hc', Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Fp, hp'⟩ := parent_load h1 (by omega) hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hp' (by rw [← hr15]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 8 _ = dm3
  have hm3 : dm3 =⋆ NautyStatics S ctx st pre nsp
      (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)]) ⋆
        (F ⋆ ((oframeR E.a).At b ⋆ Outer E)) := by
    rw [← hA3]
    refine store_at (a' := tcParent chain level) (by rw [← hr15]; daddr) ?_
    rw [storeInt_toInt8, hr14]
    exact chain_extend h1 hlen _ hm2
  clear hA3 hm2 hp'
  obtain ⟨Fz, hz⟩ : ∃ F', dm3 =⋆ cell 8 (BitVec.ofNat 64 p) (ptr (chainHead [])) ⋆ F' := by
    obtain ⟨F1, h1'⟩ := nautyStatics_tc hm3
    have hi : level - 1 < (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)]).length := by
      simp; omega
    obtain ⟨F2, h2'⟩ := tc_next _ (level - 1) hi h1'
    have e1 : (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)])[level - 1]'hi =
        (BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0) := by
      rw [List.getElem_append_right (by omega)]; simp [hlen]
    have e2 : (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)]).drop (level - 1 + 1) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [e1, e2] at h2'
    exact ⟨F2, h2'⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hz (by rw [← hr14]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hz' : dm3 =⋆ cell 8 (BitVec.ofNat 64 p) 0 ⋆ Fz := hz
  generalize hA4 : Mem.storeInt dm3 _ 8 0 = dm4
  have h4 : dm4 = dm3 := by
    rw [← hA4]
    refine Eq.trans ?_ (storeInt_same hz')
    congr 1
    rw [← hr14]; daddr
  subst h4
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, hrax, rfl, rfl, rfl, rfl, fp_conv (by ac_rfl) hm3⟩

end Alloc

end Track4.Search.Othernode
