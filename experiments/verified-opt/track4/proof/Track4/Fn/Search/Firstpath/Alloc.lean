import Track4.Fn.Search.Firstpath.Stack
import Track4.Fn.Search.Firstpath.Chain

/-!
# `firstpathnode0`: a new `tcnode` (`L403520`)

When `tcnode_parent->next == NULL` the node allocates its `tcnode` and target cell:

```
L403520: mov $0x10,%edi; mov %r8,%rbp; call nauty_zalloc        # tcnode_this
         mov %rax,0x20(%rsp); test %rax,%rax; je L4039d2         # alloc_error: not taken
         movslq alloc_m,%rdi; shl $3,%rdi; call nauty_zalloc     # tcellptr
         mov %rax,%r15; mov 0x20(%rsp),%rax; mov %r15,0x8(%rax)
         test %r15,%r15; je L4039d2                              # alloc_error: not taken
         mov %rax,(%rbp); movq $0,(%rax); jmp L402fdf
```

* `seg_a1` (index 356 to `nauty_zalloc`'s entry);
* `seg_a2` (after the first call to the second's entry): `alloc_error` (`0x4039d7`) is not
  reached since the block is not `NULL` (`nauty_zalloc`'s `0 < p`);
* `seg_a3` (after the second call to `L402fdf`, index 16): again `0 < p`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense
open Hex.GraphIso.Nauty (Search)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)


/-- Storing the bytes a cell already holds changes nothing. -/
theorem storeInt_same {m : Mem 64} {a : BitVec 64} {k : Nat} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ Eq ((Int.toBytes k v).At a) ⋆ F) : m.storeInt a k v = m := by
  obtain ⟨m1, m2, hu, hd, h1, -⟩ := h
  have h' : m =⋆ Eq ((Int.toBytes k v).At a) ⋆ Eq m2 := ⟨m1, m2, hu, hd, h1, rfl⟩
  obtain ⟨n1, n2, hu', -, h1', h2'⟩ := Mem.storeInt_sep _ _ _ _ _ ⟨h', Int.toBytes_length _ _⟩ v
  rw [← hu', ← h1', ← h2', h1, hu]

theorem storeInt_toInt8 (m : Mem 64) (a x : BitVec 64) :
    m.storeInt a 8 x.toInt = m.storeInt a 8 (x.toNat : Int) := by
  simp only [Mem.storeInt]; rw [Track4.toBytes_toInt (n := 8) x]

theorem node_cells (q : BitVec 64) (vs : Nat → Int) :
    CellsAt 8 q vs 2 = cell 8 q (vs 0) ⋆ cell 8 (cellAddr 8 q 1) (vs 1) := by
  simp only [CellsAt, emp_sep]
  congr 2
  simp [cellAddr]

theorem tc_single (M : Nat) (nd : TcNode) :
    TcChainAt M [nd] = cell 8 nd.1 0 ⋆ cell 8 (nd.1 + 8) (ptr nd.2.1) ⋆ CellsAt 8 nd.2.1 nd.2.2 M := by
  simp [TcChainAt, chainHead, ptr, sep_emp]

theorem tc_single' (M : Nat) (q c : BitVec 64) (ws : Nat → Int) :
    TcChainAt M [(q, c, ws)] = cell 8 q 0 ⋆ cell 8 (q + 8) (ptr c) ⋆ CellsAt 8 c ws M :=
  tc_single M (q, c, ws)

theorem cellAddr_one (q : BitVec 64) : cellAddr 8 q 1 = q + 8 := by simp [cellAddr]

theorem fp_conv {X Y : Mem 64 → Prop} {m : Mem 64} (e : X = Y) (h : X m) : Y m := e ▸ h

theorem ptr_ofNat {p : Nat} (hp : p < 2 ^ 64) : ptr (BitVec.ofNat 64 p) = (p : Int) := by
  simp [ptr, Nat.mod_eq_of_lt hp]

section Alloc
attribute [local instance] chunk020_layout

theorem c20a360 : chunk020.toExecutable.addrOf 360 = 0x40352d := by decide
theorem c20a364 : chunk020.toExecutable.addrOf 364 = 0x403542 := by decide
theorem c20a366 : chunk020.toExecutable.addrOf 366 = 0x40354b := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L403520: mov $0x10,%edi; mov %r8,%rbp; call nauty_zalloc`. -/
theorem seg_a1 (E : Env) (b : FP → Int) (X : Mem 64 → Prop) (s : MachineData)
    (hD : 168 ≤ E.D) (hD' : E.D < 2 ^ 64) (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : Body E b X s) :
    Eventually (step1 chunk020.toExecutable) (fun st =>
      st.pc = chunk020.toExecutable.addrOf 360 + -5389 ∧
      st.data.regs.rsp.toBitVec = E.a - 8 ∧ st.data.df = s.df ∧
      st.data.regs.rdi.toNat = 16 ∧ st.data.regs.rbp = s.regs.r8 ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r12 = s.regs.r12 ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
      st.data.regs.r15 = s.regs.r15 ∧
      (st.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 360) (E.a - 8) ⋆
        (Reserve 24 (E.a - 8) ⋆ ((frameR E.a).At b ⋆ (Low E 0 24 ⋆ X)))))
      ⟨s, chunk020.toExecutable.addrOf 356⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X) := hm
  rw [body_call E 0 24 (by omega) hD' b X, Owned.zero, emp_sep] at hm0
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
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After the first `nauty_zalloc`: `tcnode_this = p` (slot `0x20`); `p ≠ 0`, so the `je` to
`alloc_error` is not taken; `movslq alloc_m,%rdi; shl $3,%rdi; call nauty_zalloc`. -/
theorem seg_a2 (E : Env) (b : FP → Int) (X : Mem 64 → Prop) (s : MachineData) (p M : Nat)
    (hD : 168 ≤ E.D) (hD' : E.D < 2 ^ 64) (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp : p < 2 ^ 47)
    (hM : M < 2 ^ 31) (hm : Body E b X s)
    (hx : ∀ (m : Mem 64) (F : Mem 64 → Prop), (m =⋆ X ⋆ F) →
      ∃ F', m =⋆ cell 4 (nautyR.addr .allocM) M ⋆ F') :
    Eventually (step1 chunk020.toExecutable) (fun st =>
      st.pc = chunk020.toExecutable.addrOf 366 + -5419 ∧
      st.data.regs.rsp.toBitVec = E.a - 8 ∧ st.data.df = s.df ∧
      st.data.regs.rdi.toNat = 8 * M ∧ st.data.regs.rbp = s.regs.rbp ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r12 = s.regs.r12 ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
      st.data.regs.r15 = s.regs.r15 ∧
      (st.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 366) (E.a - 8) ⋆
        (Reserve 24 (E.a - 8) ⋆ ((frameR E.a).At (setF b .tcThis (p : Int)) ⋆ (Low E 0 24 ⋆ X)))))
      ⟨s, chunk020.toExecutable.addrOf 360⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X) := hm
  obtain ⟨Ft, ht⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .tcThis⟩
  have hv : s.regs.rax.toBitVec.toInt = (p : Int) := by
    rw [hrax, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    split <;> omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at ht (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 : dm1 =⋆ (frameR E.a).At (setF b .tcThis (p : Int)) ⋆ (Outer E ⋆ X) := by
    rw [← hA1, hv]
    exact store_at (by simp only [FP.off, hrsp]; daddr) (frame_store hm0 .tcThis _)
  sym =>
  kstep 2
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
  obtain ⟨Fa, ha⟩ : ∃ F, dm1 =⋆ cell 4 (nautyR.addr .allocM) M ⋆ F := by
    have e : ((frameR E.a).At (setF b .tcThis (p : Int)) ⋆ (Outer E ⋆ X)) =
        (X ⋆ ((frameR E.a).At (setF b .tcThis (p : Int)) ⋆ Outer E)) := by ac_rfl
    rw [e] at hm1
    have hm1' := hm1
    rw [← e] at hm1
    exact hx _ _ hm1'
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a364]
    exact sep_at ha (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.IO.ofInt_cell4, Track4.Fn.signExtend_ofNat32 hM]
  have hm1c := hm1
  rw [body_call E 0 24 (by omega) hD' _ X, Owned.zero, emp_sep] at hm1c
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
  refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩
  show (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat).toNat <<< 3).toNat = 8 * M
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : M < 2 ^ 64)]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After the second `nauty_zalloc` (the target cell `c`): `tcnode_this->tcellptr = c`. -/
theorem seg_a3a (E : Env) (b : FP → Int) (s : MachineData) (p c : Nat) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (level : Nat) (F : Mem 64 → Prop)
    (h1 : 1 ≤ level) (hlen : chain.length = level - 1)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hc0 : 0 < c) (hc : c < 2 ^ 47) (hp : p < 2 ^ 47)
    (hrbp : s.regs.rbp.toBitVec = tcParent chain level) (htc : b .tcThis = (p : Int))
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆
        (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ F))) s) :
    Eventually (step1 chunk020.toExecutable) (fun st' =>
      st'.pc = chunk020.toExecutable.addrOf 369 ∧ st'.data.regs.rsp = s.regs.rsp ∧
      st'.data.df = s.df ∧ st'.data.regs.r15.toBitVec = BitVec.ofNat 64 c ∧
      st'.data.regs.rax.toBitVec = BitVec.ofNat 64 p ∧ st'.data.regs.rbp = s.regs.rbp ∧
      st'.data.regs.rbx = s.regs.rbx ∧ st'.data.regs.r12 = s.regs.r12 ∧
      st'.data.regs.r13 = s.regs.r13 ∧ st'.data.regs.r14 = s.regs.r14 ∧
      (st'.data.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
        (TcChainAt S.M [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)] ⋆ (F ⋆ ((frameR E.a).At b ⋆ Outer E)))))
      ⟨s, chunk020.toExecutable.addrOf 366⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆
        (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ F)))) := hm
  rw [node_cells] at hm0
  obtain ⟨Ft, ht⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .tcThis⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at ht (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hpv : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes FP.tcThis.width (b FP.tcThis))) =
      BitVec.ofNat 64 p := by
    rw [show FP.tcThis.width = 8 from rfl, ofInt_bytes8, htc, BitVec.ofInt_natCast]
  simp only [hpv]
  have e1 : ((frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      ((cell 8 (BitVec.ofNat 64 p) 0 ⋆ cell 8 (cellAddr 8 (BitVec.ofNat 64 p) 1) 0) ⋆
        (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ F))))) =
      (cell 8 (cellAddr 8 (BitVec.ofNat 64 p) 1) 0 ⋆ ((frameR E.a).At b ⋆ (Outer E ⋆
        (NautyStatics S ctx st pre nsp chain ⋆ (cell 8 (BitVec.ofNat 64 p) 0 ⋆
          (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ F)))))) := by ac_rfl
  rw [e1] at hm0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm0 (by simp only [cellAddr]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt s.dmem _ 8 _ = dm2
  have hm2 : dm2 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (TcChainAt S.M [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)] ⋆
        (F ⋆ ((frameR E.a).At b ⋆ Outer E))) := by
    rw [← hA2]
    refine store_at (a' := cellAddr 8 (BitVec.ofNat 64 p) 1) (by simp only [cellAddr]; daddr) ?_
    refine fp_conv ?_ (cell_store_sep hm0 _)
    rw [cell_toInt _ _ (show s.regs.rax.toBitVec.toNat = c by rw [hrax]; simp; omega),
      cellAddr_one, tc_single', ptr_ofNat (show c < 2 ^ 64 by omega)]
    ac_rfl
  exact .done _ ⟨rfl, rfl, rfl, hrax, rfl, rfl, rfl, rfl, rfl, rfl, hm2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `test %r15,%r15; je L4039d2` (index 369): `c ≠ 0`, so `alloc_error` (`0x4039d7`) is not
reached; `tcnode_parent->next = tcnode_this; tcnode_this->next = NULL; jmp L402fdf`. -/
theorem seg_a3b (E : Env) (b : FP → Int) (s : MachineData) (p c : Nat) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (level : Nat) (F : Mem 64 → Prop)
    (h1 : 1 ≤ level) (hlen : chain.length = level - 1)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 c) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hc0 : 0 < c) (hc : c < 2 ^ 47) (hp : p < 2 ^ 47)
    (hrbp : s.regs.rbp.toBitVec = tcParent chain level)
    (hm2 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
        (TcChainAt S.M [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)] ⋆ (F ⋆ ((frameR E.a).At b ⋆ Outer E)))) :
    Eventually (step1 chunk020.toExecutable) (fun st' =>
      st'.pc = chunk020.toExecutable.addrOf 16 ∧ st'.data.regs = s.regs ∧ st'.data.df = s.df ∧
      Body E b (NautyStatics S ctx st pre nsp (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)]) ⋆ F) st'.data)
      ⟨s, chunk020.toExecutable.addrOf 369⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i tv _
  have htv : tv = BitVec.ofNat 64 c := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', BitVec.and_self, hr15]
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
    exact sep_at hp' (by rw [← hrbp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt s.dmem _ 8 _ = dm3
  have hm3 : dm3 =⋆ NautyStatics S ctx st pre nsp
      (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)]) ⋆
        (F ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
    rw [← hA3]
    refine store_at (a' := tcParent chain level) (by rw [← hrbp]; daddr) ?_
    rw [storeInt_toInt8, hrax]
    exact chain_extend h1 hlen _ hm2
  clear hA3 hm2 hp'
  obtain ⟨Fz, hz⟩ : ∃ F', dm3 =⋆ cell 8 (BitVec.ofNat 64 p) (ptr (chainHead [])) ⋆ F' := by
    obtain ⟨F1, h1'⟩ := nautyStatics_tc hm3
    have hi : level - 1 < (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)]).length := by simp; omega
    obtain ⟨F2, h2'⟩ := tc_next _ (level - 1) hi h1'
    have e1 : (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)])[level - 1]'hi = (BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0) := by
      rw [List.getElem_append_right (by omega)]; simp [hlen]
    have e2 : (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)]).drop (level - 1 + 1) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [e1, e2] at h2'
    exact ⟨F2, h2'⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hz (by rw [← hrax]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hz' : dm3 =⋆ cell 8 (BitVec.ofNat 64 p) 0 ⋆ Fz := hz
  generalize hA4 : Mem.storeInt dm3 _ 8 0 = dm4
  have h4 : dm4 = dm3 := by
    rw [← hA4]
    refine Eq.trans ?_ (storeInt_same hz')
    congr 1
    rw [← hrax]; daddr
  subst h4
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, fp_conv (by ac_rfl) hm3⟩

/-- The two halves: index 366 to `L402fdf`. -/
theorem seg_a3 (E : Env) (b : FP → Int) (s : MachineData) (p c : Nat) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (level : Nat) (F : Mem 64 → Prop)
    (h1 : 1 ≤ level) (hlen : chain.length = level - 1)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hc0 : 0 < c) (hc : c < 2 ^ 47) (hp : p < 2 ^ 47)
    (hrbp : s.regs.rbp.toBitVec = tcParent chain level) (htc : b .tcThis = (p : Int))
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆
        (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ F))) s) :
    Eventually (step1 chunk020.toExecutable) (fun st' =>
      st'.pc = chunk020.toExecutable.addrOf 16 ∧ st'.data.regs.rsp = s.regs.rsp ∧
      st'.data.df = s.df ∧ st'.data.regs.r15.toBitVec = BitVec.ofNat 64 c ∧
      st'.data.regs.rbx = s.regs.rbx ∧ st'.data.regs.r12 = s.regs.r12 ∧
      st'.data.regs.r13 = s.regs.r13 ∧ st'.data.regs.r14 = s.regs.r14 ∧
      Body E b (NautyStatics S ctx st pre nsp (chain ++ [(BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0)]) ⋆ F) st'.data)
      ⟨s, chunk020.toExecutable.addrOf 366⟩ := by
  refine eventually_trans _ _ _ _ (seg_a3a E b s p c S ctx st pre nsp chain level F h1 hlen hrsp
    hrax hc0 hc hp hrbp htc hm) fun ⟨d1, pc1⟩ ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm1⟩ => ?_
  simp only at hpc h2 h3 h4 h5 h6 h7 h8 h9 h10 hm1
  subst hpc
  refine eventually_weaken _ _ _ _ (fun st' ⟨e1, e2, e3, e4⟩ => ?_)
    (seg_a3b E b d1 p c S ctx st pre nsp chain level F h1 hlen h4 h5 hc0 hc hp
      (by rw [h6]; exact hrbp) hm1)
  refine ⟨e1, by rw [e2, h2], by rw [e3, h3], by rw [e2, h4], by rw [e2, h7], by rw [e2, h8],
    by rw [e2, h9], by rw [e2, h10], e4⟩

end Alloc

end Track4.Search.Firstpath
