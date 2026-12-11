import PcScalarAbstract
import PcScalarNativeExit

namespace NautyVerified.Hybrid.PcScalar.Dispatch

open CompCert4Lean Common.Values Common.Memory Common.Globalenvs Common.Events Common.Smallstep
open Lib.Integers Foundation.Numbers.Rocq.Coq NautyVerified.Word Common.Memtype

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def statsBlock := (Genv.find_symbol targetEnv statsIdent).getD (posOfNatDirect 1)
set_option maxRecDepth 100000 in
theorem stats_symbol : Genv.find_symbol targetEnv statsIdent = some statsBlock := by decide +kernel

private theorem globalAddr (rs : X86.Asm.regset) :
    X86.Asm.eval_addrmode targetEnv statsOperand rs = .Vptr statsBlock Ptrofs.zero := by
  change Val.addl (.Vlong Lib.Integers.Int64.zero)
    (Val.addl (.Vlong Lib.Integers.Int64.zero) (Genv.symbol_address targetEnv statsIdent Ptrofs.zero)) = _
  rw [Genv.symbol_address, stats_symbol]
  rfl

private theorem fieldOperand (rs : X86.Asm.regset) (r : X86.Asm.ireg) :
    X86.Asm.eval_addrmode targetEnv (deref r) rs = Val.addl (rs (.IR r)) (.Vlong Lib.Integers.Int64.zero) := rfl

private theorem addZero (b : block) (o : ptrofs) :
    Val.addl (.Vptr b o) (.Vlong Lib.Integers.Int64.zero) = .Vptr b o := by
  change val.Vptr b (Ptrofs.add o Ptrofs.zero) = _
  rw [Ptrofs.add_zero_proof]

private theorem npc (rs : X86.Asm.regset) : X86.Asm.nextinstr rs .PC = Val.offset_ptr (rs .PC) Ptrofs.one := rfl
private theorem nfc (rs : X86.Asm.regset) : X86.Asm.nextinstr_nf rs .PC = Val.offset_ptr (rs .PC) Ptrofs.one := rfl
private theorem ni (rs : X86.Asm.regset) (r : X86.Asm.ireg) : X86.Asm.nextinstr rs (.IR r) = rs (.IR r) := rfl
private theorem nf (rs : X86.Asm.regset) (r : X86.Asm.freg) : X86.Asm.nextinstr rs (.FR r) = rs (.FR r) := rfl
private theorem nfi (rs : X86.Asm.regset) (r : X86.Asm.ireg) : X86.Asm.nextinstr_nf rs (.IR r) = rs (.IR r) := rfl
private theorem nff (rs : X86.Asm.regset) (r : X86.Asm.freg) : X86.Asm.nextinstr_nf rs (.FR r) = rs (.FR r) := rfl

private theorem pcSucc (i : Nat) : Val.offset_ptr (.Vptr caller (siteOffset i)) Ptrofs.one =
    .Vptr caller (siteOffset (i+1)) := by
  apply congrArg (val.Vptr caller)
  apply bvp_inj.mp
  change bvp (Ptrofs.add (siteOffset i) Ptrofs.one) = bvp (siteOffset (i+1))
  rw [bvp_add]
  simp [siteOffset, bvp_repr, intOfZ_zOfInt, BitVec.ofInt_add]
  rfl

private theorem cmpPC (a b : Lib.Floats.float) (rs : X86.Asm.regset) :
    X86.Asm.compare_floats (.Vfloat a) (.Vfloat b) rs .PC = rs .PC := rfl
private theorem cmpI (a b : Lib.Floats.float) (rs : X86.Asm.regset) (r : X86.Asm.ireg) :
    X86.Asm.compare_floats (.Vfloat a) (.Vfloat b) rs (.IR r) = rs (.IR r) := rfl
private theorem cmpF (a b : Lib.Floats.float) (rs : X86.Asm.regset) (r : X86.Asm.freg) :
    X86.Asm.compare_floats (.Vfloat a) (.Vfloat b) rs (.FR r) = rs (.FR r) := rfl

/-- Read through one CompCert register update. Expanding one layer at a time
    keeps the unchanged registers and the rounded product abstract. -/
local macro "readReg " eq:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| simp only [$eq, nfi, nff, ni, nf, cmpI, cmpF, X86.Asm.Pregmap.set,
    reduceCtorEq, ite_false, ite_true, X86.Asm.preg.IR.injEq, X86.Asm.preg.FR.injEq])

def sourceProduct (v : Lib.Floats.float) (factor : Lib.Integers.int) : Lib.Floats.float :=
  Lib.Floats.Float.mul v (Lib.Floats.Float.of_int factor)

def sourceScaled (prod : Lib.Floats.float) := Lib.Floats.Float.div prod thresholdF

private theorem transition (i : Nat) (op : SourceOp) (rs rs' : X86.Asm.regset) (m m' : mem)
    (hp : rs .PC = .Vptr caller (siteOffset i))
    (exec : X86.Asm.exec_instr targetEnv body op.asm rs m = .Next rs' m') (rest) :
    asmRun ((i,op)::rest) rs m = asmRun rest rs' m' := by simp [asmRun, hp, exec]

noncomputable def abstractResult (code : List (Nat × SourceOp)) (rs : X86.Asm.regset) (m : mem) : Option (val × mem) := do
  let (r,last) ← asmRun code rs m
  return (r .PC,last)

noncomputable def targetWithRegs (code : List (Nat × SourceOp)) (rs : X86.Asm.regset) (m : mem) :
    Option (val × mem × (X86.Asm.ireg → val)) := do
  let (r,last) ← asmRun code rs m
  return (r .PC,last,fun i => r (.IR i))

def outputIregs (rs : X86.Asm.regset) (ptr : val) (small : Bool) (i : X86.Asm.ireg) :=
  if i = .R8 ∨ (i = .R11 ∧ small = false) then ptr else rs (.IR i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Symbolic execution of both possible CompCert traces. -/
theorem target_exit_regs (rs : X86.Asm.regset) (m m1 m2 : mem) (b : block) (o : ptrofs)
    (v : Lib.Floats.float) (k : Lib.Integers.int)
    (pc : rs .PC = .Vptr caller (siteOffset 387))
    (r10 : rs (.IR .R10) = .Vptr b o) (r14 : rs (.IR .R14) = .Vint k)
    (field : Common.Memory.Mem.load .Mfloat64 m b (Ptrofs.unsigned o) = some (.Vfloat v))
    (global : Common.Memory.Mem.load .Mint64 m statsBlock (Ptrofs.unsigned Ptrofs.zero) = some (.Vptr b o))
    (sep : b ≠ statsBlock)
    (s1 : Common.Memory.Mem.store .Mfloat64 m b (Ptrofs.unsigned o) (.Vfloat (sourceProduct v k)) = some m1)
    (s2 : Common.Memory.Mem.store .Mfloat64 m1 b (Ptrofs.unsigned o)
      (.Vfloat (sourceScaled (sourceProduct v k))) = some m2) :
    let small := (flags (sourceProduct v k).bits threshold).cf
    targetWithRegs (if small then firstOps else firstOps ++ scaleOps) rs m =
      some (.Vptr caller (siteOffset (if small then 407 else 401)), (if small then m1 else m2), outputIregs rs (.Vptr b o) small) := by
  dsimp only
  obtain ⟨prod, eprod⟩ : ∃ p, p = sourceProduct v k := ⟨_, rfl⟩
  obtain ⟨scaled, escaled⟩ : ∃ p, p = sourceScaled prod := ⟨_, rfl⟩
  rewrite [← eprod] at s1 s2
  rewrite [← escaled] at s2
  have field1 : Common.Memory.Mem.load .Mfloat64 m1 b (Ptrofs.unsigned o) = some (.Vfloat prod) :=
    Common.Memory.Mem.load_store_same _ _ _ _ _ _ s1
  have global1 := (Common.Memory.Mem.load_store_other _ _ _ _ _ _ s1 .Mint64 statsBlock
    (Ptrofs.unsigned Ptrofs.zero) (.inl (Ne.symm sep))).trans global
  change Common.Memory.Mem.store _ _ _ _ (.Vfloat prod) = some _ at s1
  change Common.Memory.Mem.store _ _ _ _ (.Vfloat scaled) = some _ at s2
  have pv : Lib.Floats.Float.mul v (Lib.Floats.Float.of_int k) = prod := eprod.symm
  have sv : Lib.Floats.Float.div prod thresholdF = scaled := escaled.symm
  obtain ⟨r388, er388⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr_nf (X86.Asm.Pregmap.set (.FR .XMM1) (.Vfloat v) rs) := ⟨_, rfl⟩
  have p388 : r388 .PC = .Vptr caller (siteOffset 388) := by
    rewrite [er388]
    change Val.offset_ptr (rs .PC) Ptrofs.one = _
    rw [pc, pcSucc]
  have h387R10 : rs (.IR .R10) = (.Vptr b o) := by
    exact r10
  have h387 := transition 387 (.loadF .XMM1 (deref .R10)) rs r388 m m pc (by
    rewrite [er388]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.exec_load, fieldOperand, X86.Asm.Pregmap.get, h387R10, addZero, Common.Memory.Mem.loadv, field] <;> rfl)
  obtain ⟨r389, er389⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr (X86.Asm.Pregmap.set (.FR .XMM4) (.Vfloat (Lib.Floats.Float.of_int k)) r388) := ⟨_, rfl⟩
  have p389 : r389 .PC = .Vptr caller (siteOffset 389) := by
    rewrite [er389]
    change Val.offset_ptr (r388 .PC) Ptrofs.one = _
    rw [p388, pcSucc]
  have h388R14 : r388 (.IR .R14) = (.Vint k) := by
    readReg er388
    exact r14
  have h388 := transition 388 (.conv .XMM4 .R14) r388 r389 m m p388 (by
    rewrite [er389]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.Pregmap.get, h388R14, Val.floatofint, Val.maketotal] <;> rfl)
  obtain ⟨r390, er390⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr (X86.Asm.Pregmap.set (.FR .XMM1) (.Vfloat prod) r389) := ⟨_, rfl⟩
  have p390 : r390 .PC = .Vptr caller (siteOffset 390) := by
    rewrite [er390]
    change Val.offset_ptr (r389 .PC) Ptrofs.one = _
    rw [p389, pcSucc]
  have h389XMM1 : r389 (.FR .XMM1) = (.Vfloat v) := by
    readReg er389
    readReg er388
  have h389XMM4 : r389 (.FR .XMM4) = (.Vfloat (Lib.Floats.Float.of_int k)) := by
    readReg er389
  have h389 := transition 389 (.mul .XMM1 .XMM4) r389 r390 m m p389 (by
    rewrite [er390]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.Pregmap.get, h389XMM1, h389XMM4, Val.mulf, pv] <;> rfl)
  obtain ⟨r391, er391⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr_nf (X86.Asm.Pregmap.set (.IR .R8) (.Vptr b o) r390) := ⟨_, rfl⟩
  have p391 : r391 .PC = .Vptr caller (siteOffset 391) := by
    rewrite [er391]
    change Val.offset_ptr (r390 .PC) Ptrofs.one = _
    rw [p390, pcSucc]
  have h390 := transition 390 (.loadI .R8 statsOperand) r390 r391 m m p390 (by
    rewrite [er391]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.exec_load, globalAddr, X86.Asm.Pregmap.get, Common.Memory.Mem.loadv, global] <;> rfl)
  obtain ⟨r392, er392⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr_nf r391 := ⟨_, rfl⟩
  have p392 : r392 .PC = .Vptr caller (siteOffset 392) := by
    rewrite [er392]
    change Val.offset_ptr (r391 .PC) Ptrofs.one = _
    rw [p391, pcSucc]
  have h391R8 : r391 (.IR .R8) = (.Vptr b o) := by
    readReg er391
  have h391XMM1 : r391 (.FR .XMM1) = (.Vfloat prod) := by
    readReg er391
    readReg er390
  have h391 := transition 391 (.storeF (deref .R8) .XMM1) r391 r392 m m1 p391 (by
    rewrite [er392]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.exec_store, fieldOperand, X86.Asm.Pregmap.get, h391R8, h391XMM1, addZero, Common.Memory.Mem.storev, s1, X86.Asm.undef_regs] <;> rfl)
  obtain ⟨r393, er393⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr (X86.Asm.Pregmap.set (.FR .XMM6) (.Vfloat thresholdF) r392) := ⟨_, rfl⟩
  have p393 : r393 .PC = .Vptr caller (siteOffset 393) := by
    rewrite [er393]
    change Val.offset_ptr (r392 .PC) Ptrofs.one = _
    rw [p392, pcSucc]
  have h392 := transition 392 (.constF .XMM6 thresholdF) r392 r393 m1 m1 p392 (by
    rewrite [er393]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.Pregmap.get] <;> rfl)
  obtain ⟨r394, er394⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr (X86.Asm.compare_floats (.Vfloat prod) (.Vfloat thresholdF) r393) := ⟨_, rfl⟩
  have p394 : r394 .PC = .Vptr caller (siteOffset 394) := by
    rw [er394, npc, cmpPC]
    rw [p393, pcSucc]
  have h393XMM1 : r393 (.FR .XMM1) = (.Vfloat prod) := by
    readReg er393
    readReg er392
    readReg er391
    readReg er390
  have h393XMM6 : r393 (.FR .XMM6) = (.Vfloat thresholdF) := by
    readReg er393
  have h393 := transition 393 (.cmp .XMM1 .XMM6) r393 r394 m1 m1 p393 (by
    rewrite [er394]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.Pregmap.get, h393XMM1, h393XMM6] <;> rfl)
  obtain ⟨r395, er395⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr r394 := ⟨_, rfl⟩
  have p395 : r395 .PC = .Vptr caller (siteOffset 395) := by rw [er395, npc, p394, pcSucc]
  obtain ⟨r396, er396⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr_nf (X86.Asm.Pregmap.set (.IR .R11) (.Vptr b o) r395) := ⟨_, rfl⟩
  have p396 : r396 .PC = .Vptr caller (siteOffset 396) := by
    rewrite [er396]
    change Val.offset_ptr (r395 .PC) Ptrofs.one = _
    rw [p395, pcSucc]
  have h395 := transition 395 (.loadI .R11 statsOperand) r395 r396 m1 m1 p395 (by
    rewrite [er396]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.exec_load, globalAddr, X86.Asm.Pregmap.get, Common.Memory.Mem.loadv, global1] <;> rfl)
  obtain ⟨r397, er397⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr_nf (X86.Asm.Pregmap.set (.IR .R8) (.Vptr b o) r396) := ⟨_, rfl⟩
  have p397 : r397 .PC = .Vptr caller (siteOffset 397) := by
    rewrite [er397]
    change Val.offset_ptr (r396 .PC) Ptrofs.one = _
    rw [p396, pcSucc]
  have h396 := transition 396 (.loadI .R8 statsOperand) r396 r397 m1 m1 p396 (by
    rewrite [er397]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.exec_load, globalAddr, X86.Asm.Pregmap.get, Common.Memory.Mem.loadv, global1] <;> rfl)
  obtain ⟨r398, er398⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr_nf (X86.Asm.Pregmap.set (.FR .XMM0) (.Vfloat prod) r397) := ⟨_, rfl⟩
  have p398 : r398 .PC = .Vptr caller (siteOffset 398) := by
    rewrite [er398]
    change Val.offset_ptr (r397 .PC) Ptrofs.one = _
    rw [p397, pcSucc]
  have h397R8 : r397 (.IR .R8) = (.Vptr b o) := by
    readReg er397
  have h397 := transition 397 (.loadF .XMM0 (deref .R8)) r397 r398 m1 m1 p397 (by
    rewrite [er398]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.exec_load, fieldOperand, X86.Asm.Pregmap.get, h397R8, addZero, Common.Memory.Mem.loadv, field1] <;> rfl)
  obtain ⟨r399, er399⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr (X86.Asm.Pregmap.set (.FR .XMM5) (.Vfloat thresholdF) r398) := ⟨_, rfl⟩
  have p399 : r399 .PC = .Vptr caller (siteOffset 399) := by
    rewrite [er399]
    change Val.offset_ptr (r398 .PC) Ptrofs.one = _
    rw [p398, pcSucc]
  have h398 := transition 398 (.constF .XMM5 thresholdF) r398 r399 m1 m1 p398 (by
    rewrite [er399]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.Pregmap.get] <;> rfl)
  obtain ⟨r400, er400⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr (X86.Asm.Pregmap.set (.FR .XMM0) (.Vfloat scaled) r399) := ⟨_, rfl⟩
  have p400 : r400 .PC = .Vptr caller (siteOffset 400) := by
    rewrite [er400]
    change Val.offset_ptr (r399 .PC) Ptrofs.one = _
    rw [p399, pcSucc]
  have h399XMM0 : r399 (.FR .XMM0) = (.Vfloat prod) := by
    readReg er399
    readReg er398
  have h399XMM5 : r399 (.FR .XMM5) = (.Vfloat thresholdF) := by
    readReg er399
  have h399 := transition 399 (.div .XMM0 .XMM5) r399 r400 m1 m1 p399 (by
    rewrite [er400]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.Pregmap.get, h399XMM0, h399XMM5, Val.divf, sv] <;> rfl)
  obtain ⟨r401, er401⟩ : ∃ r : X86.Asm.regset, r = X86.Asm.nextinstr_nf r400 := ⟨_, rfl⟩
  have p401 : r401 .PC = .Vptr caller (siteOffset 401) := by
    rewrite [er401]
    change Val.offset_ptr (r400 .PC) Ptrofs.one = _
    rw [p400, pcSucc]
  have h400R11 : r400 (.IR .R11) = (.Vptr b o) := by
    readReg er400
    readReg er399
    readReg er398
    readReg er397
    readReg er396
  have h400XMM0 : r400 (.FR .XMM0) = (.Vfloat scaled) := by
    readReg er400
  have h400 := transition 400 (.storeF (deref .R11) .XMM0) r400 r401 m1 m2 p400 (by
    rewrite [er401]
    simp only [SourceOp.asm, X86.Asm.exec_instr, X86.Asm.exec_store, fieldOperand, X86.Asm.Pregmap.get, h400R11, h400XMM0, addZero, Common.Memory.Mem.storev, s2, X86.Asm.undef_regs] <;> rfl)
  let taken := (flags prod.bits threshold).cf
  have cf : X86.Asm.eval_testcond .Cond_b r394 = some taken := by
    rewrite [er394]
    exact compare_below prod.bits threshold r393
  let jumped := X86.Asm.Pregmap.set .PC (.Vptr caller (siteOffset 407)) r394
  have jbTaken (yes : taken = true) := transition 394 (.jb (posOfNatDirect 28)) r394 jumped m1 m1 p394 (by
    simp only [SourceOp.asm, X86.Asm.exec_instr, cf, yes, X86.Asm.goto_label, jbLabel, X86.Asm.Pregmap.get, p394]
    rfl)
  have jbNext (no : taken = false) := transition 394 (.jb (posOfNatDirect 28)) r394 r395 m1 m1 p394 (by
    rewrite [er395]
    simp only [SourceOp.asm, X86.Asm.exec_instr, cf, no])
  rewrite [← eprod]
  change targetWithRegs (if taken then firstOps else firstOps ++ scaleOps) rs m =
    some (.Vptr caller (siteOffset (if taken then 407 else 401)), (if taken then m1 else m2), outputIregs rs (.Vptr b o) taken)
  cases ht : taken
  · simp only [Bool.false_eq_true, ite_false, targetWithRegs, firstOps, scaleOps, List.cons_append,
      List.nil_append, h387, h388, h389, h390, h391, h392, h393, jbNext ht, h395, h396, h397, h398,
      h399, h400]
    change some (r401 .PC, m2, fun i => r401 (.IR i)) = _
    rw [p401]
    congr 3
    funext i
    cases i <;> simp only [outputIregs, reduceCtorEq, and_true, and_false, or_true,
      or_false, true_or, false_or, ite_true, ite_false] <;>
      readReg er401 <;>
      readReg er400 <;>
      readReg er399 <;>
      readReg er398 <;>
      readReg er397 <;>
      readReg er396 <;>
      readReg er395 <;>
      readReg er394 <;>
      readReg er393 <;>
      readReg er392 <;>
      readReg er391 <;>
      readReg er390 <;>
      readReg er389 <;>
      readReg er388 <;> rfl
  · simp only [ite_true, targetWithRegs, firstOps, h387, h388, h389, h390, h391, h392, h393,
      jbTaken ht]
    change some (val.Vptr caller (siteOffset 407), m1, fun i => r394 (.IR i)) = _
    congr 3
    funext i
    cases i <;> simp only [outputIregs, reduceCtorEq, and_false, or_false,
      Bool.true_eq_false, ite_true, ite_false] <;>
      readReg er394 <;>
      readReg er393 <;>
      readReg er392 <;>
      readReg er391 <;>
      readReg er390 <;>
      readReg er389 <;>
      readReg er388 <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Symbolic execution of both possible CompCert traces. -/
theorem target_exit (rs : X86.Asm.regset) (m m1 m2 : mem) (b : block) (o : ptrofs)
    (v : Lib.Floats.float) (k : Lib.Integers.int)
    (pc : rs .PC = .Vptr caller (siteOffset 387))
    (r10 : rs (.IR .R10) = .Vptr b o) (r14 : rs (.IR .R14) = .Vint k)
    (field : Common.Memory.Mem.load .Mfloat64 m b (Ptrofs.unsigned o) = some (.Vfloat v))
    (global : Common.Memory.Mem.load .Mint64 m statsBlock (Ptrofs.unsigned Ptrofs.zero) = some (.Vptr b o))
    (sep : b ≠ statsBlock)
    (s1 : Common.Memory.Mem.store .Mfloat64 m b (Ptrofs.unsigned o) (.Vfloat (sourceProduct v k)) = some m1)
    (s2 : Common.Memory.Mem.store .Mfloat64 m1 b (Ptrofs.unsigned o)
      (.Vfloat (sourceScaled (sourceProduct v k))) = some m2) :
    let small := (flags (sourceProduct v k).bits threshold).cf
    abstractResult (if small then firstOps else firstOps ++ scaleOps) rs m =
      some (.Vptr caller (siteOffset (if small then 407 else 401)), if small then m1 else m2) := by
  have full := target_exit_regs rs m m1 m2 b o v k pc r10 r14 field global sep s1 s2
  dsimp only at full ⊢
  cases h : asmRun (if (flags (sourceProduct v k).bits threshold).cf then firstOps else firstOps ++ scaleOps) rs m with
  | none => simp [targetWithRegs,h] at full
  | some pair =>
    obtain ⟨r,μ⟩ := pair
    simp [targetWithRegs,abstractResult,h] at full ⊢
    exact ⟨full.1,full.2.1⟩

end NautyVerified.Hybrid.PcScalar.Dispatch
