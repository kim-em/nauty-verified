import MainFrame
import PcReturnAddress

namespace NautyVerified.Hybrid.MainInput

open CompCert4Lean Common.AST Common.Values Common.Globalenvs Common.Events Common.Memory
open Common.Memtype Common.Smallstep Foundation.Numbers.Rocq.Coq Lib.Integers NautyVerified.Word NativeFrame
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

private abbrev mainId := posOfNatDirect 156
abbrev readId := posOfNatDirect 127
private def blockId := (Genv.find_symbol targetEnv mainId).getD (posOfNatDirect 1)
private theorem symbol : Genv.find_symbol targetEnv mainId = some blockId := by decide +kernel
private def funOpt : Option X86.Asm.function := do
  let .Internal f ← Genv.find_funct_ptr targetEnv blockId | none
  return f
private def fn := funOpt.get (by decide +kernel)
private theorem found : Genv.find_funct_ptr targetEnv blockId = some (.Internal fn) := by
  have h : funOpt = some fn := (Option.some_get _).symm
  unfold funOpt at h
  cases e : Genv.find_funct_ptr targetEnv blockId with
  | none => simp [e] at h
  | some fd => cases fd with
    | External => simp [e] at h
    | Internal f =>
      rw [e] at h
      change some f = some fn at h
      exact congrArg (Option.map Common.AST.fundef.Internal) h

private def atPC (i : Nat) := X86.Asm.find_instr (Ptrofs.unsigned (siteOffset i)) fn.fn_code
private def stack (n : Nat) : X86.Asm.addrmode := .Addrmode (some .RSP) none (.inl (zOfInt n))
private def rsaves : List (X86.Asm.ireg × Nat) :=
  [(.RBX,32),(.RBP,40),(.R12,48),(.R13,56),(.R14,64),(.R15,72)]
private def auditSave (i : Nat) (reg : X86.Asm.ireg) (ofs : Nat) : Bool :=
  match atPC i with | some (.Pmov_mr_a addr r) => decide (addr = stack ofs ∧ r = reg) | _ => false
private theorem saveFetch {i r o} (h : (i,(r,o)) ∈ (List.range 6 |>.map (·+1)).zip rsaves) :
    atPC i = some (.Pmov_mr_a (stack o) r) := by
  have all : ((List.range 6 |>.map (·+1)).zip rsaves).all (fun (j,r,n) => auditSave j r n) = true := by decide +kernel
  have ok := List.all_eq_true.mp all _ h
  change auditSave i r o = true at ok
  unfold auditSave at ok
  split at ok <;> try contradiction
  rename_i _ _ eq
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
  exact eq
private theorem readFetch : ∃ sg, atPC 7 = some (.Pcall_s readId sg) := by
  have ok : (match atPC 7 with | some (.Pcall_s d _) => decide (d = readId) | _ => false) = true := by decide +kernel
  split at ok <;> try contradiction
  rename_i d sg e
  exact ⟨sg,of_decide_eq_true ok ▸ e⟩

private theorem nextPC {i : Nat} (v : val) (h : v = .Vptr blockId (siteOffset i)) :
    Val.offset_ptr v Ptrofs.one = .Vptr blockId (siteOffset (i+1)) := by
  rw [h]
  apply congrArg (val.Vptr blockId)
  apply bvp_inj.mp
  change bvp (Ptrofs.add (siteOffset i) Ptrofs.one) = _
  simp [siteOffset,bvp_add,bvp_repr,intOfZ_zOfInt,BitVec.ofInt_add]
  rfl

private theorem saveAddr {rs : X86.Asm.regset} {fresh} (sp : rs (.IR .RSP) = .Vptr fresh Ptrofs.zero)
    (n : Nat) : X86.Asm.eval_addrmode targetEnv (stack n) rs = .Vptr fresh (siteOffset n) := by
  change Val.addl (rs (.IR .RSP)) (.Vlong (Lib.Integers.Int64.add Int64.zero (Int64.repr _))) = _
  rw [sp,Int64.add_zero_l_proof]
  change val.Vptr fresh (Ptrofs.add Ptrofs.zero (Ptrofs.of_int64 (Int64.repr (zOfInt n)))) = _
  rw [Ptrofs.add_zero_l_proof]
  apply congrArg (val.Vptr fresh)
  apply bvp_inj.mp
  rw [bvp_of_int64, bv64_repr]
  simp only [siteOffset,bvp_repr]

private def slotOfs (n : Nat) := Ptrofs.unsigned (siteOffset n)
private theorem ofsNat (n : Nat) (bound : n < 2^64) : slotOfs n = zOfInt n := by
  apply intOfZ_injective
  simp [slotOfs,siteOffset,intOfZ_Ptrofs_unsigned,bvp_repr,intOfZ_zOfInt,Nat.mod_eq_of_lt bound]

/-- No initially allocated block is modified. The temporary save region does
    not overlap either root sentinel. Every remaining save offset stays writable. -/
private structure FrameState (m0 m : mem) (fresh : block) : Prop where
  prior : ∀ b, Common.Memory.Mem.valid_block m0 b → ∀ ch o,
    Common.Memory.Mem.load ch m b o = Common.Memory.Mem.load ch m0 b o
  freshBlock : ¬Common.Memory.Mem.valid_block m0 fresh
  parent : Common.Memory.Mem.load Mptr m fresh (slotOfs 24) = some Vnullptr
  ret : Common.Memory.Mem.load Mptr m fresh (slotOfs 208) = some Vnullptr
  write : ∀ n : Nat, n % 8 = 0 → n+8 ≤ 216 →
    Common.Memory.Mem.valid_access m .Many64 fresh (slotOfs n) Writable

private theorem afterSave {m0 m m' : mem} {fresh off : _} {v : val}
    (fr : FrameState m0 m fresh) (low : 32 ≤ off) (high : off+8 ≤ 208)
    (store : Common.Memory.Mem.store .Many64 m fresh (slotOfs off) v = some m') : FrameState m0 m' fresh := by
  refine ⟨?_,fr.freshBlock,?_,?_,?_⟩
  · intro b ok ch o
    rw [Common.Memory.Mem.load_store_other _ _ _ _ _ _ store ch b o (.inl (fun eq => fr.freshBlock (eq ▸ ok)))]
    exact fr.prior b ok ch o
  · rw [Common.Memory.Mem.load_store_other _ _ _ _ _ _ store Mptr fresh _ (.inr (.inl ?_))]
    · exact fr.parent
    · rw [ofsNat off (by omega)]
      change (32 : _root_.Int) ≤ intOfZ (zOfInt off)
      simp only [intOfZ_zOfInt]
      omega
  · rw [Common.Memory.Mem.load_store_other _ _ _ _ _ _ store Mptr fresh _ (.inr (.inr ?_))]
    · exact fr.ret
    · rw [ofsNat off (by omega)]
      change intOfZ (ZArith.BinInt.Z.add (zOfInt off) (zOfInt 8)) ≤ (208 : _root_.Int)
      simp [intOfZ_add,intOfZ_zOfInt]
      omega
  · intro n hn hsz
    exact Common.Memory.Mem.store_valid_access_1 _ _ _ _ _ _ store _ _ _ _ (fr.write _ hn hsz)

private theorem oneSave {m0 m fresh i r off} (xi : Common.ExternalCalls.ExternalCalls)
    (rs : X86.Asm.regset) (state : FrameState m0 m fresh)
    (hp : rs .PC = .Vptr blockId (siteOffset i)) (sp : rs (.IR .RSP) = .Vptr fresh Ptrofs.zero)
    (ins : atPC i = some (.Pmov_mr_a (stack off) r))
    (low : 32 ≤ off) (high : off+8 ≤ 208) (align : off%8 = 0) :
    ∃ r' μ, X86.Asm.step Build.config xi targetEnv (.State rs m) E0 (.State r' μ) ∧
      r' .PC = .Vptr blockId (siteOffset (i+1)) ∧ r' (.IR .RSP) = .Vptr fresh Ptrofs.zero ∧ FrameState m0 μ fresh := by
  obtain ⟨μ,wrote⟩ := Common.Memory.Mem.valid_access_store m .Many64 fresh (slotOfs off) (rs (.IR r))
    (state.write off align (by omega))
  refine ⟨X86.Asm.nextinstr_nf rs,μ,.exec_step_internal _ _ _ _ _ _ _ _ hp found ins ?_,
    nextPC _ hp,sp,afterSave state low high wrote⟩
  change X86.Asm.exec_store targetEnv .Many64 m (stack off) rs (.IR r) [] = _
  simp only [X86.Asm.exec_store,saveAddr sp,Common.Memory.Mem.storev,X86.Asm.Pregmap.get]
  rw [show Common.Memory.Mem.store .Many64 m fresh (Ptrofs.unsigned (siteOffset off)) (rs (.IR r)) = _ from wrote]
  rfl


private theorem rootWrite (m : mem) (n : Nat) (aligned : n%8 = 0) (within : n+8 ≤ 216) :
    let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt 216)
    Common.Memory.Mem.valid_access mm.1 .Many64 mm.2 (slotOfs n) Writable := by
  dsimp only
  rw [ofsNat n (by omega)]
  refine ⟨?_,?_⟩
  · intro atByte bounds
    apply Common.Memory.Mem.perm_implies _ _ _ _ Freeable Writable _ (perm_F_any Writable)
    apply Common.Memory.Mem.perm_alloc_2 m .Z0 (zOfInt 216) _ _ rfl atByte Cur
    change (0 : _root_.Int) ≤ intOfZ atByte ∧ intOfZ atByte < 216
    change intOfZ (zOfInt n) ≤ intOfZ atByte ∧ intOfZ atByte <
      intOfZ (ZArith.BinInt.Z.add (zOfInt n) (zOfInt 8)) at bounds
    simp only [intOfZ_zOfInt,intOfZ_add] at bounds
    omega
  · refine ⟨zOfInt (n / 4 : Nat),?_⟩
    apply intOfZ_injective
    rw [show Common.Memdata.align_chunk .Many64 = zOfInt 4 from rfl]
    simp only [ZArith.BinInt.Z.mul,intOfZ_zOfInt]
    omega

private def entryRs := X86.Asm.initial_regset externalTarget
private theorem rootFrame (m : mem) (xi : Common.ExternalCalls.ExternalCalls) :
    ∃ fresh r μ, X86.Asm.step Build.config xi targetEnv (.State entryRs m) E0 (.State r μ) ∧
      r .PC = .Vptr blockId (siteOffset 1) ∧ r (.IR .RSP) = .Vptr fresh Ptrofs.zero ∧ FrameState m μ fresh := by
  let mm := Common.Memory.Mem.alloc m .Z0 (zOfInt mainFrameEntry.size)
  have mid : externalTarget.prog_main = mainId := by decide +kernel
  have hp : entryRs .PC = .Vptr blockId Ptrofs.zero := by
    change Genv.symbol_address targetEnv externalTarget.prog_main Ptrofs.zero = _
    simp only [Genv.symbol_address,mid,symbol]
  have entryPC : entryRs .PC = Genv.symbol_address targetEnv (posOfNatDirect mainFrameEntry.caller) Ptrofs.zero := by
    simpa only [show posOfNatDirect mainFrameEntry.caller = mainId by rfl,Genv.symbol_address,symbol] using hp
  obtain ⟨m2,m3,l,ra,target⟩ := linked_target_step mainFrameIndex entryRs m entryPC xi
  change Common.Memory.Mem.store Mptr mm.1 mm.2 (slotOfs 24) Vnullptr = some m2 at l
  change Common.Memory.Mem.store Mptr m2 mm.2 (slotOfs 208) Vnullptr = some m3 at ra
  refine ⟨mm.2,_,m3,target,?_,rfl,?_,?_,?_,?_,?_⟩
  · change Val.offset_ptr (entryRs .PC) Ptrofs.one = _
    rw [hp]
    rfl
  · intro b live ch o
    have diff : b ≠ mm.2 := fun eq => Common.Memory.Mem.fresh_block_alloc m .Z0 (zOfInt mainFrameEntry.size) mm.1 mm.2 rfl (show Common.Memory.Mem.valid_block m mm.2 from eq ▸ live)
    rw [Common.Memory.Mem.load_store_other _ _ _ _ _ _ ra ch b o (.inl diff),
      Common.Memory.Mem.load_store_other _ _ _ _ _ _ l ch b o (.inl diff)]
    exact Common.Memory.Mem.load_alloc_unchanged _ _ _ _ _ rfl _ _ _ live
  · exact Common.Memory.Mem.fresh_block_alloc m .Z0 (zOfInt mainFrameEntry.size) mm.1 mm.2 rfl
  · rw [Common.Memory.Mem.load_store_other _ _ _ _ _ _ ra Mptr mm.2 _ (.inr (.inl (by decide +kernel)))]
    exact Common.Memory.Mem.load_store_same _ _ _ _ _ _ l
  · exact Common.Memory.Mem.load_store_same _ _ _ _ _ _ ra
  · intro n ha hw
    apply Common.Memory.Mem.store_valid_access_1 _ _ _ _ _ _ ra
    apply Common.Memory.Mem.store_valid_access_1 _ _ _ _ _ _ l
    exact rootWrite m n ha hw

theorem source_to_read (xi : Common.ExternalCalls.ExternalCalls) :
    ∃ m r μ fresh, X86.Asm.initial_state externalTarget (.State (X86.Asm.initial_regset externalTarget) m) ∧
      star (X86.Asm.step Build.config xi) targetEnv (.State (X86.Asm.initial_regset externalTarget) m) E0 (.State r μ) ∧
      r .PC = Genv.symbol_address targetEnv readId Ptrofs.zero ∧
      r .RA = Genv.symbol_address targetEnv mainId (siteOffset 8) ∧
      r (.IR .RSP) = .Vptr fresh Ptrofs.zero ∧
      Common.Memory.Mem.load Mptr μ fresh (zOfInt 24) = some Vnullptr ∧
      Common.Memory.Mem.load Mptr μ fresh (zOfInt 208) = some Vnullptr ∧
      (∀ b, Common.Memory.Mem.valid_block m b → ∀ ch o, Common.Memory.Mem.load ch μ b o = Common.Memory.Mem.load ch m b o) := by
  obtain ⟨m,init⟩ := NativeGlobals.target_initializes
  obtain ⟨fresh,r1,m1,step0,pc1,sp1,frame1⟩ := rootFrame m xi
  obtain ⟨r2,m2,step1,pc2,sp2,frame2⟩ := oneSave (r := .RBX) (off := 32) xi r1 frame1 pc1 sp1
    (saveFetch (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨r3,m3,step2,pc3,sp3,frame3⟩ := oneSave (r := .RBP) (off := 40) xi r2 frame2 pc2 sp2
    (saveFetch (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨r4,m4,step3,pc4,sp4,frame4⟩ := oneSave (r := .R12) (off := 48) xi r3 frame3 pc3 sp3
    (saveFetch (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨r5,m5,step4,pc5,sp5,frame5⟩ := oneSave (r := .R13) (off := 56) xi r4 frame4 pc4 sp4
    (saveFetch (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨r6,m6,step5,pc6,sp6,frame6⟩ := oneSave (r := .R14) (off := 64) xi r5 frame5 pc5 sp5
    (saveFetch (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨r7,m7,step6,pc7,sp7,frame7⟩ := oneSave (r := .R15) (off := 72) xi r6 frame6 pc6 sp6
    (saveFetch (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨sg,call⟩ := readFetch
  let last := X86.Asm.Pregmap.set .RA (Val.offset_ptr (r7 .PC) Ptrofs.one)
    (X86.Asm.Pregmap.set .PC (Genv.symbol_address targetEnv readId Ptrofs.zero) r7)
  have step7 : X86.Asm.step Build.config xi targetEnv (.State r7 m7) E0 (.State last m7) :=
    .exec_step_internal _ _ _ _ _ _ _ _ pc7 found call rfl
  refine ⟨m,last,m7,fresh,.initial_state_intro _ init,?_,rfl,?_,sp7,frame7.parent,frame7.ret,frame7.prior⟩
  · exact .star_step _ E0 _ E0 _ E0 step0
      (.star_step _ E0 _ E0 _ E0 step1 (.star_step _ E0 _ E0 _ E0 step2
      (.star_step _ E0 _ E0 _ E0 step3 (.star_step _ E0 _ E0 _ E0 step4
      (.star_step _ E0 _ E0 _ E0 step5 (.star_step _ E0 _ E0 _ E0 step6
      (.star_step _ E0 _ E0 _ E0 step7 (.star_refl _) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl
  · change Val.offset_ptr (r7 .PC) Ptrofs.one = _
    simp only [Genv.symbol_address,symbol]
    exact nextPC _ pc7

end NautyVerified.Hybrid.MainInput
