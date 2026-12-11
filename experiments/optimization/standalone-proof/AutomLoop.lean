import AutomMachine
import AutomReference

namespace NautyVerified.Standalone

open Autom

variable [Kraken.WellFormedLayout automProgram]

def automFrame (r : Reg64s) := {r with rax := 0, rcx := 0, rdx := 0}

theorem automChain {pc : Nat} {s : MachineData} {Q P : MachineState → Prop}
    (run : AutomAt pc s Q) (next : ∀ t, Q t → Eventually (step1 automExe) P t) :
    AutomAt pc s P := eventually_trans _ _ _ _ run next

theorem automAtPc {t : MachineState} {pc : Nat} {P : MachineState → Prop}
    (atTarget : t.pc = automExe.addrOf pc) (h : AutomAt pc t.data P) :
    Eventually (step1 automExe) P t := by
  cases t
  simp only at atTarget
  subst_vars
  exact h

theorem automLabelPC {i : Nat} {label : String} (h : automProgram[i]? = some (.label label)) :
    automExe.addrOf (i+1) = automExe.addrOf i := by
  have atPc : automExe.program[i]? = some ⟨.label label,0⟩ := by
    simp only [automExe, List.toExecutable, Kraken.Layout.apply, List.getElem?_mapIdx,
      h, Kraken.Layout.size, Option.map_some]
  exact (Kraken.Executable.addrOf_succ automExe atPc).trans (Int64.add_zero _)

private theorem count6_eq (v : BitVec 32) :
    count6 (.ofBitVec ((v ^^^ 63).setWidth 64)) = 63-v.toNat%64 := by
  unfold count6
  rw [show (63 : Nat) = 2^6-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [UInt64.toNat, BitVec.toNat_setWidth]
  change ((v ^^^ 63#32).toNat % 2^64 % 256) % 64 = 63-v.toNat%64
  have red (x : Nat) : (x%2^64%256)%64 = x%64 := by omega
  rw [red, BitVec.toNat_xor]
  rw [show (v.toNat ^^^ (63#32).toNat)%64 = v.toNat%64 ^^^ 63 from Nat.xor_mod_two_pow (n := 6)]
  exact (show ∀ k : Fin 64, k.val ^^^ 63 = 63-k.val by decide +kernel) ⟨_,Nat.mod_lt _ (by decide)⟩

def automTest (p : Nat → BitVec 32) (row : Nat → Word) (off : Nat) : Bool :=
  (row ((p off).toNat/64)).getLsbD (63-(p off).toNat%64)

/-- Only vertices whose source bits are set require permutation and image-row loads. -/
def AutomReads (s : MachineData) (x : Word) (p : Nat → BitVec 32) (row : Nat → Word) : Prop :=
  ∀ k, x.getLsbD k = true →
    let v := p (63-k)
    Mem.loadInt s.dmem (s.regs.r8.toBitVec + BitVec.ofNat 64 (63-k) * 4#64) 4 = some (v.toNat : Int) ∧
    Mem.loadInt s.dmem (s.regs.r10.toBitVec + BitVec.ofNat 64 (v.toNat/64) * 8#64) 8 =
      some ((row (v.toNat/64)).toNat : Int)

/-- Every execution of the linked bit loop ends at word advance or rejection.
    The test includes the memory reads and the BSR-based reverse bit numbering. -/
theorem autom_bit_loop (s : MachineData) (x : Word) (p : Nat → BitVec 32) (row : Nat → Word)
    (ax : s.regs.rax.toBitVec = x) (reads : AutomReads s x p row) :
    AutomAt 33 s fun t => t.pc = automExe.addrOf (if scanBits x (automTest p row) then 51 else 61) ∧
      automFrame t.data.regs = automFrame s.regs ∧ t.data.dmem = s.dmem := by
  refine automChain (autom_bit_guard s) ?_
  rintro a ⟨pcA,ra,ma⟩
  rw [ax] at pcA
  rw [scanBits]
  by_cases z : x = 0
  · simp only [z, ite_true, dite_true] at pcA ⊢
    exact Eventually.done _ ⟨pcA,congrArg automFrame ra,ma⟩
  simp only [z, ite_false, dite_false] at pcA ⊢
  apply automAtPc pcA
  refine automChain (autom_isolate a.data) ?_
  rintro b ⟨pcB,rb,mb⟩
  apply automAtPc pcB
  refine automChain (autom_bsr b.data x z ?_) ?_
  · rw [rb,ra,← ax]
  rintro c ⟨pcC,rc,mc⟩
  apply automAtPc pcC
  let v := p (63-selected x)
  obtain ⟨permRead,targetRead⟩ := reads (selected x) ((bit_partition z _).mpr (.inl rfl))
  refine automChain (autom_perm_load c.data v ?_) ?_
  · rw [mc,mb,ma,rc,rb,ra]
    exact permRead
  rintro d ⟨pcD,rd,md⟩
  apply automAtPc pcD
  let w := row (v.toNat/64)
  refine automChain (autom_target_shift d.data w ?_) ?_
  · rw [md,mc,mb,ma,rd,rc,rb,ra]
    change Mem.loadInt s.dmem (s.regs.r10.toBitVec + (v >>> (6 : Nat)).setWidth 64 * 8#64) 8 = _
    have eq : (v >>> (6 : Nat)).setWidth 64 = BitVec.ofNat 64 (v.toNat/64) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rwa [eq]
  rintro e ⟨pcE,re,me⟩
  apply automAtPc pcE
  refine automChain (autom_target_test e.data) ?_
  rintro f ⟨pcF,rf,mf⟩
  have pc : f.pc = automExe.addrOf (if automTest p row (63-selected x) then 48 else 61) := by
    rw [pcF,re,rd]
    simp only [UInt64.toBitVec_ofBitVec,count6_eq,BitVec.getLsbD_ushiftRight,Nat.add_zero]
    rfl
  by_cases pass : automTest p row (63-selected x) = true
  · simp only [pass,ite_true,Bool.true_and] at pc ⊢
    apply automAtPc pc
    refine automChain (autom_clear f.data) ?_
    rintro g ⟨pcG,rg,mg⟩
    apply automAtPc (pcG.trans (automLabelPC (i := 32) (label := "A5c") rfl).symm)
    have mem : g.data.dmem = s.dmem := mg.trans (mf.trans (me.trans (md.trans (mc.trans (mb.trans ma)))))
    have regs := rg
    rw [rf,re,rd,rc,rb,ra] at regs
    refine eventually_weaken _ _ _ _ ?_ (autom_bit_loop g.data (clear x) p row ?_ ?_)
    · rintro t ⟨pc,fr,m⟩
      exact ⟨pc,fr.trans (by rw [regs]; rfl),m.trans mem⟩
    · rw [regs,← ax]
    · intro k hit
      rw [mem,regs]
      exact reads k ((bit_partition z k).mpr (.inr hit))
  · have fail := Bool.eq_false_iff.mpr pass
    simp only [fail,Bool.false_and,Bool.false_eq_true,ite_false] at pc ⊢
    exact Eventually.done _ ⟨pc, by rw [rf,re,rd,rc,rb,ra]; rfl,
      mf.trans (me.trans (md.trans (mc.trans (mb.trans ma))))⟩
termination_by x.toNat
decreasing_by apply clear_decreases; assumption

end NautyVerified.Standalone
