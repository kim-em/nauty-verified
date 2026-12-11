import SplitMemory
import CanonicalEqual
import NautyVerified.Spec.Processnode
namespace NautyVerified.Standalone.LeafScatter
open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty NautyVerified.Spec CanonCompare
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000

private theorem guard (s : MachineData) (n i : Nat) (nb : n < 2^31) (ib : i < 2^31)
    (ix : s.regs.rcx = .ofNat i)
    (size : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 64#64) 4 = some (n : Int)) :
    Sweep.At search 339 s fun t => t.pc = executable.addrOf (if i < n then 342 else 347) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  have lbl : search[339]? = some (.label (Sweep.labelAt search 339)) := rfl
  have cmp : search[340]? = some ⸨dir| cmpl 64(%r12), %ecx ⸩ := rfl
  have jge : search[341]? = some (.instr (.regular .W64 .W64 (.jcc .ge (Sweep.labelAt search 347)))) := rfl
  have loc : search.findIdx? (·.isLabel (Sweep.labelAt search 347)) = some 347 := by decide +kernel
  have sx (k : Nat) (h : k < 2^31) : (BitVec.ofNat 32 k).toInt = (k : Int) := by
    rw [← BitVec.ofInt_natCast]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have diff : (BitVec.ofNat 32 i - BitVec.ofNat 32 n).toInt = (i : Int) - n := by
    rw [BitVec.toInt_sub,sx _ ib,sx _ nb,Int.bmod_eq_of_le] <;> omega
  have sign : (BitVec.ofNat 32 i - BitVec.ofNat 32 n).msb = decide (i < n) := by
    rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero, diff]
    have eq : (i : Int) - n < 0 ↔ i < n := by omega
    simp only [eq]
  apply step_at lbl
  apply step_at cmp
  sym => kstep 0; tactic =>
    autom_access
    simp only [show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 by rfl]
    rw [size]
    simp only [Kraken.Effects.All]
    apply Sweep.branch _ jge loc
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp,ix,
      Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega),sx _ ib,sx _ nb,sign,diff]
    by_cases h : i < n <;> simp [h, show (n ≤ i) ↔ ¬i < n by omega] <;> rfl


def stateRegs (s : MachineData) (a b i : Nat) := {s.regs with
  rax := .ofNat a, r8 := .ofNat b,rcx := .ofNat (i+1)}

theorem copy (s : MachineData) (a b i : Nat) (ab : a < 2^32) (bb : b < 2^31) (ib : i+1 < 2^32)
    (ix : s.regs.rcx = .ofNat i) (r : Mem.loadInt s.dmem (labelSlot s.regs.rdi.toBitVec i) 4 = some (a : Int))
    (l : Mem.loadInt s.dmem (labelSlot s.regs.rsi.toBitVec i) 4 = some (b : Int))
    (w : ∃ v, Mem.loadInt s.dmem (labelSlot s.regs.rdx.toBitVec a) 4 = some v) :
    Sweep.At search 342 s fun t => t.pc = executable.addrOf 339 ∧ t.data.regs = stateRegs s a b i ∧
      t.data.dmem = Mem.storeInt s.dmem (labelSlot s.regs.rdx.toBitVec a) 4 b := by
  have ref : search[342]? = some ⸨dir| movl (%rdi,%rcx,4), %eax ⸩ := rfl
  have lab : search[343]? = some ⸨dir| movl (%rsi,%rcx,4), %r8d ⸩ := rfl
  have store : search[344]? = some ⸨dir| movl %r8d, (%rdx,%rax,4) ⸩ := rfl
  have inc : search[345]? = some ⸨dir| incl %ecx ⸩ := rfl
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 339)) = some 339 := by decide +kernel
  have ra : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 = some (a : Int) := by rw [ix]; exact r
  have li : Mem.loadInt s.dmem (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 = some (b : Int) := by rw [ix]; exact l
  have aw : (BitVec.ofNat 32 a).setWidth 64 = BitVec.ofNat 64 a :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) ab
  obtain ⟨v,wr⟩ := w
  unfold labelSlot at wr
  apply step_at ref
  sym => kstep 0; tactic =>
    autom_access
    rw [ra]
    simp only [Kraken.Effects.All]
    apply step_at lab
    sym => kstep 0; tactic =>
      autom_access
      rw [li]
      simp only [Kraken.Effects.All]
      apply step_at store
      sym => kstep 0; tactic =>
        autom_access
        simp (config := {zetaDelta := true}) only [Kraken.Effects.All_require_write_access,BitVec.ofInt_natCast,aw,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,wr,Kraken.Effects.All]
        apply step_at inc
        sym => kstep 0; tactic =>
          apply CanonCompare.jump _ 346 339 rfl dest
          apply Eventually.done
          refine ⟨rfl,?_,?_⟩
          · simp (config := {zetaDelta := true}) [stateRegs,ix,
              Nat.mod_eq_of_lt (show i<2^64 by omega),←BitVec.ofNat_add,aw]
            refine ⟨rfl,?_,UInt64.toBitVec_inj.mp (BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega : b < 2^32))⟩
            apply UInt64.toBitVec_inj.mp
            change (BitVec.ofNat 32 (i+1)).setWidth 64 = (UInt64.ofNat i+1).toBitVec
            rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) ib,BitVec.ofNat_add]
            rfl
          · simp (config := {zetaDelta := true}) [labelSlot,aw]
            congr 1
            rw [← BitVec.ofInt_natCast]
            exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)


structure State (s : MachineData) (ref lab work : Array Nat) (n : Nat) : Prop where
  size : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 64#64) 4 = some (n : Int)
  reference : LabelsAt s.dmem s.regs.rdi.toBitVec ref
  labels : LabelsAt s.dmem s.regs.rsi.toBitVec lab
  workperm : LabelsAt s.dmem s.regs.rdx.toBitVec work

structure Apart (s : MachineData) (n : Nat) : Prop where
  size : OutsideLabels s.regs.rdx.toBitVec n (s.regs.r12.toBitVec + 64#64) 4
  reference : ∀ j < n, OutsideLabels s.regs.rdx.toBitVec n (labelSlot s.regs.rdi.toBitVec j) 4
  labels : ∀ j < n, OutsideLabels s.regs.rdx.toBitVec n (labelSlot s.regs.rsi.toBitVec j) 4
  self : ∀ j < n, ∀ i < n, j ≠ i →
    ByteDisjoint (labelSlot s.regs.rdx.toBitVec j) 4 (labelSlot s.regs.rdx.toBitVec i) 4

def stores (ref lab : Array Nat) (work : BitVec 64) : Nat → Nat → DataMem → DataMem
  | 0, _, μ => μ
  | k+1, i, μ => stores ref lab work k (i+1) (Mem.storeInt μ (labelSlot work ref[i]!) 4 lab[i]!)

def preserved (s d : MachineData) : Prop :=
  d.regs.rdi = s.regs.rdi ∧ d.regs.rsi = s.regs.rsi ∧ d.regs.rdx = s.regs.rdx ∧ d.regs.r12 = s.regs.r12 ∧
  d.regs.rsp = s.regs.rsp ∧ d.regs.r13 = s.regs.r13 ∧ d.regs.r14 = s.regs.r14 ∧
  d.regs.r15 = s.regs.r15 ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.rbx = s.regs.rbx

private theorem reflect_store (μ : DataMem) (p : BitVec 64) (w : Array Nat) (i v : Nat)
    (before : LabelsAt μ p w) (hi : i < w.size) (vb : v < 2^32)
    (apart : ∀ j < w.size, j ≠ i → ByteDisjoint (labelSlot p j) 4 (labelSlot p i) 4) :
    LabelsAt (Mem.storeInt μ (labelSlot p i) 4 (v : Int)) p (w.set! i v) := by
  intro j hj
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hj
  by_cases eq : i = j
  · subst j
    rw [load_store_same _ _ _ _ (by decide) (by omega) (by omega)]
    simp [Array.set!_eq_setIfInBounds, getElem!_def, hi]
  · rw [load_store_other _ _ _ _ _ _ (apart j hj (Ne.symm eq)), before j hj]
    simp [Array.set!_eq_setIfInBounds, getElem!_def, hi,hj,eq,Ne.symm eq]

theorem scatter_loop (s : MachineData) (ref : Array Nat) (st : Search n) (i fuel : Nat)
    (nb : n < 2^31) (count : i+fuel=n) (rr : Labels n ref) (ll : Labels n st.lab) (ww : st.workperm.size = n)
    (ix : s.regs.rcx = .ofNat i) (sep : Apart s n)
    (phys : State s ref st.lab (scatterW ref st.lab st.workperm i) n) :
    Sweep.At search 339 s fun t => t.pc = executable.addrOf 347 ∧ preserved s t.data ∧
      LabelsAt t.data.dmem s.regs.rdx.toBitVec (scatter ref st).workperm ∧
      t.data.dmem = stores ref st.lab s.regs.rdx.toBitVec fuel i s.dmem := by
  induction fuel generalizing s i with
  | zero =>
    simp only [Nat.add_zero] at count
    subst i
    apply eventually_weaken _ _ _ _ _ (guard s n n nb nb ix phys.size)
    rintro t ⟨loc,rg,dm⟩
    refine ⟨by simpa using loc,by simp [preserved,rg],?_,dm⟩
    simpa only [dm,scatter_eq] using phys.workperm
  | succ k ih =>
    have lt : i<n := by omega
    apply eventually_trans _ _ _ _ (guard s n i nb (by omega) ix phys.size)
    rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
    change pc = _ at loc
    simp only [lt,ite_true] at loc
    subst pc
    change d.regs = _ at rg
    change d.dmem = _ at dm
    have refBound := rr.bound i lt
    have valBound := ll.bound i lt
    have workSize := (scatterW_size ref st.lab st.workperm i).trans ww
    apply eventually_trans _ _ _ _ (copy d ref[i]! st.lab[i]! i (by omega) (by omega) (by omega)
      (rg ▸ ix) (by simpa only [rg,dm] using phys.reference i (by simpa only [rr.size] using lt))
      (by simpa only [rg,dm] using phys.labels i (by simpa only [ll.size] using lt))
      (by exact ⟨_,by simpa only [rg,dm] using phys.workperm ref[i]! (by simpa only [workSize] using refBound)⟩))
    rintro ⟨e,pc⟩ ⟨loc,re,de⟩
    change pc = _ at loc
    subst pc
    change e.regs = _ at re
    change e.dmem = _ at de
    simp only [rg,dm] at de
    have phys' : State e ref st.lab (scatterW ref st.lab st.workperm (i+1)) n := by
      constructor
      · simp only [re,stateRegs,rg,de]
        rw [load_store_other _ _ _ _ _ _ (sep.size _ refBound),phys.size]
      · intro j hj
        simp only [re,stateRegs,rg,de]
        rw [load_store_other _ _ _ _ _ _ (sep.reference j (rr.size ▸ hj) _ refBound),phys.reference j hj]
      · intro j hj
        simp only [re,stateRegs,rg,de]
        rw [load_store_other _ _ _ _ _ _ (sep.labels j (ll.size ▸ hj) _ refBound),phys.labels j hj]
      · have wr := reflect_store s.dmem s.regs.rdx.toBitVec _ ref[i]! st.lab[i]! phys.workperm (by omega)
          (by omega) (fun j hj ne => sep.self _ (by omega) _ refBound ne)
        simpa only [re,stateRegs,rg,de,scatterW,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil] using wr
    have sep' : Apart e n := by
      obtain ⟨a,b,c,f⟩ := sep
      exact ⟨by simpa only [re,stateRegs,rg] using a,by simpa only [re,stateRegs,rg] using b,
        by simpa only [re,stateRegs,rg] using c,by simpa only [re,stateRegs,rg] using f⟩
    apply eventually_weaken _ _ _ _ _ (ih e (i+1) (by omega) (by simp [re,stateRegs]) sep' phys')
    rintro t ⟨loc,pr,lab,mem⟩
    exact ⟨loc,by simpa only [preserved,re,stateRegs,rg] using pr,by simpa only [re,stateRegs,rg] using lab,
      by simpa only [stores,re,stateRegs,rg,de] using mem⟩

theorem args (s : MachineData) (lab work : UInt64)
    (ls : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 8#64) 8 = some (lab.toNat : Int))
    (ws : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 40#64) 8 = some (work.toNat : Int)) :
    Sweep.At search 335 s fun t => t.pc = executable.addrOf 339 ∧
      t.data.regs = {s.regs with rsi := lab, rdx := work,rcx := 0} ∧ t.data.dmem = s.dmem := by
  have op0 : search[335]? = some (.label (Sweep.labelAt search 335)) := rfl
  have op1 : search[336]? = some ⸨dir| movq 8(%r12), %rsi ⸩ := rfl
  have op2 : search[337]? = some ⸨dir| movq 40(%r14), %rdx ⸩ := rfl
  have op3 : search[338]? = some ⸨dir| xorl %ecx, %ecx ⸩ := rfl
  apply step_at op0
  apply step_at op1
  sym => kstep 0; tactic =>
    autom_access
    simp only [show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 by rfl,ls,Kraken.Effects.All]
    apply step_at op2
    sym => kstep 0; tactic =>
      autom_access
      simp only [show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 by rfl,ws,Kraken.Effects.All]
      apply step_at op3
      sym => kstep 0; tactic =>
        apply Eventually.done
        simp (config := {zetaDelta := true})
        rfl

theorem stores_frame (ref lab : Array Nat) (work : BitVec 64) (k i : Nat) (μ : DataMem) (addr : BitVec 64)
    (size : Nat) (bound : ∀ j, i ≤ j → j<i+k → ByteDisjoint addr size (labelSlot work ref[j]!) 4) :
    Mem.loadInt (stores ref lab work k i μ) addr size = Mem.loadInt μ addr size := by
  induction k generalizing i μ with
  | zero => rfl
  | succ k ih =>
    rw [stores,ih (i+1) _ (fun j lo hi => bound _ (by omega) (by omega))]
    exact load_store_other _ _ _ _ _ _ (bound i (by omega) (by omega))

/-- Scatter a permutation through the real leaf helper from its entry to
its original return address. The physical scratch array represents exactly
HexGraphIso's scatter result and the memory frame is explicit. -/
theorem scatter_return (s : MachineData) (ref : Array Nat) (st : Search n) (lab work : UInt64) (ra : Int64)
    (nb : n < 2^31) (rr : Labels n ref) (ll : Labels n st.lab) (ww : st.workperm.size = n)
    (ls : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 8#64) 8 = some (lab.toNat : Int))
    (ws : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 40#64) 8 = some (work.toNat : Int))
    (phys : State {s with regs := {s.regs with rsi := lab,rdx := work,rcx := 0}} ref st.lab st.workperm n)
    (sep : Apart {s with regs := {s.regs with rsi := lab,rdx := work,rcx := 0}} n)
    (ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (stack : OutsideLabels work.toBitVec n s.regs.rsp.toBitVec 8) :
    Sweep.At search 335 s fun t => t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp+8 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.rbx = s.regs.rbx ∧
      LabelsAt t.data.dmem work.toBitVec (scatter ref st).workperm ∧
      t.data.dmem = stores ref st.lab work.toBitVec n 0 s.dmem := by
  apply eventually_trans _ _ _ _ (args s lab work ls ws)
  rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  subst pc
  change d.regs = _ at rg
  change d.dmem = _ at dm
  have sp : Apart d n := by
    obtain ⟨a,b,c,e⟩ := sep
    exact ⟨by simpa only [rg] using a,by simpa only [rg] using b,by simpa only [rg] using c,by simpa only [rg] using e⟩
  have ip : State d ref st.lab (scatterW ref st.lab st.workperm 0) n := by
    obtain ⟨a,b,c,e⟩ := phys
    exact ⟨by simpa only [rg,dm] using a,by simpa only [rg,dm] using b,by simpa only [rg,dm] using c,
      by simpa only [rg,dm,scatterW,List.range_zero,List.foldl_nil] using e⟩
  apply eventually_trans _ _ _ _ (scatter_loop d ref st 0 n nb (by omega) rr ll ww (by simp [rg]) sp ip)
  rintro ⟨e,pc⟩ ⟨loc,pr,labels,writes⟩
  change pc = _ at loc
  subst pc
  change e.dmem = _ at writes
  change LabelsAt e.dmem _ _ at labels
  obtain ⟨_,_,workeq,context,stackEq,node,state,r15,bp,bx⟩ := pr
  change e.regs.rsp = d.regs.rsp at stackEq
  have safe : Mem.loadInt e.dmem e.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) := by
    rw [writes,stackEq,rg,dm,stores_frame]
    · exact ret
    · intro j lo hi
      exact stack _ (rr.bound j (by omega))
  have lbl : search[347]? = some (.label (Sweep.labelAt search 347)) := rfl
  have op : search[348]? = some ⸨dir| retq ⸩ := rfl
  apply step_at lbl
  apply step_at op
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load,Kraken.Effects.All_require_read_access,Width.bytes,
      safe,Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat,Width.bits,BitVec.setWidth_eq]
    apply Eventually.done
    refine ⟨by simp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change UInt64.ofBitVec (e.regs.rsp.toBitVec+8) = _
      rw [stackEq,rg]
      rfl
    · exact context.trans (by rw [rg])
    · exact node.trans (by rw [rg])
    · exact state.trans (by rw [rg])
    · exact r15.trans (by rw [rg])
    · exact bp.trans (by rw [rg])
    · exact bx.trans (by rw [rg])
    · simpa only [rg] using labels
    · simpa only [rg,dm] using writes

end NautyVerified.Standalone.LeafScatter
