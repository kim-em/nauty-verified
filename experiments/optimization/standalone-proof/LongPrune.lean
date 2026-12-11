import Prune

namespace NautyVerified.Standalone.LongPrune
open Hex.GraphIso.Nauty Std Kraken.X64.Parser LinkedSearch Prune
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

private def keep (r : Reg64s) := {r with rax := 0,r9 := 0,r10 := 0}

private theorem span (ptr : UInt64) (i : Nat) :
    slot ptr (.ofNat i) = (ptr + UInt64.ofNat (8*i)).toBitVec := by
  change _ + BitVec.ofNat 64 i * 8#64 = _ + BitVec.ofNat 64 (8*i)
  rw [Nat.mul_comm,BitVec.ofNat_mul]

private def fitsWord (fixed entry : VSet n) (j : Nat) :=
  denseRowWord fixed.toNat j &&& ~~~(denseRowWord entry.toNat j) == 0#64

private theorem fits_iff (fixed entry : VSet n) (j : Nat) : fitsWord fixed entry j = true ↔
    ∀ k < 64, fixed.mem (64*j+k) = true → entry.mem (64*j+k) = true := by
  have bit (a : VSet n) (k : Nat) (h : k<64) :
      (denseRowWord a.toNat j).getMsbD k = a.mem (64*j+k) := by
    simpa only [show (64*j+k)/64=j by omega,show (64*j+k)%64=k by omega] using denseRowWord_mem a (64*j+k)
  unfold fitsWord
  rw [beq_iff_eq]
  constructor
  · intro eq k kb hit
    have e := congrArg (fun v : BitVec 64 => v.getMsbD k) eq
    simp only [BitVec.getMsbD_and,BitVec.getMsbD_not,bit _ k kb,kb,decide_true,hit] at e
    simpa using e
  · intro h
    apply BitVec.eq_of_getMsbD_eq
    intro k kb
    simp only [BitVec.getMsbD_and,BitVec.getMsbD_not,bit _ k kb,kb,decide_true]
    cases eq : fixed.mem (64*j+k) with
    | false => simp
    | true => simp [h k kb eq]

private theorem words_subset (fixed entry : VSet n) (m : Nat) (enough : n ≤ 64*m) :
    fixed.subset entry = true ↔ ∀ j < m, fitsWord fixed entry j = true := by
  rw [VSet.subset_iff]
  constructor
  · intro h j _
    exact (fits_iff _ _ _).mpr (fun k _ => h _)
  · intro h i hi
    have ib := VSet.mem_lt hi
    have eq : 64*(i/64)+i%64=i := by omega
    have next := (fits_iff _ _ _).mp (h (i/64) (by omega)) (i%64) (by omega)
    rw [eq] at next
    exact next hi

private theorem borrow (x y : BitVec 64) :
    ((x-y).unsigned != x.unsigned - y.unsigned) = decide (x.toNat < y.toNat) := by
  by_cases h : x.toNat < y.toNat
  · have ne : (x-y).unsigned ≠ x.unsigned - y.unsigned := by unfold BitVec.unsigned;omega
    simp [h,ne]
  · have le : y ≤ x := by rw [BitVec.le_def];omega
    have eq : (x-y).unsigned = x.unsigned - y.unsigned := by
      unfold BitVec.unsigned
      rw [BitVec.toNat_sub_of_le le];omega
    simp [h,eq]

private theorem guard859 (s : MachineData) :
    Sweep.At search 859 s fun t => t.pc = executable.addrOf (if s.regs.rdx.toNat < s.regs.rcx.toNat then 862 else 886) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  apply step_at (p := search) (k := 859) (d := .label (Sweep.labelAt search 859)) rfl
  apply step_at (p := search) (k := 860) (d := ⸨dir| cmpq %rcx, %rdx ⸩) rfl
  sym => kstep 0; tactic =>
    apply Sweep.branch (p := search) (k := 861) (cc := .ae) (label := Sweep.labelAt search 886) _ rfl (dest := 886) (by decide +kernel)
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp,borrow]
    by_cases h : s.regs.rdx.toNat < s.regs.rcx.toNat <;> simp [h, show s.regs.rcx.toNat ≤ s.regs.rdx.toNat ↔ ¬ s.regs.rdx.toNat < s.regs.rcx.toNat by omega] <;> rfl

private theorem guard863 (s : MachineData) :
    Sweep.At search 863 s fun t => t.pc = executable.addrOf (if s.regs.r9.toNat < s.regs.r8.toNat then 866 else 872) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  apply step_at (p := search) (k := 863) (d := .label (Sweep.labelAt search 863)) rfl
  apply step_at (p := search) (k := 864) (d := ⸨dir| cmpq %r8, %r9 ⸩) rfl
  sym => kstep 0; tactic =>
    apply Sweep.branch (p := search) (k := 865) (cc := .ae) (label := Sweep.labelAt search 872) _ rfl (dest := 872) (by decide +kernel)
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp,borrow]
    by_cases h : s.regs.r9.toNat < s.regs.r8.toNat <;> simp [h, show s.regs.r8.toNat ≤ s.regs.r9.toNat ↔ ¬ s.regs.r9.toNat < s.regs.r8.toNat by omega] <;> rfl

private theorem guard875 (s : MachineData) :
    Sweep.At search 875 s fun t => t.pc = executable.addrOf (if s.regs.r9.toNat < s.regs.r8.toNat then 878 else 882) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  apply step_at (p := search) (k := 875) (d := .label (Sweep.labelAt search 875)) rfl
  apply step_at (p := search) (k := 876) (d := ⸨dir| cmpq %r8, %r9 ⸩) rfl
  sym => kstep 0; tactic =>
    apply Sweep.branch (p := search) (k := 877) (cc := .ae) (label := Sweep.labelAt search 882) _ rfl (dest := 882) (by decide +kernel)
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp,borrow]
    by_cases h : s.regs.r9.toNat < s.regs.r8.toNat <;> simp [h, show s.regs.r8.toNat ≤ s.regs.r9.toNat ↔ ¬ s.regs.r9.toNat < s.regs.r8.toNat by omega] <;> rfl

private theorem jump871 (s : MachineData) {P : MachineState → Prop} (go : Sweep.At search 863 s P) : Sweep.At search 871 s P := by
  have op : search[871]? = some (.instr (.regular .W64 .W64
    (.jmp (.rel (.sub (.label (Sweep.labelAt search 863)) .after_current_instruction))))) := rfl
  have target := Kraken.label?_eq_some_addrOf (p := search) (k := 863) (lbl := Sweep.labelAt search 863)
    (by decide +kernel)
  apply step_at op
  letI := search.toExecutable.labels
  simp only [Directive.interp,Instr.interp,Operation.interp,RelRegOrMem.interp,ConstExpr.interp!,
    Kraken.Effects.All,Int64.ofBitVec_toBitVec]
  rw [Int64.add_comm,Int64.sub_add_cancel,Kraken.Labels.label!_of_label? target]
  exact go

private theorem jump881 (s : MachineData) {P : MachineState → Prop} (go : Sweep.At search 875 s P) : Sweep.At search 881 s P := by
  have op : search[881]? = some (.instr (.regular .W64 .W64
    (.jmp (.rel (.sub (.label (Sweep.labelAt search 875)) .after_current_instruction))))) := rfl
  have target := Kraken.label?_eq_some_addrOf (p := search) (k := 875) (lbl := Sweep.labelAt search 875)
    (by decide +kernel)
  apply step_at op
  letI := search.toExecutable.labels
  simp only [Directive.interp,Instr.interp,Operation.interp,RelRegOrMem.interp,ConstExpr.interp!,
    Kraken.Effects.All,Int64.ofBitVec_toBitVec]
  rw [Int64.add_comm,Int64.sub_add_cancel,Kraken.Labels.label!_of_label? target]
  exact go

private theorem jump885 (s : MachineData) {P : MachineState → Prop} (go : Sweep.At search 859 s P) : Sweep.At search 885 s P := by
  have op : search[885]? = some (.instr (.regular .W64 .W64
    (.jmp (.rel (.sub (.label (Sweep.labelAt search 859)) .after_current_instruction))))) := rfl
  have target := Kraken.label?_eq_some_addrOf (p := search) (k := 859) (lbl := Sweep.labelAt search 859)
    (by decide +kernel)
  apply step_at op
  letI := search.toExecutable.labels
  simp only [Directive.interp,Instr.interp,Operation.interp,RelRegOrMem.interp,ConstExpr.interp!,
    Kraken.Effects.All,Int64.ofBitVec_toBitVec]
  rw [Int64.add_comm,Int64.sub_add_cancel,Kraken.Labels.label!_of_label? target]
  exact go

local macro "memory_operand" h:Lean.Parser.Tactic.rwRule : tactic => `(tactic|
  (simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
     BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, Int64.reduceToInt,
     BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.ofInt_add, BitVec.ofInt_mul,
     show BitVec.ofInt 64 0 = 0#64 by rfl, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 by rfl,
     MachineData.load, MachineData.store, Kraken.Effects.All_require_read_access,
     Kraken.Effects.All_require_write_access]
   rw [$h]
   simp only [Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat]))


private theorem intersect_word (s : MachineData) (target reps : BitVec 64)
    (r : Mem.loadInt s.dmem (slot s.regs.r10 s.regs.r9) 8 = some (reps.toNat : Int))
    (t : Mem.loadInt s.dmem (slot s.regs.rdi s.regs.r9) 8 = some (target.toNat : Int)) :
    Eventually (step1 executable) (fun last => last.pc = executable.addrOf 881 ∧
      last.data.regs = {s.regs with rax := .ofBitVec reps, r9 := .ofBitVec ((s.regs.r9.toBitVec.setWidth 32 + 1#32).setWidth 64)} ∧
      last.data.dmem = Mem.storeInt s.dmem (slot s.regs.rdi s.regs.r9) 8
        (target &&& reps).toInt) ⟨s, executable.addrOf 878⟩ := by
  have load : search[878]? = some ⸨dir| movq (%r10,%r9,8), %rax ⸩ := rfl
  have intersect : search[879]? = some ⸨dir| andq %rax, (%rdi,%r9,8) ⸩ := rfl
  have advance : search[880]? = some ⸨dir| incl %r9d ⸩ := rfl
  unfold slot at *
  apply step_at load
  sym => kstep 0; tactic =>
    memory_operand r
    apply step_at intersect
    sym => kstep 0; tactic =>
      memory_operand t
      simp (config := {zetaDelta := true}) only [t, Kraken.Effects.All, BitVec.ofInt_natCast,
        MachineData.store, Kraken.Effects.All_require_write_access, Width.bytes, Width.bits]
      intro _
      apply step_at advance
      sym => kstep 0; tactic =>
        apply Eventually.done
        simp (config := {zetaDelta := true}) [BitVec.and_comm]
        exact ⟨rfl, rfl⟩


private theorem probe (s : MachineData) (fix entry : BitVec 64)
    (entryAt : Mem.loadInt s.dmem (slot s.regs.rdx s.regs.r9) 8 = some (entry.toNat : Int))
    (fixedAt : Mem.loadInt s.dmem (slot s.regs.rsi s.regs.r9) 8 = some (fix.toNat : Int)) :
    Sweep.At search 866 s fun t => t.pc = executable.addrOf (if fix &&& ~~~entry == 0#64 then 870 else 882) ∧
      t.data.regs = {s.regs with rax := .ofBitVec (~~~entry)} ∧ t.data.dmem = s.dmem := by
  unfold slot at *
  apply step_at (p := search) (k := 866) (d := ⸨dir| movq (%rdx,%r9,8), %rax ⸩) rfl
  sym => kstep 0; tactic =>
    memory_operand entryAt
    apply step_at (p := search) (k := 867) (d := ⸨dir| notq %rax ⸩) rfl
    sym => kstep 0; tactic =>
      apply step_at (p := search) (k := 868) (d := ⸨dir| testq %rax, (%rsi,%r9,8) ⸩) rfl
      sym => kstep 0; tactic =>
        memory_operand fixedAt
        intro _
        apply Sweep.branch (p := search) (k := 869) (cc := .ne) (label := Sweep.labelAt search 882) _ rfl (dest := 882) (by decide +kernel)
        apply Eventually.done
        refine ⟨?_,?_,rfl⟩
        · simp (config := {zetaDelta := true}) [CondCode.interp,BitVec.and_comm]
          by_cases eq : fix &&& ~~~entry = 0#64 <;> simp [eq,BitVec.and_comm] <;> rfl
        · simp (config := {zetaDelta := true})

private theorem incr (s : MachineData) (i : Nat) (index : s.regs.r9 = .ofNat i) (fit : i+1 < 2^32) :
    Sweep.At search 870 s fun t => t.pc = executable.addrOf 863 ∧ t.data.regs = {s.regs with r9 := .ofNat (i+1)} ∧
      t.data.dmem = s.dmem := by
  apply step_at (p := search) (k := 870) (d := ⸨dir| incl %r9d ⸩) rfl
  sym => kstep 0; tactic =>
    apply jump871
    apply Eventually.done
    refine ⟨rfl,?_,rfl⟩
    simp (config := {zetaDelta := true}) [index,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    rw [← BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) fit]
    exact UInt64.ofNat_add i 1

private theorem zero862 (s : MachineData) {P : MachineState → Prop}
    (go : ∀ t, t.regs = {s.regs with r9 := 0} → t.dmem = s.dmem → Sweep.At search 863 t P) :
    Sweep.At search 862 s P := by
  apply step_at (p := search) (k := 862) (d := ⸨dir| xorl %r9d, %r9d ⸩) rfl
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    intros
    apply go <;> rfl

def half (p : UInt64) (m : Nat) := p + UInt64.ofNat (8*m)

private theorem start_apply (s : MachineData) (m : Nat) (size : s.regs.r8 = .ofNat m) {P : MachineState → Prop}
    (go : ∀ t, t.regs = {s.regs with r9 := 0,r10 := half s.regs.rdx m} → t.dmem = s.dmem → Sweep.At search 875 t P) :
    Sweep.At search 872 s P := by
  apply step_at (p := search) (k := 872) (d := .label (Sweep.labelAt search 872)) rfl
  apply step_at (p := search) (k := 873) (d := ⸨dir| leaq (%rdx,%r8,8), %r10 ⸩) rfl
  sym => kstep 0; tactic =>
    apply step_at (p := search) (k := 874) (d := ⸨dir| xorl %r9d, %r9d ⸩) rfl
    sym => kstep 0; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      intros
      apply go
      · simp (config := {zetaDelta := true}) [half,size]
        apply UInt64.toBitVec_inj.mp
        simp [BitVec.ofInt_mul,BitVec.mul_comm]
      · rfl

private theorem advance (s : MachineData) (m : Nat) (size : s.regs.r8 = .ofNat m) {P : MachineState → Prop}
    (go : ∀ t, t.regs = {s.regs with rdx := half (half s.regs.rdx m) m} → t.dmem = s.dmem → Sweep.At search 859 t P) :
    Sweep.At search 882 s P := by
  apply step_at (p := search) (k := 882) (d := .label (Sweep.labelAt search 882)) rfl
  apply step_at (p := search) (k := 883) (d := ⸨dir| leaq (%rdx,%r8,8), %rdx ⸩) rfl
  sym => kstep 0; tactic =>
    apply step_at (p := search) (k := 884) (d := ⸨dir| leaq (%rdx,%r8,8), %rdx ⸩) rfl
    sym => kstep 0; tactic =>
      apply jump885
      apply go
      · simp (config := {zetaDelta := true}) only [address_size,BitVec.ofInt_toInt,Int64.toInt_zero,BitVec.ofInt_mul,BitVec.ofNat_uInt64ToNat,
          BitVec.setWidth_eq,BitVec.ofNat_toNat,BitVec.ofInt_ofNat,show BitVec.ofInt 64 0 = 0#64 by rfl,BitVec.add_zero,
          show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 by rfl,size,half]
        congr 1
        apply UInt64.toBitVec_inj.mp
        change _ + BitVec.ofNat 64 m * 8#64 + BitVec.ofNat 64 m * 8#64 = _ + BitVec.ofNat 64 (8*m) + BitVec.ofNat 64 (8*m)
        rw [Nat.mul_comm 8, BitVec.ofNat_mul]
      · rfl


private def checks (fx entry : VSet n) (i k : Nat) :=
  (List.range' i k).all (fitsWord fx entry)

private theorem check_loop (s : MachineData) (fixed entry : VSet n) (i k m : Nat) (len : i+k=m)
    (fit : m < 2^32) (size : s.regs.r8 = .ofNat m) (index : s.regs.r9 = .ofNat i)
    (f : DenseRowAt s.dmem s.regs.rsi m fixed) (e : DenseRowAt s.dmem s.regs.rdx m entry) :
    Sweep.At search 863 s fun t => t.pc = executable.addrOf (if checks fixed entry i k then 872 else 882) ∧
      keep t.data.regs = keep s.regs ∧ t.data.dmem = s.dmem := by
  induction k generalizing s i with
  | zero =>
    simp only [Nat.add_zero] at len
    subst i
    apply eventually_weaken _ _ _ _ _ (guard863 s)
    rintro t ⟨pc,reg,mem⟩
    exact ⟨by simpa [checks,index,size] using pc,by rw [reg],mem⟩
  | succ k ih =>
    have lt : i<m := by omega
    apply eventually_trans _ _ _ _ (guard863 s)
    rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
    dsimp only at loc br bm
    simp [index,size,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : m<2^64),Nat.mod_eq_of_lt (by omega : i<2^64),lt] at loc
    subst pc
    apply eventually_trans _ _ _ _ (probe b (denseRowWord fixed.toNat i) (denseRowWord entry.toNat i)
      (by rw [bm,br,index,span];exact e i lt) (by rw [bm,br,index,span];exact f i lt))
    rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
    dsimp only at loc cr cm
    change pc = executable.addrOf (if fitsWord fixed entry i then 870 else 882) at loc
    cases hit : fitsWord fixed entry i
    · simp only [hit,Bool.false_eq_true,ite_false] at loc
      apply Eventually.done
      exact ⟨by simpa [checks,List.range'_succ,hit] using loc,by rw [cr,br];rfl,cm.trans bm⟩
    · simp only [hit,ite_true] at loc
      subst pc
      apply eventually_trans _ _ _ _ (incr c i (by rw [cr,br];exact index) (by omega))
      rintro ⟨d,pc⟩ ⟨loc,dr,dm⟩
      dsimp only at loc dr dm
      subst pc
      apply eventually_weaken _ _ _ _ _ (ih d (i+1) (by omega) (by rw [dr,cr,br];exact size)
        (by rw [dr]) (by rw [dm,cm,bm,dr,cr,br];exact f) (by rw [dm,cm,bm,dr,cr,br];exact e))
      rintro t ⟨pc,reg,mem⟩
      exact ⟨by unfold checks at pc ⊢; rw [List.range'_succ,List.all_cons,hit];exact pc,by rw [reg,dr,cr,br];rfl,mem.trans (dm.trans (cm.trans bm))⟩

private theorem check_entry (s : MachineData) (fixed entry : VSet n) (m : Nat)
    (fit : m < 2^32) (enough : n≤64*m) (size : s.regs.r8 = .ofNat m)
    (f : DenseRowAt s.dmem s.regs.rsi m fixed) (e : DenseRowAt s.dmem s.regs.rdx m entry) :
    Sweep.At search 862 s fun t => t.pc = executable.addrOf (if fixed.subset entry then 872 else 882) ∧
      keep t.data.regs = keep s.regs ∧ t.data.dmem = s.dmem := by
  have same : checks fixed entry 0 m = fixed.subset entry := by
    rw [Bool.eq_iff_iff,words_subset fixed entry m enough]
    simp [checks,List.all_eq_true,List.mem_range']
  apply zero862
  intro b br bm
  apply eventually_weaken _ _ _ _ _ (check_loop b fixed entry 0 m m (by omega) fit (by rw [br];exact size)
    (by rw [br];rfl) (by rw [bm,br];exact f) (by rw [bm,br];exact e))
  rintro t ⟨pc,reg,mem⟩
  exact ⟨by rwa [same] at pc,by rw [reg,br];rfl,mem.trans bm⟩

private theorem apply_loop (s : MachineData) (i m : Nat) (words : List (BitVec 64 × BitVec 64))
    (length : i + words.length = m) (mb : m < 2^32) (ix : s.regs.r9 = .ofNat i)
    (size : s.regs.r8 = .ofNat m)
    (values : ∀ j a b, words[j]? = some (a,b) →
      Mem.loadInt s.dmem (slot s.regs.rdi (.ofNat (i+j))) 8 = some (a.toNat : Int) ∧
      Mem.loadInt s.dmem (slot s.regs.r10 (.ofNat (i+j))) 8 = some (b.toNat : Int))
    (apart : ∀ j < m, ∀ k < m, j < k →
      ByteDisjoint (slot s.regs.rdi (.ofNat k)) 8 (slot s.regs.rdi (.ofNat j)) 8 ∧
      ByteDisjoint (slot s.regs.r10 (.ofNat k)) 8 (slot s.regs.rdi (.ofNat j)) 8) :
    Sweep.At search 875 s fun last => last.pc = executable.addrOf 882 ∧
      last.data.regs.r9 = .ofNat m ∧ keep last.data.regs = keep s.regs ∧
      last.data.dmem = applyMasks s.regs.rdi i s.dmem words := by
  induction words generalizing i s with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at length
    subst m
    apply eventually_weaken _ _ _ _ _ (guard875 s)
    rintro last ⟨pc, regs, mem⟩
    exact ⟨by simpa [ix,size] using pc, by rw [regs, ix], by rw [regs], mem⟩
  | cons head rest ih =>
    obtain ⟨value, mask⟩ := head
    simp only [List.length_cons] at length
    have lt : i < m := by omega
    apply eventually_trans _ _ _ _ (guard875 s)
    rintro ⟨d,pc⟩ ⟨loc,regs,dm⟩
    change pc = _ at loc
    simp [ix,size,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : i<2^64),Nat.mod_eq_of_lt (by omega : m<2^64),lt] at loc
    subst pc
    change d.regs = s.regs at regs
    change d.dmem = s.dmem at dm
    obtain ⟨v, r⟩ := values 0 value mask rfl
    simp only [Nat.add_zero] at v r
    apply eventually_trans _ _ _ _ (intersect_word d value mask
      (by simpa only [regs, dm, ix] using r) (by simpa only [regs, dm, ix] using v))
    rintro ⟨e,pc⟩ ⟨loc, re, me⟩
    change pc = _ at loc
    subst pc
    dsimp only at re me
    apply jump881
    have index : e.regs.r9 = UInt64.ofNat (i+1) := by
      rw [re, regs, ix]
      apply UInt64.toBitVec_inj.mp
      change ((BitVec.ofNat 64 i).setWidth 32 + 1#32).setWidth 64 = BitVec.ofNat 64 (i+1)
      rw [BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64), ← BitVec.ofNat_add]
      rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega)]
    have mem : e.dmem = Mem.storeInt s.dmem (slot s.regs.rdi (.ofNat i)) 8 (value &&& mask).toInt := by
      simpa only [regs, dm, ix] using me
    apply eventually_weaken _ _ _ _ _ (ih e (i+1) (by omega) index
      (by simpa only [re, regs] using size) ?_ (by simpa only [re, regs] using apart))
    · rintro last ⟨pc, ir, sp, out⟩
      exact ⟨pc, ir, by rw [sp,re,regs];rfl,
        by simpa only [re,regs,mem,applyMasks] using out⟩
    · intro j a b h
      have bound : j < rest.length := by
        apply Nat.lt_of_not_ge
        intro off
        rw [List.getElem?_eq_none off] at h
        contradiction
      obtain ⟨x,y⟩ := values (j+1) a b h
      have sep := apart i lt (i+1+j) (by omega) (by omega)
      simp only [re, regs, mem, load_store_other _ _ _ _ _ _ sep.1,
        load_store_other _ _ _ _ _ _ sep.2]
      simpa only [show i+1+j = i+(j+1) by omega] using And.intro x y



private def Outside (ptr : UInt64) (m : Nat) (before after : DataMem) :=
  ∀ a w, (∀ j < m, ByteDisjoint a w (slot ptr (.ofNat j)) 8) → Mem.loadInt after a w = Mem.loadInt before a w

private theorem apply_entry (s : MachineData) (m : Nat) (target reps : VSet n)
    (fit : m<2^32) (size : s.regs.r8 = .ofNat m)
    (tgt : DenseRowAt s.dmem s.regs.rdi m target) (src : DenseRowAt s.dmem (half s.regs.rdx m) m reps)
    (apart : ∀ j < m, ∀ k < m, j<k →
      ByteDisjoint (slot s.regs.rdi (.ofNat k)) 8 (slot s.regs.rdi (.ofNat j)) 8 ∧
      ByteDisjoint (slot (half s.regs.rdx m) (.ofNat k)) 8 (slot s.regs.rdi (.ofNat j)) 8) :
    Sweep.At search 872 s fun t => t.pc = executable.addrOf 882 ∧ keep t.data.regs = keep s.regs ∧
      DenseRowAt t.data.dmem s.regs.rdi m (target.inter reps) ∧ Outside s.regs.rdi m s.dmem t.data.dmem := by
  let words := denseCountWords target.toNat reps.toNat m
  have len : words.length = m := denseCountWords_length .. 
  apply start_apply s m size
  intro b br bm
  apply eventually_weaken _ _ _ _ _ (apply_loop b 0 m words (by simpa using len) fit (by rw [br];rfl)
    (by rw [br];exact size) ?_ (by rw [br];exact apart))
  · rintro t ⟨pc,_,reg,mem⟩
    rw [br,bm] at mem
    refine ⟨pc,by rw [reg,br];rfl,?_,?_⟩
    · intro j jb
      rw [word_inter,mem]
      have h := Prune.written s.regs.rdi 0 s.dmem words (by
        intro u hu v hv lt
        rw [len] at hu hv
        have h := (apart u hu v hv lt).1
        exact fun a ha b hb same => h b hb a ha (by simpa only [Nat.zero_add] using same.symm))
        j _ _ (denseCountWords_index _ _ _ _ jb)
      simpa only [Nat.zero_add,span] using h
    · intro a w sep
      rw [mem,Prune.unaffected]
      simpa only [len,Nat.zero_add] using sep
  · intro j a r h
    have jb : j < m := by
      apply Nat.lt_of_not_ge;intro neg
      rw [List.getElem?_eq_none (by omega)] at h
      contradiction
    change (denseCountWords _ _ m)[j]? = _ at h
    rw [denseCountWords_index _ _ _ _ jb] at h
    cases h
    simp only [br,bm,Nat.zero_add,span]
    exact ⟨tgt j jb,src j jb⟩

def entryBase (base : UInt64) (m k : Nat) := base + UInt64.ofNat (16*m*k)

private theorem step_base (base : UInt64) (m k : Nat) :
    half (half (entryBase base m k) m) m = entryBase base m (k+1) := by
  apply UInt64.toBitVec_inj.mp
  change _ + BitVec.ofNat 64 (16*m*k) + BitVec.ofNat 64 (8*m) + BitVec.ofNat 64 (8*m) =
    _ + BitVec.ofNat 64 (16*m*(k+1))
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
  rw [Nat.mul_add,Nat.mul_one]
  congr 2
  omega

private theorem done886 (s : MachineData) (ra : Int64)
    (ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    Sweep.At search 886 s fun t => t.pc = ra ∧ t.data.regs = {s.regs with rsp := s.regs.rsp+8} ∧ t.data.dmem = s.dmem := by
  apply step_at (p := search) (k := 886) (d := .label (Sweep.labelAt search 886)) rfl
  apply step_at (p := search) (k := 887) (d := ⸨dir| retq ⸩) rfl
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) [MachineData.load,Width.bytes,Kraken.Effects.All_require_read_access,ret,Kraken.Effects.All]
    apply Eventually.done
    exact ⟨by simp,rfl,rfl⟩


private def foldEntry (fixed : VSet n) (t : VSet n) (p : VSet n × VSet n) :=
  if fixed.subset p.1 then t.inter p.2 else t

/-- Consecutive m-word fix and representative masks at each workspace pair. -/
def Workspace (mem : DataMem) (base : UInt64) (m k : Nat) (entries : List (VSet n × VSet n)) : Prop :=
  ∀ j e, entries[j]? = some e →
    DenseRowAt mem (entryBase base m (k+j)) m e.1 ∧
    DenseRowAt mem (half (entryBase base m (k+j)) m) m e.2

private theorem restore_row {set : VSet n} (outside : Outside ptr m before after) (row : DenseRowAt before base m set)
    (sep : ∀ j < m, ∀ k < m, ByteDisjoint (slot base (.ofNat j)) 8 (slot ptr (.ofNat k)) 8) :
    DenseRowAt after base m set := by
  intro j jb
  rw [← span,outside _ _ (sep j jb),span]
  exact row j jb

private theorem entry_loop (s : MachineData) (base : UInt64) (m k limit : Nat)
    (entries : List (VSet n × VSet n)) (target fixed : VSet n)
    (length : k+entries.length=limit) (fit : m < 2^32) (pos : 0 < m) (enough : n≤64*m)
    (nowrap : base.toNat + 16*m*limit < 2^64) (size : s.regs.r8 = .ofNat m)
    (cur : s.regs.rdx = entryBase base m k) (stop : s.regs.rcx = entryBase base m limit)
    (targetAt : DenseRowAt s.dmem s.regs.rdi m target) (fixedAt : DenseRowAt s.dmem s.regs.rsi m fixed)
    (workspace : Workspace s.dmem base m k entries)
    (distinct : ∀ j < m, ∀ l < m, j<l → ByteDisjoint (slot s.regs.rdi (.ofNat l)) 8 (slot s.regs.rdi (.ofNat j)) 8)
    (fixedApart : ∀ j < m, ∀ l < m, ByteDisjoint (slot s.regs.rsi (.ofNat j)) 8 (slot s.regs.rdi (.ofNat l)) 8)
    (workApart : ∀ j < limit, ∀ b ∈ [entryBase base m j,half (entryBase base m j) m],
      ∀ x < m, ∀ y < m, ByteDisjoint (slot b (.ofNat x)) 8 (slot s.regs.rdi (.ofNat y)) 8) :
    Sweep.At search 859 s fun t => t.pc = executable.addrOf 886 ∧
      t.data.regs.rsp = s.regs.rsp ∧ DenseRowAt t.data.dmem s.regs.rdi m (entries.foldl (foldEntry fixed) target) ∧
      Outside s.regs.rdi m s.dmem t.data.dmem := by
  induction entries generalizing s k target with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at length
    subst k
    apply eventually_weaken _ _ _ _ _ (guard859 s)
    rintro t ⟨pc,reg,mem⟩
    exact ⟨by simpa [cur,stop] using pc,by rw [reg],by rw [mem];exact targetAt,by intro a w _;rw [mem]⟩
  | cons entry rest ih =>
    obtain ⟨fx,reps⟩ := entry
    have rem : k+1+rest.length=limit := by simp only [List.length_cons] at length;omega
    have kl : k < limit := by omega
    have mulpos : 0 < 16*m := by omega
    have off : 16*m*k < 16*m*limit := Nat.mul_lt_mul_of_pos_left kl mulpos
    have num (j : Nat) (jb : 16*m*j ≤ 16*m*limit) : (entryBase base m j).toNat = base.toNat + 16*m*j := by
      unfold entryBase
      simp only [UInt64.toNat_add,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : 16*m*j < 2^64),
        Nat.mod_eq_of_lt (by omega : base.toNat+16*m*j < 2^64)]
    have guard : s.regs.rdx.toNat < s.regs.rcx.toNat := by
      rw [cur,stop,num k (by omega),num limit (Nat.le_refl _)];omega
    apply eventually_trans _ _ _ _ (guard859 s)
    rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
    dsimp only at loc br bm
    simp only [guard,ite_true] at loc
    subst pc
    obtain ⟨fixAt,repAt⟩ := workspace 0 (fx,reps) rfl
    simp only [Nat.add_zero] at fixAt repAt
    apply eventually_trans _ _ _ _ (check_entry b fixed fx m fit enough (by rw [br,size])
      (by rw [bm,br];exact fixedAt) (by rw [bm,br,cur];exact fixAt))
    rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
    dsimp only at loc cr cm
    rw [br] at cr
    have r8 : c.regs.r8 = s.regs.r8 := by have eq := congrArg Reg64s.r8 cr; exact eq
    have dx : c.regs.rdx = s.regs.rdx := by have eq := congrArg Reg64s.rdx cr; exact eq
    have di : c.regs.rdi = s.regs.rdi := by have eq := congrArg Reg64s.rdi cr; exact eq
    rw [bm] at cm
    have after (d : MachineData) (dr : keep d.regs = keep s.regs)
        (tgt : DenseRowAt d.dmem s.regs.rdi m (foldEntry fixed target (fx,reps)))
        (outside : Outside s.regs.rdi m s.dmem d.dmem) :
        Sweep.At search 882 d fun t => t.pc = executable.addrOf 886 ∧
          t.data.regs.rsp = s.regs.rsp ∧ DenseRowAt t.data.dmem s.regs.rdi m (((fx,reps)::rest).foldl (foldEntry fixed) target) ∧
          Outside s.regs.rdi m s.dmem t.data.dmem := by
      have keep8 : d.regs.r8 = s.regs.r8 := by have eq := congrArg Reg64s.r8 dr; exact eq
      have keepDx : d.regs.rdx = s.regs.rdx := by have eq := congrArg Reg64s.rdx dr; exact eq
      have keepSp : d.regs.rsp = s.regs.rsp := by have eq := congrArg Reg64s.rsp dr; exact eq
      have keepDi : d.regs.rdi = s.regs.rdi := by have eq := congrArg Reg64s.rdi dr; exact eq
      have keepSi : d.regs.rsi = s.regs.rsi := by have eq := congrArg Reg64s.rsi dr; exact eq
      have keepCx : d.regs.rcx = s.regs.rcx := by have eq := congrArg Reg64s.rcx dr; exact eq
      apply advance d m (keep8.trans size)
      intro e er em
      apply eventually_weaken _ _ _ _ _ (ih e (k+1) (foldEntry fixed target (fx,reps)) rem
        (by rw [er];exact keep8.trans size) (by rw [er];dsimp only;rw [keepDx,cur,step_base])
        (by rw [er];exact keepCx.trans stop)
        (by rw [em,er];dsimp only;rw [keepDi];exact tgt)
        (by rw [em,er];dsimp only;rw [keepSi];exact restore_row outside fixedAt fixedApart)
        (by
          intro j entry found
          have ⟨a,b⟩ := workspace (j+1) entry found
          have next : k+(j+1)=k+1+j := by omega
          rw [next] at a b
          have inRange : k+1+j<limit := by
            apply Nat.lt_of_not_ge
            intro h
            have none := List.getElem?_eq_none (l := rest) (i := j) (by omega)
            rw [none] at found
            contradiction
          rw [em]
          exact ⟨restore_row outside a (workApart _ inRange _ (by simp)),restore_row outside b (workApart _ inRange _ (by simp))⟩)
        (by rw [er];dsimp only;rw [keepDi];exact distinct)
        (by rw [er];dsimp only;rw [keepSi,keepDi];exact fixedApart)
        (by rw [er];dsimp only;rw [keepDi];exact workApart))
      rintro t ⟨pc,sp,result,frame⟩
      have rb : e.regs.rdi = s.regs.rdi := by rw [er];exact keepDi
      rw [rb] at result frame
      refine ⟨pc,by rw [sp,er];exact keepSp,result,?_⟩
      intro addr w sep
      rw [frame _ _ sep,em,outside _ _ sep]
    cases hit : fixed.subset fx with
    | false =>
      simp only [hit,Bool.false_eq_true,ite_false] at loc
      subst pc
      apply after c cr (by rw [cm];simpa [foldEntry,hit] using targetAt)
      intro a w _
      rw [cm]
    | true =>
      simp only [hit,ite_true] at loc
      subst pc
      apply eventually_trans _ _ _ _ (apply_entry c m target reps fit (r8.trans size) (by rw [cm,di];exact targetAt)
        (by rw [cm,dx,cur];exact repAt) (by
          rw [di,dx,cur]
          intro u ub v vb lt
          exact ⟨distinct u ub v vb lt,workApart k kl _ (by simp) v vb u ub⟩))
      rintro ⟨d,pc⟩ ⟨loc,dr,tgt,outside⟩
      dsimp only at loc dr tgt outside
      subst pc
      rw [di] at tgt outside
      rw [cm] at outside
      exact after d (dr.trans cr) (by simpa [foldEntry,hit] using tgt) outside


private theorem empty_words (s : MachineData) (target fixed : VSet n) (autos : Array (VSet n × VSet n))
    (atEnd : s.regs.rcx = entryBase s.regs.rdx 0 autos.size) (ra : Int64)
    (ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    Sweep.At search nv_longprune s fun t => t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp+8 ∧
      DenseRowAt t.data.dmem s.regs.rdi 0 (longprune target fixed autos) ∧
      Outside s.regs.rdi 0 s.dmem t.data.dmem := by
  have equal : s.regs.rcx = s.regs.rdx := by simpa [entryBase] using atEnd
  apply step_at (p := search) (k := 857) (d := .label (Sweep.labelAt search 857)) rfl
  apply step_at (p := search) (k := 858) (d := ⸨dir| movl %r8d, %r8d ⸩) rfl
  sym => kstep 0; tactic =>
    generalize hx : (MachineData.mk _ _ _ _ _) = b
    apply eventually_trans _ _ _ _ (guard859 b)
    rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
    dsimp only at loc cr cm
    subst b
    simp (config := {zetaDelta := true}) [equal] at loc
    subst pc
    apply eventually_weaken _ _ _ _ _ (done886 c ra (by rw [cr,cm];exact ret))
    rintro t ⟨pc,reg,mem⟩
    exact ⟨pc,by rw [reg,cr],by intro j jb;omega,by intro a w _;rw [mem,cm]⟩

/-- From the linked System V entry to the caller's return address, scan every stored
    automorphism and update exactly the native words of HexGraphIso.longprune. -/
theorem longprune_correct (s : MachineData) (target fixed : VSet n) (autos : Array (VSet n × VSet n))
    (m : Nat) (fit : m < 2^32) (enough : n ≤ 64*m)
    (size : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (stop : s.regs.rcx = entryBase s.regs.rdx m autos.size)
    (nowrap : s.regs.rdx.toNat + 16*m*autos.size < 2^64)
    (targetAt : DenseRowAt s.dmem s.regs.rdi m target) (fixedAt : DenseRowAt s.dmem s.regs.rsi m fixed)
    (workspace : Workspace s.dmem s.regs.rdx m 0 autos.toList)
    (distinct : ∀ j < m, ∀ l < m, j<l → ByteDisjoint (slot s.regs.rdi (.ofNat l)) 8 (slot s.regs.rdi (.ofNat j)) 8)
    (fixedApart : ∀ j < m, ∀ l < m, ByteDisjoint (slot s.regs.rsi (.ofNat j)) 8 (slot s.regs.rdi (.ofNat l)) 8)
    (workApart : ∀ j < autos.size, ∀ b ∈ [entryBase s.regs.rdx m j,half (entryBase s.regs.rdx m j) m],
      ∀ x < m, ∀ y < m, ByteDisjoint (slot b (.ofNat x)) 8 (slot s.regs.rdi (.ofNat y)) 8)
    (ra : Int64) (ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (saved : ∀ j < m, ByteDisjoint s.regs.rsp.toBitVec 8 (slot s.regs.rdi (.ofNat j)) 8) :
    Sweep.At search nv_longprune s fun t => t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp+8 ∧
      DenseRowAt t.data.dmem s.regs.rdi m (longprune target fixed autos) ∧
      (∀ a w, (∀ j < m, ByteDisjoint a w (slot s.regs.rdi (.ofNat j)) 8) →
        Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w) := by
  by_cases zero : m=0
  · subst m;exact empty_words s target fixed autos stop ra ret
  have pos : 0<m := by omega
  have full : autos.toList.foldl (foldEntry fixed) target = longprune target fixed autos := by
    rw [longprune,←Array.foldl_toList]
    rfl
  apply step_at (p := search) (k := 857) (d := .label (Sweep.labelAt search 857)) rfl
  apply step_at (p := search) (k := 858) (d := ⸨dir| movl %r8d, %r8d ⸩) rfl
  sym => kstep 0; tactic =>
    generalize hx : (MachineData.mk _ _ _ _ _) = b
    have br : b.regs = {s.regs with r8 := .ofNat m} := by
      subst b
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero,BitVec.ofNat_toNat]
      change {s.regs with r8 := .ofBitVec ((s.regs.r8.toBitVec.setWidth 32).setWidth 64)} = _
      rw [size,BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) fit]
      rfl
    have bm : b.dmem = s.dmem := by subst b;rfl
    apply eventually_trans _ _ _ _ (entry_loop b s.regs.rdx m 0 autos.size autos.toList target fixed (by simp)
      fit pos enough nowrap (by rw [br]) (by rw [br];simp [entryBase]) (by rw [br];exact stop)
      (by rw [bm,br];exact targetAt) (by rw [bm,br];exact fixedAt) (by rw [bm];exact workspace)
      (by rw [br];exact distinct) (by rw [br];exact fixedApart) (by rw [br];exact workApart))
    rintro ⟨c,pc⟩ ⟨loc,sp,out,frame⟩
    dsimp only at loc sp out frame
    subst pc
    rw [br] at sp out frame
    rw [bm] at frame
    apply eventually_weaken _ _ _ _ _ (done886 c ra (by rw [sp,frame _ _ saved];exact ret))
    rintro t ⟨pc,regs,mem⟩
    refine ⟨pc,by rw [regs];dsimp only;rw [sp],?_,?_⟩
    · rw [mem,←full];exact out
    · rw [mem];exact frame

end NautyVerified.Standalone.LongPrune
