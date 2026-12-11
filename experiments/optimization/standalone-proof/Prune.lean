import DenseRows
import SplitMemory
import SweepDispatch
import LinkedSearch
import HexGraphIso.Nauty.Search.State

namespace NautyVerified.Standalone.Prune

open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
local instance : Kraken.WellFormedLayout search := layout

def slot (base index : UInt64) := base.toBitVec + index.toBitVec * 8#64

theorem word_inter (s t : VSet n) (i : Nat) :
    denseRowWord (s.inter t).toNat i = denseRowWord s.toNat i &&& denseRowWord t.toNat i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  simp only [denseRowWord, VSet.toNat_inter, Nat.shiftRight_and_distrib, BitVec.ofNat_and,
    BitVec.getLsbD_reverse, BitVec.getMsbD_and, BitVec.getLsbD_and]

local macro "memory_operand" h:Lean.Parser.Tactic.rwRule : tactic => `(tactic|
  (simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
     BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, Int64.reduceToInt,
     BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.ofInt_add, BitVec.ofInt_mul,
     show BitVec.ofInt 64 0 = 0#64 by rfl, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 by rfl,
     MachineData.load, MachineData.store, Kraken.Effects.All_require_read_access,
     Kraken.Effects.All_require_write_access]
   rw [$h]
   simp only [Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat]))

theorem intersect_word (s : MachineData) (target reps : BitVec 64)
    (r : Mem.loadInt s.dmem (slot s.regs.rsi s.regs.rcx) 8 = some (reps.toNat : Int))
    (t : Mem.loadInt s.dmem (slot s.regs.rdi s.regs.rcx) 8 = some (target.toNat : Int)) :
    Eventually (step1 executable) (fun last => last.pc = executable.addrOf 854 ∧
      last.data.regs = {s.regs with rax := .ofBitVec reps, rcx := .ofBitVec ((s.regs.rcx.toBitVec.setWidth 32 + 1#32).setWidth 64)} ∧
      last.data.dmem = Mem.storeInt s.dmem (slot s.regs.rdi s.regs.rcx) 8
        (target &&& reps).toInt) ⟨s, executable.addrOf 851⟩ := by
  have load : search[851]? = some ⸨dir| movq (%rsi,%rcx,8), %rax ⸩ := rfl
  have intersect : search[852]? = some ⸨dir| andq %rax, (%rdi,%rcx,8) ⸩ := rfl
  have advance : search[853]? = some ⸨dir| incl %ecx ⸩ := rfl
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

private theorem guard (s : MachineData) (i m : Nat) (ix : s.regs.rcx = UInt64.ofNat i)
    (size : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m) (ib : i < 2^32) (mb : m < 2^32) :
    Sweep.At search 848 s fun t => t.pc = executable.addrOf (if i < m then 851 else 855) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  have mark : search[848]? = some (.label (Sweep.labelAt search 848)) := rfl
  have cmp : search[849]? = some ⸨dir| cmpl %edx, %ecx ⸩ := rfl
  have jump : search[850]? = some (.instr (.regular .W64 .W64
    (.jcc .ae (Sweep.labelAt search 855)))) := rfl
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 855)) = some 855 := by decide +kernel
  apply step_at mark
  apply step_at cmp
  sym => kstep 0; tactic =>
    apply Sweep.branch _ jump dest
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    have borrow : ((BitVec.ofNat 32 i - BitVec.ofNat 32 m).unsigned =
        (BitVec.ofNat 32 i).unsigned - (BitVec.ofNat 32 m).unsigned) ↔ m ≤ i := by
      simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ib,
        Nat.mod_eq_of_lt mb]
      omega
    have idx : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 i := by
      rw [ix]
      change BitVec.ofNat 32 (i % 2^64) = _
      rw [Nat.mod_eq_of_lt (by omega)]
    have size32 : BitVec.ofNat 32 s.regs.rdx.toNat = BitVec.ofNat 32 m := size
    simp (config := {zetaDelta := true}) [CondCode.interp]
    rw [idx, size32]
    simp only [borrow]
    by_cases eq : i < m <;> simp [eq, show m ≤ i ↔ ¬ i < m by omega] <;> rfl

private theorem back (s : MachineData) {post : MachineState → Prop}
    (next : Sweep.At search 848 s post) : Sweep.At search 854 s post := by
  have op : search[854]? = some (.instr (.regular .W64 .W64
    (.jmp (.rel (.sub (.label (Sweep.labelAt search 848)) .after_current_instruction))))) := rfl
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 848)) = some 848 := by decide +kernel
  apply step_at op
  letI := search.toExecutable.labels
  have target : Kraken.label! (Sweep.labelAt search 848) = search.toExecutable.addrOf 848 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf dest)
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  rw [Int64.add_comm, Int64.sub_add_cancel, target]
  exact next

def applyMasks (ptr : UInt64) (i : Nat) (mem : DataMem) :
    List (BitVec 64 × BitVec 64) → DataMem
  | [] => mem
  | (value, mask) :: rest =>
      applyMasks ptr (i+1) (Mem.storeInt mem (slot ptr (UInt64.ofNat i)) 8 (value &&& mask).toInt) rest

/-- Every surviving target word is intersected with the corresponding
    representative word. All other bytes retain their pre-loop values. -/
theorem intersect_loop (s : MachineData) (i m : Nat) (words : List (BitVec 64 × BitVec 64))
    (length : i + words.length = m) (mb : m < 2^32) (ix : s.regs.rcx = .ofNat i)
    (size : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (values : ∀ j a b, words[j]? = some (a,b) →
      Mem.loadInt s.dmem (slot s.regs.rdi (.ofNat (i+j))) 8 = some (a.toNat : Int) ∧
      Mem.loadInt s.dmem (slot s.regs.rsi (.ofNat (i+j))) 8 = some (b.toNat : Int))
    (apart : ∀ j < m, ∀ k < m, j < k →
      ByteDisjoint (slot s.regs.rdi (.ofNat k)) 8 (slot s.regs.rdi (.ofNat j)) 8 ∧
      ByteDisjoint (slot s.regs.rsi (.ofNat k)) 8 (slot s.regs.rdi (.ofNat j)) 8) :
    Sweep.At search 848 s fun last => last.pc = executable.addrOf 855 ∧
      last.data.regs.rcx = .ofNat m ∧ last.data.regs.rsp = s.regs.rsp ∧
      last.data.dmem = applyMasks s.regs.rdi i s.dmem words := by
  induction words generalizing i s with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at length
    subst m
    apply eventually_weaken _ _ _ _ _ (guard s i i ix size mb mb)
    rintro last ⟨pc, regs, mem⟩
    exact ⟨by simpa using pc, by rw [regs, ix], by rw [regs], mem⟩
  | cons head rest ih =>
    obtain ⟨value, mask⟩ := head
    simp only [List.length_cons] at length
    have lt : i < m := by omega
    apply eventually_trans _ _ _ _ (guard s i m ix size (by omega) mb)
    rintro ⟨d,pc⟩ ⟨loc,regs,dm⟩
    change pc = _ at loc
    simp only [lt, ite_true] at loc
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
    apply back
    have index : e.regs.rcx = UInt64.ofNat (i+1) := by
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
      exact ⟨pc, ir, by simpa only [re,regs] using sp,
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

private theorem leave (s : MachineData) (ra : Int64)
    (ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    Sweep.At search 855 s fun t => t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp+8 ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.dmem = s.dmem := by
  have label : search[855]? = some (.label (Sweep.labelAt search 855)) := rfl
  have op : search[856]? = some ⸨dir| retq ⸩ := rfl
  apply step_at label
  apply step_at op
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) [MachineData.load, Width.bytes,
      Kraken.Effects.All_require_read_access, ret, Kraken.Effects.All]
    apply Eventually.done
    exact ⟨by simp, rfl, rfl, rfl⟩

private theorem unaffected (base : UInt64) (i : Nat) (mem : DataMem) (xs : List (BitVec 64 × BitVec 64))
    (a : BitVec 64) (w : Nat)
    (apart : ∀ j < xs.length, ByteDisjoint a w (slot base (.ofNat (i+j))) 8) :
    Mem.loadInt (applyMasks base i mem xs) a w = Mem.loadInt mem a w := by
  induction xs generalizing i mem with
  | nil => rfl
  | cons head rest ih =>
    rw [applyMasks, ih, load_store_other]
    · simpa using apart 0 (by simp)
    · intro j hj
      simpa only [show i+1+j = i+(j+1) by omega] using apart (j+1) (by simpa using hj)

theorem shortprune_returns (s : MachineData) (m : Nat) (target reps : VSet n)
    (targetAt : DenseRowAt s.dmem s.regs.rdi m target)
    (repsAt : DenseRowAt s.dmem s.regs.rsi m reps)
    (mb : m < 2^32) (size : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (apart : ∀ j < m, ∀ k < m, j < k →
      ByteDisjoint (slot s.regs.rdi (.ofNat k)) 8 (slot s.regs.rdi (.ofNat j)) 8 ∧
      ByteDisjoint (slot s.regs.rsi (.ofNat k)) 8 (slot s.regs.rdi (.ofNat j)) 8)
    (ra : Int64) (ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (saved : ∀ j < m, ByteDisjoint s.regs.rsp.toBitVec 8 (slot s.regs.rdi (.ofNat j)) 8) :
    Sweep.At search nv_shortprune s fun t => t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧
      t.data.regs.rcx = .ofNat m ∧ t.data.dmem =
        applyMasks s.regs.rdi 0 s.dmem (denseCountWords target.toNat reps.toNat m) := by
  let words := denseCountWords target.toNat reps.toNat m
  have len : words.length = m := denseCountWords_length _ _ _
  have slotValue (ptr : UInt64) (j : Nat) :
      slot ptr (.ofNat j) = (ptr + UInt64.ofNat (8*j)).toBitVec := by
    change ptr.toBitVec + BitVec.ofNat 64 j * 8#64 = ptr.toBitVec + BitVec.ofNat 64 (8*j)
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  have reads : ∀ j a b, words[j]? = some (a,b) →
      Mem.loadInt s.dmem (slot s.regs.rdi (.ofNat j)) 8 = some (a.toNat : Int) ∧
      Mem.loadInt s.dmem (slot s.regs.rsi (.ofNat j)) 8 = some (b.toNat : Int) := by
    intro j a b h
    have hj : j < m := by
      apply Nat.lt_of_not_ge
      intro le
      rw [List.getElem?_eq_none (len ▸ le)] at h
      contradiction
    change (denseCountWords _ _ m)[j]? = _ at h
    rw [denseCountWords_index _ _ _ _ hj] at h
    cases h
    rw [slotValue, slotValue]
    exact ⟨targetAt j hj, repsAt j hj⟩
  have label : search[846]? = some (.label (Sweep.labelAt search 846)) := rfl
  have init : search[847]? = some ⸨dir| xorl %ecx, %ecx ⸩ := rfl
  apply step_at label
  apply step_at init
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    generalize hs : (MachineData.mk _ _ _ _ _) = entered
    have run := intersect_loop entered 0 m words (by simpa using len) mb
      (by subst entered; rfl) (by subst entered; exact size)
      (by subst entered; simpa using reads) (by subst entered; exact apart)
    subst entered
    apply eventually_trans _ _ _ _ run
    rintro ⟨d, pc⟩ ⟨h, index, sp, mem⟩
    change pc = _ at h
    subst pc
    change d.regs.rsp = s.regs.rsp at sp
    change d.dmem = applyMasks s.regs.rdi 0 s.dmem words at mem
    apply eventually_weaken _ _ _ _ _ (leave d ra (by
      rw [mem,sp,unaffected]
      · exact ret
      · simpa only [len,Nat.zero_add] using saved))
    rintro t ⟨pc,sp',rcx,dm⟩
    exact ⟨pc, by rw [sp',sp], rcx.trans index, dm.trans mem⟩

private theorem written (base : UInt64) (i : Nat) (mem : DataMem) (xs : List (BitVec 64 × BitVec 64))
    (apart : ∀ j < xs.length, ∀ k < xs.length, j < k →
      ByteDisjoint (slot base (.ofNat (i+j))) 8 (slot base (.ofNat (i+k))) 8)
    (j : Nat) (a b : BitVec 64) (selected : xs[j]? = some (a,b)) :
    Mem.loadInt (applyMasks base i mem xs) (slot base (.ofNat (i+j))) 8 =
      some ((a &&& b).toNat : Int) := by
  induction xs generalizing mem i j with
  | nil => simp at selected
  | cons head rest ih =>
    obtain ⟨x,y⟩ := head
    cases j with
    | zero =>
      cases selected
      simp only [Nat.add_zero,applyMasks]
      rw [unaffected]
      · let v := a &&& b
        change Mem.loadInt (Mem.storeInt _ _ 8 v.toInt) _ 8 = some (v.toNat : Int)
        have repr : Int.toBytes 8 v.toInt = Int.toBytes 8 v.toNat := by
          rw [← Int.toBytes_emod]
          congr 1
          have fit : (v.toNat : Int) < 2^64 := by exact_mod_cast v.isLt
          simp [BitVec.toInt_eq_msb_cond, Int.take]
          split <;> omega
        unfold Mem.storeInt
        rw [repr]
        exact load_store_same _ _ _ _ (by decide) (by omega) (by exact_mod_cast v.isLt)
      · intro k hk
        simpa only [Nat.add_zero, show i+1+k = i+(k+1) by omega] using
          apart 0 (by simp) (k+1) (by simpa using hk) (by omega)
    | succ j =>
      simp only [applyMasks, show i+(j+1) = (i+1)+j by omega]
      apply ih _ _ _ _ selected
      intro u hu v hv lt
      simpa only [show i+1+u = i+(u+1) by omega, show i+1+v = i+(v+1) by omega] using
        apart (u+1) (by simpa using hu) (v+1) (by simpa using hv) (by omega)

/-- At the native return, the target array represents exactly HexGraphIso's
    shortprune result and loads outside the array are preserved. -/
theorem shortprune_correct (s : MachineData) (m : Nat) (target reps : VSet n)
    (st : SearchState n κ) (recent : ∃ fixed, st.autos.back? = some (fixed,reps))
    (targetAt : DenseRowAt s.dmem s.regs.rdi m target) (repsAt : DenseRowAt s.dmem s.regs.rsi m reps)
    (mb : m < 2^32) (size : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (apart : ∀ j < m, ∀ k < m, j < k →
      ByteDisjoint (slot s.regs.rdi (.ofNat k)) 8 (slot s.regs.rdi (.ofNat j)) 8 ∧
      ByteDisjoint (slot s.regs.rsi (.ofNat k)) 8 (slot s.regs.rdi (.ofNat j)) 8)
    (ra : Int64) (ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (saved : ∀ j < m, ByteDisjoint s.regs.rsp.toBitVec 8 (slot s.regs.rdi (.ofNat j)) 8) :
    Sweep.At search nv_shortprune s fun t => t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp+8 ∧
      DenseRowAt t.data.dmem s.regs.rdi m (shortprune target st) ∧
      ∀ a w, (∀ j < m, ByteDisjoint a w (slot s.regs.rdi (.ofNat j)) 8) →
        Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w := by
  apply eventually_weaken _ _ _ _ _ (shortprune_returns s m target reps targetAt repsAt mb size apart ra ret saved)
  rintro t ⟨pc,sp,_,dm⟩
  obtain ⟨fixed,last⟩ := recent
  refine ⟨pc,sp,?_,?_⟩
  · intro j hj
    rw [shortprune, last, word_inter, dm]
    have value := written s.regs.rdi 0 s.dmem (denseCountWords target.toNat reps.toNat m)
      (by
        intro u hu v hv lt
        simp only [denseCountWords_length] at hu hv
        have h := (apart u hu v hv lt).1
        exact fun a ha b hb same => h b hb a ha (by simpa only [Nat.zero_add] using same.symm)) j _ _ (denseCountWords_index _ _ _ _ hj)
    have pos : slot s.regs.rdi (.ofNat j) = (s.regs.rdi + UInt64.ofNat (8*j)).toBitVec := by
      change _ + BitVec.ofNat 64 j * 8#64 = _ + BitVec.ofNat 64 (8*j)
      rw [Nat.mul_comm, BitVec.ofNat_mul]
    simpa only [Nat.zero_add,pos] using value
  · intro a w h
    rw [dm, unaffected]
    simpa only [denseCountWords_length, Nat.zero_add] using h

end NautyVerified.Standalone.Prune
