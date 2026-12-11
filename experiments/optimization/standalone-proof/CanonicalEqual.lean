import CanonicalCall
namespace NautyVerified.Standalone.CanonCompare
open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty NautyVerified.Spec
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000

theorem equal_return (s : MachineData) (v15 bp bx : UInt64) (f : Frame s v15 bp bx returnAddress) :
    Sweep.At search 430 s fun t => t.pc = returnAddress ∧ t.data.regs =
      {s.regs with rsp := s.regs.rsp+8+8+8+8,r15 := v15,rbp := bp,rbx := bx, rax := 0} ∧ t.data.dmem = s.dmem := by
  have label : search[430]? = some (.label (Sweep.labelAt search 430)) := rfl
  have zero : search[431]? = some ⸨dir| xorl %eax, %eax ⸩ := rfl
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 438)) = some 438 := by decide +kernel
  apply step_at label
  apply step_at zero
  sym => kstep 0; tactic =>
    apply jump _ 432 438 rfl dest
    apply eventually_weaken _ _ _ _ _ (restore _ v15 bp bx returnAddress (by
      obtain ⟨a,b,c,h⟩ := f
      exact ⟨a,b,c,h⟩))
    rintro t ⟨pc,regs,mem⟩
    exact ⟨pc,by simpa (config := {zetaDelta := true}) using regs,mem⟩

theorem save_zero (s : MachineData) (zero : s.regs.rax = 0)
    (slot : ∃ u, Mem.loadInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 = some u) :
    Sweep.At search 211 s fun t => t.pc = executable.addrOf 217 ∧
      t.data.regs = s.regs ∧ t.data.dmem = Mem.storeInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 0 := by
  have l1 : search[211]? = some (.label (Sweep.labelAt search 211)) := rfl
  have st : search[212]? = some ⸨dir| movl %eax, 124(%r14) ⸩ := rfl
  have l2 : search[213]? = some (.label (Sweep.labelAt search 213)) := rfl
  have tst : search[214]? = some ⸨dir| testl %eax, %eax ⸩ := rfl
  have jl : search[215]? = some (.instr (.regular .W64 .W64 (.jcc .l (Sweep.labelAt search 249)))) := rfl
  have jg : search[216]? = some (.instr (.regular .W64 .W64 (.jcc .g (Sweep.labelAt search 245)))) := rfl
  have dl : search.findIdx? (·.isLabel (Sweep.labelAt search 249)) = some 249 := by decide +kernel
  have dg : search.findIdx? (·.isLabel (Sweep.labelAt search 245)) = some 245 := by decide +kernel
  obtain ⟨u,h⟩ := slot
  apply step_at l1
  apply step_at st
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [address_size,Width.bits,Width.bytes,BitVec.setWidth_eq,
      BitVec.ofInt_toInt,BitVec.ofNat_uInt64ToNat,Int64.reduceToInt,BitVec.ofInt_ofNat,BitVec.add_zero,
      MachineData.store,Kraken.Effects.All_require_write_access,h,Kraken.Effects.All]
    apply step_at l2
    apply step_at tst
    sym => kstep 0; tactic =>
      apply Sweep.branch _ jl dl
      simp (config := {zetaDelta := true}) [CondCode.interp,zero]
      apply Sweep.branch _ jg dg
      exact Eventually.done _ ⟨rfl,rfl,rfl⟩

theorem testcanlab_equal (ctx : Ctx n) (st : Search n)
    (rows : ∀ k < n, orderedRow ctx st.lab k = (updated ctx st)[k]!) :
    testcanlab ctx (updated ctx st) st.lab = (0,n) := by
  rw [testcanlab_eq]
  have go (l : List Nat) (bounded : ∀ i ∈ l, i < n) : tclGo ctx (updated ctx st) st.lab l = (0,n) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [tclGo]
      have h := VSet.rowCmp_eq_iff.mpr (rows i (bounded i (by simp)))
      change (ctx.g[st.lab[i]!]!.permset (invPerm st.lab)).rowCmp (updated ctx st)[i]! = .eq at h
      rw [h]
      exact ih fun _ hi => bounded _ (by simp [hi])
  exact go _ fun _ hi => List.mem_range.mp hi

theorem equal_comparison (s : MachineData) (ctx : Ctx n) (st : Search n) (level m : Nat)
    (graph canon : UInt64) (offPath : st.eqlevFirst ≠ level) (tie : st.compCanon = 0) (depth : st.canonlevel ≤ level)
    (nb : n < 2^31) (mb : m < 2^31) (width : n ≤ 64*m) (last : 64*(m-1)<n)
    (rows : ∀ k < n, orderedRow ctx st.lab k = (updated ctx st)[k]!) (perm : Labels n st.lab)
    (idx : s.regs.r8 = 0) (out : s.regs.rdi = canon) (mode : s.regs.rbp = 0)
    (image : GraphImage s.dmem s.regs.r12 s.regs.r15 graph canon ctx st.lab (updated ctx st) m)
    (v15 bp bx : UInt64) (frame : Frame s v15 bp bx returnAddress)
    (slot : ∃ u, Mem.loadInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 = some u) :
    Sweep.At search 386 s fun t => t.pc = executable.addrOf 217 ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 0 ∧
      classify ctx level n st = (.autoCanon,scatter st.canonlab {st with canong := updated ctx st,samerows := n,compCanon := 0}) := by
  apply eventually_trans _ _ _ _ (equal_rows s ctx st.lab _ m 0 n graph canon nb mb width last
    (by omega) perm idx (by simpa [imageRow,wordAddr] using out) mode (fun k _ hk => rows k (by omega)) image)
  rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  subst pc
  change rowRegs d = _ at rg
  simp only [Nat.zero_add] at rg
  change d.dmem = _ at dm
  have r12 : d.regs.r12 = s.regs.r12 := congrArg RowRegs.context rg
  have sp : d.regs.rsp = s.regs.rsp := congrArg RowRegs.stack rg
  have state : d.regs.r14 = s.regs.r14 := congrArg RowRegs.state rg
  apply eventually_trans _ _ _ _ (row_guard d n n nb nb (congrArg RowRegs.row rg)
    (by simpa only [dm,r12] using image.size))
  rintro ⟨e,pc⟩ ⟨loc,re,de⟩
  change pc = _ at loc
  simp only [Nat.lt_irrefl,ite_false] at loc
  subst pc
  change e.regs = _ at re
  change e.dmem = _ at de
  apply eventually_trans _ _ _ _ (equal_return e v15 bp bx (by
    obtain ⟨a,b,c,h⟩ := frame
    exact ⟨by simpa only [re,de,dm,sp] using a,by simpa only [re,de,dm,sp] using b,
      by simpa only [re,de,dm,sp] using c,by simpa only [re,de,dm,sp] using h⟩))
  rintro ⟨f,pc⟩ ⟨loc,rf,df⟩
  change pc = _ at loc
  subst pc
  change f.regs = _ at rf
  change f.dmem = _ at df
  apply eventually_weaken _ _ _ _ _ (save_zero f (by simp [rf]) (by simpa only [rf,re,state,df,de,dm] using slot))
  rintro t ⟨pc,ret,mem⟩
  have test := testcanlab_equal ctx st rows
  simp only [updated] at test
  exact ⟨pc,by simpa only [rf,re,state,df,de,dm] using mem,
    by simp [classify,offPath,tie,show ¬level<st.canonlevel by omega,updated,test]⟩

theorem classify_equal_call (s : MachineData) (ctx : Ctx n) (st : Search n) (level m : Nat)
    (graph labels canon : UInt64) (offPath : st.eqlevFirst ≠ level) (tie : st.compCanon = 0) (depth : st.canonlevel ≤ level)
    (nb : n < 2^31) (mb : m < 2^31) 
    (width : n ≤ 64*m) (last : 64*(m-1)<n)
    (rows : ∀ k < n, orderedRow ctx st.lab k = (updated ctx st)[k]!)
    (perm : Labels n st.lab) (mode : s.regs.rdi = 0)
    (room : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some v)
    (input : CallInput (called s) ctx st graph labels canon m) :
    Sweep.At search 210 s fun t => t.pc = executable.addrOf 217 ∧
      t.data.dmem = Mem.storeInt (canonSaved (called s)).dmem (s.regs.r14.toBitVec + 124#64) 4 0 ∧
      classify ctx level n st = (.autoCanon,scatter st.canonlab {st with canong := updated ctx st, samerows := n, compCanon := 0}) := by
  have call : search[210]? = some (.instr (.regular .W64 .W64
    (.call (.rel (.sub (.label (Sweep.labelAt search 378)) .after_current_instruction))))) := rfl
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 378)) = some 378 := by decide +kernel
  apply eventually_trans _ _ _ _ (Sweep.direct_call s call dest room)
  rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  subst pc
  change d.regs = (called s).regs at rg
  change d.dmem = (called s).dmem at dm
  obtain ⟨saveRoom,labelSlot,canonSlot,img,frame,state⟩ := congr_input (called s) d ctx st graph labels canon m rg dm input
  apply eventually_trans _ _ _ _ (enter_comparison d labels canon (by simpa [rg,called] using mode)
    saveRoom labelSlot canonSlot)
  rintro ⟨e,pc⟩ ⟨loc,re,de⟩
  change pc = _ at loc
  subst pc
  change e.regs = _ at re
  change e.dmem = _ at de
  apply eventually_weaken _ _ _ _ _ (equal_comparison e ctx st level m graph canon offPath tie depth nb mb
    width last rows perm (by simp [re,comparison]) (by simp [re,comparison])
    (by simp [re,comparison]) (by simpa only [de,re,comparison,canonSaved,pushed] using img)
    d.regs.r15 d.regs.rbp d.regs.rbx (by
      obtain ⟨a,b,c,h⟩ := frame
      constructor
      all_goals first | simpa only [de,re,comparison] using a | simpa only [de,re,comparison] using b
                      | simpa only [de,re,comparison] using c | simpa only [de,re,comparison,returnAddress] using h)
    (by simpa only [de,re,comparison,canonSaved,pushed] using state))
  intro t h
  simpa only [de,re,comparison,canonSaved,pushed,rg,dm,called] using h

private theorem differing_word (a b : VSet n) (m : Nat) (width : n ≤ 64*m) (diff : a ≠ b) :
    ∃ j, 64*j < n ∧ j < m ∧ denseRowWord a.toNat j ≠ denseRowWord b.toNat j ∧
      ∀ k < j, denseRowWord a.toNat k = denseRowWord b.toNat k := by
  classical
  have h : ∃ x, a.mem x ≠ b.mem x := by
    apply Classical.byContradiction; intro h
    apply diff (VSet.ext fun v => Classical.byContradiction fun e => h ⟨v,e⟩)
  obtain ⟨x,xne⟩ := h
  have xb : x < n := by
    apply Classical.byContradiction; intro h
    apply xne
    rw [VSet.mem_of_ge (s := a) (by omega),VSet.mem_of_ge (s := b) (by omega)]
  have wne : denseRowWord a.toNat (x/64) ≠ denseRowWord b.toNat (x/64) := by
    intro eq
    apply xne
    rw [←denseRowWord_mem a x,←denseRowWord_mem b x,eq]
  obtain ⟨j,⟨bound,hj⟩,prev⟩ := exists_least (P := fun w => w ≤ x/64 ∧ denseRowWord a.toNat w ≠ denseRowWord b.toNat w)
    (x/64) ⟨Nat.le_refl _,wne⟩
  exact ⟨j,by omega,by omega,hj,fun k hk => Classical.byContradiction fun z => prev k hk ⟨by omega,z⟩⟩

def classificationPC (leaf : Generic.Leaf) : Nat :=
  match leaf with
  | .autoCanon => 217
  | .better _ => 245
  | .bad => 249
  | _ => 0

/-- For arbitrary graph contents and arbitrary valid candidate labels on a
tied off-first path, the complete linked comparison call returns precisely
HexGraphIso's canonical decision and writes its signed compCanon value.
Both identical canonical forms and all possible locations of the first
difference are included. -/
theorem canonical_classification (s : MachineData) (ctx : Ctx n) (st : Search n) (level m : Nat)
    (graph labels canon : UInt64) (offPath : st.eqlevFirst ≠ level) (tie : st.compCanon = 0) (depth : st.canonlevel ≤ level)
    (nb : n < 2^31) (mb : m < 2^31) (width : n ≤ 64*m) (last : 64*(m-1)<n)
    (perm : Labels n st.lab) (mode : s.regs.rdi = 0)
    (room : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some v)
    (input : CallInput (called s) ctx st graph labels canon m) :
    let result := classify ctx level n st
    Sweep.At search 210 s fun t => t.pc = executable.addrOf (classificationPC result.1) ∧
      t.data.dmem = Mem.storeInt (canonSaved (called s)).dmem (s.regs.r14.toBitVec + 124#64) 4 result.2.compCanon := by
  classical
  by_cases diff : ∃ i, i<n ∧ orderedRow ctx st.lab i ≠ (updated ctx st)[i]!
  · obtain ⟨k,hk⟩ := diff
    obtain ⟨i,⟨ib,di⟩,earlier⟩ := exists_least (P := fun v => v<n ∧ orderedRow ctx st.lab v ≠ (updated ctx st)[v]!) k hk
    obtain ⟨j,start,jb,dj,pre⟩ := differing_word _ _ m width di
    apply eventually_weaken _ _ _ _ _ (classify_compare_call s ctx st level i j m graph labels canon offPath tie depth
      nb mb start ib jb width last (fun x hx => Classical.byContradiction fun ne => earlier x hx ⟨by omega,ne⟩)
      pre dj perm mode room input)
    rintro t ⟨target,mem,result⟩
    rw [result]
    refine ⟨?_,mem⟩
    split at target <;> rename_i h <;> simpa [classificationPC,h] using target
  · have ident : ∀ i < n, orderedRow ctx st.lab i = (updated ctx st)[i]! := fun i ib =>
      Classical.byContradiction fun e => diff ⟨i,ib,e⟩
    apply eventually_weaken _ _ _ _ _ (classify_equal_call s ctx st level m graph labels canon offPath tie depth
      nb mb width last ident perm mode room input)
    rintro t ⟨target,mem,result⟩
    rw [result]
    refine ⟨target,?_⟩
    have unchanged (x : Search n) : (scatter st.canonlab x).compCanon = x.compCanon := by
      unfold scatter
      rfl
    rw [unchanged]
    exact mem
end NautyVerified.Standalone.CanonCompare
