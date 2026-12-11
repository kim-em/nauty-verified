import CanonicalScan

namespace NautyVerified.Standalone.CanonCompare
open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000

private theorem next_row (s : MachineData) (i : Nat) (ib : i+1 < 2^32) (idx : s.regs.r8 = .ofNat i) :
    Sweep.At search 428 s fun t => t.pc = executable.addrOf 386 ∧
      t.data.regs = {s.regs with r8 := .ofNat (i+1)} ∧ t.data.dmem = s.dmem := by
  have inc : search[428]? = some ⸨dir| incl %r8d ⸩ := rfl
  have jmp : search[429]? = some (.instr (.regular .W64 .W64
    (.jmp (.rel (.sub (.label (Sweep.labelAt search 386)) .after_current_instruction))))) := rfl
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 386)) = some 386 := by decide +kernel
  apply step_at inc
  apply step_at jmp
  letI := search.toExecutable.labels
  have target : Kraken.label! (Sweep.labelAt search 386) = search.toExecutable.addrOf 386 :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf dest)
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  rw [Int64.add_comm, Int64.sub_add_cancel, target]
  apply Eventually.done
  refine ⟨rfl,?_,rfl⟩
  simp [MachineData.setReg,Reg64s.set, Reg64s.get, Reg.base, Reg.offset, Reg64s.get64, Reg64s.set64,
    BitVec.take, BitVec.drop, idx,Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  apply UInt64.toBitVec_inj.mp
  change ((BitVec.ofNat 64 i).extractLsb' 0 32 + 1#32).setWidth 64 = (UInt64.ofNat i+1).toBitVec
  have v : (BitVec.ofNat 64 i).extractLsb' 0 32 = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',Nat.mod_eq_of_lt (show i<2^64 by omega)]
  rw [v,show BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i+1) by rw [BitVec.ofNat_add],
    BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) ib,BitVec.ofNat_add]
  rfl

structure RowRegs where
  row : UInt64
  context : UInt64
  labels : UInt64
  output : UInt64
  stack : UInt64
  mode : UInt64
  state : UInt64
  node : UInt64

def rowRegs (s : MachineData) : RowRegs :=
  ⟨s.regs.r8,s.regs.r12,s.regs.r15,s.regs.rdi,s.regs.rsp,s.regs.rbp,s.regs.r14,s.regs.r13⟩

private theorem imageRow_next (base : UInt64) (m i : Nat) (hp : 0 < m) :
    wordAddr (imageRow base m i) (m-1)+8 = imageRow base m (i+1) := by
  rw [←wordAddr_next,show m-1+1=m by omega]
  simp only [imageRow,wordAddr,UInt64.add_assoc,←UInt64.ofNat_add,←Nat.mul_add,Nat.mul_add,Nat.mul_one]

theorem equal_row (s : MachineData) (ctx : Ctx n) (lab : Array Nat) (canonical : Array (VSet n))
    (m i : Nat) (graph canon : UInt64) (nb : n < 2^31) (mb : m < 2^31)
    (width : n ≤ 64*m) (last : 64*(m-1)<n) (hi : i<n)
    (perm : Labels n lab) (idx : s.regs.r8 = .ofNat i) (out : s.regs.rdi = imageRow canon m i)
    (mode : s.regs.rbp = 0) (eq : orderedRow ctx lab i = canonical[i]!)
    (image : GraphImage s.dmem s.regs.r12 s.regs.r15 graph canon ctx lab canonical m) :
    Sweep.At search 386 s fun t => t.pc = executable.addrOf 386 ∧
      rowRegs t.data = {rowRegs s with row := .ofNat (i+1), output := imageRow canon m (i+1)} ∧ t.data.dmem = s.dmem := by
  apply eventually_trans _ _ _ _ (prepare_row s ctx lab canonical m i graph canon nb mb hi perm idx image)
  rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  subst pc
  change d.regs = _ at rg
  change d.dmem = _ at dm
  have z : wordAddr (imageRow canon m i) 0 = imageRow canon m i := by simp [wordAddr]
  have img : GraphImage d.dmem d.regs.r12 d.regs.r15 graph canon ctx lab canonical m := by simpa only [rg,dm] using image
  have mem := row_reads d ctx lab canonical m i graph canon nb width hi perm (by simp [rg]) img
  have hp : 0 < m := by omega
  apply eventually_trans _ _ _ _ (row_prefix d ctx lab (imageRow canon m i) i 0 (m-1) m nb mb
    (by omega) (by omega) (by simp [rg]) (by simp [rg]) (by simpa [rg,z] using out)
    perm (by simpa only [region,rg] using mode) mem img.width (by
      intro k lo bound
      simpa only [eq] using img.canonicalWord i hi k (by omega)))
  rintro ⟨e,pc⟩ ⟨loc,re,col,de⟩
  change pc = _ at loc
  subst pc
  change region e = _ at re
  simp only [Nat.zero_add] at re col
  change e.dmem = _ at de
  have r12 := congrArg Region.context re
  have r15 := congrArg Region.labels re
  have rsi := congrArg Region.rowPtr re
  have r8 := congrArg Region.rowIndex re
  have dout := congrArg Region.output re
  have ge : GraphImage e.dmem e.regs.r12 e.regs.r15 graph canon ctx lab canonical m := by
    change e.regs.r12 = d.regs.r12 at r12
    change e.regs.r15 = d.regs.r15 at r15
    simpa only [de,r12,r15] using img
  have outE : e.regs.rdi = wordAddr (imageRow canon m i) (m-1) := dout
  apply eventually_trans _ _ _ _ (equal_word e ctx lab i (m-1) m nb last (by omega) mb col (congrArg Region.wordIndex re)
    perm ((congrArg Region.mode re).trans (by simpa only [region,rg] using mode))
    (row_reads e ctx lab canonical m i graph canon nb width hi perm (rsi.trans (by simp [region,rg])) ge)
    ge.width (by simpa only [outE,eq] using ge.canonicalWord i hi (m-1) (by omega)))
  rintro ⟨f,pc⟩ ⟨loc,rf,cf,df⟩
  change pc = _ at loc
  simp only [show ¬ m-1+1<m by omega,ite_false] at loc
  subst pc
  change region f = _ at rf
  change f.dmem = _ at df
  apply eventually_weaken _ _ _ _ _ (next_row f i (by omega)
    ((congrArg Region.rowIndex rf).trans (r8.trans (by simpa only [region,rg] using idx))))
  rintro t ⟨loc,lastRegs,lastMem⟩
  refine ⟨loc,?_,lastMem.trans (df.trans (de.trans dm))⟩
  have pos := imageRow_next canon m i hp
  simp only [rowRegs,lastRegs]
  simp [region,rg] at re rf
  grind

theorem equal_rows (s : MachineData) (ctx : Ctx n) (lab : Array Nat) (canonical : Array (VSet n))
    (m i count : Nat) (graph canon : UInt64) (nb : n < 2^31) (mb : m < 2^31)
    (width : n ≤ 64*m) (last : 64*(m-1)<n) (hi : i+count ≤ n)
    (perm : Labels n lab) (idx : s.regs.r8 = .ofNat i) (out : s.regs.rdi = imageRow canon m i)
    (mode : s.regs.rbp = 0) (eq : ∀ k, i ≤ k → k < i+count → orderedRow ctx lab k = canonical[k]!)
    (image : GraphImage s.dmem s.regs.r12 s.regs.r15 graph canon ctx lab canonical m) :
    Sweep.At search 386 s fun t => t.pc = executable.addrOf 386 ∧
      rowRegs t.data = {rowRegs s with row := .ofNat (i+count), output := imageRow canon m (i+count)} ∧
      t.data.dmem = s.dmem := by
  induction count generalizing s i with
  | zero =>
    apply Eventually.done
    simp [rowRegs,idx,out]; rfl
  | succ k ih =>
    apply eventually_trans _ _ _ _ (equal_row s ctx lab canonical m i graph canon nb mb width last
      (by omega) perm idx out mode (eq i (by omega) (by omega)) image)
    rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
    change pc = _ at loc
    subst pc
    change rowRegs d = _ at rg
    change d.dmem = _ at dm
    have r12 : d.regs.r12 = s.regs.r12 := congrArg RowRegs.context rg
    have r15 : d.regs.r15 = s.regs.r15 := congrArg RowRegs.labels rg
    apply eventually_weaken _ _ _ _ _ (ih d (i+1) (by omega) (congrArg RowRegs.row rg)
      (congrArg RowRegs.output rg) ((congrArg RowRegs.mode rg).trans mode)
      (fun j lo hi => eq _ (by omega) (by omega)) (by simpa only [dm,r12,r15] using image))
    rintro t ⟨loc,rg',dm'⟩
    exact ⟨loc,by simpa only [rg,show i+1+k=i+(k+1) by omega] using rg',dm'.trans dm⟩

/-- The actual comparison from row zero through the first distinguishing
row, including every word of its equal prefix. -/
theorem compare_from_row_zero (s : MachineData) (ctx : Ctx n) (st : Search n) (level i j m : Nat)
    (graph canon : UInt64) (offPath : st.eqlevFirst ≠ level) (tie : st.compCanon = 0) (depth : st.canonlevel ≤ level)
    (nb : n < 2^31) (mb : m < 2^31) (start : 64*j < n) (rowBound : i < n) (wordBound : j < m)
    (width : n ≤ 64*m) (last : 64*(m-1)<n)
    (rows : ∀ k < i, orderedRow ctx st.lab k = (updated ctx st)[k]!)
    (words : ∀ k < j, denseRowWord (orderedRow ctx st.lab i).toNat k = denseRowWord (updated ctx st)[i]!.toNat k)
    (diff : denseRowWord (orderedRow ctx st.lab i).toNat j ≠ denseRowWord (updated ctx st)[i]!.toNat j)
    (perm : Labels n st.lab) (idx : s.regs.r8 = 0) (out : s.regs.rdi = canon)
    (mode : s.regs.rbp = 0) (image : GraphImage s.dmem s.regs.r12 s.regs.r15 graph canon ctx st.lab (updated ctx st) m)
    (v15 bp bx : UInt64) (frame : Frame s v15 bp bx (executable.addrOf 211))
    (slot : ∃ u, Mem.loadInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 = some u) :
    let less := (denseRowWord (orderedRow ctx st.lab i).toNat j).toNat < (denseRowWord (updated ctx st)[i]!.toNat j).toNat
    let sign : Int := if less then -1 else 1
    let leaf := if less then Generic.Leaf.bad else Generic.Leaf.better i
    Sweep.At search 386 s fun t => t.pc = executable.addrOf (if less then 249 else 245) ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 sign ∧
      classify ctx level n st = (leaf, {st with canong := updated ctx st, samerows := n, compCanon := sign}) := by
  apply eventually_trans _ _ _ _ (equal_rows s ctx st.lab (updated ctx st) m 0 i graph canon nb mb width last
      (by omega) perm idx (by simpa [imageRow,wordAddr] using out) mode (fun k _ hi => rows k (by omega)) image)
  rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  subst pc
  change rowRegs d = _ at rg
  simp only [Nat.zero_add] at rg
  change d.dmem = _ at dm
  have r12 : d.regs.r12 = s.regs.r12 := congrArg RowRegs.context rg
  have r15 : d.regs.r15 = s.regs.r15 := congrArg RowRegs.labels rg
  have md : d.regs.rbp = 0 := (congrArg RowRegs.mode rg).trans mode
  have img : GraphImage d.dmem d.regs.r12 d.regs.r15 graph canon ctx st.lab (updated ctx st) m := by simpa only [dm,r12,r15] using image
  apply eventually_trans _ _ _ _ (prepare_row d ctx st.lab _ m i graph canon nb mb rowBound perm (congrArg RowRegs.row rg) img)
  rintro ⟨e,pc⟩ ⟨loc,regs,de⟩
  change pc = _ at loc
  subst pc
  change e.regs = _ at regs
  change e.dmem = _ at de
  have mem : GraphImage e.dmem e.regs.r12 e.regs.r15 graph canon ctx st.lab (updated ctx st) m := by simpa only [de,regs] using img
  have μ := row_reads e ctx st.lab _ m i graph canon nb width rowBound perm (by simp [regs]) mem
  have dptr : d.regs.rdi = imageRow canon m i := congrArg RowRegs.output rg
  apply eventually_trans _ _ _ _ (row_prefix e ctx st.lab (imageRow canon m i) i 0 j m nb mb (by omega)
    (by omega) (by simp [regs]) (by simp [regs]) (by simp [regs,dptr,wordAddr]) perm (by simpa only [regs] using md) μ mem.width
    (by intro k _ h; rw [words k (by omega)]; exact mem.canonicalWord i rowBound k (by omega)))
  rintro ⟨f,pc⟩ ⟨loc,rf,col,df⟩
  change pc = _ at loc
  subst pc
  change region f = _ at rf
  simp only [Nat.zero_add] at rf col
  change f.dmem = _ at df
  have ptr : f.regs.rdi = wordAddr (imageRow canon m i) j := congrArg Region.output rf
  have r12f : f.regs.r12 = e.regs.r12 := congrArg Region.context rf
  have r15f : f.regs.r15 = e.regs.r15 := congrArg Region.labels rf
  have rsi : f.regs.rsi = e.regs.rsi := congrArg Region.rowPtr rf
  have sp : f.regs.rsp = s.regs.rsp := (congrArg Region.stack rf).trans (by simpa [rowRegs,region,regs] using congrArg RowRegs.stack rg)
  have state : f.regs.r14 = s.regs.r14 := (congrArg Region.searchState rf).trans (by simpa [rowRegs,region,regs] using congrArg RowRegs.state rg)
  have same := df.trans (de.trans dm)
  have imageF : GraphImage f.dmem f.regs.r12 f.regs.r15 graph canon ctx st.lab (updated ctx st) m := by simpa only [df,r12f,r15f] using mem
  apply eventually_weaken _ _ _ _ _ (candidate_classification f ctx st level i j m offPath tie depth nb start rowBound wordBound width
    (fun k h => VSet.rowCmp_eq_iff.mpr (rows k h)) words diff col perm ((congrArg Region.mode rf).trans (by simpa [region,regs] using md))
    (row_reads f ctx st.lab _ m i graph canon nb width rowBound perm (by rw [rsi,regs]) imageF)
    (by simpa only [ptr] using imageF.canonicalWord i rowBound j wordBound) v15 bp bx (by
      obtain ⟨a,b,c,h⟩ := frame
      exact ⟨by simpa only [same,sp] using a,by simpa only [same,sp] using b,
        by simpa only [same,sp] using c,by simpa only [same,sp] using h⟩)
    (by simpa only [same,state] using slot))
  intro t h
  simpa only [same,state] using h

end NautyVerified.Standalone.CanonCompare
