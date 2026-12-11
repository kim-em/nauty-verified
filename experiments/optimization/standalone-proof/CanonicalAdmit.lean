import LeafMax
namespace NautyVerified.Standalone.LeafScatter
open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty NautyVerified.Spec CanonCompare
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000

def atScatter (s : MachineData) (level peak : Nat) (ref : UInt64) : MachineData :=
  {s with regs := {s.regs with rax := .ofNat level,rdi := ref},dmem := maxMemory (maxCalled s 218) level peak}

def scatterArgs (s : MachineData) (lab work : UInt64) : MachineData :=
  {s with regs := {s.regs with rsi := lab,rdx := work,rcx := 0}}

structure ScatterCallInput (s : MachineData) (st : Search n) (lab work : UInt64) : Prop where
  labelSlot : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 8#64) 8 = some (lab.toNat : Int)
  workSlot : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 40#64) 8 = some (work.toNat : Int)
  phys : State (scatterArgs s lab work) st.canonlab st.lab st.workperm n
  apart : Apart (scatterArgs s lab work) n
  slot : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some ((executable.addrOf 220).toBitVec.toNat : Int)
  stack : OutsideLabels work.toBitVec n s.regs.rsp.toBitVec 8

private theorem call_input_congr (s d : MachineData) (st : Search n) (lab work : UInt64)
    (rg : d.regs = s.regs) (dm : d.dmem = s.dmem) (input : ScatterCallInput s st lab work) :
    ScatterCallInput d st lab work := by
  obtain ⟨ls,ws,ph,ap,ret,stack⟩ := input
  constructor
  · simpa only [rg,dm] using ls
  · simpa only [rg,dm] using ws
  · obtain ⟨a,b,c,e⟩ := ph
    exact ⟨by simpa only [scatterArgs,rg,dm] using a,by simpa only [scatterArgs,rg,dm] using b,
      by simpa only [scatterArgs,rg,dm] using c,by simpa only [scatterArgs,rg,dm] using e⟩
  · obtain ⟨a,b,c,e⟩ := ap
    exact ⟨by simpa only [scatterArgs,rg] using a,by simpa only [scatterArgs,rg] using b,
      by simpa only [scatterArgs,rg] using c,by simpa only [scatterArgs,rg] using e⟩
  · simpa only [rg,dm] using ret
  · simpa only [rg] using stack

/-- The accepted canonical automorphism updates the search depth through
the native helper and materializes the exact reference workperm in the
caller-provided array before orbit admission starts. -/
theorem accepted_canonical (s : MachineData) (st : Search n) (level : Nat) (ref lab work : UInt64)
    (nb : n < 2^31) (lb : level < 2^31) (pb : st.maxlevel < 2^31)
    (rr : Labels n st.canonlab) (ll : Labels n st.lab) (ww : st.workperm.size = n)
    (mapped : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec-8#64) 8 = some v)
    (levelSlot : Mem.loadInt (maxCalled s 218).dmem (s.regs.r13.toBitVec+8#64) 4 = some (level : Int))
    (maxSlot : Mem.loadInt (maxCalled s 218).dmem (s.regs.r14.toBitVec+144#64) 4 = some (st.maxlevel : Int))
    (safe : Mem.loadInt (maxMemory (maxCalled s 218) level st.maxlevel) (s.regs.rsp.toBitVec-8#64) 8 =
      some ((executable.addrOf 218).toBitVec.toNat : Int))
    (refSlot : Mem.loadInt (maxMemory (maxCalled s 218) level st.maxlevel) (s.regs.r14.toBitVec+8#64) 8 =
      some (ref.toNat : Int))
    (input : ScatterCallInput (maxCalled (atScatter s level st.maxlevel ref) 220) st lab work) :
    Sweep.At search 217 s fun t => t.pc = executable.addrOf 220 ∧
      LabelsAt t.data.dmem work.toBitVec (scatter st.canonlab st).workperm ∧
      t.data.dmem = stores st.canonlab st.lab work.toBitVec n 0 (maxCalled (atScatter s level st.maxlevel ref) 220).dmem := by
  have c217 : search[217]? = some (.instr (.regular .W64 .W64
    (.call (.rel (.sub (.label (Sweep.labelAt search 284)) .after_current_instruction))))) := rfl
  have load : search[218]? = some ⸨dir| movq 8(%r14), %rdi ⸩ := rfl
  have c219 : search[219]? = some (.instr (.regular .W64 .W64
    (.call (.rel (.sub (.label (Sweep.labelAt search 335)) .after_current_instruction))))) := rfl
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 335)) = some 335 := by decide +kernel
  apply eventually_trans _ _ _ _ (max_call s 217 level st.maxlevel lb pb c217 mapped levelSlot maxSlot safe)
  rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  subst pc
  change d.regs = _ at rg
  change d.dmem = _ at dm
  apply step_at load
  sym => kstep 0; tactic =>
    autom_access
    have slot : Mem.loadInt d.dmem (d.regs.r14.toBitVec+8#64) 8 = some (ref.toNat : Int) := by simpa only [rg,dm] using refSlot
    simp only [show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 by rfl,slot,Kraken.Effects.All]
    apply eventually_trans _ _ _ _ (Sweep.direct_call _ c219 dest (by
      exact ⟨_,by simpa (config := {zetaDelta := true}) only [rg,dm] using safe⟩))
    rintro ⟨e,pc⟩ ⟨loc,re,de⟩
    change pc = _ at loc
    subst pc
    have eg : e.regs = (maxCalled (atScatter s level st.maxlevel ref) 220).regs := by
      simpa (config := {zetaDelta := true}) [maxCalled,atScatter,rg] using re
    have em : e.dmem = (maxCalled (atScatter s level st.maxlevel ref) 220).dmem := by
      simpa (config := {zetaDelta := true}) only [maxCalled,atScatter,rg,dm,show 217+1=218 by rfl,show 219+1=220 by rfl,show search.toExecutable = executable by rfl] using de
    obtain ⟨labSlot,workSlot,ph,ap,ret,stack⟩ := call_input_congr _ e st lab work eg em input
    apply eventually_weaken _ _ _ _ _ (scatter_return e st.canonlab st lab work (executable.addrOf 220)
      nb rr ll ww labSlot workSlot ph ap ret stack)
    rintro t ⟨loc,_,_,_,_,_,_,_,perm,mem⟩
    exact ⟨loc,perm,by simpa only [em] using mem⟩

end NautyVerified.Standalone.LeafScatter
