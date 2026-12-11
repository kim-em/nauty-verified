import AutomCall

namespace NautyVerified.Standalone
open Autom Hex.GraphIso.Nauty

/-- Integer arguments use the low 32 bits of the SysV argument registers.
    The flat-memory contract describes the concrete save area, caller return
    address and input arrays after the four specified register saves. -/
structure AutomInput (g : AutomGraph) (ra : Int64) (s : MachineData) : Prop where
  room : stackRoom s
  slots : restoreSlots (savedState s).dmem (savedState s).regs.rsp s.regs ra
  image : AutomImage g (savedState s).dmem
  counts : low32 s.regs.r8 = .ofNat g.n
  words : low32 s.regs.rcx = .ofNat g.m
  graph : s.regs.rdi.toBitVec = g.base
  perm : s.regs.rsi.toBitVec = g.permBase
  flag : (low32 s.regs.rdx).toBitVec.setWidth 32 = 0 ↔ g.directed = false

structure AutomReturn (s t : MachineData) (answer : Bool) : Prop where
  result : t.regs.rax = if answer then 1 else 0
  sp : t.regs.rsp = s.regs.rsp+8
  bx : t.regs.rbx = s.regs.rbx
  bp : t.regs.rbp = s.regs.rbp
  r12 : t.regs.r12 = s.regs.r12
  r13 : t.regs.r13 = s.regs.r13
  r14 : t.regs.r14 = s.regs.r14
  r15 : t.regs.r15 = s.regs.r15
  mem : t.dmem = (savedState s).dmem

variable [Kraken.WellFormedLayout automProgram]

theorem autom_call_correct (g : AutomGraph) (ra : Int64) :
    CallSpec automProgram "isautom" ra (AutomInput g ra)
      (fun s t => AutomReturn s t (scanRows g.directed g.n g.m g.rows (fun j => (g.perm j).toNat))) := by
  rw [CallSpec,Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  intro s input
  apply automAtPc (t := ⟨s,automExe.addrOf 0⟩) (automLabelPC (i := 0) (label := "isautom") rfl).symm
  refine automChain (autom_enter s input.room) ?_
  rintro a ⟨pcA,raA,ma⟩
  apply automAtPc (pcA.trans (automLabelPC (i := 10) (label := "A15") rfl).symm)
  have args : AutomRegs g a.data.regs := by
    rw [raA]
    exact ⟨input.counts,input.words,input.graph,input.perm,input.flag⟩
  refine automChain (autom_rows_start g a.data (ma ▸ input.image) args (by rw [raA];rfl)
    (by rw [raA];exact input.graph)) ?_
  rintro b ⟨pcB,fr,mb⟩
  let answer := scanRows g.directed g.n g.m g.rows (fun j => (g.perm j).toNat)
  have pc : b.pc = automExe.addrOf (if answer then 59 else 62) := by
    change b.pc = automExe.addrOf (if answer then 58 else 61) at pcB
    cases h : answer <;> simp only [h,Bool.false_eq_true,ite_true,ite_false] at pcB ⊢
    · exact pcB.trans (automLabelPC (i := 61) (label := "Aac") rfl).symm
    · exact pcB.trans (automLabelPC (i := 58) (label := "Aa5") rfl).symm
  apply automAtPc pc
  refine automChain (autom_result b.data answer) ?_
  rintro c ⟨pcC,rc,mc⟩
  apply automAtPc (pcC.trans (automLabelPC (i := 63) (label := "Aae") rfl).symm)
  have stack : b.data.regs.rsp = (savedState s).regs.rsp := by
    have e := congrArg Reg64s.rsp fr
    change b.data.regs.rsp = a.data.regs.rsp at e
    rw [e,raA]; rfl
  have mem := mc.trans (mb.trans ma)
  refine eventually_weaken _ _ _ _ ?_ (autom_leave c.data s.regs ra ?_)
  · rintro t ⟨pc,rt,mt⟩
    refine ⟨pc,?_⟩
    have bp := congrArg Reg64s.rbp fr
    have r15 := congrArg Reg64s.r15 fr
    change b.data.regs.rbp = a.data.regs.rbp at bp
    change b.data.regs.r15 = a.data.regs.r15 at r15
    rw [raA] at bp r15
    constructor <;> first | exact mt.trans mem | simp only [rt,returnedRegs,rc]
    all_goals first | rfl | exact bp | exact r15 | skip
    change b.data.regs.rsp + 8 + 8 + 8 + 8 + 8 = s.regs.rsp + 8
    rw [stack]
    change s.regs.rsp - 8 - 8 - 8 - 8 + 8 + 8 + 8 + 8 + 8 = s.regs.rsp + 8
    simp
  · rw [mem,rc]
    change restoreSlots _ b.data.regs.rsp _ _
    rw [stack]
    exact input.slots

/-- On arbitrary valid simple graphs both flag settings return the pinned
    HexGraphIso answer. In directed mode the machine additionally tests all
    reverse orientations and the diagonal. -/
theorem autom_call_hex (g : AutomGraph) (ra : Int64) (rows : Array (VSet g.n)) (perm : Array Nat)
    (repr : ∀ i < g.n, ∀ j, rows[i]!.mem j = true ↔ edge g.rows i j = true)
    (lookup : ∀ i < g.n, (g.perm i).toNat = perm[i]!)
    (symm : ∀ i < g.n, ∀ j < g.n, edge g.rows i j = edge g.rows j i)
    (loopless : ∀ i < g.n, edge g.rows i i = false) :
    CallSpec automProgram "isautom" ra (AutomInput g ra)
      (fun s t => AutomReturn s t (Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm)) := by
  have matchRef := triangle_matches_hex g.rows (fun j => (g.perm j).toNat) rows perm g.width repr g.maps lookup
  have modes := directed_matches_triangle g.rows (fun j => (g.perm j).toNat) g.maps g.padding symm loopless g.width
  have eq : scanRows g.directed g.n g.m g.rows (fun j => (g.perm j).toNat) =
      Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm := by
    cases g.directed
    · exact matchRef
    · exact modes.trans matchRef
  rw [← eq]
  exact autom_call_correct g ra

abbrev linked_isautom_hex := @autom_call_hex automLayout
abbrev linked_isautom_correct := @autom_call_correct automLayout

end NautyVerified.Standalone
