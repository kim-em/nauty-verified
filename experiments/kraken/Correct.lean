import Return

namespace KrakenPilot

def initialLoopRegs (b : Build) (d : GraphInput) (s : MachineData) := loopRegs b (entryRegs b d s)

/-- The instruction at the sole call site overwrites the same eight bytes with
    the same return PC every time. Thus the loop has two possible memories. -/
def loopImage (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (s : MachineData) (μ : DataMem) : Prop :=
  μ = entryMem b d s ∨ μ = stackWrite b (initialLoopRegs b d s).rsp (entryMem b d s)

private theorem stackWrite_twice (b : Build) [Kraken.WellFormedLayout (program b)] (sp : UInt64)
    (μ : DataMem) : stackWrite b sp (stackWrite b sp μ) = stackWrite b sp μ := by
  apply Std.ExtHashMap.ext_getElem?
  intro k
  let patch := (Int.toBytes 8 ((exe b).addrOf 36).toBitVec.toInt).At (sp.toBitVec - 8)
  change ((μ ∪ patch) ∪ patch)[k]? = (μ ∪ patch)[k]?
  simp only [Std.ExtHashMap.getElem?_union]
  cases patch[k]? <;> rfl

/-- Concrete byte-load preconditions on the input and the two explicitly computed
    stack snapshots. They include the graph, mask table, saved registers, and the
    caller's return address. No execution or refinement premise occurs here. -/
structure InputImage (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (s : MachineData) (ra : Int64) : Prop where
  args : Args d s.regs
  space : FrameSpace b d s
  graph : ∀ μ, loopImage b d s μ → GraphImage b d μ
  slot : ∀ μ, loopImage b d s μ → (Mem.loadInt μ ((initialLoopRegs b d s).rsp.toBitVec - 8) 8).isSome
  locals : ∀ μ, loopImage b d s μ → Spills b d {s with regs := initialLoopRegs b d s, dmem := μ}
  reads : ∀ μ, loopImage b d s μ → stackReads b μ (initialLoopRegs b d s).rsp s.regs ra

private theorem spills_congr {b : Build} {d : GraphInput} {s t : MachineData} (h : Spills b d s)
    (mem : t.dmem = s.dmem) (sp : t.regs.rsp = s.regs.rsp)
    (anc : anchor b t.regs = anchor b s.regs) : Spills b d t := by
  have base : localBase b t.regs = localBase b s.regs := by
    cases b
    · exact congrArg UInt64.toBitVec sp
    · exact congrArg UInt64.toBitVec anc
  refine ⟨by rw [mem,base]; exact h.stride, by rw [mem,base]; exact h.limit,
    by rw [mem,base]; exact h.flag, ?_⟩
  rintro rfl
  change t.regs.rbp = s.regs.rbp at anc
  rw [mem,anc]
  exact h.base rfl

private def loopMemory (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (s : MachineData) {ra} (input : InputImage b d s ra) : LoopMemory b d where
  sp := (initialLoopRegs b d s).rsp
  fixed := anchor b (initialLoopRegs b d s)
  speedBase := by rintro rfl; exact input.args.graph
  valid := loopImage b d s
  graph := input.graph
  slot := input.slot
  write := by
    rintro μ (rfl|rfl)
    · exact .inr rfl
    · exact .inr (stackWrite_twice ..)
  locals := by
    intro t valid sp anc
    exact spills_congr (input.locals _ valid) rfl sp anc

private theorem entryState (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (s : MachineData) {ra} (input : InputImage b d s ra) (t : MachineData)
    (rt : t.regs = initialLoopRegs b d s) (mt : t.dmem = entryMem b d s) :
    RowStart b d (loopMemory b d s input) 0 t := by
  have src : rowPtr d 0 = d.g := by simp [rowPtr]
  have small := d.bound
  have cast : d.m.toUInt64.toBitVec.setWidth 32 = .ofNat 32 d.m := BitVec.setWidth_ofNat_of_le (by decide) _
  cases b <;> refine ⟨⟨Or.inl mt,by rw [rt]; rfl,by rw [rt]; rfl,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> rw [rt]
  all_goals
    first
    | (rw [src]; exact input.args.graph)
    | exact input.args.flag
    | exact input.args.graph
    | exact input.args.perm
    | exact cast
    | rfl

theorem originalSP (b : Build) (s : MachineData) :
    afterPops (popBase b (allocatedRegs b s).rsp) = s.regs.rsp := by
  cases b <;> apply UInt64.eq_of_toBitVec_eq
  all_goals
    change (((((( _ + ((((((s.regs.rsp.toBitVec - 8) - 8) - 8) - 8) - 8) - 8 - _))
      + 8) + 8) + 8) + 8) + 8) + 8 = s.regs.rsp.toBitVec
    grind

/-- Calling either linked x86-64 implementation terminates with the specified
    Boolean, restores the ABI state, and writes only the recorded stack slots. -/
theorem isautom_correct (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput) (ra : Int64) :
    CallSpec (program b) "isautom" ra (fun s => InputImage b d s ra)
      (fun s t => (t.regs.rax = 1 ∧ (∀ i < d.n, RowSpec d.row d.m d.perm i i) ∨
        t.regs.rax = 0 ∧ ¬(∀ i < d.n, RowSpec d.row d.m d.perm i i)) ∧
        Restored s.regs t.regs ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.df = s.df ∧ loopImage b d s t.dmem)
      (by cases b <;> decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) (by cases b <;> rfl)]
  intro s input
  refine eventually_trans _ _ _ _ (enter b d s input.args input.space) ?_
  rintro ⟨t,pc⟩ ⟨rfl,rt,mt,dt⟩
  dsimp only at *
  let mem := loopMemory b d s input
  refine eventually_trans _ _ _ _ (compiledRows b d mem 0 d.positive t (entryState b d s input t rt mt)) ?_
  rintro ⟨u,pc⟩ ⟨choice,vm,sp,du⟩
  dsimp only at *
  have read := input.reads _ vm
  change u.regs.rsp = (initialLoopRegs b d s).rsp at sp
  rw [← sp] at read
  have eq : remaining d 0 ↔ ∀ i < d.n, RowSpec d.row d.m d.perm i i :=
    ⟨fun h i hi => h i (Nat.zero_le _) hi, fun h i _ hi => h i hi⟩
  rcases choice with ⟨ok,rfl⟩ | ⟨bad,rfl⟩
  · refine eventually_weaken _ _ _ _ ?_ (leave b u s.regs ra true read)
    rintro ⟨z,pc⟩ ⟨rfl,saved,val,sz,mz,dz⟩
    exact ⟨rfl,.inl ⟨val,eq.mp ok⟩, saved, by rw [sz,sp]; cases b <;> exact congrArg (·+8) (originalSP _ s),
      dz.trans (du.trans dt), mz ▸ vm⟩
  · refine eventually_weaken _ _ _ _ ?_ (leave b u s.regs ra false read)
    rintro ⟨z,pc⟩ ⟨rfl,saved,val,sz,mz,dz⟩
    exact ⟨rfl,.inr ⟨val,fun ok => bad (eq.mpr ok)⟩, saved, by rw [sz,sp]; cases b <;> exact congrArg (·+8) (originalSP _ s),
      dz.trans (du.trans dt), mz ▸ vm⟩

#print axioms isautom_correct

end KrakenPilot
