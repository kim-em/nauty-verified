import AutomGraph

namespace NautyVerified.Standalone
open Autom
variable [Kraken.WellFormedLayout automProgram]

def rowsFrame (r : Reg64s) := {wordFrame r with r10 := 0, r9 := 0, rbx := 0}

structure AutomRegs (g : AutomGraph) (r : Reg64s) : Prop where
  count : r.r14 = .ofNat g.n
  sz : r.r12 = .ofNat g.m
  base : r.rdi.toBitVec = g.base
  perm : r.rsi.toBitVec = g.permBase
  flag : r.r13.toBitVec.setWidth 32 = 0 ↔ g.directed = false

private theorem frameRegs {g : AutomGraph} {r z : Reg64s} (h : rowsFrame z = rowsFrame r)
    (args : AutomRegs g r) : AutomRegs g z := by
  obtain ⟨cnt,sz,base,perm,flag⟩ := args
  have r14 := congrArg Reg64s.r14 h
  have r12 := congrArg Reg64s.r12 h
  have rdi := congrArg Reg64s.rdi h
  have rsi := congrArg Reg64s.rsi h
  have r13 := congrArg Reg64s.r13 h
  change z.r14 = r.r14 at r14
  change z.r12 = r.r12 at r12
  change z.rdi = r.rdi at rdi
  change z.rsi = r.rsi at rsi
  change z.r13 = r.r13 at r13
  exact ⟨r14.trans cnt,r12.trans sz,rdi ▸ base,rsi ▸ perm,r13 ▸ flag⟩

/-- The complete machine row loop, from its signed bound check to acceptance or rejection. -/
theorem autom_rows (g : AutomGraph) (i remaining : Nat) (total : i+remaining = g.n) (s : MachineData)
    (im : AutomImage g s.dmem) (args : AutomRegs g s.regs)
    (idx : s.regs.rbx = .ofNat i) (src : s.regs.r9.toBitVec = graphRow g i) :
    AutomAt 11 s fun t =>
      t.pc = automExe.addrOf (if (List.range' i remaining).all (passRow g) then 58 else 61) ∧
      rowsFrame t.data.regs = rowsFrame s.regs ∧ t.data.dmem = s.dmem := by
  induction remaining generalizing i s with
  | zero =>
    have eq : i = g.n := by omega
    subst i
    refine eventually_weaken _ _ _ _ ?_ (autom_row_guard s _ _ idx args.count g.boundN g.boundN)
    rintro t ⟨pc,rt,mt⟩
    exact ⟨by simpa using pc, congrArg rowsFrame rt,mt⟩
  | succ remaining ih =>
    have hi : i < g.n := by omega
    refine automChain (autom_row_guard s _ _ idx args.count (by have := g.boundN; omega) g.boundN) ?_
    rintro a ⟨pcA,ra,ma⟩
    simp only [hi,ite_true] at pcA
    apply automAtPc pcA
    refine automChain (autom_one_row g i hi a.data (ma ▸ im) (ra ▸ idx) (ra ▸ args.sz)
      (ra ▸ args.base) (ra ▸ args.perm) (ra ▸ src) (ra ▸ args.flag)) ?_
    rintro b ⟨pcB,rb,mb⟩
    have fb : rowsFrame b.data.regs = rowsFrame s.regs := by
      rw [← ra]
      exact congrArg (fun r : Reg64s => {r with r9 := 0,rbx := 0}) rb
    rw [List.range'_succ,List.all_cons]
    by_cases pass : passRow g i = true
    · simp only [pass,Bool.true_and,ite_true] at pcB ⊢
      apply automAtPc pcB
      have ib := g.boundN
      have idxB : b.data.regs.rbx = .ofNat i := by
        have eq := congrArg Reg64s.rbx rb
        change b.data.regs.rbx = a.data.regs.rbx at eq
        rw [eq,ra,idx]
      refine automChain (autom_advance_row b.data i idxB (by omega)) ?_
      rintro c ⟨pcC,rc,mc⟩
      apply automAtPc (pcC.trans (automLabelPC (i := 10) (label := "A15") rfl).symm)
      have memC := mc.trans (mb.trans ma)
      have fc : rowsFrame c.data.regs = rowsFrame s.regs := by rw [rc]; exact fb
      refine eventually_weaken _ _ _ _ ?_ (ih (i+1) (by omega) c.data (memC ▸ im) (frameRegs fc args)
        (by rw [rc]) ?_)
      · rintro t ⟨pc,fr,mt⟩
        exact ⟨pc,fr.trans fc,mt.trans memC⟩
      · have eq := congrArg Reg64s.r9 rb
        change b.data.regs.r9 = a.data.regs.r9 at eq
        rw [rc]
        change b.data.regs.r9.toBitVec + b.data.regs.r12.toBitVec * 8#64 = _
        rw [eq,ra,src,(frameRegs fb args).sz,← graph_next_row]
        rfl
    · have fail := Bool.eq_false_iff.mpr pass
      simp only [fail,Bool.false_and,Bool.false_eq_true,ite_false] at pcB ⊢
      exact Eventually.done _ ⟨pcB,fb,mb.trans ma⟩

theorem autom_rows_start (g : AutomGraph) (s : MachineData) (im : AutomImage g s.dmem)
    (args : AutomRegs g s.regs) (idx : s.regs.rbx = 0) (src : s.regs.r9.toBitVec = g.base) :
    AutomAt 11 s fun t =>
      t.pc = automExe.addrOf (if scanRows g.directed g.n g.m g.rows (fun j => (g.perm j).toNat) then 58 else 61) ∧
      rowsFrame t.data.regs = rowsFrame s.regs ∧ t.data.dmem = s.dmem := by
  have start : s.regs.r9.toBitVec = graphRow g 0 := by simpa [graphRow] using src
  change AutomAt 11 s (fun t => t.pc = automExe.addrOf (if (List.range g.n).all (passRow g) then 58 else 61) ∧ _)
  rw [List.range_eq_range']
  exact autom_rows g 0 g.n (by omega) s im args idx start

end NautyVerified.Standalone
