import Isautom

namespace KrakenPilot

def firstRowPC : Build → Nat | .speed => 21 | .size => 22
def afterRowLoad : Build → Nat | .speed => 23 | .size => 24
def rowAddressPC : Build → Nat | .speed => 25 | .size => 26
def anchor : Build → Reg64s → UInt64 | .speed, r => r.r12 | .size, r => r.rbp
def graphBase : Build → Reg64s → UInt64 | .speed, r => r.r12 | .size, r => r.rdi

structure RowFrame (b : Build) (s t : MachineData) : Prop where
  sp : t.regs.rsp = s.regs.rsp
  bx : t.regs.rbx = s.regs.rbx
  anchor : anchor b t.regs = anchor b s.regs
  count : countReg b t.regs = countReg b s.regs

theorem RowFrame.trans {b s t u} (a : RowFrame b s t) (z : RowFrame b t u) : RowFrame b s u :=
  ⟨z.sp.trans a.sp,z.bx.trans a.bx,z.anchor.trans a.anchor,z.count.trans a.count⟩

theorem RowFrame.ofSaved (b : Build) {s t} (h : Saved s t) : RowFrame b s t :=
  ⟨h.sp, h.bx, by cases b <;> first | exact h.r12 | exact h.bp, savedCount b h⟩

private theorem rowLoad (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (d : GraphInput) (im : GraphImage b d s.dmem) (i : Nat) (hi : i < d.n)
    (idx : (rowReg b s.regs).toBitVec = .ofNat 64 i) (base : s.regs.rbx.toBitVec = d.p) :
    runAt b (firstRowPC b) s fun st => st.pc = (exe b).addrOf (afterRowLoad b) ∧
      st.data.regs = {s.regs with rax := (d.perm i).toUInt64} ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  have hr := im.perm i hi
  have hb := d.bound
  have hn := d.size
  have hv := d.permBound i hi
  have sign : (BitVec.ofInt 32 (d.perm i : Int)).msb = false := by
    have small : (BitVec.ofInt 32 (d.perm i : Int)).toInt = (d.perm i : Int) := by
      apply BitVec.toInt_ofInt_eq_self <;> omega
    rw [BitVec.msb_eq_toInt, small]
    simp
  cases b <;> unfold runAt firstRowPC <;> (sym =>
    kstep 1
    case hread => tactic =>
      simpa (config := {zetaDelta := true}) [BitVec.ofInt_mul, ← idx, ← base, rowReg] using hr
    kstep 0
    tactic =>
      apply Eventually.done
      refine ⟨rfl, ?_, rfl, rfl⟩
      simp only [BitVec.signExtend_eq_setWidth_of_msb_false sign]
      congr 2
      exact bv32Nat _ (by omega))

private theorem makeRowPtr (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (d : GraphInput) (i : Nat) (val : s.regs.rax.toBitVec = .ofNat 64 i)
    (stride : s.regs.rcx.toBitVec = .ofNat 64 d.m)
    (graph : (graphBase b s.regs).toBitVec = d.g) :
    runAt b (afterRowLoad b) s fun st => st.pc = (exe b).addrOf (rowAddressPC b) ∧
      (destReg b st.data.regs).toBitVec = rowPtr d i ∧ RowFrame b s st.data ∧
      sourceReg b st.data.regs = sourceReg b s.regs ∧ rowReg b st.data.regs = rowReg b s.regs ∧
      st.data.regs.rdx = s.regs.rdx ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  cases b <;> unfold runAt afterRowLoad <;> (sym => kstep 2; tactic =>
    apply Eventually.done
    refine ⟨rfl, ?_, ⟨rfl,rfl,rfl,rfl⟩, rfl,rfl,rfl,rfl,rfl⟩
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat,
      graphBase, destReg, val, stride] at *
    rw [graph]
    change d.g + BitVec.ofNat 64 i * BitVec.ofNat 64 d.m * 8#64 + 0#64 = rowPtr d i
    simp only [rowPtr, BitVec.add_zero, BitVec.ofNat_mul]
    rw [BitVec.mul_comm 8#64])

private theorem initialPos (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (digraph : s.regs.rdx.toBitVec.setWidth 32 = 0) :
    runAt b (rowAddressPC b) s fun st => st.pc = (exe b).addrOf 31 ∧
      st.data.regs.rax.toBitVec.setWidth 32 = (rowReg b s.regs).toBitVec.setWidth 32 ∧
      Saved s st.data ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  cases b <;> unfold runAt rowAddressPC
  case speed => sym =>
    kstep 6
    tactic =>
      apply Eventually.done
      refine ⟨rfl, ?_, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl⟩
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, rowReg, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      rw [show BitVec.ofNat 32 s.regs.rdx.toNat = 0 from digraph]
      simp
  case size => sym =>
    kstep 5
    tactic =>
      apply Eventually.done
      refine ⟨rfl, ?_, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl⟩
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, rowReg, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      rw [show BitVec.ofNat 32 s.regs.rdx.toNat = 0 from digraph]
      simp

/-- Starting at the top of a row, the compiled code computes both addresses and
    the initial scan position, then takes exactly the specified exit. -/
theorem compiledRow (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (memory : ScanMemory b d) (i : Nat) (hi : i < d.n)
    (s : MachineData) (valid : memory.valid s.dmem) (sp : s.regs.rsp = memory.sp)
    (src : (sourceReg b s.regs).toBitVec = rowPtr d i)
    (idx : (rowReg b s.regs).toBitVec = .ofNat 64 i)
    (stride : s.regs.rcx.toBitVec = .ofNat 64 d.m)
    (graph : (graphBase b s.regs).toBitVec = d.g)
    (digraph : s.regs.rdx.toBitVec.setWidth 32 = 0)
    (count : (countReg b s.regs).toBitVec.setWidth 32 = BitVec.ofNat 32 d.m)
    (base : s.regs.rbx.toBitVec = d.p) :
    runAt b (firstRowPC b) s fun st =>
      (rowOK d i i ∧ st.pc = (exe b).addrOf (nextRowPC b) ∨
       ¬ rowOK d i i ∧ st.pc = (exe b).addrOf 47) ∧ RowFrame b s st.data ∧
      sourceReg b st.data.regs = sourceReg b s.regs ∧ rowReg b st.data.regs = rowReg b s.regs ∧
      memory.valid st.data.dmem ∧ st.data.df = s.df := by
  refine eventually_trans _ _ _ _ (rowLoad b s d (memory.graph _ valid) i hi idx base) ?_
  rintro ⟨t,pc⟩ ⟨rfl, rt, mt, dt⟩
  dsimp only at *
  have ft : RowFrame b s t := by cases b <;> constructor <;> simp [rt,anchor,countReg]
  have srct : sourceReg b t.regs = sourceReg b s.regs := by cases b <;> simp [rt,sourceReg]
  have idxt : rowReg b t.regs = rowReg b s.regs := by cases b <;> simp [rt,rowReg]
  refine eventually_trans _ _ _ _ (makeRowPtr b t d (d.perm i) (by rw [rt]; rfl)
    (by simpa only [rt] using stride) (by cases b <;> simpa [rt,graphBase] using graph)) ?_
  rintro ⟨u,pc⟩ ⟨rfl, dest, fu, su, iu, du, mu, dfu⟩
  dsimp only at *
  refine eventually_trans _ _ _ _ (initialPos b u (by simpa only [du,rt] using digraph)) ?_
  rintro ⟨v,pc⟩ ⟨rfl, pos, fv, mv, dfv⟩
  dsimp only at *
  have fr := (ft.trans fu).trans (RowFrame.ofSaved b fv)
  have sv := (savedSource b fv).trans (su.trans srct)
  have ri (t z : MachineData) (f : Saved t z) : rowReg b z.regs = rowReg b t.regs := by
    cases b <;> first | exact f.r15 | exact f.r14
  have iv := (ri _ _ fv).trans (iu.trans idxt)
  refine eventually_weaken _ _ _ _ ?_ (scanRow b d memory i i hi hi v
    (by rwa [mv,mu,mt]) (fr.sp.trans sp) (by rwa [sv]) (by cases b <;> first | exact (congrArg UInt64.toBitVec fv.r14).trans dest | exact (congrArg UInt64.toBitVec fv.r15).trans dest)
    (by rwa [fr.count]) (by rwa [fr.bx]) (by rw [pos,iu,idxt,idx]; exact BitVec.setWidth_ofNat_of_le (by decide) _))
  rintro ⟨z,pc⟩ ⟨choice, fz, vz, dz⟩
  exact ⟨choice, fr.trans (RowFrame.ofSaved b fz), (savedSource b fz).trans sv,
    (ri _ _ fz).trans iv, vz, dz.trans (dfv.trans (dfu.trans dt))⟩

#print axioms compiledRow

end KrakenPilot
