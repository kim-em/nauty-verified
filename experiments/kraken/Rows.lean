import Outer

namespace KrakenPilot

/-- The speed build addresses locals from RSP and the size build from RBP. -/
def localBase : Build → Reg64s → BitVec 64 | .speed, r => r.rsp.toBitVec | .size, r => r.rbp.toBitVec
def strideOff : Build → Int | .speed => 16 | .size => -64
def limitOff : Build → Int | .speed => 8 | .size => -56
def flagOff : Build → Int | .speed => 4 | .size => -44

structure Spills (b : Build) (d : GraphInput) (s : MachineData) : Prop where
  stride : Mem.loadInt s.dmem (localBase b s.regs + .ofInt 64 (strideOff b)) 8 = some (d.m : Int)
  limit : Mem.loadInt s.dmem (localBase b s.regs + .ofInt 64 (limitOff b)) 8 = some (d.n : Int)
  flag : Mem.loadInt s.dmem (localBase b s.regs + .ofInt 64 (flagOff b)) 4 = some 0
  base : b = .size → Mem.loadInt s.dmem (s.regs.rbp.toBitVec + .ofInt 64 (-72)) 8 = some (d.g.toNat : Int)

def cmpPC : Build → Nat | .speed => 53 | .size => 52

private theorem incRow (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (d : GraphInput) (i : Nat) (mem : Spills b d s) (src : (sourceReg b s.regs).toBitVec = rowPtr d i)
    (idx : (rowReg b s.regs).toBitVec = .ofNat 64 i) :
    runAt b (nextRowPC b) s fun st => st.pc = (exe b).addrOf (cmpPC b) ∧
      RowFrame b s st.data ∧ (sourceReg b st.data.regs).toBitVec = rowPtr d (i+1) ∧
      (rowReg b st.data.regs).toBitVec = .ofNat 64 (i+1) ∧ st.data.regs.rcx.toBitVec = .ofNat 64 d.m ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  have read := mem.stride
  cases b <;> unfold runAt nextRowPC <;> (sym =>
    kstep 1
    case hread => tactic =>
      simpa (config := {zetaDelta := true}) [strideOff,localBase,BitVec.ofInt_add] using read
    kstep 2
    tactic =>
      apply Eventually.done
      refine ⟨rfl, ⟨rfl,rfl,rfl,rfl⟩, ?_, ?_, ?_, rfl,rfl⟩
      all_goals
        simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt,
          BitVec.ofNat_uInt64ToNat, sourceReg, rowReg] at *
      all_goals first | rfl | (rw [idx]; rfl) | skip
      · rw [src]
        change rowPtr d i + BitVec.ofNat 64 d.m * 8#64 + 0#64 = rowPtr d (i+1)
        simp only [rowPtr, Nat.add_mul, Nat.one_mul, Nat.mul_add, BitVec.ofNat_add,
          BitVec.add_zero, BitVec.add_assoc, BitVec.ofNat_mul]
        rw [BitVec.mul_comm 8#64 (BitVec.ofNat 64 d.m)]
      · rw [idx, BitVec.ofNat_add]; rfl)



private theorem compareRow (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (d : GraphInput) (i : Nat) (hi : i ≤ d.n) (mem : Spills b d s)
    (idx : (rowReg b s.regs).toBitVec = .ofNat 64 i) :
    runAt b (cmpPC b) s fun st => st.pc = (exe b).addrOf (cmpPC b + 1) ∧
      st.data.regs = s.regs ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df ∧
      st.data.status.zf = decide (i = d.n) := by
  have read := mem.limit
  have hn := d.size
  have hm := d.bound
  cases b <;> unfold runAt cmpPC <;> (sym =>
    kstep 1
    case hread => tactic =>
      simpa (config := {zetaDelta := true}) [limitOff,localBase,BitVec.ofInt_add] using read
    kstep 0
    tactic =>
      apply Eventually.done
      refine ⟨rfl,rfl,rfl,rfl,?_⟩
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, rowReg] at *
      rw [idx]
      change (BitVec.ofNat 64 i - BitVec.ofNat 64 d.n == 0#64) = decide (i = d.n)
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro eq
        have same : BitVec.ofNat 64 i = BitVec.ofNat 64 d.n := by grind
        have := congrArg BitVec.toNat same
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
          Nat.mod_eq_of_lt (show d.n < 2^64 by omega)] using this
      · rintro e; rw [e]; simp)

private theorem reload (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (d : GraphInput) (mem : Spills b d s)
    (anchorOk : b = .speed → s.regs.r12.toBitVec = d.g) :
    runAt b (cmpPC b + 1) s fun st => st.pc = (exe b).addrOf 55 ∧
      Saved s st.data ∧ st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rdx.toBitVec.setWidth 32 = 0 ∧
      (graphBase b st.data.regs).toBitVec = d.g ∧ st.data.status.zf = s.status.zf ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  have read := mem.flag
  cases b
  case speed =>
    unfold runAt cmpPC
    sym =>
      kstep 1
      case hread => tactic =>
        simpa (config := {zetaDelta := true}) [flagOff,localBase,BitVec.ofInt_add] using read
      kstep 0
      tactic =>
        apply Eventually.done
        exact ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,anchorOk rfl,rfl,rfl,rfl⟩
  case size =>
    have base := mem.base rfl
    unfold runAt cmpPC
    sym =>
      kstep 1
      case hread => tactic =>
        simpa (config := {zetaDelta := true}) [flagOff,localBase,BitVec.ofInt_add] using read
      kstep 1
      case hread => tactic =>
        simpa (config := {zetaDelta := true}) [BitVec.ofInt_add] using base
      kstep 0
      tactic =>
        apply Eventually.done
        refine ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,?_,rfl,rfl,rfl⟩
        change BitVec.ofNat 64 d.g.toNat = d.g
        simp

structure LoopMemory (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    extends ScanMemory b d where
  fixed : UInt64
  speedBase : b = .speed → fixed.toBitVec = d.g
  locals : ∀ s : MachineData, valid s.dmem → s.regs.rsp = sp → anchor b s.regs = fixed → Spills b d s

structure LoopState (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (mem : LoopMemory b d) (i : Nat) (s : MachineData) : Prop where
  valid : mem.valid s.dmem
  sp : s.regs.rsp = mem.sp
  anchor : KrakenPilot.anchor b s.regs = mem.fixed
  source : (sourceReg b s.regs).toBitVec = rowPtr d i
  index : (rowReg b s.regs).toBitVec = .ofNat 64 i
  count : (countReg b s.regs).toBitVec.setWidth 32 = .ofNat 32 d.m
  perm : s.regs.rbx.toBitVec = d.p

structure RowStart (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (mem : LoopMemory b d) (i : Nat) (s : MachineData) extends LoopState b d mem i s where
  stride : s.regs.rcx.toBitVec = .ofNat 64 d.m
  graph : (graphBase b s.regs).toBitVec = d.g
  undirected : s.regs.rdx.toBitVec.setWidth 32 = 0

theorem advance (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (mem : LoopMemory b d) (i : Nat) (hi : i < d.n) (s : MachineData)
    (start : LoopState b d mem i s) :
    runAt b (nextRowPC b) s fun st =>
      st.pc = (exe b).addrOf (if i+1 = d.n then 56 else firstRowPC b) ∧
      RowStart b d mem (i+1) st.data ∧ st.data.df = s.df := by
  refine eventually_trans _ _ _ _ (incRow b s d i (mem.locals s start.valid start.sp start.anchor)
    start.source start.index) ?_
  rintro ⟨t,pc⟩ ⟨rfl, fr, src, idx, stride, mt, dt⟩
  dsimp only at *
  have vt : mem.valid t.dmem := mt ▸ start.valid
  have st := fr.sp.trans start.sp
  have anc := fr.anchor.trans start.anchor
  have ct := compareRow b t d (i+1) (by omega) (mem.locals _ vt st anc) idx
  refine eventually_trans _ _ _ _ ct ?_
  rintro ⟨u,pc⟩ ⟨rfl, ru, mu, du, flag⟩
  dsimp only at *
  have vu : mem.valid u.dmem := mu ▸ vt
  have su : u.regs.rsp = mem.sp := by rwa [ru]
  have au : anchor b u.regs = mem.fixed := by rwa [ru]
  refine eventually_trans _ _ _ _ (reload b u d (mem.locals _ vu su au) (by
    rintro rfl
    exact (congrArg UInt64.toBitVec au).trans (mem.speedBase rfl))) ?_
  rintro ⟨v,pc⟩ ⟨rfl, fv, cv, dv, gv, flagv, mv, dfv⟩
  dsimp only at *
  apply branch (cc := .ne) (lbl := "L6") (dest := firstRowPC b) _ (by cases b <;> rfl) (by cases b <;> rfl)
  change runAt b (if !v.status.zf then firstRowPC b else 56) _ _
  rw [flagv, flag]
  apply Eventually.done
  refine ⟨by by_cases last : i+1 = d.n <;> simp [last], ?_, dfv.trans (du.trans dt)⟩
  have f := RowFrame.ofSaved b fv
  refine ⟨⟨mv ▸ vu, fv.sp.trans su, f.anchor.trans au, ?_, ?_, ?_, ?_⟩, ?_, gv, dv⟩
  · rwa [savedSource b fv,ru]
  · have eq : rowReg b v.regs = rowReg b u.regs := by cases b <;> first | exact fv.r15 | exact fv.r14
    rwa [eq,ru]
  · rw [f.count,ru,fr.count]; exact start.count
  · rw [fv.bx,ru,fr.bx]; exact start.perm
  · rwa [cv,ru]

def remaining (d : GraphInput) (i : Nat) := ∀ j, i ≤ j → j < d.n → rowOK d j j

/-- Both compiled loops terminate and choose the same result as checking every row. -/
theorem compiledRows (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (mem : LoopMemory b d) (i : Nat) (hi : i < d.n) (s : MachineData)
    (h : RowStart b d mem i s) :
    runAt b (firstRowPC b) s fun st =>
      (remaining d i ∧ st.pc = (exe b).addrOf 56 ∨ ¬remaining d i ∧ st.pc = (exe b).addrOf 47) ∧
      mem.valid st.data.dmem ∧ st.data.regs.rsp = mem.sp ∧ st.data.df = s.df := by
  refine eventually_trans _ _ _ _ (compiledRow b d mem.toScanMemory i hi s h.valid h.sp
    h.source h.index h.stride h.graph h.undirected h.count h.perm) ?_
  rintro ⟨t,pc⟩ ⟨choice,fr,source,idx,valid,df⟩
  dsimp only at *
  have sp := fr.sp.trans h.sp
  rcases choice with ⟨yes,rfl⟩ | ⟨no,rfl⟩
  · have loop : LoopState b d mem i t := ⟨valid,sp, fr.anchor.trans h.anchor,
      by rw [source]; exact h.source,by rw [idx]; exact h.index, by rw [fr.count]; exact h.count, by rw [fr.bx]; exact h.perm⟩
    refine eventually_trans _ _ _ _ (advance b d mem i hi t loop) ?_
    rintro ⟨u,pc⟩ ⟨rfl,start,du⟩
    dsimp only at *
    by_cases last : i+1 = d.n
    · rw [if_pos last]
      exact Eventually.done _ ⟨.inl ⟨fun j hj hjn => (show j = i by omega) ▸ yes,rfl⟩,
        start.valid,start.sp,du.trans df⟩
    · rw [if_neg last]
      refine eventually_weaken _ _ _ _ ?_ (compiledRows b d mem (i+1) (by omega) u start)
      rintro ⟨z,p⟩ ⟨res,vz,sz,dz⟩
      have iff : remaining d i ↔ remaining d (i+1) := by
        constructor
        · intro all j hj; exact all j (by omega)
        · intro all j hj hjn
          by_cases eq : j = i
          · exact eq ▸ yes
          · exact all j (by omega) hjn
      exact ⟨res.imp (fun ⟨ok,pc⟩ => ⟨iff.mpr ok,pc⟩) (fun ⟨bad,pc⟩ => ⟨fun ok => bad (iff.mp ok),pc⟩),
        vz,sz,dz.trans (du.trans df)⟩
  · exact Eventually.done _ ⟨.inr ⟨fun all => no (all i (by omega) hi),rfl⟩,valid,sp,df⟩
termination_by d.n-i
decreasing_by omega

#print axioms compiledRows

end KrakenPilot
