import Rows

namespace KrakenPilot

@[kspec] private theorem storeMapped (s : MachineData) (addr : BitVec 64) (w : Width)
    (v : w.type) (ret : MachineData → Effects) (mapped : (Mem.loadInt s.dmem addr w.bytes).isSome) :
    s.store addr v ret = Kraken.require_access .require_write_access addr (UInt64.ofNat w.bytes)
      (fun _ => ret {s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt}) := by
  obtain ⟨old,read⟩ := Option.isSome_iff_exists.mp mapped
  simp only [MachineData.store, read]

def pushed (s : MachineData) (r : Reg64) : MachineData :=
  let sp := s.regs.rsp.toBitVec - 8
  {s with regs := {s.regs with rsp := UInt64.ofBitVec sp},
          dmem := Mem.storeInt s.dmem sp 8 (s.regs.get64 r).toInt}

def canPush (s : MachineData) := (Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome = true

def afterBP (b : Build) (s : MachineData) :=
  let t := pushed s .rbp
  match b with
  | .speed => t
  | .size => {t with regs := {t.regs with rbp := t.regs.rsp}}

def afterSave (b : Build) (s : MachineData) : MachineData :=
  [.r15, .r14, .r13, .r12, .rbx].foldl pushed (afterBP b s)

def stackAllocated (b : Build) (s : MachineData) : Prop :=
  canPush s ∧ ∀ i < 5, canPush (([.r15, .r14, .r13, .r12, .rbx].take i).foldl pushed (afterBP b s))

def subPC : Build → Nat | .speed => 7 | .size => 8

private theorem pushNext (b : Build) [Kraken.WellFormedLayout (program b)] (k : Nat) (r : Reg64)
    (s : MachineData) (mapped : canPush s) (P : MachineState → Prop)
    (op : (program b)[k]? = some (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low r .W64)))))))
    (go : runAt b (k+1) (pushed s r) P) : runAt b k s P := by
  apply step_at op
  change (Kraken.require_access .require_write_access _ 8 _).All _
  rw [Kraken.Effects.All_require_write_access]
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp mapped
  change Mem.loadInt s.dmem (s.regs.get64 .rsp - Width.W64.bytesv) Width.W64.bytes = some v at h
  rw [h]
  have eq : s.regs.get (.low r .W64) = s.regs.get64 r := by
    simp [Reg64s.get, Reg.offset, Reg.base, BitVec.drop, BitVec.take]
  simp only [eq, Kraken.Effects.All]
  exact go

def firstSavePC : Build → Nat | .speed => 2 | .size => 3

private theorem firstSave (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (room : canPush s) : runAt b 0 s fun st =>
      st.pc = (exe b).addrOf (firstSavePC b) ∧ st.data = afterBP b s := by
  cases b <;> unfold runAt
  case speed => sym =>
    kstep 1
    case mapped => tactic => exact room
    kstep 0
    tactic =>
      apply Eventually.done
      refine ⟨rfl,?_⟩
      simp (config := {zetaDelta := true}) only [afterBP,pushed,Reg64s.get64, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, UInt64.ofBitVec_toBitVec, BitVec.ofNat_uInt64ToNat]
      rfl
  case size => sym =>
    kstep 1
    case mapped => tactic => exact room
    kstep 1
    tactic =>
      apply Eventually.done
      refine ⟨rfl,?_⟩
      simp (config := {zetaDelta := true}) only [afterBP,pushed,Reg64s.get64, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, UInt64.ofBitVec_toBitVec, BitVec.ofNat_uInt64ToNat]
      rfl

private theorem save (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (room : stackAllocated b s) :
    runAt b 0 s fun st => st.pc = (exe b).addrOf (subPC b) ∧ st.data = afterSave b s := by
  obtain ⟨p0,rest⟩ := room
  refine eventually_trans _ _ _ _ (firstSave b s p0) ?_
  rintro ⟨t,pc⟩ ⟨rfl,rfl⟩
  apply pushNext _ _ .r15 _ (rest 0 (by decide)) _ (by cases b <;> rfl)
  apply pushNext _ _ .r14 _ (rest 1 (by decide)) _ (by cases b <;> rfl)
  apply pushNext _ _ .r13 _ (rest 2 (by decide)) _ (by cases b <;> rfl)
  apply pushNext _ _ .r12 _ (rest 3 (by decide)) _ (by cases b <;> rfl)
  apply pushNext _ _ .rbx _ (rest 4 (by decide)) _ (by cases b <;> rfl)
  exact Eventually.done _ ⟨by cases b <;> rfl,rfl⟩

def reserve : Build → BitVec 64 | .speed => 24 | .size => 40
def argsPC : Build → Nat | .speed => 11 | .size => 12

structure Args (d : GraphInput) (r : Reg64s) : Prop where
  graph : r.rdi.toBitVec = d.g
  perm : r.rsi.toBitVec = d.p
  stride : r.rcx.toBitVec.setWidth 32 = .ofNat 32 d.m
  limit : r.r8.toBitVec.setWidth 32 = .ofNat 32 d.n
  flag : r.rdx.toBitVec.setWidth 32 = 0

private theorem allocate (b : Build) [Kraken.WellFormedLayout (program b)]
    (d : GraphInput) (s : MachineData) (a : Args d s.regs) :
    runAt b (subPC b) s fun st => st.pc = (exe b).addrOf (argsPC b) ∧
      st.data.regs = {s.regs with rsp := .ofBitVec (s.regs.rsp.toBitVec - reserve b), rax := 1} ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  have small := d.bound
  have len := d.size
  have pos := d.positive
  have ha : BitVec.ofNat 32 s.regs.r8.toNat = BitVec.ofNat 32 d.n := a.limit
  have hz : (BitVec.ofNat 32 d.n == BitVec.zero 32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro h
    have e := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt (show d.n < 2^32 by omega)] at e
    omega
  have sign : (BitVec.ofNat 32 d.n).msb = false := by
    have v : (BitVec.ofNat 32 d.n).toInt = (d.n : Int) := by
      change (BitVec.ofInt 32 (d.n : Int)).toInt = _
      apply BitVec.toInt_ofInt_eq_self <;> omega
    rw [BitVec.msb_eq_toInt,v]; simp
  cases b <;> unfold runAt subPC <;> (sym => kstep 3; tactic =>
    apply branch (cc := .le) (lbl := "L2") (dest := 60) _ rfl rfl
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, CondCode.interp,a.limit,ha,sign, hz]
    apply Eventually.done
    refine ⟨?_,?_,rfl,rfl⟩
    all_goals try rfl
    all_goals simp [reserve])


def readyRegs (b : Build) (d : GraphInput) (r : Reg64s) :=
  let common := {r with rax := d.n.toUInt64, rcx := d.m.toUInt64, rbx := r.rsi}
  match b with
  | .speed => {common with r12 := r.rdi, r13 := d.m.toUInt64}
  | .size => {common with r12 := d.m.toUInt64}

private theorem prepare (b : Build) [Kraken.WellFormedLayout (program b)]
    (d : GraphInput) (s : MachineData) (a : Args d s.regs) :
    runAt b (argsPC b) s fun st => st.pc = (exe b).addrOf 16 ∧
      st.data.regs = readyRegs b d s.regs ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df := by
  have small := d.bound
  have lim := d.size
  have sign : (BitVec.ofNat 32 d.m).msb = false := by
    have v : (BitVec.ofNat 32 d.m).toInt = (d.m : Int) := by
      change (BitVec.ofInt 32 (d.m : Int)).toInt = _
      apply BitVec.toInt_ofInt_eq_self <;> omega
    rw [BitVec.msb_eq_toInt,v]; simp
  have hm : BitVec.ofNat 32 s.regs.rcx.toNat = .ofNat 32 d.m := a.stride
  have hn : BitVec.ofNat 32 s.regs.r8.toNat = .ofNat 32 d.n := a.limit
  have width (n : Nat) (hn : n < 2^32) : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) hn
  cases b <;> unfold runAt argsPC
  case speed => sym =>
    kstep 5
    tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,rfl,rfl⟩
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hm,hn,a.stride,a.limit,BitVec.signExtend_eq_setWidth_of_msb_false sign,
        width d.n (by omega), width d.m (by omega),readyRegs,UInt64.ofBitVec_toBitVec]
      rfl
  case size => sym =>
    kstep 4
    tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,rfl,rfl⟩
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hm,hn,a.stride,a.limit,BitVec.signExtend_eq_setWidth_of_msb_false sign,
        width d.n (by omega), width d.m (by omega),readyRegs,UInt64.ofBitVec_toBitVec]
      rfl

structure StackStore where
  addr : BitVec 64
  bytes : Nat
  value : Int

def StackStore.put (w : StackStore) (μ : DataMem) := Mem.storeInt μ w.addr w.bytes w.value

def spillPlan (b : Build) (r : Reg64s) : List StackStore :=
  let base := localBase b r
  let put (off : Int) (bytes : Nat) (v : Int) : StackStore := ⟨base + .ofInt 64 off,bytes,v⟩
  let limit := put (limitOff b) 8 r.rax.toBitVec.toInt
  let flag := put (flagOff b) 4 (BitVec.ofNat 32 r.rdx.toNat).toInt
  let stride := put (strideOff b) 8 r.rcx.toBitVec.toInt
  match b with
  | .speed => [limit,flag,stride]
  | .size => [limit,flag,put (-72) 8 r.rdi.toBitVec.toInt,stride]

def StackStore.mapped (w : StackStore) (μ : DataMem) := (Mem.loadInt μ w.addr w.bytes).isSome = true

def applyStores (μ : DataMem) (ws : List StackStore) := ws.foldl (fun m w => w.put m) μ

def mappedStores (μ : DataMem) : List StackStore → Prop
  | [] => True
  | w :: ws => w.mapped μ ∧ mappedStores (w.put μ) ws

def loopRegs (b : Build) (r : Reg64s) := match b with
  | .speed => {r with r15 := 0, rbp := r.rdi}
  | .size => {r with r14 := 0, r13 := r.rdi}

local macro "spill_simp" " using " h:term : tactic => `(tactic|
  simpa (config := {zetaDelta := true}) only [mappedStores, spillPlan, StackStore.mapped,
    StackStore.put, limitOff, flagOff, strideOff, localBase, BitVec.ofInt_add, BitVec.ofInt_toInt,
    BitVec.ofNat_uInt64ToNat, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.add_zero, show BitVec.ofInt 64 0 = 0#64 from rfl,
    show Int64.toInt (8 : Int64) = (8 : Int) from by decide,
    show Int64.toInt (4 : Int64) = (4 : Int) from by decide,
    show Int64.toInt (16 : Int64) = (16 : Int) from by decide,
    show Int64.toInt (-56 : Int64) = (-56 : Int) from by decide,
    show Int64.toInt (-44 : Int64) = (-44 : Int) from by decide,
    show Int64.toInt (-72 : Int64) = (-72 : Int) from by decide,
    show Int64.toInt (-64 : Int64) = (-64 : Int) from by decide] using $h)

private theorem spill (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (room : mappedStores s.dmem (spillPlan b s.regs)) :
    runAt b 16 s fun st => st.pc = (exe b).addrOf (firstRowPC b) ∧
      st.data.regs = loopRegs b s.regs ∧
      st.data.dmem = applyStores s.dmem (spillPlan b s.regs) ∧ st.data.df = s.df := by
  cases b <;> unfold runAt
  case speed => sym =>
    kstep 1
    case mapped => tactic =>
      spill_simp using room.1
    kstep 3
    case mapped => tactic =>
      spill_simp using room.2.1
    kstep 1
    case mapped => tactic =>
      spill_simp using room.2.2.1
    kstep 0
    tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,?_,rfl⟩
      · simp (config := {zetaDelta := true}) [loopRegs]
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq,
        BitVec.ofInt_add,BitVec.ofInt_toInt,BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
        show BitVec.ofInt 64 0 = 0#64 from rfl]
      rfl
  case size => sym =>
    kstep 1
    case mapped => tactic =>
      spill_simp using room.1
    kstep 3
    case mapped => tactic =>
      spill_simp using room.2.1
    kstep 1
    case mapped => tactic =>
      spill_simp using room.2.2.1
    kstep 1
    case mapped => tactic =>
      spill_simp using room.2.2.2.1
    kstep 0
    tactic =>
      apply Eventually.done
      refine ⟨rfl,?_,?_,rfl⟩
      · simp (config := {zetaDelta := true}) [loopRegs]
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq,
        BitVec.ofInt_add,BitVec.ofInt_toInt,BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
        show BitVec.ofInt 64 0 = 0#64 from rfl]
      rfl

def allocatedRegs (b : Build) (s : MachineData) : Reg64s :=
  let r := (afterSave b s).regs
  {r with rsp := .ofBitVec (r.rsp.toBitVec - reserve b), rax := 1}

def entryRegs (b : Build) (d : GraphInput) (s : MachineData) :=
  readyRegs b d (allocatedRegs b s)

def entryMem (b : Build) (d : GraphInput) (s : MachineData) :=
  applyStores (afterSave b s).dmem (spillPlan b (entryRegs b d s))

structure FrameSpace (b : Build) (d : GraphInput) (s : MachineData) : Prop where
  saves : stackAllocated b s
  spills : mappedStores (afterSave b s).dmem (spillPlan b (entryRegs b d s))

private theorem pushed_df (s : MachineData) (r : Reg64) : (pushed s r).df = s.df := rfl

theorem enter (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (s : MachineData) (a : Args d s.regs) (space : FrameSpace b d s) :
    runAt b 0 s fun st => st.pc = (exe b).addrOf (firstRowPC b) ∧
      st.data.regs = loopRegs b (entryRegs b d s) ∧ st.data.dmem = entryMem b d s ∧ st.data.df = s.df := by
  refine eventually_trans _ _ _ _ (save b s space.saves) ?_
  rintro ⟨t,pc⟩ ⟨rfl,rfl⟩
  let t := afterSave b s
  have dt : t.df = s.df := by
    change (afterSave b s).df = s.df
    simp only [afterSave,List.foldl_cons,List.foldl_nil,pushed_df]
    cases b <;> rfl
  have at' : Args d t.regs := by cases b <;> exact ⟨a.graph,a.perm,a.stride,a.limit,a.flag⟩
  refine eventually_trans _ _ _ _ (allocate b d t at') ?_
  rintro ⟨u,pc⟩ ⟨rfl,ru,mu,du⟩
  dsimp only at *
  have au : Args d u.regs := by rw [ru]; exact ⟨at'.graph,at'.perm,at'.stride,at'.limit,at'.flag⟩
  refine eventually_trans _ _ _ _ (prepare b d u au) ?_
  rintro ⟨v,pc⟩ ⟨rfl,rv,mv,dv⟩
  dsimp only at *
  have regs : v.regs = entryRegs b d s := by rw [rv,ru]; rfl
  refine eventually_weaken _ _ _ _ ?_ (spill b v (by rw [regs,mv,mu]; exact space.spills))
  rintro ⟨z,pc⟩ ⟨rfl,rz,mz,dz⟩
  dsimp only at *
  exact ⟨rfl, by rw [rz,regs], by rw [mz,regs,mv,mu]; rfl,
    dz.trans (dv.trans (du.trans dt))⟩

#print axioms enter

/-- Zero vertices take the first conditional branch and leave the heap untouched. -/
theorem enterEmpty (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (zero : s.regs.r8.toBitVec.setWidth 32 = 0) (room : stackAllocated b s) :
    runAt b 0 s fun st => st.pc = (exe b).addrOf 60 ∧ st.data.regs = allocatedRegs b s ∧
      st.data.dmem = (afterSave b s).dmem ∧ st.data.df = s.df := by
  refine eventually_trans _ _ _ _ (save b s room) ?_
  rintro ⟨t,pc⟩ ⟨rfl,rfl⟩
  let t := afterSave b s
  have z : t.regs.r8.toBitVec.setWidth 32 = 0 := by cases b <;> exact zero
  have dt : t.df = s.df := by
    change (afterSave b s).df = s.df
    simp only [afterSave,List.foldl_cons,List.foldl_nil,pushed_df]
    cases b <;> rfl
  change runAt b (subPC b) t _
  change runAt b (subPC b) t (fun st => st.pc = (exe b).addrOf 60 ∧
    st.data.regs = {t.regs with rsp := .ofBitVec (t.regs.rsp.toBitVec - reserve b), rax := 1} ∧
    st.data.dmem = t.dmem ∧ st.data.df = s.df)
  generalize h : t = u at z dt ⊢
  cases b <;> unfold runAt subPC <;> (sym => kstep 3; tactic =>
    apply branch (cc := .le) (lbl := "L2") (dest := 60) _ rfl rfl
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, CondCode.interp,z]
    apply Eventually.done
    exact ⟨rfl,rfl,rfl,dt⟩)

end KrakenPilot
