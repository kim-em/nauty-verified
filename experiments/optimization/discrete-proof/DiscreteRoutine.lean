import DiscreteSearch

namespace DiscreteMachine

open NautyVerified.Optimization.DiscreteWord

local instance : Kraken.WellFormedLayout program := layout

private theorem atPC {pc : Nat} {s : MachineState} {P : MachineState → Prop}
    (h : s.pc = exe.addrOf pc) (run : At pc s.data P) : Eventually (step1 exe) P s := by
  cases s
  simp only at h
  subst_vars
  exact run

private theorem flipDisjoint {a b : BitVec 64} {w v : Nat} :
    ByteDisjoint a w b v → ByteDisjoint b v a w :=
  fun h i hi j hj e => h j hj i hi e.symm

/-- An address range that survives the orbit and statistic writes. -/
def OutsidePrefix (s : MachineData) (n : Nat) (a : BitVec 64) (w : Nat) : Prop :=
  (∀ i < n, ByteDisjoint a w (indexed s.regs.rcx i) 4) ∧
  (∀ f ∈ statsFields n, ByteDisjoint a w (s.regs.r9.toBitVec + .ofNat 64 f.1) f.2.1)

/-- An address range disjoint from the two callee-save slots. -/
def OutsideSaves (s : MachineData) (a : BitVec 64) (w : Nat) : Prop :=
  ByteDisjoint a w (s.regs.rsp.toBitVec - 16#64) 8 ∧
  ByteDisjoint a w (s.regs.rsp.toBitVec - 8#64) 8

/-- An address range disjoint from all canonical stores. -/
def OutsideCanon (out : UInt64) (n : Nat) (a : BitVec 64) (w : Nat) : Prop :=
  ∀ k < n * canonWidth n, ByteDisjoint a w (canonSlot out.toBitVec k) 8

/-- Incoming native call image. Allocation and separation are stated at the
    byte ranges actually accessed. The stack carries the stride, order and
    output pointer, with two writable slots below the return address. -/
structure RoutineImage (s : MachineData) (n : Nat) (out : UInt64) (ra : Int64)
    (lab : Nat → BitVec 32) (rows : Nat → Nat → BitVec 64) : Prop where
  entry : EntryImage s n
  search : SearchImage s.dmem s.regs.rsi.toBitVec s.regs.rdi.toBitVec out.toBitVec
    (BitVec.ofNat 64 (canonWidth n)) lab rows n
  direction : s.df = false
  stride : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 8#64) 4 = some (canonWidth n : Int)
  output : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 24#64) 8 = some (out.toNat : Int)
  returnAddress : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)
  saveR12 : ∃ x, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some x
  saveB : ∃ x, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 16#64) 8 = some x
  stackPrefix : ∀ a w, (a, w) ∈
    [(s.regs.rsp.toBitVec + 8#64, 4), (s.regs.rsp.toBitVec + 24#64, 8),
      (s.regs.rsp.toBitVec, 8), (s.regs.rsp.toBitVec - 8#64, 8),
      (s.regs.rsp.toBitVec - 16#64, 8)] → OutsidePrefix s n a w
  stackCanon : ∀ a ∈ [s.regs.rsp.toBitVec, s.regs.rsp.toBitVec - 8#64,
      s.regs.rsp.toBitVec - 16#64], OutsideCanon out n a 8
  labelsSafe : ∀ i < n, let a := indexed s.regs.rsi i
    OutsidePrefix s n a 4 ∧ OutsideSaves s a 4
  graphSafe : ∀ i < n, ∀ j < n,
    let a := graphRowStart s.regs.rdi.toBitVec (BitVec.ofNat 64 (canonWidth n)) (lab i) +
      BitVec.ofNat 64 (lab j >>> (6 : Nat)).toNat * 8#64
    OutsidePrefix s n a 8 ∧ OutsideSaves s a 8
  canonSafe : ∀ k < n * canonWidth n, let a := canonSlot out.toBitVec k
    OutsidePrefix s n a 8 ∧ OutsideSaves s a 8

private theorem loadSaved (μ : DataMem) (a : BitVec 64) (v : UInt64) :
    Mem.loadInt (Mem.storeInt μ a 8 v.toBitVec.toInt) a 8 = some (v.toNat : Int) := by
  have lim := v.toBitVec.isLt
  change v.toNat < 2^64 at lim
  have take : v.toBitVec.toInt.take 64 = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    change (if 2 * v.toNat < 2^64 then (v.toNat : Int) else (v.toNat : Int) - 2^64).take 64 = _
    split <;> simp only [Int.take]
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  have bytes : Int.toBytes 8 v.toBitVec.toInt = Int.toBytes 8 (v.toNat : Int) := by
    rw [← Int.toBytes_emod 8 v.toBitVec.toInt]
    rw [show 8 * 8 = 64 by decide, take]
  simp only [Mem.storeInt, bytes]
  exact load_store_same _ _ _ _ (by decide) (by omega) (by omega)

private theorem saves_frame (s : MachineData) (μ : DataMem) (a : BitVec 64) (w : Nat)
    (sep : OutsideSaves s a w) :
    Mem.loadInt (Mem.storeInt (Mem.storeInt μ (s.regs.rsp.toBitVec - 8#64) 8
      s.regs.r12.toBitVec.toInt) (s.regs.rsp.toBitVec - 16#64) 8 s.regs.rbx.toBitVec.toInt)
      a w = Mem.loadInt μ a w := by
  rw [load_store_other _ _ _ _ _ _ sep.1, load_store_other _ _ _ _ _ _ sep.2]

private theorem stackSlotSep (sp : BitVec 64) (d : Nat) (lo : 8 ≤ d)
    (hi : d + 8 < 2^64) : ByteDisjoint (sp + BitVec.ofNat 64 d) 8 sp 8 := by
  intro i il j jl eq
  have h : BitVec.ofNat 64 (d + i) = BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    apply (BitVec.add_left_inj sp).mp
    simpa only [BitVec.add_comm sp] using eq
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d+i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] at e
  omega

private theorem minus16Plus8 (sp : BitVec 64) : sp - 16#64 + 8#64 = sp - 8#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem saveSlotSep (sp : BitVec 64) :
    ByteDisjoint (sp - 8#64) 8 (sp - 16#64) 8 := by
  rw [← minus16Plus8]
  exact stackSlotSep _ 8 (by decide) (by decide)

private theorem returnSlotSep (sp : BitVec 64) : ByteDisjoint sp 8 (sp - 16#64) 8 ∧
    ByteDisjoint sp 8 (sp - 8#64) 8 := by
  constructor
  · simpa only [BitVec.sub_add_cancel] using stackSlotSep (sp - 16#64) 16 (by decide) (by decide)
  · simpa only [BitVec.sub_add_cancel] using stackSlotSep (sp - 8#64) 8 (by decide) (by decide)

private theorem ptrSlotSep (sp : BitVec 64) :
    ByteDisjoint (sp + 24#64) 8 (sp - 8#64) 8 := by
  have eq : sp - 8#64 + 32#64 = sp + 24#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [← eq]
  exact stackSlotSep (sp - 8#64) 32 (by decide) (by decide)

/-- Execute the linked discrete-root specialization from its entry through
    RET. The output is read back from caller memory after the ABI is restored. -/
theorem linked_discrete_return (s : MachineData) (n : Nat) (fits : n < 2^31)
    (out : UInt64) (ra : Int64) (lab : Nat → BitVec 32)
    (rows : Nat → Nat → BitVec 64) (im : RoutineImage s n out ra lab rows) :
    At 2 s fun t => t.pc = ra ∧ t.data.regs.rsp = s.regs.rsp + 8 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (∀ i < n, Mem.loadInt t.data.dmem (indexed s.regs.rcx i) 4 = some (i : Int)) ∧
      (∀ f ∈ statsFields n,
        Mem.loadInt t.data.dmem (s.regs.r9.toBitVec + .ofNat 64 f.1) f.2.1 = some f.2.2) ∧
      (∀ i < n, ∀ j < canonWidth n,
        Mem.loadInt t.data.dmem (canonSlot out.toBitVec (i * canonWidth n + j)) 8 =
          some ((machineWord (rows i) lab (64*j) (min 64 (n-64*j))).toNat : Int)) ∧
      (∀ a w, OutsidePrefix s n a w → OutsideSaves s a w → OutsideCanon out n a w →
        Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w) := by
  apply eventually_trans _ _ _ _ (linked_discrete_prefix s n fits im.entry)
  rintro p ⟨pp, pr, pd, po, ps, pf⟩
  have pframe a w (sep : OutsidePrefix s n a w) := pf a w sep.1 sep.2
  let sp := s.regs.rsp.toBitVec
  have mfit : canonWidth n < 2^31 := by unfold canonWidth; omega
  let m := BitVec.ofNat 32 (canonWidth n)
  have mn : m.toNat = canonWidth n := by
    exact Nat.mod_eq_of_lt (by omega)
  have stride : m.signExtend 64 = BitVec.ofNat 64 (canonWidth n) := by
    have msb : m.msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, mn]
      omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, mn]
  have push1 := im.saveR12
  rw [← pframe _ _ (im.stackPrefix _ _ (by simp))] at push1
  have push2 := im.saveB
  rw [← pframe _ _ (im.stackPrefix _ _ (by simp))] at push2
  have argM := im.stride
  rw [← pframe _ _ (im.stackPrefix _ _ (by simp))] at argM
  have argOut := im.output
  rw [← pframe _ _ (im.stackPrefix _ _ (by simp))] at argOut
  have argRet := im.returnAddress
  rw [← pframe _ _ (im.stackPrefix _ _ (by simp))] at argRet
  have saveAddr (x : BitVec 64) : x - 8#64 - 8#64 = x - 16#64 := by rw [BitVec.sub_sub]; rfl
  have outAddr (x : BitVec 64) : x - 8#64 + 32#64 = x + 24#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have prologue := setup_search p.data m out
    (by rw [pr, mn]; exact argM)
    (by rw [pr]; exact push1)
    (by rw [pr]; simp only [outAddr]; rw [load_store_other _ _ _ _ _ _ (ptrSlotSep sp)]; exact argOut)
    (by rw [pr]; simp only [saveAddr]; rw [load_store_other _ _ _ _ _ _ (flipDisjoint (saveSlotSep sp))]; exact push2)
  have pp' : p.pc = exe.addrOf 26 := pp.trans (by decide +kernel)
  apply eventually_trans _ _ _ _ (atPC pp' prologue)
  rintro q ⟨qp, qr, qm, qd⟩
  have qm' : q.data.dmem = Mem.storeInt (Mem.storeInt p.data.dmem (sp - 8#64) 8
      s.regs.r12.toBitVec.toInt) (sp - 16#64) 8 s.regs.rbx.toBitVec.toInt := by
    simpa only [pr, saveAddr] using qm
  have qframe a w (sep : OutsideSaves s a w) :
      Mem.loadInt q.data.dmem a w = Mem.loadInt p.data.dmem a w := by
    rw [qm', saves_frame _ _ _ _ sep]
  have shadow : SearchImage q.data.dmem s.regs.rsi.toBitVec s.regs.rdi.toBitVec out.toBitVec
      (BitVec.ofNat 64 (canonWidth n)) lab rows n := by
    constructor
    · intro i hi
      obtain ⟨hp, hs⟩ := im.labelsSafe i hi
      change Mem.loadInt q.data.dmem (indexed s.regs.rsi i) 4 = _ ∧ _
      rw [qframe _ _ hs, pframe _ _ hp]
      exact im.search.label i hi
    · intro i hi j hj
      obtain ⟨hp, hs⟩ := im.graphSafe i hi j hj
      dsimp only
      rw [qframe _ _ hs, pframe _ _ hp]
      exact im.search.row i hi j hj
    · intro k hk
      obtain ⟨hp, hs⟩ := im.canonSafe k hk
      rw [qframe _ _ hs, pframe _ _ hp]
      exact im.search.slot k hk
    · exact im.search.separate
  have qimage : SearchImage q.data.dmem q.data.regs.rsi.toBitVec q.data.regs.r12.toBitVec
      q.data.regs.rdi.toBitVec q.data.regs.r11.toBitVec lab rows n := by
    rw [qr, pr]
    simpa only [UInt64.toBitVec_ofBitVec, stride] using shadow
  have body := execute_rows q.data lab rows n fits (by rw [qr])
    (by rw [qr, pr]) (qd.trans (pd.trans im.direction)) qimage
  have qp' : q.pc = exe.addrOf 33 := qp.trans (by decide +kernel)
  apply eventually_trans _ _ _ _ (atPC qp' body)
  rintro r ⟨rp, rr, rd, rm, rf, preserved⟩
  have rframe a w (sep : OutsideCanon out n a w) :
      Mem.loadInt r.data.dmem a w = Mem.loadInt q.data.dmem a w := by
    apply rf
    rw [qr]
    exact sep
  have rsp : r.data.regs.rsp = s.regs.rsp - 16 := by rw [rr, qr, pr]
  have rsp0 : r.data.regs.rsp.toBitVec = sp - 16#64 := by rw [rsp, UInt64.toBitVec_sub]; rfl
  have rsp8 : r.data.regs.rsp.toBitVec + 8#64 = sp - 8#64 := by rw [rsp0, minus16Plus8]
  have rsp16 : r.data.regs.rsp.toBitVec + 16#64 = sp := by rw [rsp0, BitVec.sub_add_cancel]
  have restore := restore_return r.data s.regs.rbx s.regs.r12 ra
    (by rw [rsp0, rframe _ _ (im.stackCanon _ (by simp [sp])), qm']; apply loadSaved)
    (by change Mem.loadInt r.data.dmem (r.data.regs.rsp.toBitVec + 8#64) 8 = _
        rw [rsp8, rframe _ _ (im.stackCanon _ (by simp [sp])), qm',
            load_store_other _ _ _ _ _ _ (saveSlotSep sp)]; apply loadSaved)
    (by change Mem.loadInt r.data.dmem (r.data.regs.rsp.toBitVec + 16#64) 8 = _
        rw [rsp16, rframe _ _ (im.stackCanon _ (by simp [sp])), qframe _ _ (returnSlotSep sp)]; exact argRet)
  refine eventually_weaken _ _ _ _ ?_ (atPC rp restore)
  rintro t ⟨tp, tr, tm, td⟩
  refine ⟨tp, ?_, by rw [tr], by rw [tr], ?_, ?_, ?_, ?_,
    td.trans (rd.trans (qd.trans pd)), ?_, ?_, ?_, ?_⟩
  · rw [tr, rsp]
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [tr, preserved.rbp, qr, pr]
  · rw [tr, preserved.r13, qr, pr]
  · rw [tr, preserved.r14, qr, pr]
  · rw [tr, preserved.r15, qr, pr]
  · intro i hi
    have h a w : (∀ k < n * canonWidth n, ByteDisjoint (canonSlot out.toBitVec k) 8 a w) →
        OutsideCanon out n a w := fun sep k hk => flipDisjoint (sep k hk)
    have hc := h _ _ (fun k hk => (im.canonSafe k hk).1.1 i hi)
    have hs : OutsideSaves s (indexed s.regs.rcx i) 4 := by
      exact ⟨flipDisjoint ((im.stackPrefix _ _ (by simp)).1 i hi),
        flipDisjoint ((im.stackPrefix _ _ (by simp)).1 i hi)⟩
    rw [tm, rframe _ _ hc, qframe _ _ hs]
    exact po i hi
  · intro f hf
    have hc : OutsideCanon out n (s.regs.r9.toBitVec + .ofNat 64 f.1) f.2.1 :=
      fun k hk => flipDisjoint ((im.canonSafe k hk).1.2 f hf)
    have hs : OutsideSaves s (s.regs.r9.toBitVec + .ofNat 64 f.1) f.2.1 := by
      exact ⟨flipDisjoint ((im.stackPrefix _ _ (by simp)).2 f hf),
        flipDisjoint ((im.stackPrefix _ _ (by simp)).2 f hf)⟩
    rw [tm, rframe _ _ hc, qframe _ _ hs]
    exact ps f hf
  · intro i hi j hj
    rw [tm, rm, qr]
    exact canonStores_word _ _ _ _ _ 0 i j (Nat.zero_le _) hi hj im.search.separate
  · intro a w hp hs hc
    rw [tm, rframe _ _ hc, qframe _ _ hs, pframe _ _ hp]

end DiscreteMachine
