import Leaf
import Kraken.Tactics

namespace KrakenPilot

inductive Build | speed | size

def caller : Build → Program
  | .speed => progO2.take 70
  | .size => progOs.take 70

abbrev program (b : Build) := caller b ++ leaf

theorem speedProgram : program .speed = progO2 := rfl
theorem sizeProgram : program .size = progOs := rfl

variable {b : Build} [layout : Kraken.WellFormedLayout (program b)]

abbrev exe (b : Build) [Kraken.WellFormedLayout (program b)] := (program b).toExecutable

abbrev runAt (b : Build) [Kraken.WellFormedLayout (program b)] (pc : Nat)
    (s : MachineData) (post : MachineState → Prop) :=
  Eventually (step1 (exe b)) post ⟨s, (exe b).addrOf pc⟩

private theorem leafEntry (b : Build) [layout : Kraken.WellFormedLayout (program b)] :
    letI := layout.drop (caller b)
    leaf.toExecutable.addrOf 0 = (exe b).addrOf 70 := by
  letI := layout.drop (caller b)
  have little := Kraken.label?_eq_some_addrOf (p := leaf) (k := 0) (lbl := "nextelement") rfl
  have full := Kraken.labels_append_right_subset (caller b) leaf "nextelement" _ little
  have big : (program b).findIdx? (·.isLabel "nextelement") = some 70 := by cases b <;> rfl
  rw [Kraken.label?_eq_some_addrOf big] at full
  exact (Option.some.inj full).symm

private theorem stepCall (s : MachineData) (allocated : (Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome)
    (post : MachineState → Prop) :
    let slot := s.regs.rsp.toBitVec - 8
    let ra := (exe b).addrOf 36
    let mem := Mem.storeInt s.dmem slot 8 ra.toBitVec.toInt
    runAt b 70 {s with regs := {s.regs with rsp := s.regs.rsp - 8}, dmem := mem} post →
      runAt b 35 s post := by
  dsimp only
  intro resume
  have hd : (program b)[35]? = progO2[35]? := by cases b <;> rfl
  apply step_at (d := progO2[35]) hd
  letI := (exe b).labels
  have entry : (program b).findIdx? (·.isLabel "nextelement") = some 70 := by cases b <;> rfl
  have destination := Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf entry)
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp allocated
  change (Kraken.require_access .require_write_access _ 8 _).All _
  rw [Kraken.Effects.All_require_write_access]
  change Mem.loadInt s.dmem (s.regs.get64 .rsp - Width.W64.bytesv) Width.W64.bytes = some old at hold
  rw [hold]
  simp only [Kraken.Effects.All, ConstExpr.interp!, destination, Int64.add_sub_cancel_left,
    Int64.ofBitVec_toBitVec]
  exact resume

private theorem loadStoredBytes (mem : DataMem) (addr : BitVec 64) (bs : List UInt8)
    (len : bs.length ≤ 2^64) : (Mem.storeBytes mem addr bs).loadBytes addr bs.length = some bs := by
  unfold Mem.loadBytes
  have get (i : Nat) (hi : i < bs.length) :
      (Mem.storeBytes mem addr bs).get? (addr + BitVec.ofNat 64 i) = some bs[i] := by
    change (mem ∪ bs.At addr)[addr + BitVec.ofNat 64 i]? = _
    have h := get?_At_idx bs addr i (by omega) len
    rw [Std.ExtHashMap.get?_eq_getElem?] at h
    rw [Std.ExtHashMap.getElem?_union, h,
      List.getElem?_eq_getElem hi]
    rfl
  rw [show (List.range bs.length).map (fun i => (Mem.storeBytes mem addr bs).get? (addr + .ofNat 64 i))
      = bs.map some by
    apply List.ext_getElem <;> simp
    intro i hi _
    exact get i hi]
  simpa using (List.mapM_pure (m := Option) (f := id) (l := bs))

def callMem (b : Build) [Kraken.WellFormedLayout (program b)] (t : MachineData) : DataMem :=
  Mem.storeInt t.dmem (t.regs.rsp.toBitVec - 8) 8 ((exe b).addrOf 36).toBitVec.toInt

private theorem returnSlot (t : MachineData) :
    Mem.loadInt (callMem b t) (t.regs.rsp.toBitVec - 8) 8 =
      some (((exe b).addrOf 36).toBitVec.toNat : Int) := by
  unfold Mem.loadInt callMem Mem.storeInt
  let r := ((exe b).addrOf 36).toBitVec
  have len := Int.toBytes_length 8 r.toInt
  have read := loadStoredBytes t.dmem (t.regs.rsp.toBitVec - 8) (Int.toBytes 8 r.toInt)
    (by rw [len]; decide)
  rw [len] at read
  rw [read]
  simp only [Option.map_some, Option.some.injEq, ofBytes_toBytes]
  change r.toInt % 18446744073709551616 = (r.toNat : Int)
  have := r.isLt
  simp only [BitVec.toInt_eq_msb_cond]
  split <;> omega

open NautyVerified.Proofs.Nextelement in
theorem call_nextelement (t : MachineData) (ws : Nat → BitVec 64) (m : Nat) (pos : Int)
    (hm : 0 < m) (bound : 64*m < 2^31) (lo : -1 ≤ pos) (hi : pos < 64*m)
    (count : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (arg : (t.regs.rdx.toBitVec.setWidth 32).toInt = pos)
    (stack : (Mem.loadInt t.dmem (t.regs.rsp.toBitVec - 8) 8).isSome)
    (words : ∀ j < m, Mem.loadInt (callMem b t) (t.regs.rdi.toBitVec + BitVec.ofNat 64 j * 8) 8 =
      some ((ws j).toNat : Int)) :
    runAt b 35 t (fun st => st.pc = (exe b).addrOf 36 ∧
      ∃ r, NextSpec ws m pos r ∧ st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 r ∧
        st.data.regs.rsp = t.regs.rsp ∧ st.data.dmem = callMem b t ∧ st.data.df = t.df ∧
        st.data.regs.rbx = t.regs.rbx ∧ st.data.regs.rbp = t.regs.rbp ∧
        st.data.regs.r12 = t.regs.r12 ∧ st.data.regs.r13 = t.regs.r13 ∧
        st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15) := by
  apply stepCall t stack
  letI := layout.drop (caller b)
  let entry := {t with regs := {t.regs with rsp := t.regs.rsp - 8}, dmem := callMem b t}
  have h := nextelement_correct ((exe b).addrOf 36) ws m pos hm bound lo hi
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl] at h
  have run := h entry ⟨count, arg, words, returnSlot t⟩
  apply Eventually.append_right
  · decide +kernel
  · rw [← leafEntry b]
    apply eventually_weaken _ _ _ _ _ run
    rintro ⟨u, pc⟩ ⟨rfl, r, spec, ret⟩
    refine ⟨rfl, r, spec, ret.value, ?_, ret.mem, ret.df, ret.saved⟩
    simpa [entry] using ret.sp

#print axioms call_nextelement

end KrakenPilot
