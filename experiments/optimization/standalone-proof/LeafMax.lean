import LeafScatter
namespace NautyVerified.Standalone.LeafScatter
open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000

def maxMemory (s : MachineData) (level peak : Nat) : DataMem :=
  if peak < level then Mem.storeInt s.dmem (s.regs.r14.toBitVec+144#64) 4 (level : Int) else s.dmem

theorem max_update (s : MachineData) (level peak : Nat) (lb : level < 2^31) (pb : peak < 2^31)
    (node : Mem.loadInt s.dmem (s.regs.r13.toBitVec + 8#64) 4 = some (level : Int))
    (height : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 144#64) 4 = some (peak : Int)) :
    Sweep.At search 284 s fun t => t.pc = executable.addrOf 289 ∧
      t.data.regs = {s.regs with rax := .ofNat level} ∧ t.data.dmem = maxMemory s level peak := by
  have l : search[284]? = some (.label (Sweep.labelAt search 284)) := rfl
  have load : search[285]? = some ⸨dir| movl 8(%r13), %eax ⸩ := rfl
  have cmp : search[286]? = some ⸨dir| cmpl %eax, 144(%r14) ⸩ := rfl
  have jge : search[287]? = some (.instr (.regular .W64 .W64 (.jcc .ge (Sweep.labelAt search 289)))) := rfl
  have store : search[288]? = some ⸨dir| movl %eax, 144(%r14) ⸩ := rfl
  have dst : search.findIdx? (·.isLabel (Sweep.labelAt search 289)) = some 289 := by decide +kernel
  have sx (k : Nat) (h : k < 2^31) : (BitVec.ofNat 32 k).toInt = (k : Int) := by
    rw [← BitVec.ofInt_natCast]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have diff : (BitVec.ofNat 32 peak - BitVec.ofNat 32 level).toInt = (peak : Int) - level := by
    rw [BitVec.toInt_sub,sx _ pb,sx _ lb,Int.bmod_eq_of_le] <;> omega
  have sign : (BitVec.ofNat 32 peak - BitVec.ofNat 32 level).msb = decide (peak < level) := by
    rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero, diff]
    have eq : (peak : Int)-level<0 ↔ peak<level := by omega
    simp only [eq]
  have reg : (BitVec.ofNat 32 level).setWidth 64 = BitVec.ofNat 64 level :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  apply step_at l
  apply step_at load
  sym => kstep 0; tactic =>
    autom_access
    simp only [show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 by rfl,node,Kraken.Effects.All]
    apply step_at cmp
    sym => kstep 0; tactic =>
      autom_access
      simp only [show BitVec.ofInt 64 (Int64.toInt 144) = 144#64 by rfl,height,Kraken.Effects.All]
      apply Sweep.branch _ jge dst
      have nat : (OfNat.ofNat level : UInt64).toNat = level := by
        change level % 2^64 = level
        exact Nat.mod_eq_of_lt (by omega)
      have bm : ((peak : Int)-level).bmod 4294967296 = (peak : Int)-level := by
        apply Int.bmod_eq_of_le <;> omega
      simp (config := {zetaDelta := true}) [CondCode.interp,reg,nat,sx _ pb,sx _ lb,sign,diff,bm]
      by_cases h : peak < level
      · simp only [h,decide_true,show ¬level ≤ peak by omega,ite_false,ite_true]
        apply step_at store
        sym => kstep 0; tactic =>
          autom_access
          simp (config := {zetaDelta := true}) [height,maxMemory,h,sx _ lb,reg]
          exact Eventually.done _ ⟨rfl,rfl,rfl⟩
      · simp [h,show level ≤ peak by omega,maxMemory]
        exact Eventually.done _ ⟨rfl,rfl,rfl⟩

def maxCalled (s : MachineData) (next : Nat) : MachineData := {s with
  regs := {s.regs with rsp := s.regs.rsp-8}
  dmem := Mem.storeInt s.dmem (s.regs.rsp.toBitVec-8#64) 8 (executable.addrOf next).toBitVec.toInt}

theorem max_call (s : MachineData) (k level peak : Nat) (lb : level < 2^31) (pb : peak < 2^31)
    (call : search[k]? = some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label (Sweep.labelAt search 284)) .after_current_instruction))))))
    (room : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec-8#64) 8 = some v)
    (node : Mem.loadInt (maxCalled s (k+1)).dmem (s.regs.r13.toBitVec+8#64) 4 = some (level : Int))
    (height : Mem.loadInt (maxCalled s (k+1)).dmem (s.regs.r14.toBitVec+144#64) 4 = some (peak : Int))
    (ret : Mem.loadInt (maxMemory (maxCalled s (k+1)) level peak) (s.regs.rsp.toBitVec-8#64) 8 =
      some ((executable.addrOf (k+1)).toBitVec.toNat : Int)) :
    Sweep.At search k s fun t => t.pc = executable.addrOf (k+1) ∧
      t.data.regs = {s.regs with rax := .ofNat level} ∧ t.data.dmem = maxMemory (maxCalled s (k+1)) level peak := by
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 284)) = some 284 := by decide +kernel
  apply eventually_trans _ _ _ _ (Sweep.direct_call s call dest room)
  rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  subst pc
  change d.regs = (maxCalled s (k+1)).regs at rg
  change d.dmem = (maxCalled s (k+1)).dmem at dm
  apply eventually_trans _ _ _ _ (max_update d level peak lb pb
    (by simpa only [dm,rg,maxCalled] using node) (by simpa only [dm,rg,maxCalled] using height))
  rintro ⟨e,pc⟩ ⟨loc,re,de⟩
  change pc = _ at loc
  subst pc
  change e.regs = _ at re
  change e.dmem = _ at de
  have safe : Mem.loadInt e.dmem e.regs.rsp.toBitVec 8 = some ((executable.addrOf (k+1)).toBitVec.toNat : Int) := by
    simpa only [de,re,maxMemory,rg,dm,maxCalled,UInt64.toBitVec_sub,show (8:UInt64).toBitVec = 8#64 by rfl] using ret
  have lbl : search[289]? = some (.label (Sweep.labelAt search 289)) := rfl
  have op : search[290]? = some ⸨dir| retq ⸩ := rfl
  apply step_at lbl
  apply step_at op
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load,Kraken.Effects.All_require_read_access,Width.bytes,
      safe,Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat,Width.bits,BitVec.setWidth_eq]
    apply Eventually.done
    refine ⟨by simp,?_,?_⟩
    · simp [re,rg,maxCalled]
    · simpa only [de,maxMemory,dm,rg,maxCalled]

end NautyVerified.Standalone.LeafScatter
