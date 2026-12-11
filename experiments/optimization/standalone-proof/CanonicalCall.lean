import CanonicalRows
namespace NautyVerified.Standalone.CanonCompare
open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000

private theorem pushNext (k : Nat) (r : Reg64) (s : MachineData) (mapped : canPush s) {P}
    (op : search[k]? = some (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low r .W64)))))))
    (go : Sweep.At search (k+1) (pushed s r) P) : Sweep.At search k s P := by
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

def canonSaved (s : MachineData) := pushed (pushed (pushed s .rbx) .rbp) .r15

def canonRoom (s : MachineData) := canPush s ∧ canPush (pushed s .rbx) ∧ canPush (pushed (pushed s .rbx) .rbp)

def comparison (s : MachineData) (labels canon : UInt64) : MachineData := {canonSaved s with
  regs := {(canonSaved s).regs with rbp := 0, r15 := labels,rdi := canon,r8 := 0}}

theorem enter_comparison (s : MachineData) (labels canon : UInt64) (mode : s.regs.rdi = 0) (room : canonRoom s)
    (lab : Mem.loadInt (canonSaved s).dmem (s.regs.r12.toBitVec + 8#64) 8 = some (labels.toNat : Int))
    (out : Mem.loadInt (canonSaved s).dmem (s.regs.r14.toBitVec + 56#64) 8 = some (canon.toNat : Int)) :
    Sweep.At search 378 s fun t => t.pc = executable.addrOf 386 ∧
      t.data.regs = (comparison s labels canon).regs ∧ t.data.dmem = (canonSaved s).dmem := by
  have mark : search[378]? = some (.label (Sweep.labelAt search 378)) := rfl
  have op382 : search[382]? = some ⸨dir| movl %edi, %ebp ⸩ := rfl
  have op383 : search[383]? = some ⸨dir| movq 8(%r12), %r15 ⸩ := rfl
  have op384 : search[384]? = some ⸨dir| movq 56(%r14), %rdi ⸩ := rfl
  have op385 : search[385]? = some ⸨dir| xorl %r8d, %r8d ⸩ := rfl
  apply step_at mark
  apply pushNext 379 .rbx _ room.1 rfl
  change Sweep.At search 380 (pushed s .rbx) _
  apply pushNext 380 .rbp _ room.2.1 rfl
  change Sweep.At search 381 (pushed (pushed s .rbx) .rbp) _
  apply pushNext 381 .r15 _ room.2.2 rfl
  change Sweep.At search 382 (canonSaved s) _
  apply step_at op382
  apply step_at op383
  sym => kstep 0; tactic =>
    autom_access
    have l : Mem.loadInt (canonSaved s).dmem ((canonSaved s).regs.r12.toBitVec + 8#64) 8 = some (labels.toNat : Int) := lab
    simp only [show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 by rfl,l,Kraken.Effects.All]
    apply step_at op384
    sym => kstep 0; tactic =>
      autom_access
      have o : Mem.loadInt (canonSaved s).dmem ((canonSaved s).regs.r14.toBitVec + 56#64) 8 = some (canon.toNat : Int) := out
      simp only [show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 by rfl,o,Kraken.Effects.All]
      apply step_at op385
      sym => kstep 0; tactic =>
        apply Eventually.done
        refine ⟨rfl,?_,rfl⟩
        simp (config := {zetaDelta := true}) [comparison,canonSaved,pushed,mode]

def returnAddress := executable.addrOf 211

def called (s : MachineData) : MachineData := {s with
  regs := {s.regs with rsp := s.regs.rsp-8}
  dmem := Mem.storeInt s.dmem (s.regs.rsp.toBitVec-8#64) 8 returnAddress.toBitVec.toInt}

structure CallInput (s : MachineData) (ctx : Ctx n) (st : Search n) (graph labels canon : UInt64) (m : Nat) : Prop where
  room : canonRoom s
  labelSlot : Mem.loadInt (canonSaved s).dmem (s.regs.r12.toBitVec + 8#64) 8 = some (labels.toNat : Int)
  canonSlot : Mem.loadInt (canonSaved s).dmem (s.regs.r14.toBitVec + 56#64) 8 = some (canon.toNat : Int)
  img : GraphImage (canonSaved s).dmem s.regs.r12 labels graph canon ctx st.lab (updated ctx st) m
  frame : Frame (comparison s labels canon) s.regs.r15 s.regs.rbp s.regs.rbx returnAddress
  state : ∃ u, Mem.loadInt (canonSaved s).dmem (s.regs.r14.toBitVec + 124#64) 4 = some u

private theorem congr_input (s d : MachineData) (ctx : Ctx n) (st : Search n) (graph labels canon : UInt64) (m : Nat)
    (rg : d.regs = s.regs) (dm : d.dmem = s.dmem) (input : CallInput s ctx st graph labels canon m) :
    CallInput d ctx st graph labels canon m := by
  obtain ⟨room,lab,can,img,frame,state⟩ := input
  constructor
  · simpa only [canonRoom,canPush,pushed,rg,dm] using room
  · simpa only [canonSaved,pushed,rg,dm] using lab
  · simpa only [canonSaved,pushed,rg,dm] using can
  · simpa only [canonSaved,pushed,rg,dm] using img
  · obtain ⟨a,b,c,h⟩ := frame
    constructor
    all_goals first | simpa only [comparison,canonSaved,pushed,rg,dm] using a
                    | simpa only [comparison,canonSaved,pushed,rg,dm] using b
                    | simpa only [comparison,canonSaved,pushed,rg,dm] using c
                    | simpa only [comparison,canonSaved,pushed,rg,dm] using h
  · simpa only [canonSaved,pushed,rg,dm] using state

/-- On a tied comparison with a differing canonical form, execute the linked
caller, the complete canonical comparison routine and its actual RET through
the memory update and classification branch. -/
theorem classify_compare_call (s : MachineData) (ctx : Ctx n) (st : Search n) (level i j m : Nat)
    (graph labels canon : UInt64) (offPath : st.eqlevFirst ≠ level) (tie : st.compCanon = 0) (depth : st.canonlevel ≤ level)
    (nb : n < 2^31) (mb : m < 2^31) (start : 64*j < n) (rowBound : i < n) (wordBound : j < m)
    (width : n ≤ 64*m) (last : 64*(m-1)<n)
    (rows : ∀ k < i, orderedRow ctx st.lab k = (updated ctx st)[k]!)
    (words : ∀ k < j, denseRowWord (orderedRow ctx st.lab i).toNat k = denseRowWord (updated ctx st)[i]!.toNat k)
    (diff : denseRowWord (orderedRow ctx st.lab i).toNat j ≠ denseRowWord (updated ctx st)[i]!.toNat j)
    (perm : Labels n st.lab) (mode : s.regs.rdi = 0)
    (room : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some v)
    (input : CallInput (called s) ctx st graph labels canon m) :
    let less := (denseRowWord (orderedRow ctx st.lab i).toNat j).toNat < (denseRowWord (updated ctx st)[i]!.toNat j).toNat
    let sign : Int := if less then -1 else 1
    let leaf := if less then Generic.Leaf.bad else Generic.Leaf.better i
    Sweep.At search 210 s fun t => t.pc = executable.addrOf (if less then 249 else 245) ∧
      t.data.dmem = Mem.storeInt (canonSaved (called s)).dmem (s.regs.r14.toBitVec + 124#64) 4 sign ∧
      classify ctx level n st = (leaf, {st with canong := updated ctx st, samerows := n, compCanon := sign}) := by
  have call : search[210]? = some (.instr (.regular .W64 .W64
    (.call (.rel (.sub (.label (Sweep.labelAt search 378)) .after_current_instruction))))) := rfl
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 378)) = some 378 := by decide +kernel
  apply eventually_trans _ _ _ _ (Sweep.direct_call s call dest room)
  rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  subst pc
  change d.regs = (called s).regs at rg
  change d.dmem = (called s).dmem at dm
  obtain ⟨saveRoom,labelSlot,canonSlot,img,frame,state⟩ := congr_input (called s) d ctx st graph labels canon m rg dm input
  apply eventually_trans _ _ _ _ (enter_comparison d labels canon (by simpa [rg,called] using mode)
    saveRoom labelSlot canonSlot)
  rintro ⟨e,pc⟩ ⟨loc,re,de⟩
  change pc = _ at loc
  subst pc
  change e.regs = _ at re
  change e.dmem = _ at de
  apply eventually_weaken _ _ _ _ _ (compare_from_row_zero e ctx st level i j m graph canon offPath tie depth nb mb
    start rowBound wordBound width last rows words diff perm (by simp [re,comparison]) (by simp [re,comparison])
    (by simp [re,comparison]) (by simpa only [de,re,comparison,canonSaved,pushed] using img)
    d.regs.r15 d.regs.rbp d.regs.rbx (by
      obtain ⟨a,b,c,h⟩ := frame
      constructor
      all_goals first | simpa only [de,re,comparison] using a | simpa only [de,re,comparison] using b
                      | simpa only [de,re,comparison] using c | simpa only [de,re,comparison,returnAddress] using h)
    (by simpa only [de,re,comparison,canonSaved,pushed] using state))
  intro t h
  simpa only [de,re,comparison,canonSaved,pushed,rg,dm,called] using h

end NautyVerified.Standalone.CanonCompare
