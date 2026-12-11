import LeafClassify
import NautyVerified.Spec.WordCmp
import NautyVerified.Spec.Testcanlab

namespace NautyVerified.Standalone.CanonCompare
open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty NautyVerified.Spec
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem noBorrow (x y : BitVec 64) :
    ((x-y).unsigned = x.unsigned - y.unsigned) ↔ y.toNat ≤ x.toNat := by
  have := x.isLt
  have := y.isLt
  simp only [BitVec.unsigned, BitVec.toNat_sub]
  omega

theorem compare_word (s : MachineData) (x y : BitVec 64)
    (got : s.regs.rbx.toBitVec = x)
    (read : Mem.loadInt s.dmem s.regs.rdi.toBitVec 8 = some (y.toNat : Int)) :
    Sweep.At search 419 s fun t =>
      t.pc = executable.addrOf (if x.toNat < y.toNat then 433 else if y.toNat < x.toNat then 436 else 423) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  have label : search[419]? = some (.label (Sweep.labelAt search 419)) := rfl
  have cmp : search[420]? = some ⸨dir| cmpq (%rdi), %rbx ⸩ := rfl
  have jb : search[421]? = some (.instr (.regular .W64 .W64 (.jcc .b (Sweep.labelAt search 433)))) := rfl
  have ja : search[422]? = some (.instr (.regular .W64 .W64 (.jcc .a (Sweep.labelAt search 436)))) := rfl
  have dl : search.findIdx? (·.isLabel (Sweep.labelAt search 433)) = some 433 := by decide +kernel
  have dg : search.findIdx? (·.isLabel (Sweep.labelAt search 436)) = some 436 := by decide +kernel
  apply step_at label
  apply step_at cmp
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
       BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, Int64.reduceToInt,
       BitVec.ofInt_ofNat, show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero, MachineData.load,
       Kraken.Effects.All_require_read_access, read, Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
    apply Sweep.branch _ jb dl
    simp (config := {zetaDelta := true}) [CondCode.interp,got,noBorrow]
    by_cases lt : x.toNat < y.toNat
    · simp [lt, Nat.not_le.mpr lt]
      exact Eventually.done _ ⟨rfl,rfl,rfl⟩
    · simp [lt, Nat.le_of_not_lt lt]
      apply Sweep.branch _ ja dg
      apply Eventually.done
      refine ⟨?_,rfl,rfl⟩
      simp (config := {zetaDelta := true}) [CondCode.interp,got,noBorrow, Nat.le_of_not_lt lt]
      by_cases eq : x = y
      · subst y
        simp
        rfl
      · have gt : y.toNat < x.toNat := by
          have ne : x.toNat ≠ y.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
          omega
        have z : x - y ≠ 0#64 := by
          intro h
          apply eq
          simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using congrArg (· + y) h
        simp only [gt,z,ite_false,ite_true]
        rfl


private theorem jump (s : MachineData) (k dest : Nat) {P}
    (op : search[k]? = some (.instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label (Sweep.labelAt search dest)) .after_current_instruction))))))
    (idx : search.findIdx? (·.isLabel (Sweep.labelAt search dest)) = some dest)
    (go : Sweep.At search dest s P) : Sweep.At search k s P := by
  apply step_at op
  letI := search.toExecutable.labels
  have target : Kraken.label! (Sweep.labelAt search dest) = search.toExecutable.addrOf dest :=
    Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf idx)
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Kraken.Effects.All, Int64.ofBitVec_toBitVec]
  rw [Int64.add_comm, Int64.sub_add_cancel, target]
  exact go

private theorem pop (k : Nat) (r : Reg64) (s : MachineData) (v : UInt64) {P}
    (read : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (v.toNat : Int))
    (op : search[k]? = some (.instr (.regular .W64 .W64 (.pop (.reg (.low r .W64))))))
    (go : Sweep.At search (k+1) (popped s r v) P) : Sweep.At search k s P := by
  apply step_at op
  change (Kraken.require_access .require_read_access _ 8 _).All _
  rw [Kraken.Effects.All_require_read_access]
  change Mem.loadInt s.dmem (s.regs.get64 .rsp) Width.W64.bytes = some (v.toNat : Int) at read
  rw [read]
  have cv : BitVec.ofInt 64 (v.toNat : Int) = v.toBitVec := by
    change BitVec.ofNat 64 v.toNat = v.toBitVec
    simp
  simp only [cv, Kraken.Effects.All]
  exact go

structure Frame (s : MachineData) (v15 bp bx : UInt64) (ra : Int64) : Prop where
  a : loadSaved s.dmem s.regs.rsp v15
  b : loadSaved s.dmem (s.regs.rsp+8) bp
  c : loadSaved s.dmem (s.regs.rsp+8+8) bx
  d : Mem.loadInt s.dmem (s.regs.rsp+8+8+8).toBitVec 8 = some (ra.toBitVec.toNat : Int)

private theorem restore (s : MachineData) (v15 bp bx : UInt64) (ra : Int64)
    (f : Frame s v15 bp bx ra) :
    Sweep.At search 438 s fun t => t.pc = ra ∧ t.data.regs =
      {s.regs with rsp := s.regs.rsp+8+8+8+8, r15 := v15, rbp := bp, rbx := bx} ∧ t.data.dmem = s.dmem := by
  have label : search[438]? = some (.label (Sweep.labelAt search 438)) := rfl
  have ret : search[442]? = some ⸨dir| retq ⸩ := rfl
  apply step_at label
  let s1 := {s with regs := {s.regs with rsp := s.regs.rsp+8, r15 := v15}}
  let s2 := {s1 with regs := {s1.regs with rsp := s1.regs.rsp+8, rbp := bp}}
  let s3 := {s2 with regs := {s2.regs with rsp := s2.regs.rsp+8, rbx := bx}}
  apply pop 439 .r15 s v15 f.a rfl
  change Sweep.At search 440 s1 _
  apply pop 440 .rbp s1 bp f.b rfl
  change Sweep.At search 441 s2 _
  apply pop 441 .rbx s2 bx f.c rfl
  change Sweep.At search 442 s3 _
  apply step_at ret
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [MachineData.load, Kraken.Effects.All_require_read_access,
      Width.bytes, Width.bits, BitVec.setWidth_eq, s3,s2,s1, f.d,
      Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat, UInt64.ofBitVec_toBitVec]
    exact Eventually.done _ ⟨by simp, rfl, rfl⟩

/-- The first mismatching dense word determines the comparison result returned
by the linked canonical graph routine, including its register restores and RET. -/
theorem mismatch_return (s : MachineData) (x y : BitVec 64) (v15 bp bx : UInt64) (ra : Int64)
    (got : s.regs.rbx.toBitVec = x)
    (read : Mem.loadInt s.dmem s.regs.rdi.toBitVec 8 = some (y.toNat : Int))
    (neq : x ≠ y) (f : Frame s v15 bp bx ra) :
    Sweep.At search 419 s fun t => t.pc = ra ∧ t.data.regs = {s.regs with
      rsp := s.regs.rsp+8+8+8+8, r15 := v15, rbp := bp, rbx := bx,
      rax := if x.toNat < y.toNat then 4294967295 else 1} ∧ t.data.dmem = s.dmem := by
  apply eventually_trans _ _ _ _ (compare_word s x y got read)
  rintro ⟨e,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  change e.regs = s.regs at rg
  change e.dmem = s.dmem at dm
  subst pc
  have less : search[433]? = some (.label (Sweep.labelAt search 433)) := rfl
  have more : search[436]? = some (.label (Sweep.labelAt search 436)) := rfl
  have neg : search[434]? = some ⸨dir| movl $4294967295, %eax ⸩ := rfl
  have pos : search[437]? = some ⸨dir| movl $1, %eax ⸩ := rfl
  have idx : search.findIdx? (·.isLabel (Sweep.labelAt search 438)) = some 438 := by decide +kernel
  by_cases lt : x.toNat < y.toNat
  · simp only [lt,ite_true]
    apply step_at less
    apply step_at neg
    sym => kstep 0; tactic =>
      apply jump _ 435 438 rfl idx
      apply eventually_weaken _ _ _ _ _
        (restore {e with regs := {e.regs with rax := _}} v15 bp bx ra (by
          obtain ⟨a,b,c,d⟩ := f
          constructor
          · simpa only [rg,dm] using a
          · simpa only [rg,dm] using b
          · simpa only [rg,dm] using c
          · simpa only [rg,dm] using d))
      rintro t ⟨ret,regs,mem⟩
      exact ⟨ret,by simpa (config := {zetaDelta := true}) [rg] using regs, mem.trans dm⟩
  · have gt : y.toNat < x.toNat := by
      have ne : x.toNat ≠ y.toNat := fun h => neq (BitVec.eq_of_toNat_eq h)
      omega
    simp only [lt,gt,ite_false,ite_true]
    apply step_at more
    apply step_at pos
    sym => kstep 0; tactic =>
      apply eventually_weaken _ _ _ _ _
        (restore {e with regs := {e.regs with rax := _}} v15 bp bx ra (by
          obtain ⟨a,b,c,d⟩ := f
          constructor
          · simpa only [rg,dm] using a
          · simpa only [rg,dm] using b
          · simpa only [rg,dm] using c
          · simpa only [rg,dm] using d))
      rintro t ⟨ret,regs,mem⟩
      exact ⟨ret,by simpa (config := {zetaDelta := true}) [rg] using regs, mem.trans dm⟩

theorem save_sign (s : MachineData) (less : Bool)
    (sign : s.regs.rax = if less then 4294967295 else 1)
    (slot : ∃ u, Mem.loadInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 = some u) :
    Sweep.At search 211 s fun t => t.pc = executable.addrOf (if less then 249 else 245) ∧
      t.data.regs = s.regs ∧ t.data.dmem = Mem.storeInt s.dmem (s.regs.r14.toBitVec + 124#64) 4
        (if less then -1 else 1) := by
  have l1 : search[211]? = some (.label (Sweep.labelAt search 211)) := rfl
  have st : search[212]? = some ⸨dir| movl %eax, 124(%r14) ⸩ := rfl
  have l2 : search[213]? = some (.label (Sweep.labelAt search 213)) := rfl
  have tst : search[214]? = some ⸨dir| testl %eax, %eax ⸩ := rfl
  have jl : search[215]? = some (.instr (.regular .W64 .W64 (.jcc .l (Sweep.labelAt search 249)))) := rfl
  have jg : search[216]? = some (.instr (.regular .W64 .W64 (.jcc .g (Sweep.labelAt search 245)))) := rfl
  have dl : search.findIdx? (·.isLabel (Sweep.labelAt search 249)) = some 249 := by decide +kernel
  have dg : search.findIdx? (·.isLabel (Sweep.labelAt search 245)) = some 245 := by decide +kernel
  obtain ⟨u,h⟩ := slot
  apply step_at l1
  apply step_at st
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
       BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, Int64.reduceToInt,
       BitVec.ofInt_ofNat, BitVec.add_zero, MachineData.store,
       Kraken.Effects.All_require_write_access, h, Kraken.Effects.All]
    apply step_at l2
    apply step_at tst
    sym => kstep 0; tactic =>
      apply Sweep.branch _ jl dl
      cases less <;> simp (config := {zetaDelta := true}) [CondCode.interp, sign]
      · apply Sweep.branch _ jg dg
        apply Eventually.done
        exact ⟨by rfl,rfl,rfl⟩
      · exact Eventually.done _ ⟨rfl,rfl,rfl⟩

theorem testcanlab_first (ctx : Ctx n) (canong : Array (VSet n)) (lab : Array Nat) (i : Nat)
    (hi : i < n) (row : Nat → Ordering)
    (image : ∀ j, row j = (ctx.g[lab[j]!]!.permset (invPerm lab)).rowCmp canong[j]!)
    (prev : ∀ j < i, row j = .eq) (neq : row i ≠ .eq) :
    testcanlab ctx canong lab = (if row i = .lt then -1 else 1,i) := by
  rw [testcanlab_eq,List.range_eq_range']
  have go (fuel j : Nat) (size : j+fuel=n) (bound : j ≤ i) :
      tclGo ctx canong lab (List.range' j fuel) = (if row i = .lt then -1 else 1,i) := by
    induction fuel generalizing j with
    | zero => omega
    | succ k ih =>
      rw [List.range'_succ, tclGo, ← image]
      by_cases h : j=i
      · subst j
        cases e : row i <;> simp_all
      · rw [prev j (by omega)]
        exact ih (j+1) (by omega) (by omega)
  exact go n 0 (by omega) (by omega)

theorem row_first_word (ws wt : Nat → BitVec 64) (candidate stored : VSet n) (m j : Nat)
    (left : SetRep ws m candidate) (right : SetRep wt m stored)
    (prev : ∀ k < j, ws k = wt k) (inside : j < m) (neq : ws j ≠ wt j) :
    candidate.rowCmp stored = (if (ws j).toNat < (wt j).toNat then .lt else .gt) := by
  rw [← wordScan_eq left right (m-j-1+1) j (by omega) prev, wordScan]
  by_cases lt : (ws j).toNat < (wt j).toNat
  · simp [lt]
  · have ne : (ws j).toNat ≠ (wt j).toNat := fun e => neq (BitVec.eq_of_toNat_eq e)
    simp [lt,show (wt j).toNat < (ws j).toNat by omega]

def orderedRow (ctx : Ctx n) (lab : Array Nat) (i : Nat) :=
  ctx.g[lab[i]!]!.permset (invPerm lab)

def updated (ctx : Ctx n) (st : Search n) :=
  updatecan ctx st.canong st.canonlab st.samerows

/-- At the first differing row and word, the canonical comparison routine
returns through its real stack, records compCanon, and branches to the leaf
case selected by HexGraphIso's classify on a tied canonical path. -/
theorem mismatch_classification (s : MachineData) (ctx : Ctx n) (st : Search n) (level i j m : Nat)
    (offPath : st.eqlevFirst ≠ level) (tie : st.compCanon = 0) (depth : st.canonlevel ≤ level)
    (rowBound : i < n) (wordBound : j < m) (candidate canonical : Nat → BitVec 64)
    (rows : ∀ k < i, (orderedRow ctx st.lab k).rowCmp (updated ctx st)[k]! = .eq)
    (left : SetRep candidate m (orderedRow ctx st.lab i)) (right : SetRep canonical m (updated ctx st)[i]!)
    (equalWords : ∀ k < j, candidate k = canonical k) (diff : candidate j ≠ canonical j)
    (val : s.regs.rbx.toBitVec = candidate j)
    (read : Mem.loadInt s.dmem s.regs.rdi.toBitVec 8 = some ((canonical j).toNat : Int))
    (v15 bp bx : UInt64) (frame : Frame s v15 bp bx (executable.addrOf 211))
    (slot : ∃ u, Mem.loadInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 = some u) :
    let less := (candidate j).toNat < (canonical j).toNat
    let sign : Int := if less then -1 else 1
    let leaf := if less then Generic.Leaf.bad else Generic.Leaf.better i
    Sweep.At search 419 s fun t => t.pc = executable.addrOf (if less then 249 else 245) ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 sign ∧
      classify ctx level n st = (leaf, {st with canong := updated ctx st, samerows := n, compCanon := sign}) := by
  dsimp only
  let row k := (orderedRow ctx st.lab k).rowCmp (updated ctx st)[k]!
  have ord : row i = _ := row_first_word candidate canonical _ _ m j left right equalWords wordBound diff
  have test := testcanlab_first ctx (updated ctx st) st.lab i rowBound row (fun _ => rfl) rows
    (by rw [ord]; split <;> decide)
  apply eventually_trans _ _ _ _ (mismatch_return s _ _ v15 bp bx _ val read diff frame)
  rintro ⟨e,pc⟩ ⟨where_,rg,dm⟩
  change pc = _ at where_
  subst pc
  change e.regs = _ at rg
  change e.dmem = _ at dm
  let less := decide ((candidate j).toNat < (canonical j).toNat)
  apply eventually_weaken _ _ _ _ _ (save_sign e less (by simp [rg,less]) (by simpa only [dm,rg] using slot))
  rintro t ⟨target,regs,memory⟩
  refine ⟨by simpa [less] using target,by simpa [less,rg,dm] using memory,?_⟩
  have skip : ¬level < st.canonlevel := by omega
  by_cases h : (candidate j).toNat < (canonical j).toNat <;>
    simp [h] at ord ⊢ <;>
    simp only [ord] at test <;>
    simp [updated] at test <;> simp [classify,updated,skip,offPath,tie,test]

end NautyVerified.Standalone.CanonCompare
