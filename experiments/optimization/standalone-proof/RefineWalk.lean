import RefineController
import HexGraphIso.Nauty.Spec.Achieved

namespace NautyVerified.Standalone.RefineWalk
open Hex.GraphIso.Nauty Std Kraken.X64.Parser RefineController
local instance : Kraken.WellFormedLayout (splitProgram ++ refineProgram) := splitRefineLayout
set_option maxRecDepth 12000

/-- Partition and label bounds required to read every cell end in a pass. -/
structure NativePartition (level : Nat) (st : RefineSt n) : Prop where
  labels : st.lab.size = n
  size : st.ptn.size = n
  closed : st.ptn[n-1]! ≤ level
  fits : ∀ j < n, st.ptn[j]! < 2^31

theorem NativePartition.step {ctx : Ctx n} {level i : Nat} {st : RefineSt n}
    (h : NativePartition level st) (lev : level < 2^31) :
    NativePartition level (refineStep ctx level i st) := by
  have current : RefInv level st.lab st.ptn st := ⟨rfl,rfl,fun _ h => h,cellsPerm_refl _ _ _⟩
  have next := refInv_refineStep (ctx := ctx) (split1 := i) current (by rw [h.size]; exact Nat.le_refl _) (h.labels.trans h.size.symm)
    (by rw [h.size];exact h.closed)
  refine ⟨next.labSize.trans h.labels,next.ptnSize.trans h.size,next.grow _ h.closed,?_⟩
  intro j jb
  rcases ptn_refineStep_vals ctx level i st j with eq | eq
  · rw [eq]; exact h.fits _ jb
  · rw [eq]; exact lev

theorem NativePartition.closes {st : RefineSt n} (h : NativePartition level st) (ib : i < n) :
    ∃ j, i ≤ j ∧ j < st.ptn.size ∧ st.ptn[j]! ≤ level :=
  ⟨n-1,by omega,by rw [h.size];omega,h.closed⟩

private def localSlot (s : MachineData) (off : Int) := s.regs.rbp.toBitVec + BitVec.ofInt 64 off

private theorem borrow (x y : BitVec 32) :
    ((x-y).unsigned != x.unsigned - y.unsigned) = decide (x.toNat < y.toNat) := by
  by_cases h : x.toNat < y.toNat
  · have ne : (x-y).unsigned ≠ x.unsigned - y.unsigned := by unfold BitVec.unsigned;omega
    simp [h,ne]
  · have le : y ≤ x := by rw [BitVec.le_def];omega
    have eq : (x-y).unsigned = x.unsigned - y.unsigned := by
      unfold BitVec.unsigned
      rw [BitVec.toNat_sub_of_le le]
      omega
    simp [h,eq]

private theorem cell_guard (s : MachineData) (n i : Nat)
    (atI : Mem.loadInt s.dmem (localSlot s (-84)) 4 = some (i : Int))
    (sz : s.regs.r15 = .ofNat n) (fit : n < 2^32) (ib : i < 2^32) :
    NontrivialAt 130 s fun t => t.pc = nontrivialExe.addrOf (if i<n then 134 else 55) ∧
      t.data.regs = {s.regs with rdx := .ofNat i} ∧ t.data.dmem = s.dmem := by
  unfold localSlot at atI
  apply step_at (p := splitProgram ++ refineProgram) (k := 130) (d := .label "L190") rfl
  change NontrivialAt 131 s _
  unfold NontrivialAt
  sym => kstep 1; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
      show BitVec.ofInt 64 0 = 0#64 by rfl, show (-84 : Int64).toInt = -84 by decide,
      MachineData.load, Kraken.Effects.All_require_read_access, atI,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All, Nat.shiftRight_zero]
    sym => kstep 1; tactic =>
      apply nontrivialBranch (k := 133) (cc := .ae) (label := "La3") _ rfl (dest := 55) rfl
      apply Eventually.done
      refine ⟨?_,?_,rfl⟩
      · simp (config := {zetaDelta := true}) [CondCode.interp,sz,borrow,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : n<2^64),Nat.mod_eq_of_lt ib,Nat.mod_eq_of_lt fit,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
        by_cases h : i<n <;> simp [h,show (n≤i) ↔ ¬i<n by omega]
      · simp (config := {zetaDelta := true}) [BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) ib]
        rfl

private theorem cell_inputs (s : MachineData) (i level : Nat)
    (ix : s.regs.rdx = .ofNat i) (ib : i < 2^32) (lev : level < 2^32)
    (levAt : Mem.loadInt s.dmem (localSlot s (-68)) 4 = some (level : Int)) :
    NontrivialAt 134 s fun t => t.pc = nontrivialExe.addrOf 136 ∧
      t.data.regs = {s.regs with rcx := .ofNat i,rax := .ofNat level} ∧ t.data.dmem = s.dmem := by
  unfold localSlot at levAt
  unfold NontrivialAt
  sym => kstep 2; tactic =>
    simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, BitVec.add_zero,
      show BitVec.ofInt 64 0 = 0#64 by rfl, show (-68 : Int64).toInt = -68 by decide,
      MachineData.load, Kraken.Effects.All_require_read_access, levAt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, Kraken.Effects.All, Nat.shiftRight_zero]
    apply Eventually.done
    refine ⟨rfl,?_,rfl⟩
    simp (config := {zetaDelta := true}) [ix,Nat.mod_eq_of_lt (by omega : i < 2^64),
      BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) ib,
      BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) lev]
    exact ⟨rfl,rfl⟩

/-- Decode the next real cell from native memory, including the return to the picker at the end. -/
theorem next_cell (s : MachineData) (st : RefineSt n) (level i : Nat)
    (part : NativePartition level st) (lev : level < 2^31) (fit : n < 2^31) (ib : i ≤ n)
    (atI : Mem.loadInt s.dmem (localSlot s (-84)) 4 = some (i : Int))
    (levAt : Mem.loadInt s.dmem (localSlot s (-68)) 4 = some (level : Int))
    (sz : s.regs.r15 = .ofNat n) (image : LabelsAt s.dmem s.regs.r12.toBitVec st.ptn) :
    NontrivialAt 130 s fun t => t.data.dmem = s.dmem ∧
      if i < n then t.pc = nontrivialExe.addrOf 141 ∧ t.data.regs =
        {s.regs with rdx := .ofNat i,rax := .ofNat level,rcx := .ofNat (cellEnd st.ptn level i)}
      else t.pc = nontrivialExe.addrOf 55 ∧ t.data.regs = {s.regs with rdx := .ofNat i} := by
  apply eventually_trans _ _ _ _ (cell_guard s n i atI sz (by omega) (by omega))
  rintro ⟨b,pc⟩ ⟨loc,br,bm⟩
  dsimp only at loc br bm
  by_cases more : i<n
  · simp only [more,ite_true] at loc ⊢
    subst pc
    apply eventually_trans _ _ _ _ (cell_inputs b i level (by rw [br]) (by omega) (by omega)
      (by unfold localSlot at levAt ⊢;rw [bm,br];exact levAt))
    rintro ⟨c,pc⟩ ⟨loc,cr,cm⟩
    dsimp only at loc cr cm
    subst pc
    apply eventually_weaken _ _ _ _ _ (RefineEnd.linked_cell_end c st.ptn level i
      (by rw [part.size];exact fit) lev (by rw [part.size];exact part.fits) (part.closes more)
      (by rw [cr]) (by rw [cr];simp [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : level<2^64)])
      (by rw [cm,bm,cr,br];exact image))
    rintro t ⟨pc,reg,mem⟩
    exact ⟨mem.trans (cm.trans bm),pc,by rw [reg,cr,br]⟩
  · simp only [more,ite_false] at loc ⊢
    apply Eventually.done
    exact ⟨bm,loc,br⟩


private theorem suffix_end (p q : Array Nat) (level i : Nat) (sz : p.size = q.size)
    (suffix : ∀ j, i ≤ j → p[j]! = q[j]!) : cellEnd p level i = cellEnd q level i := by
  have eq (fuel k : Nat) (start : i≤k) : cellEnd.go p level fuel k = cellEnd.go q level fuel k := by
    induction fuel generalizing k with
    | zero => rfl
    | succ fuel ih =>
      rw [cellEnd.go,cellEnd.go,suffix k start]
      split <;> first | exact ih _ (by omega) | rfl
  unfold cellEnd
  rw [sz]
  exact eq _ _ (Nat.le_refl i)

/-- A per-cell body starts after decoding the current boundary. It updates the prefix
    through that boundary and establishes the machine cursor for the following cell. -/
theorem cells_of_body (o : Objects) (level : Nat) (initial : RefineSt o.n)
    (update : Nat → Nat → RefineSt o.n → RefineSt o.n)
    (valid : RefineSt o.n → Prop) (vinit : valid initial)
    (layout : MachineData → RefineSt o.n → Prop)
    (unchanged : ∀ s t st, Picker.preserved t.regs = Picker.preserved s.regs →
      t.dmem = s.dmem → layout s st → layout t st)
    (part : ∀ st, valid st → NativePartition level st) (lev : level < 2^31) (fit : o.n < 2^31)
    (body : ∀ st i (s : MachineData), valid st → i < o.n → AtHeader o level s st → layout s st →
      Mem.loadInt s.dmem (localSlot s (-84)) 4 = some (i : Int) →
      s.regs.rdx = .ofNat i → s.regs.rcx = .ofNat (cellEnd st.ptn level i) →
      let e := cellEnd st.ptn level i
      let st' := update i e st
      NontrivialAt 141 s fun t => t.pc = nontrivialExe.addrOf 130 ∧ AtHeader o level t.data st' ∧
        Mem.loadInt t.data.dmem (localSlot t.data (-84)) 4 = some ((e+1 : Nat) : Int) ∧
        valid st' ∧ layout t.data st' ∧ (∀ j, e < j → st'.ptn[j]! = st.ptn[j]!))
    (s : MachineData) (header : AtHeader o level s initial) (physical : layout s initial)
    (cursor : Mem.loadInt s.dmem (localSlot s (-84)) 4 = some (0 : Int)) :
    NontrivialAt 130 s fun t => t.pc = nontrivialExe.addrOf 55 ∧
      AtHeader o level t.data ((cells initial.ptn level o.n).foldl (fun st ce => update ce.1 ce.2 st) initial) ∧
      layout t.data ((cells initial.ptn level o.n).foldl (fun st ce => update ce.1 ce.2 st) initial) := by
  suffices all : ∀ fuel i st (s : MachineData), o.n ≤ fuel+i → i ≤ o.n → valid st → AtHeader o level s st → layout s st →
      Mem.loadInt s.dmem (localSlot s (-84)) 4 = some (i : Int) →
      (∀ j, i≤j → st.ptn[j]! = initial.ptn[j]!) →
      NontrivialAt 130 s fun t => t.pc = nontrivialExe.addrOf 55 ∧
        AtHeader o level t.data ((cells.go initial.ptn level o.n fuel i).foldl (fun st ce => update ce.1 ce.2 st) st) ∧
        layout t.data ((cells.go initial.ptn level o.n fuel i).foldl (fun st ce => update ce.1 ce.2 st) st) from
    all o.n 0 initial s (by omega) (by omega) vinit header physical cursor (fun _ _ => rfl)
  intro fuel
  induction fuel with
  | _ =>
    intro i st s length ib validSt hdr represented atI suffix
    apply eventually_trans _ _ _ _ (next_cell s st level i (part st validSt) lev fit ib atI
      (by unfold localSlot;rw [hdr.frameReg];exact hdr.levelSlot) hdr.num (by rw [hdr.ptnReg];exact hdr.ptn))
    rintro ⟨b,pc⟩ ⟨bm,decision⟩
    dsimp only at bm decision
    by_cases more : i < o.n
    · simp only [more,ite_true] at decision
      obtain ⟨loc,br⟩ := decision
      subst pc
      first
      | omega
      | rename_i k ih
        let e := cellEnd st.ptn level i
        have endEq : e = cellEnd initial.ptn level i :=
          suffix_end _ _ _ _ ((part st validSt).size.trans (part initial vinit).size.symm) suffix
        have afterStart : i ≤ e := cellEnd_ge
        have endBound : e < o.n := by
          obtain ⟨j,ij,jb,done⟩ := (part st validSt).closes more
          apply Nat.lt_of_not_ge
          intro neg
          have := cellEnd_go_interior (ptn := st.ptn) (level := level) (st.ptn.size-i) i j ij
            (show j < e by have := (part st validSt).size; omega)
          change level < st.ptn[j]! at this
          omega
        have hB := stable_after_regs hdr b (by rw [br];rfl) bm
        have layB := unchanged s b st (by rw [br];rfl) bm represented
        apply eventually_trans _ _ _ _ (body st i b validSt more hB layB (by unfold localSlot at atI ⊢;rw [bm,br];exact atI)
          (by rw [br]) (by rw [br]))
        rintro ⟨c,pc⟩ ⟨loc,hC,atE,validC,layC,tail⟩
        dsimp only at loc hC atE validC layC tail
        subst pc
        rw [cells.go,ite_eq_left more,List.foldl_cons,←endEq]
        apply ih (e+1) _ c (by omega) (by omega) validC hC layC atE
        intro j jb
        exact (tail j (by omega)).trans (suffix j (by omega))
    · simp only [more,ite_false] at decision
      obtain ⟨loc,br⟩ := decision
      apply Eventually.done
      refine ⟨loc,?_⟩
      first | change AtHeader o level b st ∧ layout b st | rw [cells.go,ite_eq_right more,List.foldl_nil]
      exact ⟨stable_after_regs hdr b (by rw [br];rfl) bm,unchanged s b st (by rw [br];rfl) bm represented⟩


/-- A splitter never changes the unread suffix of the live partition. -/
theorem trivial_suffix (row : VSet n) (level i last : Nat) (st : RefineSt n)
    (first : i ≤ last) (bound : last < st.lab.size) (j : Nat) (later : last < j) :
    (trivialCell level row i last st).ptn[j]! = st.ptn[j]! := by
  rw [trivialCell]
  split
  · rfl
  · let run := splitCellLoop row (last-i+2) st.lab (Int.ofNat i) (Int.ofNat last)
    change (trivialSplit level i last run.2.1 run.2.2 {st with lab := run.1}).ptn[j]! = _
    rcases trivialSplit_ptn level i last run.2.1 run.2.2 {st with lab := run.1} with p | p
    · rw [p]
    · have spec := splitCellLoop_spec (gRow := row) (last+1-i) (last-i+2) st.lab (Int.ofNat i) (Int.ofNat last)
        (by simp) (by change (last : Int) < (st.lab.size : Int);omega) (by simp only [Int.ofNat_eq_natCast];omega) (by omega)
      have count := List.countP_le_length (p := (row.mem ·)) (l := segN st.lab i (last+1-i))
      rw [segN_length] at count
      have right : run.2.2 = (i : Int) + ((segN st.lab i (last+1-i)).countP (row.mem ·) : Int) - 1 := spec.2.1
      have ne : run.2.2.toNat ≠ j := by omega
      rw [p,Array.getElem!_set!_ne _ _ _ _ (by omega)]

theorem nontrivial_suffix (ctx : Ctx n) (work : VSet n) (level i last : Nat) (st : RefineSt n)
    (j : Nat) (later : last < j) : (nontrivialCell ctx level work i last st).ptn[j]! = st.ptn[j]! := by
  rw [nontrivialCell]
  split
  · rfl
  · split
    · rfl
    · rw [ptn_nontrivialFix]
      exact ptn_windowScan_outside level i last _ _ _ _ _ (Nat.le_refl _) j (.inr (by omega))


end NautyVerified.Standalone.RefineWalk
