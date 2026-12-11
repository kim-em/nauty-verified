import Kraken.X64.OmniSemantics

namespace NautyVerified.Standalone

/-- Compute sizes directly from the directive being visited. This avoids
    indexing into the complete linked search for every instruction. -/
def sizedDirective (width : Nat → Nat) (i : Nat) (d : Directive) : Kraken.Sized Directive :=
  ⟨d, match d with
      | .instr _ => width i
      | .label _ => 0
      | .byteArray a => a.size
      | .word n _ => n⟩

theorem executable_code (p : Program) (l : Kraken.Layout p) :
    (l.apply p).program = p.mapIdx (sizedDirective l.instrSize) := by
  apply List.ext_getElem <;> simp [Kraken.Layout.apply]
  intro i hi
  have h : p[i]? = some p[i] := List.getElem?_eq_getElem hi
  cases hd : p[i] <;> simp [Kraken.Layout.size, sizedDirective, h, hd]

theorem layout_size (p : Program) (l : Kraken.Layout p) :
    @Kraken.Program.size _ _ p l = ((p.mapIdx (sizedDirective l.instrSize)).map (·.size)).sum := by
  unfold Kraken.Program.size
  congr 1
  apply List.ext_getElem <;> simp
  intro i hi
  have h : p[i]? = some p[i] := List.getElem?_eq_getElem hi
  cases hd : p[i] <;> simp [Kraken.Layout.size, sizedDirective, h, hd]

/-- Splitting a linked search into prefix, closed routine and suffix preserves
    the routine’s execution even when the surrounding code calls across
    those boundaries. Only the routine's own branch labels must be local. -/
theorem embed_middle {pre mid postCode : Program}
    [whole : Kraken.WellFormedLayout (pre ++ (mid ++ postCode))]
    [middle : Kraken.WellFormedLayout mid]
    (same : letI right := whole.drop pre
            letI inner := right.take mid
            inner.apply mid = middle.apply mid)
    (closed : mid.usedLabels ⊆ Kraken.Program.labels mid)
    {P : MachineState → Prop} {state : MachineState}
    (run : Eventually (step1 (middle.apply mid)) P state) :
    Eventually (step1 ((pre ++ (mid ++ postCode)).toExecutable)) P state := by
  letI right := whole.drop pre
  letI inner := right.take mid
  have e : inner.apply mid = middle.apply mid := same
  apply Eventually.mono_of_zeroSizePrefix (p := mid) (q := pre ++ (mid ++ postCode))
  · have h₁ := Kraken.labels_append_left_subset mid postCode (layout := right.toLayout)
    have h₂ := Kraken.labels_append_right_subset pre (mid ++ postCode) (layout := whole)
    exact fun l a found => h₂ l a (h₁ l a found)
  · exact closed
  · intro pc within
    have inside := Kraken.Program.directivesAtAddress_append_left mid postCode (layout := right) pc within
    have rightContains : Kraken.Program.ContainsAddr (mid ++ postCode) pc := by
      obtain ⟨off, bound, eq⟩ := within
      refine ⟨off, ?_, eq⟩
      rw [Kraken.Program.size_append mid postCode]
      exact Nat.lt_of_lt_of_le bound (Nat.le_add_right ..)
    obtain ⟨skip, eq, zero⟩ := Kraken.Program.directivesAtAddress_append_right pre
      (mid ++ postCode) (layout := whole) pc rightContains
    exact ⟨skip, by rw [eq, inside], zero⟩
  · change Eventually (step1 (inner.apply mid)) P state
    rwa [e]

/-- Traverse the directive list structurally, so kernel reduction needs one visit per directive. -/
def directiveWidths (width : Nat → Nat) : Nat → Program → List Nat
  | _, [] => []
  | i, d :: ds => (sizedDirective width i d).size :: directiveWidths width (i + 1) ds

theorem directiveWidths_eq (width : Nat → Nat) (i : Nat) (p : Program) :
    (p.mapIdx (fun j d => sizedDirective width (i + j) d)).map (·.size) = directiveWidths width i p := by
  induction p generalizing i with
  | nil => simp [directiveWidths]
  | cons d ds ih =>
    simp only [List.mapIdx_cons, List.map_cons, Nat.add_zero, directiveWidths, List.cons.injEq, true_and]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih (i + 1)

theorem width_list (width : Nat → Nat) (p : Program) :
    (p.mapIdx (sizedDirective width)).map (·.size) = directiveWidths width 0 p := by
  simpa using directiveWidths_eq width 0 p

theorem layout_widths (p : Program) (l : Kraken.Layout p) :
    ((l.apply p).program.map (·.size)) = directiveWidths l.instrSize 0 p := by
  rw [executable_code, width_list]

def widthAddresses : Int64 → List Nat → List Int64
  | _, [] => []
  | addr, w :: ws => addr :: widthAddresses (addr + Int64.ofNat w) ws

theorem executable_widthAddresses (e : Executable) :
    e.withAddresses.map (·.addr) = widthAddresses e.startAddr (e.program.map (·.size)) := by
  obtain ⟨start, prog⟩ := e
  induction prog generalizing start with
  | nil => rw [Kraken.Executable.withAddresses]; rfl
  | cons d ds ih =>
    rw [Kraken.Executable.withAddresses]
    exact congrArg (start :: ·) (ih _)

theorem drop_start (pre post : Program) (l : Kraken.Layout (pre ++ post)) :
    (l.drop pre).start = l.start + Int64.ofNat (@Kraken.Program.size _ _ pre (l.take pre)) := by
  change l.start + Int64.ofNat ((pre.mapIdx fun i _ => l.size i).sum) =
    l.start + Int64.ofNat ((pre.mapIdx fun i _ => (l.take pre).size i).sum)
  apply congrArg (fun n => l.start + Int64.ofNat n)
  apply congrArg List.sum
  apply List.ext_getElem <;> simp
  intro i hi
  rw [Kraken.Layout.size_take pre hi]

theorem middle_equal (pre mid post : Program) (l : Kraken.WellFormedLayout (pre ++ (mid ++ post)))
    (m : Kraken.WellFormedLayout mid)
    (start : l.start + Int64.ofNat ((directiveWidths l.instrSize 0 pre).sum) = m.start)
    (widths : (List.range mid.length).map (fun i => l.instrSize (i + pre.length)) =
        (List.range mid.length).map m.instrSize) :
    ((l.drop pre).take mid).apply mid = m.apply mid := by
  have addr : (l.toLayout.drop pre).start = m.start := by
    rw [drop_start, layout_size, width_list]
    exact start
  have code : (((l.drop pre).take mid).apply mid).program = (m.apply mid).program := by
    rw [executable_code, executable_code]
    apply List.ext_getElem <;> simp
    intro i hi
    have w := congrArg (fun xs : List Nat => xs[i]?) widths
    simp [hi] at w
    intro h₂
    change sizedDirective (fun j => l.instrSize (j + pre.length)) i mid[i] = sizedDirective m.instrSize i mid[i]
    simp [sizedDirective, w]
  cases h : (((l.drop pre).take mid).apply mid)
  cases h' : (m.apply mid)
  rw [h, h'] at code
  change (((l.drop pre).take mid).apply mid).startAddr = (m.apply mid).startAddr at addr
  rw [h, h'] at addr
  simp_all

end NautyVerified.Standalone
