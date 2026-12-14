import Track4.Dense.LayoutShadow

/-!
# A test of `LayoutShadow` on a toy program of three pieces

`A` jumps (`jz F`) into `F`, which jumps back (`jmp Ab`) into `A`; `B` sits between them. `A` and
`F` are open. Their proofs are made on the shadows `qA` (`A` with a trap at the `jz`, and an extra
label `Ax`) and `qF` (`F` with a trap at the `jmp`), each placed at its address with its own sizes,
and moved to the whole program by `eventually_chunk_shadow`; the jumps are stepped in the whole
program by `chunk_jcc_detour` and `chunk_jmp_back`.

Addresses: `A` 0x1000 (nop 0x1000, jz 0x1001, Ab 0x1003: jmp Ae, Ae 0x1005), `B` 0x1005,
`F` 0x1006 (nop 0x1006, jmp Ab 0x1007), end 0x100c.
-/

namespace Track4.Dense.ShadowTest

open Kraken (Layout WellFormedLayout)
open Track4.Dense

def nop1 : Directive := .instr (.regular .W64 .W64 (.nop 1))
def jzF : Directive := .instr (.regular .W64 .W64 (.jcc .z "F"))
def jmpTo (l : String) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction))))

def dA : List (Directive × Nat) :=
  [(.label "A", 0), (nop1, 1), (jzF, 2), (.label "Ab", 0), (jmpTo "Ae", 2), (.label "Ae", 0)]
def dB : List (Directive × Nat) := [(.label "B", 0), (nop1, 1)]
def dF : List (Directive × Nat) := [(.label "F", 0), (nop1, 1), (jmpTo "Ab", 5)]

def qA : List (Directive × Nat) :=
  [(.label "A", 0), (nop1, 1), (.label "Ax", 0), (trap 2, 2), (.label "Ab", 0), (jmpTo "Ae", 2),
    (.label "Ae", 0)]
def qF : List (Directive × Nat) := [(.label "F", 0), (nop1, 1), (trap 5, 5)]

def cs : List Program := [dA.map Prod.fst, dB.map Prod.fst, dF.map Prod.fst]

def dAll : List (Directive × Nat) := dA ++ (dB ++ dF)

theorem dAll_ok : dAll.all SizeOk = true := by decide +kernel
theorem dAll_sz : (dAll.map Prod.snd).sum < 2 ^ 64 := by decide +kernel
theorem dAll_nd : (Kraken.Program.labels (dAll.map Prod.fst)).Nodup := by decide +kernel

/-- The whole program's layout: everything placed at 0x1000 with its sizes. -/
@[instance_reducible]
def L : WellFormedLayout (catAll cs) := sizedWF 0x1000 dAll dAll_ok dAll_sz dAll_nd

/-- The whole program. -/
abbrev Q : Executable := @Kraken.Program.toExecutable _ _ (catAll cs) L.toLayout

/-- The placement of a piece by the whole layout, computed by the kernel. -/
theorem hpA : (chunkWF cs L 0 (by decide)).toLayout.apply cs[0] = placedExe 0x1000 dA :=
  exe_eq_placed (by decide +kernel) (by decide +kernel)
theorem hpF : (chunkWF cs L 2 (by decide)).toLayout.apply cs[2] = placedExe 0x1006 dF :=
  exe_eq_placed (by decide +kernel) (by decide +kernel)

theorem qA_ok : qA.all SizeOk = true := by decide +kernel
theorem qA_sz : (qA.map Prod.snd).sum < 2 ^ 64 := by decide +kernel
theorem qA_nd : (Kraken.Program.labels (qA.map Prod.fst)).Nodup := by decide +kernel
theorem qF_ok : qF.all SizeOk = true := by decide +kernel
theorem qF_sz : (qF.map Prod.snd).sum < 2 ^ 64 := by decide +kernel
theorem qF_nd : (Kraken.Program.labels (qF.map Prod.fst)).Nodup := by decide +kernel

theorem wA : shadowWalk qA dA = true := by decide +kernel
theorem lA : labelsAgree 0x1000 qA dA = true := by decide +kernel
theorem wF : shadowWalk qF dF = true := by decide +kernel
theorem lF : labelsAgree 0x1006 qF dF = true := by decide +kernel

/-- Shadow transfer of `qA`'s runs. -/
theorem xA {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 (placedExe 0x1000 qA)) post init) : Eventually (step1 Q) post init :=
  eventually_chunk_shadow cs L 0 (by decide) 0x1000 qA dA hpA qA_ok qA_sz qA_nd wA lA h

theorem xF {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 (placedExe 0x1006 qF)) post init) : Eventually (step1 Q) post init :=
  eventually_chunk_shadow cs L 2 (by decide) 0x1006 qF dF hpF qF_ok qF_sz qF_nd wF lF h

/-! Segments on the shadows -/

theorem segA1 (s : MachineData) :
    Eventually (step1 (placedExe 0x1000 qA)) (fun t => t.pc = 0x1001 ∧ t.data = s) ⟨s, 0x1000⟩ := by
  have e0 : (placedExe 0x1000 qA).addrOf 1 = 0x1000 := by decide +kernel
  have e1 : (placedExe 0x1000 qA).addrOf 2 = 0x1001 := by decide +kernel
  rw [← e0]
  refine placed_eventually_of_interp 0x1000 qA qA_ok qA_sz qA_nd (k := 1) (d := nop1) rfl ?_
  simp only [nop1, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, e1]
  simp

theorem lab_Ae : (Kraken.Executable.labels (placedExe 0x1000 qA)).label? "Ae" = some 0x1005 :=
  label?_placed (by decide +kernel)

theorem segA2 (s : MachineData) :
    Eventually (step1 (placedExe 0x1000 qA)) (fun t => t.pc = 0x1005) ⟨s, 0x1003⟩ := by
  have e0 : (placedExe 0x1000 qA).addrOf 5 = 0x1003 := by decide +kernel
  rw [← e0]
  refine placed_eventually_of_interp 0x1000 qA qA_ok qA_sz qA_nd (k := 5) (d := jmpTo "Ae") rfl ?_
  have e : ∀ x y : Int64, x + (y - x) = y := by intro x y; grind
  simp only [jmpTo, Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Kraken.Labels.label!_of_label? lab_Ae, Kraken.Effects.All]
  simp [e]

theorem segF (s : MachineData) :
    Eventually (step1 (placedExe 0x1006 qF)) (fun t => t.pc = 0x1007 ∧ t.data = s) ⟨s, 0x1006⟩ := by
  have e0 : (placedExe 0x1006 qF).addrOf 1 = 0x1006 := by decide +kernel
  have e1 : (placedExe 0x1006 qF).addrOf 2 = 0x1007 := by decide +kernel
  rw [← e0]
  refine placed_eventually_of_interp 0x1006 qF qF_ok qF_sz qF_nd (k := 1) (d := nop1) rfl ?_
  simp only [nop1, Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, e1]
  simp

/-! The whole run -/

theorem addrA (k : Nat) :
    (@Kraken.Program.toExecutable _ _ cs[0] (chunkWF cs L 0 (by decide)).toLayout).addrOf k =
      (placedExe 0x1000 dA).addrOf k := congrArg (·.addrOf k) hpA
theorem addrF (k : Nat) :
    (@Kraken.Program.toExecutable _ _ cs[2] (chunkWF cs L 2 (by decide)).toLayout).addrOf k =
      (placedExe 0x1006 dF).addrOf k := congrArg (·.addrOf k) hpF

theorem lab_F : (Kraken.Executable.labels Q).label? "F" = some 0x1006 := by
  rw [chunk_label_addrOf cs L 2 (by decide) (m := 0) (by decide +kernel), addrF]
  decide +kernel

theorem lab_Ab : (Kraken.Executable.labels Q).label? "Ab" = some 0x1003 := by
  rw [chunk_label_addrOf cs L 0 (by decide) (m := 3) (by decide +kernel), addrA]
  decide +kernel

/-- From `A`'s entry, on either branch of the `jz`, the whole program reaches `Ae`. -/
theorem run (s : MachineData) : Eventually (step1 Q) (fun t => t.pc = 0x1005) ⟨s, 0x1000⟩ := by
  have hA2 : ∀ t : MachineData, Eventually (step1 Q) (fun t => t.pc = 0x1005) ⟨t, 0x1003⟩ :=
    fun t => xA (segA2 t)
  refine chunk_jcc_detour cs L 0 (by decide) (k := 2) (aw := .W64) (ow := .W64) (cc := .z)
    (lbl := "F") (by decide +kernel) lab_F
    (R := fun t => t = s) ?_ ?_ ?_
  · rw [addrA, show (placedExe 0x1000 dA).addrOf 2 = 0x1001 by decide +kernel]
    exact xA (segA1 s)
  · intro t _ _
    refine chunk_jmp_back cs L 2 (by decide) (k := 2) (aw := .W64) (ow := .W64) (lbl := "Ab")
      (by decide +kernel) lab_Ab
      (R := fun u => u = t) ?_ fun u _ => hA2 u
    rw [addrF, show (placedExe 0x1006 dF).addrOf 2 = 0x1007 by decide +kernel]
    exact xF (segF t)
  · intro t _ _
    rw [addrA, show (placedExe 0x1000 dA).addrOf 3 = 0x1003 by decide +kernel]
    exact hA2 t

/-- No step at `qA`'s trap. -/
example (s : MachineData) (P : MachineState → Prop) :
    ¬ step1 (placedExe 0x1000 qA) ⟨s, 0x1001⟩ P := by
  have e : (placedExe 0x1000 qA).addrOf 3 = 0x1001 := by decide +kernel
  rw [← e, ← sizedWF_apply 0x1000 qA qA_ok qA_sz qA_nd]
  exact @not_step1_trap _ (sizedWF 0x1000 qA qA_ok qA_sz qA_nd) 3 (trap 2) rfl rfl s P

#print axioms run
#print axioms eventually_chunk_shadow
#print axioms chunk_jcc_detour
#print axioms chunk_jmp_back

end Track4.Dense.ShadowTest
