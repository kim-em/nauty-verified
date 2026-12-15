import Track4.Dense.LayoutShadow

/-!
# A raw-offset `jmp` of a piece of the whole program

`step_jmp_raw`: `jmp rel` with a literal displacement `off` (`.rel (.int64 off)`, as the decoder
emits for jumps between pieces when no label is generated) of a piece `p` inside `Q` goes to
`p`'s address after the `jmp` plus `off`. `chunk_jmp_raw` and `chunk_jmp_raw_back` are the same
for the `i`-th chunk of `catAll cs` (the raw counterparts of `chunk_jmp_back`).
-/

namespace Track4.Dense
open Kraken (Layout WellFormedLayout)

/-- `jmp rel` with a raw displacement `off` of a piece `p` inside `Q`: to `addrOf (k + 1) + off`. -/
theorem step_jmp_raw {p Q : Program} [Lp : WellFormedLayout p] [LQ : Layout Q] (he : Embeds p Q)
    {k : Nat} {aw : Width} {ow : Width} {off : Int64}
    (hd : p[k]? = some (.instr (.regular aw ow (.jmp (.rel (.int64 off))))))
    {post : MachineState → Prop} {s : MachineData}
    (h : Eventually (step1 Q.toExecutable) post ⟨s, p.toExecutable.addrOf (k + 1) + off⟩) :
    Eventually (step1 Q.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_embedded he hd (size_instr_pos hd) ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Kraken.Effects.All]
  simpa [Kraken.Effects.All] using h

/-- `step_jmp_raw` for a `jmp` of the `i`-th chunk of `catAll cs`. -/
theorem chunk_jmp_raw (cs : List Program) (l : WellFormedLayout (catAll cs)) (i : Nat)
    (hi : i < cs.length) {k : Nat} {aw : Width} {ow : Width} {off : Int64}
    (hd : cs[i][k]? = some (.instr (.regular aw ow (.jmp (.rel (.int64 off))))))
    {post : MachineState → Prop} {s : MachineData}
    (h : Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post
      ⟨s, (@Kraken.Program.toExecutable _ _ cs[i] (chunkWF cs l i hi).toLayout).addrOf (k + 1) + off⟩) :
    Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post
      ⟨s, (@Kraken.Program.toExecutable _ _ cs[i] (chunkWF cs l i hi).toLayout).addrOf k⟩ :=
  @step_jmp_raw cs[i] (catAll cs) (chunkWF cs l i hi) l.toLayout (embeds_chunk cs l i hi)
    k aw ow off hd post s h

/-- A run that ends at a raw `jmp` of the `i`-th chunk with `R` holding, continued at its target
(the raw counterpart of `chunk_jmp_back`). -/
theorem chunk_jmp_raw_back (cs : List Program) (l : WellFormedLayout (catAll cs)) (i : Nat)
    (hi : i < cs.length) {k : Nat} {aw : Width} {ow : Width} {off : Int64}
    (hd : cs[i][k]? = some (.instr (.regular aw ow (.jmp (.rel (.int64 off)))))) {b : Int64}
    (hb : (@Kraken.Program.toExecutable _ _ cs[i] (chunkWF cs l i hi).toLayout).addrOf (k + 1) + off = b)
    {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (hrun : Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout))
      (fun s => s.pc =
        (@Kraken.Program.toExecutable _ _ cs[i] (chunkWF cs l i hi).toLayout).addrOf k ∧ R s.data)
      init)
    (hk : ∀ s, R s →
      Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post ⟨s, b⟩) :
    Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post init :=
  eventually_trans _ _ _ _ hrun fun ⟨sd, spc⟩ ⟨hpc, hR⟩ => by
    dsimp only at hpc hR
    subst hpc
    exact chunk_jmp_raw cs l i hi hd (hb ▸ hk sd hR)

end Track4.Dense
