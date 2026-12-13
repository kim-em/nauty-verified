import Track4.Fn.Harness.MainW3
import Track4.Fn.Nauty.FrontH
import Track4.Fn.Search.Nodes
import Track4.Fn.Search.Othernode.LeafFull
import Track4.Fn.Search.Othernode.LeafFull2
import Track4.Fn.EmitGenerator
import Track4.Fn.DenseDispatch
import Track4.Dense.Load

/-!
# The dense end-to-end theorem, from the search contracts

`dense_correct_of_nodes` reduces `DenseCorrect denseImage denseStackNeed` to the search
contracts `NodesAt dispatchDepth G S 1` (both search functions, every level, by
`nodes_spec`); `main` and `nauty()` are discharged by `dense_main_spec` and
`dense_nauty_spec`.
-/

namespace Track4.Final
open Track4.Dense NautyVerified.Statement Track4.Search Track4.Dispatch

theorem dense_correct_of_nodes
    (hN : ∀ {n k : Nat} (G : Hex.GraphIso.Colored n k) (S : Track4.NautyState.SLoc),
      NodesAt dispatchDepth G S 1) :
    DenseCorrect denseImage Track4.Fn.Harness.Top.denseStackNeed :=
  Track4.Fn.Harness.Top.dense_correct_of_nauty
    (fun G g gw pl pp po sb pc ws capD M outf O R ra =>
      Track4.Fn.NautyBody.dense_nauty_spec G g gw pl pp po sb pc ws capD M outf O R ra
        (fun S => hN G S))

/-- `DenseCorrect` modulo only the two othernode0 automorphism-leaf theorems. -/
theorem dense_correct_of_leaves (hLF : Track4.Search.Othernode.OLeafFirst)
    (hLS : Track4.Search.Othernode.OLeafSecond) :
    DenseCorrect denseImage Track4.Fn.Harness.Top.denseStackNeed :=
  dense_correct_of_nodes fun G S =>
    Track4.Search.nodes_all_of dispatchDepth (by decide)
      (Track4.Dispatch.denseDispatchFull Track4.Fn.Emit.dense_userautom) G S hLF hLS 1

/-- **Dense nauty, end to end.** The gcc-compiled dense ELF (`denseImage`, loaded from the exact
bytes recorded in `receipt.json`), started with any input encoding a valid graph `G` and a stack
of at least `denseStackNeed n` bytes, always exits 0 having written exactly `expected G`. -/
theorem dense_correct : DenseCorrect denseImage Track4.Fn.Harness.Top.denseStackNeed :=
  dense_correct_of_leaves Track4.Search.Othernode.oleaf_first_full
    Track4.Search.Othernode.oleaf_full2

/-- The same theorem stated about the ELF's bytes: `load` (the trusted ELF loader model) accepts
`denseElf`, the exact bytes of the measured binary, and the image it produces is correct. -/
theorem dense_elf_correct : ∃ img, load denseElf denseSplits = .ok img ∧
    DenseCorrect img Track4.Fn.Harness.Top.denseStackNeed :=
  ⟨denseImage, dense_load, dense_correct⟩

end Track4.Final

/-- **Track 3's dense theorem.** On branch `opt/track3`, `Track4.Dense.denseElf` is generated from
the track-3 ELF (the assembly-only build of `experiments/verified-opt/track3/build.sh`), whose
sha256 is `elf_sha256.dense` in `experiments/verified-opt/track3/receipt.json`; `check_trust.sh`
there checks that the bytes in the proof hash to it. -/
theorem Track3.dense_elf_correct : ∃ img, Track4.load Track4.Dense.denseElf Track4.Dense.denseSplits = .ok img ∧
    Track4.DenseCorrect img Track4.Fn.Harness.Top.denseStackNeed :=
  Track4.Final.dense_elf_correct
