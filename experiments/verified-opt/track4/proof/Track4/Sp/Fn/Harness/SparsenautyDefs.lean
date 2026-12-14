import Track4.Sp.Lib.NautyTop
import Track4.Sp.Lib.RomInv
import Track4.Sp.Fn.IOInit
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `sparsenauty`'s contract, and the read-only tables across the process

`sparsenauty(g, lab, ptn, orbits, options, stats, h)` (chunk 69, `0x40d580`, 431 bytes) as the
harness's `main` calls it on a coloured sparse graph `G`: `SnPre`/`SnPost`, the sparse
counterparts of dense `DnPre`/`DnPost` (`Track4.Fn.Harness.DN`). Its body checks
`options->dispatch == &dispatch_sparse`, computes `m = SETWORDSNEEDED(n)`, scans `g` for
self-loops (none: `Hex.SparseGraph` is loopless, so `digraph` stays `FALSE`), allocates
`snwork` (`DYNALLOC1(set, snwork, snwork_sz, 1000 m)`), calls `nauty()` and restores
`options->digraph`.

`TT`: the read-only tables `nauty()` and its callees read (`Tabs` and the two SSE constants),
kept by every process contract (`ProcSpec.tt`) and across any run (`eventually_tt`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.SN
open Track4.Sparse Track4.Sp.NautyState Track4.Sp.Fn Track4.Sp.NautyTop Track4.Sp.Search
open Track4.Sp.IO Track4.Sp.Dispatch
open Track4.SparseDispatch (SgLoc SgAt CanonSgAt SgInitAt NausparseAt)

/-! ## The `.rodata` constants `nauty()` reads are in the image's read-only memory -/

section RoData
open Std Std.ExtHashMap

theorem inRom_11000 {o n : Nat} (h : o + n ≤ 4096) :
    InRom sparseImage.romMem (BitVec.ofNat 64 (0x411000 + o)) n := by
  intro i hi
  rw [Track4.Sp.Fn.sparse_romMem]
  have ha : BitVec.ofNat 64 (0x411000 + o) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 0x411000 + BitVec.ofNat 64 (o + i) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hl := sparsePiece_11000_length
  have hg := get?_At_idx (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000))
    (BitVec.ofNat 64 0x411000) (o + i) (by omega)
    (by simp [hl, sparsePiece_12000_length, sparsePiece_13000_length])
  rw [ha, mem_iff_isSome_getElem?, Mem.storeBytes, ← get?_eq_getElem?, get?_eq_getElem?, union_eq,
    getElem?_union, ← get?_eq_getElem?, hg]
  rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
  simp

theorem sparse_nautyRoA_inRom : InRom sparseImage.romMem nautyRoA 64 :=
  inRom_11000 (o := 0x30) (by omega)

theorem sparse_nautyOneA_inRom : InRom sparseImage.romMem nautyOneA 8 :=
  inRom_11000 (o := 0x828) (by omega)

end RoData

/-! ## Read-only tables across the process -/

section ProcTT

/-- The read-only tables `nauty()` and its callees read stay readable. -/
def TT (s : MachineData) : Prop :=
  Tabs s ∧ RomInv sparseImage.romMem nautyRoA 64 s ∧ RomInv sparseImage.romMem nautyOneA 8 s

theorem eventually_tt {P : Proc → Prop} {σ : Proc} (h : Eventually (Proc.step sparseImage) P σ)
    (hs : TT σ.m.data) : Eventually (Proc.step sparseImage) (fun σ' => P σ' ∧ TT σ'.m.data) σ := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hs
  have := eventually_romInv sparse_nautyOneA_inRom (eventually_romInv sparse_nautyRoA_inRom
    (eventually_romInv sparse_revMask_inRom (eventually_romInv sparse_sparseBit_inRom
      (eventually_romInv sparse_nautilBit_inRom (eventually_romInv sparse_nautyBit_inRom h h1) h2) h3)
      h4) h5) h6
  exact eventually_weaken _ _ _ _ (fun _ ⟨⟨⟨⟨⟨⟨hp, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ =>
    ⟨hp, ⟨a1, a2, a3, a4⟩, a5, a6⟩) this

theorem lift_tt {Q : MachineState → Prop} {P : Proc → Prop} {m : MachineState} {os : OS}
    (h : Eventually (step1 sparseImage.exe) Q m) (ht : TT m.data)
    (hQ : ∀ m', Q m' → TT m'.data → Eventually (Proc.step sparseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨m, os, none⟩ := by
  have h1 := eventually_tt (P := fun σ => σ = ⟨σ.m, os, none⟩ ∧ Q σ.m)
    (lift h (fun m' hm' => .done _ ⟨rfl, hm'⟩)) ht
  exact eventually_trans _ _ _ _ h1 (fun σ ⟨⟨he, hq⟩, htt⟩ => by rw [he]; exact hQ _ hq htt)

theorem ProcSpec.tt {entry ra : Int64} {Pre : OS → MachineData → Prop}
    {Post : OS → MachineData → OS → MachineData → Prop}
    (h : ProcSpec sparseImage entry ra Pre Post) :
    ProcSpec sparseImage entry ra (fun os t => Pre os t ∧ TT t)
      (fun os t os' s => Post os t os' s ∧ TT s) := by
  rintro os t ⟨hpre, h1, h5, h6⟩
  have := ProcSpec.romInv (ProcSpec.romInv (ProcSpec.tabs h) sparse_nautyRoA_inRom)
    sparse_nautyOneA_inRom os t ⟨⟨⟨hpre, h1⟩, h5⟩, h6⟩
  exact eventually_weaken _ _ _ _ (fun _ ⟨a, b, ⟨⟨c, d⟩, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩) this

end ProcTT

/-! ## `sparsenauty`'s contract -/

section Contract

/-- `sparsenauty`'s entry in the sparse image (piece 69, `0x40d580`; its whole-program index is
`chunk069_off`, checked by `sparseSparsenauty_eq`). -/
noncomputable def sparseSparsenauty : Int64 := sparseProg.toExecutable.addrOf 13879

/-- `sparseSparsenauty` is piece 69's entry. -/
theorem sparseSparsenauty_eq :
    sparseSparsenauty = (letI := chunk069_layout; chunk069.toExecutable.addrOf 0) :=
  (chunk069_addrOf' 0 (by decide)).symm

/-- The stack `sparsenauty` needs below its return address: its 104-byte frame (six pushes and
`sub $0x38`), `nauty()`'s six stack arguments, `nauty()`'s return address, and `nauty()`'s need
(`nauty_zalloc` and `free` need less). -/
abbrev sparsenautyStack (n : Nat) : Nat := 104 + 48 + 8 + nautyStack n

/-- `sparsenauty`'s stack argument above its return address at `r`: `h = canong`. -/
def SArgs (r pc : BitVec 64) : Mem 64 → Prop := ArgPtr (r + 8) pc

/-- The caller's arrays and the output after the graph (as `nautyContract` has them). -/
def SnTail {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (pl pp po pc sb : BitVec 64)
    (out : List (Nat × List UInt8)) (O : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 4 pl (arrInt (rootPart G).1) n ⋆
  (CellsAt 4 pp (arrInt (harnessPtn n (rootPart G).2)) n ⋆
  ((fun m => ∃ v, CellsAt 4 po v n m) ⋆
  (SgInitAt pc ⋆ (Owned 88 sb ⋆ (OutState out O ⋆ R)))))

/-- The memory at `sparsenauty`'s entry, above the return address at `r`: the stack argument
`h = canong`; the options; the dispatch vector; `stdout`; the statics of nauty.c, nautil.c and
nausparse.c as a fresh image has them; the graph; the caller's arrays. -/
def SnMem {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (r sg : BitVec 64) (L : SgLoc)
    (pl pp po pc sb : BitVec 64) (outf : Int) (out : List (Nat × List UInt8))
    (O : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  SArgs r pc ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
    (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NausparseAt 0 0 ⋆
    (SgAt sg L G.graph ⋆ SnTail G pl pp po pc sb out O (Heap ⋆ R))))))))

/-- `sparsenauty(g, lab, ptn, orbits, options, stats, h)`'s precondition, as the harness's
`main` calls it. -/
def SnPre {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) : Prop :=
  SysV.Call (sparsenautyStack n) (SnMem G t.regs.rsp.toBitVec sg L pl pp po pc sb outf os.out O R)
    ra t ∧
  t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
  t.regs.rcx.toBitVec = po ∧ t.regs.r8.toBitVec = optA ∧ t.regs.r9.toBitVec = sb ∧ TT t ∧
  0 < n ∧ n ≤ 65536 ∧
  4 ≤ pl.toNat ∧ pl.toNat + 4 * n ≤ 2 ^ 47 ∧ pp.toNat + 4 * n ≤ 2 ^ 47 ∧ po.toNat + 4 * n ≤ 2 ^ 47 ∧
  pc ≠ 0 ∧ pc.toNat + 80 ≤ 2 ^ 47

/-- `m = SETWORDSNEEDED(n)`, as `sparsenauty` computes it. -/
abbrev setwords (n : Nat) : Nat := (n - 1) / 64 + 1

/-- The root node's result (as `nautyContract`'s post has it). -/
abbrev rootRes {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) :=
  hexNode true (ctxOf G) 1 (rootCells G) (rootSt G)

/-- What `nauty()` leaves after `stdout`: the graph, the canonical labelling, the orbits, the
canonical graph, the statistics, the generators written. -/
def SnOut {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl po sb pc : BitVec 64) (out : List (Nat × List UInt8)) (O : List UInt8)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  SgAt sg L G.graph ⋆
  (CellsAt 4 pl (arrInt (rootRes G).2.canonlab) n ⋆
  (CellsAt 4 po (arrInt (rootRes G).2.orbits) n ⋆
  ((fun m => ∃ cl, CanonSgAt pc cl (Hex.GraphIso.Nauty.Sparse.updatecan
      (.ofGraph G.graph) (rootRes G).2.canong.toRows (rootRes G).2.canonlab
      (rootRes G).2.samerows) n m) ⋆
  (StatsAt sb (rootRes G).2 false ⋆
  (OutState out (O ++ decimalLines (emWords (ctxOf G) true 1 (rootCells G) (rootSt G))) ⋆ R)))))

/-- `sparsenauty`'s postcondition: `nauty()`'s, its own frame given back. -/
def SnPost {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (os' : OS) (s : MachineData) : Prop :=
  os'.stdin = os.stdin ∧
  SysV.Ret (sparsenautyStack n)
    (SArgs t.regs.rsp.toBitVec pc ⋆ (OptsAt outf ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      SnOut G sg L pl po sb pc os'.out O (Heap ⋆ (Junk ⋆ R)))))) ra t s ∧
  TT s

/-- **`sparsenauty`'s contract**, given `nauty()`'s for every workspace and frame. -/
def SparsenautyC {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64) : Prop :=
  ProcSpec sparseImage sparseSparsenauty ra (SnPre G sg L pl pp po sb pc outf O R ra)
    (SnPost G sg L pl pp po sb pc outf O R ra)

end Contract

end Track4.Sp.Fn.Harness.SN
