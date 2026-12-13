import Track4.Sp.Lib.Dispatch
import Track4.Sp.Fn.IOInit

/-!
# The contracts of the search nodes (sparse image)

Hand-maintained port of `Fn/Search/Spec.lean` (sparse model layer; `gen/port_sparse.py` does not
rewrite it). `firstpathnode0(lab, ptn, level, numcells, tcnode_parent)` (chunk 20, `0x403000`)
and `othernode0(…)` (chunk 19, `0x402250`) are HexGraphIso's sparse `Generic.node true/false` at
`level` (`hexNode`, at `Sparse.policy`; Clight `nodeSpecG` at `sparseOps`):

* `nodeSpec dR G first S st level numcells chain O R ra`: as dense, on the coloured sparse graph
  `G : Hex.GraphIso.Sparse.Colored n k` (`ctxOf G = G.graph`, `sparseNodeOk G`, emission
  `emWords`), the sparse state `st : Search n` (= `Sparse.State n`);
* `Tabs`: nauty.c's, nautil.c's and nausparse.c's `bit[]` (`0x411620`, `0x411880`, `0x411aa0`)
  and `nv_write`'s mask;
* `UserautomC`: `emit_generator` at `0x402030`;
* `nodeStack`, `nodeK` (with `dR = refineSgD`), `NodesAt`, `nodes_spec` verbatim.
-/

namespace Track4.Sp.Search

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Hex.GraphIso.Nauty (VSet)
open Track4.Sparse Track4.Sp.NautyState Track4.Sp.IO Track4.Fn Track4.Sp.Fn

/-! ## The read-only tables -/

/-- nauty.c's `bit[]` table, in `.rodata`. -/
abbrev nautyBit : BitVec 64 := 0x411620#64

/-- nausparse.c's `bit[]` table, in `.rodata` (`Lib/SparseDispatch.lean`'s). -/
abbrev sparseBit : BitVec 64 := Track4.SparseDispatch.sparseBit

theorem nautyBit_bytes : ∀ i < 64,
    Int.ofBytes ((sparsePiece_11000.drop (0x620 + 8 * i)).take 8) = bitU i := by
  decide +kernel

private theorem loadBytes_of_get'' {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ i (hi : i < bs.length), m.get? (a + BitVec.ofNat 64 i) = some bs[i]) :
    m.loadBytes a bs.length = some bs := by
  rw [Mem.loadBytes]
  rw [show (List.range bs.length).map (fun i => m.get? (a + BitVec.ofNat 64 i)) = bs.map some by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]; exact h i h1]
  simpa using List.mapM_pure (m := Option) (f := id) (l := bs)

/-- nauty.c's `bit[]` is in the sparse image's read-only memory. -/
theorem sparse_nautyBit : RomCells 8 nautyBit bitU 64 sparseImage.romMem := by
  intro i hi
  have hl := sparsePiece_11000_length
  have hL : ((sparsePiece_11000.drop (0x620 + 8 * i)).take 8).length = 8 := by
    simp [hl]; omega
  have key := loadBytes_of_get'' (m := ((∅ : Mem 64).storeBytes (BitVec.ofNat 64 0x400000)
      sparsePiece_0000).storeBytes (BitVec.ofNat 64 0x411000)
      (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)))
    (a := cellAddr 8 nautyBit i) (bs := (sparsePiece_11000.drop (0x620 + 8 * i)).take 8) (by
      intro j hj
      have hj' : j < 8 := by omega
      have ha : cellAddr 8 nautyBit i + BitVec.ofNat 64 j =
          BitVec.ofNat 64 0x411000 + BitVec.ofNat 64 (0x620 + 8 * i + j) := by
        rw [cellAddr, BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
      rw [ha, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union, ← Std.ExtHashMap.get?_eq_getElem?,
        get?_At_idx _ _ _ (by omega) (by simp [hl, sparsePiece_12000_length, sparsePiece_13000_length])]
      rw [List.getElem?_append_left (by omega)]
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem?_eq_getElem (by omega : 0x620 + 8 * i + j < sparsePiece_11000.length)]
      rfl)
  rw [hL] at key
  rw [Mem.loadInt, sparse_romMem, key, Option.map_some, nautyBit_bytes i hi]

theorem sparseBit_bytes : ∀ i < 64,
    Int.ofBytes ((sparsePiece_11000.drop (0xaa0 + 8 * i)).take 8) = bitU i := by
  decide +kernel

/-- nausparse.c's `bit[]` (`0x411aa0`, read by `refine_sg`) is in the sparse image's read-only
memory. -/
theorem sparse_sparseBit : RomCells 8 sparseBit bitU 64 sparseImage.romMem := by
  intro i hi
  have hl := sparsePiece_11000_length
  have hL : ((sparsePiece_11000.drop (0xaa0 + 8 * i)).take 8).length = 8 := by
    simp [hl]; omega
  have key := loadBytes_of_get'' (m := ((∅ : Mem 64).storeBytes (BitVec.ofNat 64 0x400000)
      sparsePiece_0000).storeBytes (BitVec.ofNat 64 0x411000)
      (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)))
    (a := cellAddr 8 sparseBit i) (bs := (sparsePiece_11000.drop (0xaa0 + 8 * i)).take 8) (by
      intro j hj
      have hj' : j < 8 := by omega
      have ha : cellAddr 8 sparseBit i + BitVec.ofNat 64 j =
          BitVec.ofNat 64 0x411000 + BitVec.ofNat 64 (0xaa0 + 8 * i + j) := by
        rw [cellAddr, BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
      rw [ha, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union, ← Std.ExtHashMap.get?_eq_getElem?,
        get?_At_idx _ _ _ (by omega) (by simp [hl, sparsePiece_12000_length, sparsePiece_13000_length])]
      rw [List.getElem?_append_left (by omega)]
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem?_eq_getElem (by omega : 0xaa0 + 8 * i + j < sparsePiece_11000.length)]
      rfl)
  rw [hL] at key
  rw [Mem.loadInt, sparse_romMem, key, Option.map_some, sparseBit_bytes i hi]

theorem sparse_revMask : Mem.loadBytes sparseImage.romMem revMaskA 16 = some revMaskBytes := by
  rw [sparse_romMem]; exact rom_mask _

theorem sparse_nautyBit_inRom : InRom sparseImage.romMem nautyBit 512 :=
  RomCells.inRom sparse_nautyBit

theorem sparse_sparseBit_inRom : InRom sparseImage.romMem sparseBit 512 :=
  RomCells.inRom sparse_sparseBit

theorem sparse_revMask_inRom : InRom sparseImage.romMem revMaskA 16 :=
  mem_of_loadBytes_isSome (by rw [sparse_revMask]; rfl)

/-- The read-only tables the search and its callees read stay readable: nauty.c's, nautil.c's
and nausparse.c's `bit[]` (`sparseBit`, `refine_sg`'s), and `nv_write`'s mask. Every process contract keeps each conjunct
(`ProcSpec.romInv`). -/
def Tabs (s : MachineData) : Prop :=
  RomInv sparseImage.romMem nautyBit 512 s ∧ RomInv sparseImage.romMem nautilBit 512 s ∧
    RomInv sparseImage.romMem sparseBit 512 s ∧ RomInv sparseImage.romMem revMaskA 16 s

theorem Tabs.romOk {s : MachineData} (h : Tabs s) : RomOk s := by
  obtain ⟨-, -, -, hr, ha⟩ := h
  refine ⟨by rw [hr]; exact sparse_revMask, ?_⟩
  have := ha 0 (by decide)
  simpa using this

/-- Any process contract keeps `Tabs`. -/
theorem ProcSpec.tabs {entry ra : Int64} {Pre : OS → MachineData → Prop}
    {Post : OS → MachineData → OS → MachineData → Prop}
    (h : ProcSpec sparseImage entry ra Pre Post) :
    ProcSpec sparseImage entry ra (fun os t => Pre os t ∧ Tabs t)
      (fun os t os' s => Post os t os' s ∧ Tabs s) := by
  rintro os t ⟨hpre, h1, h2, h3, h4⟩
  have := ProcSpec.romInv (ProcSpec.romInv (ProcSpec.romInv (ProcSpec.romInv h
    sparse_nautyBit_inRom) sparse_nautilBit_inRom) sparse_sparseBit_inRom) sparse_revMask_inRom
  refine eventually_weaken _ _ _ _ (fun _ h => ?_) (this os t ⟨⟨⟨⟨hpre, h1⟩, h2⟩, h3⟩, h4⟩)
  obtain ⟨g1, g2, ⟨⟨⟨hp, i1⟩, i2⟩, i3⟩, i4⟩ := h
  exact ⟨g1, g2, hp, i1, i2, i3, i4⟩

/-! ## The user hook -/

/-- The stack `emit_generator` may use below its return address: its 24 bytes (two pushes and
`sub $8`), `nv_write`'s return address, and the 40 bytes `nv_write` writes below its `rsp`
(the digit buffer in the red zone): 72 bytes, rounded up to 80. -/
abbrev emitStack : Nat := 80

/-- What the harness's `userautomproc` writes for the generator `g` on `n` points (verbatim
copy of Clight `Proofs/Search/Spec.lean`'s `genWords`, a CompCert-dependent module). -/
def genWords (g : Array Nat) (n : Nat) : List Int :=
  1 :: (List.range n).map fun i => ((g[i]! : Nat) : Int)

/-- The words written for a list of generators (verbatim copy of Clight `gensWords`). -/
def gensWords (gs : List (Array Nat)) (n : Nat) : List Int :=
  gs.flatMap fun g => genWords g n

/-- **The contract of `userautomproc` = `emit_generator(count, perm, orbits, numorbits,
stabvertex, n)`** (`0x402030`): with `perm` an `int` array of `n` points at `rsi` and `n` in
`r9d`, it appends `decimalLines (genWords perm n)` to the output (`Lib/IO`'s `OutState`) and
changes nothing else (`perm`, the frame `R`, standard input). -/
def UserautomC : Prop :=
  ∀ (perm : Array Nat) (n : Nat) (pp : BitVec 64) (O : List UInt8) (R : Mem 64 → Prop)
    (ra : Int64),
    ProcSpec sparseImage (Int64.ofInt emitGeneratorA) ra
      (fun os t => SysV.Call emitStack (CellsAt 4 pp (arrInt perm) n ⋆ (OutState os.out O ⋆ R))
          ra t ∧
        t.regs.rsi.toBitVec = pp ∧ t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
        n < 2147483648 ∧ (∀ i < n, perm[i]! < 2147483648) ∧ RomOk t)
      (fun os t os' s => os'.stdin = os.stdin ∧
        SysV.Ret emitStack (CellsAt 4 pp (arrInt perm) n ⋆
          (OutState os'.out (O ++ decimalLines (genWords perm n)) ⋆ R)) ra t s)

/-! ## The node contracts -/

/-- The emissions appended between the states `a` and `b` (verbatim copy of Clight
`Proofs/Search/Node/Emitted.lean`'s `added`, specialised to `Search n`). -/
abbrev added {n : Nat} (a b : Search n) : List (Array Nat) := b.emitted.toList.drop a.emitted.size

/-- What a node emits: the `gensWords` of the generators its run appends to `emitted`
(verbatim copy of Clight `emWords`). -/
def emWords {n : Nat} (ctx : Hex.SparseGraph n) (first : Bool) (level numcells : Nat)
    (st : Search n) : List Int :=
  gensWords (added st (hexNode first ctx level numcells st).2) n

/-- The search's graph for the coloured graph `G`: its `Hex.SparseGraph` (the node model runs on
the view `.ofGraph (ctxOf G)`, Clight `.ofGraph G.graph`). -/
abbrev ctxOf {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) : Hex.SparseGraph n :=
  G.graph

/-- The target-cell list's nodes are not at `NULL` and their `M`-word target cells end below
`2 ^ 47` (both come from `nauty_zalloc`): a node's `tcnode_parent->next == NULL` test then says
exactly whether the list ends there, and `maketargetcell` gets its cell's no-wrap bound. -/
def ChainOk (M : Nat) (chain : List TcNode) : Prop :=
  ∀ nd ∈ chain, nd.1 ≠ 0 ∧ nd.2.1.toNat + 8 * M ≤ 2 ^ 47

/-- `othernode0`'s entry in the sparse image (chunk 19, `0x402250`). -/
noncomputable def sparseOthernode0 : Int64 := sparseProg.toExecutable.addrOf 1264

/-- The entry of `firstpathnode0` (`first`) or `othernode0`. -/
noncomputable def nodeEntry (first : Bool) : Int64 :=
  if first then sparseFirstpathnode0 else sparseOthernode0

/-- The stack a node's non-recursive calls need below its return address: the 136-byte frame,
the pushed arguments, the callee's return address and its own need. The deepest is `doref`
(entered 240 bytes down, `176 + dR` bytes with a refinement procedure of `dR` bytes; sparse:
`dR = refineSgD = 912`); `maketargetcell` (208 down, `112 + targetcellSgD = 264`),
`testcanlab_sg` (`184`), `updatecan_sg` (`152`), `emit_generator` (`emitStack`), `isautom_sg`
(`152`) and the rest fit in `1024`. -/
abbrev nodeK (dR : Nat) : Nat := 1024 + dR

/-- The stack of a node at `level` of `n`: at most `160` bytes for each level below it, and
`nodeK dR`. -/
abbrev nodeStack (n level dR : Nat) : Nat := 160 * (n + 1 - level) + nodeK dR

/-- **The contract of the search node at `level`** (`firstpathnode0` for `first`, `othernode0`
otherwise) on the coloured graph `G`: Clight `nodeSpec` with its parameters pinned as the sparse
proof instantiates them, `NodeOk := sparseNodeOk G` and `Em := emWords (ctxOf G)`. `dR` bounds
the stack of the refinement procedures. -/
def nodeSpec (dR : Nat) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (first : Bool) (S : SLoc)
    (st : Search n) (level numcells : Nat) (chain : List TcNode) (O : List UInt8)
    (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage (nodeEntry first) ra
    (fun os t =>
      SysV.Call (nodeStack n level dR)
        (NautyStatics S (ctxOf G) st first false chain ⋆ (OutState os.out O ⋆ (Heap ⋆ R))) ra t ∧
      t.regs.rdi.toBitVec = S.lab ∧ t.regs.rsi.toBitVec = S.ptn ∧
      t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 numcells ∧
      t.regs.r8.toBitVec = tcParent chain level ∧
      Tabs t ∧
      level - 1 ≤ chain.length ∧ ChainOk S.M chain ∧ 1 ≤ level ∧ level ≤ n ∧ numcells ≤ n ∧
      sparseNodeOk G first level numcells st)
    (fun os t os' s =>
      let r := hexNode first (ctxOf G) level numcells st
      os'.stdin = os.stdin ∧
      (∃ chain' : List TcNode, level ≤ chain'.length ∧ ChainOk S.M chain' ∧
        chain'.take (level - 1) = chain.take (level - 1) ∧
        SysV.Ret (nodeStack n level dR)
          (NautyStatics S (ctxOf G) r.2 false (exitValue level r.1).2 chain' ⋆
            (OutState os'.out (O ++ decimalLines (emWords (ctxOf G) first level numcells st)) ⋆
              (Heap ⋆ R)))
          ra t s) ∧
      s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (exitValue level r.1).1 ∧
      (∀ tg sh, r.1 = .unwind tg sh → tg < level) ∧
      Tabs s)

/-- Both node contracts at `level`, for every state, cell count, list, output, frame and return
address. -/
def NodesAt (dR : Nat) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc) (level : Nat) :
    Prop :=
  ∀ (first : Bool) (st : Search n) (numcells : Nat) (chain : List TcNode) (O : List UInt8)
    (R : Mem 64 → Prop) (ra : Int64),
    nodeSpec dR G first S st level numcells chain O R ra

/-- Above `n` the node contracts hold vacuously. -/
theorem nodesAt_high (dR : Nat) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc)
    {level : Nat} (hl : n < level) : NodesAt dR G S level := by
  intro first st numcells chain O R ra os t hpre
  exact absurd hpre.2.2.2.2.2.2.2.2.2.2.1 (by omega)

/-- **Both nodes meet their contracts at every level** (Clight `nodes_satisfiesG`), by induction
on `n + 1 - level`, from the bodies: each node at `level` from both contracts at `level + 1`. -/
theorem nodes_spec (dR : Nat) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc)
    (hbody : ∀ level, level ≤ n → NodesAt dR G S (level + 1) → NodesAt dR G S level) :
    ∀ level, NodesAt dR G S level := by
  suffices H : ∀ d level, n + 1 - level ≤ d → NodesAt dR G S level from
    fun level => H _ level (Nat.le_refl _)
  intro d
  induction d with
  | zero => intro level hl; exact nodesAt_high dR G S (by omega)
  | succ d ih =>
    intro level hl
    by_cases hn : level ≤ n
    · exact hbody level hn (ih (level + 1) (by omega))
    · exact nodesAt_high dR G S (by omega)

/-! ## The slots' values are the nodes' entries -/

section entries
set_option maxRecDepth 100000

theorem entry_othernode0 : sparseOthernode0 = (0x402250 : Int64) := by
  rw [sparseOthernode0, ← chunk019_addrOf' 0 (by decide)]
  letI := chunk019_layout; decide

theorem entry_firstpathnode0 : sparseFirstpathnode0 = (0x403000 : Int64) := by
  rw [sparseFirstpathnode0, ← chunk020_addrOf' 0 (by decide)]
  letI := chunk020_layout; decide

theorem entry_emit : Int64.ofInt emitGeneratorA = (0x402030 : Int64) := by decide

end entries

end Track4.Sp.Search
