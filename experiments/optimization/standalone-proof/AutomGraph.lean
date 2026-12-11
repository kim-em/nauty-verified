import AutomStart

namespace NautyVerified.Standalone
open Autom
variable [Kraken.WellFormedLayout automProgram]

structure AutomGraph where
  n : Nat
  m : Nat
  directed : Bool
  base : Word
  permBase : Word
  rows : Nat → Nat → Word
  perm : Nat → BitVec 32
  boundN : n < 2^31
  boundM : m < 2^32
  width : n ≤ 64*m
  maps : ∀ i < n, (perm i).toNat < n
  padding : ∀ i < n, ∀ j < 64*m, edge rows i j = true → j < n

def graphRow (g : AutomGraph) (i : Nat) := g.base + (BitVec.ofNat 64 i * BitVec.ofNat 64 g.m) * 8#64

structure AutomImage (g : AutomGraph) (mem : DataMem) : Prop where
  graph : ∀ i < g.n, ∀ w < g.m,
    Mem.loadInt mem (graphRow g i + BitVec.ofNat 64 w * 8#64) 8 = some ((g.rows i w).toNat : Int)
  perm : ∀ i < g.n, Mem.loadInt mem (g.permBase + BitVec.ofNat 64 i * 4#64) 4 = some ((g.perm i).toNat : Int)

def passRow (g : AutomGraph) (i : Nat) :=
  (List.range g.m).all fun w => decide (w < firstWord g.directed i) ||
    scanBits (chunk g.directed g.rows i w) (fun off => edge g.rows (g.perm i).toNat (g.perm (64*w+off)).toNat)

private theorem first_lt (g : AutomGraph) (i : Nat) (hi : i < g.n) : firstWord g.directed i < g.m := by
  have := g.width
  unfold firstWord
  split <;> omega

theorem graph_next_row (g : AutomGraph) (i : Nat) :
    graphRow g i + BitVec.ofNat 64 g.m * 8#64 = graphRow g (i+1) := by
  simp only [graphRow, BitVec.ofNat_add,BitVec.add_mul,show BitVec.ofNat 64 1 = 1#64 from rfl,
    BitVec.one_mul, BitVec.add_assoc]

private theorem perm_chunk_slot (base : Word) (w off : Nat) :
    (base + (BitVec.ofNat 64 w <<< (8 : Nat))) + BitVec.ofNat 64 off * 4#64 =
    base + BitVec.ofNat 64 (64*w+off) * 4#64 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_add, BitVec.ofNat_mul,BitVec.add_mul,BitVec.add_assoc]
  rw [BitVec.mul_comm (BitVec.ofNat 64 64),BitVec.mul_assoc]
  rfl

private theorem row_reads (g : AutomGraph) (i : Nat) (hi : i < g.n) (s : MachineData) (im : AutomImage g s.dmem)
    (rsi : s.regs.rsi.toBitVec = g.permBase) (tar : s.regs.r10.toBitVec = graphRow g (g.perm i).toNat)
    (w : Nat) (hw : w < g.m) :
    AutomReads {s with regs := {s.regs with r8 := wordPermBase s.regs w}}
      (chunk g.directed g.rows i w) (fun off => g.perm (64*w+off)) (g.rows (g.perm i).toNat) := by
  intro k hit
  have kb : k < 64 := by
    apply Nat.lt_of_not_ge
    intro ge
    simp [BitVec.getLsbD_of_ge _ _ ge] at hit
  have src : (g.rows i w).getLsbD k = true := by
    unfold chunk at hit
    split at hit
    · simp only [BitVec.getLsbD_and,Bool.and_eq_true] at hit
      exact hit.1
    · exact hit
  let j := 64*w+(63-k)
  have jw : j/64 = w := by dsimp [j]; omega
  have bit : 63-j%64 = k := by dsimp [j]; omega
  have live := g.padding i hi j (by dsimp [j]; omega) (by simpa only [edge,jw,bit] using src)
  change Mem.loadInt s.dmem ((s.regs.rsi.toBitVec + (BitVec.ofNat 64 w <<< (8 : Nat))) +
    BitVec.ofNat 64 (63-k) * 4#64) 4 = some ((g.perm j).toNat : Int) ∧
    Mem.loadInt s.dmem (s.regs.r10.toBitVec + BitVec.ofNat 64 ((g.perm j).toNat/64) * 8#64) 8 = _
  rw [rsi,tar,perm_chunk_slot]
  exact ⟨im.perm j live,im.graph _ (g.maps i hi) _ (by have := g.maps j live; have := g.width; omega)⟩

private theorem row_tests (g : AutomGraph) (i k : Nat) (total : firstWord g.directed i+k = g.m) :
    (List.range' (firstWord g.directed i) k).all
      (wordTest (fun w off => g.perm (64*w+off)) (g.rows (g.perm i).toNat) (chunk g.directed g.rows i)) =
    passRow g i := by
  apply Bool.eq_iff_iff.mpr
  simp only [passRow,List.all_eq_true,List.mem_range'_1,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,
    wordTest,automTest,edge,total]
  constructor
  · intro pass w hw
    by_cases skip : w < firstWord g.directed i
    · exact .inl skip
    · exact .inr (pass w ⟨by omega,hw⟩)
  · intro pass w ⟨lo,hi⟩
    exact (pass w hi).resolve_left (by omega)

/-- Execute one complete directed or triangular row including its permutation
    lookup, source chunk loads and every image-edge membership test. -/
theorem autom_one_row (g : AutomGraph) (i : Nat) (hi : i < g.n) (s : MachineData) (im : AutomImage g s.dmem)
    (idx : s.regs.rbx = .ofNat i) (sz : s.regs.r12 = .ofNat g.m)
    (rdi : s.regs.rdi.toBitVec = g.base) (rsi : s.regs.rsi.toBitVec = g.permBase)
    (src : s.regs.r9.toBitVec = graphRow g i)
    (flag : s.regs.r13.toBitVec.setWidth 32 = 0 ↔ g.directed = false) :
    AutomAt 13 s fun t => t.pc = automExe.addrOf (if passRow g i then 55 else 61) ∧
      {wordFrame t.data.regs with r10 := 0} = {wordFrame s.regs with r10 := 0} ∧ t.data.dmem = s.dmem := by
  have ib := g.boundN
  refine automChain (autom_perm_row s (g.perm i).toNat (by have := g.maps i hi; omega) ?_) ?_
  · rw [idx,rsi]
    exact im.perm i hi
  rintro a ⟨pcA,ra,ma⟩
  apply automAtPc pcA
  let start := firstWord g.directed i
  let left := g.m-start-1
  have live : start < g.m := first_lt g i hi
  have total : start+left+1 = g.m := by dsimp [left]; omega
  refine automChain (autom_start_word a.data g.directed i g.rows (by omega) (by rw [ra];exact idx)
    (by rw [ra]) (by rw [ra]; exact flag) ?_) ?_
  · rw [ma,ra,src]
    exact im.graph i hi start live
  rintro b ⟨pcB,idB,axB,frB,memB⟩
  apply automAtPc pcB
  have mem := memB.trans ma
  have image : AutomImage g b.data.dmem := mem ▸ im
  have r9 : b.data.regs.r9.toBitVec = graphRow g i := by
    have e := congrArg Reg64s.r9 frB
    change b.data.regs.r9 = a.data.regs.r9 at e
    rw [e,ra]; exact src
  have r12 : b.data.regs.r12 = .ofNat g.m := by
    have e := congrArg Reg64s.r12 frB
    change b.data.regs.r12 = a.data.regs.r12 at e
    rw [e,ra]; exact sz
  refine eventually_weaken _ _ _ _ ?_ (autom_word_loop b.data g.m start (by have := g.boundM; omega)
    (chunk g.directed g.rows i) (fun w off => g.perm (64*w+off)) (g.rows (g.perm i).toNat)
    ?_ ?_ start left (by omega) total b.data rfl rfl idB r12 axB)
  · rintro t ⟨pc,fr,mt⟩
    rw [row_tests g i (left+1) (by omega)] at pc
    exact ⟨pc, by rw [fr,frB,ra]; rfl, mt.trans mem⟩
  · intro w gt hw
    rw [r9]
    have eq : chunk g.directed g.rows i w = g.rows i w := by
      unfold chunk
      cases h : g.directed
      · have ne : w ≠ i/64 := by simpa [start,firstWord,h] using Nat.ne_of_gt gt
        simp [ne]
      · simp
    rw [eq]
    exact image.graph i hi w hw
  · intro w _ hw
    apply row_reads g i hi b.data image _ _ w hw
    · have e := congrArg Reg64s.rsi frB
      change b.data.regs.rsi = a.data.regs.rsi at e
      rw [e,ra]; exact rsi
    · have e := congrArg Reg64s.r10 frB
      change b.data.regs.r10 = a.data.regs.r10 at e
      rw [e,ra]
      simp only [rdi,sz,graphRow]
      rfl

end NautyVerified.Standalone
