import CanonicalLeaf

namespace NautyVerified.Standalone.CanonCompare
open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty NautyVerified.Spec
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000

def addEdge (bits mask : UInt64) (present : Bool) := if present then bits ||| mask else bits

theorem bit_test (s : MachineData) (word : BitVec 64)
    (read : Mem.loadInt s.dmem (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec * 8#64) 8 = some (word.toNat : Int)) :
    let k := s.regs.rcx.toNat % 64
    Sweep.At search 406 s fun t => t.pc = executable.addrOf 410 ∧
      t.data.regs = {s.regs with
        rax := .ofBitVec (word ^^^ (1#64 <<< k))
        rbx := addEdge s.regs.rbx s.regs.r11 (word.getLsbD k)} ∧ t.data.dmem = s.dmem := by
  dsimp only
  have load : search[406]? = some ⸨dir| movq (%rsi,%rdx,8), %rax ⸩ := rfl
  have btc : search[407]? = some ⸨dir| btcq %rcx, %rax ⸩ := rfl
  have clear : search[408]? = some (.instr (.regular .W64 .W64 (.jcc .ae (Sweep.labelAt search 410)))) := rfl
  have orq : search[409]? = some ⸨dir| orq %r11, %rbx ⸩ := rfl
  have idx : search.findIdx? (·.isLabel (Sweep.labelAt search 410)) = some 410 := by decide +kernel
  apply step_at load
  sym => kstep 0; tactic =>
    autom_access
    rw [read]
    simp only [Kraken.Effects.All,BitVec.ofInt_natCast,BitVec.ofNat_toNat]
    apply step_at btc
    sym => kstep 0; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      apply Sweep.branch _ clear idx
      cases h : word.getLsbD (s.regs.rcx.toNat % 64) <;> simp (config := {zetaDelta := true}) [CondCode.interp,h,addEdge]
      · apply Eventually.done; refine ⟨rfl,?_,rfl⟩; simp (config := {zetaDelta := true})
      · apply step_at orq
        sym => kstep 0; tactic =>
          apply Eventually.done; refine ⟨rfl,?_,rfl⟩; simp (config := {zetaDelta := true})


def lookupRegs (s : MachineData) (v : BitVec 32) : Reg64s := {s.regs with
  rcx := .ofBitVec ((v ^^^ 63).setWidth 64)
  rdx := .ofBitVec ((v >>> (6 : Nat)).setWidth 64)}

theorem lookup_column (s : MachineData) (v : BitVec 32)
    (read : Mem.loadInt s.dmem (s.regs.r15.toBitVec + s.regs.r10.toBitVec * 4#64) 4 = some (v.toNat : Int)) :
    Sweep.At search 402 s fun t => t.pc = executable.addrOf 406 ∧
      t.data.regs = lookupRegs s v ∧ t.data.dmem = s.dmem := by
  have c402 : search[402]? = some ⸨dir| movl (%r15,%r10,4), %ecx ⸩ := rfl
  have c403 : search[403]? = some ⸨dir| movl %ecx, %edx ⸩ := rfl
  have c404 : search[404]? = some ⸨dir| shrl $6, %edx ⸩ := rfl
  have c405 : search[405]? = some ⸨dir| xorl $63, %ecx ⸩ := rfl
  apply step_at c402
  sym => kstep 0; tactic =>
    autom_access
    rw [read]
    simp only [Kraken.Effects.All]
    apply step_at c403
    apply step_at c404
    sym => kstep 0; tactic =>
      simp (config := {zetaDelta := true}) [Kraken.Effects.All]
      repeat' apply And.intro
      all_goals apply step_at c405
      all_goals sym => kstep 0; tactic =>
        apply Eventually.done
        refine ⟨rfl,?_,rfl⟩
        simp (config := {zetaDelta := true}) only [lookupRegs, Width.bits, Nat.shiftRight_zero,
          BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
        have v32 := v.isLt
        simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
          Nat.mod_eq_of_lt (show v.toNat < 4294967296 from v32),
          Nat.mod_eq_of_lt (show v.toNat < 18446744073709551616 by omega), BitVec.ofNat_toNat]
        rfl

private theorem old_index (v : BitVec 32) :
    (UInt64.ofBitVec ((v ^^^ 63).setWidth 64)).toNat % 64 = 63-v.toNat%64 := by
  simp only [UInt64.toNat_ofBitVec, BitVec.toNat_setWidth]
  rw [show ∀ a : Nat, a % 2^64 % 64 = a % 64 by omega, BitVec.toNat_xor]
  change (v.toNat ^^^ 63) % 64 = 63-v.toNat%64
  rw [show (v.toNat ^^^ 63)%64 = v.toNat%64 ^^^ 63 from Nat.xor_mod_two_pow (n := 6)]
  exact (show ∀ k : Fin 64, k.val ^^^ 63 = 63-k.val by decide +kernel) ⟨_,Nat.mod_lt _ (by decide)⟩

def afterTest (s : MachineData) (v : BitVec 32) (word : BitVec 64) (bit : Bool) : Reg64s :=
  {lookupRegs s v with
    rax := .ofBitVec (word ^^^ (1#64 <<< (63-v.toNat%64)))
    rbx := addEdge s.regs.rbx s.regs.r11 bit}

/-- An arbitrary labelled column in the concrete inner loop loads its
permuted vertex and updates exactly the candidate-row bit for that edge. -/
theorem input_bit (s : MachineData) (v : BitVec 32) (row : VSet n)
    (lab : Mem.loadInt s.dmem (s.regs.r15.toBitVec + s.regs.r10.toBitVec * 4#64) 4 = some (v.toNat : Int))
    (graph : Mem.loadInt s.dmem (s.regs.rsi.toBitVec + BitVec.ofNat 64 (v.toNat/64) * 8#64) 8 =
      some ((denseRowWord row.toNat (v.toNat / 64)).toNat : Int)) :
    Sweep.At search 402 s fun t => t.pc = executable.addrOf 410 ∧
      t.data.regs = afterTest s v (denseRowWord row.toNat (v.toNat / 64)) (row.mem v.toNat) ∧
      t.data.dmem = s.dmem := by
  apply eventually_trans _ _ _ _ (lookup_column s v lab)
  rintro ⟨e,pc⟩ ⟨where_,rg,dm⟩
  change pc = _ at where_
  subst pc
  change e.regs = lookupRegs s v at rg
  change e.dmem = s.dmem at dm
  have divide : (v >>> (6 : Nat)).setWidth 64 = BitVec.ofNat 64 (v.toNat/64) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := v.isLt
    omega
  apply eventually_weaken _ _ _ _ _ (bit_test e _ (by simpa only [rg,dm,lookupRegs,divide] using graph))
  rintro t ⟨pc,regs,mem⟩
  refine ⟨pc,?_,mem.trans dm⟩
  have bit := denseRowWord_mem row v.toNat
  rw [BitVec.getMsbD_eq_getLsbD] at bit
  simp only [Nat.mod_lt _ (by decide : 0 < 64), decide_true, Bool.true_and] at bit
  simpa only [rg,lookupRegs,afterTest,old_index,bit] using regs

theorem guard (s : MachineData) (n i : Nat) (nb : n < 2^31) (ib : i < 2^31)
    (ix : s.regs.r10 = .ofNat i)
    (size : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 64#64) 4 = some (n : Int)) :
    Sweep.At search 399 s fun t => t.pc = executable.addrOf (if i < n then 402 else 414) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  have lbl : search[399]? = some (.label (Sweep.labelAt search 399)) := rfl
  have cmp : search[400]? = some ⸨dir| cmpl 64(%r12), %r10d ⸩ := rfl
  have jge : search[401]? = some (.instr (.regular .W64 .W64 (.jcc .ge (Sweep.labelAt search 414)))) := rfl
  have loc : search.findIdx? (·.isLabel (Sweep.labelAt search 414)) = some 414 := by decide +kernel
  have sx (k : Nat) (h : k < 2^31) : (BitVec.ofNat 32 k).toInt = (k : Int) := by
    rw [← BitVec.ofInt_natCast]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have diff : (BitVec.ofNat 32 i - BitVec.ofNat 32 n).toInt = (i : Int) - n := by
    rw [BitVec.toInt_sub,sx _ ib,sx _ nb,Int.bmod_eq_of_le] <;> omega
  have sign : (BitVec.ofNat 32 i - BitVec.ofNat 32 n).msb = decide (i < n) := by
    rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero, diff]
    have eq : (i : Int) - n < 0 ↔ i < n := by omega
    simp only [eq]
  apply step_at lbl
  apply step_at cmp
  sym => kstep 0; tactic =>
    autom_access
    simp only [show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 by rfl]
    rw [size]
    simp only [Kraken.Effects.All]
    apply Sweep.branch _ jge loc
    apply Eventually.done
    refine ⟨?_,rfl,rfl⟩
    simp (config := {zetaDelta := true}) [CondCode.interp,ix,
      Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega),sx _ ib,sx _ nb,sign,diff]
    by_cases h : i < n <;> simp [h, show (n ≤ i) ↔ ¬i < n by omega] <;> rfl

def advance (s : MachineData) (i : Nat) : Reg64s :=
  {s.regs with r10 := .ofNat (i+1), r11 := .ofBitVec (s.regs.r11.toBitVec >>> (1 : Nat))}

theorem advance_bit (s : MachineData) (i : Nat) (ib : i+1 < 2^32) (ix : s.regs.r10 = .ofNat i) :
    Sweep.At search 410 s fun t => t.pc = executable.addrOf (if s.regs.r11.toBitVec >>> (1 : Nat) = 0#64 then 414 else 399) ∧
      t.data.regs = advance s i ∧ t.data.dmem = s.dmem := by
  have lbl : search[410]? = some (.label (Sweep.labelAt search 410)) := rfl
  have inc : search[411]? = some ⸨dir| incl %r10d ⸩ := rfl
  have shr : search[412]? = some ⸨dir| shrq %r11 ⸩ := rfl
  have jnz : search[413]? = some (.instr (.regular .W64 .W64 (.jcc .ne (Sweep.labelAt search 399)))) := rfl
  have loc : search.findIdx? (·.isLabel (Sweep.labelAt search 399)) = some 399 := by decide +kernel
  apply step_at lbl
  apply step_at inc
  apply step_at shr
  sym => kstep 0; tactic =>
    simp (config := {zetaDelta := true}) [Kraken.Effects.All]
    repeat' apply And.intro
    all_goals
      apply Sweep.branch _ jnz loc
      apply Eventually.done
      refine ⟨?_,?_,rfl⟩
      · simp (config := {zetaDelta := true}) [CondCode.interp]
        split <;> rfl
      · simp (config := {zetaDelta := true}) [advance, ix, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
        apply UInt64.toBitVec_inj.mp
        change ((BitVec.ofNat 32 i + 1#32).setWidth 64) = _
        rw [show BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i+1) by rw [BitVec.ofNat_add]]
        rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) ib, BitVec.ofNat_add]
        change BitVec.ofNat 64 i + 1#64 = (UInt64.ofNat i).toBitVec + 1#64
        rfl

def mask (k : Nat) : UInt64 := .ofNat (2^k)

private theorem down (k : Nat) (b : k+1 < 64) :
    (mask (k+1)).toBitVec >>> (1 : Nat) = (mask k).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.pow_lt_pow_of_lt (a := 2) (by decide) b
  have h' := Nat.pow_lt_pow_of_lt (a := 2) (by decide) (show k < 64 by omega)
  simp [mask,UInt64.toBitVec_ofNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h',Nat.pow_succ]
  rw [Nat.mod_eq_of_lt (by simpa [Nat.pow_succ] using h)]
  omega

private theorem mask_ne (k : Nat) (b : k < 64) : (mask k).toBitVec ≠ 0#64 := by
  intro e
  have h := congrArg BitVec.toNat e
  have pw := Nat.pow_lt_pow_of_lt (a := 2) (by decide) b
  simp [mask,UInt64.toBitVec_ofNat,Nat.mod_eq_of_lt pw] at h

def collect (n : Nat) (edgeAt : Nat → Bool) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | k+1, col, acc =>
    if col < n then collect n edgeAt k (col+1) (addEdge acc (mask k) (edgeAt col)) else acc

structure Region where
  rowIndex : UInt64
  wordIndex : UInt64
  context : UInt64
  labels : UInt64
  rowPtr : UInt64
  output : UInt64
  stack : UInt64
  mode : UInt64
  searchState : UInt64
  node : UInt64

def region (s : MachineData) : Region :=
  ⟨s.regs.r8,s.regs.r9,s.regs.r12,s.regs.r15,s.regs.rsi,s.regs.rdi,s.regs.rsp,s.regs.rbp,s.regs.r14,s.regs.r13⟩

structure RowMemory (μ : DataMem) (r : Region) (n : Nat) (lab : Nat → BitVec 32) (row : VSet n) : Prop where
  size : Mem.loadInt μ (r.context.toBitVec + 64#64) 4 = some (n : Int)
  label : ∀ c < n, Mem.loadInt μ (r.labels.toBitVec + (UInt64.ofNat c).toBitVec * 4#64) 4 =
    some ((lab c).toNat : Int)
  graph : ∀ c < n, Mem.loadInt μ (r.rowPtr.toBitVec + BitVec.ofNat 64 ((lab c).toNat/64) * 8#64) 8 =
    some ((denseRowWord row.toNat ((lab c).toNat/64)).toNat : Int)

/-- Executes every bit of one word in the linked row builder. It stops at
an exhausted mask or the last vertex in a partial final word. -/
theorem collect_loop (s : MachineData) (n col k : Nat) (lab : Nat → BitVec 32) (row : VSet n)
    (nb : n < 2^31) (ib : col < 2^31) (kb : k < 64)
    (ix : s.regs.r10 = .ofNat col) (m : s.regs.r11 = mask k)
    (μ : RowMemory s.dmem (region s) n lab row) :
    Sweep.At search 399 s fun t => t.pc = executable.addrOf 414 ∧
      t.data.regs.rbx = collect n (fun c => row.mem (lab c).toNat) (k+1) col s.regs.rbx ∧
      t.data.regs.r10 = .ofNat (min (col + k+1) (max n col)) ∧ region t.data = region s ∧ t.data.dmem = s.dmem := by
  induction k generalizing s col with
  | zero | succ k ih =>
    apply eventually_trans _ _ _ _ (guard s n col nb ib ix μ.size)
    rintro ⟨d,pc⟩ ⟨loc,regs,mem⟩
    change pc = _ at loc
    change d.regs = _ at regs
    change d.dmem = _ at mem
    by_cases yes : col < n
    · simp only [yes,ite_true] at loc
      subst pc
      apply eventually_trans _ _ _ _ (input_bit d (lab col) row
        (by simpa [regs,mem,ix,region] using μ.label col yes)
        (by simpa [regs,mem,region] using μ.graph col yes))
      rintro ⟨e,pc⟩ ⟨loc',regs',mem'⟩
      change pc = _ at loc'
      subst pc
      change e.regs = _ at regs'
      change e.dmem = _ at mem'
      apply eventually_trans _ _ _ _ (advance_bit e col (by omega) (by simp [regs',afterTest,lookupRegs,regs,ix]))
      rintro ⟨f,pc⟩ ⟨loc'',regs'',mem''⟩
      change pc = _ at loc''
      change f.regs = _ at regs''
      change f.dmem = _ at mem''
      simp only [regs',afterTest,lookupRegs,regs,m] at loc''
      first
      | guard_hyp kb : 0 < 64
        change pc = executable.addrOf 414 at loc''
        subst pc
        apply Eventually.done
        refine ⟨rfl,?_,?_,?_,mem''.trans (mem'.trans mem)⟩
        · simp [regs'',advance,regs',afterTest,lookupRegs,regs,m,collect,yes]
        · simp [regs'',advance,show min (col+0+1) (max n col) = col+1 by omega]
        · simp [region,regs'',advance,regs',afterTest,lookupRegs,regs]
      | rw [down k kb,if_neg (mask_ne k (by omega))] at loc''
        subst pc
        have rg : region f = region s := by simp [region,regs'',advance,regs',afterTest,lookupRegs,regs]
        have dm := mem''.trans (mem'.trans mem)
        apply eventually_weaken _ _ _ _ _ (ih f (col+1) (by omega) (by omega)
          (by simp [regs'',advance]) (by
            simp only [regs'',advance,regs',afterTest,lookupRegs,regs,m,down k kb,UInt64.ofBitVec_toBitVec])
          (by simpa only [rg,dm] using μ))
        rintro t ⟨end_,bits,ix',rg',dm'⟩
        refine ⟨end_,?_,?_,rg'.trans rg,dm'.trans dm⟩
        · simpa only [collect,yes,ite_true,regs'',advance,regs',afterTest,lookupRegs,regs,m] using bits
        · rw [ix']
          congr 1
          omega
    · simp only [yes,ite_false] at loc
      subst pc
      apply Eventually.done
      refine ⟨rfl,?_,?_,?_,mem⟩
      · simp [collect,yes,regs]
      · change d.regs.r10 = _
        rw [regs,ix]
        congr 1
        omega
      · simp [region,regs]

end NautyVerified.Standalone.CanonCompare
