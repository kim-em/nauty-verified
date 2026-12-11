import CanonicalRow

namespace NautyVerified.Standalone.CanonCompare
open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000

theorem advance_word (s : MachineData) (j m : Nat) (jb : j+1 < 2^31) (mb : m < 2^31)
    (index : s.regs.r9 = .ofNat j)
    (width : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 68#64) 4 = some (m : Int)) :
    Sweep.At search 423 s fun t => t.pc = executable.addrOf (if j+1 < m then 396 else 428) ∧
      t.data.regs = {s.regs with rdi := s.regs.rdi+8, r9 := .ofNat (j+1)} ∧ t.data.dmem = s.dmem := by
  have lbl : search[423]? = some (.label (Sweep.labelAt search 423)) := rfl
  have add : search[424]? = some ⸨dir| addq $8, %rdi ⸩ := rfl
  have inc : search[425]? = some ⸨dir| incl %r9d ⸩ := rfl
  have cmp : search[426]? = some ⸨dir| cmpl 68(%r12), %r9d ⸩ := rfl
  have jl : search[427]? = some (.instr (.regular .W64 .W64 (.jcc .l (Sweep.labelAt search 396)))) := rfl
  have idx : search.findIdx? (·.isLabel (Sweep.labelAt search 396)) = some 396 := by decide +kernel
  have sx (k : Nat) (h : k < 2^31) : (BitVec.ofNat 32 k).toInt = (k : Int) := by
    rw [← BitVec.ofInt_natCast]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have diff : (BitVec.ofNat 32 (j+1) - BitVec.ofNat 32 m).toInt = (j+1 : Nat) - (m : Int) := by
    rw [BitVec.toInt_sub,sx _ jb,sx _ mb,Int.bmod_eq_of_le] <;> omega
  have sign : (BitVec.ofNat 32 (j+1) - BitVec.ofNat 32 m).msb = decide (j+1 < m) := by
    rw [← BitVec.slt_zero_eq_msb, BitVec.slt_eq_decide, BitVec.toInt_zero, diff]
    have eq : ((j+1 : Nat) : Int) - m < 0 ↔ j+1 < m := by omega
    simp only [eq]
  apply step_at lbl
  apply step_at add
  apply step_at inc
  apply step_at cmp
  sym => kstep 0; tactic =>
    autom_access
    simp only [show BitVec.ofInt 64 (Int64.toInt 68) = 68#64 by rfl,width,Kraken.Effects.All]
    apply Sweep.branch _ jl idx
    apply Eventually.done
    refine ⟨?_,?_,rfl⟩
    · simp (config := {zetaDelta := true}) [CondCode.interp,index,
        Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^32 by omega),
        ← BitVec.ofNat_add, sx _ jb,sx _ mb,sign,diff]
      rfl
    · simp (config := {zetaDelta := true}) [index,Nat.mod_eq_of_lt (show j<2^64 by omega),←BitVec.ofNat_add]
      refine ⟨UInt64.add_comm _ _,?_⟩
      apply UInt64.toBitVec_inj.mp
      change (BitVec.ofNat 32 (j+1)).setWidth 64 = (UInt64.ofNat j+1).toBitVec
      rw [BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega),BitVec.ofNat_add]
      rfl

def wordAddr (base : UInt64) (j : Nat) := base + UInt64.ofNat (8*j)

theorem wordAddr_next (base : UInt64) (j : Nat) : wordAddr base (j+1) = wordAddr base j+8 := by
  simp [wordAddr,Nat.mul_add,UInt64.ofNat_add,UInt64.add_assoc]

/-- Execute the linked comparison from the start of an equal-prefix word
through its last bit, the equality fallthrough and the next word guard. -/
theorem equal_word (s : MachineData) (ctx : Ctx n) (lab : Array Nat) (i w m : Nat)
    (nb : n < 2^31) (start : 64*w < n) (now : w < m) (mb : m < 2^31)
    (col : s.regs.r10 = .ofNat (64*w)) (word : s.regs.r9 = .ofNat w)
    (perm : Labels n lab) (mode : s.regs.rbp = 0)
    (μ : RowMemory s.dmem (region s) n (lab32 lab) ctx.g[lab[i]!]!)
    (width : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 68#64) 4 = some (m : Int))
    (stored : Mem.loadInt s.dmem s.regs.rdi.toBitVec 8 = some ((denseRowWord (orderedRow ctx lab i).toNat w).toNat : Int)) :
    Sweep.At search 396 s fun t => t.pc = executable.addrOf (if w+1 < m then 396 else 428) ∧
      region t.data = {region s with output := s.regs.rdi+8, wordIndex := .ofNat (w+1)} ∧
      t.data.regs.r10 = .ofNat (min (64*w+64) n) ∧ t.data.dmem = s.dmem := by
  apply eventually_trans _ _ _ _ (candidate_word s ctx lab i w nb start col perm mode μ)
  rintro ⟨d,pc⟩ ⟨loc,got,ix,rg,dm⟩
  change pc = _ at loc
  subst pc
  change d.regs.rbx.toBitVec = _ at got
  change region d = region s at rg
  change d.dmem = s.dmem at dm
  have out : d.regs.rdi = s.regs.rdi := congrArg Region.output rg
  apply eventually_trans _ _ _ _ (compare_word d _ _ got (by simpa only [dm,out] using stored))
  rintro ⟨e,pc⟩ ⟨loc,regs,mem⟩
  change pc = _ at loc
  simp only [Nat.lt_irrefl,ite_false] at loc
  subst pc
  change e.regs = _ at regs
  change e.dmem = _ at mem
  have eix : e.regs.r9 = s.regs.r9 := (congrArg (·.r9) regs).trans (congrArg Region.wordIndex rg)
  have ebase : e.regs.r12 = s.regs.r12 := (congrArg (·.r12) regs).trans (congrArg Region.context rg)
  apply eventually_weaken _ _ _ _ _ (advance_word e w m (by omega) mb (eix.trans word)
    (by simpa only [mem,dm,ebase] using width))
  rintro t ⟨loc,regs',mem'⟩
  refine ⟨loc, ?_, by rw [regs',regs]; exact ix, mem'.trans (mem.trans dm)⟩
  simp only [region,regs',regs,out]
  cases rg':region s
  all_goals simp [region] at rg rg' ⊢
  grind

/-- Execute all preceding equal words in the row and continue at its
first mismatch. This induction includes the repeated physical graph and
permutation reads on each trip through the canonical comparison loop. -/
theorem row_prefix (s : MachineData) (ctx : Ctx n) (lab : Array Nat) (base : UInt64)
    (i w count m : Nat) (nb : n < 2^31) (mb : m < 2^31)
    (last : w+count < m) (inside : 64*(w+count) < n)
    (col : s.regs.r10 = .ofNat (64*w)) (word : s.regs.r9 = .ofNat w)
    (ptr : s.regs.rdi = wordAddr base w) (perm : Labels n lab) (mode : s.regs.rbp = 0)
    (μ : RowMemory s.dmem (region s) n (lab32 lab) ctx.g[lab[i]!]!)
    (width : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 68#64) 4 = some (m : Int))
    (stored : ∀ k, w ≤ k → k < w+count → Mem.loadInt s.dmem (wordAddr base k).toBitVec 8 =
      some ((denseRowWord (orderedRow ctx lab i).toNat k).toNat : Int)) :
    Sweep.At search 396 s fun t => t.pc = executable.addrOf 396 ∧
      region t.data = {region s with output := wordAddr base (w+count),wordIndex := .ofNat (w+count)} ∧
      t.data.regs.r10 = .ofNat (64*(w+count)) ∧ t.data.dmem = s.dmem := by
  induction count generalizing s w with
  | zero =>
    apply Eventually.done
    refine ⟨rfl,?_,by simpa using col,rfl⟩
    simp [region,ptr,word]
  | succ k ih =>
    apply eventually_trans _ _ _ _ (equal_word s ctx lab i w m nb (by omega) (by omega) mb
      col word perm mode μ width (by simpa only [ptr] using stored w (by omega) (by omega)))
    rintro ⟨d,pc⟩ ⟨loc,rg,ix,dm⟩
    change pc = _ at loc
    simp only [show w+1<m by omega,ite_true] at loc
    subst pc
    change region d = _ at rg
    change d.regs.r10 = _ at ix
    change d.dmem = _ at dm
    have r12 : d.regs.r12 = s.regs.r12 := congrArg Region.context rg
    have r15 : d.regs.r15 = s.regs.r15 := congrArg Region.labels rg
    have rsi : d.regs.rsi = s.regs.rsi := congrArg Region.rowPtr rg
    have mu' : RowMemory d.dmem (region d) n (lab32 lab) ctx.g[lab[i]!]! := by
      obtain ⟨a,b,c⟩ := μ
      exact ⟨by simpa only [region,dm,r12] using a,by simpa only [region,dm,r15] using b,
        by simpa only [region,dm,rsi] using c⟩
    have eq : w+1+k=w+(k+1) := by omega
    have out : d.regs.rdi = s.regs.rdi+8 := congrArg Region.output rg
    apply eventually_weaken _ _ _ _ _ (ih d (w+1) (by omega) (by omega)
      (by rw [ix]; congr 1; omega) (congrArg Region.wordIndex rg)
      (by rw [wordAddr_next,out,ptr]) ((congrArg Region.mode rg).trans mode) mu'
      (by simpa only [dm,r12] using width) (fun j lo hi => by
        simpa only [dm] using stored j (by omega) (by omega)))
    rintro t ⟨loc,rg',ix',dm'⟩
    exact ⟨loc,by simpa only [rg,eq] using rg',by simpa only [eq] using ix',dm'.trans dm⟩

def rowAddr (graph : UInt64) (m v : Nat) : UInt64 :=
  .ofBitVec (graph.toBitVec + ((BitVec.ofNat 64 v * BitVec.ofNat 64 m) <<< (3 : Nat)))

theorem row_arguments (s : MachineData) (v m : Nat) (vb : v < 2^31) (mb : m < 2^31) (graph : UInt64)
    (label : Mem.loadInt s.dmem (s.regs.r15.toBitVec + s.regs.r8.toBitVec*4#64) 4 = some (v : Int))
    (width : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 68#64) 4 = some (m : Int))
    (graphBase : Mem.loadInt s.dmem s.regs.r12.toBitVec 8 = some (graph.toNat : Int)) :
    Sweep.At search 389 s fun t => t.pc = executable.addrOf 396 ∧
      t.data.regs = {s.regs with rsi := rowAddr graph m v, rax := .ofNat m, r9 := 0, r10 := 0} ∧ t.data.dmem = s.dmem := by
  have a : search[389]? = some ⸨dir| movl (%r15,%r8,4), %esi ⸩ := rfl
  have b : search[390]? = some ⸨dir| movl 68(%r12), %eax ⸩ := rfl
  have c : search[391]? = some ⸨dir| imulq %rax, %rsi ⸩ := rfl
  have d : search[392]? = some ⸨dir| shlq $3, %rsi ⸩ := rfl
  have e : search[393]? = some ⸨dir| addq (%r12), %rsi ⸩ := rfl
  have f : search[394]? = some ⸨dir| xorl %r9d, %r9d ⸩ := rfl
  have g : search[395]? = some ⸨dir| xorl %r10d, %r10d ⸩ := rfl
  apply step_at a
  sym => kstep 0; tactic =>
    autom_access
    rw [label]
    simp only [Kraken.Effects.All]
    apply step_at b
    sym => kstep 0; tactic =>
      autom_access
      simp only [show BitVec.ofInt 64 (Int64.toInt 68) = 68#64 by rfl,width,Kraken.Effects.All]
      apply step_at c
      sym => kstep 0; tactic =>
        apply step_at d
        sym => kstep 0; tactic =>
          simp (config := {zetaDelta := true}) [Kraken.Effects.All]
          repeat' apply And.intro
          all_goals apply step_at e
          all_goals sym => kstep 0; tactic =>
            autom_access
            rw [graphBase]
            simp only [Kraken.Effects.All]
            apply step_at f
            sym => kstep 0; tactic =>
              apply step_at g
              sym => kstep 0; tactic =>
                apply Eventually.done
                refine ⟨rfl,?_,rfl⟩
                simp (config := {zetaDelta := true}) [rowAddr, Nat.mod_eq_of_lt (show v<2^32 by omega),
                  Nat.mod_eq_of_lt (show m<2^32 by omega), Nat.mod_eq_of_lt (show v<2^64 by omega),
                  Nat.mod_eq_of_lt (show m<2^64 by omega)]
                constructor
                · exact UInt64.toBitVec_inj.mp (BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega : m < 2^32))
                · congr 1
                  apply UInt64.toBitVec_inj.mp
                  change BitVec.ofNat 64 (v*m % 2^64) = BitVec.ofNat 64 v * BitVec.ofNat 64 m
                  rw [←BitVec.ofNat_mul]
                  apply BitVec.eq_of_toNat_eq; simp

theorem row_guard (s : MachineData) (n i : Nat) (nb : n < 2^31) (ib : i < 2^31)
    (ix : s.regs.r8 = .ofNat i)
    (size : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 64#64) 4 = some (n : Int)) :
    Sweep.At search 386 s fun t => t.pc = executable.addrOf (if i < n then 389 else 430) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  have lbl : search[386]? = some (.label (Sweep.labelAt search 386)) := rfl
  have cmp : search[387]? = some ⸨dir| cmpl 64(%r12), %r8d ⸩ := rfl
  have jge : search[388]? = some (.instr (.regular .W64 .W64 (.jcc .ge (Sweep.labelAt search 430)))) := rfl
  have loc : search.findIdx? (·.isLabel (Sweep.labelAt search 430)) = some 430 := by decide +kernel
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

def imageRow (base : UInt64) (m i : Nat) := wordAddr base (m*i)

structure GraphImage (μ : DataMem) (context labels : UInt64) (graph canon : UInt64)
    (ctx : Ctx n) (lab : Array Nat) (canonical : Array (VSet n)) (m : Nat) : Prop where
  size : Mem.loadInt μ (context.toBitVec + 64#64) 4 = some (n : Int)
  width : Mem.loadInt μ (context.toBitVec + 68#64) 4 = some (m : Int)
  graphBase : Mem.loadInt μ context.toBitVec 8 = some (graph.toNat : Int)
  label : ∀ c < n, Mem.loadInt μ (labels.toBitVec + (UInt64.ofNat c).toBitVec*4#64) 4 = some (lab[c]! : Int)
  word : ∀ v < n, ∀ w < m, Mem.loadInt μ ((rowAddr graph m v).toBitVec + BitVec.ofNat 64 w * 8#64) 8 =
    some ((denseRowWord ctx.g[v]!.toNat w).toNat : Int)
  canonicalWord : ∀ i < n, ∀ w < m, Mem.loadInt μ (wordAddr (imageRow canon m i) w).toBitVec 8 =
    some ((denseRowWord canonical[i]!.toNat w).toNat : Int)

theorem prepare_row (s : MachineData) (ctx : Ctx n) (lab : Array Nat) (canonical : Array (VSet n))
    (m i : Nat) (graph canon : UInt64) (nb : n < 2^31) (mb : m < 2^31)
    (hi : i < n) (perm : Labels n lab) (idx : s.regs.r8 = .ofNat i)
    (image : GraphImage s.dmem s.regs.r12 s.regs.r15 graph canon ctx lab canonical m) :
    Sweep.At search 386 s fun t => t.pc = executable.addrOf 396 ∧
      t.data.regs = {s.regs with rsi := rowAddr graph m lab[i]!, rax := .ofNat m, r9 := 0, r10 := 0} ∧ t.data.dmem = s.dmem := by
  apply eventually_trans _ _ _ _ (row_guard s n i nb (by omega) idx image.size)
  rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  simp only [hi,ite_true] at loc
  subst pc
  change d.regs = s.regs at rg
  change d.dmem = s.dmem at dm
  have vb := perm.bound i hi
  apply eventually_weaken _ _ _ _ _ (row_arguments d lab[i]! m (by omega) mb graph
    (by simpa only [dm,rg,idx] using image.label i hi) (by simpa only [dm,rg] using image.width)
    (by simpa only [dm,rg] using image.graphBase))
  rintro t ⟨pc,regs,mem⟩
  exact ⟨pc, by simpa only [rg] using regs,mem.trans dm⟩

theorem row_reads (s : MachineData) (ctx : Ctx n) (lab : Array Nat) (canonical : Array (VSet n))
    (m i : Nat) (graph canon : UInt64) (nb : n < 2^31) (width : n ≤ 64*m) (hi : i < n)
    (perm : Labels n lab) (row : s.regs.rsi = rowAddr graph m lab[i]!)
    (image : GraphImage s.dmem s.regs.r12 s.regs.r15 graph canon ctx lab canonical m) :
    RowMemory s.dmem (region s) n (lab32 lab) ctx.g[lab[i]!]! := by
  constructor
  · exact image.size
  · intro c hc
    have v := perm.bound c hc
    simpa [region,lab32,Nat.mod_eq_of_lt (show lab[c]! < 4294967296 by omega)] using image.label c hc
  · intro c hc
    have v := perm.bound c hc
    have r := image.word lab[i]! (perm.bound i hi) (lab[c]!/64) (by omega)
    simpa [region,row,lab32,Nat.mod_eq_of_lt (show lab[c]! < 4294967296 by omega)] using r

end NautyVerified.Standalone.CanonCompare
