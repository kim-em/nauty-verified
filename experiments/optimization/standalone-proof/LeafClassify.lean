import SearchAutom
import SweepDispatch

namespace NautyVerified.Standalone.LeafClassify
open Kraken.X64.Parser LinkedSearch Autom Hex.GraphIso.Nauty
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000

def returnPC := executable.addrOf 199

def pushed (s : MachineData) : MachineData :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, dmem := Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 returnPC.toBitVec.toInt}

/-- The two instructions following the policy's physical isautom call choose
the first-automorphism path or fall through to canonical comparison. -/
theorem dispatch_result (s : MachineData) (answer : Bool)
    (eq : s.regs.rax = if answer then 1 else 0) :
    Sweep.At search 199 s fun t => t.pc = executable.addrOf (if answer then 236 else 201) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  have test : search[199]? = some ⸨dir| testl %eax, %eax ⸩ := rfl
  have jnz : search[200]? = some (.instr (.regular .W64 .W64 (.jcc .ne (Sweep.labelAt search 236)))) := rfl
  have dest : search.findIdx? (·.isLabel (Sweep.labelAt search 236)) = some 236 := by decide +kernel
  apply step_at test
  sym => kstep 0; tactic =>
    apply Sweep.branch _ jnz dest
    cases answer <;> simp (config := {zetaDelta := true}) [CondCode.interp, eq]
    all_goals apply Eventually.done; exact ⟨rfl,rfl,rfl⟩

theorem call_autom (s : MachineData) (g : AutomGraph) (rows : Array (VSet g.n)) (perm : Array Nat)
    (room : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some v)
    (args : PhysicalInput g returnPC (pushed s))
    (image : ∀ i < g.n, ∀ w, g.rows i w = denseRowWord rows[i]!.toNat w)
    (lookup : ∀ i < g.n, (g.perm i).toNat = perm[i]!)
    (symm : ∀ i < g.n, ∀ j < g.n, edge g.rows i j = edge g.rows j i)
    (loopless : ∀ i < g.n, edge g.rows i i = false) :
    let answer := Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm
    Sweep.At search 198 s fun t => t.pc = executable.addrOf (if answer then 236 else 201) ∧
      AutomReturn (pushed s) t.data answer := by
  have call : search[198]? = some ⸨dir| callq isautom ⸩ := rfl
  have loc : search.findIdx? (·.isLabel "isautom") = some LinkedSearch.isautom := by decide +kernel
  apply eventually_trans _ _ _ _ (Sweep.direct_call s call loc room)
  rintro ⟨d,pc⟩ ⟨pcEq, regs, mem⟩
  change pc = executable.addrOf LinkedSearch.isautom at pcEq
  subst pc
  have pre := search_isautom_hex g returnPC rows perm image lookup symm loopless
  change d.regs = (pushed s).regs at regs
  change d.dmem = (pushed s).dmem at mem
  have entry : PhysicalInput g returnPC d := by
    obtain ⟨memory,counts,words,graph,perm,flag⟩ := args
    constructor
    · obtain ⟨image,ret,room,graphApart,permApart⟩ := memory
      constructor
      · simpa only [mem] using image
      · simpa only [regs,mem] using ret
      · simpa only [regs,mem] using room
      · simpa only [regs] using graphApart
      · simpa only [regs] using permApart
    · simpa only [regs] using counts
    · simpa only [regs] using words
    · simpa only [regs] using graph
    · simpa only [regs] using perm
    · simpa only [regs] using flag
  have go := pre d entry
  have addr := @Kraken.label?_eq_some_addrOf _ _ search layout.toLayout "isautom" LinkedSearch.isautom loc
  change (@Kraken.Labels.label? executable.labels "isautom") = some (executable.addrOf LinkedSearch.isautom) at addr
  have atEntry (o : Option Int64) (h : o.isSome) : o.get h = o.getD 0 := by cases o <;> simp_all
  simp only [atEntry] at go
  change Eventually (step1 executable) _ ⟨d,(@Kraken.Labels.label? executable.labels "isautom").getD 0⟩ at go
  rw [addr] at go
  apply eventually_trans _ _ _ _ go
  rintro ⟨e,pc⟩ ⟨back,result⟩
  change pc = returnPC at back
  subst pc
  apply eventually_weaken _ _ _ _ _ (dispatch_result e _ result.result)
  rintro ⟨f,pc⟩ ⟨where_,regs',mem'⟩
  refine ⟨where_, ?_⟩
  obtain ⟨v,sp,bx,bp,r12,r13,r14,r15,out⟩ := result
  have out' : f.dmem = (savedState (pushed s)).dmem := by
    change f.dmem = e.dmem at mem'
    rw [mem',out]
    simp only [savedState,List.foldl_cons,List.foldl_nil,NautyVerified.Standalone.pushed,regs,mem]
  constructor
  all_goals first | exact out'
                  | rw [regs',v] | rw [regs',sp,regs] | rw [regs',bx,regs] | rw [regs',bp,regs]
                  | rw [regs',r12,regs] | rw [regs',r13,regs] | rw [regs',r14,regs] | rw [regs',r15,regs]

local macro "load_arg" h:Lean.Parser.Tactic.rwRule : tactic => `(tactic|
  (simp (config := {zetaDelta := true}) only [address_size, Width.bits, Width.bytes,
       BitVec.setWidth_eq, BitVec.ofInt_toInt, BitVec.ofNat_uInt64ToNat, Int64.reduceToInt,
       BitVec.ofInt_ofNat, show BitVec.ofInt 64 0 = 0#64 by rfl, BitVec.add_zero, MachineData.load, Kraken.Effects.All_require_read_access]
   rw [$h]
   simp only [Kraken.Effects.All, BitVec.ofInt_natCast, BitVec.ofNat_toNat]))

def arguments (s : MachineData) (g : AutomGraph) (flag : BitVec 32) : Reg64s :=
  {s.regs with rdi := .ofBitVec g.base, rsi := .ofBitVec g.permBase, rdx := .ofBitVec (flag.setWidth 64), rcx := .ofNat g.m, r8 := .ofNat g.n}

structure ArgumentSlots (s : MachineData) (g : AutomGraph) (directed : BitVec 32) : Prop where
  base : Mem.loadInt s.dmem s.regs.r12.toBitVec 8 = some (g.base.toNat : Int)
  perm : Mem.loadInt s.dmem (s.regs.r14.toBitVec + 40#64) 8 = some (g.permBase.toNat : Int)
  flag : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 76#64) 4 = some (directed.toNat : Int)
  words : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 68#64) 4 = some (g.m : Int)
  count : Mem.loadInt s.dmem (s.regs.r12.toBitVec + 64#64) 4 = some (g.n : Int)

theorem load_arguments (s : MachineData) (g : AutomGraph) (flag : BitVec 32) (slots : ArgumentSlots s g flag) :
    Sweep.At search 193 s fun t => t.pc = executable.addrOf 198 ∧ t.data.regs = arguments s g flag ∧
      t.data.dmem = s.dmem := by
  have c193 : search[193]? = some ⸨dir| movq (%r12), %rdi ⸩ := rfl
  have h193 := slots.base
  have c194 : search[194]? = some ⸨dir| movq 40(%r14), %rsi ⸩ := rfl
  have h194 := slots.perm
  have c195 : search[195]? = some ⸨dir| movl 76(%r12), %edx ⸩ := rfl
  have h195 := slots.flag
  have c196 : search[196]? = some ⸨dir| movl 68(%r12), %ecx ⸩ := rfl
  have h196 := slots.words
  have c197 : search[197]? = some ⸨dir| movl 64(%r12), %r8d ⸩ := rfl
  have h197 := slots.count
  apply step_at c193
  sym => kstep 0; tactic =>
    load_arg h193
    apply step_at c194
    sym => kstep 0; tactic =>
      load_arg h194
      apply step_at c195
      sym => kstep 0; tactic =>
        load_arg h195
        apply step_at c196
        sym => kstep 0; tactic =>
          load_arg h196
          apply step_at c197
          sym => kstep 0; tactic =>
            load_arg h197
            apply Eventually.done
            have mw := g.boundM
            have nv := g.boundN
            simp (config := {zetaDelta := true}) [arguments, Nat.mod_eq_of_lt mw,
              Nat.mod_eq_of_lt (show g.n < 2^32 by omega)]
            refine ⟨rfl, ?_, ?_⟩
            · exact UInt64.toBitVec_inj.mp (BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) mw)
            · exact UInt64.toBitVec_inj.mp (BitVec.setWidth_ofNat_of_le_of_lt (by decide : 32 ≤ 64) (by omega))

/-- At a terminal with a first-path code tie, the expensive automorphism
check is the condition for taking HexGraphIso's autoFirst arm. -/
theorem classify_autoFirst (ctx : Ctx n) (level : Nat) (st : Search n)
    (agree : st.eqlevFirst = level)
    (pass : Hex.GraphIso.Nauty.isautom ctx (scatter st.firstlab st).workperm = true) :
    classify ctx level n st = (.autoFirst, scatter st.firstlab st) := by
  simp [classify, agree, pass]

theorem accepted_exit (level : Nat) (st : Search n) :
    let deepest := if level > st.maxlevel then {st with maxlevel := level} else st
    let recorded := Hex.GraphIso.Nauty.admit deepest
    leafExit .autoFirst level st =
      (.unwind recorded.gcaFirst false,
        {recorded with numgenerators := recorded.numgenerators + 1, emitted := recorded.emitted.push recorded.workperm}) := by
  dsimp only
  have diff : (Generic.Leaf.autoFirst != Generic.Leaf.internal) = true := by decide
  by_cases deep : level > st.maxlevel <;> simp [leafExit, deep, diff]


/-- From the linked argument loads, execute isautom through the actual CALL and RET,
and follow the returned Boolean to the accept or canonical-comparison branch. -/
theorem expensive_classification (s : MachineData) (g : AutomGraph) (ctx : Ctx g.n)
    (st : Search g.n) (level : Nat) (flag : BitVec 32)
    (agree : st.eqlevFirst = level)
    (slots : ArgumentSlots s g flag)
    (flagOk : flag = 0 ↔ g.directed = false)
    (room : ∃ v, Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8#64) 8 = some v)
    (memory : InitialMemory g (pushed s) returnPC)
    (image : ∀ i < g.n, ∀ w, g.rows i w = denseRowWord ctx.g[i]!.toNat w)
    (lookup : ∀ i < g.n, (g.perm i).toNat = (scatter st.firstlab st).workperm[i]!)
    (symm : ∀ i < g.n, ∀ j < g.n, edge g.rows i j = edge g.rows j i)
    (loopless : ∀ i < g.n, edge g.rows i i = false) :
    let permuted := scatter st.firstlab st
    let answer := Hex.GraphIso.Nauty.isautom ctx permuted.workperm
    Sweep.At search 193 s fun t =>
      t.pc = executable.addrOf (if answer then 236 else 201) ∧
      AutomReturn (pushed s) t.data answer ∧
      (answer = true → classify ctx level g.n st = (.autoFirst, permuted) ∧
        let deepest := if level > permuted.maxlevel then {permuted with maxlevel := level} else permuted
        let recorded := Hex.GraphIso.Nauty.admit deepest
        leafExit .autoFirst level permuted = (.unwind recorded.gcaFirst false,
          {recorded with numgenerators := recorded.numgenerators + 1, emitted := recorded.emitted.push recorded.workperm})) := by
  apply eventually_trans _ _ _ _ (load_arguments s g flag slots)
  rintro ⟨d,pc⟩ ⟨h,regs,mem⟩
  change pc = _ at h
  subst pc
  change d.regs = arguments s g flag at regs
  change d.dmem = s.dmem at mem
  have win : PhysicalInput g returnPC (pushed d) := by
    constructor
    · obtain ⟨gmem,ret,rs,ga,pa⟩ := memory
      constructor
      all_goals first | simpa only [pushed,regs,arguments,mem] using gmem
                      | simpa only [pushed,regs,arguments,mem] using ret
                      | simpa only [pushed,regs,arguments,mem] using rs
                      | simpa only [pushed,regs,arguments,mem] using ga
                      | simpa only [pushed,regs,arguments,mem] using pa
    · simp only [pushed,regs,arguments,low32,UInt64.toBitVec_ofNat]
      apply UInt64.toBitVec_inj.mp
      change ((BitVec.ofNat 64 g.n).setWidth 32).setWidth 64 = _
      rw [BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
      exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by have := g.boundN; omega)
    · simp only [pushed,regs,arguments,low32,UInt64.toBitVec_ofNat]
      apply UInt64.toBitVec_inj.mp
      change ((BitVec.ofNat 64 g.m).setWidth 32).setWidth 64 = _
      rw [BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
      exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) g.boundM
    · simp [pushed, regs, arguments]
    · simp [pushed, regs, arguments]
    · simpa [pushed, regs, arguments, low32] using flagOk
  apply eventually_weaken _ _ _ _ _ (call_autom d g ctx.g (scatter st.firstlab st).workperm
    (by simpa only [mem,regs,arguments] using room) win image lookup symm loopless)
  rintro t ⟨pc,r⟩
  refine ⟨pc,?_,fun yes => ⟨classify_autoFirst ctx level st agree yes, accepted_exit _ _⟩⟩
  obtain ⟨v,sp,bx,bp,r12,r13,r14,r15,out⟩ := r
  constructor
  all_goals first | exact v | simpa only [pushed,regs,arguments] using sp
                  | simpa only [pushed,regs,arguments] using bx | simpa only [pushed,regs,arguments] using bp
                  | simpa only [pushed,regs,arguments] using r12 | simpa only [pushed,regs,arguments] using r13
                  | simpa only [pushed,regs,arguments] using r14 | simpa only [pushed,regs,arguments] using r15
                  | simpa only [savedState,NautyVerified.Standalone.pushed,List.foldl_cons,List.foldl_nil,
                      pushed,regs,arguments,mem,Reg64s.get64] using out

end NautyVerified.Standalone.LeafClassify
