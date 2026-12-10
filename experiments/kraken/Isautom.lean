import Caller
import RowSpec

namespace KrakenPilot

open NautyVerified.Proofs.Nextelement

/-- Dense graph, permutation and the base addresses the caller was passed. -/
structure GraphInput where
  n : Nat
  m : Nat
  g : BitVec 64
  p : BitVec 64
  row : Nat → Nat → BitVec 64
  perm : Nat → Nat
  positive : 0 < n
  size : n ≤ 64*m
  bound : 64*m < 2^31
  permBound : ∀ i < n, perm i < n
  padding : ∀ i < n, ∀ j, InSet (row i) m j → j < n

def rowPtr (d : GraphInput) (i : Nat) : BitVec 64 :=
  d.g + BitVec.ofNat 64 (8*(i*d.m))

def table : Build → BitVec 64
  | .speed => tableO2
  | .size => tableOs

structure GraphImage (b : Build) (d : GraphInput) (mem : DataMem) : Prop where
  perm : ∀ i < d.n, Mem.loadInt mem (d.p + .ofNat 64 i * 4) 4 = some (d.perm i : Int)
  row : ∀ i < d.n, ∀ j < d.m, Mem.loadInt mem (rowPtr d i + .ofNat 64 j * 8) 8 =
    some ((d.row i j).toNat : Int)
  masks : ∀ i < 64, Mem.loadInt mem (table b + .ofNat 64 i * 8) 8 =
    some (((1#64 <<< (63-i)).toNat) : Int)

def rowReg : Build → Reg64s → UInt64
  | .speed, r => r.r15
  | .size, r => r.r14

def sourceReg : Build → Reg64s → UInt64
  | .speed, r => r.rbp
  | .size, r => r.r13

def destReg : Build → Reg64s → UInt64
  | .speed, r => r.r14
  | .size, r => r.r15

def countReg : Build → Reg64s → UInt64
  | .speed, r => r.r13
  | .size, r => r.r12

structure Saved (t u : MachineData) : Prop where
  sp : u.regs.rsp = t.regs.rsp
  bx : u.regs.rbx = t.regs.rbx
  bp : u.regs.rbp = t.regs.rbp
  r12 : u.regs.r12 = t.regs.r12
  r13 : u.regs.r13 = t.regs.r13
  r14 : u.regs.r14 = t.regs.r14
  r15 : u.regs.r15 = t.regs.r15

/-- Call setup uses different source registers in the two builds. -/
theorem prepareCall (b : Build) [Kraken.WellFormedLayout (program b)] (t : MachineData) :
    runAt b 31 t fun st => st.pc = (exe b).addrOf 35 ∧
      Saved t st.data ∧ st.data.dmem = t.dmem ∧ st.data.df = t.df ∧
      st.data.regs.rdi = sourceReg b t.regs ∧
      st.data.regs.rsi.toBitVec.setWidth 32 = (countReg b t.regs).toBitVec.setWidth 32 ∧
      st.data.regs.rdx.toBitVec.setWidth 32 = t.regs.rax.toBitVec.setWidth 32 := by
  cases b <;> unfold runAt <;> (sym => kstep 3; tactic =>
    apply Eventually.done
    refine ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl, ?_, ?_, ?_⟩ <;>
      simp (config := {zetaDelta := true}) only [sourceReg, countReg, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
        UInt64.ofBitVec_toBitVec] <;> rfl)

theorem branch {b : Build} [Kraken.WellFormedLayout (program b)]
    {k dest : Nat} {lbl : String} {cc : CondCode} (s : MachineData) {P : MachineState → Prop}
    (op : (program b)[k]? = some (.instr (.regular .W64 .W64 (.jcc cc lbl))))
    (label : (program b).findIdx? (·.isLabel lbl) = some dest)
    (go : runAt b (if cc.interp s.status then dest else k+1) s P) : runAt b k s P := by
  unfold runAt
  apply step_at op
  letI := (exe b).labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! lbl⟩ else .done ⟨s, (exe b).addrOf (k+1)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf label)]
  cases h : cc.interp s.status <;>
    simpa only [h, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, runAt] using go

def nextRowPC : Build → Nat | .speed => 49 | .size => 48

private theorem signTest (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData) :
    runAt b 36 s (fun st => st.pc = (exe b).addrOf
        (if (s.regs.rax.toBitVec.setWidth 32).msb then nextRowPC b else 38) ∧
      st.data.regs = s.regs ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df) := by
  cases b <;> unfold runAt <;> (sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = s.regs.rax.toBitVec.setWidth 32 := by
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.and_self]
    apply branch (cc := .s) (lbl := "L3") _ rfl (by first | exact (rfl : _ = some 49) | exact (rfl : _ = some 48))
    change runAt _ (if v.msb then _ else _) _ _
    rw [hv]
    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩)

/-- The membership check reads the permutation using the 32-bit vertex returned by the leaf.
    The successor register facts are shared by both GCC-style register layouts. -/
private theorem lookupPerm (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (pval : BitVec 32) (pos : BitVec 32) (hs : s.regs.rax.toBitVec.setWidth 32 = pos)
    (hr : Mem.loadInt s.dmem (s.regs.rbx.toBitVec + pos.setWidth 64 * 4) 4 = some (pval.toNat : Int)) :
    runAt b 38 s (fun st => st.pc = (exe b).addrOf 40 ∧ Saved s st.data ∧
      st.data.regs.rax = s.regs.rax ∧ st.data.regs.rcx.toBitVec = pval.setWidth 64 ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df) := by
  cases b <;> unfold runAt <;> (sym =>
    kstep 2
    case hread =>
      tactic =>
        have hreg : BitVec.ofNat 32 s.regs.rax.toNat = pos := (show BitVec.ofNat 32 s.regs.rax.toNat = s.regs.rax.toBitVec.setWidth 32 from rfl).trans hs
        simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, BitVec.ofInt_mul, BitVec.ofInt_add, BitVec.ofInt_toInt, hreg,
          BitVec.ofNat_uInt64ToNat, show BitVec.ofInt 64 (Int64.toInt 0) = 0 from rfl,
          BitVec.add_zero]
        change Mem.loadInt s.dmem ((s.regs.rbx.toBitVec + pos.setWidth 64 * 4) + 0#64) 4 = _
        rw [BitVec.add_zero]
        exact hr
    kstep 0
    tactic =>
      exact Eventually.done _ ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, by simp, rfl, rfl⟩)

private theorem wordIndex (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (j : Nat) (hj : j < 2^31) (val : s.regs.rcx.toBitVec = .ofNat 64 j) :
    runAt b 40 s (fun st => st.pc = (exe b).addrOf 44 ∧ Saved s st.data ∧
      st.data.regs.rax = s.regs.rax ∧ st.data.regs.rcx.toBitVec = .ofNat 64 (j%64) ∧
      st.data.regs.rdx.toBitVec = .ofNat 64 (j/64) ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df) := by
  cases b <;> unfold runAt <;> (sym => kstep 2; tactic =>
    rename_i count
    have hc : count = 6 := rfl
    simp only [hc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro ofl
    sym => kstep 2; tactic =>
    apply Eventually.done
    refine ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, ?_, ?_, rfl, rfl⟩
    all_goals
      have cj : s.regs.rcx.toNat = j := by
        change s.regs.rcx.toBitVec.toNat = j
        rw [val]; simp [Nat.mod_eq_of_lt (by omega : j < 2^64)]
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, cj, val]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.mod_eq_of_lt (by omega : j < 4294967296), Nat.mod_eq_of_lt (by omega : j < 18446744073709551616)]
      exact congrArg (· % 18446744073709551616) (Nat.and_two_pow_sub_one_eq_mod j 6)
    · have sign : (BitVec.ofNat 32 j).msb = false := by
        simp [BitVec.msb_eq_toNat, Nat.mod_eq_of_lt (by omega : j < 2^32)]; omega
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
        BitVec.signExtend_eq_setWidth_of_msb_false (by simpa using sign :
          ((BitVec.ofNat 32 j).sshiftRight 6).msb = false),
        BitVec.sshiftRight_eq_of_msb_false sign]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega : j < 2^32)]
      rw [BitVec.signExtend_eq_setWidth_of_msb_false]
      · simp [BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : j < 2^32)]
        omega
      · simp [BitVec.msb_eq_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : j < 2^32)]
        omega)

private theorem readMask (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (mask : BitVec 64)
    (hr : Mem.loadInt s.dmem (table b + s.regs.rcx.toBitVec * 8) 8 = some (mask.toNat : Int)) :
    runAt b 44 s (fun st => st.pc = (exe b).addrOf 45 ∧ Saved s st.data ∧
      st.data.regs.rax = s.regs.rax ∧ st.data.regs.rcx.toBitVec = mask ∧
      st.data.regs.rdx = s.regs.rdx ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df) := by
  cases b <;> unfold runAt <;> (sym =>
    kstep 1
    case hread => tactic =>
      simpa (config := {zetaDelta := true}) [BitVec.ofInt_mul, table, tableO2, tableOs, BitVec.add_comm] using hr
    kstep 0
    tactic =>
      exact Eventually.done _ ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, by simp, rfl, rfl, rfl⟩)

private theorem testMember (b : Build) [Kraken.WellFormedLayout (program b)] (s : MachineData)
    (word : BitVec 64)
    (hr : Mem.loadInt s.dmem ((destReg b s.regs).toBitVec + s.regs.rdx.toBitVec * 8) 8 =
      some (word.toNat : Int)) :
    runAt b 45 s (fun st => st.pc = (exe b).addrOf (if word &&& s.regs.rcx.toBitVec = 0 then 47 else 31) ∧
      st.data.regs = s.regs ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df) := by
  cases b <;> unfold runAt <;> (sym =>
    kstep 1
    case hread => tactic => simpa (config := {zetaDelta := true}) [BitVec.ofInt_mul, destReg] using hr
    kstep 0
    tactic =>
      apply branch (cc := .nz) (lbl := "L4") _ rfl (dest := 31) rfl
      apply Eventually.done
      refine ⟨?_, rfl,rfl,rfl⟩
      simp (config := {zetaDelta := true}) [CondCode.interp, BitVec.and_comm])

theorem Saved.trans {s u v} (a : Saved s u) (z : Saved u v) : Saved s v :=
  ⟨z.sp.trans a.sp, z.bx.trans a.bx, z.bp.trans a.bp, z.r12.trans a.r12, z.r13.trans a.r13,
    z.r14.trans a.r14, z.r15.trans a.r15⟩

private theorem savedDest (b : Build) {s t} (h : Saved s t) : destReg b t.regs = destReg b s.regs := by
  cases b <;> first | exact h.r14 | exact h.r15

theorem bv32Nat (n : Nat) (bound : n < 2^32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound]

private theorem mask_test (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (x &&& (1#64 <<< (63-i)) ≠ 0) ↔ x.getMsbD i = true := by
  rw [← BitVec.twoPow, BitVec.and_twoPow, BitVec.getMsbD_eq_getLsbD]
  have nonzero : BitVec.twoPow 64 (63-i) ≠ 0 := by
    intro h
    have := congrArg (fun b : BitVec 64 => b.getLsbD (63-i)) h
    simp [show 63-i < 64 by omega] at this
  simp [hi]
  exact fun _ => nonzero

/-- From the return-value check to the back edge or early rejection. -/
theorem checkNeighbour (b : Build) [Kraken.WellFormedLayout (program b)]
    (s : MachineData) (d : GraphInput) (im : GraphImage b d s.dmem)
    (row pos : Nat) (rowBound : row < d.n) (posBound : pos < d.n)
    (rax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 pos)
    (pbase : s.regs.rbx.toBitVec = d.p) (dest : (destReg b s.regs).toBitVec = rowPtr d row) :
    runAt b 38 s (fun st => st.pc = (exe b).addrOf
        (if InSet (d.row row) d.m (d.perm pos) then 31 else 47) ∧ Saved s st.data ∧
      st.data.regs.rax = s.regs.rax ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df) := by
  have size := d.size
  have bound := d.bound
  have pj := d.permBound pos posBound
  have hr := im.perm pos posBound
  have jp : (BitVec.ofNat 32 (d.perm pos)).toNat = d.perm pos := by
    simp [Nat.mod_eq_of_lt (by omega : d.perm pos < 2^32)]
  refine eventually_trans _ _ _ _ (lookupPerm b s (BitVec.ofNat 32 (d.perm pos)) _ rax
    (by rw [pbase, bv32Nat pos (by omega), jp]; exact hr)) ?_
  rintro ⟨t,pc⟩ ⟨rfl, ft, at', ct, mt, dt⟩
  refine eventually_trans _ _ _ _ (wordIndex b t (d.perm pos) (by omega)
    (ct.trans (bv32Nat _ (by omega)))) ?_
  rintro ⟨u,pc⟩ ⟨rfl, fu, au, cu, du, mu, dfu⟩
  dsimp only at *
  let j := d.perm pos
  let mask := 1#64 <<< (63 - j%64)
  refine eventually_trans _ _ _ _ (readMask b u mask (by
    rw [cu, mu, mt]; exact im.masks _ (Nat.mod_lt _ (by decide)))) ?_
  rintro ⟨v,pc⟩ ⟨rfl, fv, av, cv, dv, mv, dfv⟩
  dsimp only at *
  let w := d.row row (j/64)
  have saved := (ft.trans fu).trans fv
  refine eventually_weaken _ _ _ _ ?_ (testMember b v w (by
    rw [mv, mu, mt, savedDest b saved, dest, dv, du]; exact im.row _ rowBound _ (by omega)))
  rintro ⟨z,pc⟩ ⟨rfl, regs, mem, df⟩
  dsimp only at *
  refine ⟨?_, saved.trans (by constructor <;> simp [regs]),
    by rw [regs,av,au,at'], mem.trans (mv.trans (mu.trans mt)), df.trans (dfv.trans (dfu.trans dt))⟩
  rw [cv]
  have hj : j < 64*d.m := by omega
  have iff : w &&& mask ≠ 0 ↔ InSet (d.row row) d.m j := by
    simp only [InSet, hj, true_and]
    exact mask_test w _ (Nat.mod_lt _ (by decide))
  by_cases h : InSet (d.row row) d.m j
  · rw [if_neg (iff.mpr h), if_pos h]
  · have hz := Classical.not_not.mp (fun hn => h (iff.mp hn))
    rw [if_pos hz, if_neg h]

def stackWrite (b : Build) [Kraken.WellFormedLayout (program b)] (sp : UInt64) (mem : DataMem) :=
  Mem.storeInt mem (sp.toBitVec-8) 8 ((exe b).addrOf 36).toBitVec.toInt

/-- Conditions on the input memory while the caller uses its one outgoing return slot. -/
structure ScanMemory (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput) where
  sp : UInt64
  valid : DataMem → Prop
  graph : ∀ μ, valid μ → GraphImage b d μ
  slot : ∀ μ, valid μ → (Mem.loadInt μ (sp.toBitVec-8) 8).isSome
  write : ∀ μ, valid μ → valid (stackWrite b sp μ)

def rowOK (d : GraphInput) (i pos : Nat) : Prop :=
  RowSpec d.row d.m d.perm i pos

theorem savedSource (b : Build) {s t} (h : Saved s t) : sourceReg b t.regs = sourceReg b s.regs := by
  cases b <;> first | exact h.bp | exact h.r13

theorem savedCount (b : Build) {s t} (h : Saved s t) : countReg b t.regs = countReg b s.regs := by
  cases b <;> first | exact h.r12 | exact h.r13

/-- The compiled inner loop enumerates exactly the neighbours above the initial
    vertex and tests their images, for either of the linked callers. -/
theorem scanRow (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (memory : ScanMemory b d) (i pos : Nat) (hi : i < d.n) (hp : pos < d.n)
    (s : MachineData) (valid : memory.valid s.dmem) (sp : s.regs.rsp = memory.sp)
    (src : (sourceReg b s.regs).toBitVec = rowPtr d i)
    (dest : (destReg b s.regs).toBitVec = rowPtr d (d.perm i))
    (count : (countReg b s.regs).toBitVec.setWidth 32 = BitVec.ofNat 32 d.m)
    (base : s.regs.rbx.toBitVec = d.p) (posArg : s.regs.rax.toBitVec.setWidth 32 = .ofNat 32 pos) :
    runAt b 31 s (fun st => (rowOK d i pos ∧ st.pc = (exe b).addrOf (nextRowPC b) ∨
      ¬ rowOK d i pos ∧ st.pc = (exe b).addrOf 47) ∧ Saved s st.data ∧ memory.valid st.data.dmem ∧
      st.data.df = s.df) := by
  have sz := d.size
  have bound := d.bound
  have pos32 (v : Nat) (hv : v < d.n) : (BitVec.ofNat 32 v).toInt = (v : Int) := by
    change (BitVec.ofInt 32 (v : Int)).toInt = _
    apply BitVec.toInt_ofInt_eq_self <;> omega
  refine eventually_trans _ _ _ _ (prepareCall b s) ?_
  rintro ⟨t,pc⟩ ⟨rfl, ft, mt, dt, src', count', arg'⟩
  dsimp only at *
  have sm : callMem b t = stackWrite b memory.sp s.dmem := by simp [callMem, stackWrite, mt,ft.sp,sp]
  have vm : memory.valid (callMem b t) := sm ▸ memory.write _ valid
  have image := memory.graph _ vm
  refine eventually_trans _ _ _ _ (call_nextelement (b := b) t (d.row i) d.m pos
    (by omega) bound (by omega) (by omega) (count'.trans count)
    (by rw [arg',posArg,pos32 pos hp]) (by rw [mt,ft.sp,sp]; exact memory.slot _ valid)
    (by intro j hj; rw [src',src]; exact image.row _ hi _ hj)) ?_
  rintro ⟨u,pc⟩ ⟨rfl,r, spec, value, su, mu, dfu, bx, bp, r12,r13,r14,r15⟩
  dsimp only at *
  have fu := ft.trans (Saved.mk su bx bp r12 r13 r14 r15)
  refine eventually_trans _ _ _ _ (signTest b u) ?_
  rintro ⟨v,pc⟩ ⟨rfl, rv, mv, dfv⟩
  dsimp only at *
  have fv := fu.trans (show Saved u v by constructor <;> simp [rv])
  have validV : memory.valid v.dmem := by rwa [mv,mu]
  have df : v.df = s.df := dfv.trans (dfu.trans dt)
  rcases spec with ⟨rfl, none⟩ | ⟨j,rfl, later, memj, first⟩
  · rw [value]
    apply Eventually.done
    refine ⟨.inl ⟨?_, rfl⟩, fv, validV, df⟩
    intro j hj hmem
    exact (none j (by omega) hmem).elim
  · have hj := d.padding i hi j memj
    have sig : (BitVec.ofInt 32 (j : Int)).msb = false := by
      rw [BitVec.msb_eq_toInt, show (BitVec.ofInt 32 (j : Int)).toInt = _ from pos32 j hj]
      simp
    rw [value, sig, if_neg (by decide : ¬false = true)]
    refine eventually_trans _ _ _ _ (checkNeighbour b v d (memory.graph _ validV) (d.perm i) j
      (d.permBound i hi) hj (by rw [rv,value]; rfl) (by rw [fv.bx,base])
      (by rw [savedDest b fv,dest])) ?_
    rintro ⟨z,pc⟩ ⟨rfl, zsaved, za, zm, zd⟩
    dsimp only at *
    have fz := fv.trans zsaved
    have validZ : memory.valid z.dmem := zm ▸ validV
    by_cases hit : InSet (d.row (d.perm i)) d.m (d.perm j)
    · rw [if_pos hit]
      have rest := scanRow b d memory i j hi hj z validZ (fz.sp.trans sp)
        (by rw [savedSource b fz,src]) (by rw [savedDest b fz,dest])
        (by rw [savedCount b fz,count]) (by rw [fz.bx,base]) (by rw [za,rv,value]; rfl)
      refine eventually_weaken _ _ _ _ ?_ rest
      rintro ⟨f,pc⟩ ⟨choice,saved',valid',df'⟩
      have iff : rowOK d i pos ↔ rowOK d i j := by
        constructor
        · intro ok k hk; exact ok k (by omega)
        · intro ok k hk hm
          rcases Nat.lt_trichotomy k j with lt | eq | gt
          · exact (first k (by omega) lt hm).elim
          · exact eq ▸ hit
          · exact ok k gt hm
      exact ⟨choice.imp (fun ⟨ok,pc⟩ => ⟨iff.mpr ok,pc⟩)
        (fun ⟨bad,pc⟩ => ⟨fun h => bad (iff.mp h),pc⟩), fz.trans saved',valid',df'.trans (zd.trans df)⟩
    · rw [if_neg hit]
      exact Eventually.done _ ⟨.inr ⟨fun ok => hit (ok j (by omega) memj), rfl⟩, fz,validZ,zd.trans df⟩
termination_by d.n-pos
decreasing_by omega

#print axioms scanRow

end KrakenPilot
