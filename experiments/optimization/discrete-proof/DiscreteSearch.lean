import DiscreteMachine
import DiscreteBits
import DiscreteRows

namespace DiscreteMachine
open NautyVerified.Optimization.DiscreteWord
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

local instance : Kraken.WellFormedLayout program := layout

private theorem rowBranch {k dest : Nat} {label : String} {cc : CondCode}
    (s : MachineData) {P : MachineState → Prop}
    (op : program[k]? = some (.instr (.regular .W64 .W64 (.jcc cc label))))
    (atLabel : program.findIdx? (·.isLabel label) = some dest)
    (go : At (if cc.interp s.status then dest else k+1) s P) : At k s P := by
  unfold At
  apply step_at op
  letI := exe.labels
  change Kraken.Effects.All _ (if cc.interp s.status then
    .done ⟨s, Kraken.label! label⟩ else .done ⟨s, exe.addrOf (k+1)⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf atLabel)]
  cases h : cc.interp s.status <;>
    simpa only [h, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, At] using go

private theorem row_control (s : MachineData) (i n : Nat) (hi : i ≤ n) (hn : n < 2^31)
    (a : s.regs.r9 = UInt64.ofNat i) (r : s.regs.r10 = UInt64.ofNat n) :
    At 33 s fun t => t.pc = exe.addrOf (if i = n then 63 else 35) ∧
      t.data.regs = s.regs ∧ t.data.dmem = s.dmem ∧ t.data.df = s.df := by
  unfold At
  sym => kstep 1; tactic =>
    apply rowBranch (cc := .z) (label := "Lc2") _ rfl (dest := 63) rfl
    apply Eventually.done
    refine ⟨?_, rfl, rfl, rfl⟩
    have eq : BitVec.ofNat 32 i = BitVec.ofNat 32 n ↔ i = n := by
      constructor
      · intro h
        simpa [Nat.mod_eq_of_lt (by omega : i < 2^32),
          Nat.mod_eq_of_lt (by omega : n < 2^32)] using congrArg BitVec.toNat h
      · rintro rfl; rfl
    have sub0 (x y : BitVec 32) : x - y = 0#32 ↔ x = y := by bv_decide
    simp (config := {zetaDelta := true}) [CondCode.interp, Nat.shiftRight_zero,
      a, r, Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : n < 2^64), sub0, eq]

private theorem next_row (s : MachineData) (i : Nat) (hi : i+1 < 2^31)
    (a : s.regs.r9 = UInt64.ofNat i) :
    At 61 s fun t => t.pc = exe.addrOf 33 ∧
      t.data.regs = {s.regs with r9 := UInt64.ofNat (i+1)} ∧
      t.data.dmem = s.dmem ∧ t.data.df = s.df := by
  unfold At
  sym => kstep 2; tactic =>
    apply Eventually.done
    refine ⟨rfl, ?_, rfl, rfl⟩
    simp (config := {zetaDelta := true}) [a, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_add]
    change (BitVec.ofNat 32 i + 1#32).setWidth 64 = BitVec.ofNat 64 i + 1#64
    apply BitVec.eq_of_toNat_eq
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_setWidth]
    simp only [BitVec.toNat_ofNat]
    simp [Nat.mod_eq_of_lt (by omega : i + 1 < 2^32), Nat.mod_eq_of_lt (by omega : i + 1 < 2^64)]

private theorem chain {pc : Nat} {s : MachineState} {P : MachineState → Prop}
    (h : s.pc = exe.addrOf pc) (run : At pc s.data P) : Eventually (step1 exe) P s := by
  cases s
  simp only at h
  subst_vars
  exact run

/-- Consecutive canonical output words occupy consecutive 8-byte slots. -/
def canonSlot (base : BitVec 64) (k : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 k * 8#64

private theorem canonSlot_succ (base : BitVec 64) (k : Nat) :
    canonSlot base k + 8#64 = canonSlot base (k+1) := by
  unfold canonSlot
  rw [BitVec.ofNat_add, BitVec.add_mul]
  simp [BitVec.add_assoc]

private theorem lowIndex (n : Nat) :
    (UInt64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  change n % 2^64 % 2^32 = n % 2^32
  exact Nat.mod_mod_of_dvd _ (by decide)

private theorem word_once (s : MachineData) (row : Nat → BitVec 64) (lab : Nat → BitVec 32)
    (start n : Nat) (aligned : start % 64 = 0) (before : start < n) (fits : n < 2^31)
    (hc : s.regs.rdx = UInt64.ofNat start) (hn : s.regs.r10 = UInt64.ofNat n)
    (hl : ∀ i, i < n → Mem.loadInt s.dmem (s.regs.rsi.toBitVec + BitVec.ofNat 64 i * 4#64) 4 =
      some ((lab i).toNat : Int))
    (hr : ∀ j, j < n → let i := (lab j >>> (6 : Nat)).toNat
      Mem.loadInt s.dmem (s.regs.rbx.toBitVec + BitVec.ofNat 64 i * 8#64) 8 =
        some ((row i).toNat : Int))
    (forward : s.df = false)
    (slot : ∃ value, Mem.loadInt s.dmem s.regs.rdi.toBitVec 8 = some value) :
    let finish := min (start + 64) n
    At 39 s fun t =>
      t.pc = exe.addrOf (if start+64 < n then 39 else 61) ∧
      {t.data.regs with rax := s.regs.rax, rcx := s.regs.rcx, rdx := s.regs.rdx, r8 := s.regs.r8, rdi := s.regs.rdi} = s.regs ∧
      t.data.dmem = Mem.storeInt s.dmem s.regs.rdi.toBitVec 8
        (machineWord row lab start (min 64 (n-start))).toInt ∧
      t.data.regs.rdx = UInt64.ofNat finish ∧
      t.data.regs.rdi.toBitVec = s.regs.rdi.toBitVec + 8#64 ∧ t.data.df = s.df := by
  dsimp only
  have hnl : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by rw [hn, lowIndex]
  have run := execute_word s row lab start n aligned before (by omega) hc hnl hl hr forward slot
  apply eventually_trans _ _ _ _ run
  rintro b ⟨bp, br, bm, bd, _, bi, bf, _⟩
  have hbn : b.data.regs.r10 = UInt64.ofNat n := (congrArg Reg64s.r10 br).trans hn
  have ctl := word_control b.data (BitVec.ofNat 32 (start + min 64 (n-start))) (BitVec.ofNat 32 n)
    (by rw [bd, lowIndex]) (by rw [hbn, lowIndex])
  refine eventually_weaken _ _ _ _ ?_ (chain bp ctl)
  rintro t ⟨tp, tr, tm, tf, _⟩
  have hf : start + min 64 (n-start) = min (start+64) n := by omega
  have hcmp : BitVec.ofNat 32 (start + min 64 (n-start)) < BitVec.ofNat 32 n ↔ start+64 < n := by
    rw [BitVec.lt_def]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start + min 64 (n-start) < 2^32),
      Nat.mod_eq_of_lt (by omega : n < 2^32)]
    omega
  refine ⟨by simpa only [hcmp] using tp, by rw [tr]; exact br, tm.trans bm, ?_,
    by rw [tr]; exact bi, tf.trans bf⟩
  rw [tr, bd, hf]

/-- Apply the row's remaining stores in emitted order. The final partial
    word uses the same left padding as the linked store. -/
def rowStores (base : BitVec 64) (row : Nat → BitVec 64) (lab : Nat → BitVec 32)
    (n : Nat) (μ : DataMem) (start k : Nat) : DataMem :=
  if start < n then
    rowStores base row lab n
      (Mem.storeInt μ (canonSlot base k) 8 (machineWord row lab start (min 64 (n-start))).toInt)
      (start+64) (k+1)
  else μ
termination_by n - start
decreasing_by omega

/-- Memory for each input read and still unwritten output slot is stable. -/
private def Stable (base : BitVec 64) (_count k : Nat)
    (initial current : DataMem) : Prop :=
  ∀ a w, (∀ j, j < k → ByteDisjoint a w (canonSlot base j) 8) →
    Mem.loadInt current a w = Mem.loadInt initial a w

private theorem stable_store {base : BitVec 64} {count k : Nat} {initial μ : DataMem}
    (h : Stable base count k initial μ) (v : Int) :
    Stable base count (k+1) initial (Mem.storeInt μ (canonSlot base k) 8 v) := by
  intro a w sep
  rw [load_store_other _ _ _ _ _ _ (sep k (by omega))]
  exact h a w (fun j hj => sep j (by omega))

private theorem stable_shrink {base : BitVec 64} {count k l : Nat} {initial μ : DataMem}
    (h : Stable base count k initial μ) (hk : k ≤ l) : Stable base count l initial μ :=
  fun a w sep => h a w (fun j hj => sep j (by omega))

private theorem rowWords (s : MachineData) (initial : DataMem)
    (base : BitVec 64) (row : Nat → BitVec 64) (lab : Nat → BitVec 32)
    (start n k count : Nat) (aligned : start % 64 = 0) (before : start < n) (fits : n < 2^31)
    (room : k + (n-start+63)/64 ≤ count)
    (hc : s.regs.rdx = UInt64.ofNat start) (hn : s.regs.r10 = UInt64.ofNat n)
    (hd : s.regs.rdi.toBitVec = canonSlot base k) (forward : s.df = false)
    (mem : Stable base count k initial s.dmem)
    (hl : ∀ i, i < n → let a := s.regs.rsi.toBitVec + BitVec.ofNat 64 i * 4#64
      Mem.loadInt initial a 4 = some ((lab i).toNat : Int) ∧
      ∀ j, j < count → ByteDisjoint a 4 (canonSlot base j) 8)
    (hr : ∀ i, i < n → let j := (lab i >>> (6 : Nat)).toNat
      let a := s.regs.rbx.toBitVec + BitVec.ofNat 64 j * 8#64
      Mem.loadInt initial a 8 = some ((row j).toNat : Int) ∧
      ∀ j, j < count → ByteDisjoint a 8 (canonSlot base j) 8)
    (slots : ∀ j, j < count → ∃ v, Mem.loadInt initial (canonSlot base j) 8 = some v)
    (sep : ∀ j l, j < count → l < j → ByteDisjoint (canonSlot base j) 8 (canonSlot base l) 8) :
    At 39 s fun t =>
      t.pc = exe.addrOf 61 ∧
      {t.data.regs with rax := s.regs.rax, rcx := s.regs.rcx, rdx := s.regs.rdx, r8 := s.regs.r8, rdi := s.regs.rdi} = s.regs ∧
      t.data.dmem = rowStores base row lab n s.dmem start k ∧
      t.data.regs.rdi.toBitVec = canonSlot base (k+(n-start+63)/64) ∧ t.data.df = s.df ∧
      Stable base count (k+(n-start+63)/64) initial t.data.dmem := by
  have hk : k < count := by omega
  have one := word_once s row lab start n aligned before fits hc hn
    (fun i hi => (mem _ _ (fun j hj => (hl i hi).2 j (by omega))).trans (hl i hi).1)
    (fun i hi => (mem _ _ (fun j hj => (hr i hi).2 j (by omega))).trans (hr i hi).1)
    forward (by
      rw [hd, mem _ _ (fun j hj => sep k j hk hj)]
      exact slots k hk)
  apply eventually_trans _ _ _ _ one
  rintro t ⟨tp, tr, tm, tc, td, tf⟩
  rw [hd] at tm
  have nextmem : Stable base count (k+1) initial t.data.dmem := by
    rw [tm]
    exact stable_store mem _
  have ptr : t.data.regs.rdi.toBitVec = canonSlot base (k+1) :=
    td.trans (by rw [hd, canonSlot_succ])
  rw [rowStores, ite_eq_left before, ← tm]
  by_cases more : start+64 < n
  · simp only [ite_eq_left more] at tp
    have countEq : k+1+(n-(start+64)+63)/64 = k+(n-start+63)/64 := by omega
    have tailRun := rowWords t.data initial base row lab (start+64) n (k+1) count
      (by omega) more fits (by omega) (by rwa [Nat.min_eq_left (by omega)] at tc)
      ((congrArg Reg64s.r10 tr).trans hn) ptr (tf.trans forward) nextmem
      (by have h := congrArg Reg64s.rsi tr; change t.data.regs.rsi = s.regs.rsi at h; rwa [h])
      (by have h := congrArg Reg64s.rbx tr; change t.data.regs.rbx = s.regs.rbx at h; rwa [h])
      slots sep
    refine eventually_weaken _ _ _ _ ?_ (chain tp tailRun)
    rintro u ⟨up, ur, um, ud, uf, ui⟩
    refine ⟨up, ?_, um, by rwa [countEq] at ud, uf.trans tf, by rwa [countEq] at ui⟩
    have h := congrArg (fun regs : Reg64s =>
      {regs with rax := s.regs.rax, rcx := s.regs.rcx, rdx := s.regs.rdx, r8 := s.regs.r8, rdi := s.regs.rdi}) ur
    exact h.trans tr
  · simp only [ite_eq_right more] at tp
    have countEq : k+1 = k+(n-start+63)/64 := by omega
    rw [rowStores, ite_eq_right more, ← countEq]
    exact Eventually.done _ ⟨tp, tr, rfl, ptr, tf, nextmem⟩
termination_by n - start
decreasing_by omega


/-- Number of stored machine words in each canonical row. -/
def canonWidth (n : Nat) : Nat := (n+63)/64

/-- Address used to select the graph row before reading any bits. -/
def graphRowStart (base stride : BitVec 64) (v : BitVec 32) : BitVec 64 :=
  base + (v.signExtend 64 * stride) * 8#64

/-- The readable input data and the writable canonical output at row-loop
    entry. Every access performed by the loop is accounted for. -/
structure SearchImage (μ : DataMem) (labels graph out stride : BitVec 64)
    (lab : Nat → BitVec 32) (rows : Nat → Nat → BitVec 64) (n : Nat) : Prop where
  label : ∀ i, i < n → let a := labels + BitVec.ofNat 64 i * 4#64
    Mem.loadInt μ a 4 = some ((lab i).toNat : Int) ∧
    ∀ k, k < n * canonWidth n → ByteDisjoint a 4 (canonSlot out k) 8
  row : ∀ i, i < n → ∀ j, j < n → let w := (lab j >>> (6 : Nat)).toNat
    let a := graphRowStart graph stride (lab i) + BitVec.ofNat 64 w * 8#64
    Mem.loadInt μ a 8 = some ((rows i w).toNat : Int) ∧
    ∀ k, k < n * canonWidth n → ByteDisjoint a 8 (canonSlot out k) 8
  slot : ∀ k, k < n * canonWidth n → ∃ v, Mem.loadInt μ (canonSlot out k) 8 = some v
  separate : ∀ k l, k < n * canonWidth n → l < k →
    ByteDisjoint (canonSlot out k) 8 (canonSlot out l) 8

/-- Stores for all canonical rows, in their emitted order. -/
def canonStores (out : BitVec 64) (lab : Nat → BitVec 32) (rows : Nat → Nat → BitVec 64)
    (n : Nat) (μ : DataMem) (i : Nat) : DataMem :=
  if i < n then
    canonStores out lab rows n
      (rowStores out (rows i) lab n μ 0 (i * canonWidth n)) (i+1)
  else μ
termination_by n-i
decreasing_by omega

/-- Callee-saved values untouched by the canonical row loop. -/
structure SearchPreserved (initial final : Reg64s) : Prop where
  rbp : final.rbp = initial.rbp
  r13 : final.r13 = initial.r13
  r14 : final.r14 = initial.r14
  r15 : final.r15 = initial.r15

private theorem rowsFrom (s : MachineData) (initial : DataMem)
    (labels graph out stride : BitVec 64) (lab : Nat → BitVec 32)
    (rows : Nat → Nat → BitVec 64) (i n : Nat) (le : i ≤ n) (fits : n < 2^31)
    (image : SearchImage initial labels graph out stride lab rows n)
    (idx : s.regs.r9 = UInt64.ofNat i) (size : s.regs.r10 = UInt64.ofNat n)
    (lbl : s.regs.rsi.toBitVec = labels) (gr : s.regs.r12.toBitVec = graph)
    (pitch : s.regs.r11.toBitVec = stride)
    (ptr : s.regs.rdi.toBitVec = canonSlot out (i * canonWidth n))
    (fwd : s.df = false) (mem : Stable out (n * canonWidth n) (i * canonWidth n) initial s.dmem) :
    At 33 s fun t => t.pc = exe.addrOf 64 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.dmem = canonStores out lab rows n s.dmem i ∧
      Stable out (n * canonWidth n) (n * canonWidth n) initial t.data.dmem ∧
      SearchPreserved s.regs t.data.regs := by
  apply eventually_trans _ _ _ _ (row_control s i n le fits idx size)
  rintro a ⟨ap, ar, am, af⟩
  by_cases finished : i = n
  · simp only [ite_eq_left finished] at ap
    have sameAddr : exe.addrOf 63 = exe.addrOf 64 := rfl
    rw [canonStores, ite_eq_right (by omega : ¬ i < n)]
    exact Eventually.done _ ⟨ap.trans sameAddr, congrArg Reg64s.rsp ar, af, am,
      by rw [am]; simpa only [finished] using mem, by rw [ar]; exact ⟨rfl,rfl,rfl,rfl⟩⟩
  · have before : i < n := by omega
    simp only [ite_eq_right finished] at ap
    have loadLabel : Mem.loadInt a.data.dmem
        (a.data.regs.rsi.toBitVec + a.data.regs.r9.toBitVec * 4#64) 4 = some ((lab i).toNat : Int) := by
      rw [am, ar, lbl, idx]
      change Mem.loadInt s.dmem (labels + BitVec.ofNat 64 i * 4#64) 4 = _
      rw [mem _ _ (fun j hj => (image.label i before).2 j (Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_right _ le)))]
      exact (image.label i before).1
    apply eventually_trans _ _ _ _ (chain ap (setup_row a.data (lab i) loadLabel))
    rintro b ⟨bp, br, bm, bf⟩
    have bLbl : b.data.regs.rsi.toBitVec = labels := by rw [br, ar, lbl]
    have bRow : b.data.regs.rbx.toBitVec = graphRowStart graph stride (lab i) := by
      rw [br, ar]
      change graphRowStart s.regs.r12.toBitVec s.regs.r11.toBitVec (lab i) = _
      rw [gr, pitch]
    have room : i * canonWidth n + (n-0+63)/64 ≤ n * canonWidth n := by
      change i * canonWidth n + canonWidth n ≤ n * canonWidth n
      simpa only [Nat.succ_mul] using
        (Nat.mul_le_mul_right (canonWidth n) (show i+1 ≤ n by omega))
    have words := rowWords b.data initial out (rows i) lab 0 n (i*canonWidth n) (n*canonWidth n)
      (by decide) (by omega) fits room (by rw [br]; rfl) (by rw [br, ar, size])
      (by rw [br, ar, ptr]) (bf.trans (af.trans fwd))
      (by rw [bm, am]; exact mem)
      (by rw [bLbl]; exact image.label)
      (by rw [bRow]; exact image.row i before) image.slot image.separate
    apply eventually_trans _ _ _ _ (chain bp words)
    rintro c ⟨cp, cr, cm, cd, cf, cMem⟩
    have cIdx := congrArg Reg64s.r9 cr
    change c.data.regs.r9 = b.data.regs.r9 at cIdx
    rw [br, ar, idx] at cIdx
    apply eventually_trans _ _ _ _ (chain cp (next_row c.data i (by omega) cIdx))
    rintro d ⟨dp, dr, dm, df⟩
    have advance : i * canonWidth n + (n-0+63)/64 = (i+1) * canonWidth n := by
      simp [canonWidth, Nat.add_mul]
    have cSize := congrArg Reg64s.r10 cr
    have cLbl := congrArg (fun r : Reg64s => r.rsi.toBitVec) cr
    have cGr := congrArg (fun r : Reg64s => r.r12.toBitVec) cr
    have cPitch := congrArg (fun r : Reg64s => r.r11.toBitVec) cr
    have cStack := congrArg Reg64s.rsp cr
    change c.data.regs.r10 = b.data.regs.r10 at cSize
    change c.data.regs.rsi.toBitVec = b.data.regs.rsi.toBitVec at cLbl
    change c.data.regs.r12.toBitVec = b.data.regs.r12.toBitVec at cGr
    change c.data.regs.r11.toBitVec = b.data.regs.r11.toBitVec at cPitch
    change c.data.regs.rsp = b.data.regs.rsp at cStack
    have tailRun := rowsFrom d.data initial labels graph out stride lab rows (i+1) n
      (by omega) fits image (by rw [dr]) (by rw [dr, cSize, br, ar, size])
      (by rw [dr, cLbl, bLbl]) (by rw [dr, cGr, br, ar, gr])
      (by rw [dr, cPitch, br, ar, pitch]) (by rw [dr, cd, advance])
      (df.trans (cf.trans (bf.trans (af.trans fwd))))
      (by rw [dm, ← advance]; exact cMem)
    refine eventually_weaken _ _ _ _ ?_ (chain dp tailRun)
    rintro t ⟨tp, tr, tf, tm, tMem, preserved⟩
    refine ⟨tp, ?_, tf.trans (df.trans (cf.trans (bf.trans af))), ?_, tMem, ?_⟩
    · rw [tr, dr, cStack, br, ar]
    · rw [tm, dm, cm, bm, am]
      symm
      rw [canonStores, ite_eq_left before]
    · have prbp := congrArg Reg64s.rbp cr
      have pr13 := congrArg Reg64s.r13 cr
      have pr14 := congrArg Reg64s.r14 cr
      have pr15 := congrArg Reg64s.r15 cr
      change c.data.regs.rbp = b.data.regs.rbp at prbp
      change c.data.regs.r13 = b.data.regs.r13 at pr13
      change c.data.regs.r14 = b.data.regs.r14 at pr14
      change c.data.regs.r15 = b.data.regs.r15 at pr15
      constructor
      · rw [preserved.rbp, dr, prbp, br, ar]
      · rw [preserved.r13, dr, pr13, br, ar]
      · rw [preserved.r14, dr, pr14, br, ar]
      · rw [preserved.r15, dr, pr15, br, ar]
termination_by n-i
decreasing_by omega

/-- The actual row loop reaches the linked epilogue, leaves the stack
    pointer intact and produces all output words in row-major order. -/
theorem execute_rows (s : MachineData) (lab : Nat → BitVec 32) (rows : Nat → Nat → BitVec 64)
    (n : Nat) (fits : n < 2^31) (idx : s.regs.r9 = 0) (size : s.regs.r10 = UInt64.ofNat n)
    (fwd : s.df = false)
    (image : SearchImage s.dmem s.regs.rsi.toBitVec s.regs.r12.toBitVec s.regs.rdi.toBitVec
      s.regs.r11.toBitVec lab rows n) :
    At 33 s fun t => t.pc = exe.addrOf 64 ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.dmem = canonStores s.regs.rdi.toBitVec lab rows n s.dmem 0 ∧
      (∀ a w, (∀ j, j < n * canonWidth n → ByteDisjoint a w (canonSlot s.regs.rdi.toBitVec j) 8) →
        Mem.loadInt t.data.dmem a w = Mem.loadInt s.dmem a w) ∧
      SearchPreserved s.regs t.data.regs := by
  apply rowsFrom s s.dmem _ _ _ _ lab rows 0 n (Nat.zero_le _) fits image idx size rfl rfl rfl
  · simp [canonSlot]
  · exact fwd
  · intro a w _
    rfl


private theorem rowStores_frame (out a : BitVec 64) (w : Nat)
    (lab : Nat → BitVec 32) (row : Nat → BitVec 64) (n : Nat)
    (μ : DataMem) (start k : Nat)
    (sep : ∀ l, k ≤ l → l < k+(n-start+63)/64 → ByteDisjoint a w (canonSlot out l) 8) :
    Mem.loadInt (rowStores out row lab n μ start k) a w = Mem.loadInt μ a w := by
  rw [rowStores]
  by_cases before : start < n
  · rw [ite_eq_left before, rowStores_frame out a w lab row n _ (start+64) (k+1)]
    · apply load_store_other
      exact sep k (by omega) (by omega)
    · intro l lo hi
      exact sep l (by omega) (by omega)
  · rw [ite_eq_right before]
termination_by n-start
decreasing_by omega

private theorem canonStores_frame (out a : BitVec 64) (w : Nat)
    (lab : Nat → BitVec 32) (rows : Nat → Nat → BitVec 64) (n : Nat)
    (μ : DataMem) (i : Nat)
    (sep : ∀ l, i*canonWidth n ≤ l → l < n*canonWidth n → ByteDisjoint a w (canonSlot out l) 8) :
    Mem.loadInt (canonStores out lab rows n μ i) a w = Mem.loadInt μ a w := by
  rw [canonStores]
  by_cases before : i < n
  · rw [ite_eq_left before, canonStores_frame out a w lab rows n _ (i+1)]
    · apply rowStores_frame
      intro l lo hi
      exact sep l lo (Nat.lt_of_lt_of_le (by simpa [canonWidth, Nat.add_mul] using hi)
        (Nat.mul_le_mul_right _ (show i+1 ≤ n by omega)))
    · intro l lo hi
      exact sep l (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) lo) hi
  · rw [ite_eq_right before]
termination_by n-i
decreasing_by omega

private theorem rowStores_word (out : BitVec 64) (lab : Nat → BitVec 32)
    (row : Nat → BitVec 64) (n : Nat) (μ : DataMem) (start k j : Nat)
    (inside : start+64*j < n)
    (sep : ∀ l, k+j < l → l < k+(n-start+63)/64 →
      ByteDisjoint (canonSlot out (k+j)) 8 (canonSlot out l) 8) :
    Mem.loadInt (rowStores out row lab n μ start k) (canonSlot out (k+j)) 8 =
      some ((machineWord row lab (start+64*j) (min 64 (n-(start+64*j)))).toNat : Int) := by
  have before : start < n := by omega
  rw [rowStores, ite_eq_left before]
  cases j with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero] at sep ⊢
    rw [rowStores_frame out (canonSlot out k) 8 lab row n _ (start+64) (k+1)]
    · let v := machineWord row lab start (min 64 (n-start))
      change Mem.loadInt (Mem.storeInt μ (canonSlot out k) 8 v.toInt) (canonSlot out k) 8 =
        some (v.toNat : Int)
      have bytes : Int.toBytes 8 v.toInt = Int.toBytes 8 v.toNat := by
        rw [← Int.toBytes_emod 8 v.toInt, ← Int.toBytes_emod 8 (v.toNat : Int)]
        simp only [Int.take, BitVec.toInt_eq_toNat_bmod]
        exact congrArg (Int.toBytes 8) (Int.bmod_emod (x := (v.toNat : Int)) (m := 2^64))
      have stores : Mem.storeInt μ (canonSlot out k) 8 v.toInt =
          Mem.storeInt μ (canonSlot out k) 8 v.toNat := by
        simp only [Mem.storeInt, bytes]
      rw [stores]
      apply load_store_same _ _ _ _ (by decide) (Int.natCast_nonneg _)
      exact_mod_cast v.isLt
    · intro l lo hi
      exact sep l (by omega) (by omega)
  | succ j =>
    have addr : k+(j+1) = k+1+j := by omega
    have startEq : start+64*(j+1) = (start+64)+64*j := by omega
    rw [addr, startEq]
    apply rowStores_word out lab row n _ (start+64) (k+1) j (by omega)
    intro l lo hi
    simpa only [addr] using sep l (by omega) (by omega)
termination_by n-start
decreasing_by omega


/-- The emitted row-major layout can be read back word by word. -/
theorem canonStores_word (out : BitVec 64) (lab : Nat → BitVec 32)
    (rows : Nat → Nat → BitVec 64) (n : Nat) (μ : DataMem) (first i j : Nat)
    (lo : first ≤ i) (hi : i < n) (hj : j < canonWidth n)
    (sep : ∀ k l, k < n * canonWidth n → l < k →
      ByteDisjoint (canonSlot out k) 8 (canonSlot out l) 8) :
    Mem.loadInt (canonStores out lab rows n μ first)
      (canonSlot out (i*canonWidth n+j)) 8 =
      some ((machineWord (rows i) lab (64*j) (min 64 (n-64*j))).toNat : Int) := by
  have before : first < n := by omega
  rw [canonStores, ite_eq_left before]
  by_cases atRow : first = i
  · subst first
    have widthNext : i * canonWidth n + canonWidth n = (i+1) * canonWidth n := by
      simp only [Nat.succ_mul]
    have widthBound := Nat.mul_le_mul_right (canonWidth n) (show i+1 ≤ n by omega)
    have separateLater (l : Nat) (lt : i * canonWidth n + j < l)
        (bound : l < n * canonWidth n) :
        ByteDisjoint (canonSlot out (i * canonWidth n+j)) 8 (canonSlot out l) 8 :=
      fun a ha b hb eq => sep l _ bound lt b hb a ha eq.symm
    rw [canonStores_frame out _ 8 lab rows n _ (i+1)]
    · have inside : 0+64*j < n := by
        unfold canonWidth at hj
        omega
      simpa only [Nat.zero_add] using
        rowStores_word out lab (rows i) n μ 0 (i*canonWidth n) j inside
          (fun l lt bound => separateLater l lt (Nat.lt_of_lt_of_le
            (by simpa only [Nat.sub_zero, show (n+63)/64 = canonWidth n from rfl, widthNext] using bound)
            widthBound))
    · intro l hlo hhi
      apply separateLater l _ hhi
      omega
  · apply canonStores_word out lab rows n _ (first+1) i j (by omega) hi hj sep
termination_by n-first
decreasing_by omega

/-- Read each canonical word as the unsigned integer returned by Kraken's
    memory semantics, including words whose most significant bit is set. -/
theorem execute_rows_readback (s : MachineData) (lab : Nat → BitVec 32)
    (rows : Nat → Nat → BitVec 64) (n : Nat) (fits : n < 2^31)
    (idx : s.regs.r9 = 0) (size : s.regs.r10 = UInt64.ofNat n) (fwd : s.df = false)
    (image : SearchImage s.dmem s.regs.rsi.toBitVec s.regs.r12.toBitVec s.regs.rdi.toBitVec
      s.regs.r11.toBitVec lab rows n) :
    At 33 s fun t => t.pc = exe.addrOf 64 ∧
      ∀ i j, i < n → j < canonWidth n →
        Mem.loadInt t.data.dmem (canonSlot s.regs.rdi.toBitVec (i*canonWidth n+j)) 8 =
          some ((machineWord (rows i) lab (64*j) (min 64 (n-64*j))).toNat : Int) := by
  refine eventually_weaken _ _ _ _ ?_ (execute_rows s lab rows n fits idx size fwd image)
  rintro t ⟨pc, _, _, written, _, _⟩
  refine ⟨pc, fun i j hi hj => ?_⟩
  rw [written]
  exact canonStores_word _ lab rows n s.dmem 0 i j (Nat.zero_le _) hi hj image.separate

end DiscreteMachine
