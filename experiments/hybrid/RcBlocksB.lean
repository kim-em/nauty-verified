import RcStep

/-!
# Blocks of `refine_core`: the main loop head to the `refine_trivial` call

Each lemma runs one straight-line block (up to its branch) and states the exact machine data it
ends in, as in `IaBlocks`. Instruction numbers are directive indices in `coreProgram` (and so in
`rc`; labels count), from `core.idx`. Main-loop registers: `rbx` struct `A`, `rbp` longcode,
`r12` hint, `r13` maxpos, `r14` active, `r15` n.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

open NautyVerified.RefineCells (bit mash)

/-! ## Layout-free helpers -/

theorem mapM_some_of {f g : Nat → Option UInt8} (hfg : ∀ i, (f i).isSome → (g i).isSome) :
    ∀ L : List Nat, ((L.map f).mapM id).isSome → ((L.map g).mapM id).isSome := by
  intro L
  induction L with
  | nil => simp
  | cons i L ih =>
    intro h
    simp only [List.map_cons, List.mapM_cons, id] at h ⊢
    cases hf : f i with
    | none => simp [hf] at h
    | some x =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hfg i (by simp [hf]))
      cases hl : (L.map f).mapM id with
      | none => simp [hf, hl] at h
      | some l =>
        obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp (ih (by simp [hl]))
        simp [hy, hl']

/-- A store keeps every mapped location mapped. -/
theorem isSome_store {m : DataMem} {b : BitVec 64} {k : Nat} (a : BitVec 64) (n : Nat) (v : Int)
    (hn : n ≤ 2 ^ 64) (h : (Mem.loadInt m b k).isSome) : (Mem.loadInt (Mem.storeInt m a n v) b k).isSome := by
  unfold Mem.loadInt Mem.loadBytes at *
  rw [Option.isSome_map] at *
  refine mapM_some_of (fun i hi => ?_) _ h
  have := getElem?_storeInt m a n v (b + BitVec.ofNat 64 i) hn
  simp only [Std.ExtHashMap.get?_eq_getElem?] at hi ⊢
  rw [this]; split <;> simp [hi]

theorem rc_succ64 (i : Nat) : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]; rfl

theorem rc_succ64' (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]

theorem rc_succ64'' (i : Nat) (h : i < 2 ^ 64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 i).toNat + 1) = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem rc_sw32_64 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem rc_beq_sub (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [h, this]

theorem rc_lea1 (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 (1 * b) = BitVec.ofNat 64 (a + b) := by
  rw [Nat.one_mul, ← BitVec.ofNat_add]

/-- `MASH` in 64 bits (`xorq`, `addq`) with the final `andl` (zero-extending). -/
theorem rc_mash_bv (L x : Nat) (hL : L < 2 ^ 63) (hx : x < 2 ^ 63) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x + (BitVec.ofNat 64 L ^^^ 27421#64)) &&& 32767#32) =
      BitVec.ofNat 64 (mash L x) := by
  apply BitVec.eq_of_toNat_eq
  have hxor : L ^^^ 27421 < 2 ^ 64 := Nat.xor_lt_two_pow (by omega) (by omega)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat,
    mash, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 27421 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 32767 < 2 ^ 32 by omega)]
  rw [show 32767 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 32), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 64),
    Nat.add_comm x]

theorem rc_xor63 : ∀ k : Fin 64, BitVec.ofNat 64 (63 - k.val) ^^^ 63#64 = BitVec.ofNat 64 k.val := by decide

theorem rc_shl6 (w : Nat) (hw : w < 2 ^ 31) : BitVec.ofNat 64 w <<< 6 = BitVec.ofNat 64 (64 * w) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show w * 2 ^ 6 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 64 * w < 2 ^ 64 by omega)]
  omega

theorem isSome_of_load {m : DataMem} {a : BitVec 64} {n : Nat} {x : Int} (h : Mem.loadInt m a n = some x) :
    (Mem.loadInt m a n).isSome := by rw [h]; rfl

theorem rc_cnt6 (c : Nat) : (BitVec.setWidth 8 (BitVec.ofNat 64 c)).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64)]

theorem rc_bit_eq (c : Nat) : bit c = (9223372036854775808#64).ushiftRight (c % 64) := rfl

theorem rc_sar6 (a : Nat) (ha : a < 2 ^ 63) : (BitVec.ofNat 64 a).sshiftRight 6 = BitVec.ofNat 64 (a / 64) := by
  rw [BitVec.sshiftRight_eq_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega

variable [Kraken.WellFormedLayout rc]

/-- Instructions 163-165 (`R30`, the loop head): leave for `R21` (294) if `*numcells ≥ n`. -/
theorem blk_head (s : MachineData) (A NC : BitVec 64) (c n : Nat) (hc : c < 2 ^ 31) (hn : n < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int))
    (hnc : Mem.loadInt s.dmem NC 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 162 s (Post (if n ≤ c then 294 else 166) { s.regs with rax := .ofBitVec NC } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h24
    kstep 1
    case hread => tactic => knorm []; exact kread hnc
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hr15, ofInt_toNat32, setWidth_ofNat n (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hc, toInt_ofNat32 _ hn]
          by_cases h : n ≤ c
          · simp only [h, decide_true, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Hide the status flags behind a variable, so that `kstep` does not evaluate them. -/
theorem hide_flags {P : MachineState → Prop} {r : Reg64s} {z : RegZmms}
    {st : StatusFlags} {df : Bool} {m : DataMem} {pc : _root_.Int64}
    (h : ∀ S : StatusFlags, S = st → Eventually (step1 rc.toExecutable) P
      ⟨{regs := r, zmms := z, status := S, df := df, dmem := m}, pc⟩) :
    Eventually (step1 rc.toExecutable) P ⟨{regs := r, zmms := z, status := st, df := df, dmem := m}, pc⟩ :=
  h st rfl

/-- Instructions 166-170: `split1 = hint`, `w = SETWD(hint)`, the word `active[w]`, `1 << 63`. -/
theorem blk_hint (s : MachineData) (ACT x : BitVec 64) (h : Nat) (hh : h < 2 ^ 31)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 h) (hr14 : s.regs.r14.toBitVec = ACT)
    (hld : Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (8 * (h / 64))) 8 = some (x.toNat : Int)) :
    At 166 s (Post 171
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 h), rdx := .ofBitVec (BitVec.ofNat 64 (h / 64)),
          rsi := .ofBitVec x, rax := .ofBitVec 9223372036854775808#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      simp (config := { zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All,
        BitVec.reduceSetWidth, BitVec.reduceToNat, Nat.reduceAnd, Nat.reduceBEq, Nat.reduceSub, BitVec.reduceOfNat,
        BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
      intro f1 f2
      knorm [hr12, rc_sar6 h (by omega)]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr12, hr14]; exact kread hld
        kstep 1
        tactic =>
          knorm []
          kfin

/-- Instruction 171: `rax >> (rcx & 63)` by `shr %cl`. -/
theorem blk_shr115 (s : MachineData) (v : BitVec 64) (c : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = v) :
    At 171 s (Post 172 { s.regs with rax := .ofBitVec (v >>> (c % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrax, rc_cnt6]
      have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize c % 64 = k at *
      by_cases h0 : k = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.ushiftRight_zero]
        kfin
      · simp only [show (k == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : k = 1
            · simp only [show (k == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (k == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

/-- Instructions 172-173: `ISELEMENT(active, hint)` goes to `R22` (201). -/
theorem blk_isel (s : MachineData) (x b : BitVec 64) (hrsi : s.regs.rsi.toBitVec = x)
    (hrax : s.regs.rax.toBitVec = b) :
    At 172 s (Post (if x &&& b = 0 then 174 else 201) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hrsi]
      by_cases h : x &&& b = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (x &&& b == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- Instructions 174-176: `BITMASK(SETBT(hint))` as `bit - 1`, the masked word, `m`. -/
theorem blk_mask (s : MachineData) (A x b : BitVec 64) (m : Nat) (hm : m < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A) (hrsi : s.regs.rsi.toBitVec = x) (hrax : s.regs.rax.toBitVec = b)
    (h76 : Mem.loadInt s.dmem (A + 76#64) 4 = some ((BitVec.ofNat 32 m).toNat : Int)) :
    At 174 s (Post 177
      { s.regs with
          rax := .ofBitVec (b - 1), rsi := .ofBitVec (x &&& (b - 1)), r8 := .ofBitVec (BitVec.ofNat 64 m) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h76
    kstep 0
    tactic =>
      knorm [hrax, hrsi, ofInt_toNat32, signExtend_ofNat m hm]
      kfin

/-- Instructions 178-179 (`R25`): a nonzero word goes to `R23` (196). -/
theorem blk_s1t (s : MachineData) (x : BitVec 64) (hrsi : s.regs.rsi.toBitVec = x) :
    At 177 s (Post (if x = 0 then 180 else 196) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrsi, BitVec.and_self]
      by_cases h : x = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (x == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- Instructions 180-182, the words are done: `++w`, `w ≥ m` goes to `R24` (185). -/
theorem blk_s1e (s : MachineData) (w m : Nat) (hw : w + 1 < 2 ^ 31) (hm : m < 2 ^ 31) (hwm : m ≤ w + 1)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 w) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 m) :
    At 180 s (Post 185 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (w + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrdx, hr8, rc_succ64, rc_succ64', rc_succ64'' w (by omega)]
      rw [ge64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      simp only [show (m : Int) ≤ ((w + 1 : Nat) : Int) by omega, decide_true, ↓reduceIte, Kraken.Effects.All]
      kfin

/-- Instructions 180-184, the next word: `++w`, `x = active[w]`, back to `R25` (177). -/
theorem blk_s1n (s : MachineData) (ACT y : BitVec 64) (w m : Nat) (hw : w + 1 < 2 ^ 31) (hm : m < 2 ^ 31)
    (hwm : w + 1 < m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 w) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 m)
    (hr14 : s.regs.r14.toBitVec = ACT)
    (hld : Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (8 * (w + 1))) 8 = some (y.toNat : Int)) :
    At 180 s (Post 177 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (w + 1)), rsi := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrdx, hr8, rc_succ64, rc_succ64', rc_succ64'' w (by omega)]
      rw [ge64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      simp only [show ¬ ((m : Int) ≤ ((w + 1 : Nat) : Int)) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        Kraken.Effects.All]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr14]; exact kread hld
        kstep 1
        tactic =>
          knorm []
          kfin

/-- Instructions 186-187 (`R24`): `w = 0`, `x = active[0]`. -/
theorem blk_wrap (s : MachineData) (ACT y : BitVec 64) (hr14 : s.regs.r14.toBitVec = ACT)
    (hld : Mem.loadInt s.dmem ACT 8 = some (y.toNat : Int)) :
    At 185 s (Post 188 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 0), rsi := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hr14]; exact kread hld
    kstep 0
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 189-190 (`R26`): a nonzero word goes to `R23` (196). -/
theorem blk_s2t (s : MachineData) (x : BitVec 64) (hrsi : s.regs.rsi.toBitVec = x) :
    At 188 s (Post (if x = 0 then 191 else 196) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrsi, BitVec.and_self]
      by_cases h : x = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (x == 0#64) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- Instructions 191-193, `active` is empty: `++w`, `w ≥ m` goes to `R21` (294). -/
theorem blk_s2e (s : MachineData) (w m : Nat) (hw : w + 1 < 2 ^ 31) (hm : m < 2 ^ 31) (hwm : m ≤ w + 1)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 w) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 m) :
    At 191 s (Post 294 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (w + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrdx, hr8, rc_succ64, rc_succ64', rc_succ64'' w (by omega)]
      rw [ge64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      simp only [show (m : Int) ≤ ((w + 1 : Nat) : Int) by omega, decide_true, ↓reduceIte, Kraken.Effects.All]
      kfin

/-- Instructions 191-195, the next word: `++w`, `x = active[w]`, back to `R26` (188). -/
theorem blk_s2n (s : MachineData) (ACT y : BitVec 64) (w m : Nat) (hw : w + 1 < 2 ^ 31) (hm : m < 2 ^ 31)
    (hwm : w + 1 < m)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 w) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 m)
    (hr14 : s.regs.r14.toBitVec = ACT)
    (hld : Mem.loadInt s.dmem (ACT + BitVec.ofNat 64 (8 * (w + 1))) 8 = some (y.toNat : Int)) :
    At 191 s (Post 188 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (w + 1)), rsi := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrdx, hr8, rc_succ64, rc_succ64', rc_succ64'' w (by omega)]
      rw [ge64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      simp only [show ¬ ((m : Int) ≤ ((w + 1 : Nat) : Int)) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        Kraken.Effects.All]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr14]; exact kread hld
        kstep 1
        tactic =>
          knorm []
          kfin

/-- Instructions 197-200 (`R23`): `split1 = 64 w + FIRSTBITNZ(x)`, with `FIRSTBITNZ(x) = bsr(x) ^ 63 = clz x`. -/
theorem blk_bit (s : MachineData) (x : BitVec 64) (w : Nat) (hw : w < 2 ^ 31) (hx : x ≠ 0)
    (hrsi : s.regs.rsi.toBitVec = x) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 w) :
    At 196 s (Post 201
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 (64 * w + x.clz.toNat)), rdx := .ofBitVec (BitVec.ofNat 64 (64 * w)) }
      s.zmms s.dmem s.df) := by
  unfold At
  have hcl : x.clz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.clz_lt_iff_ne_zero.mpr hx
  have bsr_eq : 63#64 - x.clz = BitVec.ofNat 64 (63 - x.clz.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    omega
  have e63 := rc_xor63 ⟨x.clz.toNat, hcl⟩
  simp only at e63
  have hadd : BitVec.ofNat 64 (64 * w) + x.clz = BitVec.ofNat 64 (64 * w + x.clz.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  sym =>
    kstep 2
    tactic =>
      have hx' : (x == 0) = false := by simpa using hx
      knorm [hrsi, hx', bsr_eq, e63, Bool.false_eq_true, ↓reduceIte]
      sym =>
        kstep 1
        tactic =>
          simp (config := { zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All,
            BitVec.reduceSetWidth, BitVec.reduceToNat, Nat.reduceAnd, Nat.reduceBEq, Nat.reduceSub, BitVec.reduceOfNat,
            BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
          intro f1 f2
          knorm [hrdx, rc_shl6 w hw]
          sym =>
            kstep 1
            tactic =>
              knorm [hadd]
              kfin

/-- Instructions 202-204 (`R22`): `SETWD(split1)`, `1 << 63`. -/
theorem blk_del1 (s : MachineData) (c : Nat) (hc : c < 2 ^ 31) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) :
    At 201 s (Post 205
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (c / 64)), rax := .ofBitVec 9223372036854775808#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      simp (config := { zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All,
        BitVec.reduceSetWidth, BitVec.reduceToNat, Nat.reduceAnd, Nat.reduceBEq, Nat.reduceSub, BitVec.reduceOfNat,
        BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
      intro f1 f2
      knorm [hrcx, rc_sar6 c (by omega)]
      sym =>
        kstep 1
        tactic =>
          knorm []
          kfin

/-- Instruction 205: `rax >> (rcx & 63)` by `shr %cl`. -/
theorem blk_shr149 (s : MachineData) (v : BitVec 64) (c : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrax : s.regs.rax.toBitVec = v) :
    At 205 s (Post 206 { s.regs with rax := .ofBitVec (v >>> (c % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrax, rc_cnt6]
      have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize c % 64 = k at *
      by_cases h0 : k = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.ushiftRight_zero]
        kfin
      · simp only [show (k == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : k = 1
            · simp only [show (k == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (k == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

/-- Instructions 206-210: `DELELEMENT(active, split1)` (`active[w] &= ~b`), `ptn`, `level`,
    `split2 = split1`. -/
theorem blk_del2 (s : MachineData) (A ACT D b u PTN : BitVec 64) (lv : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = A) (hr14 : s.regs.r14.toBitVec = ACT) (hrax : s.regs.rax.toBitVec = b)
    (hD : ACT + s.regs.rdx.toBitVec * 8#64 = D)
    (hu : Mem.loadInt s.dmem D 8 = some (u.toNat : Int))
    (h16 : Mem.loadInt (Mem.storeInt s.dmem D 8 (u &&& ~~~b).toInt) (A + 16#64) 8 = some (PTN.toNat : Int))
    (h72 : Mem.loadInt (Mem.storeInt s.dmem D 8 (u &&& ~~~b).toInt) (A + 72#64) 4 = some (lv.toNat : Int)) :
    At 206 s (Post 211
      { s.regs with
          rax := .ofBitVec (~~~b), rsi := .ofBitVec PTN, rdi := .ofBitVec (lv.setWidth 64), rdx := s.regs.rcx }
      s.zmms (Mem.storeInt s.dmem D 8 (u &&& ~~~b).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hr14, hrax, hD]; exact kread hu
    kstep 0
    case mapped => tactic => knorm [hr14, hD]; rw [hu]; rfl
    kstep 1
    case hread => tactic => knorm [hrbx, hrax, hr14, hD]; exact kread h16
    kstep 1
    case hread => tactic => knorm [hrbx, hrax, hr14, hD]; exact kread h72
    kstep 1
    tactic =>
      knorm [hr14, hD, hrax, ofInt_toNat32, ofInt_toNat]
      kfin

/-- Instructions 212-213 (`R28`): `ptn[split2] ≤ level` goes to `R27` (216). -/
theorem blk_spc (s : MachineData) (PTN : BitVec 64) (j : Nat) (p lv : BitVec 32)
    (hrsi : s.regs.rsi.toBitVec = PTN) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j)
    (hrdi : s.regs.rdi.toBitVec = lv.setWidth 64)
    (hp : Mem.loadInt s.dmem (PTN + BitVec.ofNat 64 (4 * j)) 4 = some (p.toNat : Int)) :
    At 211 s (Post (if p.toInt ≤ lv.toInt then 216 else 214) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrdx]; exact kread hp
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrdi, ofInt_toNat32, rc_sw32_64]
          rw [le32' _ _ _ _ rfl rfl]
          by_cases h : p.toInt ≤ lv.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 214-215: `++split2`, back to `R28` (211). -/
theorem blk_spi (s : MachineData) (j : Nat) (hj : j < 2 ^ 63) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 j) :
    At 214 s (Post 211 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (j + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrdx, rc_succ64, rc_succ64', rc_succ64'' j (by omega)]
      kfin

/-- Instructions 217-222 (`R27`): `longcode = MASH(longcode, split1 + split2)`; a trivial cell
    (`split2 = split1`) falls through to 199, else to `R29` (233). -/
theorem blk_mash (s : MachineData) (c d L : Nat) (hcd : c + d < 2 ^ 31) (hL : L < 2 ^ 63)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 d)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 L) :
    At 216 s (Post (if d = c then 223 else 233)
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (c + d)), rbp := .ofBitVec (BitVec.ofNat 64 (mash L (c + d))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 6
    tactic =>
      knorm [hrcx, hrdx, hrbp, rc_lea1, rc_mash_bv L (c + d) hL (by omega), rc_beq_sub d c (by omega) (by omega)]
      by_cases h : d = c
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 223-227: the triv struct's varying fields (`split1` 396, `hint` 400, `longcode` 408),
    `rdi = &triv`, `rsp += 8` (the `call` pushes it back). -/
theorem blk_triv (s : MachineData) (A : BitVec 64) (c h L : Nat) (hc : c < 2 ^ 32) (hh : h < 2 ^ 32)
    (hrbx : s.regs.rbx.toBitVec = A) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 h) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 L)
    (h396 : (Mem.loadInt s.dmem (A + 396#64) 4).isSome) (h400 : (Mem.loadInt s.dmem (A + 400#64) 4).isSome)
    (h408 : (Mem.loadInt s.dmem (A + 408#64) 8).isSome) :
    At 223 s (Post 228
      { s.regs with rdi := .ofBitVec (A + 328#64), rsp := .ofBitVec (s.regs.rsp.toBitVec + 8#64) }
      s.zmms
      (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (A + 396#64) 4 (BitVec.ofNat 32 c).toInt)
        (A + 400#64) 4 (BitVec.ofNat 32 h).toInt) (A + 408#64) 8 (BitVec.ofNat 64 L).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case mapped => tactic => knorm [hrbx]; exact isSome_store _ _ _ (by decide) h400
    kstep 1
    case mapped => tactic => knorm [hrbx]; exact isSome_store _ _ _ (by decide) (isSome_store _ _ _ (by decide) h408)
    kstep 2
    tactic =>
      knorm [hrbx, hrcx, hr12, hrbp, setWidth_ofNat c hc, setWidth_ofNat h hh,
        (rfl : BitVec.ofInt 64 (Int64.toInt 396) = 396#64), (rfl : BitVec.ofInt 64 (Int64.toInt 400) = 400#64),
        (rfl : BitVec.ofInt 64 (Int64.toInt 408) = 408#64)]
      kfin
      all_goals rfl

end NautyVerified.Hybrid.RcAsm
