import SgBlocksF
import SgBmMem

/-!
# Blocks of `refine_sg_pure`: the bitmap sort `.Lbm` (instructions 979-1030)

All values are small naturals (below `2 ^ 31`) held as `BitVec.ofNat 64 v`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-- `ja` after `cmpl $k`: unsigned `d > k`. -/
theorem ja32 (d k : Nat) (hd : d < 2 ^ 32) (hk : k < 2 ^ 32) :
    (!((BitVec.ofNat 32 d - BitVec.ofNat 32 k).unsigned != (BitVec.ofNat 32 d).unsigned - (BitVec.ofNat 32 k).unsigned) &&
      !(BitVec.ofNat 32 d - BitVec.ofNat 32 k == 0#32)) = decide (k < d) := by
  simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hk]
  rw [sub_beq0]
  by_cases h : k < d
  · have e1 : (2 ^ 32 - k + d) % 2 ^ 32 = d - k := by omega
    have e2 : BitVec.ofNat 32 d ≠ BitVec.ofNat 32 k := fun e => by
      have := congrArg BitVec.toNat e; simp at this; omega
    simp only [e1, e2, h, decide_true, decide_false]
    simp; omega
  · by_cases h' : k = d
    · subst h'; simp
    · have e1 : (2 ^ 32 - k + d) % 2 ^ 32 = 2 ^ 32 - k + d := by omega
      simp only [e1, h, decide_false]
      simp; omega

theorem shl6 (lo : Nat) (h : lo < 2 ^ 25) : (BitVec.ofNat 32 lo <<< 6).setWidth 64 = BitVec.ofNat 64 (64 * lo) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : lo < 2 ^ 32)]
  omega

theorem addr_bm (A : BitVec 64) (k : Nat) (hk : k < 64) :
    A + BitVec.ofNat 64 (8 * k) + BitVec.ofInt 64 (Int64.toInt 480) = A + 148 + BitVec.ofNat 64 (332 + 8 * k) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 480) = BitVec.ofNat 64 480 from rfl, BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.ofNat_add, show (148 : BitVec 64) = BitVec.ofNat 64 148 from rfl, ← BitVec.ofNat_add]
  congr 2; omega

theorem and63 (y : Nat) (hy : y < 2 ^ 64) : (BitVec.ofNat 64 y).toNat &&& 63 = y % 64 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

variable [Kraken.WellFormedLayout sg]

/-- Instructions 980-982: `min = max = hcl[0]`, `i = 1`. -/
theorem blk_b0 (s : MachineData) (X : BitVec 64) (x : Nat) (hx : x < 2 ^ 31)
    (hr12 : s.regs.r12.toBitVec = X)
    (hv : Mem.loadInt s.dmem X 4 = some ((BitVec.ofNat 32 x).toNat : Int)) :
    At 979 s (Post 983 { s.regs with
        rax := .ofBitVec (BitVec.ofNat 64 x), rcx := .ofBitVec (BitVec.ofNat 64 x),
        rdx := .ofBitVec (BitVec.ofNat 64 1) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr12]; exact kread hv
    kstep 2
    tactic =>
      knorm [hr12, ofInt_toNat, sw32_64', setWidth_ofNat' x (by omega)]
      kfin

/-- Instructions 984-991 (`.Lbmm`): `v = hcl[i]`, `min = v < min ? v : min`, `max = max < v ? v : max`,
    `++i`, `i < len`? -/
theorem blk_bmm (s : MachineData) (X : BitVec 64) (a c i len w : Nat) (ha : a < 2 ^ 31) (hc : c < 2 ^ 31)
    (hw : w < 2 ^ 31) (hi : i + 1 < 2 ^ 31) (hl : len < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 len)
    (hr12 : s.regs.r12.toBitVec = X)
    (hv : Mem.loadInt s.dmem (X + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 w).toNat : Int)) :
    At 983 s (Post (if i + 1 < len then 983 else 992) { s.regs with
        rsi := .ofBitVec (BitVec.ofNat 64 w), rax := .ofBitVec (BitVec.ofNat 64 (if w < a then w else a)),
        rcx := .ofBitVec (BitVec.ofNat 64 (if c < w then w else c)), rdx := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdx, hr12, setWidth_ofNat i (by omega), setWidth_ofNat' i (by omega), mul4]; exact kread hv
    kstep 6
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hrcx, hrdx, hrbp, hr12, ofInt_toNat, sw32_64', setWidth_ofNat a (by omega),
            setWidth_ofNat c (by omega), setWidth_ofNat w (by omega), setWidth_ofNat' w (by omega),
            rdx_ntz i (by omega), setWidth_ofNat len (by omega), setWidth_ofNat i (by omega), succ32,
            setWidth_ofNat (i + 1) (by omega)]
          rw [g32' _ _ _ _ rfl rfl, l32' _ _ _ _ rfl rfl, l32' _ _ _ _ rfl rfl, toInt_ofNat32 a ha,
            toInt_ofNat32 w hw, toInt_ofNat32 c hc, toInt_ofNat32 (i + 1) hi, toInt_ofNat32 len hl, dlt_nat, dlt_nat,
            dlt_nat]
          have e1 : BitVec.setWidth 64 (if decide (w < a) = true then BitVec.ofNat 32 w else BitVec.ofNat 32 a) =
              BitVec.ofNat 64 (if w < a then w else a) := by
            by_cases h : w < a <;> simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
              exact setWidth_ofNat' _ (by omega)
          have e2 : BitVec.setWidth 64 (if decide (c < w) = true then BitVec.ofNat 32 w else BitVec.ofNat 32 c) =
              BitVec.ofNat 64 (if c < w then w else c) := by
            by_cases h : c < w <;> simp only [h, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
              exact setWidth_ofNat' _ (by omega)
          rw [e1, e2]
          by_cases h : i + 1 < len
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 992-996: `lo = min >> 6`, `d = (max >> 6) - lo`; `d > 63` (unsigned)? -/
theorem blk_brange (s : MachineData) (a c : Nat) (ha : a < 2 ^ 31) (hc : c < 2 ^ 31) (hac : a ≤ c)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) :
    At 992 s (Post (if 63 < c / 64 - a / 64 then 251 else 997) { s.regs with
        rax := .ofBitVec (BitVec.ofNat 64 (a / 64)), rcx := .ofBitVec (BitVec.ofNat 64 (c / 64 - a / 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af of
      knorm [hrax, setWidth_ofNat a (by omega), shr6' a (by omega)]
      sym =>
        kstep 1
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
            Kraken.Effects.All]
          intro af' of'
          knorm [hrcx, setWidth_ofNat c (by omega), shr6' c (by omega)]
          sym =>
            kstep 2
            tactic =>
              refine hide_flags fun S hS => ?_
              sym =>
                kstep 1
                tactic =>
                  subst hS
                  knorm [setWidth_ofNat (a / 64) (by omega), setWidth_ofNat (c / 64) (by omega),
                    sub32 (c / 64) (a / 64) (by omega) (by omega), sw32_64', setWidth_ofNat' (c / 64 - a / 64) (by omega)]
                  rw [setWidth_ofNat (c / 64 - a / 64) (by omega), show (63#32) = BitVec.ofNat 32 63 from rfl,
                    ja32 _ _ (by omega) (by omega)]
                  by_cases h : 63 < c / 64 - a / 64
                  · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
                    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
                  · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 997-998: `base = lo << 6`, `i = 0`. -/
theorem blk_bbase (s : MachineData) (lo : Nat) (hlo : lo < 2 ^ 25)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 lo) :
    At 997 s (Post 999 { s.regs with
        rax := .ofBitVec (BitVec.ofNat 64 (64 * lo)), rdx := .ofBitVec (BitVec.ofNat 64 0) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af cf
      sym =>
        kstep 1
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
            Kraken.Effects.All]
          try intro af'
          have hn : s.regs.rax.toNat = lo := by
            rw [← UInt64.toNat_toBitVec, hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          knorm [hn, shl6 lo hlo, BitVec.xor_self, BitVec.setWidth_zero]
          kfin

/-- Instructions 1000-1009 (`.Lbset`): `y = hcl[i] - base`, `bm[y >> 6] |= 1 << (y & 63)`, `++i`, `i < len`? -/
theorem blk_bset (s : MachineData) (X A : BitVec 64) (base i len x : Nat) (wv : BitVec 64)
    (hbx : base ≤ x) (hx : x < 2 ^ 31) (hi : i + 1 < 2 ^ 31) (hl : len < 2 ^ 31) (hy : (x - base) / 64 < 64)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 base) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 i)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 len) (hr12 : s.regs.r12.toBitVec = X)
    (hrdi : s.regs.rdi.toBitVec = A)
    (hv : Mem.loadInt s.dmem (X + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (A + 148 + BitVec.ofNat 64 (332 + 8 * ((x - base) / 64))) 8 = some (wv.toNat : Int)) :
    At 999 s (Post (if i + 1 < len then 999 else 1010) { s.regs with
        rsi := .ofBitVec (BitVec.ofNat 64 (x - base)), rbx := .ofBitVec (BitVec.ofNat 64 ((x - base) / 64)),
        r13 := .ofBitVec (1#64 <<< ((x - base) % 64)), rdx := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (A + 148 + BitVec.ofNat 64 (332 + 8 * ((x - base) / 64))) 8
        (wv ||| 1#64 <<< ((x - base) % 64)).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdx, hr12, setWidth_ofNat i (by omega), setWidth_ofNat' i (by omega), mul4]; exact kread hv
    kstep 2
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      intro af of
      knorm [hrax, ofInt_toNat, sw32_64', setWidth_ofNat base (by omega), sub32 x base hbx (by omega),
        setWidth_ofNat' (x - base) (by omega), setWidth_ofNat (x - base) (by omega), shr6' (x - base) (by omega)]
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 2
        kstep 1
        case hread => tactic => knorm [hrdi, addr_bm A _ hy]; exact kread hw
        kstep 0
        tactic => knorm [hrdi, addr_bm A _ hy]; rw [hw]; rfl
        kstep 0
        tactic =>
          knorm [hrdi, addr_bm A _ hy, ofInt_toNat, and63 (x - base) (by omega)]
          refine hide_flags fun S2 hS2 => ?_
          sym =>
            kstep 2
            tactic =>
              refine hide_flags fun S3 hS3 => ?_
              sym =>
                kstep 1
                tactic =>
                  subst hS3
                  knorm [hrdx, hrbp, rdx_ntz i (by omega), setWidth_ofNat len (by omega),
                    setWidth_ofNat i (by omega), succ32, setWidth_ofNat (i + 1) (by omega)]
                  rw [l32' _ _ _ _ rfl rfl, toInt_ofNat32 (i + 1) hi, toInt_ofNat32 len hl, dlt_nat]
                  by_cases h : i + 1 < len
                  · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
                    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
                  · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 1010-1011: `k = 0`, `out = 0`. -/
theorem blk_bz (s : MachineData) :
    At 1010 s (Post 1012 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 0), rsi := .ofBitVec (BitVec.ofNat 64 0) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
        Kraken.Effects.All]
      try intro af
      sym =>
        kstep 1
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
            Kraken.Effects.All]
          try intro af'
          knorm [BitVec.xor_self, BitVec.setWidth_zero]
          kfin

/-- Instructions 1013-1015 (`.Lbw`): `w = bm[k]`; `w == 0`? -/
theorem blk_bw (s : MachineData) (A : BitVec 64) (k : Nat) (wv : BitVec 64) (hk : k < 64)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k) (hrdi : s.regs.rdi.toBitVec = A)
    (hw : Mem.loadInt s.dmem (A + 148 + BitVec.ofNat 64 (332 + 8 * k)) 8 = some (wv.toNat : Int)) :
    At 1012 s (Post (if wv = 0 then 1025 else 1016) { s.regs with r13 := .ofBitVec wv } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi, hrdx, addr_bm A _ hk]; exact kread hw
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [BitVec.and_self]
          by_cases hz : wv = 0
          · subst hz
            simp only [beq_self_eq_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · have hz' : (wv == 0#64) = false := beq_eq_false_iff_ne.mpr hz
            simp only [hz, hz', ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instruction 1016: `bm[k] = 0`. -/
theorem blk_bw0 (s : MachineData) (A : BitVec 64) (k : Nat) (hk : k < 64)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k) (hrdi : s.regs.rdi.toBitVec = A)
    (hm : (Mem.loadInt s.dmem (A + 148 + BitVec.ofNat 64 (332 + 8 * k)) 8).isSome) :
    At 1016 s (Post 1017 s.regs s.zmms (Mem.storeInt s.dmem (A + 148 + BitVec.ofNat 64 (332 + 8 * k)) 8
      (0 : BitVec 64).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdi, hrdx, addr_bm A _ hk]; exact hm
    tactic =>
      knorm [hrdi, hrdx, addr_bm A _ hk]
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩


end NautyVerified.Hybrid.SgAsm
