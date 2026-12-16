import BcOuter
import BcWindow
import BcSpecProof

/-!
# `bestcell_core.S` implements `BestcellCore.onBytes`

`ctx_spec` runs the routine from its entry: the prelude zeroing `workperm[0..n)` and
`bucket[0..n)` (`prelude_spec`, below), the register parking and the starts scan
(`blk_entry`, `loop_scan`), the return of `n` when no cell is nonsingleton (`blk_retn`), else
the clear (`loop_zero`), the label cache (`loop_cache`), the `v2` loop (`loop_v2`), the argmax
(`loop_max`) and the result (`blk_found`), then the restores and the return (`blk_ret`). The
window path is `win_path` (`BcWindow`); `bc_native_of_ctx` turns `CtxSpec` into the
byte-level contract `BcNative` of the linked routine.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore

set_option linter.deprecated false

section Prelude

/-!
## The prelude: `workperm[0..n)` and `bucket[0..n)` zeroed

Instructions 0-26 (check39 BZ, moved from `bestcell`'s C): `xmm0 = 0`, `r10 = 16 (n / 4)` (the
bytes of the 4-int blocks), then the 16-byte block loop `.Lbz`/`.Lbzt` (11-17: `vmovdqu` at byte
offset `rdx` of `workperm` and of `bucket`, back while `rdx <u r10`), then `rdx = rdx / 4` and the
int loop `.Lbz1`/`.Lbz1t` (20-26: `workperm[rdx] = bucket[rdx] = 0`, back while `rdx <u n`).
`prelude_spec`: from the entry with `E.Img st`, the routine reaches instruction 27 (the old
entry) with `E.Img (zeroWB n st)`, the registers other than `rax`, `rcx`, `rdx`, `rsi`, `r10`,
`r11` and `xmm0` unchanged.
-/

set_option linter.unusedSimpArgs false

/-! ## Stores (as `RcMem`, `RcStep`) -/

private theorem pz_mapM_isSome (xs : List (Option UInt8)) :
    (xs.mapM id).isSome ↔ ∀ x ∈ xs, x.isSome := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x <;> cases e : xs.mapM id <;> simp_all [List.mapM_cons]

theorem pz_mapped_iff (m : DataMem) (a : BitVec 64) (n : Nat) :
    (Mem.loadInt m a n).isSome ↔ ∀ j < n, a + .ofNat 64 j ∈ m := by
  unfold Mem.loadInt Mem.loadBytes
  rw [Option.isSome_map, pz_mapM_isSome]
  simp [Std.ExtHashMap.get?_eq_getElem?]

/-- A store keeps every mapped load mapped. -/
theorem pz_mapped_store {m : DataMem} {a : BitVec 64} {n : Nat} (h : (Mem.loadInt m a n).isSome)
    (b : BitVec 64) (k : Nat) (v : Int) : (Mem.loadInt (Mem.storeInt m b k v) a n).isSome := by
  apply (pz_mapped_iff ..).mpr
  intro j hj
  apply Std.ExtHashMap.mem_union_of_left
  exact (pz_mapped_iff ..).mp h j hj

/-! The 16-byte zeroing stores `vmovdqu %xmm0, (base,index)`: the operand reads and the
store (`pz_storeAvxMapped`, as `RcAsm.storeAvxMapped`), for this module only. -/

attribute [local kstep] AvxRegOrMem.interp MachineData.setAvx

theorem pz_storeAvxMapped (s : MachineData) (addr : BitVec 64) (w : AvxWidth)
    (v : w.type) (ret : MachineData → Effects) (mapped : (Mem.loadInt s.dmem addr w.bytes).isSome) :
    s.storeAvx addr v ret false = Kraken.require_access .require_write_access addr (UInt64.ofNat w.bytes)
      (fun _ => ret {s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt}) := by
  obtain ⟨old, read⟩ := Option.isSome_iff_exists.mp mapped
  simp only [MachineData.storeAvx, read, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

attribute [local kspec] pz_storeAvxMapped

/-! ## Arithmetic -/

/-- The bits of `n < 2^64` from `k` up. -/
theorem pz_and_low (n k : Nat) (hk : k ≤ 64) (hn : n < 2 ^ 64) :
    n &&& ((2 ^ (64 - k) - 1) * 2 ^ k) = n / 2 ^ k * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h1 : k ≤ i
  · by_cases h2 : i < 64
    · simp [h1, show i - k < 64 - k by omega, Nat.sub_add_cancel h1]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, show ¬ i - k < 64 - k by omega, Nat.sub_add_cancel h1, this]
  · simp [h1]

/-- `(n & -4) << 2`: the bytes of the 4-int blocks. -/
theorem pz_and_shl4 (n : Nat) (hn : n < 2 ^ 62) :
    (BitVec.ofNat 64 n &&& 18446744073709551612#64) <<< 2 = BitVec.ofNat 64 (16 * (n / 4)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    show 18446744073709551612 % 2 ^ 64 = (2 ^ (64 - 2) - 1) * 2 ^ 2 from rfl,
    pz_and_low n 2 (by decide) (by omega), Nat.shiftLeft_eq]
  omega

theorem pz_shr2 (k : Nat) (hk : k < 2 ^ 63) : (BitVec.ofNat 64 k).ushiftRight 2 = BitVec.ofNat 64 (k / 4) := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 k >>> 2).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The carry of `a - b`: `a <u b`. -/
theorem pz_cf64 (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  simp only [BitVec.unsigned, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  by_cases h : a.toNat < b.toNat
  · have : ((2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 : Nat) = 2 ^ 64 - b.toNat + a.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [h, decide_true, bne_iff_ne, ne_eq]
    omega
  · have : ((2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 : Nat) = a.toNat - b.toNat := by
      rw [show 2 ^ 64 - b.toNat + a.toNat = 2 ^ 64 + (a.toNat - b.toNat) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_false, bne_eq_false_iff_eq]
    omega

theorem pz_toNat (a : Nat) (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem pz_succ16 (k : Nat) : BitVec.ofNat 64 k + 16#64 = BitVec.ofNat 64 (k + 16) := by
  rw [BitVec.ofNat_add]

theorem pz_succ1 (k : Nat) : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.ofNat_add]

/-! ## The zeroing's memory -/

/-- 16-byte blocks `k .. k + j` of `W` and of `B` zeroed, in the loop's order. -/
def pzb (W B : BitVec 64) : DataMem → Nat → Nat → DataMem
  | m, _, 0 => m
  | m, k, j + 1 => pzb W B (Mem.storeInt (Mem.storeInt m (W + BitVec.ofNat 64 (16 * k)) 16 0)
      (B + BitVec.ofNat 64 (16 * k)) 16 0) (k + 1) j

/-- Ints `k .. k + j` of `W` and of `B` zeroed, in the loop's order. -/
def pzi (W B : BitVec 64) : DataMem → Nat → Nat → DataMem
  | m, _, 0 => m
  | m, k, j + 1 => pzi W B (Mem.storeInt (Mem.storeInt m (W + BitVec.ofNat 64 (4 * k)) 4 0)
      (B + BitVec.ofNat 64 (4 * k)) 4 0) (k + 1) j

theorem pz_toBytes_zero : ∀ (k i : Nat), (Int.toBytes k 0)[i]! = 0
  | 0, i => by simp [Int.toBytes]; rfl
  | k + 1, 0 => by simp [Int.toBytes, Int.take]
  | k + 1, i + 1 => by
    simp only [Int.toBytes, Int.zero_ediv, List.getElem!_cons_succ]
    exact pz_toBytes_zero k i

/-- A zero store, byte by byte. -/
theorem pz_store0_get (m : DataMem) (a x : BitVec 64) (k : Nat) (hk : k ≤ 2 ^ 64) :
    (Mem.storeInt m a k 0)[x]? = if (x - a).toNat < k then some 0 else m[x]? := by
  rw [getElem?_storeInt _ _ _ _ _ hk]
  split
  · rw [pz_toBytes_zero]
  · rfl

/-- The offset of `x` from `b + o`, in terms of its offset from `b`. -/
theorem pz_off_lt (x b : BitVec 64) (o w : Nat) (h : o + w ≤ 2 ^ 64) :
    (x - (b + BitVec.ofNat 64 o)).toNat < w ↔ o ≤ (x - b).toNat ∧ (x - b).toNat < o + w := by
  have e : x - (b + BitVec.ofNat 64 o) = (x - b) - BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (x - b).isLt
  by_cases ho : o < 2 ^ 64
  · rw [Nat.mod_eq_of_lt ho]
    by_cases hw : o ≤ (x - b).toNat
    · rw [show 2 ^ 64 - o + (x - b).toNat = 2 ^ 64 + ((x - b).toNat - o) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · omega

theorem pz_ite_zero (P Q : Prop) [Decidable P] [Decidable Q] (v : Option UInt8) :
    (if P then some (0 : UInt8) else if Q then some 0 else v) = if P ∨ Q then some 0 else v := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem pz_ite_iff {α : Type} {P Q : Prop} [Decidable P] [Decidable Q] (a b : α) (h : P ↔ Q) :
    (if P then a else b) = if Q then a else b := by
  by_cases hQ : Q
  · rw [if_pos (h.mpr hQ), if_pos hQ]
  · rw [if_neg (fun hP => hQ (h.mp hP)), if_neg hQ]

theorem pzb_get (W B : BitVec 64) (x : BitVec 64) : ∀ (j k : Nat) (m : DataMem), 16 * (k + j) ≤ 2 ^ 64 →
    (pzb W B m k j)[x]? = if (16 * k ≤ (x - W).toNat ∧ (x - W).toNat < 16 * (k + j)) ∨
      (16 * k ≤ (x - B).toNat ∧ (x - B).toNat < 16 * (k + j)) then some 0 else m[x]?
  | 0, k, m, _ => by simp only [pzb]; rw [if_neg (by omega)]
  | j + 1, k, m, h => by
    rw [pzb, pzb_get W B x j (k + 1) _ (by omega), pz_store0_get _ _ _ _ (by omega),
      pz_store0_get _ _ _ _ (by omega)]
    simp (disch := omega) only [pz_off_lt, pz_ite_zero]
    apply pz_ite_iff
    omega

theorem pzi_get (W B : BitVec 64) (x : BitVec 64) : ∀ (j k : Nat) (m : DataMem), 4 * (k + j) ≤ 2 ^ 64 →
    (pzi W B m k j)[x]? = if (4 * k ≤ (x - W).toNat ∧ (x - W).toNat < 4 * (k + j)) ∨
      (4 * k ≤ (x - B).toNat ∧ (x - B).toNat < 4 * (k + j)) then some 0 else m[x]?
  | 0, k, m, _ => by simp only [pzi]; rw [if_neg (by omega)]
  | j + 1, k, m, h => by
    rw [pzi, pzi_get W B x j (k + 1) _ (by omega), pz_store0_get _ _ _ _ (by omega),
      pz_store0_get _ _ _ _ (by omega)]
    simp (disch := omega) only [pz_off_lt, pz_ite_zero]
    apply pz_ite_iff
    omega

theorem mapped_pzb {a : BitVec 64} {k : Nat} (W B : BitVec 64) :
    ∀ (m : DataMem) (i j : Nat), (Mem.loadInt m a k).isSome → (Mem.loadInt (pzb W B m i j) a k).isSome
  | m, _, 0, h => h
  | m, i, j + 1, h => mapped_pzb W B _ (i + 1) j (pz_mapped_store (pz_mapped_store h _ _ _) _ _ _)

theorem mapped_pzi {a : BitVec 64} {k : Nat} (W B : BitVec 64) :
    ∀ (m : DataMem) (i j : Nat), (Mem.loadInt m a k).isSome → (Mem.loadInt (pzi W B m i j) a k).isSome
  | m, _, 0, h => h
  | m, i, j + 1, h => mapped_pzi W B _ (i + 1) j (pz_mapped_store (pz_mapped_store h _ _ _) _ _ _)

/-- `ib` of a function that is `0` below `n`, inside `4 n` bytes. -/
theorem ib_zero (f : Nat → Int) (n j : Nat) (hj : j < 4 * n) :
    ib (fun i => if i < n then 0 else f i) j = 0 := by
  simp only [ib, intByte, show j / 4 < n by omega, if_true]
  simp

/-- The image after the prelude: `workperm[0..n)` and `bucket[0..n)` read `0`. -/
theorem img_zeroWB {E : Ctx} (h : E.Ok) {st : St} {m m' : DataMem} (hm : E.Img st m)
    (hz : ∀ x, m'[x]? = if Inside E.wp (4 * E.P.n) x ∨ Inside E.bk (4 * E.P.n) x then some 0 else m[x]?) :
    E.Img (zeroWB E.P.n st) m' := by
  intro x
  rw [hz x, hm x]
  have ap := h.apart st
  simp only [Ctx.regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at ap
  have a12 : Apart (E.ws, 8 * E.P.m, wb st.workset) (E.bk, 4 * E.P.n, ib st.bucket) := ap.2.1
  simp only [Ctx.regions, view, zeroWB, Inside]
  by_cases h1 : (x - E.wp).toNat < 4 * E.P.n
  · simp only [h1, true_or, if_true]
    rw [ib_zero _ _ _ h1]
  · by_cases h2 : (x - E.bk).toNat < 4 * E.P.n
    · have h3 : ¬ (x - E.ws).toNat < 8 * E.P.m := fun h3 => a12 x h3 h2
      simp only [h1, h2, h3, or_true, if_true, if_false]
      rw [ib_zero _ _ _ h2]
    · simp only [h1, h2, or_false, if_false]

variable [Kraken.WellFormedLayout bc]

/-! ## The blocks -/

set_option maxRecDepth 20000 in
/-- Instructions 0-10: `rcx = n`, `rsi = workperm`, `rax = bucket`, `r11 = 0`, `xmm0 = 0`,
    `r10 = 16 (n / 4)`, `rdx = 0`; on to `.Lbzt`. -/
theorem blk_pre (s : MachineData) (A WP BK : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (h56 : Mem.loadInt s.dmem (A + 56#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int))
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (WP.toNat : Int))
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (BK.toNat : Int)) :
    At 0 s (Post 15
      { s.regs with
          rax := .ofBitVec BK, rcx := .ofBitVec (BitVec.ofNat 64 n), rdx := .ofBitVec 0,
          rsi := .ofBitVec WP, r10 := .ofBitVec (BitVec.ofNat 64 (16 * (n / 4))), r11 := .ofBitVec 0 }
      { s.zmms with zmm0 := 0#512 } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h56
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h24
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h40
    kstep 5
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1
      sym =>
        kstep 2
        tactic =>
          knorm [hA, ofInt_toNat, ofInt_toNat32, BitVec.xor_self, BitVec.setWidth_zero, signExtend_ofNat n hn,
            pz_and_shl4 n (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 15-17 (`.Lbzt`): `rdx <u r10`? -/
theorem blk_bzt (s : MachineData) (k h : Nat) (hk : k < 2 ^ 62) (hh : h < 2 ^ 62)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k) (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 h) :
    At 15 s (Post (if k < h then 11 else 18) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrdx, hr10]
      simp only [pz_cf64, pz_toNat k (by omega), pz_toNat h (by omega)]
      by_cases hc : k < h
      · simp only [hc, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [hc, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 11-14 (`.Lbz`): bytes `k .. k + 16` of `workperm` and of `bucket` zeroed, `rdx += 16`. -/
theorem blk_bz (s : MachineData) (WP BK : BitVec 64) (k : Nat) (hk : k + 16 < 2 ^ 62)
    (hrsi : s.regs.rsi.toBitVec = WP) (hrax : s.regs.rax.toBitVec = BK)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k) (hz : s.zmms.zmm0 = 0#512)
    (hm1 : (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 k) 16).isSome)
    (hm2 : (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 k) 16).isSome) :
    At 11 s (Post 15 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (k + 16)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (WP + BitVec.ofNat 64 k) 16 0)
        (BK + BitVec.ofNat 64 k) 16 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case mapped => tactic => knorm [hrax, hrdx, Nat.one_mul]; exact pz_mapped_store hm2 _ _ _
    kstep 1
    tactic =>
      knorm [hrsi, hrax, hrdx, hz, Nat.one_mul, pz_succ16]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 18-19: `rdx = rdx / 4` (the int the blocks reached); on to `.Lbz1t`. -/
theorem blk_bze (s : MachineData) (k : Nat) (hk : k < 2 ^ 62)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k) :
    At 18 s (Post 24 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (k / 4)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1
      sym =>
        kstep 1
        tactic =>
          knorm [hrdx, pz_shr2 k (by omega)]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 24-26 (`.Lbz1t`): `rdx <u rcx`? -/
theorem blk_bz1t (s : MachineData) (k h : Nat) (hk : k < 2 ^ 62) (hh : h < 2 ^ 62)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 h) :
    At 24 s (Post (if k < h then 20 else 27) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrdx, hrcx]
      simp only [pz_cf64, pz_toNat k (by omega), pz_toNat h (by omega)]
      by_cases hc : k < h
      · simp only [hc, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [hc, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 20-23 (`.Lbz1`): `workperm[k] = bucket[k] = 0`, `++k`. -/
theorem blk_bz1 (s : MachineData) (WP BK : BitVec 64) (k : Nat) (hk : k + 1 < 2 ^ 62)
    (hrsi : s.regs.rsi.toBitVec = WP) (hrax : s.regs.rax.toBitVec = BK)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k) (hr11 : s.regs.r11.toBitVec = 0)
    (hm1 : (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * k)) 4).isSome)
    (hm2 : (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 (4 * k)) 4).isSome) :
    At 20 s (Post 24 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (k + 1)) } s.zmms
      (Mem.storeInt (Mem.storeInt s.dmem (WP + BitVec.ofNat 64 (4 * k)) 4 0)
        (BK + BitVec.ofNat 64 (4 * k)) 4 0) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hrdx]; exact hm1
    kstep 1
    case mapped => tactic => knorm [hrax, hrdx]; exact pz_mapped_store hm2 _ _ _
    kstep 1
    tactic =>
      knorm [hrsi, hrax, hrdx, hr11, pz_succ1, pz_toNat k (by omega)]
      kfin

/-! ## The loops -/

omit [Kraken.WellFormedLayout bc] in
theorem pz_regs_rdx (r : Reg64s) (k : Nat) (h : r.rdx.toBitVec = BitVec.ofNat 64 k) :
    { r with rdx := .ofBitVec (BitVec.ofNat 64 k) } = r := by
  cases r; simp only at h ⊢; rw [← h]

/-- The block loop `.Lbz`/`.Lbzt` from `rdx = 16 k` to `r10 = 16 h`, `h = k + j`. -/
theorem loop_bz (WP BK : BitVec 64) (h : Nat) (hh : 16 * h + 16 < 2 ^ 62) :
    ∀ (j k : Nat) (s : MachineData), k + j = h →
    s.regs.rsi.toBitVec = WP → s.regs.rax.toBitVec = BK → s.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * k) →
    s.regs.r10.toBitVec = BitVec.ofNat 64 (16 * h) → s.zmms.zmm0 = 0#512 →
    (∀ i, k ≤ i → i < h → (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (16 * i)) 16).isSome ∧
      (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 (16 * i)) 16).isSome) →
    At 15 s (Post 18 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (16 * h)) } s.zmms (pzb WP BK s.dmem k j) s.df)
  | 0, k, s, hkj, hrsi, hrax, hrdx, hr10, hz0, hm => by
    have e : k = h := by omega
    subst e
    have := blk_bzt s (16 * k) (16 * k) (by omega) (by omega) hrdx hr10
    simp only [Nat.lt_irrefl, ↓reduceIte] at this
    rw [pz_regs_rdx _ _ hrdx]
    exact this
  | j + 1, k, s, hkj, hrsi, hrax, hrdx, hr10, hz0, hm => by
    have h1 := blk_bzt s (16 * k) (16 * h) (by omega) (by omega) hrdx hr10
    rw [if_pos (by omega)] at h1
    refine At.seq h1 fun d hr hz hmem hdf => ?_
    have h2 := blk_bz d WP BK (16 * k) (by omega) (by rw [hr]; exact hrsi) (by rw [hr]; exact hrax)
      (by rw [hr]; exact hrdx) (by rw [hz]; exact hz0) (by rw [hmem]; exact (hm k (Nat.le_refl _) (by omega)).1)
      (by rw [hmem]; exact (hm k (Nat.le_refl _) (by omega)).2)
    rw [show 16 * k + 16 = 16 * (k + 1) by omega] at h2
    refine At.seq h2 fun e er ez emem edf => ?_
    have h3 := loop_bz WP BK h hh j (k + 1) e (by omega) (by rw [er, hr]; exact hrsi)
      (by rw [er, hr]; exact hrax) (by rw [er]) (by rw [er, hr]; exact hr10) (by rw [ez, hz]; exact hz0)
      (fun i hi1 hi2 => by
        rw [emem, hmem]
        exact ⟨pz_mapped_store (pz_mapped_store (hm i (by omega) hi2).1 _ _ _) _ _ _,
          pz_mapped_store (pz_mapped_store (hm i (by omega) hi2).2 _ _ _) _ _ _⟩)
    rw [emem, hmem, er, hr, ez, hz, edf, hdf] at h3
    simpa [pzb] using h3

/-- The int loop `.Lbz1`/`.Lbz1t` from `rdx = k` to `rcx = h = k + j`. -/
theorem loop_bz1 (WP BK : BitVec 64) (h : Nat) (hh : h + 1 < 2 ^ 62) :
    ∀ (j k : Nat) (s : MachineData), k + j = h →
    s.regs.rsi.toBitVec = WP → s.regs.rax.toBitVec = BK → s.regs.rdx.toBitVec = BitVec.ofNat 64 k →
    s.regs.rcx.toBitVec = BitVec.ofNat 64 h → s.regs.r11.toBitVec = 0 →
    (∀ i, k ≤ i → i < h → (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * i)) 4).isSome ∧
      (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 (4 * i)) 4).isSome) →
    At 24 s (Post 27 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 h) } s.zmms (pzi WP BK s.dmem k j) s.df)
  | 0, k, s, hkj, hrsi, hrax, hrdx, hrcx, hr11, hm => by
    have e : k = h := by omega
    subst e
    have := blk_bz1t s k k (by omega) (by omega) hrdx hrcx
    simp only [Nat.lt_irrefl, ↓reduceIte] at this
    rw [pz_regs_rdx _ _ hrdx]
    exact this
  | j + 1, k, s, hkj, hrsi, hrax, hrdx, hrcx, hr11, hm => by
    have h1 := blk_bz1t s k h (by omega) (by omega) hrdx hrcx
    rw [if_pos (by omega)] at h1
    refine At.seq h1 fun d hr hz hmem hdf => ?_
    have h2 := blk_bz1 d WP BK k (by omega) (by rw [hr]; exact hrsi) (by rw [hr]; exact hrax)
      (by rw [hr]; exact hrdx) (by rw [hr]; exact hr11) (by rw [hmem]; exact (hm k (Nat.le_refl _) (by omega)).1)
      (by rw [hmem]; exact (hm k (Nat.le_refl _) (by omega)).2)
    refine At.seq h2 fun e er ez emem edf => ?_
    have h3 := loop_bz1 WP BK h hh j (k + 1) e (by omega) (by rw [er, hr]; exact hrsi)
      (by rw [er, hr]; exact hrax) (by rw [er]) (by rw [er, hr]; exact hrcx) (by rw [er, hr]; exact hr11)
      (fun i hi1 hi2 => by
        rw [emem, hmem]
        exact ⟨pz_mapped_store (pz_mapped_store (hm i (by omega) hi2).1 _ _ _) _ _ _,
          pz_mapped_store (pz_mapped_store (hm i (by omega) hi2).2 _ _ _) _ _ _⟩)
    rw [emem, hmem, er, hr, ez, hz, edf, hdf] at h3
    simpa [pzi] using h3

/-! ## The prelude -/

omit [Kraken.WellFormedLayout bc] in
theorem pz_mapped_region {E : Ctx} (h : E.Ok) {st : St} {m : DataMem} (hm : E.Img st m) (k : Nat) (hk : k < 3)
    (o w : Nat) (how : o + w ≤ (E.regions st)[k]!.2.1) :
    (Mem.loadInt m ((E.regions st)[k]!.1 + BitVec.ofNat 64 o) w).isSome := by
  have hk' : k < (E.regions st).length := by simp [Ctx.regions]; omega
  rw [getElem!_pos _ k hk'] at how ⊢
  rw [load_region hm (h.apart st) hk' how (h.regions_len k hk')]
  rfl

/-- The prelude, instructions 0-26: from the entry with `E.Img st`, instruction 27 (the old
    entry) with `workperm[0..n)` and `bucket[0..n)` zeroed. -/
theorem prelude_spec {E : Ctx} (h : E.Ok) {st : St} (s : MachineData) {Q : MachineState → Prop}
    (hA : s.regs.rdi.toBitVec = E.A) (himg : E.Img st s.dmem)
    (cont : ∀ d : MachineData,
      d.regs = { s.regs with
          rax := .ofBitVec E.bk, rcx := .ofBitVec (BitVec.ofNat 64 E.P.n),
          rdx := .ofBitVec (BitVec.ofNat 64 E.P.n), rsi := .ofBitVec E.wp,
          r10 := .ofBitVec (BitVec.ofNat 64 (16 * (E.P.n / 4))), r11 := .ofBitVec 0 } →
      d.zmms = { s.zmms with zmm0 := 0#512 } → d.df = s.df → E.Img (zeroWB E.P.n st) d.dmem → At 27 d Q) :
    At 0 s Q := by
  have hn := h.n_lt
  have h56 : Mem.loadInt s.dmem (E.A + 56#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    rw [h.load_struct himg 56 4 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h.f_n
  have h24 : Mem.loadInt s.dmem (E.A + 24#64) 8 = some (E.wp.toNat : Int) := by
    rw [h.load_struct himg 24 8 (by omega)]; exact h.p_wp
  have h40 : Mem.loadInt s.dmem (E.A + 40#64) 8 = some (E.bk.toNat : Int) := by
    rw [h.load_struct himg 40 8 (by omega)]; exact h.p_bk
  refine At.seq (blk_pre s E.A E.wp E.bk E.P.n hn hA h56 h24 h40) fun d1 hr1 hz1 hm1 hdf1 => ?_
  rw [← hm1] at himg
  have hb1 := loop_bz E.wp E.bk (E.P.n / 4) (by omega) (E.P.n / 4) 0 d1 (by omega)
    (by rw [hr1]; try rfl) (by rw [hr1]; try rfl) (by rw [hr1]; try rfl) (by rw [hr1]; try rfl) (by rw [hz1]; try rfl)
    (fun i _ hi => ⟨pz_mapped_region h himg 0 (by omega) (16 * i) 16 (by simp [Ctx.regions]; omega),
      pz_mapped_region h himg 2 (by omega) (16 * i) 16 (by simp [Ctx.regions]; omega)⟩)
  refine At.seq hb1 fun d2 hr2 hz2 hm2 hdf2 => ?_
  refine At.seq (blk_bze d2 (16 * (E.P.n / 4)) (by omega) (by rw [hr2]; try rfl)) fun d3 hr3 hz3 hm3 hdf3 => ?_
  rw [show 16 * (E.P.n / 4) / 4 = 4 * (E.P.n / 4) by omega] at hr3
  have hb2 := loop_bz1 E.wp E.bk E.P.n (by omega) (E.P.n - 4 * (E.P.n / 4)) (4 * (E.P.n / 4)) d3
    (by omega) (by rw [hr3, hr2, hr1]; try rfl) (by rw [hr3, hr2, hr1]; try rfl) (by rw [hr3]; try rfl)
    (by rw [hr3, hr2, hr1]; try rfl) (by rw [hr3, hr2, hr1]; try rfl)
    (fun i _ hi => by
      rw [hm3, hm2]
      exact ⟨mapped_pzb _ _ _ _ _ (pz_mapped_region h himg 0 (by omega) (4 * i) 4 (by simp [Ctx.regions]; omega)),
        mapped_pzb _ _ _ _ _ (pz_mapped_region h himg 2 (by omega) (4 * i) 4 (by simp [Ctx.regions]; omega))⟩)
  refine At.seq hb2 fun d4 hr4 hz4 hm4 hdf4 => ?_
  refine cont d4 (by rw [hr4, hr3, hr2, hr1]) (by rw [hz4, hz3, hz2, hz1])
    (by rw [hdf4, hdf3, hdf2, hdf1]) (img_zeroWB h himg fun x => ?_)
  have hn4 := h.n_lt
  rw [hm4, hm3, hm2, pzi_get _ _ _ _ _ _ (by omega), pzb_get _ _ _ _ _ _ (by omega)]
  simp only [pz_ite_zero]
  apply pz_ite_iff
  simp only [Inside]
  omega

end Prelude

theorem toNat_ofNat32_lt (v : Nat) (h : v < 2 ^ 32) : ((BitVec.ofNat 32 v).toNat : Int) = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem signExtend_ofInt32 (w : Int) (h1 : -2 ^ 31 ≤ w) (h2 : w < 2 ^ 31) :
    (BitVec.ofInt 32 w).signExtend 64 = BitVec.ofInt 64 w := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), toInt_ofInt32' _ h1 h2, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le] <;> omega

variable [Kraken.WellFormedLayout bc]

/-- Instructions 463-469 from any state with the parked registers, the entry `rsp` and DF,
    the result in `rax` and the final contents. -/
theorem finish {E : Ctx} (h : E.Ok) (ra : _root_.Int64)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (r : Int) (st' : St) (d : MachineData)
    (z0 : d.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec) (z1 : d.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec)
    (z2 : d.zmms.zmm2 = vx E.s0.regs.r12.toBitVec) (z3 : d.zmms.zmm3 = vx E.s0.regs.r13.toBitVec)
    (z4 : d.zmms.zmm4 = vx E.s0.regs.r14.toBitVec) (z5 : d.zmms.zmm5 = vx E.s0.regs.r15.toBitVec)
    (hsp : d.regs.rsp = E.s0.regs.rsp) (hdf : d.df = E.s0.df)
    (hrax : d.regs.rax.toBitVec = BitVec.ofInt 64 r) (himg : E.Img st' d.dmem) :
    At 462 d (Final E ra r st') := by
  unfold At
  refine eventually_weaken _ _ _ _ ?_ (blk_ret d _ _ _ _ _ _ ra z0 z1 z2 z3 z4 z5
    (by rw [hsp, h.load_ret himg]; exact hret))
  rintro u ⟨hpc, hr, hm, hdf'⟩
  refine ⟨hpc, by rw [hr]; exact hrax, by rw [hr, hsp], ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr],
    by rw [hr], by rw [hr]⟩, by rw [hdf', hdf], by rw [hm]; exact himg⟩

/-- The routine's model-level contract. -/
theorem ctx_spec : CtxSpec := by
  intro E st0 st' r ra h hA hret himg0 hrun
  -- the prelude: `workperm[0..n)` and `bucket[0..n)` zeroed
  refine prelude_spec h E.s0 hA himg0 ?_
  intro dP hrP hzP hdfP himg
  generalize zeroWB E.P.n st0 = st at hrun himg
  unfold run at hrun
  split at hrun
  case isFalse => simp at hrun
  rename_i hD
  have hn := h.n_lt
  have hm := h.m_lt'
  split at hrun
  · cases hrun
  rename_i nnt s1 hs
  obtain ⟨hnnt, hst1, -, hbk1⟩ := starts_spec hD _ _ _ _ _ _ hs (by omega) (by omega) (fun t ht => by omega)
  have h16 : Mem.loadInt E.s0.dmem (E.A + 16#64) 8 = some (E.ptn.toNat : Int) := h.p_ptn
  have h24 : Mem.loadInt E.s0.dmem (E.A + 24#64) 8 = some (E.wp.toNat : Int) := h.p_wp
  have h48 : Mem.loadInt E.s0.dmem (E.A + 48#64) 4 = some ((BitVec.ofInt 32 E.P.level).toNat : Int) := by
    rw [toNat_ofInt32']; exact h.f_level
  have h56 : Mem.loadInt E.s0.dmem (E.A + 56#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    rw [toNat_ofNat32_lt _ (by omega)]; exact h.f_n
  rw [← h.load_struct himg 16 8 (by omega)] at h16
  rw [← h.load_struct himg 24 8 (by omega)] at h24
  rw [← h.load_struct himg 48 4 (by omega)] at h48
  rw [← h.load_struct himg 56 4 (by omega)] at h56
  refine At.seq (blk_entry dP E.A E.ptn E.wp (BitVec.ofInt 32 E.P.level) E.P.n hn h.n_pos
    (by rw [hrP]; exact hA) h16 h24 h48 h56) ?_
  intro d0 hr0 hz0 hm0 hdf0
  rw [hrP] at hr0
  rw [hrP, hzP] at hz0
  rw [hdfP] at hdf0
  rw [← hm0] at himg
  -- the zmms from here on
  have z0 : d0.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec := by rw [hz0]; try rfl
  have z1 : d0.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec := by rw [hz0]; try rfl
  have z2 : d0.zmms.zmm2 = vx E.s0.regs.r12.toBitVec := by rw [hz0]; try rfl
  have z3 : d0.zmms.zmm3 = vx E.s0.regs.r13.toBitVec := by rw [hz0]; try rfl
  have z4 : d0.zmms.zmm4 = vx E.s0.regs.r14.toBitVec := by rw [hz0]; try rfl
  have z5 : d0.zmms.zmm5 = vx E.s0.regs.r15.toBitVec := by rw [hz0]; try rfl
  have z6 : d0.zmms.zmm6 = vx E.A := by rw [hz0]; try rfl
  refine loop_scan h hD d0.regs d0.zmms d0.df _ (by rw [hr0]; try rfl) (by rw [hr0]; try rfl) (by rw [hr0]; try rfl) (by rw [hr0]; try rfl)
    (nnt, s1) ?_ st d0 hs (by rw [hr0]; try rfl) rfl rfl himg
  intro d1 a hd1 hz1 hdf1 himg1
  dsimp only at hd1 himg1
  refine At.seq (blk_scanned d1 nnt (by omega) (by rw [hd1]; try rfl)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  rw [← hm2] at himg1
  have hsp2 : d2.regs.rsp = E.s0.regs.rsp := by rw [hr2, hd1, hr0]; try rfl
  have hdi2 : d2.regs.rdi.toBitVec = E.A := by rw [hr2, hd1, hr0]; exact hA
  have hdf2' : d2.df = E.s0.df := by rw [hdf2, hdf1, hdf0]; try rfl
  have hz2' : d2.zmms = d0.zmms := by rw [hz2, hz1]; try rfl
  by_cases h0 : nnt = 0
  · -- no nonsingleton cell: return `n`
    rw [if_pos h0]
    rw [if_pos h0] at hrun
    cases hrun
    refine At.seq (blk_retn d2) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [← hz2'] at z0 z1 z2 z3 z4 z5
    rw [← hz3] at z0 z1 z2 z3 z4 z5
    exact finish h ra hret _ _ d3 z0 z1 z2 z3 z4 z5 (by rw [hr3]; exact hsp2) (by rw [hdf3]; exact hdf2')
      (by rw [hr3, hr2, hd1, hr0]; exact (BitVec.ofInt_natCast ..).symm) (by rw [hm3]; exact himg1)
  rw [if_neg h0]
  rw [if_neg h0] at hrun
  generalize hrows : rows E.P nnt (nnt - 1) 1 (cache E.P nnt nnt 0 (zeroDown nnt s1)) = o at hrun
  rcases o with _ | s2
  · cases hrun
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hr_, hs_⟩ := hrun
  subst hr_; subst hs_
  -- the clear
  have h40 : Mem.loadInt d2.dmem (E.A + 40#64) 8 = some (E.bk.toNat : Int) := by
    rw [h.load_struct himg1 40 8 (by omega)]; exact h.p_bk
  refine At.seq (blk_cells d2 E.A E.bk hdi2 h40) ?_
  intro d3 hr3 hz3 hm3 hdf3
  rw [← hm3] at himg1
  have e0 : { s1 with bucket := fun j => if j < 0 then (0 : Int) else s1.bucket j } = s1 := by
    cases s1; simp
  refine loop_zero h d3.regs d3.zmms d3.df _ s1 nnt (by omega) (by rw [hr3]; try rfl) (by rw [hr3, hr2, hd1]; try rfl) ?_
    (nnt - 1) 0 d3 (by omega) (by rw [hr3]; try rfl) rfl rfl (by rw [e0]; exact himg1)
  intro d4 hd4 hz4 hdf4 himg4
  rw [← zeroDown_eq] at himg4
  -- the label cache
  have h8 : Mem.loadInt d4.dmem (E.A + 8#64) 8 = some (E.lab.toNat : Int) := by
    rw [h.load_struct himg4 8 8 (by omega)]; exact h.p_lab
  refine At.seq (blk_lab d4 E.A E.lab E.wp nnt (by rw [hd4, hr3, hr2, hd1, hr0]; exact hA) h8
    (by rw [hd4, hr3, hr2, hd1, hr0]; try rfl) (by rw [hd4, hr3, hr2, hd1]; try rfl)) ?_
  intro d5 hr5 hz5 hm5 hdf5
  rw [← hm5] at himg4
  have hz0s : (zeroDown nnt s1).workperm = s1.workperm := by rw [zeroDown_eq]; try rfl
  obtain ⟨cs1, cs2, -, cs4⟩ := cache_spec hD nnt nnt 0 (zeroDown nnt s1) (by omega) (by rw [hz0s]; exact hst1)
    (fun t ht => by omega)
  refine loop_cache h hD d5.regs d5.zmms d5.df _ nnt hnnt (by rw [hr5, hd4, hr3, hr2, hd1, hr0]; try rfl)
    (by rw [hr5]; try rfl) (by rw [hr5]; try rfl) (by rw [hr5, hd4, hr3, hr2, hd1]; try rfl) (cache E.P nnt nnt 0 (zeroDown nnt s1)) ?_
    (nnt - 1) 0 (zeroDown nnt s1) d5 d5.regs.rcx (by omega) (by rw [hz0s]; exact hst1)
    (by rw [show nnt - 1 + 1 = nnt by omega]; try rfl) (by rw [hr5]; try rfl) rfl rfl himg4
  intro d6 c hd6 hz6 hdf6 himg6
  -- the `v2` loop
  have h52 : Mem.loadInt d6.dmem (E.A + 52#64) 4 = some ((BitVec.ofNat 32 E.P.m).toNat : Int) := by
    rw [h.load_struct himg6 52 4 (by omega), toNat_ofNat32_lt _ (by omega)]; exact h.f_m
  have hg0 : Mem.loadInt d6.dmem E.A 8 = some (E.g.toNat : Int) := by
    rw [h.load_struct0 himg6]; have := h.p_g; exact this
  have hdi6 : d6.regs.rdi.toBitVec = E.A := by rw [hd6, hr5, hd4, hr3, hr2, hd1, hr0]; exact hA
  refine At.seq (blk_v2init d6 E.A E.g E.P.m (by omega) hdi6 h52 hg0) ?_
  intro d7 hr7 hz7 hm7 hdf7
  rw [← hm7] at himg6
  have hzz : d7.zmms =
      { d0.zmms with zmm8 := vx 18446744073709551615#64, zmm9 := vx 18446744073709551615#64 } := by
    rw [hz7, hz6, hz5, hz4, hz3, hz2']
  have hR : Row E nnt 1 d7 := by
    constructor
    · rw [hr7]; exact hdi6
    · rw [hr7]; try rfl
    · rw [hr7, hd6, hr5, hd4, hr3, hr2, hd1]; try rfl
    · rw [hr7]
      rw [hd6, hr5]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    · rw [hr7]; try rfl
    · rw [hr7]; try rfl
    · rw [hr7]
      rw [hd6, hr5, hd4, hr3]
    · rw [hr7, hd6, hr5, hd4, hr3, hr2, hd1, hr0]; try rfl
    · rw [hzz]; exact z0
    · rw [hzz]; exact z1
    · rw [hzz]; exact z2
    · rw [hzz]; exact z3
    · rw [hzz]; exact z4
    · rw [hzz]; exact z5
    · rw [hzz]; exact z6
    · rw [hdf7, hdf6, hdf5, hdf4, hdf3]; exact hdf2'
  have hbnd : Bnd nnt 1 (cache E.P nnt nnt 0 (zeroDown nnt s1)).bucket := by
    rw [cs4, zeroDown_eq]; exact bnd_init _ _
  obtain ⟨rw2, rb2⟩ := rows_spec _ _ _ _ _ _ hrows (by omega) hbnd
  refine loop_v2 h hD (win_path E) nnt hnnt s2 _ ?_ (nnt - 1) 1 _ d7 (by omega) (Nat.le_refl _) cs1 cs2 hbnd hrows hR
    himg6
  intro d8 hR8 himg8
  -- the argmax
  have hb0 := h.load_bk himg8 0 (by omega)
  rw [Nat.mul_zero, BitVec.add_zero] at hb0
  refine At.seq (blk_best d8 E.A E.bk _ hR8.rdi (by rw [h.load_struct himg8 40 8 (by omega)]; exact h.p_bk) hb0) ?_
  intro d9 hr9 hz9 hm9 hdf9
  rw [← hm9] at himg8
  have hb2 : ∀ i < nnt, 0 ≤ s2.bucket i ∧ s2.bucket i < 2 ^ 31 := fun i hi => by
    have := rb2 i hi; omega
  obtain ⟨b0, b1⟩ := hb2 0 (by omega)
  refine loop_max h d9.regs d9.zmms d9.df _ s2 nnt (by omega) (by rw [hr9]; try rfl) (by rw [hr9]; exact hR8.r9) hb2 ?_
    (nnt - 1) 1 0 (s2.bucket 0) d9.regs.rsi d9 (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega) rfl
    (by rw [hr9]; try rfl) rfl rfl himg8
  intro d10 r10 hd10 hc10 hdi10 hsp10 hz10 hdf10 himg10
  -- the result
  have hv := argmax_lt s2.bucket (nnt - 1) 1 0 (s2.bucket 0) (by omega)
  generalize argmax s2.bucket (nnt - 1) 1 0 (s2.bucket 0) = v at hv hc10 ⊢
  have hw := h.load_wp himg10 v (by omega)
  refine At.seq (blk_found d10 E.A E.wp _ v (by rw [hd10, hdi10, hr9]; exact hR8.rdi) (by rw [hd10]; exact hc10)
    (by rw [h.load_struct himg10 24 8 (by omega)]; exact h.p_wp) hw) ?_
  intro d11 hr11 hz11 hm11 hdf11
  obtain ⟨w0, w1, -⟩ := cs1 v (by omega)
  rw [← rw2] at w0 w1
  exact finish h ra hret _ _ d11 (by rw [hz11, hz10, hz9]; exact hR8.z0) (by rw [hz11, hz10, hz9]; exact hR8.z1)
    (by rw [hz11, hz10, hz9]; exact hR8.z2) (by rw [hz11, hz10, hz9]; exact hR8.z3)
    (by rw [hz11, hz10, hz9]; exact hR8.z4) (by rw [hz11, hz10, hz9]; exact hR8.z5)
    (by rw [hr11, hd10, hsp10, hr9]; exact hR8.rsp) (by rw [hdf11, hdf10, hdf9]; exact hR8.df)
    (by rw [hr11]; exact signExtend_ofInt32 _ (by omega) (by omega)) (by rw [hm11]; exact himg10)

/-- `bestcell_core.S`, linked anywhere, implements `BestcellCore.onBytes`. -/
theorem bc_native : BcNative bc.toExecutable :=
  bc_native_of_ctx ctx_spec

end NautyVerified.Hybrid.BcAsm
