import Track4.Sp.Fn.RefineSg.Bottom

/-!
# `refine_sg`'s splitter choice: pure facts (`SegPick`)

* `RefineSt.position` by the first-ten scan (`pk_position_found`, `pk_position_none`; the
  Clight `Refine/Select.lean` lemmas, copied: that file imports CompCert).
* the queue after `ACTIVE[pos] = ACTIVE[--nactive]` (`pk_dropAt_get`), `DELELEMENT` on the
  `active` words (`pk_setRep_erase`), `StI` of `preSplit` (`pk_sti`).
* 32-bit compare flags, sign extension, `MASH` in the machine's form.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Spec (SetRep bitAt SetwordsMem getMsbD_bitAt)

/-! ## The first-ten scan -/

theorem pk_scan_found (c : Nat → Bool) : ∀ (len k i p : Nat), k ≤ i → i < k + len → c i = true →
    (∀ j, k ≤ j → j < i → c j = false) →
    (forIn (m := Id) (List.range' k len) p fun j r =>
      if c j = true then pure (ForInStep.done j) else pure (ForInStep.yield r)) = i
  | 0, _, _, _, _, h, _, _ => absurd h (by omega)
  | len + 1, k, i, p, hk, hi, hc, hb => by
    rw [List.range'_succ, List.forIn_cons]
    by_cases hki : k = i
    · subst hki; simp only [hc, ite_true]; rfl
    · have hck := hb k (Nat.le_refl _) (by omega)
      simp only [hck, Bool.false_eq_true, ite_false]
      exact pk_scan_found c len (k + 1) i p (by omega) (by omega) hc fun j h1 h2 => hb j (by omega) h2

theorem pk_scan_none (c : Nat → Bool) : ∀ (len k p : Nat), (∀ j, k ≤ j → j < k + len → c j = false) →
    (forIn (m := Id) (List.range' k len) p fun j r =>
      if c j = true then pure (ForInStep.done j) else pure (ForInStep.yield r)) = p
  | 0, _, _, _ => rfl
  | len + 1, k, p, hb => by
    rw [List.range'_succ, List.forIn_cons]
    simp only [hb k (Nat.le_refl _) (by omega), Bool.false_eq_true, ite_false]
    exact pk_scan_none c len (k + 1) p fun j h1 h2 => hb j (by omega) (by omega)

theorem pk_position_eq {n : Nat} (level : Nat) (s : RefineSt n) :
    RefineSt.position level s =
      forIn (m := Id) (List.range' 0 (min s.queue.size 10)) (s.queue.size - 1) fun j r =>
        if decide (s.ptn[s.queue[j]!]! ≤ level) = true then pure (ForInStep.done j)
        else pure (ForInStep.yield r) := by
  unfold RefineSt.position
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  refine congrArg (forIn (m := Id) (List.range' 0 (min s.queue.size 10)) (s.queue.size - 1))
    (funext fun j => funext fun r => ?_)
  by_cases h : s.ptn[s.queue[j]!]! ≤ level <;> simp [h]

/-- The scan finds the first singleton at `i`. -/
theorem pk_position_found {n : Nat} (level : Nat) (s : RefineSt n) {i : Nat}
    (hi : i < min s.queue.size 10)
    (hc : s.ptn[s.queue[i]!]! ≤ level) (hb : ∀ j < i, ¬ s.ptn[s.queue[j]!]! ≤ level) :
    RefineSt.position level s = i := by
  rw [pk_position_eq]
  exact pk_scan_found _ _ 0 i _ (Nat.zero_le _) (by omega) (by simpa using hc)
    fun j _ hj => by simpa using hb j hj

/-- The scan finds no singleton among the first `min size 10` entries. -/
theorem pk_position_none {n : Nat} (level : Nat) (s : RefineSt n)
    (hb : ∀ j < min s.queue.size 10, ¬ s.ptn[s.queue[j]!]! ≤ level) :
    RefineSt.position level s = s.queue.size - 1 := by
  rw [pk_position_eq]
  exact pk_scan_none _ _ 0 _ fun j _ hj => by simpa using hb j (by omega)

/-! ## The state after the choice -/

theorem pk_dropAt_get {q : Array Nat} {pos i : Nat} (hp : pos < q.size) (hi : i < q.size - 1) :
    ((q.set! pos q[q.size - 1]!).pop)[i]! = if i = pos then q[q.size - 1]! else q[i]! := by
  have hs : ((q.set! pos q[q.size - 1]!).pop).size = q.size - 1 := by simp
  rw [getElem!_pos _ i (by omega)]
  simp only [Array.getElem_pop]
  have hs' : i < (q.set! pos q[q.size - 1]!).size := by simp; omega
  rw [show (q.set! pos q[q.size - 1]!)[i]'hs' = (q.set! pos q[q.size - 1]!)[i]! from
    (getElem!_pos _ i hs').symm]
  by_cases h : i = pos
  · subst h; rw [Array.getElem!_set!_self _ _ _ hp, ite_eq_left rfl]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h), ite_eq_right h]

theorem pk_dropAt_size (q : Array Nat) (pos : Nat) :
    ((q.set! pos q[q.size - 1]!).pop).size = q.size - 1 := by simp

theorem pk_setRep_erase {n M : Nat} {ws : Nat → BitVec 64} {s : VSet n} (h : SetRep ws M s)
    {v : Nat} (x : BitVec 64) (hx : x = ~~~bitAt (v % 64) &&& ws (v / 64)) :
    SetRep (fun w => if w = v / 64 then x else ws w) M (s.erase v) := by
  subst hx
  refine ⟨h.1, fun u hu => ?_⟩
  rw [VSet.mem_erase, ← h.2 u hu]
  simp only [SetwordsMem]
  by_cases hw : u / 64 = v / 64
  · rw [if_pos hw, BitVec.getMsbD_and, BitVec.getMsbD_not,
      getMsbD_bitAt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), hw]
    by_cases huv : u = v
    · subst huv; simp
    · have : u % 64 ≠ v % 64 := fun h' => huv (by omega)
      simp [this, Ne.symm huv, Nat.mod_lt u (by decide : 64 > 0)]
  · rw [if_neg hw]
    have : u ≠ v := fun h' => hw (by rw [h'])
    simp [Ne.symm this]

theorem pk_mash_lt (l i : Nat) : mash l i < 32768 := by
  unfold mash
  have := Nat.and_le_right (n := (l ^^^ 27421) + i) (m := 32767)
  omega

theorem pk_preSplit_lc {n : Nat} (pos : Nat) (st : RefineSt n) :
    (preSplit pos st).longcode = mash st.longcode st.queue[pos]! := rfl

theorem pk_preSplit_queue {n : Nat} (pos : Nat) (st : RefineSt n) :
    (preSplit pos st).queue = (st.queue.set! pos st.queue[st.queue.size - 1]!).pop := rfl

theorem pk_preSplit_active {n : Nat} (pos : Nat) (st : RefineSt n) :
    (preSplit pos st).active = st.active.erase st.queue[pos]! := rfl

/-- `StI` after the choice. -/
theorem pk_sti {P : RP} {st : RefineSt P.n} (h : StI P st) {pos : Nat}
    (hp : pos < st.queue.size) : StI P (preSplit pos st) where
  valid := (h.valid.remove hp).hash _
  budget := h.budget
  code := by rw [pk_preSplit_lc]; have := pk_mash_lt st.longcode st.queue[pos]!; omega
  qle := by rw [pk_preSplit_queue, pk_dropAt_size]; have := h.qle; omega

theorem pk_queue_lt {P : RP} {st : RefineSt P.n} (h : StI P st) {i : Nat}
    (hi : i < st.queue.size) : st.queue[i]! < P.n :=
  (h.valid.queue_cell hi).1

/-! ## Machine arithmetic -/

theorem pk_sext {x : Nat} (hx : x < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 hx, toInt_ofNat64 (by omega)]

/-- The flags of `cmp` of two 32-bit values below `2^31` (`L - P`). -/
theorem pk_sub_flags (L P : Nat) (hL : L < 2^31) (hP : P < 2^31) :
    (BitVec.ofNat 32 L - BitVec.ofNat 32 P).msb = decide (L < P) ∧
    ((BitVec.ofNat 32 L - BitVec.ofNat 32 P).toInt !=
      (BitVec.ofNat 32 L).toInt - (BitVec.ofNat 32 P).toInt) = false ∧
    ((BitVec.ofNat 32 L - BitVec.ofNat 32 P) == BitVec.zero 32) = decide (L = P) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    by_cases h : L < P
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  · rw [bne_eq_false_iff_eq]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat]
    split <;> split <;> split <;> omega
  · by_cases h : L = P
    · subst h; simp
    · have : BitVec.ofNat 32 L - BitVec.ofNat 32 P ≠ 0#32 := by
        intro h0; apply h
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
        omega
      simp [h, BitVec.zero, this]

theorem pk_lo32 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem pk_ofInt32_nat (k : Nat) : BitVec.ofInt 32 (k : Int) = BitVec.ofNat 32 k :=
  BitVec.ofInt_natCast _ _

theorem pk_ca (k : Nat) (p : BitVec 64) (j : Nat) :
    cellAddr k p j = p + BitVec.ofNat 64 j * BitVec.ofInt 64 ((k : Nat) : Int) := by
  rw [BitVec.ofInt_natCast, cellAddr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod, Nat.mul_comm k j, Nat.add_mod_mod]

theorem pk_lea4 {j : Nat} (hj : j < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = BitVec.ofNat 64 (4 * j) := by
  rw [toInt_ofNat64 (by omega)]
  have e : ((j : Int) * ((4 : Nat) : Int)) = ((4 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast]
  simp only [BitVec.setWidth_eq, show BitVec.ofInt 64 0 = 0#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]

/-- Name the current state (to state facts about it and continue from a variable). -/
theorem pk_ckpt {exe : Kraken.Executable Instr ConstExpr} {Q : MachineState → Prop}
    {d : MachineData} {pc : Int64} (h : ∀ s', s' = d → Eventually (step1 exe) Q ⟨s', pc⟩) :
    Eventually (step1 exe) Q ⟨d, pc⟩ := h d rfl

theorem pk_sar6 {x : Nat} (hx : x < 2147483648) :
    (BitVec.ofNat 32 x).sshiftRight 6 = BitVec.ofNat 32 (x / 64) := by
  rw [BitVec.sshiftRight_eq_of_msb_false (by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem pk_word (w : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 w.toInt)) = w := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

theorem pk_sw32 (x : BitVec 32) : BitVec.ofNat 32 (BitVec.setWidth 64 x).toNat = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem pk_idx8 {a : BitVec 64} {q : Nat} (hq : q < 2 ^ 40) :
    a + BitVec.ofInt 64 ((BitVec.ofNat 64 q).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 a q := by
  rw [toInt_ofNat64 (by omega)]
  have e : ((q : Int) * ((8 : Nat) : Int)) = ((8 * q : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl,
    BitVec.add_zero]

theorem pk_zx16 {v : Int} (h0 : 0 ≤ v) (h1 : v < 65536) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 16 v)) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem pk_nc_lt {P : RP} {st : RefineSt P.n} (h : StI P st) : st.numcells ≤ 2 * P.n := by
  have := h.budget
  have := Hex.GraphIso.Nauty.bcount_le st.ptn P.level P.n
  omega

/-- `MASH(lc, v)` as `refine_sg` computes it: `((lc ^ 0x6b1d) + v) & 0x7fff` with a 32-bit
`and`. -/
theorem pk_mash_bv (lc v : Nat) (hlc : lc < 2^31) (hv : v < 2^31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((BitVec.ofNat 64 lc ^^^ 27421#64) + BitVec.ofNat 64 v)
      &&& 32767#32) = BitVec.ofNat 64 (mash lc v) := by
  have hxl : lc ^^^ 27421 < 2^31 := Nat.xor_lt_two_pow (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_xor, mash, Nat.reduceMod, Nat.reducePow]
  simp only [show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (a := lc) (by omega), Nat.mod_eq_of_lt (a := v) (by omega)]
  generalize lc ^^^ 27421 = X at *
  omega

/-! ## Body: the stack arguments, the frame, `Rep` after the choice -/

theorem pk_stack_eq (P : RP) (V : BV) : (items P V)[18]'(by simp [items]) =
    StackArgs P.r P.pact P.pcode P.M P.n := rfl

/-- `n` (`rsp + 0xd8` in the body): its low 4 bytes. -/
theorem pk_n_load {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 (P.n : Int) ∧
      (m =⋆ Eq (bs.At (P.r + 32#64)) ⋆ F) := by
  have h18 := body_get h 18 (by decide)
  rw [pk_stack_eq, StackArgs] at h18
  have e : cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 24) P.M ⋆ StackInt (P.r + 32) P.n ⋆ rest P V 18 =
      StackInt (P.r + 32#64) P.n ⋆ (cell 8 (P.r + 8#64) (ptr P.pact) ⋆
        cell 8 (P.r + 16) (ptr P.pcode) ⋆ StackInt (P.r + 24#64) P.M ⋆ rest P V 18) := by
    ac_rfl
  rw [e] at h18
  exact StackInt.load h18

/-- `active` (`rsp + 0xc0` in the body). -/
theorem pk_pact_load {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ F : Mem 64 → Prop, m =⋆ Eq ((Int.toBytes 8 (ptr P.pact)).At (P.r + 8#64)) ⋆ F := by
  have h18 := body_get h 18 (by decide)
  rw [pk_stack_eq, StackArgs] at h18
  have e : cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 24) P.M ⋆ StackInt (P.r + 32) P.n ⋆ rest P V 18 =
      cell 8 (P.r + 8#64) (ptr P.pact) ⋆ (cell 8 (P.r + 16) (ptr P.pcode) ⋆
        StackInt (P.r + 24#64) P.M ⋆ StackInt (P.r + 32) P.n ⋆ rest P V 18) := by
    ac_rfl
  rw [e] at h18
  exact ⟨_, h18⟩

theorem pk_ptr (p : BitVec 64) : BitVec.ofInt 64 (ptr p) = p := by
  rw [ptr, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A store to a slot other than the constant ones keeps `FrOk`. -/
theorem pk_frOk {t : MachineData} {P : RP} {fr : RSF → Int} (h : FrOk t P fr) (f : RSF) (v : Int)
    (hf : f ∉ [RSF.rbx, .rbp, .r12, .r13, .r14, .r15, .s50, .s58, .s60, .s68]) :
    FrOk t P (setF fr f v) := by
  have k : ∀ g, g ∈ [RSF.rbx, .rbp, .r12, .r13, .r14, .r15, .s50, .s58, .s60, .s68] →
      setF fr f v g = fr g := fun g hg => setF_ne _ _ (fun e => hf (e ▸ hg))
  exact ⟨⟨by rw [k _ (by decide)]; exact h.saved.rbx, by rw [k _ (by decide)]; exact h.saved.rbp,
    by rw [k _ (by decide)]; exact h.saved.r12, by rw [k _ (by decide)]; exact h.saved.r13,
    by rw [k _ (by decide)]; exact h.saved.r14, by rw [k _ (by decide)]; exact h.saved.r15⟩,
    by rw [k _ (by decide)]; exact h.v, by rw [k _ (by decide)]; exact h.d,
    by rw [k _ (by decide)]; exact h.nc, by rw [k _ (by decide)]; exact h.e⟩

/-- A store to a slot other than `0x24` keeps `Rep`. -/
theorem pk_rep_fr {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (f : RSF) (v : Int)
    (hf : f ≠ .s24) : Rep P { V with fr := setF V.fr f v } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue,
    by show BitVec.ofInt 32 (setF V.fr f v .s24) = _; rw [setF_ne _ _ (Ne.symm hf)]; exact h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩

/-- `DELELEMENT(active, q)` in the words. -/
def pkAw (aw : Nat → BitVec 64) (q : Nat) : Nat → BitVec 64 :=
  fun w => if w = q / 64 then ~~~bitAt (q % 64) &&& aw (q / 64) else aw w

/-- `Rep` after the choice of `pos`: `ACTIVE`, slot `0x24` and `active` updated as the C does. -/
theorem pk_rep {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) {pos : Nat}
    (hp : pos < st.queue.size) (fr' : RSF → Int) (w2' : Nat → Int)
    (hw2 : ∀ i < st.queue.size - 1,
      w2' i = if i = pos then V.w2 (st.queue.size - 1) else V.w2 i)
    (h24 : BitVec.ofInt 32 (fr' .s24) = BitVec.ofNat 32 (st.queue.size - 1)) :
    Rep P { V with fr := fr', w2 := w2', aw := pkAw V.aw st.queue[pos]! } (preSplit pos st) where
  lab := h.lab
  ptn := h.ptn
  nc := h.nc
  act := pk_setRep_erase h.act _ rfl
  starts := h.starts
  queue := by
    intro i hi
    rw [pk_preSplit_queue, pk_dropAt_size] at hi
    show w2' i = _
    rw [hw2 i hi, pk_preSplit_queue, pk_dropAt_get hp hi]
    by_cases e : i = pos
    · rw [if_pos e, if_pos e]; exact h.queue _ (by omega)
    · rw [if_neg e, if_neg e]; exact h.queue _ (by omega)
  nactive := by rw [pk_preSplit_queue, pk_dropAt_size]; exact h24
  marks := ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩
  ptnSmall := h.ptnSmall

theorem pk_at_status {t : MachineData} {P : RP} {V : BV} {s : MachineData} (h : At t P V s)
    (fl : StatusFlags) : At t P V { s with status := fl } :=
  ⟨⟨h.mach.rsp, h.mach.df, h.mach.rom⟩, h.fr, h.mem⟩

theorem pk_head_status {t : MachineData} {P : RP} {st : RefineSt P.n} {V : BV} {s : MachineData}
    (h : Head t P st V s) (fl : StatusFlags) : Head t P st V { s with status := fl } :=
  ⟨pk_at_status h.at_ fl, h.rep, h.sti, h.ne, ⟨h.regs.lab, h.regs.ptn, h.regs.level⟩, h.code, h.rax⟩

/-! ## The segment's exits and the scan state -/

/-- `SegPick`'s exits, at the addresses `A`. -/
def PickOut (t : MachineData) (P : RP) (st : RefineSt P.n) (A : Nat → Int64)
    (s' : MachineState) : Prop :=
  (s'.pc = A 692 ∧ P.n ≤ st.numcells ∧ ∃ V', FinEntry t P st V' s'.data) ∨
  (st.numcells < P.n ∧
    ∃ V', PassIn t P (preSplit (RefineSt.position P.level st) st)
        st.queue[RefineSt.position P.level st]! V' s'.data ∧
      ((s'.pc = A 770 ∧ st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level) ∨
       (s'.pc = A 443 ∧ P.level < st.ptn[st.queue[RefineSt.position P.level st]!]! ∧
         s'.data.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V'.st1 + 1))))

/-- In the scan (after directive 340): the head's facts, slot `0x40` = `ACTIVE`,
`*numcells < n`. -/
structure PkScan (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) :
    Prop where
  at_ : At t P V s
  rep : Rep P V st
  sti : StI P st
  ne : 0 < st.queue.size
  regs : LoopRegs P s
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 st.longcode
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  lt : st.numcells < P.n

/-- The scan state after `mov %rbx, 0x40(%rsp)` (340). -/
theorem pk_scan40 {t : MachineData} {P : RP} {st : RefineSt P.n} {V : BV} {s : MachineData}
    (hH : Head t P st V s) (hlt : st.numcells < P.n) (X : Int)
    (hX : BitVec.ofInt 64 X = P.p2) (s' : MachineData) (hrsp : s'.regs.rsp = s.regs.rsp)
    (hdf : s'.df = s.df) (hrom : s'.rom = s.rom)
    (hmem : s'.dmem = Mem.storeInt s.dmem (P.r - 184#64 + BitVec.ofNat 64 RSF.s40.off) 8 X)
    (h15 : s'.regs.r15 = s.regs.r15) (h12 : s'.regs.r12 = s.regs.r12)
    (h11 : s'.regs.r11 = s.regs.r11) :
    PkScan t P st { V with fr := setF V.fr .s40 X } s' := by
  have hm := hH.at_.mem
  obtain ⟨F, hF⟩ := fr_load hm .s40
  refine ⟨⟨⟨by rw [hrsp]; exact hH.at_.mach.rsp, by rw [hdf]; exact hH.at_.mach.df,
      by rw [hrom]; exact hH.at_.mach.rom.1,
      by rw [hmem]; exact hH.at_.mach.rom.2.store hF (Int.toBytes_length _ _) _⟩,
      pk_frOk hH.at_.fr .s40 X (by decide), by rw [hmem]; exact fr_store hm .s40 X⟩,
    pk_rep_fr hH.rep .s40 X (by decide), hH.sti, hH.ne,
    ⟨by rw [h15]; exact hH.regs.lab, by rw [h12]; exact hH.regs.ptn,
      by rw [h11]; exact hH.regs.level⟩, ?_, ?_, hlt⟩
  · show BitVec.ofInt 64 (setF V.fr .s40 X .s08) = _
    rw [setF_ne _ _ (by decide)]; exact hH.code
  · show BitVec.ofInt 64 (setF V.fr .s40 X .s40) = _
    rw [setF_self]; exact hX

theorem pk_scan_status {t : MachineData} {P : RP} {st : RefineSt P.n} {V : BV} {s : MachineData}
    (h : PkScan t P st V s) (fl : StatusFlags) : PkScan t P st V { s with status := fl } :=
  ⟨pk_at_status h.at_ fl, h.rep, h.sti, h.ne, ⟨h.regs.lab, h.regs.ptn, h.regs.level⟩, h.code,
    h.s40, h.lt⟩

theorem pk_scan_regs {t : MachineData} {P : RP} {st : RefineSt P.n} {V : BV} {s : MachineData}
    (h : PkScan t P st V s) (s' : MachineData) (hrsp : s'.regs.rsp = s.regs.rsp)
    (hdf : s'.df = s.df) (hrom : s'.rom = s.rom) (hmem : s'.dmem = s.dmem)
    (h15 : s'.regs.r15 = s.regs.r15) (h12 : s'.regs.r12 = s.regs.r12)
    (h11 : s'.regs.r11 = s.regs.r11) : PkScan t P st V s' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, by rw [hmem]; exact h.at_.mach.rom.2⟩⟩, h.at_.fr, by rw [hmem]; exact h.at_.mem⟩,
    h.rep, h.sti, h.ne, ⟨by rw [h15]; exact h.regs.lab, by rw [h12]; exact h.regs.ptn,
      by rw [h11]; exact h.regs.level⟩, h.code, h.s40, h.lt⟩

/-- `SegPick`'s pass exits, from the state after the choice of `pos`. -/
theorem pk_out {t : MachineData} {P : RP} {st : RefineSt P.n} {A : Nat → Int64}
    {s' : MachineState} {V : BV} {pos : Nat}
    (hpos : RefineSt.position P.level st = pos) (hp : pos < st.queue.size)
    (hlt : st.numcells < P.n) (hsti : StI P st) (hrep : Rep P V st)
    (fr' : RSF → Int) (w2' : Nat → Int)
    (hw2 : ∀ i < st.queue.size - 1,
      w2' i = if i = pos then V.w2 (st.queue.size - 1) else V.w2 i)
    (h24 : BitVec.ofInt 32 (fr' .s24) = BitVec.ofNat 32 (st.queue.size - 1))
    (h28 : BitVec.ofInt 64 (fr' .s28) = BitVec.ofNat 64 (mash st.longcode st.queue[pos]!))
    (h40 : BitVec.ofInt 64 (fr' .s40) = P.p2)
    (hat : At t P { V with fr := fr', w2 := w2', aw := pkAw V.aw st.queue[pos]! } s'.data)
    (hregs : LoopRegs P s'.data)
    (hrbp : s'.data.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[pos]!))
    (hrax : s'.data.regs.rax.toBitVec = BitVec.ofInt 64 V.st1)
    (hexit : (s'.pc = A 770 ∧ st.ptn[st.queue[pos]!]! ≤ P.level) ∨
      (s'.pc = A 443 ∧ P.level < st.ptn[st.queue[pos]!]! ∧
        s'.data.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V.st1 + 1))) :
    PickOut t P st A s' := by
  unfold PickOut
  rw [hpos]
  exact Or.inr ⟨hlt, _, ⟨hat, pk_rep hrep hp fr' w2' hw2 h24, pk_sti hsti hp, hregs,
    pk_queue_lt hsti hp, hrbp, by rw [pk_preSplit_lc]; exact h28, hrax, h40,
    by rw [pk_preSplit_lc]; unfold mash; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide),
    hsti.valid.queue.starts _ ((hsti.valid.queue.set.mem _).1
      (by rw [getElem!_pos st.queue pos hp]; exact Array.getElem_mem_toList ..))⟩,
    hexit⟩

end Track4.Sp.Fn.RefineSg
