import SgBlocksB

/-!
# `part_entry`: the prologue and `CELLSTART`
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

/-- A run of `CELLSTART` ends after its start, at most at `n`. -/
theorem startRun_bounds (P : Par) (lab ptn : Nat → Int) (c : Int) (hlast : ptn (P.n - 1) ≤ P.level) :
    ∀ k i (C : Nat → Int), i < P.n → P.n - i ≤ k →
      i < (startRun P lab ptn c k i C).1 ∧ (startRun P lab ptn c k i C).1 ≤ P.n := by
  intro k
  induction k with
  | zero => intro i C h1 h2; omega
  | succ k ih =>
    intro i C h1 h2
    simp only [startRun]
    split
    · rename_i hp
      have : i ≠ P.n - 1 := fun e => by rw [e] at hp; omega
      have := ih (i + 1) (upd C (lab i).toNat c) (by omega) (by omega)
      omega
    · simp only; omega

theorem toNat_ofInt32 (x : Int) : ((BitVec.ofInt 32 x).toNat : Int) = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (by omega)]; rfl

theorem toNat_ofNat32 (x : Nat) (h : x < 2 ^ 32) : ((BitVec.ofNat 32 x).toNat : Int) = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem sw_ofInt32 (x : Int) : (BitVec.ofInt 32 x).setWidth 64 = BitVec.ofNat 64 (x % 2 ^ 32).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have : (x % 2 ^ 32).toNat < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rfl

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- The loads of one `CELLSTART` step. -/
theorem cs_loads (S : St) (hlab : ∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) {C : Nat → Int} {m : DataMem} (hm : E.Img { S with cst := C } m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
        some ((BitVec.ofNat 32 (S.lab i).toNat).toNat : Int) ∧
      Mem.loadInt m (E.ptn + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (S.ptn i)).toNat : Int) := by
  have hn := h.n_lt
  obtain ⟨l0, l1⟩ := hlab i hi
  have e0 : Mem.loadInt m (E.lab + BitVec.ofNat 64 (4 * i)) 4 = some (S.lab i % 2 ^ 32) :=
    h.load_int hm 0 (by simp [Ctx.regions]) S.lab rfl i (by simp [Ctx.regions]; omega)
  have e1 : Mem.loadInt m (E.ptn + BitVec.ofNat 64 (4 * i)) 4 = some (S.ptn i % 2 ^ 32) :=
    h.load_int hm 1 (by simp [Ctx.regions]) S.ptn rfl i (by simp [Ctx.regions]; omega)
  constructor
  · rw [e0, toNat_ofNat32 _ (by omega), Int.toNat_of_nonneg l0]
    exact congrArg some (Int.emod_eq_of_lt l0 (by omega))
  · rw [e1, toNat_ofInt32]

/-- The `cst` entries are mapped. -/
theorem cs_mapped (S : St) {C : Nat → Int} {m : DataMem} (hm : E.Img { S with cst := C } m) (j : Nat) (hj : j < E.P.n) :
    (Mem.loadInt m (E.cst + BitVec.ofNat 64 (4 * j)) 4).isSome := by
  have e : Mem.loadInt m (E.cst + BitVec.ofNat 64 (4 * j)) 4 = some (C j % 2 ^ 32) :=
    h.load_int hm 3 (by simp [Ctx.regions]) C rfl j (by simp [Ctx.regions]; omega)
  rw [e]; rfl

section loops
variable (S : St) (r1 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
  (hlab : ∀ i < E.P.n, 0 ≤ S.lab i ∧ S.lab i < E.P.n) (hptn : ∀ i < E.P.n, I32 (S.ptn i))
  (hlast : S.ptn (E.P.n - 1) ≤ E.P.level)
  (hrcx : r1.rcx.toBitVec = BitVec.ofNat 64 E.P.n) (hr8 : r1.r8.toBitVec = E.lab)
  (hr9 : r1.r9.toBitVec = E.ptn) (hr10 : r1.r10.toBitVec = E.cst)
  (hr15 : r1.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64)
include hlab hptn hlast hrcx hr8 hr9 hr10 hr15

/-- `.Lcsl`: `cst[lab[i]] = c` while `ptn[i++] > level`. -/
theorem loop_csl (c : Nat) (hc : c < E.P.n) (res : Nat × (Nat → Int))
    (cont : ∀ (d : MachineData) (a : UInt64),
      d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 res.1), rsi := .ofBitVec (BitVec.ofNat 64 c), rdx := a } →
      d.zmms = z → d.df = df → E.Img { S with cst := res.2 } d.dmem → At 36 d Q) :
    ∀ k i (C : Nat → Int) (d : MachineData) (a : UInt64), i < E.P.n → E.P.n - i ≤ k →
      startRun E.P S.lab S.ptn c k i C = res →
      d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 i), rsi := .ofBitVec (BitVec.ofNat 64 c), rdx := a } →
      d.zmms = z → d.df = df → E.Img { S with cst := C } d.dmem → At 30 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  intro k
  induction k with
  | zero => intro i C d a h1 h2; omega
  | succ k ih =>
    intro i C d a hi hk hres hd hz hdf himg
    obtain ⟨l0, l1⟩ := hlab i hi
    obtain ⟨hl, -⟩ := cs_loads h S hlab himg i hi
    have hj : (S.lab i).toNat < E.P.n := by omega
    simp only [startRun] at hres
    generalize (S.lab i).toNat = j at hl hj hres
    have hs : E.Img { S with cst := upd C j c } (Mem.storeInt d.dmem (E.cst + BitVec.ofNat 64 (4 * j)) 4
        (BitVec.ofNat 32 c).toInt) := by
      have := h.store_int (s := { S with cst := C }) himg 3 (by simp [Ctx.regions]) C rfl j (by simp [Ctx.regions]; omega) (c : Int)
        { S with cst := upd C j c } rfl
      rwa [BitVec.ofInt_natCast] at this
    obtain ⟨-, hp⟩ := cs_loads h S hlab hs i hi
    refine At.seq (blk_csl d E.lab E.ptn E.cst i j c (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 (S.ptn i))
      (by omega) (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hr8) (by rw [hd]; exact hr9)
      (by rw [hd]; exact hr10) (by rw [hd]; exact hr15) (by rw [hd]) hl
      (cs_mapped h S himg j hj) hp)
      fun d1 r1' z1 m1 df1 => ?_
    rw [toInt_ofInt32 _ hlv.1 hlv.2, toInt_ofInt32 _ (hptn i hi).1 (hptn i hi).2]
    by_cases hgt : E.P.level < S.ptn i
    · rw [if_pos hgt]
      rw [if_pos hgt] at hres
      have hi1 : i + 1 < E.P.n := by
        have : i ≠ E.P.n - 1 := fun e => by rw [e] at hgt; omega
        omega
      exact ih (i + 1) _ d1 (.ofBitVec (BitVec.ofNat 64 j)) hi1 (by omega) hres (by rw [r1', hd])
        (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact hs)
    · rw [if_neg hgt]
      rw [if_neg hgt] at hres
      subst hres
      exact cont d1 (.ofBitVec (BitVec.ofNat 64 j)) (by rw [r1', hd]) (by rw [z1, hz]) (by rw [df1, hdf])
        (by rw [m1]; exact hs)

/-- `.Lcs`: `CELLSTART` from `i`. -/
theorem loop_cs (res : Nat → Int)
    (cont : ∀ (d : MachineData) (a0 a1 a2 : UInt64), d.regs = { r1 with rax := a0, rsi := a1, rdx := a2 } →
      d.zmms = z → d.df = df → E.Img { S with cst := res } d.dmem → At 37 d Q) :
    ∀ k i (C : Nat → Int) (d : MachineData) (a1 a2 : UInt64), i ≤ E.P.n → E.P.n - i ≤ k →
      starts E.P S.lab S.ptn k i C = res →
      d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 i), rsi := a1, rdx := a2 } →
      d.zmms = z → d.df = df → E.Img { S with cst := C } d.dmem → At 19 d Q := by
  have hn := h.n_lt
  have hlv := h.level
  intro k
  induction k with
  | zero =>
    intro i C d a1 a2 hi hk hres hd hz hdf himg
    simp only [starts] at hres
    subst hres
    refine At.seq (blk_cs d E.P.n i hn (by omega) (by rw [hd]; exact hrcx) (by rw [hd])) fun d1 r1' z1 m1 df1 => ?_
    rw [if_pos (by omega)]
    exact cont d1 _ _ _ (by rw [r1', hd]) (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
  | succ k ih =>
    intro i C d a1 a2 hi hk hres hd hz hdf himg
    refine At.seq (blk_cs d E.P.n i hn (by omega) (by rw [hd]; exact hrcx) (by rw [hd])) fun d1 r1' z1 m1 df1 => ?_
    simp only [starts] at hres
    by_cases hin : E.P.n ≤ i
    · rw [if_pos hin]
      rw [if_neg (by omega)] at hres
      subst hres
      exact cont d1 _ _ _ (by rw [r1', hd]) (by rw [z1, hz]) (by rw [df1, hdf]) (by rw [m1]; exact himg)
    rw [if_neg hin]
    rw [if_pos (by omega)] at hres
    have hi' : i < E.P.n := by omega
    obtain ⟨l0, l1⟩ := hlab i hi'
    have himg1 : E.Img { S with cst := C } d1.dmem := by rw [m1]; exact himg
    obtain ⟨hl, hp⟩ := cs_loads h S hlab himg1 i hi'
    refine At.seq (blk_csptn d1 E.lab E.ptn i (S.lab i).toNat (BitVec.ofInt 32 E.P.level)
      (BitVec.ofInt 32 (S.ptn i)) (by omega) (by rw [r1', hd]) (by rw [r1', hd]; exact hr8)
      (by rw [r1', hd]; exact hr9) (by rw [r1', hd]; exact hr15) hl hp) fun d2 r2 z2 m2 df2 => ?_
    rw [toInt_ofInt32 _ hlv.1 hlv.2, toInt_ofInt32 _ (hptn i hi').1 (hptn i hi').2]
    by_cases hgt : E.P.level < S.ptn i
    · rw [if_pos hgt]
      rw [if_neg (by omega)] at hres
      refine At.seq (blk_csrun d2 i (by omega) (by rw [r2, r1', hd])) fun d3 r3 z3 m3 df3 => ?_
      have hb := startRun_bounds E.P S.lab S.ptn i hlast (E.P.n - i) i C hi' (by omega)
      refine loop_csl h S r1 z df Q hlab hptn hlast hrcx hr8 hr9 hr10 hr15 i hi' _ ?_ (E.P.n - i) i C d3 _ hi'
        (Nat.le_refl _) rfl (by rw [r3, r2, r1', hd]) (by rw [z3, z2, z1, hz]) (by rw [df3, df2, df1, hdf])
        (by rw [m3, m2, m1]; exact himg)
      intro d4 a hd4 hz4 hdf4 himg4
      refine At.seq (blk_csback d4) fun d5 r5 z5 m5 df5 => ?_
      exact ih _ _ d5 _ _ hb.2 (by omega) hres (by rw [r5, hd4]) (by rw [z5, hz4]) (by rw [df5, hdf4])
        (by rw [m5]; exact himg4)
    · rw [if_neg hgt]
      rw [if_pos (by omega)] at hres
      have hj : (S.lab i).toNat < E.P.n := by omega
      generalize (S.lab i).toNat = j at hl hj hres r2
      have hs : E.Img { S with cst := upd C j E.P.n } (Mem.storeInt d2.dmem (E.cst + BitVec.ofNat 64 (4 * j)) 4
          (BitVec.ofNat 32 E.P.n).toInt) := by
        have := h.store_int (s := { S with cst := C }) (m := d2.dmem) (by rw [m2]; exact himg1) 3 (by simp [Ctx.regions]) C rfl j
          (by simp [Ctx.regions]; omega) (E.P.n : Int) { S with cst := upd C j E.P.n } rfl
        rwa [BitVec.ofInt_natCast] at this
      refine At.seq (blk_cssing d2 E.cst i j E.P.n (by omega) hn (by rw [r2, r1', hd]) (by rw [r2])
        (by rw [r2, r1', hd]; exact hr10) (by rw [r2, r1', hd]; exact hrcx)
        (by rw [m2]; exact cs_mapped h S himg1 j hj))
        fun d3 r3 z3 m3 df3 => ?_
      exact ih _ _ d3 _ _ (by omega) (by omega) hres (by rw [r3, r2, r1', hd]) (by rw [z3, z2, z1, hz])
        (by rw [df3, df2, df1, hdf]) (by rw [m3]; exact hs)

end loops

/-- Instructions 0-37: park the callee-saved registers, load the table registers, and run
    `CELLSTART` if `init` is set. -/
theorem part_entry {st : St} (hA : E.s0.regs.rdi.toBitVec = E.A) (himg : E.Img st E.s0.dmem)
    (hR : Ranged E.P st) (hlc : Mem.loadInt E.s0.dmem (E.A + 120) 8 = some (st.longcode : Int))
    (hna : Mem.loadInt E.s0.dmem (E.A + 140) 4 = some (st.nactive : Int)) (hD : Dom E.P st)
    (Q : MachineState → Prop) (cont : ∀ d, Main E (initSt E.P st) d → At 37 d Q) : At 0 E.s0 Q := by
  have hn := h.n_lt
  have hL := hD.longcode
  have hN : st.nactive < 2 ^ 31 := by have := hD.nactive; omega
  have h0 : Mem.loadInt E.s0.dmem E.A 8 = some (E.lab.toNat : Int) := by
    have := h.p_lab; simpa using this
  have h120 : Mem.loadInt E.s0.dmem (E.A + 120#64) 4 = some ((BitVec.ofNat 32 st.longcode).toNat : Int) := by
    rw [toNat_ofNat32 _ (by omega)]
    have := load_low _ _ _ hlc
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact this
  have h140 : Mem.loadInt E.s0.dmem (E.A + 140#64) 4 = some ((BitVec.ofNat 32 st.nactive).toNat : Int) := by
    rw [toNat_ofNat32 _ (by omega)]; exact hna
  have h128 : Mem.loadInt E.s0.dmem (E.A + 128#64) 4 = some ((BitVec.ofInt 32 E.P.level).toNat : Int) := by
    rw [toNat_ofInt32]; exact h.f_level
  have h132 : Mem.loadInt E.s0.dmem (E.A + 132#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int) := by
    rw [toNat_ofNat32 _ (by omega)]; exact h.f_n
  refine At.seq (blk_entry E.s0 E.A E.lab E.ptn E.cst E.hits E.hcl (BitVec.ofNat 32 st.longcode)
    (BitVec.ofNat 32 st.nactive) (BitVec.ofInt 32 E.P.level) E.init hA h0 h.p_ptn h.p_cst h.p_hits h.p_hcl
    h120 h140 h128 h.f_init) fun d1 r1' z1 m1 df1 => ?_
  have hrbx : (BitVec.ofNat 32 st.longcode).setWidth 64 = BitVec.ofNat 64 (st.longcode % 2 ^ 32) := by
    rw [setWidth_ofNat' _ (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrbp : (BitVec.ofNat 32 st.nactive).setWidth 64 = BitVec.ofNat 64 st.nactive :=
    setWidth_ofNat' _ (by omega)
  -- the state at `.Lmain`, whatever `CELLSTART` left in `rax`, `rsi`, `rdx`
  have main : ∀ (d : MachineData) (s : St) (r : Reg64s),
      r.rdi = E.s0.regs.rdi → r.rsp = E.s0.regs.rsp → r.r8.toBitVec = E.lab → r.r9.toBitVec = E.ptn →
      r.r10.toBitVec = E.cst → r.r11.toBitVec = E.hits → r.r12.toBitVec = E.hcl →
      r.r15.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64 →
      r.rbx.toBitVec = (BitVec.ofNat 32 st.longcode).setWidth 64 →
      r.rbp.toBitVec = (BitVec.ofNat 32 st.nactive).setWidth 64 →
      d.regs = r → d.zmms = d1.zmms → d.df = d1.df → E.Img s d.dmem →
      s.longcode = st.longcode → s.nactive = st.nactive → Main E s d := by
    intro d s r e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hd hz hdf himg' hl hna'
    exact {
      rdi := by rw [hd, e1]; exact hA
      rsp := by rw [hd, e2]
      z := by rw [hz, z1]; rfl
      df := by rw [hdf, df1]
      r8 := by rw [hd]; exact e3
      r9 := by rw [hd]; exact e4
      r10 := by rw [hd]; exact e5
      r11 := by rw [hd]; exact e6
      r12 := by rw [hd]; exact e7
      r15 := by rw [hd, e8, sw_ofInt32]
      rbx := by rw [hd, e9, hrbx, hl]
      rbp := by rw [hd, e10, hrbp, hna']
      img := himg' }
  by_cases hi : E.init = 0
  · rw [if_pos hi]
    have hP : E.P.init = false := by rw [h.init]; simp [hi]
    refine cont d1 ?_
    have : initSt E.P st = st := by simp [initSt, hP]
    rw [this]
    exact main d1 st _ (by rw [r1']) (by rw [r1']) (by rw [r1']) (by rw [r1']) (by rw [r1']) (by rw [r1'])
      (by rw [r1']) (by rw [r1']) (by rw [r1']) (by rw [r1']) rfl rfl rfl (by rw [m1]; exact himg) rfl rfl
  · rw [if_neg hi]
    have hP : E.P.init = true := by rw [h.init]; simp only [decide_eq_true_eq]; exact hi
    refine At.seq (blk_csinit d1 E.A E.P.n hn (by rw [r1']; exact hA) (by rw [m1]; exact h132))
      fun d2 r2 z2 m2 df2 => ?_
    have ptn_ok : ∀ i < E.P.n, I32 (st.ptn i) := hR.ptn
    refine loop_cs h st { d1.regs with rcx := .ofBitVec (BitVec.ofNat 64 E.P.n) } d1.zmms d1.df Q hD.lab ptn_ok
      hD.last rfl (by rw [r1']) (by rw [r1']) (by rw [r1']) (by rw [r1']) _ ?_ E.P.n 0 st.cst d2 d1.regs.rsi
      d1.regs.rdx (Nat.zero_le _) (by omega) rfl (by rw [r2]) z2 df2 (by rw [m2, m1]; exact himg)
    intro d a0 a1 a2 hd hz hdf himg'
    refine cont d ?_
    have : initSt E.P st = { st with cst := starts E.P st.lab st.ptn E.P.n 0 st.cst } := by simp [initSt, hP]
    rw [this]
    exact main d _ _ (by rw [r1']) (by rw [r1']) (by rw [r1']) (by rw [r1']) (by rw [r1']) (by rw [r1'])
      (by rw [r1']) (by rw [r1']) (by rw [r1']) (by rw [r1']) hd hz hdf himg' rfl rfl

end

end NautyVerified.Hybrid.SgAsm
