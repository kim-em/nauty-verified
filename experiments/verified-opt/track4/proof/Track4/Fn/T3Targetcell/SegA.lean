import Track4.Fn.T3Targetcell.Segs

/-!
# `SegA`: the argmax loop of `t3_targetcell` and the result load (agent KD)

`.Ltc_A0`: `xorl %eax, %eax; movslq (%r15), %rdx; movl $1, %ecx; movq T_NNT(%rsp), %rsi`;
`.Ltc_A`: `cmpq %rsi, %rcx; jge .Ltc_A_done; movslq (%r15,%rcx,4), %rdi; cmpq %rdx, %rdi;
cmovgq %rcx, %rax; cmovgq %rdi, %rdx; incq %rcx; jmp .Ltc_A`;
`.Ltc_A_done`: `movq T_WP(%rsp), %rcx; movl (%rcx,%rax,4), %eax`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine (at_eq cond_g64 cond_ge64 toInt_ofNat64 idx_addrK ofNat64_add_one
  ofInt_ofBytes_toBytes setWidth32_ofNat)

/-- `argmax` returns an index below `nnt` when it starts from one. -/
private theorem argmax_lt (bk : Nat → Int) (nnt : Nat) :
    ∀ (k i v1 : Nat) (best : Int), v1 < nnt → argmax bk nnt k i v1 best < nnt := by
  intro k
  induction k with
  | zero => intro i v1 best h; simpa [argmax] using h
  | succ k ih =>
    intro i v1 best h
    simp only [argmax]
    split
    · rename_i hi
      split
      · exact ih _ _ _ hi
      · exact ih _ _ _ h
    · exact h

/-- `argmax` past the end. -/
private theorem argmax_stop (bk : Nat → Int) (nnt k i v1 : Nat) (best : Int) (hi : nnt ≤ i) :
    argmax bk nnt k i v1 best = v1 := by
  cases k <;> simp [argmax] <;> omega

/-- `movslq` of a small `int`. -/
private theorem sx_ofInt32 {y : Int} (h1 : -2^31 ≤ y) (h2 : y < 2^31) :
    (BitVec.ofInt 32 y).signExtend 64 = BitVec.ofInt 64 y := by
  apply BitVec.eq_of_toInt_eq
  rw [Track3.Refine.toInt_sx32 h1 h2, BitVec.toInt_ofInt, Int.bmod_def]
  split <;> omega

private theorem toInt_ofInt64_small {y : Int} (h1 : -2^62 ≤ y) (h2 : y < 2^62) :
    (BitVec.ofInt 64 y).toInt = y := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

variable [WellFormedLayout t3tcProg]

set_option maxHeartbeats 1000000 in
/-- `.Ltc_A0` to `.Ltc_A`. -/
private theorem a_init (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt : Nat) (hfx : Fx P) (ha : At t P s fr d) (hn : FrNnt P fr nnt) (hR : MapR P nnt d)
    (hI : RInv P nnt nnt s) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kA ∧ At t P s fr st.data ∧ MapA P nnt 1 0 (s.bucket 0) st.data)
      ⟨d, tA kA0⟩ := by
  have hb0 := hI.bk 0 (by have := hI.nnt1; omega)
  have hnn := hI.nnt2
  have hnl := hfx.nlt
  have hb2 : s.bucket 0 < 2^31 :=
    Int.lt_of_le_of_lt hb0.2 (by exact_mod_cast (show nnt < 2^31 by omega))
  obtain ⟨F, hF⟩ := bucket_load ha.mem (i := 0) (by omega)
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [hR.r15, cellAddr]; simp
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 32 4 rfl, sx_ofInt32 (y := s.bucket 0) (by omega) hb2]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .nnt) ?_
    tsimp; exact slot_eq ha.rsp .nnt rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hn.cnt, BitVec.ofInt_natCast]
  rename_i x _
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [BitVec.xor_self]
  clear_value x; subst hx
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, ⟨rfl, rfl, rfl, rfl, hR.r15⟩⟩

/-- The A head's numeric side conditions. -/
private structure ABnd (P : TP) (s : St) (nnt i v1 : Nat) (best : Int) : Prop where
  i1 : 1 ≤ i
  inn : i ≤ nnt
  v1 : v1 < nnt
  b0 : 0 ≤ best
  b1 : best < 2^31
  nn : 2 * nnt ≤ P.n
  bk : ∀ v < nnt, 0 ≤ s.bucket v ∧ s.bucket v < 2^31

set_option maxHeartbeats 1000000 in
/-- `.Ltc_A` with `i ≥ nnt`: to `.Ltc_A_done`. -/
private theorem a_exit (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt i v1 : Nat) (best : Int) (hfx : Fx P) (ha : At t P s fr d) (hm : MapA P nnt i v1 best d)
    (hb : ABnd P s nnt i v1 best) (hi : nnt ≤ i) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kAdone ∧ At t P s fr st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 v1)
      ⟨d, tA kA⟩ := by
  have hnl := hfx.nlt
  have hnn := hb.nn
  have hin := hb.inn
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hc : (sf.sf == sf.of) = true := by
    simp (config := {zetaDelta := true}) only [hm.rcx, hm.rsi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_ge64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_true_eq]; omega
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  simp only [hc, ↓reduceIte]
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, hm.rax⟩

set_option maxHeartbeats 1000000 in
/-- `.Ltc_A` with `i < nnt`: one iteration, back to `.Ltc_A`. -/
private theorem a_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt i v1 : Nat) (best : Int) (hfx : Fx P) (ha : At t P s fr d) (hm : MapA P nnt i v1 best d)
    (hb : ABnd P s nnt i v1 best) (hi : i < nnt) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kA ∧ At t P s fr st.data ∧
        MapA P nnt (i + 1) (if s.bucket i > best then i else v1)
          (if s.bucket i > best then s.bucket i else best) st.data)
      ⟨d, tA kA⟩ := by
  have hnl := hfx.nlt
  have hnn := hb.nn
  have hbi := hb.bk i hi
  have hb0 := hb.b0
  have hb1 := hb.b1
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hc : (sf.sf == sf.of) = false := by
    simp (config := {zetaDelta := true}) only [hm.rcx, hm.rsi, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_ge64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F, hF⟩ := bucket_load ha.mem (i := i) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hm.r15, hm.rcx, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 32 4 rfl, sx_ofInt32 (y := s.bucket i) (by omega) hbi.2]
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hc : (!sf.zf && (sf.sf == sf.of)) = decide (s.bucket i > best) := by
    simp (config := {zetaDelta := true}) only [hm.rdx, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [cond_g64, toInt_ofInt64_small (by omega) (by omega),
      toInt_ofInt64_small (by omega) (by omega)]
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  rename_i rax'
  have hrax : rax' = BitVec.ofNat 64 (if s.bucket i > best then i else v1) := by
    simp (config := {zetaDelta := true}) only [hc, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, hm.rax, hm.rcx, decide_eq_true_eq]
    split <;> rfl
  clear_value rax'; subst hrax
  sym =>
  kstep 1
  tactic =>
  rename_i rdx'
  have hrdx : rdx' = BitVec.ofInt 64 (if s.bucket i > best then s.bucket i else best) := by
    simp (config := {zetaDelta := true}) only [hc, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, hm.rdx, decide_eq_true_eq]
    split <;> rfl
  clear_value rdx'; subst hrdx
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, ⟨?_, rfl, rfl, hm.rsi, hm.r15⟩⟩
  simp (config := {zetaDelta := true}) only [hm.rcx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  exact ofNat64_add_one i

set_option maxHeartbeats 1000000 in
/-- `.Ltc_A_done`: `eax = workperm[v1]`, to `.Ltc_ret`. -/
private theorem a_done (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (v1 : Nat) (hfx : Fx P) (ha : At t P s fr d)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 v1) (hv : v1 < P.n) (hw : 0 ≤ s.workperm v1) :
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kRet ∧ At t P s fr st.data ∧
        st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.workperm v1).toNat)
      ⟨d, tA kAdone⟩ := by
  have hnl := hfx.nlt
  obtain ⟨F, hF⟩ := wp_load ha.mem (i := v1) hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .wp) ?_
    tsimp; exact slot_eq ha.rsp .wp rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.wp, BitVec.ofInt_natCast, Track4.Fn.ofNat_toNat_bv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp
    rw [hrax, idx_addrK 4 v1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 32 4 rfl]
  refine .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, ?_⟩
  tsimp
  rw [show s.workperm v1 = (((s.workperm v1).toNat : Nat) : Int) by omega, BitVec.ofInt_natCast,
    Int.toNat_natCast, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

private theorem a_loop (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (nnt : Nat)
    (hfx : Fx P) :
    ∀ (k i v1 : Nat) (best : Int) (d : MachineData), At t P s fr d → MapA P nnt i v1 best d →
      ABnd P s nnt i v1 best → nnt - i ≤ k →
    Eventually (step1 t3tcProg.toExecutable)
      (fun st => st.pc = tA kAdone ∧ At t P s fr st.data ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (argmax s.bucket nnt k i v1 best))
      ⟨d, tA kA⟩ := by
  intro k
  induction k with
  | zero =>
    intro i v1 best d ha hm hb hk
    rw [argmax_stop s.bucket nnt 0 i v1 best (by omega)]
    exact a_exit t P s fr d nnt i v1 best hfx ha hm hb (by omega)
  | succ k ih =>
    intro i v1 best d ha hm hb hk
    by_cases hi : i < nnt
    · have he : argmax s.bucket nnt (k + 1) i v1 best =
          argmax s.bucket nnt k (i + 1) (if s.bucket i > best then i else v1)
            (if s.bucket i > best then s.bucket i else best) := by
        simp only [argmax, hi, ↓reduceIte]; split <;> rfl
      rw [he]
      refine eventually_trans _ _ _ _ (a_step t P s fr d nnt i v1 best hfx ha hm hb hi) ?_
      rintro st' ⟨hpc, ha', hm'⟩
      have hbi := hb.bk i hi
      have hb' : ABnd P s nnt (i + 1) (if s.bucket i > best then i else v1)
          (if s.bucket i > best then s.bucket i else best) := by
        refine ⟨by omega, by omega, ?_, ?_, ?_, hb.nn, hb.bk⟩ <;> split
        all_goals first | omega | exact hb.v1 | exact hb.b0 | exact hb.b1 | exact hbi.1 | exact hbi.2
      have := ih (i + 1) _ _ st'.data ha' hm' hb' (by omega)
      rw [← hpc] at this
      exact this
    · rw [argmax_stop s.bucket nnt (k + 1) i v1 best (by omega)]
      exact a_exit t P s fr d nnt i v1 best hfx ha hm hb (by omega)

/-- **`SegA`** proved. -/
theorem segA_ok : SegA := by
  intro t P s fr d nnt hfx ha hn hR hI
  have hn1 := hI.nnt1
  have hnn := hI.nnt2
  have hbk : ∀ v < nnt, 0 ≤ s.bucket v ∧ s.bucket v < 2^31 := fun v hv =>
    ⟨(hI.bk v hv).1, Int.lt_of_le_of_lt (hI.bk v hv).2
      (by exact_mod_cast (show nnt < 2^31 by have := hfx.nlt; omega))⟩
  have hb0 := hbk 0 (by omega)
  refine eventually_trans _ _ _ _ (a_init t P s fr d nnt hfx ha hn hR hI) ?_
  rintro st1 ⟨hpc1, ha1, hm1⟩
  have hL := a_loop t P s fr nnt hfx nnt 1 0 (s.bucket 0) st1.data ha1 hm1
    ⟨Nat.le_refl _, hn1, by omega, hb0.1, hb0.2, hnn, hbk⟩ (by omega)
  rw [← hpc1] at hL
  refine eventually_trans _ _ _ _ hL ?_
  rintro st2 ⟨hpc2, ha2, hr2⟩
  have hlt := argmax_lt s.bucket nnt nnt 1 0 (s.bucket 0) (by omega)
  have hD := a_done t P s fr st2.data _ hfx ha2 hr2 (by omega) (hI.wpS _ hlt).1
  rw [← hpc2] at hD
  exact hD

end Track3.Targetcell
