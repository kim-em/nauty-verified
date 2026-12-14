import Track4.Sp.Fn.Sortints.PartDefs
import Track4.Sp.Fn.Sortindirect.PartPush

/-!
# `sortints`'s partition block: the pushes (`PushB`, idx 219 → 323 / 240)

Port of `Sortindirect/PartPush.lean` (the code is the same up to registers: `dc` in `r13d`, `nn` in
`r14d`, `top + 1` in `r11d`, `x0` in `r15`). `L4082de` compares `ba = r10d`, `dc = r13d` and pushes
the fragments of length `> 1` exactly as `children` (smaller fragment on top): `push_main`, by cases
on `ba ≤ dc`, `ba ≤ 1`, `dc ≤ 1`. Paths through `L4085e9` jump into `L40846a` (idx 326) and replay
`next_pop`'s tail (`pop326`); paths with no push end at `L408461` (idx 323).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortints.Part

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath Track4.Sp.Fn.Sortints
open Hex.GraphIso.Nauty.Sparse.Sort
open NautyVerified.Spec.SortC
open Track4.Sp.Fn.Sortindirect.Part (ld32 l1_load l2_load ofNat64_toNat rd32 rd32' cond_le1 sext32n
  shl16 stk_off stk_a8 stk_a0 children_len stk_push upd_ne upd_eq sub32 sx2 lea_x inc32)

section Blocks
variable [WellFormedLayout sortintsProg]

/-- idx 219 (`L4082de`): the pushes, to `L408461` or `L40832c` (the post of `PartB`). -/
def PushB (P : Par) : Prop :=
  ∀ a s0 nn rest s, P.Out a ((s0, nn) :: rest) → 10 < nn → PRunR P a s0 nn rest s →
    Eventually (step1 sortintsProg.toExecutable) (fun st =>
      let stk := children s0 nn (partition a Yid s0 nn).2.1 (partition a Yid s0 nn).2.2 rest
      (st.pc = sortintsProg.toExecutable.addrOf 323 ∧ AtNext P (partition a Yid s0 nn).1 stk st.data) ∨
      ∃ s1 n1 rest1, stk = (s1, n1) :: rest1 ∧ st.pc = sortintsProg.toExecutable.addrOf 240 ∧
        AtPop P (partition a Yid s0 nn).1 s1 n1 rest1 st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 219⟩

set_option maxHeartbeats 2000000 in
/-- `L40846a` (idx 326): `next_pop` after its `je`. -/
theorem pop326 (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData)
    (hout : P.Out a ((s0, nn) :: rest)) (A L : Nat → Int) (hb : Base P a A L s)
    (hstk : StkOk P.p A L ((s0, nn) :: rest))
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (rest.length + 1)) :
    Eventually (step1 sortintsProg.toExecutable)
      (fun st => st.pc = sortintsProg.toExecutable.addrOf 240 ∧ AtPop P a s0 nn rest st.data)
      ⟨s, sortintsProg.toExecutable.addrOf 326⟩ := by
  have hb' := hb
  obtain ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hmem⟩ := hb'
  have hob := outer_bounds hout
  have hlen : ((s0, nn) :: rest).length ≤ 30 := by
    refine Deep.length_lt hok.2.1 hob.2.2.2.2.2.2 ?_
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hob.2.2.1
    · exact (hob.2.2.2.2.2.1 p hp).1
  simp only [List.length_cons] at hlen
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  sym => kstep 0; kstep 1; tactic =>
  simp only [address_size]
  rw [Sortindirect.lea_dec s.regs.r9 rest.length _ (by decide) hr9 (by omega)]
  sym => kstep 1; kstep 1; tactic =>
  rename_i w
  have hw : w = BitVec.ofNat 64 rest.length := by
    simp (config := { zetaDelta := true }) [Nat.mod_eq_of_lt (show rest.length < 2 ^ 64 by omega)]
  clear_value w
  subst hw
  rw [Sortindirect.sext_ofNat _ (by omega)]
  sym => kstep 1; kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; tactic =>
  have h16 : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64
      (BitVec.ofNat 64 rest.length).toNat).toNat).toNat).toNat <<< 4 =
      BitVec.ofNat 64 (16 * rest.length) := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  simp only [h16]
  obtain ⟨FL, hL⟩ := stk_len_load hmem (k := rest.length) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hL (by
      simp (config := { zetaDelta := true })
      rw [hrsp, Nat.mod_eq_of_lt (by omega)]
      generalize BitVec.ofNat 64 (16 * rest.length) = z
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  have hL0 : L rest.length = (nn : Int) := by
    have := (hstk rest.length (by simp)).2
    rw [this, Sortindirect.rev_top]
  refine .done _ ⟨rfl, hout, A, L, ⟨vs, l0, l1, l2, hsav, ?_, hdf, by rw [hr]; exact hmem⟩, hstk, rfl, ?_, ?_⟩
  · simp only; rw [hrsp, hr]
  · simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [← hr9, UInt64.toNat, BitVec.ofNat_toNat]
  · simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, hL0, BitVec.ofInt_natCast]

/-- The post of `PushB` for the stack `stk`. -/
def Post (P : Par) (x : Array Nat) (stk : List (Nat × Nat)) (st : MachineState) : Prop :=
  (st.pc = sortintsProg.toExecutable.addrOf 323 ∧ AtNext P x stk st.data) ∨
    ∃ s1 n1 rest1, stk = (s1, n1) :: rest1 ∧ st.pc = sortintsProg.toExecutable.addrOf 240 ∧
      AtPop P x s1 n1 rest1 st.data

set_option maxHeartbeats 2000000 in
theorem push_main (P : Par) (hok : P.Ok) (x : Array Nat) (s0 nn ba dc : Nat) (rest : List (Nat × Nat))
    (s : MachineData)
    (hout : P.Out x (children s0 nn ba dc rest)) (hlr : ba + dc < nn) (hnn : nn < 2 ^ 31)
    (hseg : s0 + nn ≤ P.X.size) (hcl : (children s0 nn ba dc rest).length ≤ 30)
    (hps : PSb P s0 nn rest x ba dc s)
    (h10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 ba)
    (h13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 dc) :
    Eventually (step1 sortintsProg.toExecutable) (Post P x (children s0 nn ba dc rest))
      ⟨s, sortintsProg.toExecutable.addrOf 219⟩ := by
  have hba : ba < 2 ^ 31 := by omega
  have hdc : dc < 2 ^ 31 := by omega
  have hps' := hps
  obtain ⟨A, L, ⟨vs, hsav, hrsp, hdf, hmem⟩, hcm, hvb⟩ := hps'
  obtain ⟨hstk, hA0, h15, h14, h9, h11⟩ := hcm
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  have h330 : children s0 nn ba dc rest = rest → ∀ st : MachineData, st.regs.rsp = s.regs.rsp →
      st.df = s.df → st.dmem = s.dmem → st.regs.r9 = s.regs.r9 →
      AtNext P x (children s0 nn ba dc rest) st := by
    intro hch st e1 e2 e4 e5
    refine ⟨hout, A, L, ⟨vs, nn, ba, dc, hsav, by rw [e1, hrsp, hr], by rw [e2, hdf],
      by rw [e4, hr]; exact hmem⟩, by rw [hch]; exact hstk, by rw [hch, e5, h9]⟩
  have e9 : BitVec.ofNat 32 s.regs.r9.toNat = BitVec.ofNat 32 rest.length := by
    rw [← h9, UInt64.toNat, BitVec.ofNat_toNat]
  have e11 : BitVec.ofNat 32 s.regs.r11.toNat = BitVec.ofNat 32 (rest.length + 1) := by
    rw [← h11, UInt64.toNat, BitVec.ofNat_toNat]
  have e14 : BitVec.ofNat 32 s.regs.r14.toNat = BitVec.ofNat 32 nn := by
    rw [← h14, UInt64.toNat, BitVec.ofNat_toNat]
  sym => kstep 0; kstep 1; tactic =>
  rename_i v sv
  have hv : v = BitVec.ofNat 32 ba - BitVec.ofNat 32 dc := by
    simp (config := { zetaDelta := true }) only [h10, h13, ofNat_toNat_shr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value v; subst hv
  have e10 : BitVec.ofNat 32 s.regs.r10.toNat = BitVec.ofNat 32 ba := by
    rw [← h10, UInt64.toNat, BitVec.ofNat_toNat]
  have e13 : BitVec.ofNat 32 s.regs.r13.toNat = BitVec.ofNat 32 dc := by
    rw [← h13, UInt64.toNat, BitVec.ofNat_toNat]
  sym => kstep 1; tactic =>
  simp only [e10, e13]
  rw [Track4.cond_le32, Track4.Search.Othernode.toInt32_ofNat hba, Track4.Search.Othernode.toInt32_ofNat hdc]
  by_cases hle : ba ≤ dc
  · simp only [Int.ofNat_le, hle, decide_true, ↓reduceIte]
    obtain ⟨F2, hl2⟩ := l2_load hmem
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq' hl2 (by simp (config := { zetaDelta := true }); rw [hrsp]; bv_omega)
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [ld32]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 dc - 1#32 := by
      simp (config := { zetaDelta := true }) only [rd32]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    simp only [rd32']
    rw [cond_le1 _ hdc]
    by_cases hd1 : dc ≤ 1
    · simp only [hd1, decide_true, ↓reduceIte]
      obtain ⟨F1, hl1⟩ := l1_load hmem
      generalize hB : ((ba : Nat) : Int) = B at hl1
      sym =>
      kstep 0
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hl1 (by simp (config := { zetaDelta := true }); rw [hrsp]; bv_omega)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      rename_i v st
      have hv : v = BitVec.ofNat 32 ba - 1#32 := by
        simp (config := { zetaDelta := true }) only [← hB, ld32]
      have hle : ((st.sf != st.of) || st.zf) = decide (ba ≤ 1) := by
        simp (config := { zetaDelta := true }) only [← hB, ld32, hv]
        exact cond_le1 _ hba
      clear_value st v
      subst hv
      sym => kstep 1; tactic =>
      simp only [hle]
      have hb1 : ba ≤ 1 := by omega
      simp only [hb1, decide_true, ↓reduceIte]
      have hch : children s0 nn ba dc rest = rest := by
        unfold children; simp [show ¬ ba > dc by omega, show ¬ 1 < dc by omega, show ¬ 1 < ba by omega]
      sym => kstep 0; tactic =>
      exact .done _ (Or.inl ⟨rfl, h330 hch _ rfl rfl rfl rfl⟩)
    · simp only [hd1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hk : rest.length + 1 ≤ 30 := by
        have := children_len s0 nn ba dc rest
        simp only [show 1 < dc by omega, ↓reduceIte] at this; omega
      sym => kstep 1; tactic =>
      rename_i v sv
      have hv : v = BitVec.ofNat 32 (nn - dc) := by
        simp (config := { zetaDelta := true }) only [e14, rd32, rd32', ofNat_toNat_shr0, BitVec.setWidth_eq]
        rw [h14, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
        exact sub32 nn dc (by omega) (by omega)
      clear_value v; subst hv
      sym => kstep 1; kstep 1; tactic =>
      simp only [e9, sext32n _ (by omega : rest.length < 2 ^ 31), sx2 _ (by omega : nn - dc < 2 ^ 31),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      sym => kstep 1; tactic =>
      rename_i cnt
      have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False', ite_True']
      sym => kstep 0; tactic =>
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, shl16 _ (by omega : rest.length < 2 ^ 31)]
      obtain ⟨F1, hl1⟩ := l1_load hmem
      generalize hB : ((ba : Nat) : Int) = B at hl1
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hl1 (by simp (config := { zetaDelta := true }); rw [hrsp]; bv_omega)
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      rename_i v st
      have hv : v = BitVec.ofNat 32 ba - 1#32 := by
        simp (config := { zetaDelta := true }) only [← hB, ld32]
      have hle : ((st.sf != st.of) || st.zf) = decide (ba ≤ 1) := by
        simp (config := { zetaDelta := true }) only [← hB, ld32, hv]
        exact cond_le1 _ hba
      clear_value st v
      subst hv
      sym => kstep 1; tactic =>
      simp only [address_size, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [lea_x s.regs.r15.toBitVec P.p s0 (nn - dc) h15 (by omega), show s0 + (nn - dc) = s0 + nn - dc by omega]
      obtain ⟨FL, hL⟩ := stk_len_load hmem (k := rest.length) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hL (by
          simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
            ofNat64_toNat, BitVec.ofInt_toInt]
          rw [stk_off _ r _ (by omega) hrsp, stk_a8])
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
      rw [stk_off _ r _ (by omega) hrsp, stk_a8, rd32', Track4.Search.Othernode.toInt32_ofNat hdc]
      have hm1 := stk_len_store hmem (k := rest.length) (by omega) (dc : Int)
      obtain ⟨FA, hA⟩ := stk_addr_load hm1 (k := rest.length) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hA (by
          simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
            ofNat64_toNat, BitVec.ofInt_toInt]
          rw [stk_off _ r _ (by omega) hrsp, stk_a0])
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
      rw [stk_off _ r _ (by omega) hrsp, stk_a0]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hm2 := stk_addr_store hm1 (k := rest.length) (by omega)
        (P.p + BitVec.ofNat 64 (4 * (s0 + nn - dc))).toInt
      have hst1 : StkOk P.p (upd A rest.length (P.p + BitVec.ofNat 64 (4 * (s0 + nn - dc))).toInt)
          (upd L rest.length dc) ((s0 + nn - dc, dc) :: rest) :=
        stk_push hstk (fun i hi => upd_ne A _ _ i hi) (fun i hi => upd_ne L _ _ i hi)
          (by rw [upd_eq, BitVec.ofInt_toInt]) (upd_eq L _ _)
      sym => kstep 1; tactic =>
      simp only [hle]
      by_cases hb1 : ba ≤ 1
      · simp only [hb1, decide_true, ↓reduceIte]
        have hch : children s0 nn ba dc rest = (s0 + nn - dc, dc) :: rest := by
          unfold children; simp [show ¬ ba > dc by omega, show 1 < dc by omega, show ¬ 1 < ba by omega]
        sym => kstep 0; kstep 1; kstep 1; tactic =>
        rw [hch] at hout ⊢
        refine eventually_weaken _ _ _ _ (fun st h => Or.inr ⟨_, _, rest, rfl, h⟩) ?_
        refine pop326 P hok x _ _ rest _ hout _ _
          ⟨vs, nn, ba, dc, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hm2⟩ hst1 ?_
        simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
        rw [← h11, UInt64.toNat, BitVec.ofNat_toNat]
      · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hk2 : rest.length + 2 ≤ 30 := by
          have := children_len s0 nn ba dc rest
          simp only [show 1 < ba by omega, show 1 < dc by omega, ↓reduceIte] at this; omega
        obtain ⟨F1', hl1'⟩ := l1_load hm2
        sym =>
        kstep 0
        kstep 1
        case h_mem => tactic =>
          exact sep_at_eq' hl1' (by simp (config := { zetaDelta := true }); rw [hrsp]; bv_omega)
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        kstep 1
        tactic =>
        simp only [ld32, e11, sext32n _ (by omega : rest.length + 1 < 2 ^ 31), BitVec.ofNat_toNat, BitVec.setWidth_eq]
        sym => kstep 1; tactic =>
        rename_i cnt
        have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
        clear_value cnt; subst hcnt
        sym => kstep 0; tactic =>
        simp only [ite_False', ite_True']
        sym => kstep 0; tactic =>
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, shl16 _ (by omega : rest.length + 1 < 2 ^ 31)]
        obtain ⟨FA2, hA2⟩ := stk_addr_load hm2 (k := rest.length + 1) (by omega)
        sym =>
        kstep 1
        case h_mem => tactic =>
          exact sep_at_eq' hA2 (by
            simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
              ofNat64_toNat, BitVec.ofInt_toInt]
            rw [stk_off _ r _ (by omega) hrsp, stk_a0])
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        tactic =>
        simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
        rw [stk_off _ r _ (by omega) hrsp, stk_a0]
        have hm3 := stk_addr_store hm2 (k := rest.length + 1) (by omega) s.regs.r15.toBitVec.toInt
        obtain ⟨FL2, hL2⟩ := stk_len_load hm3 (k := rest.length + 1) (by omega)
        sym =>
        kstep 1
        kstep 1
        case h_mem => tactic =>
          exact sep_at_eq' hL2 (by
            simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
              ofNat64_toNat, BitVec.ofInt_toInt]
            rw [stk_off _ r _ (by omega) hrsp, stk_a8])
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        tactic =>
        simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
        rw [stk_off _ r _ (by omega) hrsp, stk_a8, rd32', Track4.Search.Othernode.toInt32_ofNat hba]
        have hm4 := stk_len_store hm3 (k := rest.length + 1) (by omega) (ba : Int)
        have hch : children s0 nn ba dc rest = (s0, ba) :: (s0 + nn - dc, dc) :: rest := by
          unfold children; simp [show ¬ ba > dc by omega, show 1 < dc by omega, show 1 < ba by omega]
        have hst2 : StkOk P.p (upd (upd A rest.length (P.p + BitVec.ofNat 64 (4 * (s0 + nn - dc))).toInt)
            (rest.length + 1) s.regs.r15.toBitVec.toInt)
            (upd (upd L rest.length dc) (rest.length + 1) ba) ((s0, ba) :: (s0 + nn - dc, dc) :: rest) :=
          stk_push hst1 (fun i hi => upd_ne _ _ _ i (by simpa using hi))
            (fun i hi => upd_ne _ _ _ i (by simpa using hi))
            (by simp only [List.length_cons, upd_eq, BitVec.ofInt_toInt]; exact h15)
            (by simp only [List.length_cons, upd_eq])
        sym => kstep 1; kstep 1; kstep 1; kstep 0; tactic =>
        rw [hch] at hout ⊢
        refine .done _ (Or.inr ⟨_, _, _, rfl, rfl, hout, _, _,
          ⟨vs, nn, ba, dc, hsav, by simp only; rw [hrsp, hr], hdf, by rw [hr]; exact hm4⟩, hst2, ?_, ?_, ?_⟩)
        · simp (config := { zetaDelta := true }) only
          rw [e11, sext32n _ (by omega)]; rfl
        · simp (config := { zetaDelta := true }) only
          exact inc32 _ _ h11
        · simp (config := { zetaDelta := true }) only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
            BitVec.setWidth_eq]
  · simp only [Int.ofNat_le, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v sv
    have hv : v = BitVec.ofNat 32 ba - 1#32 := by
      simp (config := { zetaDelta := true }) only [h10, ofNat_toNat_shr0, BitVec.setWidth_eq]
    clear_value v; subst hv
    sym => kstep 1; tactic =>
    simp only [e10]
    rw [cond_le1 _ hba]
    by_cases hb1 : ba ≤ 1
    · simp only [hb1, decide_true, ↓reduceIte]
      sym => kstep 0; kstep 1; tactic =>
      rename_i v sv
      have hv : v = BitVec.ofNat 32 dc - 1#32 := by
        simp (config := { zetaDelta := true }) only [h13, ofNat_toNat_shr0, BitVec.setWidth_eq]
      clear_value v; subst hv
      sym => kstep 1; tactic =>
      simp only [e13]
      rw [cond_le1 _ hdc]
      have hd1 : dc ≤ 1 := by omega
      simp only [hd1, decide_true, ↓reduceIte]
      have hch : children s0 nn ba dc rest = rest := by
        unfold children; simp [show ¬ 1 < dc by omega, show ¬ 1 < ba by omega]
      sym => kstep 0; tactic =>
      exact .done _ (Or.inl ⟨rfl, h330 hch _ rfl rfl rfl rfl⟩)
    · simp only [hb1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hk : rest.length + 1 ≤ 30 := by
        have := children_len s0 nn ba dc rest
        simp only [show 1 < ba by omega, ↓reduceIte] at this; omega
      sym => kstep 1; kstep 1; tactic =>
      rename_i cnt
      have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
      clear_value cnt; subst hcnt
      sym => kstep 0; tactic =>
      simp only [ite_False', ite_True']
      sym => kstep 0; tactic =>
      simp only [e9, sext32n _ (by omega : rest.length < 2 ^ 31), BitVec.ofNat_toNat, BitVec.setWidth_eq,
        shl16 _ (by omega : rest.length < 2 ^ 31)]
      obtain ⟨FL, hL⟩ := stk_len_load hmem (k := rest.length) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq' hL (by
          simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
            ofNat64_toNat, BitVec.ofInt_toInt]
          rw [stk_off _ r _ (by omega) hrsp, stk_a8])
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      tactic =>
      simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
      rw [stk_off _ r _ (by omega) hrsp, stk_a8, e10, Track4.Search.Othernode.toInt32_ofNat hba]
      have hm1 := stk_len_store hmem (k := rest.length) (by omega) (ba : Int)
      have hst1 : StkOk P.p A (upd L rest.length ba) ((s0, ba) :: rest) :=
        stk_push hstk (fun _ _ => rfl) (fun i hi => upd_ne L _ _ i hi) hA0 (upd_eq L _ _)
      sym => kstep 1; tactic =>
      rename_i v sv
      have hv : v = BitVec.ofNat 32 dc - 1#32 := by
        simp (config := { zetaDelta := true }) only [h13, ofNat_toNat_shr0, BitVec.setWidth_eq]
      clear_value v; subst hv
      sym => kstep 1; tactic =>
      simp only [e13]
      rw [cond_le1 _ hdc]
      by_cases hd1 : dc ≤ 1
      · simp only [hd1, decide_true, ↓reduceIte]
        have hch : children s0 nn ba dc rest = (s0, ba) :: rest := by
          unfold children; simp [show ba > dc by omega, show ¬ 1 < dc by omega, show 1 < ba by omega]
        sym => kstep 0; kstep 1; kstep 1; tactic =>
        rw [hch] at hout ⊢
        refine eventually_weaken _ _ _ _ (fun st h => Or.inr ⟨s0, ba, rest, rfl, h⟩) ?_
        refine pop326 P hok x s0 ba rest _ hout A (upd L rest.length ba)
          ⟨vs, nn, ba, dc, hsav, by rw [hrsp, hr], hdf, by rw [hr]; exact hm1⟩ hst1 ?_
        simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
        rw [← h11, UInt64.toNat, BitVec.ofNat_toNat]
      · simp only [hd1, decide_false, Bool.false_eq_true, ↓reduceIte]
        sym => kstep 0; kstep 1; tactic =>
        rename_i v sv
        have hv : v = BitVec.ofNat 32 (nn - dc) := by
          simp (config := { zetaDelta := true }) only [e13, e14, ofNat_toNat_shr0, BitVec.setWidth_eq]
          rw [h14, h13]; exact sub32 nn dc (by omega) (by omega)
        clear_value v; subst hv
        sym => kstep 1; kstep 1; tactic =>
        simp only [e11, sext32n _ (by omega : rest.length + 1 < 2 ^ 31), sx2 _ (by omega : nn - dc < 2 ^ 31),
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
        sym => kstep 1; tactic =>
        rename_i cnt
        have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
        clear_value cnt; subst hcnt
        sym => kstep 0; tactic =>
        simp only [ite_False', ite_True']
        sym => kstep 0; kstep 1; kstep 1; tactic =>
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, shl16 _ (by omega : rest.length + 1 < 2 ^ 31)]
        rw [lea_x s.regs.r15.toBitVec P.p s0 (nn - dc) h15 (by omega), e13]
        have hk2 : rest.length + 2 ≤ 30 := by
          have := children_len s0 nn ba dc rest
          simp only [show 1 < ba by omega, show 1 < dc by omega, ↓reduceIte] at this; omega
        obtain ⟨FL2, hL2⟩ := stk_len_load hm1 (k := rest.length + 1) (by omega)
        sym =>
        kstep 1
        case h_mem => tactic =>
          exact sep_at_eq' hL2 (by
            simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
              ofNat64_toNat, BitVec.ofInt_toInt]
            rw [stk_off _ r _ (by omega) hrsp, stk_a8])
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        tactic =>
        simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
        rw [stk_off _ r _ (by omega) hrsp, stk_a8, e13, Track4.Search.Othernode.toInt32_ofNat hdc]
        have hm2 := stk_len_store hm1 (k := rest.length + 1) (by omega) (dc : Int)
        obtain ⟨FA2, hA2⟩ := stk_addr_load hm2 (k := rest.length + 1) (by omega)
        sym =>
        kstep 1
        case h_mem => tactic =>
          exact sep_at_eq' hA2 (by
            simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
              ofNat64_toNat, BitVec.ofInt_toInt]
            rw [stk_off _ r _ (by omega) hrsp, stk_a0])
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        tactic =>
        simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt]
        rw [stk_off _ r _ (by omega) hrsp, stk_a0]
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [show s0 + (nn - dc) = s0 + nn - dc by omega]
        have hm3 := stk_addr_store hm2 (k := rest.length + 1) (by omega)
          (P.p + BitVec.ofNat 64 (4 * (s0 + nn - dc))).toInt
        have hch : children s0 nn ba dc rest = (s0 + nn - dc, dc) :: (s0, ba) :: rest := by
          unfold children; simp [show ba > dc by omega, show 1 < dc by omega, show 1 < ba by omega]
        have hst2 : StkOk P.p (upd A (rest.length + 1) (P.p + BitVec.ofNat 64 (4 * (s0 + nn - dc))).toInt)
            (upd (upd L rest.length ba) (rest.length + 1) dc) ((s0 + nn - dc, dc) :: (s0, ba) :: rest) :=
          stk_push hst1 (fun i hi => upd_ne A _ _ i (by simpa using hi))
            (fun i hi => upd_ne _ _ _ i (by simpa using hi)) (by simp only [List.length_cons, upd_eq, BitVec.ofInt_toInt]) (by simp only [List.length_cons, upd_eq])
        sym => kstep 1; kstep 1; kstep 0; tactic =>
        rw [hch] at hout ⊢
        refine .done _ (Or.inr ⟨_, _, _, rfl, rfl, hout, _, _,
          ⟨vs, nn, ba, dc, hsav, by simp only; rw [hrsp, hr], hdf, by rw [hr]; exact hm3⟩, hst2, ?_, ?_, ?_⟩)
        · simp (config := { zetaDelta := true }) only
          rw [e11, sext32n _ (by omega)]; rfl
        · simp (config := { zetaDelta := true }) only
          exact inc32 _ _ h11
        · simp (config := { zetaDelta := true }) only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
            BitVec.setWidth_eq]

/-- `PushB`. -/
theorem push_b (P : Par) (hok : P.Ok) : PushB P := by
  intro a s0 nn rest s hout hn ⟨hps, h10, h13⟩
  have hob := outer_bounds hout
  have hout' := outer_part hout (by omega)
  have hpr := (partition_proper a Yid s0 nn (by rw [hob.1]; omega) (by omega)).1
  have hl := hok.2.1
  have hcl : (children s0 nn (partition a Yid s0 nn).2.1 (partition a Yid s0 nn).2.2 rest).length ≤ 30 := by
    obtain ⟨-, -, -, ⟨-, -, h3⟩, hd⟩ := hout'
    exact Deep.length_lt hok.2.1 hd (fun p hp => (h3 p hp).1)
  exact push_main P hok _ s0 nn _ _ rest s hout' hpr (by omega) (by omega) hcl hps h10 h13

end Blocks

end Track4.Sp.Fn.Sortints.Part
