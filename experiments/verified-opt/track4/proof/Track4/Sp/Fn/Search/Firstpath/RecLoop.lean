import Track4.Sp.Fn.Search.Firstpath.SpProc

/-!
# `firstpathnode0`: the `ptn` rescan of `recover` (index 199 to 218)

```
for (i = 0; i < n; ++i) if (ptn[i] > level) ptn[i] = NAUTY_INFINITY;
```
compiled as a pointer loop: `rax = ptn`, `rcx = ptn + n - 1` (index 199 to 210), the body at
210 (`cmp (%rax),%ebx; jge; movl $INF,(%rax); lea 4(%rax),%rdx; cmp %rcx,%rax; jne 208`).

* `statics_ptn`: `ptn`'s cells out of `NautyStatics`, put back as `{st with ptn := q}`'s.
* `seg_rl`: one iteration on an array `q` (`reopen nautyInf level q i`).
* `rl_loop`: the iterations from `i` (`reopenK`'s fold).
* `rec_loop`: index 199 to 218, the statics becoming `reopenK level n st`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- Everything `NautyStatics` holds besides `ptn`'s cells. -/
def PtnQ {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆
    ((CellsAt 4 S.lab (arrInt st.lab) n ⋆
      CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
      (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
      ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
      ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
      ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
      ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
      CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆
      AutosAt S.ws S.M S.capD st.autos ⋆
      SgAt S.g S.gl ctx) ⋆ (WorkAt S ⋆ TcChainAt S.M chain)))

theorem statics_ptn_eq {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain : List TcNode) (R : Mem 64 → Prop) :
    (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) ⋆ R =
    CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ (PtnQ S ctx st pre nsp chain ⋆ R) := by
  unfold ArraysAt PtnQ
  ac_rfl

/-- **`ptn`'s cells**, out of the statics. -/
theorem statics_ptn {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    SInv st ∧ S.Ok n ∧ m =⋆ CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ (PtnQ S ctx st pre nsp chain ⋆ R) := by
  unfold NautyStatics at h
  rw [sep_pure, sep_pure, statics_ptn_eq] at h
  exact h

/-- **`ptn`'s cells**, back into the statics as `{st with ptn := q}`'s. -/
theorem statics_ptn_back {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64} (q : Array Nat)
    (hi : SInv { st with ptn := q }) (hok : S.Ok n)
    (h : m =⋆ CellsAt 4 S.ptn (arrInt q) n ⋆ (PtnQ S ctx st pre nsp chain ⋆ R)) :
    m =⋆ NautyStatics S ctx { st with ptn := q } pre nsp chain ⋆ R := by
  unfold NautyStatics
  rw [sep_pure, sep_pure, statics_ptn_eq]
  exact ⟨hi, hok, h⟩

theorem cellAddr4_eq {p : BitVec 64} {i j : Nat} (hi : i < 2 ^ 30) (hj : j < 2 ^ 30) :
    (cellAddr 4 p i - cellAddr 4 p j == BitVec.zero 64) = decide (i = j) := by
  unfold cellAddr
  by_cases h : i = j
  · subst h; simp [BitVec.zero]
  · have hne : BitVec.ofNat 64 (4 * i) - BitVec.ofNat 64 (4 * j) ≠ 0#64 := by
      have hx : (BitVec.ofNat 64 (4 * i)).toNat = 4 * i := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hy : (BitVec.ofNat 64 (4 * j)).toNat = 4 * j := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      generalize BitVec.ofNat 64 (4 * i) = X at hx ⊢
      generalize BitVec.ofNat 64 (4 * j) = Y at hy ⊢
      bv_omega
    have e : p + BitVec.ofNat 64 (4 * i) - (p + BitVec.ofNat 64 (4 * j)) =
        BitVec.ofNat 64 (4 * i) - BitVec.ofNat 64 (4 * j) := by
      generalize BitVec.ofNat 64 (4 * i) = X; generalize BitVec.ofNat 64 (4 * j) = Y; bv_omega
    rw [e]
    simp only [h, decide_false, BitVec.zero, beq_eq_false_iff_ne]
    exact hne

section RL
attribute [local instance] chunk020_layout

theorem reopen_arrInt {q : Array Nat} {i level : Nat} (hqs : i < q.size) :
    arrInt (NautyVerified.Spec.reopen nautyInf level q i) =
      if q[i]! > level then upd (arrInt q) i nautyInf else arrInt q := by
  unfold NautyVerified.Spec.reopen
  split
  · exact Track4.Sp.Fn.Breakout.arrInt_set q hqs _
  · rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The test and the store (index 210 to 214). -/
theorem seg_rl_a (s : MachineData) (p : BitVec 64) (q : Array Nat) (n i level : Nat)
    (F : Mem 64 → Prop) (hi : i < n) (hqv : q[i]! < 2 ^ 31) (hqs : i < q.size)
    (hl : level < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = cellAddr 4 p i)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ CellsAt 4 p (arrInt q) n ⋆ F) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 214 ∧ t.data.regs = s.regs ∧ t.data.df = s.df ∧
      t.data.dmem =⋆ CellsAt 4 p (arrInt (NautyVerified.Spec.reopen nautyInf level q i)) n ⋆ F)
      ⟨s, chunk020.toExecutable.addrOf 210⟩ := by
  obtain ⟨F1, h1⟩ := CellsAt.load hm hi
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at h1 (by rw [← hrax]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  have eq : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt q i))) = BitVec.ofNat 32 q[i]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact BitVec.ofInt_natCast _ _
  have hd1 : d1 = BitVec.ofNat 32 level - BitVec.ofNat 32 q[i]! := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', e2, eq]
  clear_value d1
  subst hd1
  have hlv : (BitVec.ofNat 32 level).toInt = (level : Int) := toInt_ofNat32 hl
  have hqi : (BitVec.ofNat 32 q[i]!).toInt = (q[i]! : Int) := toInt_ofNat32 hqv
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hge : (sf.sf == sf.of) = decide ((q[i]! : Int) ≤ (level : Int)) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [e2, eq, cond_ge32, hlv, hqi]
  clear_value fl1
  sym =>
  kstep 1
  tactic =>
  by_cases hc : q[i]! ≤ level
  · have hc' : decide ((q[i]! : Int) ≤ (level : Int)) = true := by
      simp only [decide_eq_true_eq]; omega
    rw [hc'] at hge
    simp only [hge, ↓reduceIte]
    refine .done _ ⟨rfl, rfl, rfl, ?_⟩
    rw [reopen_arrInt hqs, if_neg (by omega)]; exact hm
  · have hc' : decide ((q[i]! : Int) ≤ (level : Int)) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hc'] at hge
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      exact sep_at h1 (by rw [← hrax]; daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hm2 : dm1 =⋆ CellsAt 4 p (upd (arrInt q) i nautyInf) n ⋆ F := by
      rw [← hA]
      refine storeInt_val (v' := ((nautyInf : Nat) : Int)) (by decide) ?_
      exact store_at (by rw [← hrax]; daddr) (CellsAt.store hm hi _)
    refine .done _ ⟨rfl, rfl, rfl, ?_⟩
    rw [reopen_arrInt hqs, if_pos (by omega)]; exact hm2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The step to the next cell (index 214 to 218 or 210). -/
theorem seg_rl_b (s : MachineData) (p : BitVec 64) (n i : Nat) (hi : i < n) (hn : n < 2 ^ 30)
    (hrax : s.regs.rax.toBitVec = cellAddr 4 p i)
    (hrcx : s.regs.rcx.toBitVec = cellAddr 4 p (n - 1)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf (if i + 1 = n then 218 else 210) ∧
      (i + 1 < n → t.data.regs.rax.toBitVec = cellAddr 4 p (i + 1)) ∧
      t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.dmem = s.dmem)
      ⟨s, chunk020.toExecutable.addrOf 214⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i d1 fl1
  have hd1 : d1 = cellAddr 4 p i - cellAddr 4 p (n - 1) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', Track4.Sp.Fn.ofNat_toNat_u64,
      hrax, hrcx]
  clear_value d1
  subst hd1
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = decide (i = n - 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    exact cellAddr4_eq (by omega) (by omega)
  clear_value fl1
  sym =>
  kstep 1
  tactic =>
  by_cases hc : i + 1 = n
  · rw [show decide (i = n - 1) = true by simp only [decide_eq_true_eq]; omega] at hz
    simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨by rw [if_pos hc], fun h => absurd hc (by omega), rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  · rw [show decide (i = n - 1) = false by simp only [decide_eq_false_iff_not]; omega] at hz
    simp only [hz, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨by rw [if_neg hc], fun _ => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', Track4.Sp.Fn.ofNat_toNat_u64,
      hrax, address_size, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64, BitVec.add_zero]
    unfold cellAddr
    rw [show Int64.toInt 4 = 4 from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

/-- **One iteration** of the rescan (index 210 to 210 or 218). -/
theorem seg_rl (s : MachineData) (p : BitVec 64) (q : Array Nat) (n i level : Nat)
    (F : Mem 64 → Prop) (hi : i < n) (hn : n < 2 ^ 30) (hqv : q[i]! < 2 ^ 31) (hqs : i < q.size)
    (hl : level < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = cellAddr 4 p i)
    (hrcx : s.regs.rcx.toBitVec = cellAddr 4 p (n - 1))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ CellsAt 4 p (arrInt q) n ⋆ F) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf (if i + 1 = n then 218 else 210) ∧
      (i + 1 < n → t.data.regs.rax.toBitVec = cellAddr 4 p (i + 1)) ∧
      t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ CellsAt 4 p (arrInt (NautyVerified.Spec.reopen nautyInf level q i)) n ⋆ F)
      ⟨s, chunk020.toExecutable.addrOf 210⟩ :=
  eventually_trans _ _ _ _ (seg_rl_a s p q n i level F hi hqv hqs hl hrax hrbx hm)
    fun ⟨t, pc⟩ ⟨hpc, hr, hdf, hm1⟩ => by
      simp only at hpc hr hdf hm1
      subst hpc
      refine eventually_weaken _ _ _ _ (fun ⟨u, pc'⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ =>
        ⟨h1, h2, by rw [h3, hr], by rw [h4, hr], by rw [h5, hdf], by rw [h6, hr], by rw [h7, hr],
          by rw [h8, hr], by rw [h9, hr], by rw [h10, hr], by rw [h11, hr], by rw [h12]; exact hm1⟩)
        (seg_rl_b t p n i hi hn (by rw [hr]; exact hrax) (by rw [hr]; exact hrcx))

/-- **The rescan's iterations** from `i` to the end (index 210 to 218). -/
theorem rl_loop (p : BitVec 64) (q0 : Array Nat) (n level : Nat) (F : Mem 64 → Prop)
    (hn : n < 2 ^ 30) (hl : level < 2 ^ 31) (hs : q0.size = n)
    (hv : ∀ j < n, q0[j]! ≤ n + 1 ∨ q0[j]! = nautyInf) :
    ∀ (k i : Nat) (s : MachineData), i + k + 1 = n →
      s.regs.rax.toBitVec = cellAddr 4 p i →
      s.regs.rcx.toBitVec = cellAddr 4 p (n - 1) →
      s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
      (s.dmem =⋆ CellsAt 4 p (arrInt ((List.range i).foldl (NautyVerified.Spec.reopen nautyInf level) q0)) n ⋆ F) →
      Eventually (step1 chunk020.toExecutable) (fun t =>
        t.pc = chunk020.toExecutable.addrOf 218 ∧
        t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
        t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
        t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
        t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
        t.data.dmem =⋆ CellsAt 4 p
          (arrInt ((List.range n).foldl (NautyVerified.Spec.reopen nautyInf level) q0)) n ⋆ F)
        ⟨s, chunk020.toExecutable.addrOf 210⟩
  | k, i, s, hk, hrax, hrcx, hrbx, hm => by
    obtain ⟨hsz, hvv⟩ := NautyVerified.Spec.reopen_fold (inf := nautyInf) (level := level) hs hv i
    have hqv : ((List.range i).foldl (NautyVerified.Spec.reopen nautyInf level) q0)[i]! < 2 ^ 31 := by
      rcases hvv i (by omega) with h | h
      · exact Nat.lt_of_le_of_lt h (by omega)
      · rw [h]; decide
    refine eventually_trans _ _ _ _ (seg_rl s p _ n i level F (by omega) hn hqv (by omega) hl hrax hrcx
      hrbx hm) fun ⟨t, pc⟩ ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ => ?_
    simp only at hpc h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    rw [← Track4SpSweep.reopen_succ] at h12
    subst hpc
    match k, hk with
    | 0, hk =>
      rw [if_pos (by omega)]
      refine .done _ ⟨rfl, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
      rw [show n = i + 1 by omega] at h12 ⊢
      exact h12
    | k' + 1, hk =>
      rw [if_neg (by omega)]
      refine eventually_weaken _ _ _ _ (fun ⟨u, pc'⟩ ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ =>
        ⟨g1, by rw [g2, h4], by rw [g3, h5], by rw [g4, h6], by rw [g5, h7], by rw [g6, h8],
          by rw [g7, h9], by rw [g8, h10], by rw [g9, h11], g10⟩)
        (rl_loop p q0 n level F hn hl hs hv k' (i + 1) t (by omega) (h2 (by omega))
          (by rw [h3]; exact hrcx) (by rw [h6]; exact hrbx) h12)

theorem c20a201 : chunk020.toExecutable.addrOf 201 = 0x40332a := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Into the rescan** (index 199 to 210): `rax = ptn`, `rcx = ptn + 4 (n - 1)`. -/
theorem seg_r0 (s : MachineData) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (Y : Mem 64 → Prop)
    (hr14 : s.regs.r14.toBitVec = S.ptn)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 210 ∧
      t.data.regs.rax.toBitVec = cellAddr 4 S.ptn 0 ∧
      t.data.regs.rcx.toBitVec = cellAddr 4 S.ptn (n - 1) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.dmem = s.dmem)
      ⟨s, chunk020.toExecutable.addrOf 199⟩ := by
  have hS := (NautyStatics.open hm).2.1
  have hn0 := hS.n0
  have hnl := hS.nlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .n
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a201]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i z af
  have en : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width NautyF.n)
      (bssOf S n st nsp (chainHead chain) fr1 NautyF.n))) = BitVec.ofNat 32 n := by
    rw [show nautyR.width NautyF.n = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr1 NautyF.n = (n : Int) from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  have hz : z = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [en, BitVec.and_self, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32]
  clear_value z; subst hz
  have h0 : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    intro e; have := congrArg BitVec.toNat e; simp at this; omega
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [h0, hmsb, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  simp only [ite_False']
  sym =>
  kstep 4
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [cellAddr, Nat.mul_zero, BitVec.add_zero]; exact hr14
  · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64, BitVec.add_zero, Track4.Sp.Fn.ofNat_toNat_shr0', hr14,
      cellAddr]
    have e1 : BitVec.ofNat 32 n - 1#32 = BitVec.ofNat 32 (n - 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have e2 : (BitVec.setWidth 64 (BitVec.ofNat 32 (n - 1))).toNat = n - 1 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have e3 : ((n - 1 : Nat) : Int) * 4 = ((4 * (n - 1) : Nat) : Int) := by omega
    simp only [en, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32, e1,
      Track4.Sp.Fn.ofNat_toNat_shr0']
    have e4 : (BitVec.setWidth 64 (BitVec.ofNat 32 (n - 1))).toInt = ((n - 1 : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [e2]; omega), e2]
    rw [e4]
    have e5 : ∀ c : Int, c = 4 → S.ptn + BitVec.ofInt 64 (((n - 1 : Nat) : Int) * c) +
        BitVec.ofInt 64 (Int64.toInt 0) = S.ptn + BitVec.ofNat 64 (4 * (n - 1)) := by
      rintro c rfl
      rw [show ((n - 1 : Nat) : Int) * 4 = ((4 * (n - 1) : Nat) : Int) by omega, BitVec.ofInt_natCast,
        show Int64.toInt 0 = 0 from rfl, Track4.Sp.Fn.ofInt_zero64, BitVec.add_zero]
    exact e5 _ rfl

/-- **The rescan** (index 199 to 218): the statics hold `reopenK level n st`
(`recoverPtn nautyInf level st`, `NautyVerified.Spec.recoverPtn_eq`). -/
theorem rec_loop (s : MachineData) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (Y : Mem 64 → Prop) (level : Nat)
    (h1 : 1 ≤ level) (hl : level < 2 ^ 31)
    (hr14 : s.regs.r14.toBitVec = S.ptn)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 218 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ NautyStatics S ctx (Track4SpSweep.reopenK level n st) pre nsp chain ⋆ Y)
      ⟨s, chunk020.toExecutable.addrOf 199⟩ := by
  obtain ⟨hsi, hS, hm1⟩ := statics_ptn hm
  have hnl := hS.nlt
  have hn0 := hS.n0
  refine eventually_trans _ _ _ _ (seg_r0 s S ctx st pre nsp chain Y hr14 hm)
    fun ⟨t, pc⟩ ⟨hpc, hax, hcx, g1, g2, g3, g4, g5, g6, g7, g8, gm⟩ => ?_
  simp only at hpc hax hcx g1 g2 g3 g4 g5 g6 g7 g8 gm
  subst hpc
  refine eventually_weaken _ _ _ _ (fun ⟨u, pc'⟩ ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, fm⟩ =>
    ⟨f1, by rw [f2, g1], by rw [f3, g2], by rw [f4, g3], by rw [f5, g4], by rw [f6, g5],
      by rw [f7, g6], by rw [f8, g7], by rw [f9, g8],
      statics_ptn_back _ (Track4SpSweep.SInv.reopenK hsi h1 n) hS fm⟩)
    (rl_loop S.ptn st.ptn n level _ (by omega) hl hsi.ptnSize hsi.ptnVals (n - 1) 0 t (by omega)
      hax hcx (by rw [g3]; exact hrbx) (by rw [gm]; exact hm1))

end RL

end Track4.Sp.Search.Firstpath
