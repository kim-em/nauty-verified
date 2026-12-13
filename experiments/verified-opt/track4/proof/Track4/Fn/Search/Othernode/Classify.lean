import Track4.Fn.Search.Othernode.Target
import Track4.Fn.Search.Othernode.Rip3
import Track4.Fn.Search.Firstpath.Choose2

/-!
# `othernode0`: the classification tests (`processnode`'s entry, index 109 / 442)

* `oseg_c0` (`L4023a3`, 109): `comp_canon < 0` goes to the bad leaf `L4025d0` (240), otherwise
  on to the `numcells == n` test (113).
* `oseg_cn` (113) and `oseg_cn'` (443): `cmp %r8d, n; jne L402690`: to the internal path
  `L402690` (292) if `numcells ≠ n`, else on (115 / 445).
* `ostats_load`, `ostats_store`: a `statsblk` member as a load and a store.
* `oseg_bad` (`L4025d0`, 240 to `L4025e4`, 248): `maxlevel` and `numbadleaves`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv ofInt_ptr)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

/-! ## The `statsblk` members -/

section stats
variable {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} {pre nsp : Bool}
  {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}

theorem ostats_load (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) (f : StatsF) :
    ∃ fr F, m =⋆ Eq ((Int.toBytes ((statsR S.stats).width f) (statsOf st pre fr f)).At
      ((statsR S.stats).addr f)) ⋆ F := by
  obtain ⟨_, _, fr, h'⟩ := NautyStatics.open h
  have e : (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (NautyRest S ctx st pre chain ⋆ R)) =
      (StatsAt S.stats st pre ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
        ((ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)) ⋆ R))) := by
    unfold NautyRest; ac_rfl
  rw [e] at h'
  exact StatsAt.load h' f

/-- A store to the `statsblk` member `f` giving `st'`, which has the same statics and arrays. -/
theorem ostats_store (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) (f : StatsF) (v : Int)
    {st' : Search n} (hi : SInv st')
    (hb : bssOf S n st' nsp (chainHead chain) = bssOf S n st nsp (chainHead chain))
    (ha : ArraysAt S ctx st' = ArraysAt S ctx st)
    (hs : ∀ fr, ∃ fr', setF (statsOf st pre fr) f v = statsOf st' pre fr') :
    m.storeInt ((statsR S.stats).addr f) ((statsR S.stats).width f) v =⋆
      NautyStatics S ctx st' pre nsp chain ⋆ R := by
  obtain ⟨_, hok, fr, h'⟩ := NautyStatics.open h
  have e : (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (NautyRest S ctx st pre chain ⋆ R)) =
      (StatsAt S.stats st pre ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
        ((ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)) ⋆ R))) := by
    unfold NautyRest; ac_rfl
  rw [e] at h'
  have hs' := StatsAt.store (st' := st') (pre' := pre) h' f v hs
  refine NautyStatics.close (fr := fr) hi hok ?_
  have e3 : (StatsAt S.stats st' pre ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      ((ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)) ⋆ R))) =
      (nautyR.At (bssOf S n st' nsp (chainHead chain) fr) ⋆
        (NautyRest S ctx st' pre chain ⋆ R)) := by
    rw [hb]; unfold NautyRest; rw [ha]; ac_rfl
  rw [← e3]; exact hs'

end stats

/-- A store depends only on the bytes of the stored value. -/
theorem store_bytes {m : Mem 64} {a : BitVec 64} {k : Nat} {v v' : Int} {Q : Mem 64 → Prop}
    (hv : Int.toBytes k v = Int.toBytes k v') (H : m.storeInt a k v' =⋆ Q) : m.storeInt a k v =⋆ Q := by
  unfold Mem.storeInt at H ⊢; rw [hv]; exact H

/-- `numbadleaves += 1` in the statics. -/
theorem ostats_nbl {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    (∃ F, m =⋆ Eq ((Int.toBytes 8 (st.numbadleaves : Int)).At (S.stats + 0x20#64)) ⋆ F) ∧
    ∀ v : Int, Int.toBytes 8 v = Int.toBytes 8 ((st.numbadleaves + 1 : Nat) : Int) →
      m.storeInt (S.stats + 0x20#64) 8 v =⋆
        NautyStatics S ctx { st with numbadleaves := st.numbadleaves + 1 } pre nsp chain ⋆ R := by
  have hi := (NautyStatics.open h).1
  refine ⟨?_, fun v hv => ?_⟩
  · obtain ⟨fr, F, hF⟩ := ostats_load h .numbadleaves
    exact ⟨F, hF⟩
  · exact store_bytes hv (ostats_store h .numbadleaves _ { hi with } rfl rfl
      (fun fr => ⟨fr, by funext g; cases g <;> rfl⟩))

/-- `cmp b, a; jle` on naturals below `2 ^ 31`: `a ≤ b`. -/
theorem cmp_le32n {a c : Nat} (ha : a < 2 ^ 31) (hc : c < 2 ^ 31) :
    (((BitVec.ofNat 32 a - BitVec.ofNat 32 c).msb != ((BitVec.ofNat 32 a - BitVec.ofNat 32 c).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 c).toInt)) ||
      (BitVec.ofNat 32 a - BitVec.ofNat 32 c) == BitVec.zero 32) = decide (a ≤ c) := by
  rw [cond_le32]
  have e : ∀ x : Nat, x < 2 ^ 31 → (BitVec.ofNat 32 x).toInt = x := fun x hx => by
    rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega
  rw [e a ha, e c hc]; simp

/-! ## The bad leaf's counters (pure) -/

/-- `leafExit .bad`'s counters: `maxlevel` (if `level` is deeper) and `numbadleaves`. -/
def obadSt {n : Nat} (level : Nat) (st : Search n) : Search n :=
  let st := if level > st.maxlevel then { st with maxlevel := level } else st
  { st with numbadleaves := st.numbadleaves + 1 }

theorem leafExit_bad {n : Nat} (level : Nat) (st : Search n) :
    Hex.GraphIso.Nauty.leafExit .bad level st =
      Hex.GraphIso.Nauty.pruneReturn level (obadSt level st) := by
  unfold Hex.GraphIso.Nauty.leafExit obadSt
  by_cases h : level > st.maxlevel
  · simp only [h, Id.run]; rw [if_pos (by decide)]; rfl
  · simp [h, Id.run]; rfl

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4023a3` (109): to the bad leaf `L4025d0` (240) if `comp_canon < 0`, else to 113;
`ecx = comp_canon`. -/
theorem oseg_c0 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if st.compCanon < 0 then chunk019.toExecutable.addrOf 240
        else chunk019.toExecutable.addrOf 113) ∧
      t.data.dmem = s.dmem ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 st.compCanon ∧
      t.data.regs.rax = s.regs.rax ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 109⟩ := by
  have hsc := (NautyStatics.open hm).1.scalars
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .compCanon
  have hcc : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .compCanon)
      (bssOf S n st nsp (chainHead chain) fr1 .compCanon))) = BitVec.ofInt 32 st.compCanon := by
    rw [show nautyR.width .compCanon = 4 from rfl, Track4.ofInt_ofBytes_toBytes 32 4 rfl]; rfl
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a111]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h3 : st.compCanon = -1 ∨ st.compCanon = 0 ∨ st.compCanon = 1 := by omega
  rcases h3 with h | h | h
  · rw [h] at hcc
    simp only [hcc]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x.msb = true := by simp only [x]; decide
    clear_value x
    simp only [hx]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_True']
    exact .done _ ⟨by simp [h], rfl, rfl, rfl, by rw [h]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  · rw [h] at hcc
    simp only [hcc]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x.msb = false := by simp only [x]; decide
    clear_value x
    simp only [hx]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨by simp [h], rfl, rfl, rfl, by rw [h]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  · rw [h] at hcc
    simp only [hcc]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x.msb = false := by simp only [x]; decide
    clear_value x
    simp only [hx]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨by simp [h], rfl, rfl, rfl, by rw [h]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `cmp %r8d, n; jne L402690` at 113 (`k = 113`, on to `L4023be`, 115) or at 443
(`k = 443`, on to 445): to the internal path `L402690` (292) if `numcells ≠ n`. -/
theorem oseg_cn (k : Nat) (hk : k = 113 ∨ k = 443) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (nc : Nat) (hnc : nc ≤ n)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 nc)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if nc = n then chunk019.toExecutable.addrOf (k + 2)
        else chunk019.toExecutable.addrOf 292) ∧
      t.data.dmem = s.dmem ∧ t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rax = s.regs.rax ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf k⟩ := by
  have hnl := (NautyStatics.open hm).2.1.nlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .n
  have hb32 : BitVec.ofNat 32 s.regs.r8.toNat = BitVec.ofNat 32 nc := by
    rw [show s.regs.r8.toNat = s.regs.r8.toBitVec.toNat from rfl]; bv_omega
  rcases hk with rfl | rfl
  · sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a114]
      exact sep_at h1 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i d _
    have hz : (d == BitVec.zero 32) = decide (n = nc) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hb32, show nautyR.width .n = 4 from rfl,
        show bssOf S n st nsp (chainHead chain) fr1 .n = ((n : Nat) : Int) from rfl,
        Track4.IO.ofInt_cell4]
      exact eq32n (by omega) (by omega)
    clear_value d
    sym =>
    kstep 1
    tactic =>
    simp only [hz]
    by_cases hq : nc = n
    · simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩
    · simp only [Ne.symm hq, hq, decide_false, Bool.not_false, ite_true, ite_false]
      exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩
  · sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a444]
      exact sep_at h1 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i d _
    have hz : (d == BitVec.zero 32) = decide (n = nc) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hb32, show nautyR.width .n = 4 from rfl,
        show bssOf S n st nsp (chainHead chain) fr1 .n = ((n : Nat) : Int) from rfl,
        Track4.IO.ofInt_cell4]
      exact eq32n (by omega) (by omega)
    clear_value d
    sym =>
    kstep 1
    tactic =>
    simp only [hz]
    by_cases hq : nc = n
    · simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩
    · simp only [Ne.symm hq, hq, decide_false, Bool.not_false, ite_true, ite_false]
      exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The bad leaf `L4025d0` (240 to `L4025e4`, 248): `maxlevel` and `numbadleaves`
(`obadSt`). -/
theorem oseg_bad (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (level : Nat) (hln : level ≤ n)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 248 ∧
      (t.data.dmem =⋆ NautyStatics S ctx (obadSt level st) false nsp chain ⋆ R) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 240⟩ := by
  have hi := (NautyStatics.open hm).1
  have hnl := (NautyStatics.open hm).2.1.nlt
  have hml := hi.maxlevelLe
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .stats
  obtain ⟨fr2, F2, h2⟩ := ostats_load hm .maxlevel
  have h2' : s.dmem =⋆ Eq ((Int.toBytes 4 (st.maxlevel : Int)).At (S.stats + 0x28#64)) ⋆ F2 := h2
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a242]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats)
      (bssOf S n st nsp (chainHead chain) fr1 .stats))) = S.stats := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2' (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hle : (fl.sf != fl.of || fl.zf) = decide (level ≤ st.maxlevel) := by
    simp (config := { zetaDelta := true }) only [hb32, Track4.IO.ofInt_cell4]
    exact cmp_le32n (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hle]
  by_cases hq : level ≤ st.maxlevel
  · simp only [hq, decide_true, ite_true]
    obtain ⟨F3, h3⟩ := (ostats_nbl hm).1
    sym =>
    kstep 2
    case h_mem => tactic => exact sep_at h3 (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    case h_mem => tactic => exact sep_at h3 (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i v1 st1
    have hv1' : Int.toBytes 8 v1.toInt = Int.toBytes 8 ((st.numbadleaves + 1 : Nat) : Int) := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact Track4.Search.Firstpath.add_bytes8' _ _
    clear_value v1
    generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
    have hm2 : dm1 =⋆ NautyStatics S ctx (obadSt level st) false nsp chain ⋆ R := by
      rw [← hA, show obadSt level st = { st with numbadleaves := st.numbadleaves + 1 } by
        unfold obadSt; rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]]
      exact store_at (a' := S.stats + 0x20#64) (by daddr) ((ostats_nbl hm).2 _ hv1')
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, hm2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    sym =>
    kstep 2
    case h_mem => tactic => exact sep_at h2' (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hv : Int.toBytes 4 (BitVec.ofNat 32 s.regs.rbx.toNat).toInt = Int.toBytes 4 ((level : Nat) : Int) := by
      rw [toBytes_toInt (n := 4) (BitVec.ofNat 32 s.regs.rbx.toNat)]
      rw [show (BitVec.ofNat (8 * 4) s.regs.rbx.toNat) = BitVec.ofNat 32 level from hb32,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hm1 : dm1 =⋆ NautyStatics S ctx { st with maxlevel := level } false nsp chain ⋆ R := by
      rw [← hA]
      exact store_at (a' := S.stats + 0x28#64) (by daddr) (store_bytes hv
        (ostats_store hm .maxlevel _ { hi with maxlevelLe := hln } rfl rfl
          (fun fr => ⟨fr, by funext g; cases g <;> rfl⟩)))
    clear hA
    obtain ⟨F3, h3⟩ := (ostats_nbl hm1).1
    sym =>
    kstep 2
    case h_mem => tactic => exact sep_at h3 (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    case h_mem => tactic => exact sep_at h3 (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i v1 st1
    have hv1' : Int.toBytes 8 v1.toInt = Int.toBytes 8 ((st.numbadleaves + 1 : Nat) : Int) := by
      simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact Track4.Search.Firstpath.add_bytes8' _ _
    clear_value v1
    generalize hB : Mem.storeInt dm1 _ 8 _ = dm2
    have hm2 : dm2 =⋆ NautyStatics S ctx (obadSt level st) false nsp chain ⋆ R := by
      rw [← hB, show obadSt level st = { st with maxlevel := level, numbadleaves := st.numbadleaves + 1 } by
        unfold obadSt; rw [if_pos (by omega)]]
      exact store_at (a' := S.stats + 0x20#64) (by daddr) ((ostats_nbl hm1).2 _ hv1')
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, hm2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end C

end Track4.Search.Othernode
