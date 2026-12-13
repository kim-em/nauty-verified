import Track4.Fn.Search.Othernode.LeafAutoD

/-!
# `othernode0`: the exits of the automorphism leaves (chunk-level)

* `oseg_a806` (`L402ee1`, 806): `eax = gca_first` and to `L402578` (214) if
  `orbits[cosetindex] < cosetindex`; otherwise `eax = gca_canon` and to `L40267c` (287) if
  `gca_canon ≠ gca_first`, else to 214.
* `oseg_a840` (`L402f7e`, 840, the orbits did not change): `eax = gca_canon`, to 287 if
  `gca_canon ≠ gca_first`, else to 214.
* `oseg_a509` (509): `eax = gca_first`, to 214.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (fp_conv ofInt_ptr)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- The exit of an `autoCanon` leaf that changed the orbits. -/
def oexA {n : Nat} (st : Search n) : Nat :=
  if st.orbits[st.cosetindex]! < st.cosetindex then st.gcaFirst else st.gcaCanon

/-- Its pc: `L402578` (214) unless `gca_canon ≠ gca_first` is returned (287). -/
noncomputable def opcA {n : Nat} (st : Search n) : Int64 :=
  letI := chunk019_layout
  if st.orbits[st.cosetindex]! < st.cosetindex then chunk019.toExecutable.addrOf 214
  else if st.gcaCanon = st.gcaFirst then chunk019.toExecutable.addrOf 214
  else chunk019.toExecutable.addrOf 287

/-- The orbits as cells, from the statics. -/
theorem orbits_cells {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n}
    {nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st false nsp chain ⋆ R) :
    ∃ F, m =⋆ CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ F := by
  obtain ⟨-, -, fr, W, h'⟩ := oav_iff.1 h
  unfold OAV at h'
  exact ⟨nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (StatsAt S.stats st false ⋆
    (CellsAt 4 S.lab (arrInt st.lab) n ⋆
    (CellsAt 4 S.pFL (arrInt st.firstlab) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
    (CellsAt 4 S.pWP W n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
    (NautilAt ⋆ GraphAt S.g S.M S.gw ctx.g))))))) ⋆ (OKeep S st chain ⋆ R),
    fp_conv (by ac_rfl) h'⟩

theorem oload32 (x : Nat) (hx : x < 2 ^ 31) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (x : Int))) = BitVec.ofNat 32 x :=
  Track4.IO.ofInt_cell4 x

private theorem fsw6 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `L402ee1` (806): the exit of an `autoCanon` leaf whose orbits changed. -/
theorem oseg_a806 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (hci : st.cosetindex < n)
    (hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = opcA st ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (oexA st) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 806⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hok := (NautyStatics.open hm).2.1
  have hnl := hok.nlt
  have hsc := hsi.scalars
  have hob := hsi.orbitsSmall _ hci
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .gcaFirst
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .cosetindex
  obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm .orbits
  obtain ⟨fr4, F4, h4⟩ := NautyStatics.load hm .gcaCanon
  obtain ⟨F5, h5⟩ := orbits_cells hm
  obtain ⟨F6, h6⟩ := CellsAt.load h5 (i := st.cosetindex) hci
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .gcaFirst)
      (bssOf S n st nsp (chainHead chain) fr1 .gcaFirst))) = BitVec.ofNat 32 st.gcaFirst :=
    oload32 _ (by omega)
  have hv2 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .cosetindex)
      (bssOf S n st nsp (chainHead chain) fr2 .cosetindex)))) = BitVec.ofNat 64 st.cosetindex :=
    osc_sext _ (by omega)
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .orbits)
      (bssOf S n st nsp (chainHead chain) fr3 .orbits))) = S.orbits := by
    rw [show nautyR.width .orbits = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  have hv4 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .gcaCanon)
      (bssOf S n st nsp (chainHead chain) fr4 .gcaCanon))) = BitVec.ofNat 32 st.gcaCanon :=
    oload32 _ (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a808]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a809]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv2]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a810]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv3]
  have hob' : st.orbits[st.cosetindex]! < 2 ^ 31 := by omega
  have hv6 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt st.orbits st.cosetindex))) =
      BitVec.ofNat 32 st.orbits[st.cosetindex]! := oload32 _ hob'
  have hci32 : BitVec.ofNat 32 (BitVec.ofNat 64 st.cosetindex).toNat =
      BitVec.ofNat 32 st.cosetindex := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hci32' : BitVec.setWidth 32 (BitVec.ofNat 64 st.cosetindex) =
      BitVec.ofNat 32 st.cosetindex := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hv2n : (BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes
      (nautyR.width .cosetindex) (bssOf S n st nsp (chainHead chain) fr2 .cosetindex))))).toNat =
      st.cosetindex := by
    rw [hv2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at h6 ?_
    simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, hv2, bsc1, bsc4]
    bcaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hcnd : (!fl.zf && (fl.sf == fl.of)) = decide (st.orbits[st.cosetindex]! < st.cosetindex) := by
    simp (config := { zetaDelta := true }) only [hv6, hci32, hci32', Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, fsw6]
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd]
  by_cases hq' : st.orbits[st.cosetindex]! < st.cosetindex
  case neg =>
    simp only [hq', decide_false, Bool.false_eq_true, ↓reduceIte, ite_false]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c19a814]
      exact sep_at h4 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [hv4]
    sym =>
    kstep 1
    tactic =>
    rename_i d2 fl2
    have hz : fl2.zf = decide (st.gcaCanon = st.gcaFirst) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, fsw6]
      exact eq32n (by omega) (by omega)
    clear_value d2 fl2
    sym =>
    kstep 1
    tactic =>
    simp only [hz]
    by_cases hg : st.gcaCanon = st.gcaFirst
    · simp only [hg, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      sym =>
      kstep 1
      tactic =>
      exact .done _ ⟨by simp [opcA, hq', hg], rfl, by simp [oexA, hq', hg], rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩
    · simp only [hg, decide_false, Bool.not_false, ite_true, ite_false]
      exact .done _ ⟨by simp [opcA, hq', hg], rfl, by simp [oexA, hq'], rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩
  case pos =>
    simp only [hq', decide_true, ↓reduceIte, ite_true]
    exact .done _ ⟨by simp [opcA, hq'], rfl,
      by simp [oexA, hq'] <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega),
      rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402e04` (755 to 760): `rax = stats`, `maxlevel := level` if `level > maxlevel`. -/
theorem oseg_a755 (s : MachineData) (bs : NautyF → Int) (sb : BitVec 64) (sf : StatsF → Int)
    (R : Mem 64 → Prop) (level ml : Nat) (hl : level < 2 ^ 31) (hml : ml < 2 ^ 31)
    (hbs : bs .stats = ptr sb) (hsf : sf .maxlevel = ml)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At sf ⋆ R)) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 760 ∧
      (t.data.dmem =⋆ nautyR.At bs ⋆ ((statsR sb).At
        (if level > ml then setF sf .maxlevel level else sf) ⋆ R)) ∧
      t.data.regs.rax.toBitVec = sb ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdi = s.regs.rdi ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 755⟩ := by
  have h1 := nautyR.load hm .stats
  have hm' : s.dmem =⋆ (statsR sb).At sf ⋆ (nautyR.At bs ⋆ R) := fp_conv (by ac_rfl) hm
  have h2 := (statsR sb).load hm' .maxlevel
  have h2' : s.dmem =⋆ Eq ((Int.toBytes 4 (ml : Int)).At (sb + 0x28#64)) ⋆
      ((statsR sb).rest sf .maxlevel ⋆ (nautyR.At bs ⋆ R)) := by
    rw [← hsf]; exact h2
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [show s.regs.rbx.toNat = s.regs.rbx.toBitVec.toNat from rfl]; bv_omega
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats) (bs .stats))) = sb := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8, hbs]; exact ofInt_ptr _
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a757]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2' (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hle : (fl.sf != fl.of || fl.zf) = decide (level ≤ ml) := by
    simp (config := { zetaDelta := true }) only [hb32, Track4.IO.ofInt_cell4]
    exact cmp_le32n (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hle]
  by_cases hq : level ≤ ml
  · simp only [hq, decide_true, ite_true]
    rw [if_neg (by omega)]
    exact .done _ ⟨by simp, hm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  · simp only [hq, decide_false, Bool.false_eq_true, ite_false]
    rw [if_pos (by omega)]
    sym =>
    kstep 1
    case h_mem => tactic => exact sep_at h2' (by daddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hv : Int.toBytes 4 (BitVec.ofNat 32 s.regs.rbx.toNat).toInt =
        Int.toBytes 4 ((level : Nat) : Int) := by
      rw [toBytes_toInt (n := 4) (BitVec.ofNat 32 s.regs.rbx.toNat)]
      rw [show (BitVec.ofNat (8 * 4) s.regs.rbx.toNat) = BitVec.ofNat 32 level from hb32,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine .done _ ⟨by simp, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
    exact fp_conv (by ac_rfl) (store_at (a' := sb + 0x28#64) (by daddr)
      (store_bytes hv ((statsR sb).store hm' .maxlevel _)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402f7e` (840): `eax = gca_canon`; to 287 if `gca_canon ≠ gca_first`, else to 214. -/
theorem oseg_a840 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if st.gcaCanon = st.gcaFirst then chunk019.toExecutable.addrOf 214
        else chunk019.toExecutable.addrOf 287) ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 st.gcaCanon ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 840⟩ := by
  have hsc := (NautyStatics.open hm).1.scalars
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .gcaCanon
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .gcaFirst
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .gcaCanon)
      (bssOf S n st nsp (chainHead chain) fr1 .gcaCanon))) = BitVec.ofNat 32 st.gcaCanon :=
    oload32 _ (by omega)
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .gcaFirst)
      (bssOf S n st nsp (chainHead chain) fr2 .gcaFirst))) = BitVec.ofNat 32 st.gcaFirst :=
    oload32 _ (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a842]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a843]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hz : fl.zf = decide (st.gcaCanon = st.gcaFirst) := by
    simp (config := { zetaDelta := true }) only [hv2, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, fsw6, Track4.IO.ofInt_cell4]
    exact eq32n (a := st.gcaCanon) (c := st.gcaFirst) (by omega) (by omega)
  clear_value d fl
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases hq : st.gcaCanon = st.gcaFirst
  · simp only [hq, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨by simp, rfl, by simp [hq], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hq, decide_false, Bool.not_false, ite_true, ite_false]
    exact .done _ ⟨rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 509 (`L4029fa`'s load): `eax = gca_first`, to 214. -/
theorem oseg_a509 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (R : Mem 64 → Prop) (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 214 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 st.gcaFirst ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 509⟩ := by
  have hsc := (NautyStatics.open hm).1.scalars
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .gcaFirst
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .gcaFirst)
      (bssOf S n st nsp (chainHead chain) fr2 .gcaFirst))) = BitVec.ofNat 32 st.gcaFirst :=
    oload32 _ (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a510]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv2]
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨by simp, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end C

end Track4.Search.Othernode
