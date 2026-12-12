import Track4.Fn.Search.Firstpath.Visit

/-!
# `firstpathnode0`: `L402fdf` to `doref`'s entry

`++stats->numnodes`, then `doref(g, lab, ptn, level, numcells, &numcells, &qinvar, workperm,
active, &refcode, dispatch.refine, invarproc, mininvarlevel, maxinvarlevel, invararg, digraph,
m, n)`: eleven pushes below an 8-byte pad, in the 96-byte area `E.a - 96` (twelve 8-byte cells,
`CellsAt 8 (E.a - 96) vs 12`, the pad cell 11).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense
open Hex.GraphIso.Nauty (Search)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- A store into the call area behind the statics. -/
theorem area_store {N W : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64} {vs : Nat → Int} {k i : Nat}
    (h : m =⋆ N ⋆ (CellsAt 8 p vs k ⋆ W)) (hi : i < k) (v : Int) :
    m.storeInt (cellAddr 8 p i) 8 v =⋆ N ⋆ (CellsAt 8 p (upd vs i v) k ⋆ W) := by
  rw [sep_comm_l] at h ⊢
  exact CellsAt.store h hi v

/-- `numnodes` as a load and a store. -/
theorem stats_numnodes {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    (∃ F, m =⋆ Eq ((Int.toBytes 8 (st.numnodes : Int)).At (S.stats + 0x18#64)) ⋆ F) ∧
    ∀ v : Int, Int.toBytes 8 v = Int.toBytes 8 ((st.numnodes + 1 : Nat) : Int) →
      m.storeInt (S.stats + 0x18#64) 8 v =⋆
        NautyStatics S ctx { st with numnodes := st.numnodes + 1 } pre nsp chain ⋆ R := by
  obtain ⟨hi, hok, fr, h'⟩ := NautyStatics.open h
  have e : (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (NautyRest S ctx st pre chain ⋆ R)) =
      (StatsAt S.stats st pre ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
        ((ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)) ⋆ R))) := by
    unfold NautyRest; ac_rfl
  rw [e] at h'
  refine ⟨?_, fun v hv => ?_⟩
  · obtain ⟨fr', F, hF⟩ := StatsAt.load h' .numnodes
    exact ⟨F, hF⟩
  · have hs := StatsAt.store (st' := { st with numnodes := st.numnodes + 1 }) (pre' := pre) h'
      .numnodes ((st.numnodes + 1 : Nat) : Int) (fun fr => ⟨fr, statsOf_setF_numnodes fr _⟩)
    have e2 : Mem.storeInt m (S.stats + 0x18#64) 8 v =
        Mem.storeInt m ((statsR S.stats).addr .numnodes) ((statsR S.stats).width .numnodes)
          ((st.numnodes + 1 : Nat) : Int) := by
      simp only [Mem.storeInt, hv]; rfl
    rw [e2]
    refine NautyStatics.close (fr := fr) { hi with } hok ?_
    have e3 : (StatsAt S.stats { st with numnodes := st.numnodes + 1 } pre ⋆
        (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
          ((ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)) ⋆ R))) =
        (nautyR.At (bssOf S n { st with numnodes := st.numnodes + 1 } nsp (chainHead chain) fr) ⋆
          (NautyRest S ctx { st with numnodes := st.numnodes + 1 } pre chain ⋆ R)) := by
      unfold NautyRest; ac_rfl
    rw [← e3]; exact hs

/-- The stack below the frame at the `doref` call, its 96-byte argument area first. -/
def DW (E : Env) (b : FP → Int) (d : Nat) (Y : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 8 (E.a - BitVec.ofNat 64 104) ⋆ (Reserve d (E.a - BitVec.ofNat 64 104) ⋆
    ((frameR E.a).At b ⋆ (Low E 96 d ⋆ Y)))

theorem body_area (E : Env) (b : FP → Int) (d : Nat) (h : 240 + d ≤ E.D) (hD : E.D < 2 ^ 64)
    {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} {pre nsp : Bool}
    {chain : List TcNode} {Y : Mem 64 → Prop} {s : MachineData}
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    ∃ vs, s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) vs 12 ⋆ DW E b d Y) := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  rw [body_call E 96 d (by omega) hD] at hm0
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hm0
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := h2
  obtain ⟨m5, m6, hu'', hd'', h5, h6⟩ := h4
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (E.a - BitVec.ofNat 64 96) 12 m5 (by decide) h5
  refine ⟨vs, ?_⟩
  have h' : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 (96 + 8)) ⋆
      (Reserve d (E.a - BitVec.ofNat 64 (96 + 8)) ⋆
        (CellsAt 8 (E.a - BitVec.ofNat 64 96) vs 12 ⋆ ((frameR E.a).At b ⋆
          (Low E 96 d ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y))))) :=
    ⟨m1, m2, hu, hd, h1, m3, m4, hu', hd', h3, m5, m6, hu'', hd'', hvs, h6⟩
  refine fp_conv ?_ h'
  unfold DW; ac_rfl

theorem bump_bytes (k : Nat) :
    Int.toBytes 8 (1#64 + BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (k : Int)))).toInt =
      Int.toBytes 8 ((k + 1 : Nat) : Int) := by
  rw [ofInt_bytes8, BitVec.ofInt_natCast]
  have e : 1#64 + BitVec.ofNat 64 k = BitVec.ofNat (8 * 8) (k + 1) := by
    rw [show k + 1 = 1 + k by omega, BitVec.ofNat_add]
  rw [e, ← Int.toBytes_emod 8 (BitVec.ofNat (8 * 8) (k + 1)).toInt, ← Int.toBytes_emod 8 ((k + 1 : Nat) : Int)]
  congr 1
  simp only [Int.take]
  rw [BitVec.toInt_eq_toNat_bmod, show (2 : Int) ^ (8 * 8) = ((2 ^ (8 * 8) : Nat) : Int) by
    rw [Int.natCast_pow]; rfl, Int.bmod_emod, BitVec.toNat_ofNat, Int.natCast_emod]
  simp

section D1
attribute [local instance] chunk020_layout

theorem c20a22 : chunk020.toExecutable.addrOf 22 = 0x402ff6 := by decide
theorem c20a26 : chunk020.toExecutable.addrOf 26 = 0x403007 := by decide
theorem c20a28 : chunk020.toExecutable.addrOf 28 = 0x40300e := by decide
theorem c20a30 : chunk020.toExecutable.addrOf 30 = 0x403015 := by decide
theorem c20a32 : chunk020.toExecutable.addrOf 32 = 0x40301c := by decide
theorem c20a34 : chunk020.toExecutable.addrOf 34 = 0x403023 := by decide
theorem c20a36 : chunk020.toExecutable.addrOf 36 = 0x40302a := by decide
theorem c20a38 : chunk020.toExecutable.addrOf 38 = 0x403031 := by decide
theorem c20a39 : chunk020.toExecutable.addrOf 39 = 0x403037 := by decide
theorem c20a42 : chunk020.toExecutable.addrOf 42 = 0x403046 := by decide
theorem c20a43 : chunk020.toExecutable.addrOf 43 = 0x40304c := by decide

theorem push32 (w : Nat) (x : Int) (hw : w = 4) : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 x ∧
    (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32
      (Int.ofBytes (Int.toBytes w x)))).toNat).toNat).toInt = c.toInt := by
  subst hw
  refine ⟨BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))), ?_,
    by simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  exact ofInt_ofBytes_toBytes 32 4 rfl x

/-- The registers `seg_d1a` sets, from the state `s` at `L402fdf`. -/
structure D1Regs (S : SLoc) (s t : MachineData) : Prop where
  rdi : t.regs.rdi.toBitVec = S.g
  rsi : t.regs.rsi = s.regs.r13
  rdx : t.regs.rdx = s.regs.r14
  rcx : t.regs.rcx.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbx.toNat)
  rbp : t.regs.rbp.toBitVec = BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rbx.toNat)
  rbx : t.regs.rbx = s.regs.rbx
  r12 : t.regs.r12 = s.regs.r12
  r13 : t.regs.r13 = s.regs.r13
  r14 : t.regs.r14 = s.regs.r14
  r15 : t.regs.r15 = s.regs.r15
  df : t.df = s.df

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402fdf` to index 33: `++numnodes`, the register arguments `g`, `lab`, `ptn`, `level`, and
the pushes of `n`, `m`, `digraph`, `invararg` (area cells 10 to 7). -/
theorem seg_d1a (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (d : Nat) (Y : Mem 64 → Prop) (vs : Nat → Int)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) vs 12 ⋆ DW E b d Y)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 33 ∧ t.data.regs.rsp.toBitVec = E.a - 40#64 ∧
      D1Regs S s t.data ∧
      ∃ vs' : Nat → Int, (∀ i, i < 7 → vs' i = vs i) ∧ vs' 11 = vs 11 ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 S.M ∧ vs' 9 = c.toInt) ∧
        (∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ vs' 10 = c.toInt) ∧
        (t.data.dmem =⋆ NautyStatics S ctx { st with numnodes := st.numnodes + 1 } pre nsp chain ⋆
          (CellsAt 8 (E.a - BitVec.ofNat 64 96) vs' 12 ⋆ DW E b d Y)))
      ⟨s, chunk020.toExecutable.addrOf 16⟩ := by
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm .stats
  obtain ⟨F2, h2⟩ := (stats_numnodes hm).1
  obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm .g
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats)
      (bssOf S n st nsp (chainHead chain) fr1 .stats))) = S.stats := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 3
  tactic =>
  rename_i rsp1 _
  have hr1 : rsp1 = E.a - 8#64 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', hrsp]; try rfl
  clear_value rsp1; subst hr1
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a22]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv3 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .g)
      (bssOf S n st nsp (chainHead chain) fr3 .g))) = S.g := by
    rw [show nautyR.width .g = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv3]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at h2 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vb _
  have hvb : vb = 1#64 + BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (st.numnodes : Int))) := rfl
  clear_value vb; subst hvb
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 : dm1 =⋆ NautyStatics S ctx { st with numnodes := st.numnodes + 1 } pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) vs 12 ⋆ DW E b d Y) := by
    rw [← hA]
    refine store_at (a' := S.stats + 0x18#64) (by daddr) ?_
    exact (stats_numnodes hm).2 _ (bump_bytes _)
  clear hA h1 h2 h3 hm
  -- `mov n,%eax; push %rax` (cell 10)
  obtain ⟨fr4, F4, h4⟩ := NautyStatics.load hm1 .n
  obtain ⟨G4, g4⟩ : ∃ G, dm1 =⋆ Eq ((Int.toBytes 8 (vs 10)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 10)) ⋆ G := by
    have h' := hm1; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a26]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 10 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact g4
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 10 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm1 _ 8 _ = dm2
  obtain ⟨v10, hm2, hv10⟩ : ∃ v, (dm2 =⋆ NautyStatics S ctx { st with numnodes := st.numnodes + 1 }
      pre nsp chain ⋆ (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd vs 10 v) 12 ⋆ DW E b d Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm1 (by decide) _, push32 _ _ rfl⟩
  clear hA h4 g4 hm1
  -- `mov m,%eax; push %rax` (cell 9)
  obtain ⟨_, _, hl9⟩ := NautyStatics.load hm2 .m
  obtain ⟨_, gs9⟩ : ∃ G, dm2 =⋆ Eq ((Int.toBytes 8 ((upd vs 10 v10) 9)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 9)) ⋆ G := by
    have h' := hm2; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a28]
    exact sep_at hl9 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 9 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs9
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 9 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm2 _ 8 _ = dm3
  obtain ⟨v9, hm3, hv9⟩ : ∃ v, (dm3 =⋆ NautyStatics S ctx { st with numnodes := st.numnodes + 1 } pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd (upd vs 10 v10) 9 v) 12 ⋆ DW E b d Y)) ∧
      ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 S.M ∧ v = c.toInt :=
    ⟨_, by rw [← hA]; exact area_store hm2 (by decide) _, push32 _ _ rfl⟩
  clear hA hl9 gs9 hm2
  -- `mov digraph,%eax; push %rax` (cell 8)
  obtain ⟨_, _, hl8⟩ := NautyStatics.load hm3 .digraph
  obtain ⟨_, gs8⟩ : ∃ G, dm3 =⋆ Eq ((Int.toBytes 8 ((upd (upd vs 10 v10) 9 v9) 8)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 8)) ⋆ G := by
    have h' := hm3; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a30]
    exact sep_at hl8 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 8 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs8
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 8 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm3 _ 8 _ = dm4
  obtain ⟨v8, hm4⟩ : ∃ v, (dm4 =⋆ NautyStatics S ctx { st with numnodes := st.numnodes + 1 } pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd (upd (upd vs 10 v10) 9 v9) 8 v) 12 ⋆ DW E b d Y)) :=
    ⟨_, by rw [← hA]; exact area_store hm3 (by decide) _⟩
  clear hA hl8 gs8 hm3
  -- `mov invararg,%eax; push %rax` (cell 7)
  obtain ⟨_, _, hl7⟩ := NautyStatics.load hm4 .invararg
  obtain ⟨_, gs7⟩ : ∃ G, dm4 =⋆ Eq ((Int.toBytes 8 ((upd (upd (upd vs 10 v10) 9 v9) 8 v8) 7)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 7)) ⋆ G := by
    have h' := hm4; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a32]
    exact sep_at hl7 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 7 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs7
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 7 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm4 _ 8 _ = dm5
  obtain ⟨v7, hm5⟩ : ∃ v, (dm5 =⋆ NautyStatics S ctx { st with numnodes := st.numnodes + 1 } pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd (upd (upd (upd vs 10 v10) 9 v9) 8 v8) 7 v) 12 ⋆ DW E b d Y)) :=
    ⟨_, by rw [← hA]; exact area_store hm4 (by decide) _⟩
  clear hA hl7 gs7 hm4
  obtain ⟨c9, hc9, hv9'⟩ := hv9
  obtain ⟨c10, hc10, hv10'⟩ := hv10
  refine .done _ ⟨rfl, by simp only [cellAddr]; bv_omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (upd (upd (upd (upd vs 10 v10) 9 v9) 8 v8) 7 v7), fun i hi => ?_, rfl, ⟨c9, hc9, hv9'⟩,
    ⟨c10, hc10, hv10'⟩, hm5⟩
  have : i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 := by omega
  simp [upd, this]

end D1


section D1b
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 33 to 39: the pushes of `maxinvarlevel`, `mininvarlevel`, `invarproc` and
`dispatch.refine` (area cells 6 to 3). -/
theorem seg_d1b (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (d : Nat) (Y : Mem 64 → Prop) (vs : Nat → Int)
    (hrsp : s.regs.rsp.toBitVec = E.a - 40#64)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) vs 12 ⋆ DW E b d Y)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 39 ∧ t.data.regs.rsp.toBitVec = E.a - 72#64 ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      ∃ vs' : Nat → Int, (∀ i, (i < 3 ∨ 7 ≤ i) → vs' i = vs i) ∧
        BitVec.ofInt 64 (vs' 4) = BitVec.ofInt 64 0 ∧
        BitVec.ofInt 64 (vs' 3) = BitVec.ofInt 64 S.refineFn ∧
        (t.data.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
          (CellsAt 8 (E.a - BitVec.ofNat 64 96) vs' 12 ⋆ DW E b d Y)))
      ⟨s, chunk020.toExecutable.addrOf 33⟩ := by
  -- `mov maxinvarlevel,%eax; push %rax` (cell 6)
  obtain ⟨_, _, hl6⟩ := NautyStatics.load hm .maxinvarlevel
  obtain ⟨_, gs6⟩ : ∃ G, s.dmem =⋆ Eq ((Int.toBytes 8 (vs 6)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 6)) ⋆ G := by
    have h' := hm; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a34]
    exact sep_at hl6 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 6 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs6
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 6 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  obtain ⟨v6, hm1⟩ : ∃ v, (dm1 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd vs 6 v) 12 ⋆ DW E b d Y)) :=
    ⟨_, by rw [← hA]; exact area_store hm (by decide) _⟩
  clear hA hl6 gs6 hm
  -- `mov mininvarlevel,%eax; push %rax` (cell 5)
  obtain ⟨_, _, hl5⟩ := NautyStatics.load hm1 .mininvarlevel
  obtain ⟨_, gs5⟩ : ∃ G, dm1 =⋆ Eq ((Int.toBytes 8 ((upd vs 6 v6) 5)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 5)) ⋆ G := by
    have h' := hm1; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a36]
    exact sep_at hl5 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 5 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs5
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm1 _ 8 _ = dm2
  obtain ⟨v5, hm2⟩ : ∃ v, (dm2 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd (upd vs 6 v6) 5 v) 12 ⋆ DW E b d Y)) :=
    ⟨_, by rw [← hA]; exact area_store hm1 (by decide) _⟩
  clear hA hl5 gs5 hm1
  -- `push invarproc` (cell 4)
  obtain ⟨_, _, hl4⟩ := NautyStatics.load hm2 .invarproc
  obtain ⟨_, gs4⟩ : ∃ G, dm2 =⋆ Eq ((Int.toBytes 8 ((upd (upd vs 6 v6) 5 v5) 4)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 4)) ⋆ G := by
    have h' := hm2; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a38]
    exact sep_at hl4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 4 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs4
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm2 _ 8 _ = dm3
  obtain ⟨v4, hm3, hv4⟩ : ∃ v, (dm3 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd (upd (upd vs 6 v6) 5 v5) 4 v) 12 ⋆ DW E b d Y)) ∧
      BitVec.ofInt 64 v = BitVec.ofInt 64 0 :=
    ⟨_, by rw [← hA]; exact area_store hm2 (by decide) _, by simp only [BitVec.ofInt_toInt, show nautyR.width .invarproc = 8 from rfl, ofInt_bytes8]; rfl⟩
  clear hA hl4 gs4 hm2
  -- `push dRefine` (cell 3)
  obtain ⟨_, _, hl3⟩ := NautyStatics.load hm3 .dRefine
  obtain ⟨_, gs3⟩ : ∃ G, dm3 =⋆ Eq ((Int.toBytes 8 ((upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 3)) ⋆ G := by
    have h' := hm3; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a39]
    exact sep_at hl3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 3 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs3
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm3 _ 8 _ = dm4
  obtain ⟨v3, hm4, hv3⟩ : ∃ v, (dm4 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v) 12 ⋆ DW E b d Y)) ∧
      BitVec.ofInt 64 v = BitVec.ofInt 64 S.refineFn :=
    ⟨_, by rw [← hA]; exact area_store hm3 (by decide) _, by simp only [BitVec.ofInt_toInt, show nautyR.width .dRefine = 8 from rfl, ofInt_bytes8]; rfl⟩
  clear hA hl3 gs3 hm3
  refine .done _ ⟨rfl, by simp only [cellAddr]; bv_omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, (upd (upd (upd (upd vs 6 v6) 5 v5) 4 v4) 3 v3), fun i hi => ?_, hv4, hv3, hm4⟩
  have : i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 := by omega
  simp [upd, this]

end D1b


section D1c
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 39 to `doref`'s entry: `&refcode`, `active`, `workperm` (area cells 2 to 0),
`&qinvar`, `&numcells` and the call. -/
theorem seg_d1c (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (d : Nat) (Y : Mem 64 → Prop) (vs : Nat → Int)
    (hrsp : s.regs.rsp.toBitVec = E.a - 72#64)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) vs 12 ⋆ DW E b d Y)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 46 + 17295 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 104 ∧
      t.data.regs.r8.toBitVec = E.a + 60#64 ∧ t.data.regs.r9.toBitVec = E.a + 72#64 ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.rdx = s.regs.rdx ∧
      t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      ∃ vs' : Nat → Int, (∀ i, 3 ≤ i → vs' i = vs i) ∧
        BitVec.ofInt 64 (vs' 2) = E.a + 76#64 ∧
        BitVec.ofInt 64 (vs' 1) = BitVec.ofInt 64 (ptr S.pA) ∧
        BitVec.ofInt 64 (vs' 0) = BitVec.ofInt 64 (ptr S.pWP) ∧
        (t.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 46) (E.a - BitVec.ofNat 64 104) ⋆
          (NautyStatics S ctx st pre nsp chain ⋆
            (CellsAt 8 (E.a - BitVec.ofNat 64 96) vs' 12 ⋆ (Reserve d (E.a - BitVec.ofNat 64 104) ⋆
              ((frameR E.a).At b ⋆ (Low E 96 d ⋆ Y)))))))
      ⟨s, chunk020.toExecutable.addrOf 39⟩ := by
  sym =>
  kstep 1
  tactic =>
  -- `push %rax` (cell 2)
  obtain ⟨_, gs2⟩ : ∃ G, s.dmem =⋆ Eq ((Int.toBytes 8 (vs 2)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 2)) ⋆ G := by
    have h' := hm; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 2 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs2
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  obtain ⟨v2, hm1, hv2⟩ : ∃ v, (dm1 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd vs 2 v) 12 ⋆ DW E b d Y)) ∧
      BitVec.ofInt 64 v = E.a + 76#64 :=
    ⟨_, by rw [← hA]; exact area_store hm (by decide) _, by
      simp only [address_size, Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrsp]
      daddr⟩
  clear hA gs2 hm
  -- `push active` (cell 1)
  obtain ⟨_, _, hl1⟩ := NautyStatics.load hm1 .active
  obtain ⟨_, gs1⟩ : ∃ G, dm1 =⋆ Eq ((Int.toBytes 8 ((upd vs 2 v2) 1)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 1)) ⋆ G := by
    have h' := hm1; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a42]
    exact sep_at hl1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 1 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs1
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm1 _ 8 _ = dm2
  obtain ⟨v1, hm2, hv1⟩ : ∃ v, (dm2 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd (upd vs 2 v2) 1 v) 12 ⋆ DW E b d Y)) ∧
      BitVec.ofInt 64 v = BitVec.ofInt 64 (ptr S.pA) :=
    ⟨_, by rw [← hA]; exact area_store hm1 (by decide) _, by simp only [BitVec.ofInt_toInt, show nautyR.width .active = 8 from rfl, ofInt_bytes8]; rfl⟩
  clear hA hl1 gs1 hm1
  -- `push workperm` (cell 0)
  obtain ⟨_, _, hl0⟩ := NautyStatics.load hm2 .workperm
  obtain ⟨_, gs0⟩ : ∃ G, dm2 =⋆ Eq ((Int.toBytes 8 ((upd (upd vs 2 v2) 1 v1) 0)).At
      (cellAddr 8 (E.a - BitVec.ofNat 64 96) 0)) ⋆ G := by
    have h' := hm2; rw [sep_comm_l] at h'; exact CellsAt.load h' (by decide)
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a43]
    exact sep_at hl0 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = cellAddr 8 (E.a - BitVec.ofNat 64 96) 0 := by
      simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
    rw [hrr]; exact gs0
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = cellAddr 8 (E.a - BitVec.ofNat 64 96) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value ra; subst hra
  generalize hA : Mem.storeInt dm2 _ 8 _ = dm3
  obtain ⟨v0, hm3, hv0⟩ : ∃ v, (dm3 =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd (upd (upd vs 2 v2) 1 v1) 0 v) 12 ⋆ DW E b d Y)) ∧
      BitVec.ofInt 64 v = BitVec.ofInt 64 (ptr S.pWP) :=
    ⟨_, by rw [← hA]; exact area_store hm2 (by decide) _, by simp only [BitVec.ofInt_toInt, show nautyR.width .workperm = 8 from rfl, ofInt_bytes8]; rfl⟩
  clear hA hl0 gs0 hm2
  -- `lea 0xa8(%rsp),%r9; lea 0x9c(%rsp),%r8; call doref`
  have hR : dm3 =⋆ Owned 8 (E.a - BitVec.ofNat 64 104) ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (E.a - BitVec.ofNat 64 96) (upd (upd (upd vs 2 v2) 1 v1) 0 v0) 12 ⋆ (Reserve d (E.a - BitVec.ofNat 64 104) ⋆
        ((frameR E.a).At b ⋆ (Low E 96 d ⋆ Y))))) := fp_conv (by unfold DW; ac_rfl) hm3
  obtain ⟨bs, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 3
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 104 := by
      simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', cellAddr]; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 104 := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', cellAddr]; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (upd (upd (upd vs 2 v2) 1 v1) 0 v0), fun i hi => ?_, by simpa [upd] using hv2,
    by simpa [upd] using hv1, by simpa [upd] using hv0, Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _⟩
  · simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.ofNat_toNat, BitVec.setWidth_eq, cellAddr]
    daddr
  · simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.ofNat_toNat, BitVec.setWidth_eq, cellAddr]
    daddr
  · have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by omega
    simp [upd, this]

end D1c

end Track4.Search.Firstpath
