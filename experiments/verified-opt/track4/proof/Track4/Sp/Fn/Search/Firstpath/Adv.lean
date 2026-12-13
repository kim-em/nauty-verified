import Track4.Sp.Fn.Search.Firstpath.Orb

/-!
# `firstpathnode0`: the child loop's step to the next vertex (index 135 to 147 or 243)

* `seg_nx0` (`L4031d8`): `index += (orbits[tv] == tv1)` (`eax` holds `orbits[tv]`, the slot `v08`
  holds `tv1`), then `nextelement(tcell, m, tv)`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.SparseDispatch (NausparseAt)
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

section A0
attribute [local instance] chunk020_layout

theorem c20a138 : chunk020.toExecutable.addrOf 138 = 0x403232 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The index update and the `nextelement` call** (index 135 to `nextelement`'s entry). -/
theorem seg_nx0 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tv tv1 idx o : Nat) (htv : tv < 2 ^ 31) (ho : o < 2 ^ 31)
    (htv1 : tv1 < 2 ^ 31) (hidx : idx < 2 ^ 31)
    (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hb8 : b .v08 = tv1)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 tv)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 o)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 idx)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 144 + 9979 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.r15 ∧
      t.data.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 tv ∧
      t.data.regs.rbp.toBitVec = BitVec.ofNat 64 (if o = tv1 then idx + 1 else idx) ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk020.toExecutable.addrOf 144) (E.a - BitVec.ofNat 64 8) ⋆
        ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))
      ⟨s, chunk020.toExecutable.addrOf 135⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  obtain ⟨F8, h8, -⟩ := v08_4 hm0 (by rw [hb8]; omega) (by rw [hb8]; omega)
  rw [body_call E 0 0 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := by
    rw [show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero, Owned.zero, emp_sep, emp_sep] at hm0
    exact fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hMl := hS.Mlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .m
  have hR : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := fp_conv (by ac_rfl) hm1
  obtain ⟨bs, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h8 (by simp (config := { zetaDelta := true }) only [hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have hd1 : d1 = BitVec.ofNat 32 tv1 - BitVec.ofNat 32 o := by
    have e1 : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 o := by
      rw [← hrax]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', e1, hb8]
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  clear_value d1
  subst hd1
  have hdec := cmp_z32 (a := tv1) (c := o) (by omega) (by omega)
  rw [show decide (tv1 = o) = decide (o = tv1) from decide_eq_decide.2 eq_comm] at hdec
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a138]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 4
  tactic =>
  simp only [hdec]
  sym =>
  kstep 2
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 8 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .m)
      (bssOf S n st nsp (chainHead chain) fr1 .m))))) = _
    rw [show bssOf S n st nsp (chainHead chain) fr1 .m = (S.M : Int) from rfl,
      show nautyR.width .m = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, setWidth_setWidth32,
      BitVec.ofInt_natCast]
  · dsimp only
    rw [setWidth_setWidth32]
    show BitVec.ofNat 32 s.regs.r12.toBitVec.toNat = _
    rw [hr12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · dsimp only
    rename_i v
    have key : ∀ (x : BitVec 64) (y : BitVec 8), BitVec.ofNat 8 (x.replaceLow y).toNat = y := by
      intro x y
      rw [BitVec.ofNat_toNat]; exact Track4.Sp.Fn.setWidth_replaceLow x y (by omega)
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, key, hrbp]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [Track4.Sp.Fn.setWidth_replaceLow _ _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    by_cases h : o = tv1
    · simp only [h, decide_true, Bool.toNat_true, ite_true, BitVec.toNat_setWidth, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega
    · simp only [h, decide_false, Bool.toNat_false, ite_false, BitVec.toNat_setWidth, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The new cursor** (index 144 to 243 when `nextelement` returned a negative value, else 147). -/
theorem seg_nx1 (s : MachineData) (r : BitVec 32) (hrax : s.regs.rax.toBitVec.setWidth 32 = r) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf (if r.msb then 243 else 147) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.r12.toBitVec = r.setWidth 64)
      ⟨s, chunk020.toExecutable.addrOf 144⟩ := by
  have e : BitVec.ofNat 32 s.regs.rax.toNat = r := by
    rw [← hrax]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]
  have e' : BitVec.ofNat 32 (BitVec.ofNat 64 s.regs.rax.toBitVec.toNat).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]; exact e
  sym =>
  kstep 2
  tactic =>
  rename_i x1 x2
  have hx1 : x1 = r := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self, Nat.shiftRight_zero, e, e']
  clear_value x1; subst hx1
  cases hm : x1.msb
  · simp only [hm]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ↓reduceIte, ite_false]
    refine .done _ ⟨by simp only [hm], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [e]
  · simp only [hm]
    sym =>
    kstep 1
    tactic =>
    simp only [↓reduceIte, ite_true]
    refine .done _ ⟨by simp only [hm], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [e]

end A0

section targets
set_option maxRecDepth 100000

/-- The return address of the loop's `call nextelement` at index 143. -/
noncomputable abbrev nret1 : Int64 := (letI := chunk020_layout; chunk020.toExecutable.addrOf 144)

set_option maxHeartbeats 0 in
theorem nret1_target : nret1 + 9979 = Fn.sparseNextelement := by
  rw [Fn.sparseNextelement, ← chunk027_addrOf' 0 (by decide)]
  decide +kernel

end targets

/-- At index 135 (`L4031d8`): the loop head's state, with `eax = orbits[tv]`. -/
def AtMid (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre nsp : Bool)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat) (s : MachineData) : Prop :=
  AtHead E S ctx pre nsp chain0 level ncv tc tv1 tcsz Z tv cl s' idx s ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 s'.orbits[tv]!

set_option maxHeartbeats 4000000 in
/-- **The step to the next vertex** (index 135 to 147 or 243): `index` counts `orbits[tv] = tv1`,
and the cursor moves to `cl.nextElem (some tv)`; at its end the loop exits at 243. -/
theorem adv_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre nsp : Bool)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat) (s : MachineData) (os : OS)
    (G : Proc → Prop)
    (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (htv : tv < n) (htv1 : tv1 < n) (hidx : idx ≤ n + 1)
    (hA : AtMid E S ctx pre nsp chain0 level ncv tc tv1 tcsz Z tv cl s' idx s) (hT : Tabs s)
    (hnext : ∀ v s1, cl.nextElem (some tv) = some v →
      AtHead E S ctx pre nsp chain0 level ncv tc tv1 tcsz Z v cl s'
        (if s'.orbits[tv]! = tv1 then idx + 1 else idx) s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) G
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf 147)⟩, os, none⟩)
    (hexit : ∀ s1, cl.nextElem (some tv) = none →
      (∃ x, AtHead E S ctx pre nsp chain0 level ncv tc tv1 tcsz Z x cl s'
        (if s'.orbits[tv]! = tv1 then idx + 1 else idx) s1) → Tabs s1 →
      Eventually (Proc.step sparseImage) G
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf 243)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 135)⟩, os, none⟩ := by
  obtain ⟨⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc', htcsz,
    hrep, hnd2, hrsp, hdf, hr15, hr14, hrbx, hrbp, hr12⟩, hrax⟩ := hA
  have hS : S.Ok n := by
    have h : s.dmem =⋆ NautyStatics S ctx s' pre nsp chain ⋆
        (Heap ⋆ Z ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hsi : SInv s' := by
    have h : s.dmem =⋆ NautyStatics S ctx s' pre nsp chain ⋆
        (Heap ⋆ Z ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).1
  have hnl := hS.nlt
  have hob := hsi.orbitsSmall tv htv
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run020 (seg_nx0 E b s S ctx s' pre nsp chain (Heap ⋆ Z) tv tv1 idx s'.orbits[tv]!
    (by omega) (by omega) (by omega) (by omega) hED hED' hrsp hbv8 hr12 hrax hrbp hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrbp1, hrbx1, h121, h131, h141, h151,
    hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrbp1 hrbx1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  show Eventually (Proc.step sparseImage) G (⟨⟨t1, nret1 + 9979⟩, os, none⟩ : Proc)
  rw [nret1_target]
  obtain ⟨-, hOk2, Q, hQ, -⟩ := statics_tcv (R := RetCell nret1 (E.a - BitVec.ofNat 64 8) ⋆
    ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z)))) (fp_conv (by ac_rfl) hm1) hnd
  have hMl := hOk2.Mlt
  have hM1 := hOk2.M1
  have hnM := hOk2.nM
  have hF : t1.dmem =⋆ RetCell nret1 t1.regs.rsp.toBitVec ⋆ (Reserve 0 t1.regs.rsp.toBitVec ⋆
      (Fn.WordsAt nd.2.1 tw S.M ⋆
        ((SgAt S.g S.gl ctx ⋆ (CellsAt 4 S.lab (arrInt s'.lab) n ⋆
          (CellsAt 4 S.ptn (arrInt s'.ptn) n ⋆ NausparseAt S.capD (ptr S.ws)))) ⋆
          (Q ⋆ ((frameR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z))))))) := by
    rw [hrsp1, Reserve, Owned.zero, emp_sep, wordsAt_eq, ← hnd2]
    exact fp_conv (by unfold TcV; ac_rfl) hQ
  refine ProcSpec.call (ProcSpec.tabs (Fn.sparse_nextelement_spec tw S.M (tv : Int) nd.2.1 _ _))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, by rw [hrdi1]; exact hr15, hrsi1,
      by rw [hrdx1, BitVec.ofInt_natCast], hM1, by omega, by omega, by omega⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  rintro os' s2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, -⟩, hnx, hdm2⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  have hB2 : Body E b (NautyStatics S ctx s' pre nsp chain ⋆ (Heap ⋆ Z)) s2 := by
    show s2.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _)
    rw [body_call E 0 0 (by omega) hED', show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero,
      Owned.zero, emp_sep, emp_sep, hdm2]
    exact sep_mono (fun _ h => owned_of_cell h) (fun _ h => h) hm1
  have e := Track4.Fn.RefineP.pk_nextElem (Track4.Fn.RefineP.pk_hrep hrep) hrep.1 (pos := some tv) hnx
  refine run020 (seg_nx1 s2 _ rfl) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, hrsp3, hdf3, hdm3, hrbx3, hrbp3, h133, h143, h153, h123⟩ hT3
  simp only at hpc3 hrsp3 hdf3 hdm3 hrbx3 hrbp3 h133 h143 h153 h123 hT3
  subst hpc3
  have hB3 : Body E b (NautyStatics S ctx s' pre nsp chain ⋆ (Heap ⋆ Z)) t3 := by
    unfold Body; rw [hdm3]; exact hB2
  have hsv3 : ∀ x, t3.regs.r12.toBitVec = BitVec.ofNat 64 x →
      AtHead E S ctx pre nsp chain0 level ncv tc tv1 tcsz Z x cl s'
        (if s'.orbits[tv]! = tv1 then idx + 1 else idx) t3 := fun x hx =>
    ⟨b, chain, nd, tw, hnd, hok, htake, hB3, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc', htcsz,
      hrep, hnd2, by rw [hrsp3, hrsp2, hrsp1]; bv_omega, by rw [hdf3, hdf2],
      by rw [h153, s15, h151]; exact hr15, by rw [h143, s14, h141]; exact hr14,
      by rw [hrbx3, sbx, hrbx1]; exact hrbx, by rw [hrbp3, sbp]; exact hrbp1, hx⟩
  generalize hr : s2.regs.rax.toBitVec.setWidth 32 = r at e h123 hnx
  cases hc : cl.nextElem (some tv) with
  | none =>
    rw [hc] at e
    have hr1 : r.toInt = -1 := by
      by_cases h : r.toInt = -1
      · exact h
      · rw [if_neg h] at e; cases e
    have hr' : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr1]; decide)
    subst hr'
    exact hexit t3 hc ⟨2 ^ 32 - 1, hsv3 _ (by rw [h123]; decide)⟩ hT3
  | some v =>
    rw [hc] at e
    have hv := Hex.GraphIso.Nauty.VSet.mem_lt (Hex.GraphIso.Nauty.VSet.nextElem_some hc).1
    have hr1 : r.toInt ≠ -1 := fun h => by rw [if_pos h] at e; cases e
    rw [if_neg hr1] at e
    have hv' : r.toInt.toNat = v := (Option.some.inj e).symm
    have h0 : 0 ≤ r.toInt := by
      rcases hnx with ⟨h, -⟩ | ⟨w, hw, -⟩
      · exact absurd h hr1
      · rw [hw]; omega
    have hrv : r = BitVec.ofNat 32 v := BitVec.eq_of_toInt_eq (by rw [toInt_ofNat32 (by omega)]; omega)
    subst hrv
    have hmsb : (BitVec.ofNat 32 v).msb = false := by
      rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
      simp; omega
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte]
    refine hnext v t3 hc (hsv3 v ?_) hT3
    rw [h123]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

end Track4.Sp.Search.Firstpath
