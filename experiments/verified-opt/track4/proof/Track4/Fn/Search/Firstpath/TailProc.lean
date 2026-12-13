import Track4.Fn.Search.Firstpath.Tail1

/-!
# `firstpathnode0`: the tail after the child loop (index 243 to the return)

* `seg_td` (313 to 257): `if (allsamelevel == level + 1) allsamelevel = level`;
* `tail_proc`: from the loop's exit at 243 (`AtHead`) to the return, with the statics at
  `afterSweep true level tcellsize index st` and `eax = level - 1` (`seg_ta1` … `seg_td`, `seg_t2`,
  `epi_proc`);
* `unwind_proc`: from the loop's unwind exit at 285 (`AtRet`) to the return, `eax = target`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search VSet)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

theorem lea_add32 (r : BitVec 64) (m d : Nat) (c : Int64) (hr : r.setWidth 32 = BitVec.ofNat 32 m)
    (hm : m + d < 2 ^ 31) (hc : c.toInt = (d : Int)) :
    BitVec.setWidth 32 (r + BitVec.ofInt 64 c.toInt) = BitVec.ofNat 32 (m + d) := by
  have h1 := congrArg BitVec.toNat hr
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hc, BitVec.toNat_ofInt]
  have := r.isLt
  omega

section TD
attribute [local instance] chunk020_layout

theorem c20a316 : chunk020.toExecutable.addrOf 316 = 0x403461 := by decide
theorem c20a318 : chunk020.toExecutable.addrOf 318 = 0x40346d := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 313 to 257**: `if (allsamelevel == level + 1) allsamelevel = level`. -/
theorem seg_td (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (level : Nat) (hl : level + 1 < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 257 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.dmem =⋆ NautyStatics S ctx
        (if st.allsamelevel = level + 1 then { st with allsamelevel := level } else st) pre nsp chain ⋆ Y)
      ⟨s, chunk020.toExecutable.addrOf 313⟩ := by
  have hsi := (NautyStatics.open hm).1
  have hnc := hsi.scalars.2.2.2.1
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm .allsamelevel
  sym =>
  kstep 2
  tactic =>
  simp only [address_size, Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Fn.ofInt_zero64,
    BitVec.add_zero]
  rw [lea_add32 _ level 1 _ hrbx hl (by decide)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a316]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have ev : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .allsamelevel)
      (bssOf S n st nsp (chainHead chain) fr2 .allsamelevel))) = BitVec.ofNat 32 st.allsamelevel := by
    rw [show nautyR.width .allsamelevel = 4 from rfl,
      show bssOf S n st nsp (chainHead chain) fr2 .allsamelevel = (st.allsamelevel : Int) from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  have hd1 : d1 = BitVec.ofNat 32 (level + 1) - BitVec.ofNat 32 st.allsamelevel := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', ev]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  clear_value d1
  subst hd1
  have hdec := cmp_z32t (a := level + 1) (c := st.allsamelevel) (by omega) (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hdec]
  by_cases hc : st.allsamelevel = level + 1
  · simp only [hc, decide_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    sym =>
    kstep 1
    case h_mem => tactic =>
      simp only [address_size, rip_addr, c20a318]
      exact sep_at h2 (by decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hsi1 : SInv { st with allsamelevel := level } := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsi.scalars
      exact { hsi with scalars := ⟨a1, a2, a3, by simp only; omega, a5, a6, a7, a8, a9, a10, a11, a12⟩ }
    have hm2 : dm1 =⋆ NautyStatics S ctx { st with allsamelevel := level } pre nsp chain ⋆ Y := by
      rw [← hA]
      refine storeInt_val (v' := ((level : Nat) : Int)) ?_ ?_
      · have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
          rw [← hrbx]; exact BitVec.ofNat_toNat _ _
        rw [e2, toInt_ofNat32 (by omega)]
      · simp only [address_size, rip_addr, c20a318]
        exact store_at (by decide) (NautyStatics.store hm .allsamelevel _ hsi1
          (fun fr => ⟨fr, bssOf_setF_allsamelevel level⟩) rfl)
    sym =>
    kstep 1
    tactic =>
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact hm2
  · have hc' : ¬ (level + 1 = st.allsamelevel) := fun h => hc h.symm
    simp only [hc', decide_false, Bool.not_false, ↓reduceIte]
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [if_neg hc]; exact hm

end TD


/-- nauty's `afterSweep` for `firstpathnode0`, in the order the code tests it. -/
theorem afterSweep_eq {n : Nat} (level tcsz idx : Nat) (st : Search n) :
    Hex.GraphIso.Nauty.afterSweep true level tcsz idx st =
      if tcsz = idx then
        (if st.allsamelevel = level + 1 then { st with allsamelevel := level } else st)
      else st := by
  unfold Hex.GraphIso.Nauty.afterSweep
  by_cases h1 : tcsz = idx
  · by_cases h2 : st.allsamelevel = level + 1
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

theorem body_ns {E : Env} {b : FP → Int} {N Y : Mem 64 → Prop} {s : MachineData}
    (h : Body E b (N ⋆ Y) s) : s.dmem =⋆ N ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
  have h0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (N ⋆ Y)) := h
  exact fp_conv (by ac_rfl) h0

theorem ns_body {E : Env} {b : FP → Int} {N Y : Mem 64 → Prop} {s : MachineData}
    (h : s.dmem =⋆ N ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E))) : Body E b (N ⋆ Y) s := by
  show s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (N ⋆ Y))
  exact fp_conv (by ac_rfl) h

theorem body_dmem {E : Env} {b : FP → Int} {X : Mem 64 → Prop} {s t : MachineData}
    (h : Body E b X s) (e : t.dmem = s.dmem) : Body E b X t := by
  unfold Body at h ⊢; rw [e]; exact h

/-- **From index 257 to the return**: the hook tests (`seg_t2`) and the epilogue. -/
theorem t2_epi (E : Env) (b : FP → Int) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (st : Search n) (chain : List TcNode) (Z : Mem 64 → Prop) (level : Nat)
    (s : MachineData) (os : OS) (Gp : Proc → Prop) (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (h1 : 1 ≤ level) (hl : level < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hsv : Saved E b) (hdf : s.df = false)
    (hm : Body E b (NautyStatics S ctx st false false chain ⋆ (Heap ⋆ Z)) s) (hT : Tabs s)
    (hk : ∀ s1, SysV.Ret E.D (NautyStatics S ctx st false false chain ⋆ (Heap ⋆ Z)) E.ra E.t s1 →
      s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (level - 1) → Tabs s1 →
      Eventually (Proc.step denseImage) Gp ⟨⟨s1, E.ra⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Gp
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 257)⟩, os, none⟩ := by
  refine run020 (seg_t2 s S ctx st false false chain _ level h1 hl hrbx (body_ns hm)) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc, g1, g2, -, -, -, -, -, -, g9, g10⟩ hT1
  simp only at hpc g1 g2 g9 g10 hT1
  subst hpc
  refine epi_proc E b _ t1 os Gp hD hD' (by rw [g1]; exact hrsp) hsv (by rw [g2]; exact hdf)
    (body_dmem hm g9) hT1 fun s1 hr hra hT2 => hk s1 hr (by rw [hra]; exact g10) hT2

section TP
attribute [local instance] chunk020_layout

/-- After the `grpsize` stores (index 257 or 313) to the return. -/
theorem tb_epi (E : Env) (b : FP → Int) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (st : Search n) (chain : List TcNode) (Z : Mem 64 → Prop) (level tcsz idx : Nat)
    (s : MachineData) (os : OS) (Gp : Proc → Prop) (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (h1 : 1 ≤ level) (hl : level + 1 < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hsv : Saved E b) (hdf : s.df = false)
    (m1 : MachineState) (hP : TbPost E b S ctx st false false chain (Heap ⋆ Z) tcsz idx s m1)
    (hT : Tabs m1.data)
    (hk : ∀ s1, SysV.Ret E.D (NautyStatics S ctx
        (Hex.GraphIso.Nauty.afterSweep true level tcsz idx st) false false chain ⋆ (Heap ⋆ Z))
        E.ra E.t s1 →
      s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (level - 1) → Tabs s1 →
      Eventually (Proc.step denseImage) Gp ⟨⟨s1, E.ra⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Gp ⟨m1, os, none⟩ := by
  obtain ⟨t1, pc1⟩ := m1
  obtain ⟨hpc, g1, g2, g3, -, -, -, -, hm1⟩ := hP
  simp only at hpc g1 g2 g3 hm1 hT
  have hrbx1 : t1.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := by rw [g3]; exact hrbx
  have hrsp1 : t1.regs.rsp.toBitVec = E.a := by rw [g1]; exact hrsp
  have hdf1 : t1.df = false := by rw [g2]; exact hdf
  rw [afterSweep_eq] at hk
  rcases hpc with ⟨hpc, hne⟩ | ⟨hpc, heq⟩
  · subst hpc
    rw [if_neg hne] at hk
    exact t2_epi E b S ctx st chain Z level t1 os Gp hD hD' h1 (by omega) hrbx1 hrsp1 hsv hdf1 hm1 hT hk
  · subst hpc
    rw [if_pos heq] at hk
    refine run020 (seg_td t1 S ctx st false false chain _ level hl hrbx1 (body_ns hm1)) hT ?_
    rintro ⟨t2, pc2⟩ ⟨hpc, g1, g2, g3, -, -, -, -, -, hm2⟩ hT2
    simp only at hpc g1 g2 g3 hm2 hT2
    subst hpc
    exact t2_epi E b S ctx _ chain Z level t2 os Gp hD hD' h1 (by omega)
      (by rw [g3]; exact hrbx1) (by rw [g1]; exact hrsp1) hsv (by rw [g2]; exact hdf1)
      (ns_body hm2) hT2 hk

/-- **The tail** (index 243 to the return): `MULTIPLY(grpsize1, grpsize2, index)`, the
`allsamelevel` update, the hook tests and `return level - 1`, from the child loop's exit. -/
theorem tail_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (x : Nat) (cl : VSet n) (st : Search n) (idx : Nat)
    (s : MachineData) (os : OS) (Gp : Proc → Prop) (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (h1 : 1 ≤ level) (hl : level + 1 < 2 ^ 31) (htc : tcsz < 2 ^ 31) (hidx : idx < 2 ^ 31)
    (hA : AtHead E S ctx false false chain0 level ncv tc tv1 tcsz Z x cl st idx s) (hT : Tabs s)
    (hk : ∀ (chain : List TcNode) s1, level ≤ chain.length → ChainOk S.M chain →
      chain.take (level - 1) = chain0.take (level - 1) →
      SysV.Ret E.D (NautyStatics S ctx
        (Hex.GraphIso.Nauty.afterSweep true level tcsz idx st) false false chain ⋆ (Heap ⋆ Z))
        E.ra E.t s1 →
      s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (level - 1) → Tabs s1 →
      Eventually (Proc.step denseImage) Gp ⟨⟨s1, E.ra⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Gp
      ⟨⟨s, chunk020.toExecutable.addrOf 243⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htk, hm, hsv, -, -, -, -, -, -, hb, -, -, hrsp, hdf, -, -,
    hrbx, hrbp, -⟩ := hA
  have hrbx' : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := hrbx.trans hrdx
  have hlen : level ≤ chain.length := by
    have := (List.getElem?_eq_some_iff.1 hnd).1; omega
  have hk' := hk chain
  refine run020 (seg_ta1 E b s S ctx st false false chain (Heap ⋆ Z) hrsp hm) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc, g1, g2, g3, g4, -, -, -, g8, -, g10⟩ hT1
  simp only at hpc g1 g2 g3 g4 g8 g10 hT1
  subst hpc
  have hm1 := body_dmem hm g8
  refine run020 (seg_ta2 t1 hT1) hT1 ?_
  rintro ⟨t2, pc2⟩ ⟨hpc, r2, d2, m2, -⟩ hT2
  simp only at hpc r2 d2 m2 hT2
  subst hpc
  have hm2 := body_dmem hm1 m2
  refine run020 (seg_ta3 t2 S ctx st false false chain _ (by rw [r2]; exact g10) (body_ns hm2)) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc, r3, d3, m3, -⟩ hT3
  simp only at hpc r3 d3 m3 hT3
  have hm3 := body_dmem hm2 m3
  have hrsp3 : t3.regs.rsp.toBitVec = E.a := by rw [r3, r2, g1]; exact hrsp
  have hrax3 : t3.regs.rax.toBitVec = S.stats := by rw [r3, r2]; exact g10
  have hrbp3 : t3.regs.rbp.toBitVec = BitVec.ofNat 64 idx := by rw [r3, r2, g4]; exact hrbp
  have hrbx3 : t3.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := by
    rw [r3, r2, g3]; exact hrbx'
  have hdf3 : t3.df = false := by rw [d3, d2, g2]; exact hdf
  rcases hpc with hpc | hpc
  · subst hpc
    refine run020 (seg_tb E b t3 S ctx st false false chain _ tcsz idx htc hidx hrsp3 hrax3 hrbp3 hb hm3)
      hT3 ?_
    intro m4 hP hT4
    exact tb_epi E b S ctx st chain Z level tcsz idx t3 os Gp hD hD' h1 hl hrbx3 hrsp3 hsv hdf3 m4 hP
      hT4 (hk' · hlen hok htk)
  · subst hpc
    refine run020 (seg_tc E b t3 S ctx st false false chain _ tcsz idx htc hidx hrsp3 hrax3 hrbp3 hb hm3)
      hT3 ?_
    intro m4 hP hT4
    exact tb_epi E b S ctx st chain Z level tcsz idx t3 os Gp hD hD' h1 hl hrbx3 hrsp3 hsv hdf3 m4 hP
      hT4 (hk' · hlen hok htk)

end TP

/-- **The child loop's unwind exit** (index 285 to the return), `eax = target`. -/
theorem unwind_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (x : Nat) (cl : VSet n) (st : Search n) (sh : Bool) (idx : Nat) (tg : Int)
    (s : MachineData) (os : OS) (Gp : Proc → Prop) (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (hA : AtRet E S ctx chain0 level ncv tc tv1 tcsz Z x cl st sh idx tg s) (hT : Tabs s)
    (hk : ∀ (chain : List TcNode) s1, level ≤ chain.length → ChainOk S.M chain →
      chain.take (level - 1) = chain0.take (level - 1) →
      SysV.Ret E.D (NautyStatics S ctx st false sh chain ⋆ (Heap ⋆ Z)) E.ra E.t s1 →
      s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 tg → Tabs s1 →
      Eventually (Proc.step denseImage) Gp ⟨⟨s1, E.ra⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Gp
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 285)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htk, hlen, hm, hsv, -, -, -, -, -, -, -, -, -, hrsp, hdf,
    -, -, -, -, -, -, hrax⟩ := hA
  exact epi_proc E b _ s os Gp hD hD' hrsp hsv hdf hm hT fun s1 hr hra hT1 =>
    hk chain s1 (by omega) hok htk hr (by rw [hra]; exact hrax) hT1

end Track4.Search.Firstpath
