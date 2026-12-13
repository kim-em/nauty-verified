import Track4.Sp.Fn.RefineSg.Epi

/-!
# `refine_sg`'s prologue, part 1: the pushes (directives 0-10)

From the entry (`rsp = r`): six pushes interleaved with `mov %rsi,%r11`, `mov %ecx,%r15d`,
`mov %rdx,%r14`, `mov %rdi,%r12`, then `sub $0x88,%rsp`. Afterwards the frame `frameS r` holds
the saved registers (`Saved`), `rsp = r - 184`, and `r11 = lab`, `r14 = ptn`, `r12 = g`,
`r15d = level` (`ProPush`). The rest of memory `X` is untouched. The memory is
`(frameS r).At fr ⋆ X` (`pro_frame_intro` builds it from `SysV.Call`'s reservation).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch

/-- The state after the pushes (directive 11): the frame, the saved registers, the argument
registers moved. -/
structure ProPush (t : MachineData) (X : Mem 64 → Prop) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 184#64
  df : s.df = false
  rom : RomInv sparseImage.romMem sparseBit 512 s
  fr : ∃ fr, Saved t fr ∧ s.dmem =⋆ (frameS t.regs.rsp.toBitVec).At fr ⋆ X
  rdi : s.regs.rdi = t.regs.rdi
  r12 : s.regs.r12 = t.regs.rdi
  r11 : s.regs.r11 = t.regs.rsi
  r14 : s.regs.r14 = t.regs.rdx
  r15 : s.regs.r15.toBitVec.setWidth 32 = t.regs.rcx.toBitVec.setWidth 32
  r8 : s.regs.r8 = t.regs.r8
  rsi : s.regs.rsi = t.regs.rsi

/-- `SysV.Call`'s reservation as the callees' stack and the frame (values unknown). -/
theorem pro_frame_intro {m : Mem 64} {r : BitVec 64} {ra : Int64} {Y : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 912 r ⋆ Y)) :
    ∃ fr, m =⋆ (frameS r).At fr ⋆ (Owned 728 (r - 912#64) ⋆ (RetCell ra r ⋆ Y)) := by
  rw [reserve912] at h
  have e : RetCell ra r ⋆ ((Owned 728 (r - 912#64) ⋆ Owned 184 (r - 184#64)) ⋆ Y) =
      Owned 184 (r - 184#64) ⋆ (Owned 728 (r - 912#64) ⋆ (RetCell ra r ⋆ Y)) := by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨fr, hfr⟩ := frameS_of_owned h1
  exact ⟨fr, m1, m2, hu, hd, hfr, h2⟩

theorem pro_fr_store {m m' : Mem 64} {r : BitVec 64} {fr : RSF → Int} {X : Mem 64 → Prop}
    (h : m =⋆ (frameS r).At fr ⋆ X) (f : RSF) {x : BitVec 64} {k : Nat} {v : Int}
    (hm' : m.storeInt x k v = m') (hx : x = r - 184#64 + BitVec.ofNat 64 f.off)
    (hk : f.width = k) : m' =⋆ (frameS r).At (setF fr f v) ⋆ X := by
  subst hm' hx hk
  exact (frameS r).store h f v

theorem pro_push_store {m m' : Mem 64} {r : BitVec 64} {fr : RSF → Int} {X : Mem 64 → Prop}
    (h : m =⋆ (frameS r).At fr ⋆ X) (habs : Absent sparseBit 512 m) (f : RSF) {x : BitVec 64}
    {k : Nat} {v : Int} (hm' : m.storeInt x k v = m') (hx : x = r - 184#64 + BitVec.ofNat 64 f.off)
    (hk : f.width = k) :
    (m' =⋆ (frameS r).At (setF fr f v) ⋆ X) ∧ Absent sparseBit 512 m' := by
  subst hm' hx hk
  exact ⟨(frameS r).store h f v, habs.store ((frameS r).load h f) (Int.toBytes_length _ _) v⟩

/-- The state at directive 20 (`L40aa8c`, before the `DYNALLOC1`s): `ProPush` and the frame's
constant slots (`g->v`, `g->d`, `numcells`, `g->e`), `rbp = n`, `ebx = m`. -/
structure ProArgs (t : MachineData) (L : SgLoc) (n M : Nat) (X : Mem 64 → Prop) (s : MachineData) :
    Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 184#64
  df : s.df = false
  rom : RomInv sparseImage.romMem sparseBit 512 s
  fr : ∃ fr, Saved t fr ∧ BitVec.ofInt 64 (fr .s50) = L.v ∧ BitVec.ofInt 64 (fr .s58) = L.d ∧
    BitVec.ofInt 64 (fr .s60) = t.regs.r8.toBitVec ∧ BitVec.ofInt 64 (fr .s68) = L.e ∧
    s.dmem =⋆ (frameS t.regs.rsp.toBitVec).At fr ⋆ X
  r12 : s.regs.r12 = t.regs.rdi
  r11 : s.regs.r11 = t.regs.rsi
  r14 : s.regs.r14 = t.regs.rdx
  r15 : s.regs.r15.toBitVec.setWidth 32 = t.regs.rcx.toBitVec.setWidth 32
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 M
  rsi : s.regs.rsi = t.regs.rsi

theorem stackInt_elim {m : Mem 64} {a : BitVec 64} {x : Int} {F : Mem 64 → Prop}
    (h : m =⋆ StackInt a x ⋆ F) :
    ∃ v : BitVec 64, v.setWidth 32 = BitVec.ofInt 32 x ∧ m =⋆ cell 8 a v.toInt ⋆ F := by
  obtain ⟨m1, m2, hu, hd, ⟨v, hv, h1⟩, h2⟩ := h
  exact ⟨v, hv, m1, m2, hu, hd, h1, h2⟩

/-- A component of `X` next to the frame. -/
theorem pro_get {m : Mem 64} {r : BitVec 64} {fr : RSF → Int} {X C XC : Mem 64 → Prop}
    (h : m =⋆ (frameS r).At fr ⋆ X) (e : X = C ⋆ XC) : m =⋆ C ⋆ ((frameS r).At fr ⋆ XC) := by
  rw [e, sep_comm_l] at h; exact h

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- Directives 0-10 (the pushes). -/
theorem pro_push (t : MachineData) (X : Mem 64 → Prop) (fr0 : RSF → Int)
    (hm : t.dmem =⋆ (frameS t.regs.rsp.toBitVec).At fr0 ⋆ X) (hdf : t.df = false)
    (hrom : RomInv sparseImage.romMem sparseBit 512 t) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun s' => s'.pc = refineSgProg.toExecutable.addrOf 11 ∧ ProPush t X s'.data)
      ⟨t, refineSgProg.toExecutable.addrOf 0⟩ := by
  have hF0 := (frameS t.regs.rsp.toBitVec).load hm .r15
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hF0 (by simp (config := { zetaDelta := true }) only [frameS, RSF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt _ _ 8 _ = dm0
  obtain ⟨hm0, hab0⟩ := pro_push_store hm hrom.2 .r15 hA
    (by simp (config := { zetaDelta := true }) only [RSF.off]; bv_omega) rfl
  clear hA
  sym =>
  kstep 2
  tactic =>
  have hF1 := (frameS t.regs.rsp.toBitVec).load hm0 .r14
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hF1 (by simp (config := { zetaDelta := true }) only [frameS, RSF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := pro_push_store hm0 hab0 .r14 hA
    (by simp (config := { zetaDelta := true }) only [RSF.off]; bv_omega) rfl
  clear hA
  sym =>
  kstep 1
  tactic =>
  have hF2 := (frameS t.regs.rsp.toBitVec).load hm1 .r13
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hF2 (by simp (config := { zetaDelta := true }) only [frameS, RSF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := pro_push_store hm1 hab1 .r13 hA
    (by simp (config := { zetaDelta := true }) only [RSF.off]; bv_omega) rfl
  clear hA
  have hF3 := (frameS t.regs.rsp.toBitVec).load hm2 .r12
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hF3 (by simp (config := { zetaDelta := true }) only [frameS, RSF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt _ _ 8 _ = dm3
  obtain ⟨hm3, hab3⟩ := pro_push_store hm2 hab2 .r12 hA
    (by simp (config := { zetaDelta := true }) only [RSF.off]; bv_omega) rfl
  clear hA
  sym =>
  kstep 1
  tactic =>
  have hF4 := (frameS t.regs.rsp.toBitVec).load hm3 .rbp
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hF4 (by simp (config := { zetaDelta := true }) only [frameS, RSF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt _ _ 8 _ = dm4
  obtain ⟨hm4, hab4⟩ := pro_push_store hm3 hab3 .rbp hA
    (by simp (config := { zetaDelta := true }) only [RSF.off]; bv_omega) rfl
  clear hA
  have hF5 := (frameS t.regs.rsp.toBitVec).load hm4 .rbx
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hF5 (by simp (config := { zetaDelta := true }) only [frameS, RSF.off]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt _ _ 8 _ = dm5
  obtain ⟨hm5, hab5⟩ := pro_push_store hm4 hab4 .rbx hA
    (by simp (config := { zetaDelta := true }) only [RSF.off]; bv_omega) rfl
  clear hA
  sym =>
  kstep 1
  tactic =>
  rename_i vsp _
  have hvsp : vsp = t.regs.rsp.toBitVec - 184#64 := by
    simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value vsp
  subst hvsp
  refine .done _ ⟨rfl, rfl, hdf, ⟨hrom.1, hab5⟩, ⟨_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hm5⟩, rfl, rfl, rfl, rfl,
    ?_, rfl, rfl⟩
  all_goals try (simp [setF]; done)
  apply BitVec.eq_of_toNat_eq
  simp

set_option maxHeartbeats 4000000 in
/-- Directives 11-19: the graph's array pointers and `numcells` into the frame, `n`, `m`. -/
theorem pro_args (t : MachineData) (X : Mem 64 → Prop) (s : MachineData) (L : SgLoc) (n M : Nat)
    (pact pcode : BitVec 64) (Xv Xd Xe Xn XM : Mem 64 → Prop)
    (hP : ProPush t X s)
    (hXv : X = cell 8 (t.regs.rdi.toBitVec + 8) (ptr L.v) ⋆ Xv)
    (hXd : X = cell 8 (t.regs.rdi.toBitVec + 24) (ptr L.d) ⋆ Xd)
    (hXe : X = cell 8 (t.regs.rdi.toBitVec + 32) (ptr L.e) ⋆ Xe)
    (hXn : X = StackInt (t.regs.rsp.toBitVec + 32) n ⋆ Xn)
    (hXM : X = StackInt (t.regs.rsp.toBitVec + 24) M ⋆ XM)
    (hn : n < 2 ^ 31) (hM : M < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun s' => s'.pc = refineSgProg.toExecutable.addrOf 20 ∧ ProArgs t L n M X s'.data)
      ⟨s, refineSgProg.toExecutable.addrOf 11⟩ := by
  obtain ⟨fr, hsv, hm⟩ := hP.fr
  have hrsp := hP.rsp
  have h1 := pro_get hm hXv
  obtain ⟨vn, hvn, h2⟩ := stackInt_elim (pro_get hm hXn)
  have h2' := cell8_load4 h2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hP.rdi, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2' ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ((frameS t.regs.rsp.toBitVec).load hm .s60) ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl] <;> simp only [frameS, RSF.off] <;> bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hA : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := pro_push_store hm hP.rom.2 .s60 hA
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl] <;> simp only [RSF.off] <;> bv_omega) rfl
  clear hA
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ((frameS t.regs.rsp.toBitVec).load hm1 .s50) ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 80) = 80#64 from rfl] <;> simp only [frameS, RSF.off] <;> bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hA : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := pro_push_store hm1 hab1 .s50 hA
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 80) = 80#64 from rfl] <;> simp only [RSF.off] <;> bv_omega) rfl
  clear hA
  have h3 := pro_get hm2 hXd
  obtain ⟨vM, hvM, h4⟩ := stackInt_elim (pro_get hm2 hXM)
  have h4' := cell8_load4 h4
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    kaddr; rw [hP.rdi, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4' ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 208) = 208#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ((frameS t.regs.rsp.toBitVec).load hm2 .s58) ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 88) = 88#64 from rfl] <;> simp only [frameS, RSF.off] <;> bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hA : Mem.storeInt _ _ 8 _ = dm3
  obtain ⟨hm3, hab3⟩ := pro_push_store hm2 hab2 .s58 hA
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 88) = 88#64 from rfl] <;> simp only [RSF.off] <;> bv_omega) rfl
  clear hA
  have h5 := pro_get hm3 hXe
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h5 ?_
    kaddr; rw [hP.rdi, show BitVec.ofInt 64 (Int64.toInt 32) = 32#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ((frameS t.regs.rsp.toBitVec).load hm3 .s68) ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 104) = 104#64 from rfl] <;> simp only [frameS, RSF.off] <;> bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hA : Mem.storeInt _ _ 8 _ = dm4
  obtain ⟨hm4, hab4⟩ := pro_push_store hm3 hab3 .s68 hA
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 104) = 104#64 from rfl] <;> simp only [RSF.off] <;> bv_omega) rfl
  clear hA
  refine .done _ ⟨rfl, hrsp, hP.df, ⟨hP.rom.1, hab4⟩, ⟨_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hm4⟩,
    hP.r12, hP.r11, hP.r14, hP.r15, ?_, ?_, hP.rsi⟩
  all_goals try (simp [setF, hsv.rbx, hsv.rbp, hsv.r12, hsv.r13, hsv.r14, hsv.r15]; done)
  all_goals try (simp only [setF, ↓reduceIte, reduceCtorEq, BitVec.ofInt_toInt, ofNat_toNat_bv,
    RSF.width, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, hP.r8]; done)
  · show BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt))) = _
    rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, hvn, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' hn
  · show (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vM.toInt)))).setWidth 32 = _
    rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, hvM, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp

end

end Track4.Sp.Fn.RefineSg
