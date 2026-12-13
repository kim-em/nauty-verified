import Track4.Sp.Fn.UpdatecanSgPro

/-!
# `updatecan_sg`: `DYNALLOC1(int, work1, work1_sz, n)` (chunk 48, indices 31..53, 137..146)

`za_spec` (index 31: `lea (,%rcx,4), %rdi`, spill `edx`, `r8`, `work1_sz = n`, spill `rcx`,
`call nauty_zalloc`), `zb_spec` (back: reload, `work1 = p`, `alloc_error` not taken as `p > 0`),
`fcall_spec` (index 137: spill, `call free(work1)`), `fb_spec` (back from `free`: reload,
`jmp` to index 31). gcc spills the 32-bit `samerows` into 8-byte frame slots (`slot_store4`,
`slot_load4`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.UpdatecanSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (BodyMem CallMem Fr SgS VC DC EC rest_load rest_store sep_conv
  slot_load slot_store sep_at_eq storeInt_congr ptr_bv cret_load call_mem)

attribute [local instance] chunk048_layout

/-! ## 32-bit spills into 8-byte slots -/

/-- An 8-byte slot whose low half was overwritten with `v`. -/
def W4 (v u : Int) : Int := Int.ofBytes (Int.toBytes 4 v ++ Int.toBytes 4 (u / 256 / 256 / 256 / 256))

theorem toBytes8_split (u : Int) :
    Int.toBytes 8 u = Int.toBytes 4 u ++ Int.toBytes 4 (u / 256 / 256 / 256 / 256) := by
  simp only [Int.toBytes, List.cons_append, List.nil_append]

theorem toBytes8_W4 (v u : Int) :
    Int.toBytes 8 (W4 v u) = Int.toBytes 4 v ++ Int.toBytes 4 (u / 256 / 256 / 256 / 256) := by
  unfold W4
  rw [Int.toBytes_ofBytes 8 _ (by simp [Int.toBytes_length])]
  exact List.take_of_length_le (by simp [Int.toBytes_length])

theorem slot_store4 {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 15) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 120) i) {v w : Int} (hv : v = w) :
    m.storeInt a 4 v =⋆ BodyMem r (upd vs i (W4 w (vs i))) ra X := by
  subst ha hv
  unfold BodyMem Fr at h ⊢
  obtain ⟨F, hF⟩ := CellsAt.focus 8 (r - 120) vs 15 i hi
  have e1 := hF (vs i); rw [upd_self] at e1
  rw [e1] at h; rw [hF]
  have h1 : m =⋆ Eq ((Int.toBytes 4 (vs i)).At (cellAddr 8 (r - 120) i)) ⋆
      (Eq ((Int.toBytes 4 (vs i / 256 / 256 / 256 / 256)).At (cellAddr 8 (r - 120) i + 4)) ⋆
      (F ⋆ (Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆ (RetCell ra r ⋆ X))))) := by
    have h' : m =⋆ cell 8 (cellAddr 8 (r - 120) i) (vs i) ⋆ (F ⋆ (Owned 24 (r - 152) ⋆
        (Owned 8 (r - 128) ⋆ (RetCell ra r ⋆ X)))) := sep_conv (by ac_rfl) h
    unfold cell at h'
    rw [toBytes8_split, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
      Int.toBytes_length] at h'
    exact sep_conv (by rw [sep_assoc]; rfl) h'
  have h2 := Mem.storeInt_sep _ 4 _ _ m ⟨h1, Int.toBytes_length _ _⟩ v
  have h3 : m.storeInt (cellAddr 8 (r - 120) i) 4 v =⋆ cell 8 (cellAddr 8 (r - 120) i) (W4 v (vs i)) ⋆
      (F ⋆ (Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆ (RetCell ra r ⋆ X)))) := by
    unfold cell
    rw [toBytes8_W4, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), Int.toBytes_length,
      sep_assoc]
    exact h2
  exact sep_conv (by ac_rfl) h3

theorem slot_lo4 {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 15) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (vs i)).At (cellAddr 8 (r - 120) i)) ⋆ F := by
  obtain ⟨F, hF⟩ := slot_load h hi
  rw [toBytes8_split, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), sep_assoc] at hF
  exact ⟨_, hF⟩

theorem slot_load4 {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 15) {v u : Int} (hv : vs i = W4 v u) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 v).At (cellAddr 8 (r - 120) i)) ⋆ F := by
  obtain ⟨F, hF⟩ := slot_load h hi
  rw [hv, toBytes8_W4, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), sep_assoc] at hF
  exact ⟨_, hF⟩

/-! ## The reallocation -/

/-- The registers at index 31 (and 44). -/
structure U31 (t : MachineData) (sg c pl : BitVec 64) (sr n : Nat) (cl : SgLoc) (s : MachineData) :
    Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  r8 : s.regs.r8.toBitVec = sg
  r15 : s.regs.r15.toBitVec = c
  rbx : s.regs.rbx.toBitVec = pl
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 sr
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = 0#64
  r13 : s.regs.r13.toBitVec = cl.v
  r14 : s.regs.r14.toBitVec = cl.d

theorem UR.u31 {t : MachineData} {sg c pl : BitVec 64} {sr n : Nat} {cl : SgLoc} {s : MachineData}
    (h : UR t sg c pl sr n cl s) : U31 t sg c pl sr n cl s :=
  ⟨h.df, h.rsp, h.r8, h.r15, h.rbx, h.rdx, h.rcx, h.rbp, h.r12, h.r13, h.r14⟩

/-- The callee-saved registers across a call (`rsp` at the callee's return-address cell `r - d`). -/
structure ZRg (t : MachineData) (c pl : BitVec 64) (n : Nat) (cl : SgLoc) (d : Nat)
    (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 d
  r15 : s.regs.r15.toBitVec = c
  rbx : s.regs.rbx.toBitVec = pl
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = 0#64
  r13 : s.regs.r13.toBitVec = cl.v
  r14 : s.regs.r14.toBitVec = cl.d

set_option maxRecDepth 100000 in
theorem c48a36 : chunk048.toExecutable.addrOf 36 = 0x409284 := by decide

theorem toInt32_ofNat {x : Nat} (h : x < 2 ^ 31) : (BitVec.ofNat 32 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem setW_toInt {x : Nat} (h : x < 2 ^ 31) : (BitVec.setWidth 32 (BitVec.ofNat 64 x)).toInt = x := by
  rw [BitVec.setWidth_ofNat_of_le (by omega)]
  exact toInt32_ofNat h

theorem store_eq {m : Mem 64} {a a' : BitVec 64} {k : Nat} {v w : Int} (ha : a = a') (hv : v = w) :
    m.storeInt a k v = m.storeInt a' k w := ha ▸ hv ▸ rfl

section Realloc
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat) (sr : Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)

/-- At the call to `nauty_zalloc(4 n)`. -/
def ZCall (W : Mem 64 → Prop) (b : NausparseF → Int) (st : MachineState) : Prop :=
  st.pc = chunk048.toExecutable.addrOf 38 + -29214 ∧ ∃ vs, SlOk t L cl vs ∧
    vs 5 = (n : Int) ∧ vs 6 = sg.toInt ∧ (∃ u, vs 7 = W4 sr u) ∧ ZRg t c pl n cl 128 st.data ∧
    st.data.regs.rdi.toNat = 4 * n ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk048.toExecutable.addrOf 38) vs ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W (setF b .work1Sz n) Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 31: `lea (,%rcx,4), %rdi`, spill `edx`, `r8`, `work1_sz = n`, spill `rcx`, `call`. -/
theorem za_spec (W : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int) (hsl : SlOk t L cl vs)
    (s : MachineData) (hR : U31 t sg c pl sr n cl s) (hn : n < 2 ^ 30) (hsr : sr < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    Eventually (step1 chunk048.toExecutable)
      (ZCall t ra G sg L c cl pl lab sr Z nde nv lens vv dv ev W b)
      ⟨s, chunk048.toExecutable.addrOf 31⟩ := by
  obtain ⟨F7, h7⟩ := slot_lo4 hmem (i := 7) (by omega)
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq h7 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h7 F7
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 7 (W4 sr (vs 7))) ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) := by
    rw [← hd1]; exact slot_store4 hmem (by omega) (by saddr; rw [hR.rsp]; try bv_omega)
      (by simp only [ofNat32_toNat, hR.rdx]; exact setW_toInt (by omega))
  clear hd1 hmem
  obtain ⟨F6, h6⟩ := slot_load hm1 (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h6 F6
  generalize hd2 : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd vs 7 (W4 sr (vs 7))) 6 sg.toInt) ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) := by
    rw [← hd2]; exact slot_store' hm1 (by omega) (by saddr; rw [hR.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, hR.r8])
  clear hd2 hm1
  obtain ⟨F5, h5⟩ := ns_load' hm2 .work1Sz
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h5 ?_
    simp only [address_size, rip_addr, c48a36]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h5 F5
  generalize hd3 : Mem.storeInt _ _ _ _ = dm3
  have hm3 : dm3 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd vs 7 (W4 sr (vs 7))) 6 sg.toInt) ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W (setF b .work1Sz n) Z) := by
    rw [← hd3]
    rw [store_eq (a' := nausparseR.addr .work1Sz) (w := (n : Int))
      (by simp only [address_size, rip_addr, c48a36]; decide)
      (by simp only [ofNat_toNat_bv, hR.rcx]; rw [toInt_ofNat64 (by omega)])]
    exact ns_store' hm2 .work1Sz n
  clear hd3 hm2
  obtain ⟨F4, h4⟩ := slot_load hm3 (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h4 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h4 F4
  generalize hd4 : Mem.storeInt _ _ _ _ = dm4
  have hm4 : dm4 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd (upd vs 7 (W4 sr (vs 7))) 6 sg.toInt) 5
      (n : Int)) ra (UX G sg L c cl pl lab nde nv lens vv dv ev W (setF b .work1Sz n) Z) := by
    rw [← hd4]; exact slot_store' hm3 (by omega) (by saddr; rw [hR.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, hR.rcx]; rw [toInt_ofNat64 (by omega)])
  clear hd4 hm3
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm4)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 128 := by
    simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega
  clear_value r9; subst hr9
  have hm5 := call_mem hm4 (chunk048.toExecutable.addrOf 38)
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  refine .done _ ⟨rfl, _, ?_, by simp [upd], by simp [upd], ⟨vs 7, by simp [upd]⟩,
    ⟨hR.df, ?_, hR.r15, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14⟩, ?_, hm5⟩
  · obtain ⟨⟨h9, h10, h11, h12, h13, h14⟩, s0, s1, s2, s3, s4⟩ := hsl
    exact ⟨⟨by simp [upd, h9], by simp [upd, h10], by simp [upd, h11], by simp [upd, h12],
      by simp [upd, h13], by simp [upd, h14]⟩, by simp [upd, s0], by simp [upd, s1],
      by simp [upd, s2], by simp [upd, s3], by simp [upd, s4]⟩
  · show t.regs.rsp.toBitVec - 128 = t.regs.rsp.toBitVec - BitVec.ofNat 64 128; rfl
  · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, hR.rcx,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero]
    rw [toInt_ofNat64 (by omega)]
    show (BitVec.ofInt 64 0 + BitVec.ofInt 64 ((n : Int) * ((4 : Nat) : Int))).toNat = 4 * n
    rw [show (n : Int) * ((4 : Nat) : Int) = ((4 * n : Nat) : Int) by omega, BitVec.ofInt_natCast,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.toNat_ofNat]
    omega

set_option maxRecDepth 100000 in
theorem c48a42 : chunk048.toExecutable.addrOf 42 = 0x4092a2 := by decide
set_option maxRecDepth 100000 in
theorem c48a140 : chunk048.toExecutable.addrOf 140 = 0x4093e1 := by decide

theorem zext32 {x : Nat} (h : x < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (x : Int)))) = BitVec.ofNat 64 x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem toInt_bv64 (x : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toInt)) = x := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `nauty_zalloc` with `p > 0`: reload `rcx`, `r8`, `work1 = p`, reload `edx`; the
`je alloc_error` (index 43) is not taken. -/
theorem zb_spec (Q : MachineState → Prop) (W : Mem 64 → Prop) (b : NausparseF → Int)
    (vs : Nat → Int) (h5 : vs 5 = (n : Int)) (h6 : vs 6 = sg.toInt) (u : Int) (h7 : vs 7 = W4 sr u)
    (s : MachineData) (hR : ZRg t c pl n cl 120 s) (hn : n < 2 ^ 30) (hsr : sr < 2 ^ 30) (p : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp : p < 2 ^ 63)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z))
    (K : ∀ s', U31 t sg c pl sr n cl s' →
      (s'.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
        (UX G sg L c cl pl lab nde nv lens vv dv ev W (setF b .work1 (p : Int)) Z)) →
      Eventually (step1 chunk048.toExecutable) Q ⟨s', chunk048.toExecutable.addrOf 44⟩) :
    Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 38⟩ := by
  obtain ⟨F5, h5'⟩ := slot_load hmem (i := 5) (by omega)
  obtain ⟨F6, h6'⟩ := slot_load hmem (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5' (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6' (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  clear h5' h6' F5 F6
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [hrax, BitVec.and_self, ofNat_toNat_bv,
      Nat.shiftRight_zero, ofNat_toNat_u64]
  clear_value vt; subst hvt
  obtain ⟨F3, h3⟩ := ns_load' hmem .work1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    simp only [address_size, rip_addr, c48a42]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W (setF b .work1 (p : Int)) Z) := by
    rw [← hd1, store_eq (a' := nausparseR.addr .work1) (w := (p : Int))
      (by simp only [address_size, rip_addr, c48a42]; decide)
      (by simp only [ofNat_toNat_bv, hrax]; rw [toInt_ofNat64 hp])]
    exact ns_store' hmem .work1 p
  clear hd1 hmem
  obtain ⟨F7, h7'⟩ := slot_load4 hm1 (i := 7) (by omega) h7
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h7' (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rw [IsautomSg.beq_zero_ofNat (by omega)]
  simp only [show p ≠ 0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  rw [h5, h6, ofInt_ofBytes_toBytes 64 8 rfl, toInt_bv64, BitVec.ofInt_natCast] 
  refine K _ ⟨hR.df, by simp only [hR.rsp]; rfl, rfl, hR.r15, hR.rbx, ?_, rfl, hR.rbp, hR.r12,
    hR.r13, hR.r14⟩ hm1
  simp only [zext32 (show sr < 2 ^ 31 by omega)]

/-- At the call to `free(work1)`. -/
def FCall (W : Mem 64 → Prop) (b : NausparseF → Int) (st : MachineState) : Prop :=
  st.pc = chunk048.toExecutable.addrOf 143 + -30079 ∧ ∃ vs, SlOk t L cl vs ∧
    vs 5 = sg.toInt ∧ vs 7 = (n : Int) ∧ (∃ u, vs 6 = W4 sr u) ∧ ZRg t c pl n cl 128 st.data ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk048.toExecutable.addrOf 143) vs ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 137: spill `rdi`, `rdi = work1`, spill `rcx`, `edx`, `call free`. -/
theorem fcall_spec (W : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int) (hsl : SlOk t L cl vs)
    (s : MachineData) (hR : UR t sg c pl sr n cl s) (hn : n < 2 ^ 30) (hsr : sr < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    Eventually (step1 chunk048.toExecutable)
      (FCall t ra G sg L c cl pl lab sr Z nde nv lens vv dv ev W b)
      ⟨s, chunk048.toExecutable.addrOf 137⟩ := by
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 5) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h5 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h5 F5
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 5 sg.toInt) ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) := by
    rw [← hd1]; exact slot_store' hmem (by omega) (by saddr; rw [hR.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, hR.rdi])
  clear hd1 hmem
  obtain ⟨F2, h2⟩ := ns_load' hm1 .work1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    simp only [address_size, rip_addr, c48a140]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h2 F2
  obtain ⟨F7, h7⟩ := slot_load hm1 (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h7 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h7 F7
  generalize hd2 : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd vs 5 sg.toInt) 7 (n : Int)) ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) := by
    rw [← hd2]; exact slot_store' hm1 (by omega) (by saddr; rw [hR.rsp]; try bv_omega)
      (by simp only [ofNat_toNat_bv, hR.rcx]; rw [toInt_ofNat64 (by omega)])
  clear hd2 hm1
  obtain ⟨F6, h6⟩ := slot_lo4 hm2 (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h6 F6
  generalize hd3 : Mem.storeInt _ _ _ _ = dm3
  have hm3 : dm3 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd (upd vs 5 sg.toInt) 7 (n : Int)) 6
      (W4 sr (upd (upd vs 5 sg.toInt) 7 (n : Int) 6))) ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z) := by
    rw [← hd3]; exact slot_store4 hm2 (by omega) (by saddr; rw [hR.rsp]; try bv_omega)
      (by simp only [ofNat32_toNat, hR.rdx]; exact setW_toInt (by omega))
  clear hd3 hm2
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm3)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 128 := by
    simp (config := { zetaDelta := true }) only [hR.rsp]; bv_omega
  clear_value r9; subst hr9
  have hm4 := call_mem hm3 (chunk048.toExecutable.addrOf 143)
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  refine .done _ ⟨rfl, _, ?_, by simp [upd], by simp [upd], ⟨vs 6, by simp [upd]⟩,
    ⟨hR.df, ?_, hR.r15, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14⟩, hm4⟩
  · obtain ⟨⟨h9, h10, h11, h12, h13, h14⟩, s0, s1, s2, s3, s4⟩ := hsl
    exact ⟨⟨by simp [upd, h9], by simp [upd, h10], by simp [upd, h11], by simp [upd, h12],
      by simp [upd, h13], by simp [upd, h14]⟩, by simp [upd, s0], by simp [upd, s1],
      by simp [upd, s2], by simp [upd, s3], by simp [upd, s4]⟩
  · show t.regs.rsp.toBitVec - 128 = t.regs.rsp.toBitVec - BitVec.ofNat 64 128; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `free`: reload `rcx`, `edx`, `r8`; `jmp` to index 31, then `za_spec`. -/
theorem fb_spec (W : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int) (hsl : SlOk t L cl vs)
    (h5 : vs 5 = sg.toInt) (h7 : vs 7 = (n : Int)) (u : Int) (h6 : vs 6 = W4 sr u)
    (s : MachineData) (hR : ZRg t c pl n cl 120 s) (hn : n < 2 ^ 30) (hsr : sr < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev W b Z)) :
    Eventually (step1 chunk048.toExecutable)
      (ZCall t ra G sg L c cl pl lab sr Z nde nv lens vv dv ev W b)
      ⟨s, chunk048.toExecutable.addrOf 143⟩ := by
  obtain ⟨F7, h7'⟩ := slot_load hmem (i := 7) (by omega)
  obtain ⟨F6, h6'⟩ := slot_load4 hmem (i := 6) (by omega) h6
  obtain ⟨F5, h5'⟩ := slot_load hmem (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h7' (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6' (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5' (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rw [h5, h7, toInt_bv64, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  exact za_spec t ra G sg L c cl pl lab sr Z nde nv lens vv dv ev W b vs hsl _
    ⟨hR.df, by simp only [hR.rsp]; rfl, rfl, hR.r15, hR.rbx,
      by simp only [zext32 (show sr < 2 ^ 31 by omega)], rfl, hR.rbp, hR.r12, hR.r13, hR.r14⟩
    hn hsr hmem

end Realloc

end Track4.Sp.Fn.UpdatecanSg
