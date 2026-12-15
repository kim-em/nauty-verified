import Track4.Sp.Fn.Harness.MainG

/-!
# The sparse `main` (chunk 0): the degree loop (`L401140`, idx 71..83)

* `h71_seg` (71..73) / `i92_seg` (92..94): `0x10(%rsp) = rdx`, `call nv_read`.
* `h74_body` (74..83): `d[i] = eax`, `v[i] = r14`, `r14 += d[i]`, `rdx += 4`; back to
  `L401140` or on to `addrOf 84`.
* `deg_loop`: the loop in the process, by induction on `n - i`; exits with
  `r14 = G.neighbors.size`, `d = degree`, `v = offsets` (`DL G pd pv R n`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN

theorem idx_addr (p x k : Nat) (hp : p < 2 ^ 62) (hx : x < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 (BitVec.ofNat 64 p).toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 x).toNat).toInt * ((k : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = BitVec.ofNat 64 (p + k * x) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Track4.Sp.toInt_ofNat64 (by omega), Track4.Sp.toInt_ofNat64 (by omega),
    show Int64.toInt 0 = 0 from rfl, BitVec.setWidth_eq,
    show ((x : Int) * ((k : Nat) : Int)) = ((k * x : Nat) : Int) by push_cast; exact Int.mul_comm _ _,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero, BitVec.ofNat_add]

theorem pull3 {A B C D W : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ W)))) :
    m =⋆ D ⋆ (A ⋆ (B ⋆ (C ⋆ W))) := sep_eqv (by ac_rfl) h

theorem pull4 {A B C D E W : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ W))))) :
    m =⋆ E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ W)))) := sep_eqv (by ac_rfl) h

theorem pull5 {A B C D E G W : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (G ⋆ W)))))) :
    m =⋆ G ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ W))))) := sep_eqv (by ac_rfl) h


/-- The degree array after `i` degrees were read. -/
def dPre {n : Nat} (G : Hex.SparseGraph n) (i : Nat) : Nat → Int :=
  fun v => if v < i then (MainDefs.deg G v : Int) else 0

/-- The `v` array after `i` degrees were read. -/
def vPre {n : Nat} (G : Hex.SparseGraph n) (i : Nat) : Nat → Int :=
  fun v => if v < i then (G.offsets[v]! : Int) else 0

theorem dPre_succ {n : Nat} (G : Hex.SparseGraph n) (i : Nat) :
    upd (dPre G i) i (MainDefs.deg G i : Int) = dPre G (i + 1) := by
  funext v; unfold upd dPre
  by_cases h : v = i
  · subst h; simp
  · by_cases h' : v < i
    · simp [h, h', show v < i + 1 by omega]
    · simp [h, h', show ¬ v < i + 1 by omega]

theorem vPre_succ {n : Nat} (G : Hex.SparseGraph n) (i : Nat) :
    upd (vPre G i) i (G.offsets[i]! : Int) = vPre G (i + 1) := by
  funext v; unfold upd vPre
  by_cases h : v = i
  · subst h; simp
  · by_cases h' : v < i
    · simp [h, h', show v < i + 1 by omega]
    · simp [h, h', show ¬ v < i + 1 by omega]

theorem degInts_drop {n : Nat} (G : Hex.SparseGraph n) {i : Nat} (hi : i < n) :
    (MainDefs.degInts G).drop i = (MainDefs.deg G i : Int) :: (MainDefs.degInts G).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [MainDefs.degInts_length]; exact hi), MainDefs.degInts_get G hi]

theorem degInts_drop_full {n : Nat} (G : Hex.SparseGraph n) : (MainDefs.degInts G).drop n = [] :=
  List.drop_of_length_le (Nat.le_of_eq (MainDefs.degInts_length G))

theorem cell_owned {m : Mem 64} {k : Nat} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell k a v ⋆ F) : m =⋆ Owned k a ⋆ F :=
  sep_mono (fun _ h => ⟨_, Int.toBytes_length k _, h⟩) (fun _ h => h) h

theorem swap23 {m : Mem 64} {A B C F : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ F))) :
    m =⋆ A ⋆ (C ⋆ (B ⋆ F)) := sep_eqv (by ac_rfl) h

/-- The degree loop's frame at `L401140` after `i` degrees. -/
def DL {n : Nat} (G : Hex.SparseGraph n) (pd pv : Nat) (R : BitVec 64) (i : Nat) : Mem 64 → Prop :=
  Owned 8 (R + 16) ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G i) n ⋆
    (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G i) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
    (cell 8 (R + 72) (pv : Int) ⋆ cell 8 (R + 8) ((4 * n : Nat) : Int)))))

section H
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 71..73 (`L401140`): `mov %rdx,0x10(%rsp); call nv_read` (return `addrOf 74`). -/
theorem h71_seg (s : MachineData) (x : Nat) (X : Mem 64 → Prop) (hx : x < 2 ^ 63)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 x)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 16) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 74 + 51574 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 74) (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 16) (x : Int) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 71⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hn0 := hA ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn1 : dm1 =⋆ cell 8 (R + 16) (x : Int) ⋆ _ := cell_rw hn0
    (by rw [hrdx, Track4.Sp.toInt_ofNat64 hx])
  clear hA
  obtain ⟨b1, hb1, hF1⟩ := Owned.elim (sep_swap hn1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb1
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }) [hR], rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, store_at hF1 hb1 (by simp (config := { zetaDelta := true }) [hR]) _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 92..94 (`L401198`): `mov %rdx,0x10(%rsp); call t3s_nv_read_e` (return `addrOf 95`). -/
theorem i92_seg (s : MachineData) (x : Nat) (X : Mem 64 → Prop) (hx : x < 2 ^ 63)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 x)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 16) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 95 + 55774 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 95) (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 16) (x : Int) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 92⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hn0 := hA ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn1 : dm1 =⋆ cell 8 (R + 16) (x : Int) ⋆ _ := cell_rw hn0
    (by rw [hrdx, Track4.Sp.toInt_ofNat64 hx])
  clear hA
  obtain ⟨b1, hb1, hF1⟩ := Owned.elim (sep_swap hn1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb1
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }) [hR], rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, store_at hF1 hb1 (by simp (config := { zetaDelta := true }) [hR]) _⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
/-- idx 74..83: after `nv_read()` returned `d[i] = dg`: `d[i]`, `v[i] = off` stored, `r14 += dg`,
`rdx += 4`, to `L401140` (`addrOf 71`) unless `rdx` reached `4 n` (`addrOf 84`). -/
theorem h74_body (s : MachineData) (n i pd pv off dg : Nat) (dv vv : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (hn : n ≤ 65536) (hpd : pd + 4 * n ≤ 2 ^ 47) (hpv : pv + 8 * n ≤ 2 ^ 47)
    (hoff : off ≤ 2 ^ 32) (hdg : dg ≤ 65536)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 dg)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 off)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 88) (pd : Int) ⋆
      (cell 8 (s.regs.rsp.toBitVec + 16) ((4 * i : Nat) : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆ (cell 8 (s.regs.rsp.toBitVec + 72) (pv : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 pv) vv n ⋆
      (cell 8 (s.regs.rsp.toBitVec + 8) ((4 * n : Nat) : Int) ⋆ X)))))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => (if i + 1 = n then st.pc = chunk000.toExecutable.addrOf 84
          else st.pc = chunk000.toExecutable.addrOf 71) ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r15 = s.regs.r15 ∧
        st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * (i + 1)) ∧
        st.data.regs.r14.toBitVec = BitVec.ofNat 64 (off + dg) ∧
        (st.data.dmem =⋆ CellsAt 8 (BitVec.ofNat 64 pv) (upd vv i (off : Int)) n ⋆
          (cell 8 (s.regs.rsp.toBitVec + 72) (pv : Int) ⋆
          (CellsAt 4 (BitVec.ofNat 64 pd) (upd dv i (dg : Int)) n ⋆
          (cell 8 (s.regs.rsp.toBitVec + 88) (pd : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 16) ((4 * i : Nat) : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 8) ((4 * n : Nat) : Int) ⋆ X)))))))
      ⟨s, chunk000.toExecutable.addrOf 74⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hm0 : s.dmem =⋆ Eq ((Int.toBytes 8 (pd : Int)).At (R + 88)) ⋆ _ := hm
  have hm1 : s.dmem =⋆ Eq ((Int.toBytes 8 ((4 * i : Nat) : Int)).At (R + 16)) ⋆ _ := sep_swap hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ld8_nat (by omega : pd < 2 ^ 63), ld8_nat (by omega : 4 * i < 2 ^ 63)]
  obtain ⟨F, hF⟩ := CellsAt.load (pull2 hm) hi
  have hca : cellAddr 4 (BitVec.ofNat 64 pd) i = BitVec.ofNat 64 (pd + 1 * (4 * i)) := by
    simp only [cellAddr, BitVec.ofNat_add, Nat.one_mul]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF (by
      simp (config := { zetaDelta := true }) only [address_size]
      rw [idx_addr _ _ _ (by omega) (by omega), hca])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ CellsAt 4 (BitVec.ofNat 64 pd) (upd dv i (dg : Int)) n ⋆
      (cell 8 (R + 88) (pd : Int) ⋆ (cell 8 (R + 16) ((4 * i : Nat) : Int) ⋆
      (cell 8 (R + 72) (pv : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) vv n ⋆
      (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆ X))))) := by
    rw [← hA]
    refine store_cells (pull2 hm) hi ?_ ?_
    · simp (config := { zetaDelta := true }) only [address_size]
      rw [idx_addr _ _ _ (by omega) (by omega)]; exact hca.symm
    · rw [← UInt64.toNat_toBitVec, hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact toInt32_ofNat (by omega)
  clear hA hF F
  have hm2 := pull3 hm1
  have hm2' : dm1 =⋆ Eq ((Int.toBytes 8 (pv : Int)).At (R + 72)) ⋆ _ := hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm2' (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [ld8_nat (by omega : pv < 2 ^ 63)]
  rename_i va
  have hva : BitVec.signExtend 64 (BitVec.setWidth 32 va) = BitVec.ofNat 64 dg := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax, sw_ofNat]
    exact sext_small (by omega)
  simp only [hva]
  clear hva
  obtain ⟨F2, hF2⟩ := CellsAt.load (pull4 hm2) hi
  have hcv : cellAddr 8 (BitVec.ofNat 64 pv) i = BitVec.ofNat 64 (pv + 2 * (4 * i)) := by
    simp only [cellAddr, BitVec.ofNat_add]; congr 2; omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF2 (by
      simp (config := { zetaDelta := true }) only [address_size]
      rw [idx_addr _ _ _ (by omega) (by omega), hcv])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm3 : dm2 =⋆ CellsAt 8 (BitVec.ofNat 64 pv) (upd vv i (off : Int)) n ⋆
      (cell 8 (R + 72) (pv : Int) ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (upd dv i (dg : Int)) n ⋆
      (cell 8 (R + 88) (pd : Int) ⋆ (cell 8 (R + 16) ((4 * i : Nat) : Int) ⋆
      (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆ X))))) := by
    rw [← hA2]
    refine store_cells (pull4 hm2) hi ?_ ?_
    · simp (config := { zetaDelta := true }) only [address_size]
      rw [idx_addr _ _ _ (by omega) (by omega)]; exact hcv.symm
    · rw [hr14, Track4.Sp.toInt_ofNat64 (by omega)]
  clear hA2 hF2 F2
  have hm4 : dm2 =⋆ Eq ((Int.toBytes 8 ((4 * n : Nat) : Int)).At (R + 8)) ⋆ _ :=
    pull5 hm3
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm4 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v14 _ vdx _ vc _
  have hv14 : v14 = BitVec.ofNat 64 (off + dg) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr14]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value v14; subst hv14
  have hvdx : vdx = BitVec.ofNat 64 (4 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value vdx; subst hvdx
  have hvc : (vc == BitVec.zero 64) = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ld8_nat (by omega : 4 * n < 2 ^ 63)]
    rw [ofNat_eqz (by omega) (by omega)]
    by_cases h : i + 1 = n <;> simp [h] <;> omega
  simp only [hvc]
  sym =>
  kstep 1
  tactic =>
  by_cases hl : i + 1 = n
  · simp only [hvc, hl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm3⟩
  · simp only [hvc, hl, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm3⟩



set_option maxHeartbeats 16000000 in
/-- The degree loop (`L401140`), from `i` degrees read to all `n`, in the process: per vertex
`nv_read()` gives `d[i]`, `v[i] = r14 = offsets[i]`, `r14 += d[i]`. -/
theorem deg_loop {n : Nat} (G : Hex.SparseGraph n) (rest : List Int) (R : BitVec 64)
    (pd pv : Nat) (W : Mem 64 → Prop) (vbx vbp v12 v13 v15 : UInt64)
    (out0 : List (Nat × List UInt8)) (hn : n ≤ 65536) (hpd : pd + 4 * n ≤ 2 ^ 47)
    (hpv : pv + 8 * n ≤ 2 ^ 47) (hal : R.toNat % 16 = 0) {P : Proc → Prop}
    (hk : ∀ (os' : OS) (s' : MachineData) (I' : List UInt8), s'.regs.rsp.toBitVec = R →
      s'.df = false → s'.regs.rbx = vbx → s'.regs.rbp = vbp → s'.regs.r12 = v12 →
      s'.regs.r13 = v13 → s'.regs.r15 = v15 →
      s'.regs.r14.toBitVec = BitVec.ofNat 64 G.neighbors.size → os'.out = out0 →
      LinesLeft rest I' →
      (s'.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os'.stdin I' ⋆ (DL G pd pv R n ⋆ W))) → TT s' →
      Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 84⟩, os', none⟩) :
    ∀ (j i : Nat) (os : OS) (s : MachineData) (I : List UInt8), n - i = j → i < n →
      os.out = out0 → s.regs.rsp.toBitVec = R → s.df = false → s.regs.rbx = vbx →
      s.regs.rbp = vbp → s.regs.r12 = v12 → s.regs.r13 = v13 → s.regs.r15 = v15 →
      s.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * i) →
      s.regs.r14.toBitVec = BitVec.ofNat 64 G.offsets[i]! →
      LinesLeft ((MainDefs.degInts G).drop i ++ rest) I →
      (s.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os.stdin I ⋆ (DL G pd pv R i ⋆ W))) → TT s →
      Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 71⟩, os, none⟩ := by
  intro j
  induction j with
  | zero => intro i _ _ _ hj hi; omega
  | succ j ih =>
  intro i os s I hj hi hout hsp hdf hbx hbp h12 h13 h15 hdx h14 hll hm htt
  rw [degInts_drop G hi, List.cons_append] at hll
  have hdg := MainDefs.deg_le G hi
  have hoff := MainDefs.offsets_le G i (by omega)
  have hoff' : G.offsets[i]! ≤ 2 ^ 32 := by
    have : i * n ≤ 65536 * 65536 := Nat.mul_le_mul (by omega) hn
    omega
  unfold DL at hm
  have hm0 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 16) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (InState os.stdin I ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G i) n ⋆
      (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G i) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
      (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆ W))))))) := by
    rw [hsp]; exact sep_eqv (by ac_rfl) hm
  refine rdcall (ret := chunk000.toExecutable.addrOf 74) (MainDefs.deg G i : Int) _ I
    (cell 8 (R + 16) ((4 * i : Nat) : Int) ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G i) n ⋆
      (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G i) n ⋆ (cell 8 (R + 88) (pd : Int) ⋆
      (cell 8 (R + 72) (pv : Int) ⋆ (cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆ W))))))
    (fun d => d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.r13 = s.regs.r13 ∧ d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15)
    hal htt c0_read74 (by omega) (by omega) hll ?_ ?_
  · rw [sparseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', h1, h2, h3, h4, h5, h6, hm'⟩ =>
      ⟨hpc, by rw [hrsp, hsp], by rw [hdf', hdf], ⟨h1, h2, h3, h4, h5, h6⟩,
        by rw [hsp] at hm'; exact swap23 hm'⟩)
      (chunk000_eventually' (h71_seg s (4 * i) _ (by omega) hdx hm0))
  rintro d s1 os1 I1 ⟨q1, q2, q3, q4, q5, q6⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hsp1 hdf1 hrax1 hout1
    hll1 hm1 htt1
  have hm1' : s1.dmem =⋆ cell 8 (s1.regs.rsp.toBitVec + 88) (pd : Int) ⋆
      (cell 8 (s1.regs.rsp.toBitVec + 16) ((4 * i : Nat) : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) (dPre G i) n ⋆ (cell 8 (s1.regs.rsp.toBitVec + 72) (pv : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 pv) (vPre G i) n ⋆
      (cell 8 (s1.regs.rsp.toBitVec + 8) ((4 * n : Nat) : Int) ⋆
      (Owned 8 (R - 8) ⋆ (InState os1.stdin I1 ⋆ W))))))) := by
    rw [hsp1]; exact sep_eqv (by ac_rfl) hm1
  refine lift_tt (by
    rw [sparseImage_exe]
    exact chunk000_eventually' (h74_body s1 n i pd pv G.offsets[i]! (MainDefs.deg G i) (dPre G i)
      (vPre G i) _ hi hn hpd hpv hoff' (by omega)
      (by rw [hrax1, BitVec.ofInt_natCast]) (by rw [s14, q5, h14]) hm1')) htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hbx2, hbp2, h122, h132, h152, hdx2, h142, hm2⟩ htt2
  simp only at hpc2 hsp2 hdf2 hbx2 hbp2 h122 h132 h142 h152 hdx2 hm2 htt2
  rw [hsp1] at hm2
  rw [dPre_succ, show (G.offsets[i]! : Int) = (G.offsets[i]! : Int) from rfl, vPre_succ] at hm2
  have hof := MainDefs.offsets_succ G hi
  have hm2' : s2.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os1.stdin I1 ⋆ (DL G pd pv R (i + 1) ⋆ W)) := by
    have := cell_owned (pull4 hm2)
    unfold DL; exact sep_eqv (by ac_rfl) this
  by_cases hl : i + 1 = n
  · rw [if_pos hl] at hpc2
    subst hpc2
    rw [hl, degInts_drop_full, List.nil_append] at hll1
    rw [hl] at hm2'
    exact hk os1 s2 I1 (by rw [hsp2, hsp1]) (by rw [hdf2, hdf1]) (by rw [hbx2, sbx, q1, hbx])
      (by rw [hbp2, sbp, q2, hbp]) (by rw [h122, s12, q3, h12]) (by rw [h132, s13, q4, h13])
      (by rw [h152, s15, q6, h15])
      (by rw [h142, ← hof, hl, Hex.SparseGraph.offset_last]) (hout1.trans hout) hll1 hm2' htt2
  · rw [if_neg hl] at hpc2
    subst hpc2
    exact ih (i + 1) os1 s2 I1 (by omega) (by omega) (hout1.trans hout) (by rw [hsp2, hsp1])
      (by rw [hdf2, hdf1]) (by rw [hbx2, sbx, q1, hbx]) (by rw [hbp2, sbp, q2, hbp])
      (by rw [h122, s12, q3, h12]) (by rw [h132, s13, q4, h13]) (by rw [h152, s15, q6, h15])
      hdx2 (by rw [h142, hof]) hll1 hm2' htt2



end H
end Track4.Sp.Fn.Harness.Main
