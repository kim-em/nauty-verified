import Track4.Sp.Fn.Harness.MainH

/-!
# The sparse `main` (chunk 0): `nde`, the `e` allocation and the edge loop (idx 84..101, 246..250)

* `i84z_seg` / `i84p_seg` (84..88): `sg.nde = r14`; `nde = 0` jumps to `L4013ed` (`addrOf 246`),
  otherwise `call nauty_zalloc(4 nde)` (return `addrOf 89`).
* `i246_seg` (246..248): `call nauty_zalloc(4)` (return `addrOf 249`); `i249_seg` (249..250):
  `sg.e` stored, to `L4011b8` (`addrOf 101`).
* `i89_seg` (89..91): `rdx = 0`, `sg.e` stored, to `L401198` (`addrOf 92`).
* `i95_body` (95..100): `e[j] = eax`, `rdx = j + 1`; back to `L401198` or on to `addrOf 101`.
* `edge_loop`: the loop in the process, by induction on `nde - j`; exits with `e = neighbors`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN

/-- The `e` array after `j` neighbours were read. -/
def ePre {n : Nat} (G : Hex.SparseGraph n) (j : Nat) : Nat → Int :=
  fun x => if x < j then ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor x : Int) else 0

theorem ePre_succ {n : Nat} (G : Hex.SparseGraph n) (j : Nat) :
    upd (ePre G j) j ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int) =
      ePre G (j + 1) := by
  funext v; unfold upd ePre
  by_cases h : v = j
  · subst h; simp
  · by_cases h' : v < j
    · simp [h, h', show v < j + 1 by omega]
    · simp [h, h', show ¬ v < j + 1 by omega]

theorem ePre_zero {n : Nat} (G : Hex.SparseGraph n) : ePre G 0 = fun _ => 0 := by
  funext v; simp [ePre]

theorem ePre_full {n : Nat} (G : Hex.SparseGraph n) (a : BitVec 64) :
    CellsAt 4 a (ePre G G.neighbors.size) G.neighbors.size =
      CellsAt 4 a (fun j => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int))
        G.neighbors.size :=
  CellsAt.congr (fun j hj => by simp [ePre, hj])

theorem neighbor_lt {n : Nat} (G : Hex.SparseGraph n) {j : Nat} (hj : j < G.neighbors.size) :
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j < n := by
  rw [Hex.GraphIso.Nauty.Sparse.Graph.neighbor_ofGraph G j hj]; exact (G.neighbors[j]).isLt

theorem nbrInts_drop {n : Nat} (G : Hex.SparseGraph n) {j : Nat} (hj : j < G.neighbors.size) :
    (MainDefs.nbrInts G).drop j =
      ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int) ::
        (MainDefs.nbrInts G).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [MainDefs.nbrInts_length]; exact hj),
    MainDefs.nbrInts_get G hj]

theorem nbrInts_drop_full {n : Nat} (G : Hex.SparseGraph n) :
    (MainDefs.nbrInts G).drop G.neighbors.size = [] :=
  List.drop_of_length_le (Nat.le_of_eq (MainDefs.nbrInts_length G))

theorem mi_ite_True {α : Sort _} {h : Decidable True} (a b : α) : @ite α True h a b = a :=
  match h with | isTrue _ => rfl | isFalse h => (h trivial).elim
theorem mi_ite_False {α : Sort _} {h : Decidable False} (a b : α) : @ite α False h a b = b :=
  match h with | isFalse _ => rfl | isTrue h => h.elim

/-- The edge loop's frame at `L401198` after `j` neighbours. -/
def EL {n : Nat} (G : Hex.SparseGraph n) (pe : Nat) (R : BitVec 64) (j : Nat) : Mem 64 → Prop :=
  Owned 8 (R + 16) ⋆ (CellsAt 4 (BitVec.ofNat 64 pe) (ePre G j) G.neighbors.size ⋆
    cell 8 (R + 96) (pe : Int))

theorem nbrInts_drop_getD {n : Nat} (G : Hex.SparseGraph n) {i m : Nat}
    (h : i + m < G.neighbors.size) :
    ((MainDefs.nbrInts G).drop i).getD m 0 =
      ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (i + m) : Int) := by
  have h' : m < ((MainDefs.nbrInts G).drop i).length := by
    rw [List.length_drop, MainDefs.nbrInts_length]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h', Option.getD_some, List.getElem_drop]
  exact MainDefs.nbrInts_get G h

/-- The values `t3s_nv_read_e` stores at iteration `i` (`m` of them) are `ePre`'s. -/
theorem fillE_ePre {n : Nat} (G : Hex.SparseGraph n) (i m : Nat) (h : i + m < G.neighbors.size) :
    Track3.SpNvReadE.fillE (ePre G i) i (((MainDefs.nbrInts G).drop i).take m) = ePre G (i + m) := by
  funext x
  have hl : (((MainDefs.nbrInts G).drop i).take m).length = m := by
    rw [List.length_take, List.length_drop, MainDefs.nbrInts_length]; omega
  unfold Track3.SpNvReadE.fillE ePre
  rw [hl]
  by_cases h1 : i ≤ x ∧ x < i + m
  · rw [if_pos h1, if_pos (by omega)]
    have hx : x - i < (((MainDefs.nbrInts G).drop i).take m).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some,
      List.getElem_take, List.getElem_drop,
      MainDefs.nbrInts_get G (j := i + (x - i)) (by omega), show i + (x - i) = x by omega]
  · rw [if_neg h1]
    by_cases h2 : x < i
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

section I
attribute [local instance] chunk000_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 84..86 with `nde = 0`: `mov %r14,0x40(%rsp); test %r14,%r14; je L4013ed` (taken). -/
theorem i84z_seg (s : MachineData) (X : Mem 64 → Prop)
    (hr14 : s.regs.r14.toBitVec = 0#64)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 64) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 246 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 64) ((0 : Nat) : Int) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 84⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hn0 := hA ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn1 : dm1 =⋆ cell 8 (R + 64) ((0 : Nat) : Int) ⋆ _ := cell_rw hn0
    (by rw [hr14]; rfl)
  clear hA
  sym =>
  kstep 1
  tactic =>
  rename_i v1 _
  have hv1 : v1 = 0#64 := by simp (config := { zetaDelta := true }) [hr14]
  clear_value v1; subst hv1
  have hz : (0#64 == BitVec.zero 64) = true := by decide
  simp only [hz]
  sym =>
  kstep 1
  tactic =>
  simp only [mi_ite_True]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn1⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 84..88 with `0 < nde`: `sg.nde = r14`, the `je` not taken, `lea 0(,%r14,4),%rdi;
call nauty_zalloc` (return `addrOf 89`). -/
theorem i84p_seg (s : MachineData) (nde : Nat) (X : Mem 64 → Prop) (h0 : 0 < nde)
    (hnde : nde ≤ 2 ^ 32) (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 nde)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 64) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 89 + 3813 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toNat = 4 * nde ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 89) (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 64) (nde : Int) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 84⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hn0 := hA ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn1 : dm1 =⋆ cell 8 (R + 64) (nde : Int) ⋆ _ := cell_rw hn0
    (by rw [hr14, Track4.Sp.toInt_ofNat64 (by omega)])
  clear hA
  sym =>
  kstep 1
  tactic =>
  rename_i v1 _
  have hv1 : v1 = BitVec.ofNat 64 nde := by
    apply BitVec.eq_of_toNat_eq; simp (config := { zetaDelta := true }) [hr14] <;> omega
  clear_value v1; subst hv1
  have hz : (BitVec.ofNat 64 nde == BitVec.zero 64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  simp only [hz]
  sym =>
  kstep 1
  tactic =>
  simp only [mi_ite_False]
  sym =>
  kstep 1
  tactic =>
  obtain ⟨b1, hb1, hF1⟩ := Owned.elim (sep_swap hn1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, by simp (config := { zetaDelta := true }) [hR], rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, store_at hF1 hb1 (by simp (config := { zetaDelta := true }) [hR]) _⟩
  simp (config := { zetaDelta := true }) [hr14, Track4.Sp.toInt_ofNat64 (by omega : nde < 2 ^ 63)]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 246..248 (`L4013ed`, `nde = 0`): `mov $4,%edi; call nauty_zalloc` (return `addrOf 249`). -/
theorem i246_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 249 + 3193 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toNat = 4 * 1 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 249) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 246⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b1, hb1, hF1⟩ := Owned.elim hm
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hF1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb1
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, by simp (config := { zetaDelta := true }) [hR], rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, store_at hF1 hb1 (by simp (config := { zetaDelta := true }) [hR]) _⟩
  simp (config := { zetaDelta := true }) <;> rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 249..250: `mov %rax,0x60(%rsp); jmp L4011b8` (`sg.e`, to `addrOf 101`). -/
theorem i249_seg (s : MachineData) (pe : Nat) (X : Mem 64 → Prop) (hpe : pe < 2 ^ 47)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 pe)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 96) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 101 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 96) (pe : Int) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 249⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hn0 := hA ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn1 : dm1 =⋆ cell 8 (R + 96) (pe : Int) ⋆ _ := cell_rw hn0
    (by rw [hrax, Track4.Sp.toInt_ofNat64 (by omega)])
  clear hA
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn1⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 89..91: `xor %edx,%edx; mov %rax,0x60(%rsp); nop` (`sg.e`, to `L401198`, `addrOf 92`). -/
theorem i89_seg (s : MachineData) (pe : Nat) (X : Mem 64 → Prop) (hpe : pe < 2 ^ 47)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 pe)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 96) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 92 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.regs.rdx.toBitVec = BitVec.ofNat 64 0 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 96) (pe : Int) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 89⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vdx _
  have hvdx : vdx = 0#32 := by simp (config := { zetaDelta := true })
  clear_value vdx; subst hvdx
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hn0 := hA ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn1 : dm1 =⋆ cell 8 (R + 96) (pe : Int) ⋆ _ := cell_rw hn0
    (by rw [hrax, Track4.Sp.toInt_ofNat64 (by omega)])
  clear hA
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, hn1⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 95..100: after `nv_read()` returned `u`: `rdx = j` (`0x10`), `rcx = e` (`0x60`),
`e[j] = eax`, `rdx = j + 1`, `cmp %r14,%rdx`; back to `L401198` (`addrOf 92`) or on to
`addrOf 101`. -/
theorem i95_body (s : MachineData) (nde j pe u : Nat) (ev : Nat → Int) (X : Mem 64 → Prop)
    (hj : j < nde) (hnde : nde ≤ 2 ^ 32) (hpe : pe + 4 * nde ≤ 2 ^ 47) (hu : u < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 u)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 nde)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 16) (j : Int) ⋆
      (cell 8 (s.regs.rsp.toBitVec + 96) (pe : Int) ⋆ (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => (if j + 1 = nde then st.pc = chunk000.toExecutable.addrOf 101
          else st.pc = chunk000.toExecutable.addrOf 92) ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (j + 1) ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 pe) (upd ev j (u : Int)) nde ⋆
          (cell 8 (s.regs.rsp.toBitVec + 16) (j : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 96) (pe : Int) ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 95⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hm0 : s.dmem =⋆ Eq ((Int.toBytes 8 (j : Int)).At (R + 16)) ⋆ _ := hm
  have hm1 : s.dmem =⋆ Eq ((Int.toBytes 8 (pe : Int)).At (R + 96)) ⋆ _ := sep_swap hm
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
  simp only [ld8_nat (by omega : pe < 2 ^ 63), ld8_nat (by omega : j < 2 ^ 63)]
  obtain ⟨F, hF⟩ := CellsAt.load (pull2 hm) hj
  have hca : cellAddr 4 (BitVec.ofNat 64 pe) j = BitVec.ofNat 64 (pe + 4 * j) := by
    simp only [cellAddr, BitVec.ofNat_add]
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
  have hm2 : dm1 =⋆ CellsAt 4 (BitVec.ofNat 64 pe) (upd ev j (u : Int)) nde ⋆
      (cell 8 (R + 16) (j : Int) ⋆ (cell 8 (R + 96) (pe : Int) ⋆ X)) := by
    rw [← hA]
    refine store_cells (pull2 hm) hj ?_ ?_
    · simp (config := { zetaDelta := true }) only [address_size]
      rw [idx_addr _ _ _ (by omega) (by omega)]; exact hca.symm
    · rw [← UInt64.toNat_toBitVec, hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact toInt32_ofNat (by omega)
  clear hA hF F
  sym =>
  kstep 2
  tactic =>
  rename_i vdx _ vc _
  have hvdx : vdx = BitVec.ofNat 64 (j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value vdx; subst hvdx
  have hvc : (vc == BitVec.zero 64) = decide (j + 1 = nde) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr14]
    rw [ofNat_eqz (by omega) (by omega)]
  sym =>
  kstep 1
  tactic =>
  by_cases hl : j + 1 = nde
  · simp only [hvc, hl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm2⟩
  · simp only [hvc, hl, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm2⟩

/-- **Requirement (c): what `t3s_nv_read_e` clobbers is dead at `.L13`.** Beyond `nv_read`'s
`Fix` (`rax`, `rcx`, `rdx`, the flags) it clobbers `rsi`, `r8`, `r9`, `r10` and `r11`. From the
call's return point `addrOf 95`, the loop body (`i95_body`: `rdx` and `rcx` reloaded from the
stack before any use, `e[j] = eax`, `rdx = j + 1`, then back to `L401198`, whose
`mov %rdx, 16(%rsp)` reads that new `rdx`, or on to `addrOf 101`, from where `edge_loop`'s
continuation `hk` assumes only `rsp`, `df`, the callee-saved registers and memory) runs the same
whatever `rcx`, `rdx`, `rsi`, `rdi`, `r8`..`r11` and the flags hold: any `s'` that agrees with `s`
on `rax`, `rsp`, `df`, the callee-saved registers and memory reaches the post `i95_body` gives
for `s`. -/
theorem l13_dead (s s' : MachineData) (nde j pe u : Nat) (ev : Nat → Int) (X : Mem 64 → Prop)
    (hj : j < nde) (hnde : nde ≤ 2 ^ 32) (hpe : pe + 4 * nde ≤ 2 ^ 47) (hu : u < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 u)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 nde)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 16) (j : Int) ⋆
      (cell 8 (s.regs.rsp.toBitVec + 96) (pe : Int) ⋆ (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ X)))
    (h1 : s'.regs.rax = s.regs.rax) (h2 : s'.regs.rsp = s.regs.rsp) (h3 : s'.df = s.df)
    (h4 : SavedRegs s s') (h5 : s'.dmem = s.dmem) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => (if j + 1 = nde then st.pc = chunk000.toExecutable.addrOf 101
          else st.pc = chunk000.toExecutable.addrOf 92) ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (j + 1) ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 pe) (upd ev j (u : Int)) nde ⋆
          (cell 8 (s.regs.rsp.toBitVec + 16) (j : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 96) (pe : Int) ⋆ X))))
      ⟨s', chunk000.toExecutable.addrOf 95⟩ := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h4
  have h := i95_body s' nde j pe u ev X hj hnde hpe hu (by rw [h1]; exact hrax)
    (by rw [g5]; exact hr14) (by rw [h5, h2]; exact hm)
  rw [h2, h3, g1, g2, g3, g4, g5, g6] at h
  exact h

set_option maxHeartbeats 16000000 in
/-- The edge loop (`L401198`), from `i` neighbours read to all `nde`, in the process: per entry
`nv_read()` gives `e[i]`. -/
theorem edge_loop {n : Nat} (G : Hex.SparseGraph n) (rest : List Int) (R : BitVec 64)
    (pe : Nat) (W : Mem 64 → Prop) (vbx vbp v12 v13 v14 v15 : UInt64)
    (out0 : List (Nat × List UInt8)) (hn : n ≤ 65536) (hnde : G.neighbors.size ≤ 2 ^ 32)
    (hpe : pe + 4 * G.neighbors.size ≤ 2 ^ 47) (hal : R.toNat % 16 = 0)
    (hv14 : v14.toBitVec = BitVec.ofNat 64 G.neighbors.size) {P : Proc → Prop}
    (hk : ∀ (os' : OS) (s' : MachineData) (I' : List UInt8), s'.regs.rsp.toBitVec = R →
      s'.df = false → s'.regs.rbx = vbx → s'.regs.rbp = vbp → s'.regs.r12 = v12 →
      s'.regs.r13 = v13 → s'.regs.r14 = v14 → s'.regs.r15 = v15 → os'.out = out0 →
      LinesLeft rest I' →
      (s'.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os'.stdin I' ⋆ (EL G pe R G.neighbors.size ⋆ W))) →
      TT s' →
      Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 101⟩, os', none⟩) :
    ∀ (j i : Nat) (os : OS) (s : MachineData) (I : List UInt8), G.neighbors.size - i = j →
      i < G.neighbors.size →
      os.out = out0 → s.regs.rsp.toBitVec = R → s.df = false → s.regs.rbx = vbx →
      s.regs.rbp = vbp → s.regs.r12 = v12 → s.regs.r13 = v13 → s.regs.r14 = v14 →
      s.regs.r15 = v15 → s.regs.rdx.toBitVec = BitVec.ofNat 64 i →
      LinesLeft ((MainDefs.nbrInts G).drop i ++ rest) I →
      (s.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os.stdin I ⋆ (EL G pe R i ⋆ W))) → TT s →
      Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 92⟩, os, none⟩ := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
  intro i os s I hj hi hout hsp hdf hbx hbp h12 h13 h14 h15 hdx hll hm htt
  unfold EL at hm
  have hm0 : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec + 16) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
      (InState os.stdin I ⋆ (CellsAt 4 (BitVec.ofNat 64 pe) (ePre G i) G.neighbors.size ⋆
      (cell 8 (R + 96) (pe : Int) ⋆ W)))) := by
    rw [hsp]; exact sep_eqv (by ac_rfl) hm
  have hb : ∀ y ∈ (MainDefs.nbrInts G).drop i, -2 ^ 63 ≤ y ∧ y < 2 ^ 63 := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_drop]
    have hk' : i + k < G.neighbors.size := by
      rw [List.length_drop, MainDefs.nbrInts_length] at hk; omega
    rw [MainDefs.nbrInts_get G hk']
    have := neighbor_lt G hk'
    omega
  refine rdcall_e (ret := chunk000.toExecutable.addrOf 95) ((MainDefs.nbrInts G).drop i) rest I pe
    G.neighbors.size i (ePre G i) W
    (fun d => d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r12 = s.regs.r12 ∧
      d.regs.r13 = s.regs.r13 ∧ d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15)
    hal htt hb hll (by rw [List.length_drop, MainDefs.nbrInts_length]) hi hnde hpe ?_ ?_
  · rw [sparseImage_exe]
    exact eventually_weaken _ _ _ _ (fun st ⟨hpc, hrsp, hdf', h1, h2, h3, h4, h5, h6, hm'⟩ =>
      ⟨hpc.trans c0_reade95, by rw [hrsp, hsp], by rw [hdf', hdf], by rw [h5, h14]; exact hv14,
        ⟨h1, h2, h3, h4, h5, h6⟩,
        by rw [hsp] at hm'; unfold Track3.SpNvReadE.EFr; exact sep_eqv (by ac_rfl) hm'⟩)
      (chunk000_eventually' (i92_seg s i _ (by omega) hdx hm0))
  rintro d s1 os1 I1 m ⟨q1, q2, q3, q4, q5, q6⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hsp1 hdf1 hkm
    hrax1 hout1 hll1 hm1 htt1
  have hlt : i + m < G.neighbors.size := by omega
  have hu := neighbor_lt G hlt
  have hgetD : ((MainDefs.nbrInts G).drop i).getD m 0 =
      ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (i + m) : Int) := by
    rw [nbrInts_drop_getD G hlt]
  have hfill : Track3.SpNvReadE.fillE (ePre G i) i (((MainDefs.nbrInts G).drop i).take m) =
      ePre G (i + m) := fillE_ePre G i m hlt
  have hm1' : s1.dmem =⋆ cell 8 (s1.regs.rsp.toBitVec + 16) ((i + m : Nat) : Int) ⋆
      (cell 8 (s1.regs.rsp.toBitVec + 96) (pe : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 pe) (ePre G (i + m)) G.neighbors.size ⋆
      (Owned 8 (R - 8) ⋆ (InState os1.stdin I1 ⋆ W)))) := by
    rw [hsp1, ← hfill]; unfold Track3.SpNvReadE.EFr at hm1; exact sep_eqv (by ac_rfl) hm1
  refine lift_tt (by
    rw [sparseImage_exe]
    exact chunk000_eventually' (i95_body s1 G.neighbors.size (i + m) pe
      ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (i + m)) (ePre G (i + m)) _ hlt hnde
      hpe (by omega) (by rw [hrax1, hgetD, BitVec.ofInt_natCast]) (by rw [s14, q5, h14, hv14])
      hm1')) htt1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hbx2, hbp2, h122, h132, h142, h152, hdx2, hm2⟩ htt2
  simp only at hpc2 hsp2 hdf2 hbx2 hbp2 h122 h132 h142 h152 hdx2 hm2 htt2
  rw [hsp1] at hm2
  rw [ePre_succ] at hm2
  have hm2' : s2.dmem =⋆ Owned 8 (R - 8) ⋆ (InState os1.stdin I1 ⋆ (EL G pe R (i + m + 1) ⋆ W)) := by
    have := cell_owned (sep_swap hm2)
    unfold EL; exact sep_eqv (by ac_rfl) this
  have hdrop : ((MainDefs.nbrInts G).drop i).drop (m + 1) = (MainDefs.nbrInts G).drop (i + m + 1) := by
    rw [List.drop_drop, Nat.add_assoc]
  rw [hdrop] at hll1
  by_cases hl : i + m + 1 = G.neighbors.size
  · rw [if_pos hl] at hpc2
    subst hpc2
    rw [hl, nbrInts_drop_full, List.nil_append] at hll1
    rw [hl] at hm2'
    exact hk os1 s2 I1 (by rw [hsp2, hsp1]) (by rw [hdf2, hdf1]) (by rw [hbx2, sbx, q1, hbx])
      (by rw [hbp2, sbp, q2, hbp]) (by rw [h122, s12, q3, h12]) (by rw [h132, s13, q4, h13])
      (by rw [h142, s14, q5, h14]) (by rw [h152, s15, q6, h15]) (hout1.trans hout) hll1 hm2' htt2
  · rw [if_neg hl] at hpc2
    subst hpc2
    exact ih (G.neighbors.size - (i + m + 1)) (by omega) (i + m + 1) os1 s2 I1 rfl (by omega)
      (hout1.trans hout) (by rw [hsp2, hsp1])
      (by rw [hdf2, hdf1]) (by rw [hbx2, sbx, q1, hbx]) (by rw [hbp2, sbp, q2, hbp])
      (by rw [h122, s12, q3, h12]) (by rw [h132, s13, q4, h13]) (by rw [h142, s14, q5, h14])
      (by rw [h152, s15, q6, h15]) hdx2 hll1 hm2' htt2

end I
end Track4.Sp.Fn.Harness.Main
