import Track4.Fn.Harness.MainE
import Track4.Fn.Memset

/-!
# `main` (chunk 0): reading the edge count and clearing the graph (`0x4010e7`..`0x40112d`)

`rd61_seg`: idx 61..64 (`rbx = lab`, `r12d = maxc`, `rbp = g`, `call nv_read`).
`m65_seg`: idx 65..75 (the edge count saved, `memset(g, 0, 8 m n)` called; the `jae` at
`0x40110d` that skips it is not taken: `0 < 8 m n` and `g + 8 m n ≤ 2^47`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure

theorem ld8_nat {v : Nat} (hv : v < 2 ^ 63) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (v : Int))) = BitVec.ofNat 64 v := by
  rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]

theorem sw32_nat {v : Nat} (hv : v < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 v := by
  rw [sw_ofNat, zx_ofNat hv]

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α} (hf : Function.Injective f)
    (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hab e => hab (hf e)) h

theorem pair_code_inj {n a b c d : Nat} (hb : b < n) (hd : d < n) (h : a * n + b = c * n + d) :
    a = c ∧ b = d := by
  have h1 : (a * n + b) / n = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (c * n + d) / n = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
  have hac : a = c := by rw [← h1, ← h2, h]
  subst hac
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- An encoded edge list has fewer than `n (n - 1) / 2` edges: the edges, their reverses and the
loops are distinct pairs. -/
theorem edges_len {n : Nat} (es : List (Fin n × Fin n)) (hnd : es.Nodup)
    (hasym : ∀ u v, (u, v) ∈ es → (v, u) ∉ es) (hloop : ∀ e ∈ es, e.1 ≠ e.2) :
    2 * es.length + n ≤ n * n := by
  let code : Fin n × Fin n → Nat := fun p => p.1.val * n + p.2.val
  have hinj : Function.Injective code := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    obtain ⟨h1, h2⟩ := pair_code_inj b.isLt d.isLt h
    simp only [Prod.mk.injEq]; exact ⟨Fin.ext h1, Fin.ext h2⟩
  have hsw : (es.map Prod.swap).Nodup := nodup_map_inj (fun x y h => by
    have := congrArg Prod.swap h; simpa using this) hnd
  have hdg : ((List.finRange n).map (fun u => (u, u))).Nodup :=
    nodup_map_inj (fun x y h => by simpa using congrArg Prod.fst h) (List.nodup_finRange n)
  have h1 : (es ++ es.map Prod.swap).Nodup := by
    refine List.nodup_append.mpr ⟨hnd, hsw, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact hasym y.2 y.1 ha hy
  have h2 : (es ++ es.map Prod.swap ++ (List.finRange n).map (fun u => (u, u))).Nodup := by
    refine List.nodup_append.mpr ⟨h1, hdg, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨u, -, hu⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha
    · exact hloop _ ha (by rw [← hu])
    · obtain ⟨y, hy, hy'⟩ := List.mem_map.mp ha
      refine hloop y hy ?_
      have e1 := congrArg Prod.fst (hy'.trans hu.symm)
      have e2 := congrArg Prod.snd (hy'.trans hu.symm)
      simp at e1 e2; rw [e2, ← e1]
  have hsub : (es ++ es.map Prod.swap ++ (List.finRange n).map (fun u => (u, u))).map code ⊆
      List.range (n * n) := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_range, code]
    have hp1 := p.1.isLt; have hp2 := p.2.isLt
    have : (p.1.val + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hp1
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hlen := List.Nodup.length_le_of_subset (nodup_map_inj hinj h2) hsub
  simp only [List.length_map, List.length_append, List.length_finRange, List.length_range] at hlen
  omega

theorem edges_lt {n : Nat} (es : List (Fin n × Fin n)) (hnd : es.Nodup)
    (hasym : ∀ u v, (u, v) ∈ es → (v, u) ∉ es) (hloop : ∀ e ∈ es, e.1 ≠ e.2) (hn0 : 0 < n)
    (hn : n ≤ 65536) : es.length < 2 ^ 31 := by
  have h := edges_len es hnd hasym hloop
  have : n * n ≤ 65536 * 65536 := Nat.mul_le_mul hn hn
  omega

/-- A call of `memset(d, 0, L)` at the end of a step1 segment, in the process. -/
theorem mcall {P : Proc → Prop} {os : OS} {init : MachineState} {ret target : Int64}
    {S : BitVec 64} (d : BitVec 64) (L : Nat) (F : Mem 64 → Prop)
    (Q : MachineData → Prop) (hS : S.toNat % 16 = 0) (ht : TT init.data)
    (htgt : target = denseMemset)
    (hseg : Eventually (step1 denseImage.exe) (fun st => st.pc = target ∧
      st.data.regs.rsp.toBitVec = S - 8 ∧ st.data.df = false ∧ st.data.regs.rdi.toBitVec = d ∧
      st.data.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧ st.data.regs.rdx.toBitVec.toNat = L ∧
      Q st.data ∧ (st.data.dmem =⋆ RetCell ret (S - 8) ⋆ (Owned L d ⋆ F))) init)
    (hk : ∀ dd s, Q dd → SavedRegs dd s → s.regs.rsp.toBitVec = S → s.df = false →
      (s.dmem =⋆ Owned 8 (S - 8) ⋆ (Zeros L d ⋆ F)) → TT s →
      Eventually (Proc.step denseImage) P ⟨⟨s, ret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨init, os, none⟩ := by
  refine lift_tt hseg ht ?_
  rintro ⟨dd, pc⟩ ⟨hpc, hrsp, hdf, hdi, hsi, hdx, hq, hm⟩ htt
  simp only at hpc hrsp hdf hdi hsi hdx hq hm htt ⊢
  subst hpc
  rw [htgt]
  refine ProcSpec.call (ProcSpec.tt (dense_memset_spec d 0 L F ret))
    ⟨⟨⟨?_, hdf, ?_⟩, hdi, hsi, hdx⟩, htt⟩ ?_
  · show dd.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; bv_omega
  · rw [hrsp, reserve0, emp_sep]; exact hm
  rintro os' s ⟨⟨rfl, ⟨hrsp', hdf', hsav, hm'⟩, -⟩, htt'⟩
  rw [hrsp, reserve0, emp_sep] at hm'
  exact hk dd s hq hsav (by rw [hrsp', hrsp]; bv_omega) hdf' hm' htt'

theorem cell8_split {m : Mem 64} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell 8 a v ⋆ F) : m =⋆ Owned 4 a ⋆ (Owned 4 (a + 4) ⋆ F) := by
  have h' : m =⋆ Owned 8 a ⋆ F := by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h; exact ⟨m1, m2, hu, hd, owned_of_cell h1, h2⟩
  rw [show (8 : Nat) = 4 + 4 from rfl, Owned.split 4 4 a (by omega), sep_assoc] at h'
  exact h'

theorem sep_eqv {m : Mem 64} {P Q : Mem 64 → Prop} (e : P = Q) (h : m =⋆ P) : m =⋆ Q := e ▸ h

section Seg
attribute [local instance] chunk000_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 61: `mov 0x30(%rsp),%rbx` (lab). -/
theorem rd61a_seg (s : MachineData) (pl : Nat) (X : Mem 64 → Prop) (hpl : pl < 2 ^ 47)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 48) (pl : Int) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 62 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.regs.rbx.toBitVec = BitVec.ofNat 64 pl ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 61⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl1 : s.dmem =⋆ Eq ((Int.toBytes 8 (pl : Int)).At (R + 48)) ⋆ X := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (v := pl) (by omega)]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 62: `mov %ebp,%r12d`. -/
theorem rd62_seg (s : MachineData) (mx : Nat) (hmx : mx < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 mx) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 63 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 mx ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 62⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq,
    UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat]
  rw [← UInt64.toNat_toBitVec, hrbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    zx_ofNat (by omega)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 63: `mov 0x38(%rsp),%rbp` (g). -/
theorem rd63_seg (s : MachineData) (pg : Nat) (X : Mem 64 → Prop) (hpg : pg < 2 ^ 47)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 56) (pg : Int) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 64 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 pg ∧ st.data.regs.r12 = s.regs.r12 ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 63⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (pg : Int)).At (R + 56)) ⋆ X := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (v := pg) (by omega)]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 64: `call nv_read`. -/
theorem rd64_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 65 + 38279 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 65) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 64⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 65..67: `mov %eax,0x30(%rsp); mov %rax,%r9; mov 0x20(%rsp),%rax`. -/
theorem m65_seg (s : MachineData) (ne L : Nat) (X : Mem 64 → Prop) (hne : ne < 2 ^ 31)
    (hL : L < 2 ^ 47) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 ne)
    (hm : s.dmem =⋆ Owned 4 (s.regs.rsp.toBitVec + 48) ⋆ (cell 8 (s.regs.rsp.toBitVec + 32) (L : Int) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 68 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 L ∧
        st.data.regs.r9.toBitVec = BitVec.ofNat 64 ne ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 48) (ne : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 32) (L : Int) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 65⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 := hA1 ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA1
  rw [← UInt64.toNat_toBitVec, hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    toInt32_ofNat hne] at hm1
  have hl : dm1 =⋆ Eq ((Int.toBytes 8 (L : Int)).At (R + 32)) ⋆ (cell 4 (R + 48) (ne : Int) ⋆ X) := by
    unfold cell at hm1 ⊢; ecancel
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (v := L) (by omega)]
  exact .done _ ⟨rfl, rfl, rfl, rfl, hrax, rfl, rfl, rfl, rfl, rfl, rfl, hm1⟩

theorem lea1_nat {p x : Nat} (hx : x < 2 ^ 63) (hpx : p + x < 2 ^ 64) :
    BitVec.ofNat 64 p + BitVec.ofInt 64 ((BitVec.ofNat 64 x).toInt * ((1 : Nat) : Int)) =
      BitVec.ofNat 64 (p + x) := by
  rw [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, BitVec.ofInt_toInt, BitVec.ofNat_add]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 68..70: `lea (%rbp,%rax),%rdi; cmp %rdi,%rbp; jae` (not taken: `0 < L`, `g + L ≤ 2^47`). -/
theorem m68_seg (s : MachineData) (pg L : Nat) (hpg : pg + L ≤ 2 ^ 47) (hL : 0 < L)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 L) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 pg) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 71 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (pg + L) ∧
        st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 68⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Fn.ofInt_zero64,
    BitVec.add_zero, BitVec.setWidth_eq, i64_0, hrbp, hrax]
  rw [lea1_nat (by omega) (by omega)]
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rw [if_neg ?hc]
  case hc =>
    intro hc
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.unsigned, hrbp, cond_b64] at hc
    simp [BitVec.toNat_ofNat] at hc
    omega
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 76..80 with no edges: `mov 0x38(%rsp),%r9; xor %esi,%esi; test %r9d,%r9d; jle` (taken). -/
theorem e76z_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 56) ((0 : Nat) : Int) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 122 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 76⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 ((0 : Nat) : Int)).At (R + 56)) ⋆ X := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (v := 0) (by omega)]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i v2 _
  have hv2 : v2 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v2; subst hv2
  have hz : (0#32 == BitVec.zero 32) = true := by decide
  have hs : (0#32).msb = false := by decide
  simp only [hz, hs]
  trace_state
  sym =>
  kstep 1
  tactic =>
  simp only [Bool.true_or, Track4.IO.ite_True']
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 76..80 with `0 < ne` edges: the `jle` at `0x40112d` is not taken. -/
theorem e76p_seg (s : MachineData) (ne : Nat) (X : Mem 64 → Prop) (hne0 : 0 < ne) (hne : ne < 2 ^ 31)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 56) (ne : Int) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 81 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.regs.rsi.toBitVec = 0#64 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 76⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (ne : Int)).At (R + 56)) ⋆ X := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (v := ne) (by omega)]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i v1 _
  have hv1 : v1 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v1; subst hv1
  sym =>
  kstep 1
  tactic =>
  rename_i v2 _
  have hv2 : v2 = BitVec.ofNat 32 ne := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  clear_value v2; subst hv2
  have hz : (BitVec.ofNat 32 ne == BitVec.zero 32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hs : (BitVec.ofNat 32 ne).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp only [hz, hs]
  sym =>
  kstep 1
  tactic =>
  simp only [Track4.IO.ite_False']
  exact .done _ ⟨rfl, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem toInt64_ofNat {x : Nat} (h : x < 2 ^ 63) : (BitVec.ofNat 64 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 71..75: `mov 0x20(%rsp),%rdx; xor %esi,%esi; mov %r9,0x38(%rsp); sub %rdx,%rdi;
call memset`. -/
theorem m71_seg (s : MachineData) (ne pg L : Nat) (X : Mem 64 → Prop) (hne : ne < 2 ^ 31)
    (hpg : pg + L ≤ 2 ^ 47) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 ne)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (pg + L))
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 32) (L : Int) ⋆
      (Owned 8 (s.regs.rsp.toBitVec + 56) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 75 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofNat 64 pg ∧
        st.data.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧ st.data.regs.rdx.toBitVec.toNat = L ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 56) (ne : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 32) (L : Int) ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 71⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (L : Int)).At (R + 32)) ⋆
      (Owned 8 (R + 56) ⋆ (Owned 8 (R - 8) ⋆ X)) := by
    unfold cell at hm; exact hm
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (show s.dmem =⋆ Owned 8 (R + 56) ⋆
    (cell 8 (R + 32) (L : Int) ⋆ (Owned 8 (R - 8) ⋆ X)) by ecancel)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (v := L) (by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i v1 _
  have hv1 : v1 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v1; subst hv1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := hA1 ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _
  clear hA1
  rw [hr9, toInt64_ofNat (by omega)] at hm1
  sym =>
  kstep 1
  tactic =>
  rename_i vd _
  have hvd : vd = BitVec.ofNat 64 pg := by
    apply BitVec.eq_of_toNat_eq
    simp (config := { zetaDelta := true }) [hrdi, BitVec.toNat_sub]
    omega
  clear_value vd; subst hvd
  refine .done _ ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    sep_eqv (by ac_rfl) hm1⟩
  · first
      | rfl
      | simp (config := { zetaDelta := true })
  · show (BitVec.ofNat 64 L).toNat = L
    rw [BitVec.toNat_ofNat]; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 75: `call memset`. -/
theorem m75_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 76 + 2013 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 76) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 75⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

end Seg

theorem sep_owned_of_cell {m : Mem 64} {k : Nat} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell k a v ⋆ F) : m =⋆ Owned k a ⋆ F := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h; exact ⟨m1, m2, hu, hd, owned_of_cell h1, h2⟩

section Proc61
attribute [local instance] chunk000_layout

set_option maxHeartbeats 4000000 in
/-- From the colour loop's exit (`addrOf 61`) to `memset`'s return (`addrOf 76`): `ne` read,
saved at `0x30` (4 bytes) and `0x38`, the graph cleared. -/
theorem pc61 {P : Proc → Prop} (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (ne : Nat)
    (ef : List Int) (p2 p5 N mx : Nat) (F : Mem 64 → Prop) (os : OS) (s : MachineData)
    (I : List UInt8) (hne : ne < 2 ^ 31) (hp2 : p2 < 2 ^ 47) (hp5 : p5 + 8 * N ≤ 2 ^ 47)
    (hN : 0 < N) (hp50 : 0 < p5) (hmx : mx < 2 ^ 31) (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false)
    (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 mx) (hll : LinesLeft ((ne : Int) :: ef) I)
    (hm : s.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆ (cell 8 (sp + 48) (p2 : Int) ⋆
      (cell 8 (sp + 56) (p5 : Int) ⋆ (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆ F))))))
    (htt : TT s)
    (hk : ∀ (os' : OS) (s' : MachineData) (I' : List UInt8), s'.regs.rsp.toBitVec = sp →
      s'.df = false → s'.regs.rbx.toBitVec = BitVec.ofNat 64 p2 →
      s'.regs.rbp.toBitVec = BitVec.ofNat 64 p5 → s'.regs.r12.toBitVec = BitVec.ofNat 64 mx →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      os'.out = os.out → LinesLeft ef I' →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (InState os'.stdin I' ⋆ (cell 4 (sp + 48) (ne : Int) ⋆
        (Owned 4 (sp + 48 + 4) ⋆ (cell 8 (sp + 56) (ne : Int) ⋆
        (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆
        (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆ F))))))) → TT s' →
      Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 76⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 61⟩, os, none⟩ := by
  have h8N : 8 * N ≤ 2 ^ 64 := by omega
  refine rdcall (ret := chunk000.toExecutable.addrOf 65) (ne : Int) ef I
    (cell 8 (sp + 48) (p2 : Int) ⋆ (cell 8 (sp + 56) (p5 : Int) ⋆
      (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆ F))))
    (fun d => d.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧ d.regs.rbp.toBitVec = BitVec.ofNat 64 p5 ∧
      d.regs.r12.toBitVec = BitVec.ofNat 64 mx ∧ d.regs.r13 = s.regs.r13 ∧
      d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15)
    hal htt c0_read65 (by omega) (by omega) hll ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    refine eventually_trans _ _ _ _ (rd61a_seg s p2 (cell 8 (sp + 56) (p5 : Int) ⋆
      (Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆ (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆ F))))) hp2 (by rw [hsp]; ecancel)) ?_
    rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hm1, hbx1, hbp1, h131, h141, h151⟩
    simp only at hpc1 hsp1 hdf1 hm1 hbx1 hbp1 h131 h141 h151
    subst hpc1
    refine eventually_trans _ _ _ _ (rd62_seg s1 mx hmx (by rw [hbp1, hbp])) ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hm2, hbx2, h122, h132, h142, h152⟩
    simp only at hpc2 hsp2 hdf2 hm2 hbx2 h122 h132 h142 h152
    subst hpc2
    refine eventually_trans _ _ _ _ (rd63_seg s2 p5 (Owned 8 (sp - 8) ⋆ (InState os.stdin I ⋆
      (cell 8 (sp + 48) (p2 : Int) ⋆ (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆ F))))) (by omega)
      (by rw [hm2, hm1, hsp2, hsp1, hsp]; ecancel)) ?_
    rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, hm3, hbx3, hbp3, h123, h133, h143, h153⟩
    simp only at hpc3 hsp3 hdf3 hm3 hbx3 hbp3 h123 h133 h143 h153
    subst hpc3
    refine eventually_weaken _ _ _ _ ?_ (rd64_seg s3 (InState os.stdin I ⋆
      (cell 8 (sp + 48) (p2 : Int) ⋆ (cell 8 (sp + 56) (p5 : Int) ⋆
      (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆ F)))))
      (by rw [hm3, hm2, hm1, hsp3, hsp2, hsp1, hsp]; ecancel))
    rintro ⟨s4, pc4⟩ ⟨hpc4, hsp4, hdf4, hbx4, hbp4, h124, h134, h144, h154, hm4⟩
    simp only at hpc4 hsp4 hdf4 hbx4 hbp4 h124 h134 h144 h154 hm4
    rw [hsp3, hsp2, hsp1, hsp] at hsp4 hm4
    exact ⟨hpc4, hsp4, by rw [hdf4, hdf3, hdf2, hdf1, hdf],
      ⟨by rw [hbx4, hbx3, hbx2, hbx1], by rw [hbp4, hbp3], by rw [h124, h123, h122],
        by rw [h134, h133, h132, h131], by rw [h144, h143, h142, h141],
        by rw [h154, h153, h152, h151]⟩, hm4⟩
  rintro d s5 os5 I5 ⟨q1, q2, q3, q4, q5, q6⟩ ⟨sbx, sbp, s12, s13, s14, s15⟩ hsp5 hdf5 hrax5 hout5
    hll5 hm5 htt5
  have hm5' := cell8_split (show s5.dmem =⋆ cell 8 (s5.regs.rsp.toBitVec + 48) (p2 : Int) ⋆
    (cell 8 (s5.regs.rsp.toBitVec + 32) ((8 * N : Nat) : Int) ⋆ (Owned 8 (sp - 8) ⋆
    (InState os5.stdin I5 ⋆ (cell 8 (sp + 56) (p5 : Int) ⋆
    (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆ F))))) by rw [hsp5]; ecancel)
  have hm5'' : s5.dmem =⋆ Owned 4 (s5.regs.rsp.toBitVec + 48) ⋆
      (cell 8 (s5.regs.rsp.toBitVec + 32) ((8 * N : Nat) : Int) ⋆ (Owned 4 (s5.regs.rsp.toBitVec + 48 + 4) ⋆
      (Owned 8 (sp - 8) ⋆ (InState os5.stdin I5 ⋆ (cell 8 (sp + 56) (p5 : Int) ⋆
      (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆ F)))))) := by
    clear hm5; ecancel
  clear hm5'
  have hrax' : s5.regs.rax.toBitVec = BitVec.ofNat 64 ne := by rw [hrax5, BitVec.ofInt_natCast]
  refine mcall (ret := chunk000.toExecutable.addrOf 76) (BitVec.ofNat 64 p5) (8 * N)
    (cell 4 (sp + 48) (ne : Int) ⋆ (Owned 4 (sp + 48 + 4) ⋆ (cell 8 (sp + 56) (ne : Int) ⋆
      (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆ (InState os5.stdin I5 ⋆ F)))))
    (fun d => d.regs.rbx.toBitVec = BitVec.ofNat 64 p2 ∧ d.regs.rbp.toBitVec = BitVec.ofNat 64 p5 ∧
      d.regs.r12.toBitVec = BitVec.ofNat 64 mx ∧ d.regs.r13 = s.regs.r13 ∧
      d.regs.r14 = s.regs.r14 ∧ d.regs.r15 = s.regs.r15)
    hal htt5 c0_memset76 ?_ ?_
  · rw [denseImage_exe]
    refine chunk000_eventually' ?_
    refine eventually_trans _ _ _ _ (m65_seg s5 ne (8 * N) _ hne (by omega) hrax' hm5'') ?_
    rintro ⟨s6, pc6⟩ ⟨hpc6, hsp6, hdf6, hrax6, hr96, hbx6, hbp6, h126, h136, h146, h156, hm6⟩
    simp only at hpc6 hsp6 hdf6 hrax6 hr96 hbx6 hbp6 h126 h136 h146 h156 hm6
    subst hpc6
    refine eventually_trans _ _ _ _ (m68_seg s6 p5 (8 * N) hp5 (by omega) hrax6
      (by rw [hbp6, sbp, q2])) ?_
    rintro ⟨s7, pc7⟩ ⟨hpc7, hsp7, hdf7, hm7, hdi7, hr97, hbx7, hbp7, h127, h137, h147, h157⟩
    simp only at hpc7 hsp7 hdf7 hm7 hdi7 hr97 hbx7 hbp7 h127 h137 h147 h157
    subst hpc7
    have hm7' : s7.dmem =⋆ cell 8 (s7.regs.rsp.toBitVec + 32) ((8 * N : Nat) : Int) ⋆
        (Owned 8 (s7.regs.rsp.toBitVec + 56) ⋆ (Owned 8 (s7.regs.rsp.toBitVec - 8) ⋆
        (cell 4 (sp + 48) (ne : Int) ⋆ (Owned 4 (sp + 48 + 4) ⋆ (InState os5.stdin I5 ⋆
        (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆ F)))))) := by
      rw [hm7, hsp7, hsp6, hsp5]
      rw [hsp5] at hm6
      have h6 := sep_owned_of_cell (show s6.dmem =⋆ cell 8 (sp + 56) (p5 : Int) ⋆
        (cell 4 (sp + 48) (ne : Int) ⋆ (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆
        (Owned 4 (sp + 48 + 4) ⋆ (Owned 8 (sp - 8) ⋆ (InState os5.stdin I5 ⋆
        (CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆ F)))))) by ecancel)
      clear hm6
      exact sep_eqv (by ac_rfl) h6
    refine eventually_trans _ _ _ _ (m71_seg s7 ne p5 (8 * N) _ hne hp5
      (by rw [hr97, hr96]) hdi7 hm7') ?_
    rintro ⟨s7b, pc7b⟩ ⟨hpcb, hspb, hdfb, hdib, hsib, hdxb, hbxb, hbpb, h12b, h13b, h14b, h15b, hmb⟩
    simp only at hpcb hspb hdfb hdib hsib hdxb hbxb hbpb h12b h13b h14b h15b hmb
    subst hpcb
    refine eventually_weaken _ _ _ _ ?_ (m75_seg s7b _ (by rw [hspb]; exact hmb))
    rintro ⟨s8, pc8⟩ ⟨hpc8, hsp8, hdf8, hdi8', hsi8', hdx8', hbx8, hbp8, h128, h138, h148, h158, hm8⟩
    simp only at hpc8 hsp8 hdf8 hdi8' hsi8' hdx8' hbx8 hbp8 h128 h138 h148 h158 hm8
    rw [hspb, hsp7, hsp6, hsp5] at hsp8 hm8
    have hdi8 : s8.regs.rdi.toBitVec = BitVec.ofNat 64 p5 := by rw [hdi8', hdib]
    have hsi8 : s8.regs.rsi.toBitVec.setWidth 8 = 0#8 := by rw [hsi8', hsib]
    have hdx8 : s8.regs.rdx.toBitVec.toNat = 8 * N := by rw [hdx8', hdxb]
    rw [hbxb] at hbx8; rw [hbpb] at hbp8; rw [h12b] at h128; rw [h13b] at h138
    rw [h14b] at h148; rw [h15b] at h158; rw [hdfb] at hdf8
    refine ⟨hpc8, hsp8, by rw [hdf8, hdf7, hdf6, hdf5], hdi8, hsi8, hdx8,
      ⟨by rw [hbx8, hbx7, hbx6, sbx, q1], by rw [hbp8, hbp7, hbp6, sbp, q2],
        by rw [h128, h127, h126, s12, q3], by rw [h138, h137, h136, s13, q4],
        by rw [h148, h147, h146, s14, q5], by rw [h158, h157, h156, s15, q6]⟩, ?_⟩
    have h8 := CellsAt.owned_sep h8N (show s8.dmem =⋆ CellsAt 8 (BitVec.ofNat 64 p5) (fun _ => 0) N ⋆
      (RetCell (chunk000.toExecutable.addrOf 76) (sp - 8) ⋆ (cell 8 (sp + 56) (ne : Int) ⋆
      (cell 8 (sp + 32) ((8 * N : Nat) : Int) ⋆ (cell 4 (sp + 48) (ne : Int) ⋆
      (Owned 4 (sp + 48 + 4) ⋆ (InState os5.stdin I5 ⋆ F)))))) by ecancel)
    clear hm8
    exact sep_eqv (by ac_rfl) h8
  rintro d9 s9 ⟨r1, r2, r3, r4, r5, r6⟩ ⟨tbx, tbp, t12, t13, t14, t15⟩ hsp9 hdf9 hm9 htt9
  rw [CellsAt.zeros 8 N _ h8N] at hm9
  exact hk os5 s9 I5 hsp9 hdf9 (by rw [tbx, r1]) (by rw [tbp, r2]) (by rw [t12, r3])
    (by rw [t13, r4]) (by rw [t14, r5]) (by rw [t15, r6]) hout5 hll5 (by ecancel) htt9

end Proc61

end Track4.Fn.Harness.Main
