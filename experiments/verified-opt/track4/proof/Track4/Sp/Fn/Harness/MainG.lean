import Track4.Sp.Fn.Harness.MainF
import Track4.Sp.Fn.KStep
import Track4.Sp.Fn.Nauty.Avx

/-!
# The sparse `main` (chunk 0): `SG_INIT`, `nv` and the `v`/`d` allocations (idx 45..70)

* `g45_seg` (45..61): `rdi = 8 n`, `r14 = 0`, the `SG_INIT` zero stores of `sg` (`sp + 0x40`)
  and `canong` (`sp + 0x90`), `sg.nv = n`, `call nauty_zalloc` (for `v`).
* `g62_seg` (62..64): `sg.v` stored, `call nauty_zalloc(4 n)` (for `d`).
* `h65_seg` (65..70): `sg.d` stored, the degree loop's bound `4 n` at `0x8`, to `L401140`.
* Helpers: `zst16` (a 16-byte zero-vector store), `cell_rw`, `rot3`, `pull2`.

Pitfalls met: a named argument on `rot3` and `cell_rw (h ▸ ...)` with a placeholder-typed
proof made elaboration hang; after `generalize hR : rsp = R` the final push must go through
`store_at` with an address proof (the raw kstep address is not defeq-checkable against `R - 8`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start

/-- An aligned SSE store (`movaps`) into owned memory (copy of `Fn/Doref/Frame.lean`'s). -/
theorem mg_storeAvx_al (s : MachineData) (addr : BitVec 64) (w : AvxWidth) (v : w.type)
    (ret : MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = w.bytes) (h_al : isAligned w.bytes addr = true) :
    have mem' := Mem.storeInt s.dmem addr w.bytes v.toInt
    MachineData.storeAvx s addr v ret true =
      Kraken.require_access Kraken.Effects.require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret { s with dmem := mem' }) := by
  have h_load : Mem.loadInt s.dmem addr w.bytes = some (Int.ofBytes bs) :=
    Mem.loadInt_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)
  simp [MachineData.storeAvx, h_load, h_al]


theorem cell_rw {m : Mem 64} {k : Nat} {a : BitVec 64} {v w : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell k a v ⋆ F) (e : v = w) : m =⋆ cell k a w ⋆ F := e ▸ h

/-- A 16-byte store of a zero vector: zero bytes. -/
theorem zst16 {m : Mem 64} {a a' : BitVec 64} {bs : List UInt8} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a') ⋆ F) (hl : bs.length = 16) (e : a = a') (v : BitVec 128)
    (hv : v.toNat = 0) : Mem.storeInt m a 16 v.toInt =⋆ Zeros 16 a' ⋆ F := by
  have h0 : v.toInt = 0 := by
    have : v = 0#128 := BitVec.eq_of_toNat_eq (by simp [hv])
    subst this; rfl
  rw [h0]
  have := store_at h hl e 0
  unfold cell at this; rw [toBytes_zero] at this; exact this

theorem rot3 {m : Mem 64} {A B D F : Mem 64 → Prop} (h : m =⋆ A ⋆ (D ⋆ (B ⋆ F))) :
    m =⋆ B ⋆ ((A ⋆ D) ⋆ F) := sep_eqv (by ac_rfl) h


theorem pull2 {X Y P W : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ X ⋆ (Y ⋆ (P ⋆ W))) :
    m =⋆ P ⋆ (X ⋆ (Y ⋆ W)) := sep_eqv (by ac_rfl) h

section G
attribute [local instance] chunk000_layout
use_sp_nauty_avx
attribute [local kspec] mg_storeAvx_al

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
/-- idx 45..61: `rdi = 8 n`, `r14 = 0`, `SG_INIT(sg)` and `SG_INIT(canong)` (the zero vector
stores at `0x58`, `0x70`, `0x80`, `0xa8`, `0xc0`, `0xd0`, the zero words at `0x48`, `0x68`,
`0x98`, `0xb8`), `sg.nv = n` (`0x50`), `call nauty_zalloc` (return `addrOf 62`). -/
theorem g45_seg (s : MachineData) (n : Nat) (X : Mem 64 → Prop) (hn : n ≤ 65536)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 40) (n : Int) ⋆
      (cell 4 (s.regs.rsp.toBitVec + 16) (n : Int) ⋆
      (Owned 16 (s.regs.rsp.toBitVec + 88) ⋆ (Owned 16 (s.regs.rsp.toBitVec + 112) ⋆
      (Owned 16 (s.regs.rsp.toBitVec + 128) ⋆ (Owned 16 (s.regs.rsp.toBitVec + 168) ⋆
      (Owned 16 (s.regs.rsp.toBitVec + 192) ⋆ (Owned 16 (s.regs.rsp.toBitVec + 208) ⋆
      (Owned 8 (s.regs.rsp.toBitVec + 72) ⋆ (Owned 8 (s.regs.rsp.toBitVec + 104) ⋆
      (Owned 8 (s.regs.rsp.toBitVec + 152) ⋆ (Owned 8 (s.regs.rsp.toBitVec + 184) ⋆
      (Owned 4 (s.regs.rsp.toBitVec + 80) ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)))))))))))))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 62 + 3927 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toNat = 8 * n ∧ st.data.regs.r14.toBitVec = 0#64 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 62) (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 40) (n : Int) ⋆ (cell 4 (s.regs.rsp.toBitVec + 16) (n : Int) ⋆
          (Zeros 16 (s.regs.rsp.toBitVec + 88) ⋆ (Zeros 16 (s.regs.rsp.toBitVec + 112) ⋆
          (Zeros 16 (s.regs.rsp.toBitVec + 128) ⋆ (Zeros 16 (s.regs.rsp.toBitVec + 168) ⋆
          (Zeros 16 (s.regs.rsp.toBitVec + 192) ⋆ (Zeros 16 (s.regs.rsp.toBitVec + 208) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 72) 0 ⋆ (cell 8 (s.regs.rsp.toBitVec + 104) 0 ⋆
          (cell 8 (s.regs.rsp.toBitVec + 152) 0 ⋆ (cell 8 (s.regs.rsp.toBitVec + 184) 0 ⋆
          (cell 4 (s.regs.rsp.toBitVec + 80) (n : Int) ⋆ X)))))))))))))))
      ⟨s, chunk000.toExecutable.addrOf 45⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm hal ⊢
  have hm0 : s.dmem =⋆ Eq ((Int.toBytes 8 (n : Int)).At (R + 40)) ⋆ _ := hm
  have hm1 : s.dmem =⋆ Eq ((Int.toBytes 4 (n : Int)).At (R + 16)) ⋆ _ := sep_swap hm
  have hm2 := rot3 hm
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i v14 _
  have hv14 : v14 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v14; subst hv14
  generalize hz : BitVec.replaceLow s.zmms.zmm0 _ = z
  have hz0 : (BitVec.ofNat 128 z.toNat).toNat = 0 := by rw [← hz]; exact Calloc.pxor_zero _ _
  clear hz
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl,
    BitVec.ofInt_natCast]
  -- 0x58
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 16 _ = dm1
  have hm3 := hA1 ▸ zst16 hF0 hb0 (by simp (config := { zetaDelta := true }) [hR]) _ hz0
  clear hA1 hF0 hb0 b0
  obtain ⟨b1, hb1, hF1⟩ := Owned.elim (rot3 hm3)
  clear hm3
  -- shl
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT]
  generalize hdi : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toNat <<< 3 = vdi
  have hdi' : vdi.toNat = 8 * n := by
    rw [← hdi, BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  clear hdi
  -- 0x70
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb1
  case h_al => tactic =>
    have : (R + 112).toNat % 16 = 0 := by bv_omega
    simp (config := { zetaDelta := true }) only [isAligned, address_size, Track4.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_zero64, BitVec.add_zero, hR]
    simp <;> omega
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt dm1 _ 16 _ = dm2
  have hn1 := hA1 ▸ zst16 hF1 hb1 (by simp (config := { zetaDelta := true }) [hR]) _ hz0
  clear hA1 hF1 hb1 b1
  obtain ⟨b2, hb2, hF2⟩ := Owned.elim (rot3 hn1)
  clear hn1
  -- 0x80
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF2 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb2
  case h_al => tactic =>
    have : (R + 128).toNat % 16 = 0 := by bv_omega
    simp (config := { zetaDelta := true }) only [isAligned, address_size, Track4.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_zero64, BitVec.add_zero, hR]
    simp <;> omega
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm2 _ 16 _ = dm3
  have hn2 := hA2 ▸ zst16 hF2 hb2 (by simp (config := { zetaDelta := true }) [hR]) _ hz0
  clear hA2 hF2 hb2 b2
  obtain ⟨b3, hb3, hF3⟩ := Owned.elim (rot3 hn2)
  clear hn2
  -- 0xa8
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF3 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb3
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm3 _ 16 _ = dm4
  have hn3 := hA3 ▸ zst16 hF3 hb3 (by simp (config := { zetaDelta := true }) [hR]) _ hz0
  clear hA3 hF3 hb3 b3
  obtain ⟨b4, hb4, hF4⟩ := Owned.elim (rot3 hn3)
  clear hn3
  -- 0xc0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF4 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb4
  case h_al => tactic =>
    have : (R + 192).toNat % 16 = 0 := by bv_omega
    simp (config := { zetaDelta := true }) only [isAligned, address_size, Track4.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_zero64, BitVec.add_zero, hR]
    simp <;> omega
  kstep 0
  tactic =>
  generalize hA4 : Mem.storeInt dm4 _ 16 _ = dm5
  have hn4 := hA4 ▸ zst16 hF4 hb4 (by simp (config := { zetaDelta := true }) [hR]) _ hz0
  clear hA4 hF4 hb4 b4
  obtain ⟨b5, hb5, hF5⟩ := Owned.elim (rot3 hn4)
  clear hn4
  -- 0xd0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF5 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb5
  case h_al => tactic =>
    have : (R + 208).toNat % 16 = 0 := by bv_omega
    simp (config := { zetaDelta := true }) only [isAligned, address_size, Track4.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_zero64, BitVec.add_zero, hR]
    simp <;> omega
  kstep 0
  tactic =>
  generalize hA5 : Mem.storeInt dm5 _ 16 _ = dm6
  have hn5 := hA5 ▸ zst16 hF5 hb5 (by simp (config := { zetaDelta := true }) [hR]) _ hz0
  clear hA5 hF5 hb5 b5
  obtain ⟨b6, hb6, hF6⟩ := Owned.elim (rot3 hn5)
  clear hn5
  -- 0x48
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF6 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb6
  kstep 0
  tactic =>
  generalize hA6 : Mem.storeInt dm6 _ 8 _ = dm7
  have hn60 := hA6 ▸ store_at hF6 hb6 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn6 : dm7 =⋆ cell 8 (R + 72) 0 ⋆ _ := cell_rw hn60 (by decide)
  clear hA6 hF6 hb6 b6
  obtain ⟨b7, hb7, hF7⟩ := Owned.elim (rot3 hn6)
  clear hn6
  -- 0x68
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF7 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb7
  kstep 0
  tactic =>
  generalize hA7 : Mem.storeInt dm7 _ 8 _ = dm8
  have hn70 := hA7 ▸ store_at hF7 hb7 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn7 : dm8 =⋆ cell 8 (R + 104) 0 ⋆ _ := cell_rw hn70 (by decide)
  clear hA7 hF7 hb7 b7
  obtain ⟨b8, hb8, hF8⟩ := Owned.elim (rot3 hn7)
  clear hn7
  -- 0x98
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF8 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb8
  kstep 0
  tactic =>
  generalize hA8 : Mem.storeInt dm8 _ 8 _ = dm9
  have hn80 := hA8 ▸ store_at hF8 hb8 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn8 : dm9 =⋆ cell 8 (R + 152) 0 ⋆ _ := cell_rw hn80 (by decide)
  clear hA8 hF8 hb8 b8
  obtain ⟨b9, hb9, hF9⟩ := Owned.elim (rot3 hn8)
  clear hn8
  -- 0xb8
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF9 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb9
  kstep 0
  tactic =>
  generalize hA9 : Mem.storeInt dm9 _ 8 _ = dm10
  have hn90 := hA9 ▸ store_at hF9 hb9 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn9 : dm10 =⋆ cell 8 (R + 184) 0 ⋆ _ := cell_rw hn90 (by decide)
  clear hA9 hF9 hb9 b9
  obtain ⟨b10, hb10, hF10⟩ := Owned.elim (rot3 hn9)
  clear hn9
  -- 0x50
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF10 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb10
  kstep 0
  tactic =>
  generalize hA10 : Mem.storeInt dm10 _ 4 _ = dm11
  have hn100 := hA10 ▸ store_at hF10 hb10 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn10 : dm11 =⋆ cell 4 (R + 80) (n : Int) ⋆ _ := cell_rw hn100
    (by
      have key : ∀ y : BitVec 32, y = BitVec.ofNat 32 n → y.toInt = (n : Int) := by
        rintro y rfl; exact toInt32_ofNat (by omega)
      apply key; apply BitVec.eq_of_toNat_eq; simp)
  clear hA10 hF10 hb10 b10
  obtain ⟨b11, hb11, hF11⟩ := Owned.elim (rot3 hn10)
  clear hn10
  -- call
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF11 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb11
  kstep 0
  tactic =>
  have hpre : dm11 =⋆ Eq (b11.At (R - 8)) ⋆ (cell 8 (R + 40) (n : Int) ⋆ (cell 4 (R + 16) (n : Int) ⋆
      (Zeros 16 (R + 88) ⋆ (Zeros 16 (R + 112) ⋆ (Zeros 16 (R + 128) ⋆ (Zeros 16 (R + 168) ⋆
      (Zeros 16 (R + 192) ⋆ (Zeros 16 (R + 208) ⋆ (cell 8 (R + 72) 0 ⋆ (cell 8 (R + 104) 0 ⋆
      (cell 8 (R + 152) 0 ⋆ (cell 8 (R + 184) 0 ⋆ (cell 4 (R + 80) (n : Int) ⋆ X))))))))))))) :=
    sep_eqv (by ac_rfl) hF11
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }) [hR], rfl, hdi', rfl, rfl, rfl, rfl, rfl,
    rfl, store_at hpre hb11 (by simp (config := { zetaDelta := true }) [hR]) _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 62..64: `mov 0x30(%rsp),%rdi; mov %rax,0x48(%rsp); call nauty_zalloc` (`sg.v`,
`nauty_zalloc(4 n)` for `d`; return `addrOf 65`). -/
theorem g62_seg (s : MachineData) (n pv : Nat) (X : Mem 64 → Prop) (hn : n ≤ 65536)
    (hpv : pv < 2 ^ 47) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 pv)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 48) ((4 * n : Nat) : Int) ⋆
      (cell 8 (s.regs.rsp.toBitVec + 72) 0 ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 65 + 3912 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toNat = 4 * n ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 65) (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 48) ((4 * n : Nat) : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 72) (pv : Int) ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 62⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hm0 : s.dmem =⋆ Eq ((Int.toBytes 8 ((4 * n : Nat) : Int)).At (R + 48)) ⋆ _ := hm
  have hm1 : s.dmem =⋆ Eq ((Int.toBytes 8 (0 : Int)).At (R + 72)) ⋆ _ := sep_swap hm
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
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hn0 := hA ▸ store_at hm1 (Int.toBytes_length _ _)
    (by simp (config := { zetaDelta := true }) [hR]) _
  have hn1 : dm1 =⋆ cell 8 (R + 72) (pv : Int) ⋆ _ := cell_rw hn0
    (by rw [hrax, Track4.Sp.toInt_ofNat64 (by omega)])
  clear hA
  obtain ⟨b2, hb2, hF2⟩ := Owned.elim (pull2 hn1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF2 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb2
  kstep 0
  tactic =>
  have hpre : dm1 =⋆ Eq (b2.At (R - 8)) ⋆ (cell 8 (R + 48) ((4 * n : Nat) : Int) ⋆
      (cell 8 (R + 72) (pv : Int) ⋆ X)) := sep_eqv (by ac_rfl) hF2
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }) [hR], rfl,
    by simp [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl]; omega, rfl, rfl, rfl, rfl, rfl,
    rfl, store_at hpre hb2 (by simp (config := { zetaDelta := true }) [hR]) _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 65..70: `xor %edx,%edx; mov %rax,0x58(%rsp); mov 0x38(%rsp),%rax; shl $2,%rax;
mov %rax,0x8(%rsp); nop`: `sg.d`, the loop bound `4 n`, to `L401140` (`addrOf 71`). -/
theorem h65_seg (s : MachineData) (n pd : Nat) (X : Mem 64 → Prop) (hn : n ≤ 65536)
    (hpd : pd < 2 ^ 47) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 pd)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 56) (n : Int) ⋆
      (Owned 8 (s.regs.rsp.toBitVec + 88) ⋆ (Owned 8 (s.regs.rsp.toBitVec + 8) ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 71 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        st.data.regs.rdx.toBitVec = 0#64 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 56) (n : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 88) (pd : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 8) ((4 * n : Nat) : Int) ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 65⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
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
  have hn1 : dm1 =⋆ cell 8 (R + 88) (pd : Int) ⋆ _ := cell_rw hn0
    (by rw [hrax, Track4.Sp.toInt_ofNat64 (by omega)])
  clear hA
  have hn2 : dm1 =⋆ Eq ((Int.toBytes 8 (n : Int)).At (R + 56)) ⋆ _ := sep_swap hn1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hn2 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT]
  obtain ⟨b3, hb3, hF3⟩ := Owned.elim (pull2 hn1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF3 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb3
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm1 _ 8 _ = dm2
  have hn30 := hA3 ▸ store_at hF3 hb3 (by simp (config := { zetaDelta := true }) [hR]) _
  have hn3 : dm2 =⋆ cell 8 (R + 8) ((4 * n : Nat) : Int) ⋆ _ := cell_rw hn30
    (by
      rw [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have key : ∀ y, y = 4 * n → (BitVec.ofNat 64 y).toInt = ((4 * n : Nat) : Int) := by
        rintro y rfl; exact Track4.Sp.toInt_ofNat64 (by omega)
      apply key
      simp only [Nat.shiftLeft_eq]; omega)
  clear hA3
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, sep_eqv (by ac_rfl) hn3⟩

end G
end Track4.Sp.Fn.Harness.Main
