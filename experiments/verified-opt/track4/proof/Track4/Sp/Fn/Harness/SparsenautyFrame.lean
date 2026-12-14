import Track4.Sp.Fn.Harness.SparsenautyAddr
import Track4.Sp.Fn.Harness.SparsenautyPure

/-!
# `sparsenauty`'s frame

With `r` the `rsp` at entry, `sparsenauty`'s 104 bytes below the return address are the six
saved registers (`r - 48 .. r`), the spills of `orbits` (`0x20(%rsp) = r - 72`), `n`
(`0x18(%rsp) = r - 80`, 4 bytes), `1000 m` (`0x14(%rsp) = r - 84`, 4 bytes) and `stats`
(`0x8(%rsp) = r - 96`), and free bytes. Below them: `nauty()`'s six stack arguments
(`r - 152 .. r - 104`; `nauty_zalloc`'s return address at `r - 112` and its 24 reserved bytes
reuse the upper four), `nauty()`'s return address at `r - 160` and its stack.

`Fr r f`: the frame with values `f` (`vc`: nine 8-byte cells from `r - 72`, `vc 3 .. vc 8` the
saved `rbx, rbp, r12, r13, r14, r15`; `c`, `b`, `sv`: the three spills; `vz`: four cells from
`r - 136`; `va`: two cells from `r - 152`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.SN
open Track4.Sparse Track4.Sp.NautyState Track4.Sp.Fn Track4.Sp.NautyTop
open Track4.SparseDispatch (NausparseF nausparseR SgLoc SgAt)

/-! ## Value lemmas -/

theorem sar6 {i : Nat} (hi : i < 2 ^ 31) :
    (BitVec.ofNat 32 i).sshiftRight 6 = BitVec.ofNat 32 (i / 64) := by
  rw [BitVec.sshiftRight_eq_of_msb_false (by
    rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem low32_64 (x : BitVec 32) : BitVec.ofNat 32 (BitVec.setWidth 64 x).toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp [x.isLt]

theorem sext_small {j : Nat} (hj : j < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 j) = BitVec.ofNat 64 j := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
    rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq
  simp; omega

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

theorem ofNat_u64 (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem toInt_ofNat32 {x : Nat} (h : x < 2^31) : (BitVec.ofNat 32 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

theorem sw32_64 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

theorem sep_cast {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (e : P = Q) : Q m := e ▸ h

theorem sep_pure {φ : Prop} {P R : Mem 64 → Prop} {m : Mem 64} :
    (m =⋆ (fun m' => φ ∧ P m') ⋆ R) ↔ φ ∧ m =⋆ P ⋆ R := by
  constructor
  · rintro ⟨a, b, hu, hd, ⟨hφ, hp⟩, hb⟩; exact ⟨hφ, a, b, hu, hd, hp, hb⟩
  · rintro ⟨hφ, a, b, hu, hd, hp, hb⟩; exact ⟨a, b, hu, hd, ⟨hφ, hp⟩, hb⟩

/-! ## The frame -/

/-- The frame's values. -/
structure FV where
  va : Nat → Int
  vz : Nat → Int
  vc : Nat → Int
  b : Int
  c : Int
  sv : Int

/-- The 152 bytes below `r`. -/
def Fr (r : BitVec 64) (f : FV) : Mem 64 → Prop :=
  CellsAt 8 (r - 72) f.vc 9 ⋆ (cell 4 (r - 80) f.c ⋆ (cell 4 (r - 84) f.b ⋆ (cell 8 (r - 96) f.sv ⋆
    (CellsAt 8 (r - 136) f.vz 4 ⋆ (CellsAt 8 (r - 152) f.va 2 ⋆
      (Owned 4 (r - 76) ⋆ (Owned 4 (r - 88) ⋆ Owned 8 (r - 104))))))))

/-- The fixed parameters: entry `rsp` `r`, the stack `K` `nauty()` needs, the return address,
`canong`. -/
structure Loc where
  r : BitVec 64
  K : Nat
  ra : Int64
  pc : BitVec 64

/-- Above and below the frame: the return address, `nauty()`'s stack and return address. -/
def Up (L : Loc) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  RetCell L.ra L.r ⋆ (Reserve L.K (L.r - 160) ⋆ (Owned 8 (L.r - 160) ⋆ X))

/-- What `sparsenauty` reads or writes besides the stack and the graph. -/
def Xs (L : Loc) (ov : OptF → Int) (nb : NausparseF → Int) (Z : Mem 64 → Prop) : Mem 64 → Prop :=
  SArgs L.r L.pc ⋆ (optR.At ov ⋆ (nausparseR.At nb ⋆ Z))

/-- The whole memory. -/
def Mm (L : Loc) (f : FV) (ov : OptF → Int) (nb : NausparseF → Int) (Z : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Fr L.r f ⋆ Up L (Xs L ov nb Z)

theorem reserve_split (r : BitVec 64) (K : Nat) (hK : K < 2 ^ 60) :
    Reserve (160 + K) r = Reserve K (r - 160) ⋆ (Owned 8 (r - 160) ⋆ (Owned 16 (r - 152) ⋆
      (Owned 32 (r - 136) ⋆ (Owned 8 (r - 104) ⋆ (Owned 8 (r - 96) ⋆ (Owned 4 (r - 88) ⋆
        (Owned 4 (r - 84) ⋆ (Owned 4 (r - 80) ⋆ (Owned 4 (r - 76) ⋆ Owned 72 (r - 72)))))))))) := by
  rw [Reserve, Reserve,
    show 160 + K = K + (8 + (16 + (32 + (8 + (8 + (4 + (4 + (4 + (4 + 72))))))))) by omega,
    Owned.split K _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 16 _ _ (by omega),
    Owned.split 32 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega),
    Owned.split 4 _ _ (by omega), Owned.split 4 _ _ (by omega), Owned.split 4 _ _ (by omega),
    Owned.split 4 _ _ (by omega)]
  have e1 : r - BitVec.ofNat 64 (K + (8 + (16 + (32 + (8 + (8 + (4 + (4 + (4 + (4 + 72)))))))))) =
      r - 160 - BitVec.ofNat 64 K := by bv_omega
  rw [e1, show r - 160 - BitVec.ofNat 64 K + BitVec.ofNat 64 K = r - 160 by bv_omega,
    show r - 160 + 8#64 = r - 152 by bv_omega, show r - 152 + 16#64 = r - 136 by bv_omega,
    show r - 136 + 32#64 = r - 104 by bv_omega, show r - 104 + 8#64 = r - 96 by bv_omega,
    show r - 96 + 8#64 = r - 88 by bv_omega, show r - 88 + 4#64 = r - 84 by bv_omega,
    show r - 84 + 4#64 = r - 80 by bv_omega, show r - 80 + 4#64 = r - 76 by bv_omega,
    show r - 76 + 4#64 = r - 72 by bv_omega]

/-- The frame at entry, contents unknown. -/
theorem entry_mem {m : Mem 64} (L : Loc) {X : Mem 64 → Prop} (hK : L.K < 2 ^ 60)
    (h : m =⋆ RetCell L.ra L.r ⋆ (Reserve (160 + L.K) L.r ⋆ X)) :
    ∃ f, m =⋆ Fr L.r f ⋆ Up L X := by
  rw [reserve_split _ _ hK] at h
  have e : (RetCell L.ra L.r ⋆ ((Reserve L.K (L.r - 160) ⋆ (Owned 8 (L.r - 160) ⋆
      (Owned 16 (L.r - 152) ⋆ (Owned 32 (L.r - 136) ⋆ (Owned 8 (L.r - 104) ⋆ (Owned 8 (L.r - 96) ⋆
        (Owned 4 (L.r - 88) ⋆ (Owned 4 (L.r - 84) ⋆ (Owned 4 (L.r - 80) ⋆ (Owned 4 (L.r - 76) ⋆
          Owned 72 (L.r - 72))))))))))) ⋆ X)) =
      (Owned (8 * 9) (L.r - 72) ⋆ (Owned 4 (L.r - 80) ⋆ (Owned 4 (L.r - 84) ⋆ (Owned 8 (L.r - 96) ⋆
        (Owned (8 * 4) (L.r - 136) ⋆ (Owned (8 * 2) (L.r - 152) ⋆ ((Owned 4 (L.r - 76) ⋆
          (Owned 4 (L.r - 88) ⋆ Owned 8 (L.r - 104))) ⋆ Up L X))))))) := by
    unfold Up; ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := h
  obtain ⟨vc, hvc⟩ := CellsAt.of_owned 8 _ 9 m1 (by omega) h1
  obtain ⟨m3, m4, hu3, hd3, h3, h4⟩ := h2
  obtain ⟨c, hc⟩ := cell_of_owned h3
  obtain ⟨m5, m6, hu5, hd5, h5, h6⟩ := h4
  obtain ⟨b, hb⟩ := cell_of_owned h5
  obtain ⟨m7, m8, hu7, hd7, h7, h8⟩ := h6
  obtain ⟨sv, hsv⟩ := cell_of_owned h7
  obtain ⟨m9, m10, hu9, hd9, h9, h10⟩ := h8
  obtain ⟨vz, hvz⟩ := CellsAt.of_owned 8 _ 4 m9 (by omega) h9
  obtain ⟨m11, m12, hu11, hd11, h11, h12⟩ := h10
  obtain ⟨va, hva⟩ := CellsAt.of_owned 8 _ 2 m11 (by omega) h11
  refine ⟨⟨va, vz, vc, b, c, sv⟩, ?_⟩
  have hall : m =⋆ CellsAt 8 (L.r - 72) vc 9 ⋆ (cell 4 (L.r - 80) c ⋆ (cell 4 (L.r - 84) b ⋆
      (cell 8 (L.r - 96) sv ⋆ (CellsAt 8 (L.r - 136) vz 4 ⋆ (CellsAt 8 (L.r - 152) va 2 ⋆
        ((Owned 4 (L.r - 76) ⋆ (Owned 4 (L.r - 88) ⋆ Owned 8 (L.r - 104))) ⋆ Up L X)))))) :=
    ⟨m1, m2, hu1, hd1, hvc, m3, m4, hu3, hd3, hc, m5, m6, hu5, hd5, hb, m7, m8, hu7, hd7, hsv,
      m9, m10, hu9, hd9, hvz, m11, m12, hu11, hd11, hva, h12⟩
  exact sep_cast hall (by unfold Fr; ac_rfl)

/-- The saved registers in the frame's slots `vc 3 .. vc 8`. -/
def SavedVc (t : MachineData) (vc : Nat → Int) : Prop :=
  vc 3 = t.regs.rbx.toBitVec.toInt ∧ vc 4 = t.regs.rbp.toBitVec.toInt ∧
  vc 5 = t.regs.r12.toBitVec.toInt ∧ vc 6 = t.regs.r13.toBitVec.toInt ∧
  vc 7 = t.regs.r14.toBitVec.toInt ∧ vc 8 = t.regs.r15.toBitVec.toInt

/-! ### Loads and stores in the frame -/

theorem vc_load {m : Mem 64} {r : BitVec 64} {f : FV} {W : Mem 64 → Prop}
    (h : m =⋆ Fr r f ⋆ W) {i : Nat} (hi : i < 9) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (f.vc i)).At (cellAddr 8 (r - 72) i)) ⋆ F := by
  unfold Fr at h
  rw [sep_assoc] at h
  exact CellsAt.load h hi

theorem mm_vc_store {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Z : Mem 64 → Prop} (h : m =⋆ Mm L f ov nb Z) {i : Nat} (hi : i < 9) {a : BitVec 64}
    (ha : a = cellAddr 8 (L.r - 72) i) (v : Int) :
    m.storeInt a 8 v =⋆ Mm L { f with vc := upd f.vc i v } ov nb Z := by
  subst ha
  unfold Mm Fr at h ⊢
  rw [sep_assoc] at h ⊢
  exact CellsAt.store h hi v

theorem mm_c_store {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Z : Mem 64 → Prop} (h : m =⋆ Mm L f ov nb Z) {a : BitVec 64} (ha : a = L.r - 80) (v : Int) :
    m.storeInt a 4 v =⋆ Mm L { f with c := v } ov nb Z := by
  subst ha
  have e : ∀ c, Mm L { f with c := c } ov nb Z = cell 4 (L.r - 80) c ⋆
      (CellsAt 8 (L.r - 72) f.vc 9 ⋆ (cell 4 (L.r - 84) f.b ⋆ (cell 8 (L.r - 96) f.sv ⋆
        (CellsAt 8 (L.r - 136) f.vz 4 ⋆ (CellsAt 8 (L.r - 152) f.va 2 ⋆
          (Owned 4 (L.r - 76) ⋆ (Owned 4 (L.r - 88) ⋆ (Owned 8 (L.r - 104) ⋆
            Up L (Xs L ov nb Z))))))))) := by
    intro c; unfold Mm Fr; ac_rfl
  rw [show f = { f with c := f.c } from rfl, e] at h
  rw [e]
  exact Mem.storeInt_sep _ 4 _ _ m ⟨h, Int.toBytes_length _ _⟩ v

theorem mm_b_store {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Z : Mem 64 → Prop} (h : m =⋆ Mm L f ov nb Z) {a : BitVec 64} (ha : a = L.r - 84) (v : Int) :
    m.storeInt a 4 v =⋆ Mm L { f with b := v } ov nb Z := by
  subst ha
  have e : ∀ b, Mm L { f with b := b } ov nb Z = cell 4 (L.r - 84) b ⋆
      (CellsAt 8 (L.r - 72) f.vc 9 ⋆ (cell 4 (L.r - 80) f.c ⋆ (cell 8 (L.r - 96) f.sv ⋆
        (CellsAt 8 (L.r - 136) f.vz 4 ⋆ (CellsAt 8 (L.r - 152) f.va 2 ⋆
          (Owned 4 (L.r - 76) ⋆ (Owned 4 (L.r - 88) ⋆ (Owned 8 (L.r - 104) ⋆
            Up L (Xs L ov nb Z))))))))) := by
    intro b; unfold Mm Fr; ac_rfl
  rw [show f = { f with b := f.b } from rfl, e] at h
  rw [e]
  exact Mem.storeInt_sep _ 4 _ _ m ⟨h, Int.toBytes_length _ _⟩ v

theorem mm_sv_store {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Z : Mem 64 → Prop} (h : m =⋆ Mm L f ov nb Z) {a : BitVec 64} (ha : a = L.r - 96) (v : Int) :
    m.storeInt a 8 v =⋆ Mm L { f with sv := v } ov nb Z := by
  subst ha
  have e : ∀ sv, Mm L { f with sv := sv } ov nb Z = cell 8 (L.r - 96) sv ⋆
      (CellsAt 8 (L.r - 72) f.vc 9 ⋆ (cell 4 (L.r - 80) f.c ⋆ (cell 4 (L.r - 84) f.b ⋆
        (CellsAt 8 (L.r - 136) f.vz 4 ⋆ (CellsAt 8 (L.r - 152) f.va 2 ⋆
          (Owned 4 (L.r - 76) ⋆ (Owned 4 (L.r - 88) ⋆ (Owned 8 (L.r - 104) ⋆
            Up L (Xs L ov nb Z))))))))) := by
    intro sv; unfold Mm Fr; ac_rfl
  rw [show f = { f with sv := f.sv } from rfl, e] at h
  rw [e]
  exact Mem.storeInt_sep _ 8 _ _ m ⟨h, Int.toBytes_length _ _⟩ v

theorem mm_vz_store {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Z : Mem 64 → Prop} (h : m =⋆ Mm L f ov nb Z) {i : Nat} (hi : i < 4) {a : BitVec 64}
    (ha : a = cellAddr 8 (L.r - 136) i) (v : Int) :
    m.storeInt a 8 v =⋆ Mm L { f with vz := upd f.vz i v } ov nb Z := by
  subst ha
  have e : ∀ vz, Mm L { f with vz := vz } ov nb Z = CellsAt 8 (L.r - 136) vz 4 ⋆
      (CellsAt 8 (L.r - 72) f.vc 9 ⋆ (cell 4 (L.r - 80) f.c ⋆ (cell 4 (L.r - 84) f.b ⋆
        (cell 8 (L.r - 96) f.sv ⋆ (CellsAt 8 (L.r - 152) f.va 2 ⋆
          (Owned 4 (L.r - 76) ⋆ (Owned 4 (L.r - 88) ⋆ (Owned 8 (L.r - 104) ⋆
            Up L (Xs L ov nb Z))))))))) := by
    intro vz; unfold Mm Fr; ac_rfl
  rw [show f = { f with vz := f.vz } from rfl, e] at h
  rw [e]
  exact CellsAt.store h hi v

theorem mm_va_store {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Z : Mem 64 → Prop} (h : m =⋆ Mm L f ov nb Z) {i : Nat} (hi : i < 2) {a : BitVec 64}
    (ha : a = cellAddr 8 (L.r - 152) i) (v : Int) :
    m.storeInt a 8 v =⋆ Mm L { f with va := upd f.va i v } ov nb Z := by
  subst ha
  have e : ∀ va, Mm L { f with va := va } ov nb Z = CellsAt 8 (L.r - 152) va 2 ⋆
      (CellsAt 8 (L.r - 72) f.vc 9 ⋆ (cell 4 (L.r - 80) f.c ⋆ (cell 4 (L.r - 84) f.b ⋆
        (cell 8 (L.r - 96) f.sv ⋆ (CellsAt 8 (L.r - 136) f.vz 4 ⋆
          (Owned 4 (L.r - 76) ⋆ (Owned 4 (L.r - 88) ⋆ (Owned 8 (L.r - 104) ⋆
            Up L (Xs L ov nb Z))))))))) := by
    intro va; unfold Mm Fr; ac_rfl
  rw [show f = { f with va := f.va } from rfl, e] at h
  rw [e]
  exact CellsAt.store h hi v

theorem mm_nb_store {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Z : Mem 64 → Prop} (h : m =⋆ Mm L f ov nb Z) (fl : NausparseF) {a : BitVec 64}
    (ha : a = nausparseR.addr fl) {k : Nat} (hk : nausparseR.width fl = k) {v w : Int}
    (hv : v = w) :
    m.storeInt a k v =⋆ Mm L f ov (setF nb fl w) Z := by
  subst ha hk hv
  have e : ∀ nb, Mm L f ov nb Z = nausparseR.At nb ⋆ (Fr L.r f ⋆
      (RetCell L.ra L.r ⋆ (Reserve L.K (L.r - 160) ⋆ (Owned 8 (L.r - 160) ⋆
        (SArgs L.r L.pc ⋆ (optR.At ov ⋆ Z)))))) := by
    intro nb; unfold Mm Up Xs; ac_rfl
  rw [e] at h ⊢
  exact nausparseR.store h fl v

theorem optR_store' {m : Mem 64} {ov : OptF → Int} {F : Mem 64 → Prop} (h : m =⋆ optR.At ov ⋆ F)
    (fl : OptF) {a : BitVec 64} (ha : a = optR.addr fl) {k : Nat} (hk : optR.width fl = k)
    {v w : Int} (hv : v = w) : m.storeInt a k v =⋆ optR.At (setF ov fl w) ⋆ F := by
  subst ha hk hv; exact optR.store h fl v

/-- `Mm` but its slot at `r - 160` (where `sparsenauty` puts `nauty()`'s return address). -/
def MmC (L : Loc) (f : FV) (ov : OptF → Int) (nb : NausparseF → Int) (Z : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Fr L.r f ⋆ (RetCell L.ra L.r ⋆ (Reserve L.K (L.r - 160) ⋆ Xs L ov nb Z))

theorem mm_owned160 {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Z : Mem 64 → Prop} (h : m =⋆ Mm L f ov nb Z) :
    m =⋆ Owned 8 (L.r - 160) ⋆ MmC L f ov nb Z := by
  have e : Mm L f ov nb Z = Owned 8 (L.r - 160) ⋆ MmC L f ov nb Z := by
    unfold Mm MmC Up; ac_rfl
  rw [← e]; exact h

/-- `sparsenauty`'s own frame while `nauty()` runs. -/
def NFr (L : Loc) (f : FV) : Mem 64 → Prop :=
  CellsAt 8 (L.r - 72) f.vc 9 ⋆ (cell 4 (L.r - 80) f.c ⋆ (cell 4 (L.r - 84) f.b ⋆
    (cell 8 (L.r - 96) f.sv ⋆ (Owned 4 (L.r - 76) ⋆ (Owned 4 (L.r - 88) ⋆ (Owned 8 (L.r - 104) ⋆
      (RetCell L.ra L.r ⋆ SArgs L.r L.pc)))))))

theorem cells2 (a : BitVec 64) (vs : Nat → Int) :
    CellsAt 8 a vs 2 = cell 8 a (vs 0) ⋆ cell 8 (a + 8) (vs 1) := by
  show (emp ⋆ cell 8 (cellAddr 8 a 0) (vs 0)) ⋆ cell 8 (cellAddr 8 a 1) (vs 1) = _
  rw [emp_sep, show cellAddr 8 a 0 = a by simp only [cellAddr]; bv_omega,
    show cellAddr 8 a 1 = a + 8 by simp only [cellAddr]; bv_omega]

theorem cells4 (a : BitVec 64) (vs : Nat → Int) :
    CellsAt 8 a vs 4 = cell 8 a (vs 0) ⋆ (cell 8 (a + 8) (vs 1) ⋆ (cell 8 (a + 16) (vs 2) ⋆
      cell 8 (a + 24) (vs 3))) := by
  show (((emp ⋆ cell 8 (cellAddr 8 a 0) (vs 0)) ⋆ cell 8 (cellAddr 8 a 1) (vs 1)) ⋆
    cell 8 (cellAddr 8 a 2) (vs 2)) ⋆ cell 8 (cellAddr 8 a 3) (vs 3) = _
  rw [emp_sep, show cellAddr 8 a 0 = a by simp only [cellAddr]; bv_omega,
    show cellAddr 8 a 1 = a + 8 by simp only [cellAddr]; bv_omega,
    show cellAddr 8 a 2 = a + 16 by simp only [cellAddr]; bv_omega,
    show cellAddr 8 a 3 = a + 24 by simp only [cellAddr]; bv_omega]
  simp only [sep_assoc]

/-- The six pushed slots are `nauty()`'s stack arguments. -/
theorem nargs_mem {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Z : Mem 64 → Prop} {sb ws : BitVec 64} {M n : Nat} {v0 v1 v2 : BitVec 64}
    (h : m =⋆ MmC L f ov nb Z) (h0 : f.va 0 = sb.toInt) (h1 : f.va 1 = ptr ws)
    (hz0 : f.vz 0 = v0.toInt) (hv0 : v0.setWidth 32 = BitVec.ofInt 32 ((2 * wsPairs * M : Nat) : Int))
    (hz1 : f.vz 1 = v1.toInt) (hv1 : v1.setWidth 32 = BitVec.ofInt 32 (M : Int))
    (hz2 : f.vz 2 = v2.toInt) (hv2 : v2.setWidth 32 = BitVec.ofInt 32 (n : Int))
    (hz3 : f.vz 3 = ptr L.pc) :
    m =⋆ NautyArgs (L.r - 160) sb ws L.pc M n ⋆ (Reserve L.K (L.r - 160) ⋆
      (optR.At ov ⋆ (nausparseR.At nb ⋆ (Z ⋆ NFr L f)))) := by
  unfold MmC Fr Xs at h
  rw [cells2, cells4, h0, h1, hz0, hz1, hz2, hz3, Track4.Sp.cell_toInt _ sb rfl] at h
  have hA : ∀ m', (cell 8 (L.r - 152) (sb.toNat : Int) ⋆ (cell 8 (L.r - 152 + 8) (ptr ws) ⋆
      (cell 8 (L.r - 136) v0.toInt ⋆ (cell 8 (L.r - 136 + 8) v1.toInt ⋆
        (cell 8 (L.r - 136 + 16) v2.toInt ⋆ cell 8 (L.r - 136 + 24) (ptr L.pc)))))) m' →
      NautyArgs (L.r - 160) sb ws L.pc M n m' := by
    intro m' hm'
    unfold NautyArgs ArgPtr
    rw [show L.r - 160 + 8 = L.r - 152 by bv_omega, show L.r - 160 + 16 = L.r - 152 + 8 by bv_omega,
      show L.r - 160 + 24 = L.r - 136 by bv_omega, show L.r - 160 + 32 = L.r - 136 + 8 by bv_omega,
      show L.r - 160 + 40 = L.r - 136 + 16 by bv_omega,
      show L.r - 160 + 48 = L.r - 136 + 24 by bv_omega]
    refine sep_mono (fun _ h => h) (fun _ h => ?_) hm'
    refine sep_mono (fun _ h => h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => ⟨v0, hv0, h⟩) (fun _ h => ?_) h
    refine sep_mono (fun _ h => ⟨v1, hv1, h⟩) (fun _ h => ?_) h
    exact sep_mono (fun _ h => ⟨v2, hv2, h⟩) (fun _ h => h) h
  have h' := sep_cast h (Q := (cell 8 (L.r - 152) (sb.toNat : Int) ⋆ (cell 8 (L.r - 152 + 8) (ptr ws) ⋆
      (cell 8 (L.r - 136) v0.toInt ⋆ (cell 8 (L.r - 136 + 8) v1.toInt ⋆
        (cell 8 (L.r - 136 + 16) v2.toInt ⋆ cell 8 (L.r - 136 + 24) (ptr L.pc)))))) ⋆
      (Reserve L.K (L.r - 160) ⋆ (optR.At ov ⋆ (nausparseR.At nb ⋆ (Z ⋆ NFr L f))))) (by
    unfold NFr; ac_rfl)
  exact sep_mono hA (fun _ h => h) h'

/-! ### Giving the frame back -/

theorem cell_owned {k : Nat} {a : BitVec 64} {v : Int} {m : Mem 64} (h : cell k a v m) :
    Owned k a m := ⟨_, Int.toBytes_length _ _, h⟩

theorem argInt_owned {a : BitVec 64} {x : Int} {m : Mem 64} (h : ArgInt a x m) : Owned 8 a m := by
  obtain ⟨v, -, h⟩ := h; exact cell_owned h

theorem nautyArgs_owned {r sb ws pc : BitVec 64} {M n : Nat} {m : Mem 64}
    (h : NautyArgs (r - 160) sb ws pc M n m) : (Owned 16 (r - 152) ⋆ Owned 32 (r - 136)) m := by
  have e16 : Owned 16 (r - 152) = Owned 8 (r - 160 + 8) ⋆ Owned 8 (r - 160 + 16) := by
    rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega),
      show r - 152 = r - 160 + 8 by bv_omega,
      show r - 160 + 8 + BitVec.ofNat 64 8 = r - 160 + 16 by bv_omega]
  have e32 : Owned 32 (r - 136) = Owned 8 (r - 160 + 24) ⋆ (Owned 8 (r - 160 + 32) ⋆
      (Owned 8 (r - 160 + 40) ⋆ Owned 8 (r - 160 + 48))) := by
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega), Owned.split 8 8 _ (by omega),
      show r - 136 = r - 160 + 24 by bv_omega,
      show r - 160 + 24 + BitVec.ofNat 64 8 = r - 160 + 32 by bv_omega,
      show r - 160 + 32 + BitVec.ofNat 64 8 = r - 160 + 40 by bv_omega,
      show r - 160 + 40 + BitVec.ofNat 64 8 = r - 160 + 48 by bv_omega]
  rw [e16, e32, sep_assoc]
  unfold NautyArgs ArgPtr at h
  refine sep_mono (fun _ h => cell_owned h) (fun _ h => ?_) h
  refine sep_mono (fun _ h => cell_owned h) (fun _ h => ?_) h
  refine sep_mono (fun _ h => argInt_owned h) (fun _ h => ?_) h
  refine sep_mono (fun _ h => argInt_owned h) (fun _ h => ?_) h
  exact sep_mono (fun _ h => argInt_owned h) (fun _ h => cell_owned h) h

/-- `sparsenauty`'s frame, `nauty()`'s arguments and stack are `Owned` again at the `ret`. -/
theorem fin_mem {m : Mem 64} {L : Loc} {f : FV} {sb ws : BitVec 64} {M n : Nat}
    {X : Mem 64 → Prop} (hK : L.K < 2 ^ 60)
    (h : m =⋆ RetCell L.ra L.r ⋆ (CellsAt 8 (L.r - 72) f.vc 9 ⋆ (cell 4 (L.r - 80) f.c ⋆
      (cell 4 (L.r - 84) f.b ⋆ (cell 8 (L.r - 96) f.sv ⋆ (Owned 4 (L.r - 76) ⋆
        (Owned 4 (L.r - 88) ⋆ (Owned 8 (L.r - 104) ⋆ (NautyArgs (L.r - 160) sb ws L.pc M n ⋆
          (Owned 8 (L.r - 160) ⋆ (Reserve L.K (L.r - 160) ⋆ X))))))))))) :
    m =⋆ Owned 8 L.r ⋆ (Reserve (160 + L.K) L.r ⋆ X) := by
  rw [reserve_split L.r L.K hK]
  have h2 : m =⋆ Owned 8 L.r ⋆ (Owned 72 (L.r - 72) ⋆ (Owned 4 (L.r - 80) ⋆
      (Owned 4 (L.r - 84) ⋆ (Owned 8 (L.r - 96) ⋆ (Owned 4 (L.r - 76) ⋆
        (Owned 4 (L.r - 88) ⋆ (Owned 8 (L.r - 104) ⋆ ((Owned 16 (L.r - 152) ⋆ Owned 32 (L.r - 136)) ⋆
          (Owned 8 (L.r - 160) ⋆ (Reserve L.K (L.r - 160) ⋆ X)))))))))) := by
    refine sep_mono (fun _ h => cell_owned h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => CellsAt.owned 8 _ f.vc 9 _ (by omega) h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => cell_owned h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => cell_owned h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => cell_owned h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => h) (fun _ h => ?_) h
    refine sep_mono (fun _ h => h) (fun _ h => ?_) h
    exact sep_mono (fun _ h => nautyArgs_owned h) (fun _ h => h) h
  exact sep_cast h2 (by ac_rfl)

/-! ### The frame around the `nauty_zalloc` call -/

/-- Everything of `Mm` but the four cells at `r - 136`, the workspace being `Q`'s. -/
def ZF (L : Loc) (f : FV) (ov : OptF → Int) (nb : NausparseF → Int) (Q : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 8 (L.r - 72) f.vc 9 ⋆ (cell 4 (L.r - 80) f.c ⋆ (cell 4 (L.r - 84) f.b ⋆
    (cell 8 (L.r - 96) f.sv ⋆ (CellsAt 8 (L.r - 152) f.va 2 ⋆ (Owned 4 (L.r - 76) ⋆
      (Owned 4 (L.r - 88) ⋆ (Owned 8 (L.r - 104) ⋆ Up L (Xs L ov nb Q))))))))

theorem zpre_mem {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Q : Mem 64 → Prop} {ra : Int64}
    (h : m =⋆ Mm L { f with vz := upd f.vz 3 ra.toBitVec.toInt } ov nb (Heap ⋆ Q)) :
    m =⋆ RetCell ra (L.r - 112) ⋆ (Reserve 24 (L.r - 112) ⋆ (Heap ⋆ ZF L f ov nb Q)) := by
  have e1 : CellsAt 8 (L.r - 136) (upd f.vz 3 ra.toBitVec.toInt) 4 =
      CellsAt 8 (L.r - 136) f.vz 3 ⋆ cell 8 (L.r - 112) ra.toBitVec.toInt := by
    show CellsAt 8 _ (upd f.vz 3 ra.toBitVec.toInt) 3 ⋆
      cell 8 (cellAddr 8 (L.r - 136) 3) (upd f.vz 3 ra.toBitVec.toInt 3) = _
    rw [CellsAt.congr (ws := f.vz) (fun i hi => by simp [upd]; omega),
      show cellAddr 8 (L.r - 136) 3 = L.r - 112 by simp only [cellAddr]; bv_omega]
    simp [upd]
  unfold Mm Fr at h
  rw [e1] at h
  have h2 := sep_cast h (Q := CellsAt 8 (L.r - 136) f.vz 3 ⋆ (cell 8 (L.r - 112) ra.toBitVec.toInt ⋆
      (Heap ⋆ ZF L f ov nb Q))) (by unfold ZF Up Xs; ac_rfl)
  have h3 := CellsAt.owned_sep (by omega) h2
  have e3 : Reserve 24 (L.r - 112) = Owned (8 * 3) (L.r - 136) := by
    rw [Reserve, show L.r - 112 - BitVec.ofNat 64 24 = L.r - 136 by bv_omega]
  rw [e3, sep_comm_l]
  exact h3

theorem zpost_mem {m : Mem 64} {L : Loc} {f : FV} {ov : OptF → Int} {nb : NausparseF → Int}
    {Q W : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (L.r - 112) ⋆ (Reserve 24 (L.r - 112) ⋆ (Heap ⋆ (W ⋆ ZF L f ov nb Q)))) :
    ∃ vz, m =⋆ Mm L { f with vz := vz } ov nb (Heap ⋆ (W ⋆ Q)) := by
  have e3 : Reserve 24 (L.r - 112) = Owned 24 (L.r - 136) := by
    rw [Reserve, show L.r - 112 - BitVec.ofNat 64 24 = L.r - 136 by bv_omega]
  have hs := Owned.split 24 8 (L.r - 136) (by omega)
  rw [show L.r - 136 + BitVec.ofNat 64 24 = L.r - 112 by bv_omega] at hs
  rw [e3, ← sep_assoc, sep_comm (Owned 8 _) (Owned 24 _), ← hs] at h
  have h4 : m =⋆ (fun m' => ∃ vz, CellsAt 8 (L.r - 136) vz 4 m') ⋆
      (Heap ⋆ (W ⋆ ZF L f ov nb Q)) :=
    sep_mono (fun m' h' => CellsAt.of_owned 8 _ 4 m' (by omega) h') (fun _ h => h) h
  obtain ⟨vz, h5⟩ := Track4.Sp.IO.sep_ex.1 h4
  exact ⟨vz, sep_cast h5 (by unfold Mm Fr ZF Up Xs; ac_rfl)⟩

end Track4.Sp.Fn.Harness.SN
