import Track4.Sp.Lib.Refine
import Track4.Sp.Lib.RomInv
import Track4.Sp.Fn.Free
import Track4.Sp.Fn.Calloc
import Track4.Sp.Fn.KStep
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Fn.Doref

open Track4.Sparse Track4.Sp.NautyState
open Track4.Sp.IO (rip_addr ite_True' ite_False')

theorem ofInt_i64 (x : Int64) : BitVec.ofInt 64 x.toInt = x.toBitVec := by
  rw [Int64.toInt, BitVec.ofInt_toInt]

/-- Normalise and prove a `kstep` address equation. -/
macro "daddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
  ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, ofInt_i64,
  Int64.toBitVec_ofNat] <;> bv_omega))

/-- An 8-byte cell read back as a 64-bit value. -/
theorem ofInt_bytes8 (x : Int) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x)) = BitVec.ofInt 64 x := by
  rw [ofBytes_toBytes, Int.take]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  rw [Int.emod_emod_of_dvd _ (by decide)]

theorem store_at {m : Mem 64} {a a' : BitVec 64} {k : Nat} {v : Int} {Q : Mem 64 → Prop}
    (e : a = a') (h : m.storeInt a' k v =⋆ Q) : m.storeInt a k v =⋆ Q := e ▸ h

/-- An aligned SSE store (`movaps`) into memory the separation-logic hypothesis owns. -/
theorem storeAvx_sep_al (s : MachineData) (addr : BitVec 64) (w : AvxWidth) (v : w.type)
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

theorem sep_at {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- `doref`'s stack arguments above the return address at `r`: `invar` (`count` for `refproc`),
`active`, `code`, `refproc` (`rp`), `invarproc` (`NULL`), `mininvarlev`, `maxinvarlev`,
`invararg` and `digraph` (unread), `m`, `n`. -/
def DArgs (r : BitVec 64) (pcnt pact pcode : BitVec 64) (rp mi ma : Int) (M n : Nat) :
    Mem 64 → Prop :=
  cell 8 (r + 8) (ptr pcnt) ⋆ (cell 8 (r + 16) (ptr pact) ⋆ (cell 8 (r + 24) (ptr pcode) ⋆
  (cell 8 (r + 32) rp ⋆ (cell 8 (r + 40) 0 ⋆ (StackInt (r + 48) mi ⋆ (StackInt (r + 56) ma ⋆
  (Owned 16 (r + 64) ⋆ (StackInt (r + 80) M ⋆ StackInt (r + 88) n))))))))

/-- The fixed parameters of a `doref` run: the entry `rsp` `r`, the reservation `176 + d`
(`d` for `refproc`), the return address, the stack arguments. -/
structure DP where
  r : BitVec 64
  d : Nat
  ra : Int64
  pcnt : BitVec 64
  pact : BitVec 64
  pcode : BitVec 64
  rp : Int
  mi : Int
  ma : Int
  M : Nat
  n : Nat

/-- The components of `doref`'s memory in its body, in order: the stack below the locals (the
callees' part, `refproc`'s `d` bytes), `vs`, nine slots from `r - 176` (`vs 0 … vs 4` for the
callees' return addresses and stack arguments, `vs 5 … vs 8` doref's locals at `r - 136`), two
16-byte vector slots, `ws`, nine slots from `r - 72` (the saved registers from `ws 3`), the return address, the stack arguments and `X`. -/
def items (P : DP) (vs ws : Nat → Int) (X : Mem 64 → Prop) : List (Mem 64 → Prop) :=
  [Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)),   -- 0
   CellsAt 8 (P.r - 176) vs 9,                      -- 1
   Owned 16 (P.r - 104),                            -- 2
   Owned 16 (P.r - 88),                             -- 3
   CellsAt 8 (P.r - 72) ws 9,                       -- 4
   RetCell P.ra P.r,                                -- 5
   cell 8 (P.r + 8) (ptr P.pcnt),                   -- 6
   cell 8 (P.r + 16) (ptr P.pact),                  -- 7
   cell 8 (P.r + 24) (ptr P.pcode),                 -- 8
   cell 8 (P.r + 32) P.rp,                          -- 9
   cell 8 (P.r + 40) 0,                             -- 10
   StackInt (P.r + 48) P.mi,                        -- 11
   StackInt (P.r + 56) P.ma,                        -- 12
   Owned 16 (P.r + 64),                             -- 13
   StackInt (P.r + 80) P.M,                         -- 14
   StackInt (P.r + 88) P.n,                         -- 15
   X]                                               -- 16

/-- `doref`'s memory in its body. -/
def Body (P : DP) (vs ws : Nat → Int) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  sepList (items P vs ws X)

theorem sepList_get : ∀ (l : List (Mem 64 → Prop)) (i : Nat) (h : i < l.length),
    sepList l = l[i] ⋆ sepList (l.eraseIdx i)
  | [], i, h => absurd h (Nat.not_lt_zero _)
  | p :: l, 0, _ => rfl
  | p :: l, i + 1, h => by
    show (p ⋆ sepList l) = l[i]'(by simp at h; omega) ⋆ (p ⋆ sepList (l.eraseIdx i))
    rw [sepList_get l i (by simpa using h), sep_comm_l]

/-- The rest of the body once component `i` is split out. -/
def rest (P : DP) (vs ws : Nat → Int) (X : Mem 64 → Prop) (i : Nat) : Mem 64 → Prop :=
  sepList ((items P vs ws X).eraseIdx i)

theorem body_split (P : DP) (vs ws : Nat → Int) (X : Mem 64 → Prop) (i : Nat) (h : i < 17) :
    Body P vs ws X = (items P vs ws X)[i]'(by simp [items]; omega) ⋆ rest P vs ws X i :=
  sepList_get _ i _

theorem rest_vs (P : DP) (vs vs' ws : Nat → Int) (X : Mem 64 → Prop) :
    rest P vs' ws X 1 = rest P vs ws X 1 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_ws (P : DP) (vs ws ws' : Nat → Int) (X : Mem 64 → Prop) :
    rest P vs ws' X 4 = rest P vs ws X 4 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_X (P : DP) (vs ws : Nat → Int) (X X' : Mem 64 → Prop) :
    rest P vs ws X' 16 = rest P vs ws X 16 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

section Focus
variable {P : DP} {vs ws : Nat → Int} {X : Mem 64 → Prop} {m : Mem 64}

theorem body_get (h : m =⋆ Body P vs ws X) (i : Nat) (hi : i < 17) :
    m =⋆ (items P vs ws X)[i]'(by simp [items]; omega) ⋆ rest P vs ws X i := by
  rw [body_split P vs ws X i hi] at h; exact h

theorem vs_load (h : m =⋆ Body P vs ws X) {i : Nat} (hi : i < 9) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (P.r - 176) i)) ⋆ F :=
  CellsAt.load (body_get h 1 (by decide)) hi

theorem ws_load (h : m =⋆ Body P vs ws X) {i : Nat} (hi : i < 9) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ws i)).At (cellAddr 8 (P.r - 72) i)) ⋆ F :=
  CellsAt.load (body_get h 4 (by decide)) hi

theorem vs_store (h : m =⋆ Body P vs ws X) {i : Nat} (hi : i < 9) (v : Int) :
    m.storeInt (cellAddr 8 (P.r - 176) i) 8 v =⋆ Body P (upd vs i v) ws X := by
  rw [body_split _ _ _ _ 1 (by decide), rest_vs P vs]
  exact CellsAt.store (body_get h 1 (by decide)) hi v

theorem ws_store (h : m =⋆ Body P vs ws X) {i : Nat} (hi : i < 9) (v : Int) :
    m.storeInt (cellAddr 8 (P.r - 72) i) 8 v =⋆ Body P vs (upd ws i v) X := by
  rw [body_split _ _ _ _ 4 (by decide), rest_ws P vs ws]
  exact CellsAt.store (body_get h 4 (by decide)) hi v

/-- An owned component `i` of `k` bytes at `a`: its bytes, and a store into it keeps the body. -/
theorem owned_slot (h : m =⋆ Body P vs ws X) (i k : Nat) (a : BitVec 64) (hi : i < 17)
    (he : (items P vs ws X)[i]'(by simp [items]; omega) = Owned k a) :
    ∃ bs : List UInt8, bs.length = k ∧ (m =⋆ Eq (bs.At a) ⋆ rest P vs ws X i) ∧
      ∀ v : Int, m.storeInt a k v =⋆ Body P vs ws X := by
  have h1 := body_get h i hi
  rw [he] at h1
  obtain ⟨bs, hbl, h2⟩ := Owned.elim h1
  refine ⟨bs, hbl, h2, fun v => ?_⟩
  have h3 := Mem.storeInt_sep _ k _ _ m ⟨h2, hbl⟩ v
  rw [body_split _ _ _ _ i hi, he]
  exact Owned.intro h3 (Int.toBytes_length _ _)

/-- An 8-byte cell component. -/
theorem cell_slot (h : m =⋆ Body P vs ws X) (i : Nat) (a : BitVec 64) (v : Int) (hi : i < 17)
    (he : (items P vs ws X)[i]'(by simp [items]; omega) = cell 8 a v) :
    m =⋆ Eq ((Int.toBytes 8 v).At a) ⋆ rest P vs ws X i := by
  have h1 := body_get h i hi
  rw [he] at h1; exact h1

/-- A stack `int` component. -/
theorem int_slot (h : m =⋆ Body P vs ws X) (i : Nat) (a : BitVec 64) (x : Int) (hi : i < 17)
    (he : (items P vs ws X)[i]'(by simp [items]; omega) = StackInt a x) :
    ∃ (bs : List UInt8) (F' : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 x ∧ (m =⋆ Eq (bs.At a) ⋆ F') := by
  have h1 := body_get h i hi
  rw [he] at h1; exact StackInt.load h1

/-- A field of nautil.c's statics, at the front of `X`. -/
theorem nautil_load {b : NautilF → Int} {Y : Mem 64 → Prop}
    (h : m =⋆ Body P vs ws (nautilR.At b ⋆ Y)) (f : NautilF) :
    ∃ F, m =⋆ Eq ((Int.toBytes (nautilR.width f) (b f)).At (nautilR.addr f)) ⋆ F := by
  have h1 : m =⋆ (nautilR.At b ⋆ Y) ⋆ rest P vs ws (nautilR.At b ⋆ Y) 16 := body_get h 16 (by decide)
  rw [sep_assoc] at h1
  exact ⟨_, nautilR.load h1 f⟩

theorem nautil_store {b : NautilF → Int} {Y : Mem 64 → Prop}
    (h : m =⋆ Body P vs ws (nautilR.At b ⋆ Y)) (f : NautilF) (v : Int) :
    m.storeInt (nautilR.addr f) (nautilR.width f) v =⋆ Body P vs ws (nautilR.At (setF b f v) ⋆ Y) := by
  have h1 : m =⋆ (nautilR.At b ⋆ Y) ⋆ rest P vs ws (nautilR.At b ⋆ Y) 16 := body_get h 16 (by decide)
  rw [sep_assoc] at h1
  rw [body_split _ _ _ _ 16 (by decide), rest_X P vs ws (nautilR.At b ⋆ Y)]
  show _ =⋆ (nautilR.At (setF b f v) ⋆ Y) ⋆ _
  rw [sep_assoc]
  exact nautilR.store h1 f v

end Focus

theorem owned_cut (i j : Nat) {n : Nat} (a b : BitVec 64) (hn : i + j = n)
    (hb : b = a + BitVec.ofNat 64 i) (h : n ≤ 2 ^ 64) : Owned n a = Owned i a ⋆ Owned j b := by
  subst hn hb; exact Owned.split i j a h

theorem low_addr (r : BitVec 64) (d : Nat) :
    r - BitVec.ofNat 64 (176 + d) + BitVec.ofNat 64 d = r - 176 := by
  have h1 : BitVec.ofNat 64 (176 + d) = BitVec.ofNat 64 d + 176#64 := by
    rw [show 176 + d = d + 176 by omega, BitVec.ofNat_add]
  rw [h1]; generalize BitVec.ofNat 64 d = x; bv_omega

/-- The reservation, cut into the body's stack components. -/
theorem reserve_split (r : BitVec 64) (d : Nat) (hd : d < 2 ^ 32) :
    Reserve (176 + d) r = Owned d (r - BitVec.ofNat 64 (176 + d)) ⋆ (Owned 72 (r - 176) ⋆
      (Owned 16 (r - 104) ⋆ (Owned 16 (r - 88) ⋆ Owned 72 (r - 72)))) := by
  rw [Reserve, owned_cut d 176 _ (r - 176) (by omega) (low_addr r d).symm (by omega),
    owned_cut 72 104 _ (r - 104) rfl (by bv_omega) (by omega),
    owned_cut 16 88 _ (r - 88) rfl (by bv_omega) (by omega),
    owned_cut 16 72 _ (r - 72) rfl (by bv_omega) (by omega)]

/-- The body with the two arrays of slots in front. -/
theorem body_eq (P : DP) (vs ws : Nat → Int) (X : Mem 64 → Prop) :
    Body P vs ws X = CellsAt 8 (P.r - 176) vs 9 ⋆ (CellsAt 8 (P.r - 72) ws 9 ⋆
      (Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆ (Owned 16 (P.r - 104) ⋆
      (Owned 16 (P.r - 88) ⋆ (RetCell P.ra P.r ⋆
      (DArgs P.r P.pcnt P.pact P.pcode P.rp P.mi P.ma P.M P.n ⋆ X)))))) := by
  simp only [Body, items, sepList, DArgs, sep_emp]
  ac_rfl

/-- The caller's view at the entry, as the body with unknown slots. -/
theorem entry_mem {m : Mem 64} (P : DP) {X : Mem 64 → Prop} (hd : P.d < 2 ^ 32)
    (h : m =⋆ RetCell P.ra P.r ⋆ (Reserve (176 + P.d) P.r ⋆
      (DArgs P.r P.pcnt P.pact P.pcode P.rp P.mi P.ma P.M P.n ⋆ X))) :
    ∃ vs ws, m =⋆ Body P vs ws X := by
  rw [reserve_split P.r P.d hd] at h
  have e : (RetCell P.ra P.r ⋆ ((Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆
      (Owned 72 (P.r - 176) ⋆ (Owned 16 (P.r - 104) ⋆ (Owned 16 (P.r - 88) ⋆
      Owned 72 (P.r - 72))))) ⋆
      (DArgs P.r P.pcnt P.pact P.pcode P.rp P.mi P.ma P.M P.n ⋆ X))) =
      Owned 72 (P.r - 176) ⋆ (Owned 72 (P.r - 72) ⋆
      (Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆ (Owned 16 (P.r - 104) ⋆
      (Owned 16 (P.r - 88) ⋆ (RetCell P.ra P.r ⋆
      (DArgs P.r P.pcnt P.pact P.pcode P.rp P.mi P.ma P.M P.n ⋆ X)))))) := by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd1, h1, h2⟩ := h
  obtain ⟨m3, m4, hu', hd2, h3, h4⟩ := h2
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (P.r - 176) 9 m1 (by omega) h1
  obtain ⟨ws, hws⟩ := CellsAt.of_owned 8 (P.r - 72) 9 m3 (by omega) h3
  refine ⟨vs, ws, ?_⟩
  rw [body_eq]
  exact ⟨m1, m2, hu, hd1, hvs, m3, m4, hu', hd2, hws, h4⟩

/-- Back to the caller's view after the `ret`: the return-address slot and the reservation are
owned again. -/
theorem ret_mem {m : Mem 64} (P : DP) {vs ws : Nat → Int} {X : Mem 64 → Prop} (hd : P.d < 2 ^ 32)
    (h : m =⋆ Body P vs ws X) :
    m =⋆ Owned 8 P.r ⋆ (Reserve (176 + P.d) P.r ⋆
      (DArgs P.r P.pcnt P.pact P.pcode P.rp P.mi P.ma P.M P.n ⋆ X)) := by
  rw [body_eq] at h
  have h' := sep_mono (fun m' h => CellsAt.owned 8 _ vs 9 m' (by omega) h)
    (fun _ h => sep_mono (fun m' h => CellsAt.owned 8 _ ws 9 m' (by omega) h)
      (fun _ h => h) h) h
  rw [reserve_split P.r P.d hd]
  have hr : ∀ m', RetCell P.ra P.r m' → Owned 8 P.r m' :=
    fun _ h => ⟨_, Int.toBytes_length _ _, h⟩
  have h'' : m =⋆ Owned (8 * 9) (P.r - 176) ⋆ (Owned (8 * 9) (P.r - 72) ⋆
      (Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆ (Owned 16 (P.r - 104) ⋆
      (Owned 16 (P.r - 88) ⋆ (Owned 8 P.r ⋆
      (DArgs P.r P.pcnt P.pact P.pcode P.rp P.mi P.ma P.M P.n ⋆ X)))))) := by
    refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => ?_) h) h'
    iterate 3 refine sep_mono (fun _ h => h) (fun _ h => ?_) h
    exact sep_mono hr (fun _ h => h) h
  have e : (Owned (8 * 9) (P.r - 176) ⋆ (Owned (8 * 9) (P.r - 72) ⋆
      (Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆ (Owned 16 (P.r - 104) ⋆
      (Owned 16 (P.r - 88) ⋆ (Owned 8 P.r ⋆
      (DArgs P.r P.pcnt P.pact P.pcode P.rp P.mi P.ma P.M P.n ⋆ X))))))) =
      (Owned 8 P.r ⋆ ((Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆ (Owned 72 (P.r - 176) ⋆
      (Owned 16 (P.r - 104) ⋆ (Owned 16 (P.r - 88) ⋆ Owned 72 (P.r - 72))))) ⋆
      (DArgs P.r P.pcnt P.pact P.pcode P.rp P.mi P.ma P.M P.n ⋆ X))) := by ac_rfl
  rw [e] at h''; exact h''

/-- The saved-register slots after the six `push`es. -/
def wsE (t : MachineData) (ws : Nat → Int) : Nat → Int :=
  upd (upd (upd (upd (upd (upd ws 8 t.regs.r15.toBitVec.toInt) 7 t.regs.r14.toBitVec.toInt) 6
    t.regs.r13.toBitVec.toInt) 5 t.regs.r12.toBitVec.toInt) 4 t.regs.rbp.toBitVec.toInt) 3
    t.regs.rbx.toBitVec.toInt

end Track4.Sp.Fn.Doref
