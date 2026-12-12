import Track4.Fn.Refine1.PlaceMem

/-!
# The rest of a nontrivial cell: the common part

`PC`: what stays fixed from `NtCounted` (index 220) to `NtCellOut` (index 360), and `PC.Ok`, the
facts about it; `Q C`, the goal at index 360; `cellOut_intro`, `NtCellOut` from the final
state; the value lemmas the block proofs use.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Place

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

/-- What stays fixed from index 220 to index 360. -/
structure PC (n : Nat) where
  E : Env n
  ws : VSet n
  st : RefineSt n
  c1 : Nat
  c2 : Nat
  b0 : FrameF → Int
  w0 : BitVec 64
  cnt : Nat → Int
  bk0 : Nat → Int

namespace PC
variable {n : Nat} (C : PC n)

def cs : List Nat := Hex.GraphIso.Nauty.countsOf C.E.ctx C.st.lab C.ws C.c1 C.c2
def A : Nat := cmin C.cs
def B : Nat := cmax C.cs
abbrev st2 : RefineSt n := Hex.GraphIso.Nauty.nontrivialCell C.E.ctx C.E.level C.ws C.c1 C.c2 C.st

/-- The facts at index 220 that stay true. -/
structure Ok : Prop where
  eok : C.E.Ok
  cok : CellOk C.E C.st C.c1 C.c2
  slots : Slots C.E C.b0
  scal : Scal C.b0 C.st
  act : SetRep (fun _ => C.w0) 1 C.st.active
  level : BitVec.ofInt 32 (C.b0 .level) = BitVec.ofNat 32 C.E.level
  wperm : BitVec.ofInt 64 (C.b0 .wperm) = C.E.wpp
  ws0 : SetRep (fun _ => BitVec.ofInt 64 (C.b0 .ws0)) 1 C.ws
  s1 : BitVec.ofInt 32 (C.b0 .cell1) = BitVec.ofNat 32 C.c1
  s1x : BitVec.ofInt 64 (C.b0 .cell1x) = BitVec.ofNat 64 C.c1
  s1y : BitVec.ofInt 64 (C.b0 .cell1y) = BitVec.ofNat 64 C.c1
  off4 : BitVec.ofInt 64 (C.b0 .off4) = BitVec.ofNat 64 (4 * C.c1)
  s2 : BitVec.ofInt 32 (C.b0 .cell2) = BitVec.ofNat 32 (C.c2 - 1)
  labc : BitVec.ofInt 64 (C.b0 .labc) = cellAddr 4 C.E.pl C.c1
  off4p : BitVec.ofInt 64 (C.b0 .off4p) = BitVec.ofNat 64 (4 * C.c1 + 4)
  diff : BitVec.ofInt 32 (C.b0 .diff) = BitVec.ofNat 32 (C.c2 - 1 - C.c1)
  cnt : ∀ o ≤ C.c2 - C.c1, C.cnt (C.c1 + o) = C.cs[o]!
  bk : ∀ v, C.A ≤ v → v ≤ C.B → C.bk0 v = Hex.GraphIso.Nauty.multOf C.cs v
  bkB : 0 ≤ C.E.nb .bucket ∧ C.E.nb .bucket + 4 * C.E.bkN ≤ 2 ^ 47

end PC

variable {n : Nat}

/-! ## Values -/

theorem u64_ofNat (x : UInt64) (k : Nat) : BitVec.ofNat k x.toNat = x.toBitVec.setWidth k := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem sw_ofNat (x : Nat) {k m : Nat} (h : k ≤ m) :
    (BitVec.ofNat m x).setWidth k = BitVec.ofNat k x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 h)

theorem sw_up {x : Nat} {k : Nat} (m : Nat) (hx : x < 2 ^ k) (h : k ≤ m) :
    (BitVec.ofNat k x).setWidth m = BitVec.ofNat m x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have : x < 2 ^ m := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt this]

theorem mash_bv (l i : Nat) (hl : l < 2 ^ 64) (hi : i < 2 ^ 64) :
    ((BitVec.ofNat 64 l ^^^ 0x6b1d#64) + BitVec.ofNat 64 i).setWidth 32 &&& 0x7fff#32 =
      BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash l i) := by
  apply BitVec.eq_of_toNat_eq
  have hx : l ^^^ 27421 < 2 ^ 64 := Nat.xor_lt_two_pow hl (by decide)
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_xor,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hi, Hex.GraphIso.Nauty.mash]
  rw [show (27421 : Nat) % 2 ^ 64 = 27421 from rfl, show (32767 : Nat) % 2 ^ 32 = 2 ^ 15 - 1 from rfl,
    show (0o65435 : Nat) = 27421 from rfl, show (0o77777 : Nat) = 2 ^ 15 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  generalize (l ^^^ 27421) + i = x
  omega

/-- Normalise the register reads `kstep` leaves. -/
macro "knorm" : tactic => `(tactic| simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero,
  BitVec.ofNat_toNat, BitVec.setWidth_eq, u64_ofNat, ofInt_ofBytes_toBytes 32 4 rfl,
  ofInt_ofBytes_toBytes 64 8 rfl, FrameF.width, BitVec.ofInt_toInt, BitVec.setWidth_setWidth_of_le,
  Nat.le_refl])

theorem frame_store' {a : BitVec 64} {b : FrameF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frameR a).At b ⋆ F) (f : FrameF) {addr : BitVec 64}
    (e : addr = a + BitVec.ofNat 64 f.off) {k : Nat} (hk : k = f.width) (v : Int) :
    m.storeInt addr k v =⋆ (frameR a).At (setF b f v) ⋆ F := by
  subst e hk; exact frame_store h f v

theorem absent_frame {a : BitVec 64} {b : FrameF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (habs : Absent bitTbl 512 m) (h : m =⋆ (frameR a).At b ⋆ F) (f : FrameF) {addr : BitVec 64}
    (e : addr = a + BitVec.ofNat 64 f.off) {k : Nat} (hk : k = f.width) (v : Int) :
    Absent bitTbl 512 (m.storeInt addr k v) := by
  subst e hk; exact habs.store (frame_load h f) (Int.toBytes_length _ _) v

/-- A store into a cell of an array, at an address equal to the cell's, of a value equal to
`v'`. -/
theorem cells_store' {m : Mem 64} {k : Nat} {a : BitVec 64} {vs : Nat → Int} {N i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt k a vs N ⋆ R) (hi : i < N) {addr : BitVec 64}
    (e : addr = cellAddr k a i) {k' : Nat} (hk : k' = k) {v v' : Int} (hv : v = v') :
    m.storeInt addr k' v =⋆ CellsAt k a (upd vs i v') N ⋆ R := by
  subst e hk hv; exact CellsAt.store h hi v

theorem cells_absent' {m : Mem 64} {k : Nat} {a : BitVec 64} {vs : Nat → Int} {N i : Nat}
    {R : Mem 64 → Prop} (habs : Absent bitTbl 512 m) (h : m =⋆ CellsAt k a vs N ⋆ R) (hi : i < N)
    {addr : BitVec 64} (e : addr = cellAddr k a i) {k' : Nat} (hk : k' = k) (v : Int) :
    Absent bitTbl 512 (m.storeInt addr k' v) := by
  subst e hk
  obtain ⟨F, hF⟩ := CellsAt.load h hi
  exact habs.store hF (Int.toBytes_length _ _) v

/-- A store into a single cell. -/
theorem cell_store' {m : Mem 64} {k : Nat} {a : BitVec 64} {v0 : Int} {R : Mem 64 → Prop}
    (h : m =⋆ cell k a v0 ⋆ R) {addr : BitVec 64} (e : addr = a) {k' : Nat} (hk : k' = k)
    {v v' : Int} (hv : v = v') : m.storeInt addr k' v =⋆ cell k a v' ⋆ R := by
  subst e hk hv
  exact Mem.storeInt_sep _ _ _ _ m ⟨h, Int.toBytes_length _ _⟩ v

theorem cell_absent' {m : Mem 64} {k : Nat} {a : BitVec 64} {v0 : Int} {R : Mem 64 → Prop}
    (habs : Absent bitTbl 512 m) (h : m =⋆ cell k a v0 ⋆ R) {addr : BitVec 64} (e : addr = a)
    {k' : Nat} (hk : k' = k) (v : Int) : Absent bitTbl 512 (m.storeInt addr k' v) := by
  subst e hk
  exact habs.store h (Int.toBytes_length _ _) v

theorem arrInt_set (p : Array Nat) {i : Nat} (v : Nat) (hi : i < p.size) :
    arrInt (p.set! i v) = upd (arrInt p) i v := by
  funext q
  simp only [arrInt, upd]
  by_cases h : q = i
  · subst h; rw [Array.getElem!_set!_self _ _ _ hi, if_pos rfl]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h), if_neg h]

theorem setF_eq_self {α : Type} [DecidableEq α] (b : α → Int) (f : α) : setF b f (b f) = b := by
  funext g; by_cases h : g = f
  · subst h; rw [setF_self]
  · rw [setF_ne _ _ h]

theorem memAt_mono {E : Env n} {b : FrameF → Int} {B B' : Mem 64 → Prop} {s : MachineData}
    (h : MemAt E b B s) (hB : ∀ m, B m → B' m) : MemAt E b B' s :=
  sep_mono_r (fun _ h => sep_mono_r hB h) h

/-- The slots the code writes from index 220 to index 360. -/
def Written (f : FrameF) : Prop := f = .code ∨ f = .hint ∨ f = .maxpos ∨ f = .cell1

/-- `NtCellOut` from the state at index 360. -/
theorem cellOut_intro (C : PC n) (hC : C.Ok) {st' : RefineSt n} {w : BitVec 64}
    {b : FrameF → Int} {cnt bk : Nat → Int} {WP : Mem 64 → Prop} {s : MachineData}
    (hbase : Base C.E s) (hb : ∀ f, ¬ Written f → b f = C.b0 f) (hscal : Scal b st')
    (hact : SetRep (fun _ => w) 1 st'.active)
    (hm : MemAt C.E b (Bd C.E (arrInt st'.lab) (arrInt st'.ptn) st'.numcells w cnt bk WP) s)
    (hWP : ∀ m, WP m → DynBlock 4 (C.E.nb .workpermSz) (C.E.nb .workperm) m)
    (hr14 : s.regs.r14.toBitVec = C.E.bkp)
    (hc1 : BitVec.ofInt 32 (b .cell1) = BitVec.ofNat 32 C.c2) :
    NtCellOut C.E C.ws st' C.c2 s := by
  have e : ∀ f, ¬ Written f → b f = C.b0 f := hb
  have nw : ∀ f, f ≠ .code → f ≠ .hint → f ≠ .maxpos → f ≠ .cell1 → ¬ Written f := by
    intro f h1 h2 h3 h4 h; rcases h with h | h | h | h <;> contradiction
  have E' : ∀ f, f ≠ .code → f ≠ .hint → f ≠ .maxpos → f ≠ .cell1 → b f = C.b0 f :=
    fun f h1 h2 h3 h4 => e f (nw f h1 h2 h3 h4)
  have sl := hC.slots
  refine ⟨w, b, ⟨hbase, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hscal, hact,
    memAt_mono hm fun _ h => body_of_bd C.E hC.eok hC.bkB st' w cnt bk hWP h⟩,
    ⟨?_, ?_, ?_, hr14⟩, hc1⟩
  all_goals first
    | rw [E' _ (by decide) (by decide) (by decide) (by decide)]
  · exact sl.g
  · exact sl.lab
  · exact sl.ptn
  · exact sl.nc
  · exact sl.cnt
  · exact sl.lab8
  · exact sl.rbx
  · exact sl.rbp
  · exact sl.r12
  · exact sl.r13
  · exact sl.r14
  · exact sl.r15
  · exact hC.level
  · exact hC.wperm
  · exact hC.ws0


theorem cs_ne (C : PC n) (hC : C.Ok) : C.cs ≠ [] := by
  intro h
  have h3 := cs_length C.E.ctx C.st.lab C.ws C.c1 C.c2
  have := hC.cok.c12
  rw [show Hex.GraphIso.Nauty.countsOf C.E.ctx C.st.lab C.ws C.c1 C.c2 = C.cs from rfl, h,
    List.length_nil] at h3
  omega

theorem B_le (C : PC n) (hC : C.Ok) : C.B ≤ n :=
  cmax_le (cs_ne C hC) (cs_le C.E.ctx C.st.lab C.ws C.c1 C.c2)

section Blocks
variable [WellFormedLayout refine1Prog]

/-- The goal at index 360. -/
def Q (C : PC n) (st' : MachineState) : Prop :=
  st'.pc = refine1Prog.toExecutable.addrOf 360 ∧ NtCellOut C.E C.ws C.st2 C.c2 st'.data

end Blocks

end Track4.Fn.Refine1.Place
