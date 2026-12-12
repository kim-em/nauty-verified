import Track4.Fn.Refine1.Common
import Track4.Fn.Refine1.TrivialPure

/-!
# `refine1`'s trivial-splitter pass

From `L408df7` (index 389, `TrivEntry`) to `L408d99` (index 366, `AfterPass`): the pass of
`refine1` for a singleton splitter cell `{lab[split1]}`, HexGraphIso's `refineTrivial`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt trivialSplit mash)

namespace Track4.Fn.Refine1.Triv

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

variable {n : Nat}

set_option maxRecDepth 100000

/-! ## Memory -/

/-- `BodyS` with `lab`, `ptn` and `*numcells` as cell values. -/
def BodyV (E : Env n) (lab ptn : Nat → Int) (nc : Int) (w : BitVec 64) (S : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl lab n ⋆
    (CellsAt 4 E.pp ptn n ⋆ (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ S))))

theorem bodyS_eq (E : Env n) (st : RefineSt n) (w : BitVec 64) (S : Mem 64 → Prop) :
    BodyS E st w S = BodyV E (arrInt st.lab) (arrInt st.ptn) st.numcells w S := rfl

theorem sep_eq_mp {P Q : Mem 64 → Prop} {m : Mem 64} (e : P = Q) (h : m =⋆ P) : m =⋆ Q := e ▸ h

section MemL
variable {E : Env n} {b : FrameF → Int} {lab ptn : Nat → Int} {nc : Int} {w : BitVec 64}
    {S : Mem 64 → Prop} {m : Mem 64}

abbrev MemV (E : Env n) (b : FrameF → Int) (lab ptn : Nat → Int) (nc : Int) (w : BitVec 64)
    (S : Mem 64 → Prop) : Mem 64 → Prop :=
  (frameR E.a).At b ⋆ (Above E ⋆ BodyV E lab ptn nc w S)

theorem lab_load (h : m =⋆ MemV E b lab ptn nc w S) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (lab i)).At (cellAddr 4 E.pl i)) ⋆ F := by
  unfold MemV BodyV at h
  exact CellsAt.load (R := (frameR E.a).At b ⋆ (Above E ⋆ (CellsAt 8 E.g (words E.gw) n ⋆
    (CellsAt 4 E.pp ptn n ⋆ (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ S)))))) (by ecancel) hi

theorem ptn_load (h : m =⋆ MemV E b lab ptn nc w S) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (ptn i)).At (cellAddr 4 E.pp i)) ⋆ F := by
  unfold MemV BodyV at h
  exact CellsAt.load (R := (frameR E.a).At b ⋆ (Above E ⋆ (CellsAt 8 E.g (words E.gw) n ⋆
    (CellsAt 4 E.pl lab n ⋆ (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ S)))))) (by ecancel) hi

theorem g_load (h : m =⋆ MemV E b lab ptn nc w S) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words E.gw i)).At (cellAddr 8 E.g i)) ⋆ F := by
  unfold MemV BodyV at h
  exact CellsAt.load (R := (frameR E.a).At b ⋆ (Above E ⋆ (CellsAt 4 E.pl lab n ⋆
    (CellsAt 4 E.pp ptn n ⋆ (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ S)))))) (by ecancel) hi

theorem nc_load (h : m =⋆ MemV E b lab ptn nc w S) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 nc).At E.pnc) ⋆ F := by
  unfold MemV BodyV cell at h
  exact ⟨_, by ecancel⟩

theorem act_load (h : m =⋆ MemV E b lab ptn nc w S) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 w.toInt).At E.pact) ⋆ F := by
  unfold MemV BodyV cell at h
  exact ⟨_, by ecancel⟩

theorem pact_load (h : m =⋆ MemV E b lab ptn nc w S) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr E.pact)).At (E.r + 8)) ⋆ F := by
  unfold MemV Above StackArgs cell at h
  exact ⟨_, by ecancel⟩

theorem n_load (h : m =⋆ MemV E b lab ptn nc w S) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 (n : Int) ∧
      (m =⋆ Eq (bs.At (E.r + 32)) ⋆ F) := by
  unfold MemV Above StackArgs at h
  exact StackInt.load (F := (frameR E.a).At b ⋆ (RetCell E.ra E.r ⋆
    (cell 8 (E.r + 8) (ptr E.pact) ⋆ cell 8 (E.r + 16) (ptr E.pcode) ⋆ StackInt (E.r + 24) ((1 : Nat) : Int)) ⋆
    BodyV E lab ptn nc w S)) (by ecancel)

theorem lab_store (h : m =⋆ MemV E b lab ptn nc w S) {i : Nat} (hi : i < n) (v : Int) :
    m.storeInt (cellAddr 4 E.pl i) 4 v =⋆ MemV E b (upd lab i v) ptn nc w S := by
  unfold MemV BodyV at h ⊢
  have h' := CellsAt.store (R := (frameR E.a).At b ⋆ (Above E ⋆ (CellsAt 8 E.g (words E.gw) n ⋆
    (CellsAt 4 E.pp ptn n ⋆ (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ S)))))) (by ecancel) hi v
  exact sep_eq_mp (by ecancel) h'

theorem ptn_store (h : m =⋆ MemV E b lab ptn nc w S) {i : Nat} (hi : i < n) (v : Int) :
    m.storeInt (cellAddr 4 E.pp i) 4 v =⋆ MemV E b lab (upd ptn i v) nc w S := by
  unfold MemV BodyV at h ⊢
  have h' := CellsAt.store (R := (frameR E.a).At b ⋆ (Above E ⋆ (CellsAt 8 E.g (words E.gw) n ⋆
    (CellsAt 4 E.pl lab n ⋆ (cell 4 E.pnc nc ⋆ (cell 8 E.pact w.toInt ⋆ S)))))) (by ecancel) hi v
  exact sep_eq_mp (by ecancel) h'

theorem nc_store (h : m =⋆ MemV E b lab ptn nc w S) (v : Int) :
    m.storeInt E.pnc 4 v =⋆ MemV E b lab ptn v w S := by
  unfold MemV BodyV cell at h ⊢
  have h' := Mem.storeInt_sep E.pnc 4 _ ((frameR E.a).At b ⋆ (Above E ⋆
    (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl lab n ⋆ (CellsAt 4 E.pp ptn n ⋆
      (Eq ((Int.toBytes 8 w.toInt).At E.pact) ⋆ S)))))) m ⟨by ecancel, Int.toBytes_length _ _⟩ v
  exact sep_eq_mp (by ecancel) h'

theorem act_store (h : m =⋆ MemV E b lab ptn nc w S) (x : BitVec 64) :
    m.storeInt E.pact 8 x.toInt =⋆ MemV E b lab ptn nc x S := by
  unfold MemV BodyV cell at h ⊢
  have h' := Mem.storeInt_sep E.pact 8 _ ((frameR E.a).At b ⋆ (Above E ⋆
    (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl lab n ⋆ (CellsAt 4 E.pp ptn n ⋆
      (Eq ((Int.toBytes 4 nc).At E.pnc) ⋆ S)))))) m ⟨by ecancel, Int.toBytes_length _ _⟩ x.toInt
  exact sep_eq_mp (by ecancel) h'

theorem slot_load (h : m =⋆ MemV E b lab ptn nc w S) (f : FrameF) :
    ∃ F, m =⋆ Eq ((Int.toBytes f.width (b f)).At (E.a + BitVec.ofNat 64 f.off)) ⋆ F :=
  ⟨_, frame_load h f⟩

theorem slot_store (h : m =⋆ MemV E b lab ptn nc w S) (f : FrameF) (v : Int) :
    m.storeInt (E.a + BitVec.ofNat 64 f.off) f.width v =⋆ MemV E (setF b f v) lab ptn nc w S :=
  frame_store h f v

end MemL

theorem At.congr {E : Env n} {st : RefineSt n} {w : BitVec 64} {b : FrameF → Int}
    {s s' : MachineData} (h : At E st w b s) (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.df = s.df)
    (h3 : s'.rom = s.rom) (h4 : s'.dmem = s.dmem) : At E st w b s' :=
  ⟨⟨h1 ▸ h.base.rsp, h2 ▸ h.base.df, by
    have := h.base.rom; unfold RomInv at this ⊢; rw [h3, h4]; exact this⟩,
    h.slots, h.scal, h.act, by unfold MemAt; rw [h4]; exact h.mem⟩

theorem slots_setF {E : Env n} {b : FrameF → Int} (h : Slots E b) {f : FrameF}
    (hf : f = .c8 ∨ f = .code ∨ f = .hint) (v : Int) : Slots E (setF b f v) := by
  rcases hf with rfl | rfl | rfl <;>
  exact ⟨by rw [setF_ne _ _ (by decide)]; exact h.g, by rw [setF_ne _ _ (by decide)]; exact h.lab,
    by rw [setF_ne _ _ (by decide)]; exact h.ptn, by rw [setF_ne _ _ (by decide)]; exact h.nc,
    by rw [setF_ne _ _ (by decide)]; exact h.cnt, by rw [setF_ne _ _ (by decide)]; exact h.lab8,
    by rw [setF_ne _ _ (by decide)]; exact h.rbx, by rw [setF_ne _ _ (by decide)]; exact h.rbp,
    by rw [setF_ne _ _ (by decide)]; exact h.r12, by rw [setF_ne _ _ (by decide)]; exact h.r13,
    by rw [setF_ne _ _ (by decide)]; exact h.r14, by rw [setF_ne _ _ (by decide)]; exact h.r15⟩

theorem scal_c8 {b : FrameF → Int} {st : RefineSt n} (h : Scal b st) (v : Int) :
    Scal (setF b .c8 v) st :=
  ⟨by rw [setF_ne _ _ (by decide)]; exact h.code, by rw [setF_ne _ _ (by decide)]; exact h.hint,
    by rw [setF_ne _ _ (by decide)]; exact h.maxpos⟩

theorem arrInt_set' {o : Array Nat} {i : Nat} (hi : i < o.size) (v : Nat) :
    arrInt (o.set! i v) = upd (arrInt o) i v := by
  funext j
  unfold arrInt upd
  by_cases h : j = i
  · subst h; simp [hi]
  · simp only [h, ite_false]; rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]

theorem toInt_ofInt32' {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

theorem ofNat32_sub1 (c : Nat) : BitVec.ofNat 32 c - 1#32 = BitVec.ofInt 32 ((c : Int) - 1) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast,
    BitVec.sub_eq_add_neg]; rfl

theorem bitA {j : Nat} (hj : j < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4250528) = cellAddr 8 bitTbl j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4250528 = 4250528 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4250528 : Int) = 4250528#64 from rfl]
  bv_omega

/-- Row `v` of the graph as the word `gw v`. -/
theorem row_bit {E : Env n} (hE : E.Ok) {v j : Nat} (hv : v < n) (hj : j < 64) :
    (E.gw v).getMsbD j = E.ctx.g[v]!.mem j := by
  have := (hE.rows v hv).2 j (by omega)
  simp only [NautyVerified.Spec.SetwordsMem, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.one_mul,
    Nat.add_zero] at this
  exact this

theorem scal_hint {b : FrameF → Int} {st : RefineSt n} (h : Scal b st) (v : Int) (hint : Nat)
    (hv : BitVec.ofInt 32 v = BitVec.ofNat 32 hint) :
    Scal (setF b .hint v) { st with hint := hint } :=
  ⟨by rw [setF_ne _ _ (by decide)]; exact h.code, by rw [setF_self]; exact hv,
    by rw [setF_ne _ _ (by decide)]; exact h.maxpos⟩

theorem setRep1_insert {w : BitVec 64} {s : VSet n} (h : SetRep (fun _ => w) 1 s) {v : Nat}
    (hv : v < n) (hn : n ≤ 64) : SetRep (fun _ => w ||| bitAt v) 1 (s.insert v) := by
  have := NautyVerified.Spec.setRep_insert h hv
  refine ⟨this.1, fun u hu => ?_⟩
  rw [← this.2 u hu]
  simp only [NautyVerified.Spec.SetwordsMem, Nat.div_eq_of_lt (show u < 64 by omega),
    Nat.mod_eq_of_lt (show v < 64 by omega), Nat.div_eq_of_lt (show v < 64 by omega), ite_true]

theorem setRep1_mem {w : BitVec 64} {s : VSet n} (h : SetRep (fun _ => w) 1 s) {v : Nat}
    (hv : v < 64) : w.getMsbD v = s.mem v := by
  have := h.2 v (by omega)
  simpa [NautyVerified.Spec.SetwordsMem, Nat.mod_eq_of_lt hv] using this

theorem ofNat32_sub' {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem mash_bv {L c : Nat} (hL : L < 2 ^ 31) (hc : c < 2 ^ 31) :
    (BitVec.ofNat 64 c + (BitVec.ofNat 64 L ^^^ 27421#64)).setWidth 32 &&& 32767#32 =
      BitVec.ofNat 32 (mash L c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_xor,
    BitVec.toNat_ofNat, mash]
  rw [Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
  rw [show (32767 % 2 ^ 32 : Nat) = 2 ^ 15 - 1 from rfl, show (27421 % 2 ^ 64 : Nat) = 27421 from rfl,
    show (0o77777 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem lea1 (x : UInt64) {en : Nat} (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 en)
    (hen : en + 1 < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (en + 1) := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl,
    BitVec.add_zero, BitVec.ofInt_toInt, ofNat_toNat_u64]
  have := congrArg BitVec.toNat h
  simp at this
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

theorem stI_congr {m : Mem 64} {a a' : BitVec 64} {k : Nat} {v v' : Int} (h1 : a = a')
    (h2 : v = v') : Mem.storeInt m a k v = Mem.storeInt m a' k v' := by subst h1 h2; rfl

theorem setw32 (x : Nat) : (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem setw64 {x : Nat} (h : x < 2 ^ 32) : (BitVec.ofNat 32 x).setWidth 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-! ## Registers kept through the pass -/

/-- The registers the pass keeps: `rbx = lab`, `r9 = ptn`, `r14d = n`, `rbp = gptr` (the
splitter's row `v0`), `r15d = level`. -/
structure Fix (E : Env n) (v0 : Nat) (s : MachineData) : Prop where
  rbx : s.regs.rbx.toBitVec = E.pl
  r9 : s.regs.r9.toBitVec = E.pp
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  rbp : s.regs.rbp.toBitVec = cellAddr 8 E.g v0
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 E.level

section B0
variable [WellFormedLayout refine1Prog]

/-- A label takes no space: its address is the next directive's. -/
theorem label_addr (k : Nat) (l : String) (h : refine1Prog[k]? = some (.label l)) :
    refine1Prog.toExecutable.addrOf k = refine1Prog.toExecutable.addrOf (k + 1) := by
  have hc : refine1Prog.toExecutable.program[k]? = some ⟨.label l, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, h, Option.map_some]
    congr
    simp only [Kraken.Layout.size, h]
  rw [Kraken.Executable.addrOf_succ _ hc]
  simp

set_option maxHeartbeats 4000000 in
theorem b0 {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (st : RefineSt n) (w : BitVec 64)
    (b : FrameF → Int) (split1 : Nat) (s : MachineData) (hA : At E st w b s) (hL : LevelR15 E s)
    (hs1 : split1 < n) (hlab : st.lab[split1]! < n)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (4 * split1))
    (hk : ∀ s', At E st w b s' → Fix E st.lab[split1]! s' →
      s'.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 0 →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 402⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 389⟩ := by
  rw [label_addr 389 "L408df7" rfl]
  have hm : s.dmem =⋆ MemV E b (arrInt st.lab) (arrInt st.ptn) st.numcells w (Scratch E) :=
    hA.mem
  have hrsp := hA.base.rsp
  obtain ⟨F1, h1⟩ := slot_load hm .lab
  obtain ⟨F2, h2⟩ := slot_load hm .g
  obtain ⟨F3, h3⟩ := slot_load hm .ptn
  obtain ⟨bs, F4, hbl, hbv, h4⟩ := n_load hm
  have hv0 := hlab
  obtain ⟨F5, h5⟩ := lab_load hm hs1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    kaddr; rw [hrsp]; simp only [show BitVec.ofInt 64 (Int64.toInt 248) = 248#64 from rfl]; bv_omega
  case h_len => exact hbl
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h5 ?_
    kaddr
    simp only [show FrameF.lab.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hA.slots.lab, hr8,
      cellAddr, show BitVec.ofInt 64 ((1:Nat):Int) = 1#64 from rfl, BitVec.mul_one]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  rename_i vx vy vt vaf
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self, hbv, BitVec.ofInt_natCast,
      ofNat_toNat_shr0', ofNat_toNat_bv]
    rw [Nat.shiftRight_zero, BitVec.ofNat_toNat, setWidth_setWidth32]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    have := hE.n0; have := hE.n64
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hms : (BitVec.ofNat 32 n).msb = false := msb_ofNat32 (by have := hE.n64; omega)
  simp only [hz, hms]
  sym => kstep 1; tactic =>
  simp only [ite_False']
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    kaddr; rw [hrsp]; simp only [show BitVec.ofInt 64 (Int64.toInt 248) = 248#64 from rfl]; bv_omega
  case h_len => exact hbl
  kstep 0
  kstep 1
  tactic =>
  have hv0' : st.lab[split1]! < 2 ^ 31 := by have := hE.n64; omega
  refine hk _ (At.congr hA rfl rfl rfl rfl) ⟨?_, ?_, ?_, ?_, hL⟩ ?_
  · simp (config := { zetaDelta := true }) only [show FrameF.lab.width = 8 from rfl,
      ofInt_ofBytes_toBytes 64 8 rfl, hA.slots.lab]
  · simp (config := { zetaDelta := true }) only [show FrameF.ptn.width = 8 from rfl,
      ofInt_ofBytes_toBytes 64 8 rfl, hA.slots.ptn]
  · simp (config := { zetaDelta := true }) only [hbv, setWidth_setWidth32, BitVec.ofInt_natCast]
  · simp (config := { zetaDelta := true }) only [show FrameF.g.width = 8 from rfl,
      ofInt_ofBytes_toBytes 64 8 rfl, hA.slots.g, ofInt_ofBytes_toBytes 32 4 rfl, arrInt,
      BitVec.ofInt_natCast, signExtend_ofNat32' hv0', address_size, ofNat_toNat_bv]
    rw [idx_addrK 8 _ (by omega), ofInt_disp_zero, BitVec.add_zero]; rfl
  · simp (config := { zetaDelta := true })

end B0

section B1
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
/-- `L408e30`, the head of the cell loop at `c`: `ptn[c] ≤ level` is a singleton cell (to
`L408f40` with `edi = c`); otherwise into the scan for the cell's end at `L408e50`. -/
theorem chead {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 c : Nat) (stc : RefineSt n)
    (w : BitVec 64) (b : FrameF → Int) (s : MachineData) (hA : At E stc w b s) (hF : Fix E v0 s)
    (hr10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c) (hc : c < n)
    (hpS : ∀ i < n, stc.ptn[i]! < 2147483648)
    (hk1 : stc.ptn[c]! ≤ E.level → ∀ s', At E stc w b s' → Fix E v0 s' →
      s'.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 479⟩)
    (hk2 : E.level < stc.ptn[c]! → ∀ s', At E stc w b s' → Fix E v0 s' →
      s'.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.r13.toBitVec = BitVec.ofNat 64 c →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (c + 1) →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 410⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 402⟩ := by
  rw [label_addr 402 "L408e30" rfl]
  have hm : s.dmem =⋆ MemV E b (arrInt stc.lab) (arrInt stc.ptn) stc.numcells w (Scratch E) :=
    hA.mem
  have hn := hE.n64
  obtain ⟨F1, h1⟩ := ptn_load hm hc
  sym =>
  kstep 4
  tactic =>
  rename_i vc
  have hvc : vc.setWidth 32 = BitVec.ofNat 32 (c + 1) := by
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_bv, BitVec.ofInt_toInt,
      ofInt_zero64, BitVec.add_zero, ofNat_toNat_shr0, ofNat_toNat_u64, setWidth_setWidth32]
    simp only [BitVec.setWidth_eq, setWidth_setWidth32,
      show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    bv_omega
  clear_value vc
  simp only [hvc, ofNat32_toNat, hr10, setWidth_setWidth32,
    signExtend_ofNat32' (show c < 2 ^ 31 by omega),
    signExtend_ofNat32' (show c + 1 < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    rw [hF.r9, cellAddr, Nat.mul_comm, BitVec.ofNat_mul]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast, ofNat32_toNat,
    hF.r15] at hst
  have hp31 := hpS c hc
  have hcnd : (st.sf != st.of || st.zf) = decide (stc.ptn[c]! ≤ E.level) := by
    rw [← hst]; dsimp only
    rw [cond_le32, toInt_ofNat32 hp31, toInt_ofNat32 hE.levlt]
    simp
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hle : stc.ptn[c]! ≤ E.level
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hk1 hle _ (At.congr hA rfl rfl rfl rfl) ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ hr10 ?_
    simp only [setWidth_setWidth32]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    exact hk2 (by omega) _ (At.congr hA rfl rfl rfl rfl) ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩
      hr10 rfl rfl

set_option maxHeartbeats 4000000 in
/-- `L408e50`: the scan for the cell's end `en` from `j`, to `0x408e78`'s compares (index 415)
with `edi = en`. -/
theorem scan {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 c en : Nat) (stc : RefineSt n)
    (w : BitVec 64) (b : FrameF → Int) (hen : en < n)
    (hstop : stc.ptn[en]! ≤ E.level) (hgo : ∀ i, c ≤ i → i < en → E.level < stc.ptn[i]!)
    (hpS : ∀ i < n, stc.ptn[i]! < 2147483648)
    (hk : ∀ s', At E stc w b s' → Fix E v0 s' →
      s'.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.r13.toBitVec = BitVec.ofNat 64 c →
      s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 415⟩) :
    ∀ d j (s : MachineData), en - j = d → c < j → j ≤ en → At E stc w b s → Fix E v0 s →
      s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s.regs.r13.toBitVec = BitVec.ofNat 64 c →
      s.regs.rax.toBitVec = BitVec.ofNat 64 j →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 410⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro j s hd hcj hje hA hF hr10 hr13 hrax
  rw [label_addr 410 "L408e50" rfl]
  have hm : s.dmem =⋆ MemV E b (arrInt stc.lab) (arrInt stc.ptn) stc.numcells w (Scratch E) :=
    hA.mem
  have hn := hE.n64
  obtain ⟨F1, h1⟩ := ptn_load hm (i := j) (by omega)
  sym =>
  kstep 2
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 64 (j + 1) := by
    simp (config := { zetaDelta := true }) only [hrax, ofNat_toNat_shr0', ofNat_toNat_bv]
    rw [one_add_ofNat64]
  clear_value va; subst hva
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    rw [hF.r9, cellAddr]
    simp only [show BitVec.ofInt 64 (Int64.toInt (-4)) = -4#64 from rfl,
      toInt_ofNat64 (show j + 1 < 2 ^ 63 by omega), show BitVec.ofInt 64 ((4:Nat):Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast, ofNat32_toNat,
    hF.r15] at hst
  have hp31 := hpS j (by omega)
  have hcnd : (!st.zf && st.sf == st.of) = decide (E.level < stc.ptn[j]!) := by
    rw [← hst]; dsimp only
    rw [cond_g32, toInt_ofNat32 hp31, toInt_ofNat32 hE.levlt]
    simp
  sym => kstep 1; tactic =>
  simp only [hcnd]
  have hrdi : (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat)).setWidth 32 =
      BitVec.ofNat 32 j := by
    rw [setWidth_setWidth32, ofNat32_toNat, hrax, setw32]
  by_cases hlt : E.level < stc.ptn[j]!
  · simp only [hlt, decide_true, ↓reduceIte]
    have hjn : j ≠ en := fun e => by subst e; omega
    sym => kstep 0; tactic =>
    exact ih (en - (j + 1)) (by omega) (j + 1) _ rfl (by omega) (by omega)
      (At.congr hA rfl rfl rfl rfl) ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ hr10 hr13 rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hje' : j = en := by
      rcases Nat.lt_or_ge j en with h | h
      · exact absurd (hgo j (by omega) h) hlt
      · omega
    subst hje'
    sym => kstep 0; tactic =>
    exact hk _ (At.congr hA rfl rfl rfl rfl) ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ hr10 hr13
      hrdi

set_option maxHeartbeats 4000000 in
/-- Index 415, the cell `[c, en]` with `c < en`: `cell2 = en` in the slot `c8`, the row word
in `r12`, `c1 = c` (`edx`, `r11`), `c2 = en` (`eax`), into the two-pointer loop. -/
theorem setup {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 c en : Nat) (stc : RefineSt n)
    (w : BitVec 64) (b : FrameF → Int) (s : MachineData) (hA : At E stc w b s) (hF : Fix E v0 s)
    (hr10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 c)
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en)
    (hce : c < en) (hen : en < n) (hv0 : v0 < n)
    (hk : ∀ (x : Int) (s' : MachineData), BitVec.ofInt 32 x = BitVec.ofNat 32 en →
      At E stc w (setF b .c8 x) s' → Fix E v0 s' →
      s'.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.r13.toBitVec = BitVec.ofNat 64 c →
      s'.regs.r12.toBitVec = E.gw v0 →
      s'.regs.r11.toBitVec = BitVec.ofNat 64 c →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 en →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 424⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 415⟩ := by
  have hm : s.dmem =⋆ MemV E b (arrInt stc.lab) (arrInt stc.ptn) stc.numcells w (Scratch E) :=
    hA.mem
  have hn := hE.n64
  have hrsp := hA.base.rsp
  sym => kstep 1; tactic =>
  rename_i st
  have hz : st.zf = false := by
    simp (config := { zetaDelta := true }) only [ofNat32_toNat, ofNat_toNat_shr0,
      BitVec.setWidth_eq, hrdi, hr10]
    rw [cond_z32]; simp only [decide_eq_false_iff_not]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hl : (st.sf != st.of) = false := by
    simp (config := { zetaDelta := true }) only [ofNat32_toNat, ofNat_toNat_shr0,
      BitVec.setWidth_eq, hrdi, hr10]
    rw [cond_l32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp; omega
  clear_value st
  sym => kstep 1; tactic =>
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 1; tactic =>
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F1, h1⟩ := slot_load hm .c8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (E.a + BitVec.ofNat 64 FrameF.c8.off) FrameF.c8.width
      (en : Int) := by
    rw [← hdm]
    refine stI_congr ?_ ?_
    · kaddr; rw [hrsp]; rfl
    · rw [ofNat32_toNat, hrdi, toInt_ofNat32 (by omega)]
  subst hdm'
  have hm2 := slot_store hm .c8 (en : Int)
  have hab2 := Absent.store hA.base.rom.2 h1 (Int.toBytes_length _ _) (en : Int)
  generalize Mem.storeInt _ _ _ _ = dm at hm2 hab2 ⊢
  obtain ⟨F2, h2⟩ := g_load hm2 hv0
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr; rw [hF.rbp]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 4
  tactic =>
  have hv31 : c < 2 ^ 31 := by omega
  refine hk (en : Int) _ (BitVec.ofInt_natCast _ _)
    ⟨⟨hA.base.rsp, hA.base.df, ⟨hA.base.rom.1, hab2⟩⟩, slots_setF hA.slots (.inl rfl) _,
      scal_c8 hA.scal _, hA.act, hm2⟩
    ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ hr10 hr13 ?_ ?_ ?_ ?_
  · simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, words,
      BitVec.ofInt_toInt]
  · simp (config := { zetaDelta := true }) only [ofNat32_toNat, hr10, signExtend_ofNat32' hv31]
  · simp (config := { zetaDelta := true }) only [ofNat32_toNat, hr10, setWidth_setWidth32]
  · simp (config := { zetaDelta := true }) only [ofNat32_toNat, hrdi, setWidth_setWidth32]

end B1

/-! ## The two-pointer loop -/

/-- The registers of the two-pointer loop besides `Fix`: `r10d = c`, `r13 = c`, the splitter's
row word in `r12`, and the slot `c8` holding the cell's end `en`. -/
structure SwRegs (E : Env n) (v0 c en : Nat) (b : FrameF → Int) (s : MachineData) : Prop where
  fix : Fix E v0 s
  r10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c
  r13 : s.regs.r13.toBitVec = BitVec.ofNat 64 c
  r12 : s.regs.r12.toBitVec = E.gw v0
  c8 : BitVec.ofInt 32 (b .c8) = BitVec.ofNat 32 en

section Sw
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
/-- `L408ea8`: `lab[c1]` not adjacent: swap `lab[c1]` and `lab[c2]`, `c2 - 1`, and the loop test. -/
theorem swnon {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 c en : Nat) (stc : RefineSt n)
    (w : BitVec 64) (b : FrameF → Int) (lab : Array Nat) (c1 c2 : Nat) (s : MachineData)
    (hA : At E { stc with lab := lab } w b s) (hR : SwRegs E v0 c en b s)
    (hsz : lab.size = n) (hsm : ∀ j < n, lab[j]! < n) (hc12 : c1 ≤ c2) (hc2 : c2 < n)
    (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 c1)
    (hrsi : s.regs.rsi.toBitVec = cellAddr 4 E.pl c1)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 lab[c1]!)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c2)
    (hk1 : c1 + 1 ≤ c2 → ∀ s', At E { stc with lab := swapLab lab c1 c2 } w b s' →
      SwRegs E v0 c en b s' → s'.regs.r11.toBitVec = BitVec.ofNat 64 c1 →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1 →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (c2 - 1) →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 424⟩)
    (hk2 : c2 = c1 → ∀ s', At E { stc with lab := swapLab lab c1 c2 } w b s' →
      SwRegs E v0 c en b s' →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1 →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 ((c2 : Int) - 1) →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 446⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 437⟩ := by
  rw [label_addr 437 "L408ea8" rfl]
  have hm : s.dmem =⋆ MemV E b (arrInt lab) (arrInt stc.ptn) stc.numcells w (Scratch E) :=
    hA.mem
  have hn := hE.n64
  have hF := hR.fix
  obtain ⟨F1, h1⟩ := lab_load hm hc2
  obtain ⟨F2, h2⟩ := lab_load hm (show c1 < n by omega)
  sym =>
  kstep 4
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    rw [hF.rbx, ofNat32_toNat, hrax, signExtend_ofNat32' (by omega), cellAddr, Nat.mul_comm,
      BitVec.ofNat_mul]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr
    rw [hrsi]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vax vst0
  have hvax : vax = BitVec.ofInt 32 ((c2 : Int) - 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax]
    exact ofNat32_sub1 c2
  clear_value vax vst0; subst hvax
  have hl2 : lab[c2]! < 2 ^ 31 := by have := hsm c2 hc2; omega
  have hl1 : lab[c1]! < 2 ^ 31 := by have := hsm c1 (by omega); omega
  generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 4 E.pl c1) 4 (lab[c2]! : Int) := by
    rw [← hdm]
    refine stI_congr ?_ ?_
    · kaddr; rw [hrsi]
    · simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt,
        BitVec.ofInt_natCast, ofNat_toNat_bv, BitVec.ofNat_toNat, setWidth_setWidth32,
        toInt_ofNat32 hl2]
  subst hdm'
  have hm2 := lab_store hm (show c1 < n by omega) (lab[c2]! : Int)
  have hab2 := Absent.store hA.base.rom.2 h2 (Int.toBytes_length _ _) (lab[c2]! : Int)
  generalize Mem.storeInt _ _ _ _ = dm at hm2 hab2 ⊢
  obtain ⟨F3, h3⟩ := lab_load hm2 hc2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    kaddr
    rw [hF.rbx, ofNat32_toNat, hrax, signExtend_ofNat32' (by omega), cellAddr, Nat.mul_comm,
      BitVec.ofNat_mul]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt dm _ 4 _ = dm2
  have hdm' : dm2 = Mem.storeInt dm (cellAddr 4 E.pl c2) 4 (lab[c1]! : Int) := by
    rw [← hdm]
    refine stI_congr ?_ ?_
    · kaddr
      rw [hF.rbx, ofNat32_toNat, hrax, signExtend_ofNat32' (by omega), cellAddr, Nat.mul_comm,
        BitVec.ofNat_mul]; rfl
    · simp (config := { zetaDelta := true }) only [ofNat32_toNat, hrcx, setw32, toInt_ofNat32 hl1]
  subst hdm'
  have hm3 := lab_store hm2 hc2 (lab[c1]! : Int)
  have hab3 := Absent.store hab2 h3 (Int.toBytes_length _ _) (lab[c1]! : Int)
  rw [← arrInt_set' (by omega), ← arrInt_set' (by simp; omega)] at hm3
  generalize Mem.storeInt _ _ _ _ = dm at hm3 hab3 ⊢
  sym => kstep 1; tactic =>
  rename_i vcmp vs
  have hcnd : (vs.sf == vs.of) = decide (c1 + 1 ≤ c2) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      setWidth_setWidth32, hrdx]
    rw [cond_ge32, toInt_ofInt32' (x := (c2 : Int) - 1) (by omega) (by omega),
      toInt_ofNat32 (x := c1) (by omega)]
    simp only [decide_eq_decide, Int.ofNat_eq_coe]; omega
  clear_value vcmp vs
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hge : c1 + 1 ≤ c2
  · simp only [hge, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hk1 hge _ ⟨⟨hA.base.rsp, hA.base.df, ⟨hA.base.rom.1, hab3⟩⟩, hA.slots,
      ⟨hA.scal.code, hA.scal.hint, hA.scal.maxpos⟩, hA.act, hm3⟩
      ⟨⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩, hR.r10, hR.r13, hR.r12, hR.c8⟩ hr11 hrdx ?_
    show (BitVec.setWidth 64 (BitVec.ofInt 32 ((c2 : Int) - 1))).setWidth 32 = _
    rw [setWidth_setWidth32, show ((c2 : Int) - 1) = ((c2 - 1 : Nat) : Int) by omega,
      BitVec.ofInt_natCast]
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hk2 (by omega) _ ⟨⟨hA.base.rsp, hA.base.df, ⟨hA.base.rom.1, hab3⟩⟩, hA.slots,
      ⟨hA.scal.code, hA.scal.hint, hA.scal.maxpos⟩, hA.act, hm3⟩
      ⟨⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩, hR.r10, hR.r13, hR.r12, hR.c8⟩ hrdx ?_
    show (BitVec.setWidth 64 (BitVec.ofInt 32 ((c2 : Int) - 1))).setWidth 32 = _
    rw [setWidth_setWidth32]

end Sw

section SwRom
variable [WellFormedLayout refine1Prog]
use_load_rom

set_option maxHeartbeats 4000000 in
/-- `and bit(,%r8,8), %rdi; je`: is `lab[c1]` in the splitter's row? Adjacent: `c1 + 1` and
the loop test; otherwise `swnon`. -/
theorem swrom {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 c en : Nat) (stc : RefineSt n)
    (w : BitVec 64) (b : FrameF → Int) (lab : Array Nat) (c1 c2 : Nat) (s : MachineData)
    (hv0 : v0 < n) (hI : SwI E.ctx.g[v0]! stc.lab c en lab c1 c2)
    (hA : At E { stc with lab := lab } w b s) (hR : SwRegs E v0 c en b s)
    (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 c1)
    (hrsi : s.regs.rsi.toBitVec = cellAddr 4 E.pl c1)
    (hrdi : s.regs.rdi.toBitVec = E.gw v0)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 lab[c1]!)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c2)
    (hkL : ∀ (lab' : Array Nat) (c1' c2' : Nat) (s' : MachineData), c2' + 1 - c1' < c2 + 1 - c1 →
      SwI E.ctx.g[v0]! stc.lab c en lab' c1' c2' → At E { stc with lab := lab' } w b s' →
      SwRegs E v0 c en b s' → s'.regs.r11.toBitVec = BitVec.ofNat 64 c1' →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1' →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c2' →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 424⟩)
    (hkX : ∀ (lab' : Array Nat) (c1' : Nat) (c2' : Int) (s' : MachineData),
      SwO E.ctx.g[v0]! stc.lab c en lab' c1' c2' → At E { stc with lab := lab' } w b s' →
      SwRegs E v0 c en b s' → s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1' →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 c2' →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 446⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 428⟩ := by
  have hn := hE.n64
  have hc1 : c1 < n := by have := hI.c12; have := hI.hi; have := hI.enn; omega
  have hj : lab[c1]! < 64 := by have := hI.small c1 hc1; omega
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hr8, BitVec.setWidth_eq]
    rw [bitA hj]
    exact loadInt_none (by decide) (hA.base.rom.2 (8 * lab[c1]!) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hr8, BitVec.setWidth_eq]
    rw [bitA hj, hA.base.rom.1]
    exact hE.rom _ hj
  kstep 0
  tactic =>
  rename_i va _
  have hva : va = E.gw v0 &&& bitAt lab[c1]! := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrdi, BitVec.setWidth_eq, bitsU,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  clear_value va; subst hva
  simp only [Iso.and_bitAt hj, row_bit hE hv0 hj]
  have hc12 := hI.c12
  have hc2n : c2 < n := by have := hI.hi; have := hI.enn; omega
  sym => kstep 2; tactic =>
  cases hb : E.ctx.g[v0]!.mem lab[c1]!
  · simp only [Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hN := swI_non hI hb
    refine swnon E hE v0 c en stc w b lab c1 c2 _ (At.congr hA rfl rfl rfl rfl)
      ⟨⟨hR.fix.rbx, hR.fix.r9, hR.fix.r14, hR.fix.rbp, hR.fix.r15⟩, hR.r10, hR.r13, hR.r12, hR.c8⟩
      hI.size hI.small hc12 hc2n hr11 hrsi hr8 hrdx hrax
      (fun h s' hA' hR' h11 hdx hax => hkL _ _ _ s' (by omega) (hN.1 h) hA' hR' h11 hdx hax)
      (fun h s' hA' hR' hdx hax => hkX _ _ _ s' (hN.2 h) hA' hR' hdx hax)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hM := swI_mem hI hb
    sym => kstep 2; tactic =>
    rename_i vx vd vc vs
    have hvx : vx = BitVec.ofNat 32 (c1 + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx,
        ofNat32_add_one, one_add_ofNat32]
      rw [Nat.shiftRight_zero]
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat hrdx
      simp at this ⊢; omega
    clear_value vx vd; subst hvx
    have hcnd : (!vs.zf && vs.sf == vs.of) = decide (c2 < c1 + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        setWidth_setWidth32, hrax]
      rw [cond_g32, toInt_ofNat32 (x := c1 + 1) (by omega), toInt_ofNat32 (x := c2) (by omega)]
      simp only [decide_eq_decide, Int.ofNat_eq_coe]; omega
    clear_value vc vs
    sym => kstep 1; tactic =>
    simp only [hcnd]
    by_cases hgt : c2 < c1 + 1
    · simp only [hgt, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hkX _ _ _ _ (hM.2 hgt) (At.congr hA rfl rfl rfl rfl)
        ⟨⟨hR.fix.rbx, hR.fix.r9, hR.fix.r14, hR.fix.rbp, hR.fix.r15⟩, hR.r10, hR.r13, hR.r12,
          hR.c8⟩ ?_ hrax
      · simp only [setWidth_setWidth32]
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 2; tactic =>
      refine hkL _ _ _ _ (by omega) (hM.1 (by omega)) (At.congr hA rfl rfl rfl rfl)
        ⟨⟨hR.fix.rbx, hR.fix.r9, hR.fix.r14, hR.fix.rbp, hR.fix.r15⟩, hR.r10, hR.r13, hR.r12,
          hR.c8⟩ ?_ ?_ hrax
      · simp (config := { zetaDelta := true }) only [ofNat32_toNat, setWidth_setWidth32,
          ofNat_toNat_bv, BitVec.ofNat_toNat, signExtend_ofNat32' (show c1 + 1 < 2 ^ 31 by omega)]
      · simp only [setWidth_setWidth32]

end SwRom



section Sw2
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
/-- `L408e80`, the two-pointer loop from `(c1, c2)` to its end at `L408ebe`. -/
theorem swloop {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 c en : Nat)
    (stc : RefineSt n) (w : BitVec 64) (b : FrameF → Int) (hv0 : v0 < n)
    (hkX : ∀ (lab' : Array Nat) (c1' : Nat) (c2' : Int) (s' : MachineData),
      SwO E.ctx.g[v0]! stc.lab c en lab' c1' c2' → At E { stc with lab := lab' } w b s' →
      SwRegs E v0 c en b s' → s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1' →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 c2' →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 446⟩) :
    ∀ (d : Nat) (lab : Array Nat) (c1 c2 : Nat) (s : MachineData), c2 + 1 - c1 = d →
      SwI E.ctx.g[v0]! stc.lab c en lab c1 c2 → At E { stc with lab := lab } w b s →
      SwRegs E v0 c en b s → s.regs.r11.toBitVec = BitVec.ofNat 64 c1 →
      s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1 →
      s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c2 →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 424⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro lab c1 c2 s hd hI hA hR hr11 hrdx hrax
  rw [label_addr 424 "L408e80" rfl]
  have hm : s.dmem =⋆ MemV E b (arrInt lab) (arrInt stc.ptn) stc.numcells w (Scratch E) :=
    hA.mem
  have hn := hE.n64
  have hc1 : c1 < n := by have := hI.c12; have := hI.hi; have := hI.enn; omega
  have hl1 : lab[c1]! < 2 ^ 31 := by have := hI.small c1 hc1; omega
  obtain ⟨F1, h1⟩ := lab_load hm hc1
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    rw [hR.fix.rbx, hr11, cellAddr, Nat.mul_comm, BitVec.ofNat_mul]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine swrom E hE v0 c en stc w b lab c1 c2 _ hv0 hI (At.congr hA rfl rfl rfl rfl)
    ⟨⟨hR.fix.rbx, hR.fix.r9, hR.fix.r14, hR.fix.rbp, hR.fix.r15⟩, hR.r10, hR.r13, hR.r12, hR.c8⟩
    hr11 ?_ ?_ ?_ hrdx hrax
    (fun lab' c1' c2' s' hlt hI' hA' hR' h11 hdx hax =>
      ih _ (by omega) lab' c1' c2' s' rfl hI' hA' hR' h11 hdx hax) hkX
  · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_bv, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_disp_zero, BitVec.add_zero,
      hR.fix.rbx, hr11]
    rw [cellAddr, Nat.mul_comm, BitVec.ofNat_mul]; rfl
  · exact hR.r12
  · simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 32 4 rfl, arrInt,
      BitVec.ofInt_natCast, signExtend_ofNat32' hl1]

end Sw2

/-! ## The split's bookkeeping -/

/-- `ADDELEMENT(active, c1)` and `hint = c1` if `c1 = cell2`. -/
abbrev actHint (st : RefineSt n) (c1 en : Nat) : RefineSt n :=
  { st with active := st.active.insert c1, hint := if c1 = en then c1 else st.hint }

/-- The split's updates before `active` and `hint`. -/
abbrev splitSt (level : Nat) (st : RefineSt n) (c2 : Nat) : RefineSt n :=
  { st with
    ptn := st.ptn.set! c2 level, longcode := mash st.longcode c2, numcells := st.numcells + 1 }

theorem trivialSplit_go (level c en c1 c2 : Nat) (st : RefineSt n) (h1 : c ≤ c2) (h2 : c1 ≤ en) :
    trivialSplit level c en (c1 : Int) (c2 : Int) st =
      if st.active.mem c = true ∨ en - c1 ≤ c2 - c then actHint (splitSt level st c2) c1 en
      else actHint (splitSt level st c2) c c2 := by
  simp only [trivialSplit, Int.ofNat_eq_natCast, Int.toNat_natCast]
  rw [ite_eq_left ⟨by omega, by omega⟩]
  by_cases h : st.active.mem c = true ∨ en - c1 ≤ c2 - c
  · rw [ite_eq_left (by rcases h with h | h; exact .inl h; exact .inr (by omega)), ite_eq_left h]
    by_cases he : c1 = en
    · simp [he]
    · simp [he]
  · rw [ite_eq_right (by intro h'; rcases h' with h' | h'; exact h (.inl h'); exact h (.inr (by omega))),
      ite_eq_right h]
    by_cases he : c2 = c
    · simp [he]
    · simp [he, Ne.symm he]

theorem trivialSplit_skip (level c en : Nat) (c1 c2 : Int) (st : RefineSt n)
    (h : ¬ (c2 ≥ (c : Int) ∧ c1 ≤ (en : Int))) : trivialSplit level c en c1 c2 st = st := by
  simp only [trivialSplit, Int.ofNat_eq_natCast]; rw [ite_eq_right h]

section Bk
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
/-- Index 487 (after `ADDELEMENT(active, c1)`): store `active`, `hint = c1` if `c1 = cell2`, to
`L408f40`. -/
theorem bkD {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 en c1 : Nat) (st : RefineSt n)
    (w : BitVec 64) (b : FrameF → Int) (s : MachineData) (hA : At E st w b s) (hF : Fix E v0 s)
    (hc1 : c1 < n) (hen : en < n)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1)
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en)
    (hrcx : s.regs.rcx.toBitVec = w ||| bitAt c1)
    (hk : ∀ w' b' s', At E (actHint st c1 en) w' b' s' → Fix E v0 s' →
      s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 479⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 487⟩ := by
  have hm : s.dmem =⋆ MemV E b (arrInt st.lab) (arrInt st.ptn) st.numcells w (Scratch E) :=
    hA.mem
  have hn := hE.n64
  have hrsp := hA.base.rsp
  obtain ⟨F1, h1⟩ := pact_load hm
  obtain ⟨F2, h2⟩ := act_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr; rw [hrsp]; simp only [show BitVec.ofInt 64 (Int64.toInt 224) = 224#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vst
  have hz : vst.zf = decide (c1 = en) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdi, hrdx]
    rw [cond_z32]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value vst
  generalize hdm : Mem.storeInt s.dmem _ 8 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem E.pact 8 (w ||| bitAt c1).toInt := by
    rw [← hdm]
    refine stI_congr ?_ ?_
    · kaddr
      simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]
    · rw [hrcx]
  subst hdm'
  have hm2 := act_store hm (w ||| bitAt c1)
  have hab2 := Absent.store hA.base.rom.2 h2 (Int.toBytes_length _ _) (w ||| bitAt c1).toInt
  generalize Mem.storeInt _ _ _ _ = dm at hm2 hab2 ⊢
  obtain ⟨F3, h3⟩ := slot_load hm2 .hint
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i vx
  have hvx : vx = BitVec.ofNat 32 (if c1 = en then c1 else st.hint) := by
    by_cases he : c1 = en
    · simp (config := { zetaDelta := true }) only [hz, he, decide_true, ↓reduceIte,
        ofNat_toNat_shr0, BitVec.setWidth_eq, hrdi]
    · simp (config := { zetaDelta := true }) only [hz, he, decide_false, ↓reduceIte,
        Bool.false_eq_true, ofNat_toNat_shr0, BitVec.setWidth_eq, setWidth_setWidth32,
        FrameF.width, ofInt_ofBytes_toBytes 32 4 rfl, hA.scal.hint]
  clear_value vx; subst hvx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt dm _ 4 _ = dm2
  have hdm' : dm2 = Mem.storeInt dm (E.a + BitVec.ofNat 64 FrameF.hint.off) FrameF.hint.width
      (BitVec.ofNat 32 (if c1 = en then c1 else st.hint)).toInt := by
    rw [← hdm]
    refine stI_congr ?_ ?_
    · kaddr; rw [hrsp]; rfl
    · simp (config := { zetaDelta := true }) only [ofNat32_toNat, setWidth_setWidth32,
        ofNat_toNat_shr0, BitVec.setWidth_eq, BitVec.ofNat_toNat]
  subst hdm'
  have hm3 := slot_store hm2 .hint (BitVec.ofNat 32 (if c1 = en then c1 else st.hint)).toInt
  have hab3 := Absent.store hab2 h3 (Int.toBytes_length _ _)
    (BitVec.ofNat 32 (if c1 = en then c1 else st.hint)).toInt
  generalize Mem.storeInt _ _ _ _ = dm at hm3 hab3 ⊢
  sym => kstep 1; tactic =>
  refine hk _ _ _ ⟨⟨hA.base.rsp, hA.base.df, ⟨hA.base.rom.1, hab3⟩⟩,
    slots_setF hA.slots (.inr (.inr rfl)) _,
    scal_hint (⟨hA.scal.code, hA.scal.hint, hA.scal.maxpos⟩ :
      Scal b { st with active := st.active.insert c1 }) _ _ BitVec.ofInt_toInt,
    setRep1_insert hA.act hc1 hn, hm3⟩ ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ hrdi

set_option maxHeartbeats 4000000 in
/-- Index 473 (after `ADDELEMENT(active, cell1)`): store `active`, `hint = cell1` if
`c2 = cell1`, to `L408f40`. -/
theorem bkC {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 en c c2 : Nat) (st : RefineSt n)
    (w : BitVec 64) (b : FrameF → Int) (s : MachineData) (hA : At E st w b s) (hF : Fix E v0 s)
    (hc : c < n) (hc2 : c2 < n)
    (hr10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c2)
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en)
    (hrcx : s.regs.rcx.toBitVec = w ||| bitAt c)
    (hk : ∀ w' b' s', At E (actHint st c c2) w' b' s' → Fix E v0 s' →
      s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 479⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 473⟩ := by
  have hm : s.dmem =⋆ MemV E b (arrInt st.lab) (arrInt st.ptn) st.numcells w (Scratch E) :=
    hA.mem
  have hn := hE.n64
  have hrsp := hA.base.rsp
  obtain ⟨F1, h1⟩ := pact_load hm
  obtain ⟨F2, h2⟩ := act_load hm
  obtain ⟨F3, h3⟩ := slot_load hm .hint
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr; rw [hrsp]; simp only [show BitVec.ofInt 64 (Int64.toInt 224) = 224#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i vst
  have hz : vst.zf = decide (c = c2) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr10, hrax]
    rw [cond_z32]; simp only [decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value vst
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vx
  have hvx : vx = BitVec.ofNat 32 (if c = c2 then c else st.hint) := by
    by_cases he : c = c2
    · simp (config := { zetaDelta := true }) only [hz, he, decide_true, ↓reduceIte,
        Bool.not_true, Bool.false_eq_true, ofNat_toNat_shr0, BitVec.setWidth_eq, setWidth_setWidth32]
      rw [← he]; exact hr10
    · simp (config := { zetaDelta := true }) only [hz, he, decide_false, ↓reduceIte,
        Bool.not_false, Bool.false_eq_true, ofNat_toNat_shr0, BitVec.setWidth_eq, setWidth_setWidth32,
        FrameF.width, ofInt_ofBytes_toBytes 32 4 rfl, hA.scal.hint]
  clear_value vx; subst hvx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 8 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem E.pact 8 (w ||| bitAt c).toInt := by
    rw [← hdm]
    refine stI_congr ?_ ?_
    · kaddr
      simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]
    · rw [hrcx]
  subst hdm'
  have hm2 := act_store hm (w ||| bitAt c)
  have hab2 := Absent.store hA.base.rom.2 h2 (Int.toBytes_length _ _) (w ||| bitAt c).toInt
  generalize Mem.storeInt _ _ _ _ = dm at hm2 hab2 ⊢
  obtain ⟨F4, h4⟩ := slot_load hm2 .hint
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt dm _ 4 _ = dm2
  have hdm' : dm2 = Mem.storeInt dm (E.a + BitVec.ofNat 64 FrameF.hint.off) FrameF.hint.width
      (BitVec.ofNat 32 (if c = c2 then c else st.hint)).toInt := by
    rw [← hdm]
    refine stI_congr ?_ ?_
    · kaddr; rw [hrsp]; rfl
    · simp (config := { zetaDelta := true }) only [ofNat32_toNat, setWidth_setWidth32,
        ofNat_toNat_shr0, BitVec.setWidth_eq, BitVec.ofNat_toNat]
  subst hdm'
  have hm3 := slot_store hm2 .hint (BitVec.ofNat 32 (if c = c2 then c else st.hint)).toInt
  have hab3 := Absent.store hab2 h4 (Int.toBytes_length _ _)
    (BitVec.ofNat 32 (if c = c2 then c else st.hint)).toInt
  generalize Mem.storeInt _ _ _ _ = dm at hm3 hab3 ⊢
  sym => kstep 1; tactic =>
  refine hk _ _ _ ⟨⟨hA.base.rsp, hA.base.df, ⟨hA.base.rom.1, hab3⟩⟩,
    slots_setF hA.slots (.inr (.inr rfl)) _,
    scal_hint (⟨hA.scal.code, hA.scal.hint, hA.scal.maxpos⟩ :
      Scal b { st with active := st.active.insert c }) _ _ BitVec.ofInt_toInt,
    setRep1_insert hA.act hc hn, hm3⟩ ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ hrdi

end Bk

section BkRom
variable [WellFormedLayout refine1Prog]
use_load_rom

set_option maxHeartbeats 4000000 in
/-- `L408f52`: `ADDELEMENT(active, c1)`, then `bkD`. -/
theorem bkR {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 en c1 : Nat) (st : RefineSt n)
    (w : BitVec 64) (b : FrameF → Int) (s : MachineData) (hA : At E st w b s) (hF : Fix E v0 s)
    (hc1 : c1 < n) (hen : en < n)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1)
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en)
    (hrcx : s.regs.rcx.toBitVec = w)
    (hk : ∀ w' b' s', At E (actHint st c1 en) w' b' s' → Fix E v0 s' →
      s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 479⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 484⟩ := by
  rw [label_addr 484 "L408f52" rfl]
  have hn := hE.n64
  have hj : c1 < 64 := by omega
  have hrax : (s.regs.rdx.toBitVec.setWidth 32).signExtend 64 = BitVec.ofNat 64 c1 := by
    rw [hrdx, signExtend_ofNat32' (by omega)]
  sym =>
  kstep 2
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, ofNat32_toNat, hrax,
      BitVec.setWidth_eq, BitVec.ofNat_toNat]
    rw [bitA hj]
    exact loadInt_none (by decide) (hA.base.rom.2 (8 * c1) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, ofNat32_toNat, hrax,
      BitVec.setWidth_eq, BitVec.ofNat_toNat]
    rw [bitA hj, hA.base.rom.1]
    exact hE.rom _ hj
  kstep 0
  tactic =>
  refine bkD E hE v0 en c1 st w b _ (At.congr hA rfl rfl rfl rfl)
    ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ hc1 hen hrdx hrdi ?_ hk
  simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrcx, BitVec.setWidth_eq, bitsU,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat]

set_option maxHeartbeats 4000000 in
/-- Index 463: is `cell1` active, or is `[c1, cell2]` the smaller part? Add `c1`, else `cell1`. -/
theorem bk2 {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 c en c1 c2 : Nat)
    (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int) (s : MachineData) (hA : At E st w b s)
    (hF : Fix E v0 s) (hcc2 : c ≤ c2) (hc1e : c1 ≤ en) (hc2 : c2 < n) (hen : en < n)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 c)
    (hr10 : s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 c2)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1)
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en)
    (hrcx : s.regs.rcx.toBitVec = w)
    (hk : ∀ w' b' s', At E (if st.active.mem c = true ∨ en - c1 ≤ c2 - c then actHint st c1 en
        else actHint st c c2) w' b' s' → Fix E v0 s' →
      s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 479⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 463⟩ := by
  have hn := hE.n64
  have hj : c < 64 := by omega
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hr13, BitVec.setWidth_eq]
    rw [bitA hj]
    exact loadInt_none (by decide) (hA.base.rom.2 (8 * c) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hr13, BitVec.setWidth_eq]
    rw [bitA hj, hA.base.rom.1]
    exact hE.rom _ hj
  kstep 0
  kstep 1
  tactic =>
  rename_i vand _
  have hz : (vand == BitVec.zero 64) = !st.active.mem c := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, hrcx, BitVec.setWidth_eq,
      bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
    rw [Iso.and_bitAt hj, setRep1_mem hA.act hj]
  clear_value vand
  sym => kstep 1; tactic =>
  simp only [hz]
  cases hmc : st.active.mem c
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 4; tactic =>
    rename_i v11 _ v8 _
    have hv11 : v11 = BitVec.ofNat 32 (c2 - c) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        setWidth_setWidth32, ofNat32_toNat, hrax, hr10]
      exact ofNat32_sub' hcc2 (by omega)
    have hv8 : v8 = BitVec.ofNat 32 (en - c1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        setWidth_setWidth32, ofNat32_toNat, hrdi, hrdx]
      exact ofNat32_sub' hc1e (by omega)
    clear_value v11 v8; subst hv11 hv8
    sym => kstep 1; tactic =>
    rename_i vs
    have hcnd : (vs.sf == vs.of) = decide (en - c1 ≤ c2 - c) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
        setWidth_setWidth32]
      rw [cond_ge32, toInt_ofNat32 (x := c2 - c) (by omega), toInt_ofNat32 (x := en - c1) (by omega)]
      simp only [decide_eq_decide]; omega
    clear_value vs
    sym => kstep 1; tactic =>
    simp only [hcnd]
    by_cases hge : en - c1 ≤ c2 - c
    · simp only [hge, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine bkR E hE v0 en c1 st w b _ (At.congr hA rfl rfl rfl rfl)
        ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ (by omega) hen hrdx hrdi hrcx ?_
      intro w' b' s' hA' hF' hdi
      refine hk w' b' s' ?_ hF' hdi
      rw [if_pos (.inr hge)]; exact hA'
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; tactic =>
      rename_i vor _
      have hvor : vor = w ||| bitAt c := by
        simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, hrcx, BitVec.setWidth_eq,
          bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
      clear_value vor; subst hvor
      refine bkC E hE v0 en c c2 st w b _ (At.congr hA rfl rfl rfl rfl)
        ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ (by omega) hc2 hr10 hrax hrdi rfl ?_
      intro w' b' s' hA' hF' hdi
      refine hk w' b' s' ?_ hF' hdi
      rw [if_neg (by simp only [hmc, Bool.false_eq_true, false_or]; exact hge)]; exact hA'
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine bkR E hE v0 en c1 st w b _ (At.congr hA rfl rfl rfl rfl)
      ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ (by omega) hen hrdx hrdi hrcx ?_
    intro w' b' s' hA' hF' hdi
    refine hk w' b' s' ?_ hF' hdi
    rw [if_pos (.inl hmc)]; exact hA'

end BkRom

section Bk1
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
/-- `L408ebe`: the two-pointer loop's end `c1, c2`: `trivialSplit` to `L408f40`. -/
theorem bk1 {P : MachineState → Prop} (E : Env n) (hE : E.Ok) (v0 c en c1 : Nat) (c2 : Int)
    (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int) (s : MachineData) (hA : At E st w b s)
    (hR : SwRegs E v0 c en b s) (hc1 : c ≤ c1) (hle : (c1 : Int) = c2 + 1) (hc1e : c1 ≤ en + 1)
    (hen : en < n) (hnc : st.numcells + 1 < 2 ^ 31) (hcode : st.longcode < 2 ^ 31)
    (hpsz : st.ptn.size = n)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 c1)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 c2)
    (hk : ∀ w' b' s', At E (trivialSplit E.level c en c1 c2 st) w' b' s' → Fix E v0 s' →
      s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 479⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 446⟩ := by
  rw [label_addr 446 "L408ebe" rfl]
  have hm : s.dmem =⋆ MemV E b (arrInt st.lab) (arrInt st.ptn) st.numcells w (Scratch E) :=
    hA.mem
  have hn := hE.n64
  have hrsp := hA.base.rsp
  have hF := hR.fix
  obtain ⟨F1, h1⟩ := slot_load hm .c8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i _ vs
  have hcnd : (!vs.zf && vs.sf == vs.of) = decide (c2 < c) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat32_toNat, hrax, hR.r10]
    rw [cond_g32, toInt_ofInt32' (x := c2) (by omega) (by omega), toInt_ofNat32 (x := c) (by omega)]
  clear_value vs
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hgt : c2 < c
  · simp only [hgt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hk w b _ ?_ ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ ?_
    · rw [trivialSplit_skip E.level c en (c1 : Int) c2 st (fun h => absurd h.1 (Int.not_le.mpr hgt))]
      exact At.congr hA rfl rfl rfl rfl
    · simp only [setWidth_setWidth32, show FrameF.c8.width = 4 from rfl,
        ofInt_ofBytes_toBytes 32 4 rfl, hR.c8]
  simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hrdi : (BitVec.setWidth 64 (BitVec.ofInt 32
      (Int.ofBytes (Int.toBytes FrameF.c8.width (b FrameF.c8))))).setWidth 32 = BitVec.ofNat 32 en := by
    simp only [setWidth_setWidth32, show FrameF.c8.width = 4 from rfl,
      ofInt_ofBytes_toBytes 32 4 rfl, hR.c8]
  sym => kstep 1; tactic =>
  rename_i _ vs
  have hcnd : (vs.sf != vs.of) = decide (en < c1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat32_toNat, hrdx, hrdi]
    rw [cond_l32, toInt_ofNat32 (x := c1) (by omega), toInt_ofNat32 (x := en) (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value vs
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : en < c1
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hk w b _ ?_ ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ hrdi
    rw [trivialSplit_skip E.level c en (c1 : Int) c2 st (fun h => by have := h.2; omega)]
    exact At.congr hA rfl rfl rfl rfl
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨c2, rfl⟩ : ∃ k : Nat, c2 = k := ⟨c2.toNat,
    (Int.toNat_of_nonneg (Int.le_trans (Int.natCast_nonneg c) (Int.not_lt.mp hgt))).symm⟩
  rw [BitVec.ofInt_natCast] at hrax
  have hcc2 : c ≤ c2 := Int.ofNat_le.mp (Int.not_lt.mp hgt)
  have hc12 : c1 = c2 + 1 := by exact_mod_cast hle
  have hc2n : c2 < n := by omega
  have hlev := hE.levlt
  obtain ⟨F2, h2⟩ := slot_load hm .code
  obtain ⟨F3, h3⟩ := ptn_load hm hc2n
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    kaddr
    rw [hF.r9, ofNat32_toNat, hrax, signExtend_ofNat32' (by omega), cellAddr, Nat.mul_comm,
      BitVec.ofNat_mul]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hsl := hA.slots
  generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 4 E.pp c2) 4 (E.level : Int) := by
    rw [← hdm]
    refine stI_congr ?_ ?_
    · kaddr
      rw [hF.r9, ofNat32_toNat, hrax, signExtend_ofNat32' (by omega), cellAddr, Nat.mul_comm,
        BitVec.ofNat_mul]; rfl
    · rw [ofNat32_toNat, hF.r15, toInt_ofNat32 hlev]
  subst hdm'
  have hm2 := ptn_store hm hc2n (E.level : Int)
  have hab2 := Absent.store hA.base.rom.2 h3 (Int.toBytes_length _ _) (E.level : Int)
  rw [← arrInt_set' (show c2 < st.ptn.size by omega)] at hm2
  generalize Mem.storeInt _ _ _ _ = dm at hm2 hab2 ⊢
  obtain ⟨F4, h4⟩ := slot_load hm2 .nc
  obtain ⟨F5, h5⟩ := nc_load hm2
  have hpnc : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes FrameF.nc.width (b FrameF.nc))) = E.pnc := by
    rw [show FrameF.nc.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hsl.nc]
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h5 ?_
    kaddr
    exact hpnc.symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq h5 ?_
    kaddr
    exact hpnc.symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vx _ va _ vand _ vnc _
  have hcd := hA.scal.code
  have hvand : vand = BitVec.ofNat 32 (mash st.longcode c2) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      show FrameF.code.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl, hcd, ofNat32_toNat,
      hrax, signExtend_ofNat32' (show c2 < 2 ^ 31 by omega)]
    exact mash_bv hcode (by omega)
  have hvnc : vnc = BitVec.ofNat 32 (st.numcells + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    exact one_add_ofNat32 _
  clear_value vx va vand vnc
  subst hvand hvnc
  generalize hdm : Mem.storeInt dm _ 4 _ = dm2
  have hdm' : dm2 = Mem.storeInt dm E.pnc 4 ((st.numcells + 1 : Nat) : Int) := by
    rw [← hdm]
    refine stI_congr ?_ ?_
    · kaddr; exact hpnc
    · exact toInt_ofNat32 hnc
  subst hdm'
  have hm3 := nc_store hm2 ((st.numcells + 1 : Nat) : Int)
  have hab3 := Absent.store hab2 h5 (Int.toBytes_length _ _) ((st.numcells + 1 : Nat) : Int)
  generalize Mem.storeInt _ _ _ _ = dm at hm3 hab3 ⊢
  obtain ⟨F6, h6⟩ := pact_load hm3
  obtain ⟨F7, h7⟩ := slot_load hm3 .code
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h6 ?_
    kaddr; rw [hrsp]; simp only [show BitVec.ofInt 64 (Int64.toInt 224) = 224#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h7 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt dm _ 8 _ = dm2
  have hdm' : dm2 = Mem.storeInt dm (E.a + BitVec.ofNat 64 FrameF.code.off) FrameF.code.width
      (BitVec.ofNat 64 (mash st.longcode c2)).toInt := by
    rw [← hdm]
    refine stI_congr ?_ ?_
    · kaddr; rw [hrsp]; rfl
    · rw [setw64 (Nat.lt_trans (mash_lt _ _) (by decide))]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  subst hdm'
  have hm4 := slot_store hm3 .code (BitVec.ofNat 64 (mash st.longcode c2)).toInt
  have hab4 := Absent.store hab3 h7 (Int.toBytes_length _ _)
    (BitVec.ofNat 64 (mash st.longcode c2)).toInt
  generalize Mem.storeInt _ _ _ _ = dm at hm4 hab4 ⊢
  obtain ⟨F8, h8⟩ := act_load hm4
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h8 ?_
    kaddr
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine bk2 E hE v0 c en c1 c2 (splitSt E.level st c2) w _ _
    ⟨⟨hA.base.rsp, hA.base.df, ⟨hA.base.rom.1, hab4⟩⟩, slots_setF hsl (.inr (.inl rfl)) _,
      ⟨by rw [setF_self, BitVec.ofInt_toInt], by rw [setF_ne _ _ (by decide)]; exact hA.scal.hint,
        by rw [setF_ne _ _ (by decide)]; exact hA.scal.maxpos⟩, hA.act, hm4⟩
    ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩ hcc2 (by omega) hc2n hen hR.r13 hR.r10 hrax hrdx hrdi
    ?_ ?_
  · simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  · intro w' b' s' hA' hF' hdi
    refine hk w' b' s' ?_ hF' hdi
    rw [trivialSplit_go E.level c en c1 c2 st hcc2 (by omega)]
    exact hA'

end Bk1

section Tail
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
/-- `L408f40`: the next cell `en + 1`, or the pass's end. -/
theorem tail {P : MachineState → Prop} (E : Env n) (v0 en : Nat) (st : RefineSt n)
    (w : BitVec 64) (b : FrameF → Int) (s : MachineData) (hA : At E st w b s) (hF : Fix E v0 s)
    (hen : en < n) (hn : n ≤ 64) (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en)
    (hk1 : en + 1 < n → ∀ s', At E st w b s' → Fix E v0 s' →
      s'.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 (en + 1) →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 402⟩)
    (hk2 : en + 1 = n → ∀ s', At E st w b s' → LevelR15 E s' →
      Eventually (step1 refine1Prog.toExecutable) P ⟨s', refine1Prog.toExecutable.addrOf 366⟩) :
    Eventually (step1 refine1Prog.toExecutable) P ⟨s, refine1Prog.toExecutable.addrOf 479⟩ := by
  rw [label_addr 479 "L408f40" rfl]
  have hlea := lea1 s.regs.rdi hrdi (by omega)
  sym => kstep 1; tactic =>
  sym => kstep 1; tactic =>
  rename_i vs
  have hcnd : (!vs.zf && vs.sf == vs.of) = decide (en + 1 < n) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      setWidth_setWidth32, ofNat32_toNat, hF.r14, hlea]
    rw [cond_g32, toInt_ofNat32 (x := n) (by omega), toInt_ofNat32 (x := en + 1) (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value vs
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : en + 1 < n
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hk1 hlt _ (At.congr hA rfl rfl rfl rfl) ⟨hF.rbx, hF.r9, hF.r14, hF.rbp, hF.r15⟩
      (by
        simp only [setWidth_setWidth32]
        rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
        have := congrArg BitVec.toNat hrdi
        simp at this
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]
        omega)
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    exact hk2 (by omega) _ (At.congr hA rfl rfl rfl rfl) hF.r15

end Tail

/-! ## The cell walk -/

section Cells
variable [WellFormedLayout refine1Prog]

/-- The pass's postcondition at `L408d99` for the result `R`. -/
abbrev PostT (E : Env n) (R : RefineSt n) : MachineState → Prop :=
  fun st' => st'.pc = refine1Prog.toExecutable.addrOf 366 ∧ AfterPass E R st'.data

set_option maxHeartbeats 4000000 in
/-- The cell loop from `L408e30` (index 402) with the next cell starting at `c`. -/
theorem cells (E : Env n) (hE : E.Ok) (v0 : Nat) (hv0 : v0 < n) (st0 R : RefineSt n)
    (h0 : Hex.GraphIso.Nauty.StOk n E.level st0) (hnc0 : st0.numcells < n) :
    ∀ (d c : Nat) (stc : RefineSt n) (w : BitVec 64) (b : FrameF → Int) (s : MachineData),
      n - c = d → c < n → CI E.level E.ctx.g[v0]! st0 R stc c → At E stc w b s → Fix E v0 s →
      s.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      Eventually (step1 refine1Prog.toExecutable) (PostT E R)
        ⟨s, refine1Prog.toExecutable.addrOf 402⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro c stc w b s hd hc hCI hA hF hr10
  have hn := hE.n64
  obtain ⟨hce, hen, hstop, hgo⟩ := ci_cell hCI hc h0
  have hnext := ci_next hCI hc h0 hE.levlt
  generalize hE' : Hex.GraphIso.Nauty.cellEnd st0.ptn E.level c = en at hce hen hstop hgo hnext
  have hT : ∀ w' b' s', At E (Hex.GraphIso.Nauty.trivialCell E.level E.ctx.g[v0]! c en stc) w' b' s' →
      Fix E v0 s' → s'.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 en →
      Eventually (step1 refine1Prog.toExecutable) (PostT E R)
        ⟨s', refine1Prog.toExecutable.addrOf 479⟩ := by
    intro w' b' s' hA' hF' hdi
    refine tail E v0 en _ w' b' s' hA' hF' hen hn hdi
      (fun hlt s'' hA'' hF'' h10 =>
        ih (n - (en + 1)) (by omega) (en + 1) _ w' b' s'' rfl hlt hnext hA'' hF'' h10)
      (fun heq s'' hA'' hL => ?_)
    refine Eventually.done _ ⟨rfl, w', b', ?_, hL⟩
    obtain ⟨F, -, hR⟩ := hnext.fuel
    rw [hR, goT_ge _ _ _ _ _ _ (by omega)]
    exact hA''
  have hok := hCI.ok
  refine chead E hE v0 c stc w b s hA hF hr10 hc hCI.small
    (fun hle s' hA' hF' h10 hdi => ?_) (fun hlt s' hA' hF' h10 h13 hax => ?_)
  · have hec : en = c := by
      rcases Nat.lt_or_ge c en with h | h
      · have := hgo c (Nat.le_refl _) h; omega
      · omega
    subst hec
    exact hT w b s' (by rw [trivialCell_self]; exact hA') hF' hdi
  · have hcen : c < en := by
      rcases Nat.lt_or_ge c en with h | h
      · exact h
      · have : en = c := by omega
        subst this; omega
    have hnc : stc.numcells + 1 < 2 ^ 31 := by have := hCI.nc; omega
    refine scan E hE v0 c en stc w b hen hstop hgo hCI.small
      (fun s2 hA2 hF2 h10' h13' hdi2 => ?_) (en - (c + 1)) (c + 1) s' rfl (by omega) (by omega)
      hA' hF' h10 h13 hax
    refine setup E hE v0 c en stc w b s2 hA2 hF2 h10' h13' hdi2 hcen hen hv0
      (fun x s3 hx hA3 hF3 h10'' h13'' h12 h11 hdx hax3 => ?_)
    refine swloop E hE v0 c en stc w (setF b .c8 x) hv0
      (fun lab' c1' c2' s4 hO hA4 hR4 hdx4 hax4 => ?_) (en + 1 - c) stc.lab c en s3 (by omega)
      (swI_start _ hok.labSize (fun j hj => hok.labOk j (by rw [hok.labSize]; exact hj))
        (Nat.le_of_lt hcen) hen)
      hA3 ⟨hF3, h10'', h13'', h12, by rw [setF_self]; exact hx⟩ h11 hdx hax3
    refine bk1 E hE v0 c en c1' c2' { stc with lab := lab' } w (setF b .c8 x) s4 hA4 hR4 hO.lo
      hO.le hO.hi hen hnc hCI.code hok.ptnSize hdx4 hax4
      (fun w5 b5 s5 hA5 hF5 hdi5 => hT w5 b5 s5 ?_ hF5 hdi5)
    rw [trivialCell_ne _ _ _ (by omega), hO.eq]
    exact hA5

end Cells

/-! ## The pass -/

/-- The trivial pass from `TrivEntry` (index 389) ends at `L408d99` (index 366) with
`refineTrivial`. -/
theorem triv_pass : TrivPassSpec := by
  intro n E st split1 s hE hT
  obtain ⟨w, b, hA, hL, hI, hnc, hs1, -, hr8⟩ := hT
  have hlab : st.lab[split1]! < n := hI.ok.labOk split1 (by rw [hI.ok.labSize]; exact hs1)
  have hCI : CI E.level E.ctx.g[st.lab[split1]!]! st
      (Hex.GraphIso.Nauty.refineTrivial E.ctx E.level split1 st) st 0 :=
    ⟨⟨n, by omega, by rw [Hex.GraphIso.Nauty.refineTrivial_eq_fast]; rfl⟩, fun _ _ _ => rfl, hI.ok,
      hI.ptnSmall, by omega, hI.hint, hI.maxpos, hI.code⟩
  refine lift049 (P := fun A st' => st'.pc = A 366 ∧
    AfterPass E (Hex.GraphIso.Nauty.refineTrivial E.ctx E.level split1 st) st'.data) ?_
  intro _
  exact b0 E hE st w b split1 s hA hL hs1 hlab hr8 fun s' hA' hF' h10 =>
    cells E hE _ hlab st _ hI.ok hnc (n - 0) 0 st w b s' rfl hE.n0 hCI hA' hF' h10

end Track4.Fn.Refine1.Triv
