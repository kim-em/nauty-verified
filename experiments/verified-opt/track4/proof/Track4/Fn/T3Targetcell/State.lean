import Track4.Fn.T3Targetcell.Prog
import Track4.Fn.T3Targetcell.Model
import Track4.Fn.T3Refine.StateLib
import Track4.Fn.T3Refine.PlumbDefs

/-!
# `t3_targetcell`'s state relation (Tier A)

The memory and registers of `t3_targetcell` (`track3/asm/t3.s`, literal program `t3tcProg`,
chunk056 of the L0 of the ELF `c6b654f9…`) against TM's model (`Model.lean`: `Par`, `St`).
Imports only Kraken, `Fn.KStep` (through `T3Refine.StateLib`), `Lib.NautyStateRegion`,
`T3Refine.PlumbDefs`, the model and the literal program: nothing here rebuilds when L0 changes.

* `TP`: the parameters of one call (entry `rsp` `r`, return address, pointers, the read-only
  contents of `lab`/`ptn`/the graph, the three stack words of `hint`, `m`, `n`, naugraph.c's
  three block pointers, `Other`: everything else);
* `SF`, `frameR`: the 15 eight-byte slots from `r - 120` (TA's `T_*` offsets, then the six saved
  registers);
* `items`/`Body P s fr`: memory, the model's work arrays `s : St` in the blocks, `fr` in the
  frame; `*_load`/`*_store` focus one component in the form `kstep` consumes;
* `AtE` (before the prologue: H, F, the guard's exit) and `At` (the body, from the prologue on);
* one register-map structure per loop head (TA-asm.md §2): `MapE` (entry registers, H/F/the
  prologue), `MapS`, `MapI`, `MapR`, `MapP`, `MapW1` .. `MapW5`, `MapA`;
* `Done`: back at the return address.

Program points are directive indices of `t3tcProg` (`tA k`); a label directive has size `0`,
and a jump to a label lands at the label's index. The literal program steps over labels for free.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-! ## Program points (directive indices of `t3tcProg`) -/

abbrev kG : Nat := 0            -- entry, the guard `G`
abbrev kFast : Nat := 9         -- after the guard: `movslq 8(%rsp), %r9` (H)
abbrev kHyes : Nat := 18        -- `.Ltc_H_yes`
abbrev kHno : Nat := 21         -- `.Ltc_H_no` (`level > tc_level`?)
abbrev kF : Nat := 25           -- `.Ltc_F` (head: r9 i)
abbrev kSentry : Nat := 38      -- `.Ltc_Sentry` (prologue)
abbrev kS : Nat := 62           -- `.Ltc_S` (head: rax i, rbp nnt)
abbrev kSscan : Nat := 69       -- `.Ltc_Sscan` (head: rax i)
abbrev kSnext : Nat := 74       -- `.Ltc_S_next`
abbrev kSdone : Nat := 77       -- `.Ltc_S_done`
abbrev kIinit : Nat := 82       -- `.Ltc_Iinit`
abbrev kI : Nat := 87           -- `.Ltc_I` (head: rax i)
abbrev kIdone : Nat := 96       -- `.Ltc_I_done`
abbrev kR : Nat := 98           -- `.Ltc_R` (head: rbx v2)
abbrev kP : Nat := 123          -- `.Ltc_P` (head, bottom-tested: rcx v1, rdx c2)
abbrev kW : Nat := 139          -- `.Ltc_W`
abbrev kW1 : Nat := 144         -- `.Ltc_W1` (head, do-while: rsi j)
abbrev kW1x : Nat := 154        -- after W1's `jg` (`movq T_WS(%rsp), %r10`)
abbrev kW2 : Nat := 156         -- `.Ltc_W2` (head: r9 w)
abbrev kW2done : Nat := 162     -- `.Ltc_W2_done`
abbrev kW3 : Nat := 164         -- `.Ltc_W3` (head, do-while: rsi j)
abbrev kW3x : Nat := 173        -- after W3's `jg` (`movq %r10, %r12`)
abbrev kW4 : Nat := 177         -- `.Ltc_W4` (head, bottom-tested: rcx v1, rdx c2)
abbrev kW5 : Nat := 185         -- `.Ltc_W5` (head, bottom-tested: rsi w, r9 s1, r10 s2)
abbrev kW5x : Nat := 195        -- after W5's `jle` (W4's tail)
abbrev kRstore : Nat := 207     -- `.Ltc_R_store`
abbrev kA0 : Nat := 211         -- `.Ltc_A0`
abbrev kA : Nat := 216          -- `.Ltc_A` (head: rcx i, rax v1, rdx best)
abbrev kAdone : Nat := 225      -- `.Ltc_A_done`
abbrev kRet : Nat := 228        -- `.Ltc_ret` (epilogue; eax the result)
abbrev kOld : Nat := 237        -- `.Ltc_old` (label; `jmp 0x4091b0` at 238)
abbrev kEnd : Nat := 239        -- the end of the chunk; the old entry is `tA kEnd + -4429`

section
variable [WellFormedLayout t3tcProg]

/-- Directive `k`'s address. -/
noncomputable abbrev tA (k : Nat) : Int64 := t3tcProg.toExecutable.addrOf k

/-- The `jmp 0x4091b0`'s target (`tA kEnd + -4429`; the wrapper shows it is `0x4091b0`). -/
noncomputable abbrev tOld : Int64 := tA kEnd + -4429

end

/-! ## Parameters -/

/-- The fixed parameters of one call. `r` is the entry `rsp` (the return address's slot); `vH`,
`vM`, `vN` the 8-byte stack words of the `int` arguments `hint` (`r + 8`), `m` (`r + 16`), `n`
(`r + 24`); `lab`, `ptn` the contents of the `lab`/`ptn` arrays at `pl`/`pp`; `gw` the graph's
words at `g`; `pW`, `pS`, `pB` naugraph.c's `workperm`, `workset`, `bucket`. `Other`: the rest of
memory (the caller's frame, the heap, naugraph.c's other statics, the blocks' unused tails, the
stack below `r - 120`). -/
structure TP where
  n : Nat
  M : Nat
  level : Nat
  tcLevel : Nat
  hint : Int
  r : BitVec 64
  ra : Int64
  g : BitVec 64
  gw : Nat → BitVec 64
  pl : BitVec 64
  pp : BitVec 64
  lab : Nat → Int
  ptn : Nat → Int
  pW : BitVec 64
  pS : BitVec 64
  pB : BitVec 64
  vH : BitVec 64
  vM : BitVec 64
  vN : BitVec 64
  Other : Mem 64 → Prop

/-- The model's read-only inputs. -/
def TP.par (P : TP) : Par :=
  ⟨P.n, P.M, (P.level : Int), (P.tcLevel : Int), P.hint, P.gw, P.lab, P.ptn⟩

@[simp] theorem TP.par_n (P : TP) : P.par.n = P.n := rfl
@[simp] theorem TP.par_m (P : TP) : P.par.m = P.M := rfl
@[simp] theorem TP.par_level (P : TP) : P.par.level = (P.level : Int) := rfl
@[simp] theorem TP.par_tcLevel (P : TP) : P.par.tcLevel = (P.tcLevel : Int) := rfl
@[simp] theorem TP.par_hint (P : TP) : P.par.hint = P.hint := rfl
@[simp] theorem TP.par_g (P : TP) : P.par.g = P.gw := rfl
@[simp] theorem TP.par_lab (P : TP) : P.par.lab = P.lab := rfl
@[simp] theorem TP.par_ptn (P : TP) : P.par.ptn = P.ptn := rfl

/-- The run's fixed facts: `TBounds`, the stack words of `hint`, `m`, `n`, `PartOk`'s facts on
the contents (as `Int`s), the alignment and the address-space bounds the code's 64-bit address
arithmetic needs (the blocks and arrays end below `2^47`, as `DynBlock` and the graph give). -/
structure Fx (P : TP) : Prop where
  n0 : 0 < P.n
  nlt : P.n < 1073741824
  nM : P.n ≤ 64 * P.M
  M0 : 0 < P.M
  Mlt : P.M < 33554432
  levlt : P.level < 2147483648
  tclt : P.tcLevel < 2147483648
  hintlt : P.hint < P.n
  hintge : -2147483648 ≤ P.hint
  vH : P.vH.setWidth 32 = BitVec.ofInt 32 P.hint
  vM : P.vM.setWidth 32 = BitVec.ofNat 32 P.M
  vN : P.vN.setWidth 32 = BitVec.ofNat 32 P.n
  lab : ∀ i < P.n, 0 ≤ P.lab i ∧ P.lab i < P.n
  ptn : ∀ i < P.n, 0 ≤ P.ptn i ∧ P.ptn i < 2147483648
  ptnLast : P.ptn (P.n - 1) ≤ P.level
  al : P.r.toNat % 16 = 8
  bW : P.pW.toNat + 4 * P.n ≤ 2 ^ 47
  bB : P.pB.toNat + 4 * (P.n + 2) ≤ 2 ^ 47
  bS : P.pS.toNat + 8 * P.M ≤ 2 ^ 47
  bG : P.g.toNat + 8 * (P.M * P.n) ≤ 2 ^ 47
  bL : P.pl.toNat + 4 * P.n ≤ 2 ^ 47
  bP : P.pp.toNat + 4 * P.n ≤ 2 ^ 47

/-! ## The frame -/

/-- The 8-byte slots below the return address, by TA's offsets from the body's `rsp`
(`r - 120`): `T_G` .. `T_WPC`, then the saved `r15` .. `rbx`. -/
inductive SF where
  | g | m | lev | lab | ptn | wp | nnt | ws | wpc | r15 | r14 | r13 | r12 | rbp | rbx
  deriving DecidableEq, Repr

namespace SF

/-- The slot's offset from the body's `rsp`. -/
def off : SF → Nat
  | g => 0 | m => 8 | lev => 16 | lab => 24 | ptn => 32 | wp => 40 | nnt => 48 | ws => 56
  | wpc => 64 | r15 => 72 | r14 => 80 | r13 => 88 | r12 => 96 | rbp => 104 | rbx => 112

/-- The slots in address order. -/
def all : List SF := [g, m, lev, lab, ptn, wp, nnt, ws, wpc, r15, r14, r13, r12, rbp, rbx]

theorem mem_all (f : SF) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end SF

/-- The frame below the entry `rsp` `r`: slot `f` (8 bytes) at `r - 120 + f.off`. -/
def frameR (r : BitVec 64) : Region SF where
  all := SF.all
  width := fun _ => 8
  addr f := r - 120#64 + BitVec.ofNat 64 f.off
  nodup := SF.nodup_all
  complete := SF.mem_all

/-! ## The body's memory -/

/-- Setwords as the values of `CellsAt 8` (`rfl`-equal to track 4's `words`). -/
def wd (ws : Nat → BitVec 64) : Nat → Int := fun i => (ws i).toInt

/-- A pointer as a stored value (`rfl`-equal to `NautyState.ptr`). -/
abbrev ptrI (p : BitVec 64) : Int := (p.toNat : Int)

/-- The stack arguments above the return address: the 8-byte words holding `hint`, `m`, `n`
(`ArgInt`'s cells once opened). -/
def ArgCells (P : TP) : Mem 64 → Prop :=
  cell 8 (P.r + 8#64) P.vH.toInt ⋆ cell 8 (P.r + 16#64) P.vM.toInt ⋆
    cell 8 (P.r + 24#64) P.vN.toInt

/-- naugraph.c's three work-block pointers (`bucket` `0x4303a8`, `workperm` `0x4303b8`,
`workset` `0x4303c8`), read by the prologue. -/
def NgPtrs (P : TP) : Mem 64 → Prop :=
  cell 8 0x4303a8#64 (ptrI P.pB) ⋆ cell 8 0x4303b8#64 (ptrI P.pW) ⋆ cell 8 0x4303c8#64 (ptrI P.pS)

/-- The components of the body's memory. -/
def items (P : TP) (s : St) (fr : SF → Int) : List (Mem 64 → Prop) :=
  [(frameR P.r).At fr,                         -- 0: the frame (any contents before the prologue)
   RetCell P.ra P.r,                           -- 1: the return address
   ArgCells P,                                 -- 2: the stack arguments
   CellsAt 4 P.pl P.lab P.n,                   -- 3: `lab` (read-only)
   CellsAt 4 P.pp P.ptn P.n,                   -- 4: `ptn` (read-only)
   CellsAt 4 P.pW s.workperm P.n,              -- 5: `workperm`
   CellsAt 4 P.pB s.bucket (P.n + 2),          -- 6: `bucket`
   CellsAt 8 P.pS (wd s.ws) P.M,               -- 7: `workset`
   CellsAt 8 P.g (wd P.gw) (P.M * P.n),        -- 8: the graph (read-only)
   NgPtrs P,                                   -- 9: naugraph.c's block pointers
   P.Other]                                    -- 10: everything else

/-- `t3_targetcell`'s memory (at every program point after the guard). -/
def Body (P : TP) (s : St) (fr : SF → Int) : Mem 64 → Prop := sepList (items P s fr)

/-! ## Focusing a component -/

theorem sepList_focus : ∀ (l : List (Mem 64 → Prop)) (i : Nat) (h : i < l.length),
    sepList l = l[i] ⋆ sepList (l.eraseIdx i)
  | [], i, h => absurd h (Nat.not_lt_zero _)
  | p :: l, 0, _ => rfl
  | p :: l, i + 1, h => by
    show (p ⋆ sepList l) = l[i]'(by simp at h; omega) ⋆ (p ⋆ sepList (l.eraseIdx i))
    rw [sepList_focus l i (by simpa using h), sep_comm_l]

/-- The rest of the body once component `i` is split out. -/
def rest (P : TP) (s : St) (fr : SF → Int) (i : Nat) : Mem 64 → Prop :=
  sepList ((items P s fr).eraseIdx i)

theorem body_focus (P : TP) (s : St) (fr : SF → Int) (i : Nat) (h : i < 11) :
    Body P s fr = (items P s fr)[i]'(by simp [items]; omega) ⋆ rest P s fr i :=
  sepList_focus _ i _

section Rest
variable (P : TP) (s : St) (fr : SF → Int)

theorem rest_fr (x : SF → Int) : rest P s x 0 = rest P s fr 0 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_wp (x : Nat → Int) : rest P { s with workperm := x } fr 5 = rest P s fr 5 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_bucket (x : Nat → Int) : rest P { s with bucket := x } fr 6 = rest P s fr 6 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_ws (x : Nat → BitVec 64) : rest P { s with ws := x } fr 7 = rest P s fr 7 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

end Rest

/-- `Model.upd` is track 4's `upd` (both `fun j => if j = i then v else f j`). -/
theorem upd_eq4 (f : Nat → Int) (i : Nat) (v : Int) : upd f i v = Track4.upd f i v := rfl

theorem upd_wd (ws : Nat → BitVec 64) (i : Nat) (x : BitVec 64) :
    Track4.upd (wd ws) i x.toInt = wd (upd ws i x) := by
  funext w; by_cases h : w = i <;> simp [Track4.upd, upd, wd, h]

section Focus
variable {P : TP} {s : St} {fr : SF → Int} {m : Mem 64}

theorem body_get (h : m =⋆ Body P s fr) (i : Nat) (hi : i < 11) :
    m =⋆ (items P s fr)[i]'(by simp [items]; omega) ⋆ rest P s fr i := by
  rw [body_focus P s fr i hi] at h; exact h

/-! ### Loads -/

theorem lab_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (P.lab i)).At (cellAddr 4 P.pl i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 3 (by decide)) hi

theorem ptn_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (P.ptn i)).At (cellAddr 4 P.pp i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 4 (by decide)) hi

theorem wp_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.workperm i)).At (cellAddr 4 P.pW i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 5 (by decide)) hi

theorem bucket_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n + 2) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.bucket i)).At (cellAddr 4 P.pB i)) ⋆ F :=
  Track3.Refine.CellsAt.load (body_get h 6 (by decide)) hi

theorem ws_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (wd s.ws i)).At (cellAddr 8 P.pS i)) ⋆ F :=
  Track3.Refine.CellsAt.load (vs := wd s.ws) (body_get h 7 (by decide)) hi

theorem g_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.M * P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (wd P.gw i)).At (cellAddr 8 P.g i)) ⋆ F :=
  Track3.Refine.CellsAt.load (vs := wd P.gw) (body_get h 8 (by decide)) hi

/-- Frame slot `f`. -/
theorem fr_load (h : m =⋆ Body P s fr) (f : SF) :
    m =⋆ Eq ((Int.toBytes 8 (fr f)).At (P.r - 120#64 + BitVec.ofNat 64 f.off)) ⋆
      ((frameR P.r).rest fr f ⋆ rest P s fr 0) :=
  (frameR P.r).load (b := fr) (body_get h 0 (by decide)) f

/-- The address `kstep` computes for `disp(%rsp)` is frame slot `f`'s. -/
theorem slot_eq {r x : BitVec 64} (hx : x = r - 120#64) (f : SF) {k : Int64}
    (hk : k.toInt = (f.off : Int)) :
    r - 120#64 + BitVec.ofNat 64 f.off = x + BitVec.ofInt 64 k.toInt := by
  rw [hx, hk, BitVec.ofInt_natCast]

/-- Slot `g` (offset `0`): `kstep` drops the zero displacement. -/
theorem slot_eq0 {r x : BitVec 64} (hx : x = r - 120#64) :
    r - 120#64 + BitVec.ofNat 64 SF.g.off = x := by
  rw [hx, show SF.g.off = 0 from rfl]; exact BitVec.add_zero _

/-- Frame slot `f` at `kstep`'s address `rsp + disp`. -/
theorem fr_load' (h : m =⋆ Body P s fr) {x : BitVec 64} (hx : x = P.r - 120#64) (f : SF)
    {k : Int64} (hk : k.toInt = (f.off : Int)) :
    m =⋆ Eq ((Int.toBytes 8 (fr f)).At (x + BitVec.ofInt 64 k.toInt)) ⋆
      ((frameR P.r).rest fr f ⋆ rest P s fr 0) :=
  slot_eq hx f hk ▸ fr_load h f

theorem ret_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 P.ra.toBitVec.toInt).At P.r) ⋆ F :=
  ⟨_, body_get h 1 (by decide)⟩

theorem args_get (h : m =⋆ Body P s fr) : m =⋆ ArgCells P ⋆ rest P s fr 2 :=
  body_get h 2 (by decide)

theorem ng_get (h : m =⋆ Body P s fr) : m =⋆ NgPtrs P ⋆ rest P s fr 9 :=
  body_get h 9 (by decide)

/-! ### Stores -/

theorem wp_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) (v : Int) :
    m.storeInt (cellAddr 4 P.pW i) 4 v =⋆ Body P { s with workperm := upd s.workperm i v } fr := by
  rw [body_focus _ _ _ 5 (by decide), rest_wp]
  exact Track3.Refine.CellsAt.store (body_get h 5 (by decide)) hi v

theorem bucket_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n + 2) (v : Int) :
    m.storeInt (cellAddr 4 P.pB i) 4 v =⋆ Body P { s with bucket := upd s.bucket i v } fr := by
  rw [body_focus _ _ _ 6 (by decide), rest_bucket]
  exact Track3.Refine.CellsAt.store (body_get h 6 (by decide)) hi v

theorem ws_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.M) (x : BitVec 64) :
    m.storeInt (cellAddr 8 P.pS i) 8 x.toInt =⋆ Body P { s with ws := upd s.ws i x } fr := by
  rw [body_focus _ _ _ 7 (by decide), rest_ws]
  have := Track3.Refine.CellsAt.store (body_get h 7 (by decide)) hi x.toInt
  rw [upd_wd] at this; exact this

theorem fr_store (h : m =⋆ Body P s fr) (f : SF) (v : Int) :
    m.storeInt (P.r - 120#64 + BitVec.ofNat 64 f.off) 8 v =⋆ Body P s (setF fr f v) := by
  rw [body_focus _ _ _ 0 (by decide), rest_fr _ _ fr]
  exact (frameR P.r).store (body_get h 0 (by decide)) f v

/-- A store into frame slot `f` at `kstep`'s address `rsp + disp`. -/
theorem fr_store' (h : m =⋆ Body P s fr) {x : BitVec 64} (hx : x = P.r - 120#64) (f : SF)
    {k : Int64} (hk : k.toInt = (f.off : Int)) (v : Int) :
    m.storeInt (x + BitVec.ofInt 64 k.toInt) 8 v =⋆ Body P s (setF fr f v) :=
  slot_eq hx f hk ▸ fr_store h f v

end Focus

/-! ## The machine at a program point -/

/-- The frame's constant slots from the end of the prologue on (`T_G` .. `T_WS` but `T_NNT`, and
the saved registers, which hold `t`'s). -/
structure FrFix (t : MachineData) (P : TP) (fr : SF → Int) : Prop where
  g : fr .g = P.g.toInt
  m : fr .m = (P.M : Int)
  lev : fr .lev = (P.level : Int)
  lab : fr .lab = P.pl.toInt
  ptn : fr .ptn = P.pp.toInt
  wp : fr .wp = (ptrI P.pW)
  ws : fr .ws = (ptrI P.pS)
  r15 : fr .r15 = t.regs.r15.toBitVec.toInt
  r14 : fr .r14 = t.regs.r14.toBitVec.toInt
  r13 : fr .r13 = t.regs.r13.toBitVec.toInt
  r12 : fr .r12 = t.regs.r12.toBitVec.toInt
  rbp : fr .rbp = t.regs.rbp.toBitVec.toInt
  rbx : fr .rbx = t.regs.rbx.toBitVec.toInt

/-- `T_NNT` and `T_WPC`, written at `.Ltc_Iinit`: `nnt` and `workperm + 4 nnt`. -/
structure FrNnt (P : TP) (fr : SF → Int) (nnt : Nat) : Prop where
  cnt : fr .nnt = (nnt : Int)
  wpc : fr .wpc = (P.pW + BitVec.ofNat 64 (4 * nnt)).toInt

/-- Before the prologue (the guard's fast exit, H, F): `rsp` at the return address, `df` clear,
read-only memory unchanged, the callee-saved registers `t`'s, the body (any frame contents). -/
structure AtE (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) : Prop where
  rsp : d.regs.rsp.toBitVec = P.r
  df : d.df = false
  rom : d.rom = t.rom
  mem : d.dmem =⋆ Body P s fr
  saved : SavedRegs t d

/-- In the body (from the end of the prologue on): `rsp` at the frame, `df` clear, read-only
memory unchanged, the body holding `s` and `fr`, the constant slots. -/
structure At (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) : Prop where
  rsp : d.regs.rsp.toBitVec = P.r - 120#64
  df : d.df = false
  rom : d.rom = t.rom
  mem : d.dmem =⋆ Body P s fr
  fix : FrFix t P fr

/-- After the `ret` (H, F, or the epilogue): at the return address with `rsp` above it, the
callee-saved registers restored, `eax = res`, the body with some work-array contents and frame. -/
structure Done (t : MachineData) (P : TP) (res : Nat) (st : MachineState) : Prop where
  pc : st.pc = P.ra
  rsp : st.data.regs.rsp.toBitVec = P.r + 8#64
  df : st.data.df = false
  rom : st.data.rom = t.rom
  saved : SavedRegs t st.data
  rax : st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 res
  mem : ∃ s fr, st.data.dmem =⋆ Body P s fr

/-! ## Register maps (TA-asm.md §2), one per loop head -/

/-- The entry registers the fast path reads (H, F, the prologue): `rdi` g, `rsi` lab, `rdx` ptn,
`ecx` level, `r8d` tc_level, and the guard's `rax` = n, `r10` = m (sign-extended = zero-extended,
both `< 2^31`). -/
structure MapE (P : TP) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = P.g
  rsi : d.regs.rsi.toBitVec = P.pl
  rdx : d.regs.rdx.toBitVec = P.pp
  rcx : d.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  r8 : d.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.tcLevel
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 P.n
  r10 : d.regs.r10.toBitVec = BitVec.ofNat 64 P.M

/-- `.Ltc_S`, `.Ltc_Sscan`, `.Ltc_S_next`: `rax` i, `rbp` nnt, `r9` n, `r13` ptn, `ecx` level,
`r14` workperm, `r15` bucket, `r12` lab. -/
structure MapS (P : TP) (i nnt : Nat) (d : MachineData) : Prop where
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 i
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 nnt
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 P.n
  r13 : d.regs.r13.toBitVec = P.pp
  rcx : d.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  r14 : d.regs.r14.toBitVec = P.pW
  r15 : d.regs.r15.toBitVec = P.pB
  r12 : d.regs.r12.toBitVec = P.pl

/-- `.Ltc_I`: `rax` i, `rbp` nnt, `r11` wpc = workperm + 4 nnt, `r12` lab, `r14` workperm,
`r15` bucket. -/
structure MapI (P : TP) (i nnt : Nat) (d : MachineData) : Prop where
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 i
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 nnt
  r11 : d.regs.r11.toBitVec = P.pW + BitVec.ofNat 64 (4 * nnt)
  r12 : d.regs.r12.toBitVec = P.pl
  r14 : d.regs.r14.toBitVec = P.pW
  r15 : d.regs.r15.toBitVec = P.pB

/-- `.Ltc_R`: `rbx` v2, `r15` bucket (the rest from the frame). -/
structure MapR (P : TP) (v2 : Nat) (d : MachineData) : Prop where
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB

/-- `.Ltc_P` for the cell `{a, b}` (`a = lab[s]`, `b = lab[s+1]`): `rcx` v1, `rdx` c2,
`rsi` mask(a), `rdi` g + 8 (a >> 6), `r8` mask(b), `r9` g + 8 (b >> 6), `r11` wpc, `rbp` m,
`rbx` v2, `r15` bucket. -/
structure MapP (P : TP) (nnt a b v2 v1 : Nat) (c2 : Int) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 v1
  rdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 c2
  rsi : d.regs.rsi.toBitVec = bit a
  rdi : d.regs.rdi.toBitVec = P.g + BitVec.ofNat 64 (8 * (a / 64))
  r8 : d.regs.r8.toBitVec = bit b
  r9 : d.regs.r9.toBitVec = P.g + BitVec.ofNat 64 (8 * (b / 64))
  r11 : d.regs.r11.toBitVec = P.pW + BitVec.ofNat 64 (4 * nnt)
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 P.M
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB

/-- The registers W1 .. W3 share: `rax` s, `r11` level (zero-extended, from `T_LEV`), `r12` lab,
`r13` ptn, `rdx` c2 = 0, `rbx` v2, `r15` bucket. -/
structure MapWc (P : TP) (st v2 : Nat) (d : MachineData) : Prop where
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 st
  r11 : d.regs.r11.toBitVec = BitVec.ofNat 64 P.level
  r12 : d.regs.r12.toBitVec = P.pl
  r13 : d.regs.r13.toBitVec = P.pp
  rdx : d.regs.rdx.toBitVec = 0#64
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB

/-- `.Ltc_W1`: `MapWc`, `rsi` j, `rdi` wlo, `r8` whi. -/
structure MapW1 (P : TP) (st v2 j lo hi : Nat) (d : MachineData) : Prop where
  c : MapWc P st v2 d
  rsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 j
  rdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 lo
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 hi

/-- `.Ltc_W2`: `MapWc`, `r9` w, `rdi` wlo, `r8` whi, `r10` workset. -/
structure MapW2 (P : TP) (st v2 w lo hi : Nat) (d : MachineData) : Prop where
  c : MapWc P st v2 d
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 w
  rdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 lo
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 hi
  r10 : d.regs.r10.toBitVec = P.pS

/-- `.Ltc_W3`: `MapWc`, `rsi` j, `rdi` wlo, `r8` whi, `r10` workset. -/
structure MapW3 (P : TP) (st v2 j lo hi : Nat) (d : MachineData) : Prop where
  c : MapWc P st v2 d
  rsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 j
  rdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 lo
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 hi
  r10 : d.regs.r10.toBitVec = P.pS

/-- `.Ltc_W4`: `rcx` v1, `rdx` c2, `rdi` wlo, `r8` whi, `r11` wpc, `r12` workset, `rbp` m,
`rbx` v2, `r15` bucket. -/
structure MapW4 (P : TP) (nnt lo hi v2 v1 : Nat) (c2 : Int) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 v1
  rdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 c2
  rdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 lo
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 hi
  r11 : d.regs.r11.toBitVec = P.pW + BitVec.ofNat 64 (4 * nnt)
  r12 : d.regs.r12.toBitVec = P.pS
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 P.M
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 v2
  r15 : d.regs.r15.toBitVec = P.pB

/-- `.Ltc_W5` for row `r`: `MapW4`, `rax` gp = g + 8 m r, `rsi` w, `r9` s1, `r10` s2. -/
structure MapW5 (P : TP) (nnt lo hi v2 v1 : Nat) (c2 : Int) (r w : Nat) (s1 s2 : BitVec 64)
    (d : MachineData) : Prop where
  w4 : MapW4 P nnt lo hi v2 v1 c2 d
  rax : d.regs.rax.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * r))
  rsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 w
  r9 : d.regs.r9.toBitVec = s1
  r10 : d.regs.r10.toBitVec = s2

/-- `.Ltc_A`: `rcx` i, `rax` v1, `rdx` best (sign-extended), `rsi` nnt, `r15` bucket. -/
structure MapA (P : TP) (nnt i v1 : Nat) (best : Int) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 i
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 v1
  rdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 best
  rsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 nnt
  r15 : d.regs.r15.toBitVec = P.pB

end Track3.Targetcell
