import Track4.Fn.T3Refine.T3Prog
import Track4.Fn.T3Refine.StateLib
import Track4.Fn.T3Refine.PlumbDefs
import Track4.Fn.T3Refine.Model

/-!
# `t3_refine`'s state relation (Tier A)

The memory and registers of `t3_refine` (`track3/asm/t3.s`, literal program `t3Prog`) between
its prologue and its epilogue, against P1's model (`Model.lean`: `Par`, `St`):

* `TP`: the parameters of one call (entry `rsp` `r`, the return address, the pointers, the
  graph words, the two 8-byte stack words holding `m` and `n`, and `Other`, everything else);
* `SF`, `frameR`: the 23 eight-byte slots from `r - 184` (A1's `S_*` offsets, then the six saved
  registers);
* `items`/`Body P s fr`: memory, the model state `s : St` in the arrays, `fr` in the frame; the
  `*_load`/`*_store` lemmas focus one component in the form `kstep` consumes;
* `At t P s fr d`: `rsp`, `df`, `rom`, `Body`, and the frame's constant slots (`FrFix`);
  `Loc s fr`: the slots of `longcode`, `hint`, `maxpos` hold `s`'s;
* `MapT`, `MapN`: A1's register maps (Map T; Map N with the counting mode `ModeRegs`);
* `Glob`, `Scr`: the facts about `s` the machine code needs (ranges); see the segment statements
  (`Segs.lean`) for who provides which.

Program points are directive indices of `t3Prog` (`t3Prog.toExecutable.addrOf k`); a label
directive has size `0`, and a jump to a label lands at the label's index (`L k` below).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-! ## Program points (directive indices of `t3Prog`) -/

/-- The directive indices of A1's labels and of the other segment boundaries. -/
abbrev kPush : Nat := 9          -- first `pushq` (after the guard)
abbrev kInit : Nat := 39         -- `.Linit` (head: rax cell1, rdx prev)
abbrev kInitS : Nat := 41       -- `.Linit_s` (A4L: singleton run, head: rax cell1 < n)
abbrev kInitScan : Nat := 48     -- `.Linit_ns` (A4L: `rcx = cell1`, then the bottom-tested `.Linit_scan` at 51)
abbrev kInitCell : Nat := 54     -- the cellend store after the scan (A4L: `.Linit_cell` gone; singletons skipped by `.Linit_s`)
abbrev kInitNext : Nat := 60     -- `.Linit_next`
abbrev kInitDone : Nat := 63     -- `.Linit_done`
abbrev kMain : Nat := 68         -- `.Lmain` (head)
abbrev kCall1 : Nat := 82        -- `call nextelement(active, m, hint)`
abbrev kRet1 : Nat := 83         -- return address of the first call
abbrev kCall2 : Nat := 88        -- `call nextelement(active, m, -1)`
abbrev kRet2 : Nat := 89         -- return address of the second call
abbrev kFound : Nat := 91        -- `.Lfound`
abbrev kPicked : Nat := 93       -- `.Lpicked`
abbrev kSplit2 : Nat := 104      -- the `ptn[split1]` test (rsi = rdx = split1; CT3: no `.Lsplit2` loop)
abbrev kSplit2Done : Nat := 117  -- `.Lsplit2_done`
abbrev kT : Nat := 126           -- region T's first instruction (`movslq (%r12,%rdx,4), %rdi`)
abbrev kTCell : Nat := 131       -- `.Lt_cell` (head: r8 cell1, r11 prev)
abbrev kNt : Nat := 229          -- `.Lnt`
abbrev kNCell : Nat := 310       -- `.Ln_cell` (head: r8 cell1, r11 prev)
abbrev kNDone : Nat := 567       -- `.Ln_done`
abbrev kFinish : Nat := 572      -- `.Lfinish`
abbrev kOld : Nat := 592         -- `.Lold` (`jmp 0x407d10`)

/-! ## Parameters -/

/-- The fixed parameters of one call. `r` is the entry `rsp` (the return address's slot);
`vM`, `vN` the 8-byte stack words of the `int` arguments `m` (`r + 24`) and `n` (`r + 32`);
`pW`, `pS`, `pB` naugraph.c's `workperm`, `workset`, `bucket`. `Other`: the rest of memory
(the caller's frame, the heap, the rest of naugraph.c's `.bss`, the unused tails of the work
blocks, the stack below `r - 192`). -/
structure TP where
  n : Nat
  M : Nat
  level : Nat
  r : BitVec 64
  ra : Int64
  g : BitVec 64
  gw : Nat → BitVec 64
  pl : BitVec 64
  pp : BitVec 64
  pnc : BitVec 64
  pcnt : BitVec 64
  pact : BitVec 64
  pcode : BitVec 64
  pW : BitVec 64
  pS : BitVec 64
  pB : BitVec 64
  vM : BitVec 64
  vN : BitVec 64
  Other : Mem 64 → Prop

/-- The model's read-only inputs. -/
def TP.par (P : TP) : Par := ⟨P.n, P.M, (P.level : Int), P.gw⟩

@[simp] theorem TP.par_n (P : TP) : P.par.n = P.n := rfl
@[simp] theorem TP.par_m (P : TP) : P.par.m = P.M := rfl
@[simp] theorem TP.par_level (P : TP) : P.par.level = (P.level : Int) := rfl
@[simp] theorem TP.par_g (P : TP) : P.par.g = P.gw := rfl

/-- The run's fixed facts (RefinePre's bounds, the stack words of `m` and `n`). -/
structure Fx (P : TP) : Prop where
  n0 : 0 < P.n
  nlt : P.n < 1073741824
  nM : P.n ≤ 64 * P.M
  M0 : 0 < P.M
  Mlt : P.M < 33554432
  levlt : P.level < 2147483648
  vM : P.vM.setWidth 32 = BitVec.ofNat 32 P.M
  vN : P.vN.setWidth 32 = BitVec.ofNat 32 P.n
  /-- The entry `rsp` is `8` mod `16` (so `rsp` is 16-aligned at the calls). -/
  al : P.r.toNat % 16 = 8

/-! ## The frame -/

/-- The 8-byte slots below the return address, by A1's offsets from the body's `rsp`
(`r - 184`): `S_PNC` .. `S_MODE`, then the saved `r15` .. `rbx`. -/
inductive SF where
  | pnc | lc | hint | maxpos | m | stride | ws | bucket | wp | g | ptn | lev | n
  | cell1 | next | maxcell | mode | r15 | r14 | r13 | r12 | rbp | rbx
  deriving DecidableEq, Repr

namespace SF

/-- The slot's offset from the body's `rsp`. -/
def off : SF → Nat
  | pnc => 0 | lc => 8 | hint => 16 | maxpos => 24 | m => 32 | stride => 40 | ws => 48
  | bucket => 56 | wp => 64 | g => 72 | ptn => 80 | lev => 88 | n => 96 | cell1 => 104
  | next => 112 | maxcell => 120 | mode => 128 | r15 => 136 | r14 => 144 | r13 => 152
  | r12 => 160 | rbp => 168 | rbx => 176

/-- The slots in address order. -/
def all : List SF :=
  [pnc, lc, hint, maxpos, m, stride, ws, bucket, wp, g, ptn, lev, n, cell1, next, maxcell, mode,
   r15, r14, r13, r12, rbp, rbx]

theorem mem_all (f : SF) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end SF

/-- The frame below the entry `rsp` `r`: slot `f` (8 bytes) at `r - 184 + f.off`. -/
def frameR (r : BitVec 64) : Region SF where
  all := SF.all
  width := fun _ => 8
  addr f := r - 184#64 + BitVec.ofNat 64 f.off
  nodup := SF.nodup_all
  complete := SF.mem_all

/-! ## The body's memory -/

/-- Setwords as the values of `CellsAt 8` (`rfl`-equal to track 4's `words`). -/
def wd (ws : Nat → BitVec 64) : Nat → Int := fun i => (ws i).toInt

/-- A pointer as a stored value (`rfl`-equal to `NautyState.ptr`). -/
abbrev ptrI (p : BitVec 64) : Int := (p.toNat : Int)

/-- The stack arguments above the return address: `active`, `code` (pointers), and the
8-byte words holding `m` and `n` (`rfl`-equal in shape to `RefineC.StackArgs` once its
`StackInt`s are opened). -/
def ArgCells (P : TP) : Mem 64 → Prop :=
  cell 8 (P.r + 8#64) (ptrI P.pact) ⋆ cell 8 (P.r + 16#64) (ptrI P.pcode) ⋆
    cell 8 (P.r + 24#64) P.vM.toInt ⋆ cell 8 (P.r + 32#64) P.vN.toInt

/-- naugraph.c's three work-block pointers (`bucket` `0x4303a8`, `workperm` `0x4303b8`,
`workset` `0x4303c8`), read by the prologue. -/
def NgPtrs (P : TP) : Mem 64 → Prop :=
  cell 8 0x4303a8#64 (ptrI P.pB) ⋆ cell 8 0x4303b8#64 (ptrI P.pW) ⋆ cell 8 0x4303c8#64 (ptrI P.pS)

/-- The components of the body's memory, with `code` the cell `*code` (owned until the end). -/
def itemsC (P : TP) (s : St) (fr : SF → Int) (code : Mem 64 → Prop) : List (Mem 64 → Prop) :=
  [Owned 8 (P.r - 192#64),                     -- 0: nextelement's return-address slot
   (frameR P.r).At fr,                         -- 1: the frame
   RetCell P.ra P.r,                           -- 2: the return address
   ArgCells P,                                 -- 3: the stack arguments
   code,                                       -- 4: `*code`
   CellsAt 4 P.pl s.lab P.n,                   -- 5: `lab`
   CellsAt 4 P.pp s.ptn P.n,                   -- 6: `ptn`
   cell 4 P.pnc s.numcells,                    -- 7: `*numcells`
   CellsAt 4 P.pcnt s.count P.n,               -- 8: `count`
   CellsAt 8 P.pact (wd s.active) P.M,         -- 9: `active`
   CellsAt 8 P.pS (wd s.ws) P.M,               -- 10: `workset`
   CellsAt 4 P.pW s.workperm P.n,              -- 11: `workperm`
   CellsAt 4 P.pB s.bucket (P.n + 2),          -- 12: `bucket`
   CellsAt 8 P.g (wd P.gw) (P.M * P.n),        -- 13: the graph
   NgPtrs P,                                   -- 14: naugraph.c's block pointers
   P.Other]                                    -- 15: everything else

/-- The body's components (`*code` owned). -/
abbrev items (P : TP) (s : St) (fr : SF → Int) : List (Mem 64 → Prop) :=
  itemsC P s fr (Owned 4 P.pcode)

/-- `t3_refine`'s memory in its body. -/
def Body (P : TP) (s : St) (fr : SF → Int) : Mem 64 → Prop := sepList (items P s fr)

/-- The body without nextelement's slot (what a `call` leaves behind its return address). -/
def BodyC (P : TP) (s : St) (fr : SF → Int) : Mem 64 → Prop := sepList ((items P s fr).drop 1)

theorem body_eq_C (P : TP) (s : St) (fr : SF → Int) :
    Body P s fr = Owned 8 (P.r - 192#64) ⋆ BodyC P s fr := rfl

/-- The body at the end, `*code` holding `code`. -/
def BodyF (P : TP) (s : St) (fr : SF → Int) (code : Int) : Mem 64 → Prop :=
  sepList (itemsC P s fr (cell 4 P.pcode code))

/-! ## Focusing a component -/

theorem sepList_focus : ∀ (l : List (Mem 64 → Prop)) (i : Nat) (h : i < l.length),
    sepList l = l[i] ⋆ sepList (l.eraseIdx i)
  | [], i, h => absurd h (Nat.not_lt_zero _)
  | p :: l, 0, _ => rfl
  | p :: l, i + 1, h => by
    show (p ⋆ sepList l) = l[i]'(by simp at h; omega) ⋆ (p ⋆ sepList (l.eraseIdx i))
    rw [sepList_focus l i (by simpa using h), sep_comm_l]

/-- The rest of the body once component `i` is split out. -/
def rest (P : TP) (s : St) (fr : SF → Int) (c : Mem 64 → Prop) (i : Nat) : Mem 64 → Prop :=
  sepList ((itemsC P s fr c).eraseIdx i)

theorem bodyC_focus (P : TP) (s : St) (fr : SF → Int) (c : Mem 64 → Prop) (i : Nat) (h : i < 16) :
    sepList (itemsC P s fr c) = (itemsC P s fr c)[i]'(by simp [itemsC]; omega) ⋆ rest P s fr c i :=
  sepList_focus _ i _

section Rest
variable (P : TP) (s : St) (fr : SF → Int) (c : Mem 64 → Prop)

theorem rest_fr (x : SF → Int) : rest P s x c 1 = rest P s fr c 1 := by
  simp only [rest, itemsC, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_code (c' : Mem 64 → Prop) : rest P s fr c' 4 = rest P s fr c 4 := by
  simp only [rest, itemsC, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_lab (x : Nat → Int) : rest P { s with lab := x } fr c 5 = rest P s fr c 5 := by
  simp only [rest, itemsC, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_ptn (x : Nat → Int) : rest P { s with ptn := x } fr c 6 = rest P s fr c 6 := by
  simp only [rest, itemsC, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_nc (x : Int) : rest P { s with numcells := x } fr c 7 = rest P s fr c 7 := by
  simp only [rest, itemsC, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_count (x : Nat → Int) : rest P { s with count := x } fr c 8 = rest P s fr c 8 := by
  simp only [rest, itemsC, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_active (x : Nat → BitVec 64) :
    rest P { s with active := x } fr c 9 = rest P s fr c 9 := by
  simp only [rest, itemsC, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_ws (x : Nat → BitVec 64) : rest P { s with ws := x } fr c 10 = rest P s fr c 10 := by
  simp only [rest, itemsC, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_wp (x : Nat → Int) : rest P { s with workperm := x } fr c 11 = rest P s fr c 11 := by
  simp only [rest, itemsC, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_bucket (x : Nat → Int) : rest P { s with bucket := x } fr c 12 = rest P s fr c 12 := by
  simp only [rest, itemsC, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

end Rest

/-- `Model.upd` is track 4's `upd` (both `fun j => if j = i then v else f j`). -/
theorem upd_eq4 (f : Nat → Int) (i : Nat) (v : Int) : upd f i v = Track4.upd f i v := rfl

theorem upd_wd (ws : Nat → BitVec 64) (i : Nat) (x : BitVec 64) :
    Track4.upd (wd ws) i x.toInt = wd (upd ws i x) := by
  funext w; by_cases h : w = i <;> simp [Track4.upd, upd, wd, h]

section Focus
variable {P : TP} {s : St} {fr : SF → Int} {m : Mem 64}

theorem body_get (h : m =⋆ Body P s fr) (i : Nat) (hi : i < 16) :
    m =⋆ (items P s fr)[i]'(by simp [itemsC]; omega) ⋆ rest P s fr (Owned 4 P.pcode) i := by
  rw [Body, bodyC_focus P s fr _ i hi] at h; exact h

/-! ### Loads -/

theorem lab_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.lab i)).At (cellAddr 4 P.pl i)) ⋆ F :=
  CellsAt.load (body_get h 5 (by decide)) hi

theorem ptn_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.ptn i)).At (cellAddr 4 P.pp i)) ⋆ F :=
  CellsAt.load (body_get h 6 (by decide)) hi

theorem nc_load (h : m =⋆ Body P s fr) :
    m =⋆ Eq ((Int.toBytes 4 s.numcells).At P.pnc) ⋆ rest P s fr (Owned 4 P.pcode) 7 :=
  body_get h 7 (by decide)

theorem count_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.count i)).At (cellAddr 4 P.pcnt i)) ⋆ F :=
  CellsAt.load (body_get h 8 (by decide)) hi

theorem active_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (wd s.active i)).At (cellAddr 8 P.pact i)) ⋆ F :=
  CellsAt.load (vs := wd s.active) (body_get h 9 (by decide)) hi

theorem ws_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (wd s.ws i)).At (cellAddr 8 P.pS i)) ⋆ F :=
  CellsAt.load (vs := wd s.ws) (body_get h 10 (by decide)) hi

theorem wp_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.workperm i)).At (cellAddr 4 P.pW i)) ⋆ F :=
  CellsAt.load (body_get h 11 (by decide)) hi

theorem bucket_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n + 2) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (s.bucket i)).At (cellAddr 4 P.pB i)) ⋆ F :=
  CellsAt.load (body_get h 12 (by decide)) hi

theorem g_load (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.M * P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (wd P.gw i)).At (cellAddr 8 P.g i)) ⋆ F :=
  CellsAt.load (vs := wd P.gw) (body_get h 13 (by decide)) hi

/-- The address `kstep` computes for `disp(%rsp)` is frame slot `f`'s. -/
theorem slot_eq {r x : BitVec 64} (hx : x = r - 184#64) (f : SF) {k : Int64}
    (hk : k.toInt = (f.off : Int)) :
    r - 184#64 + BitVec.ofNat 64 f.off = x + BitVec.ofInt 64 k.toInt := by
  rw [hx, hk, BitVec.ofInt_natCast]

/-- Slot `pnc` (offset `0`): `kstep` drops the zero displacement. -/
theorem slot_eq0 {r x : BitVec 64} (hx : x = r - 184#64) :
    r - 184#64 + BitVec.ofNat 64 SF.pnc.off = x := by
  rw [hx, show SF.pnc.off = 0 from rfl]; exact BitVec.add_zero _

/-- Frame slot `f` (an explicit frame, so that it can be used inside `sym`). -/
theorem fr_load (h : m =⋆ Body P s fr) (f : SF) :
    m =⋆ Eq ((Int.toBytes 8 (fr f)).At (P.r - 184#64 + BitVec.ofNat 64 f.off)) ⋆
      ((frameR P.r).rest fr f ⋆ rest P s fr (Owned 4 P.pcode) 1) :=
  (frameR P.r).load (b := fr) (body_get h 1 (by decide)) f

/-- Frame slot `f` at `kstep`'s address `rsp + disp` (`hx : rsp = r - 184`, `hk` by `rfl`). -/
theorem fr_load' (h : m =⋆ Body P s fr) {x : BitVec 64} (hx : x = P.r - 184#64) (f : SF)
    {k : Int64} (hk : k.toInt = (f.off : Int)) :
    m =⋆ Eq ((Int.toBytes 8 (fr f)).At (x + BitVec.ofInt 64 k.toInt)) ⋆
      ((frameR P.r).rest fr f ⋆ rest P s fr (Owned 4 P.pcode) 1) :=
  slot_eq hx f hk ▸ fr_load h f

theorem ret_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 P.ra.toBitVec.toInt).At P.r) ⋆ F :=
  ⟨_, body_get h 2 (by decide)⟩

/-- The stack arguments, with a frame (the four cells' loads follow by `sep_comm_l` etc.). -/
theorem args_get (h : m =⋆ Body P s fr) : m =⋆ ArgCells P ⋆ rest P s fr (Owned 4 P.pcode) 3 :=
  body_get h 3 (by decide)

theorem act_arg_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pact)).At (P.r + 8#64)) ⋆ F := by
  have := args_get h
  simp only [ArgCells, sep_assoc] at this
  exact ⟨_, this⟩

theorem code_arg_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pcode)).At (P.r + 16#64)) ⋆ F := by
  have := args_get h
  simp only [ArgCells, sep_assoc] at this
  rw [sep_comm_l] at this
  exact ⟨_, this⟩

theorem ng_get (h : m =⋆ Body P s fr) : m =⋆ NgPtrs P ⋆ rest P s fr (Owned 4 P.pcode) 14 :=
  body_get h 14 (by decide)

theorem sep_second {A B R : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ R)) : m =⋆ B ⋆ (A ⋆ R) := by
  rwa [sep_comm_l A] at h

theorem sep_third {A B C R : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ R))) :
    m =⋆ C ⋆ (A ⋆ (B ⋆ R)) := by
  rwa [sep_comm_l B, sep_comm_l A] at h

theorem sep_fourth {A B C D R : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) :
    m =⋆ D ⋆ (A ⋆ (B ⋆ (C ⋆ R))) := by
  rwa [sep_comm_l C, sep_comm_l B, sep_comm_l A] at h

/-- The low 4 bytes of the stack word of `m` (`movslq A_M(%rsp)`). -/
theorem vM_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 P.vM.toInt).At (P.r + 24#64)) ⋆ F := by
  have := args_get h
  simp only [ArgCells] at this
  rw [cell8_split (P.r + 24#64)] at this
  simp only [sep_assoc] at this
  exact ⟨_, sep_third this⟩

/-- The low 4 bytes of the stack word of `n` (`movslq A_N(%rsp)`). -/
theorem vN_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 P.vN.toInt).At (P.r + 32#64)) ⋆ F := by
  have := args_get h
  simp only [ArgCells] at this
  rw [cell8_split (P.r + 32#64)] at this
  simp only [sep_assoc] at this
  exact ⟨_, sep_fourth this⟩

theorem ngB_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pB)).At 0x4303a8#64) ⋆ F := by
  have := ng_get h
  simp only [NgPtrs, sep_assoc] at this
  exact ⟨_, this⟩

theorem ngW_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pW)).At 0x4303b8#64) ⋆ F := by
  have := ng_get h
  simp only [NgPtrs, sep_assoc] at this
  exact ⟨_, sep_second this⟩

theorem ngS_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pS)).At 0x4303c8#64) ⋆ F := by
  have := ng_get h
  simp only [NgPtrs, sep_assoc] at this
  exact ⟨_, sep_third this⟩

/-! ### Stores -/

theorem lab_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) (v : Int) :
    m.storeInt (cellAddr 4 P.pl i) 4 v =⋆ Body P { s with lab := upd s.lab i v } fr := by
  rw [Body, bodyC_focus _ _ _ _ 5 (by decide), rest_lab]
  exact CellsAt.store (body_get h 5 (by decide)) hi v

theorem ptn_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) (v : Int) :
    m.storeInt (cellAddr 4 P.pp i) 4 v =⋆ Body P { s with ptn := upd s.ptn i v } fr := by
  rw [Body, bodyC_focus _ _ _ _ 6 (by decide), rest_ptn]
  exact CellsAt.store (body_get h 6 (by decide)) hi v

theorem nc_store (h : m =⋆ Body P s fr) (v : Int) :
    m.storeInt P.pnc 4 v =⋆ Body P { s with numcells := v } fr := by
  rw [Body, bodyC_focus _ _ _ _ 7 (by decide), rest_nc]
  exact Mem.storeInt_sep _ 4 _ _ m ⟨body_get h 7 (by decide), Int.toBytes_length _ _⟩ v

theorem count_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) (v : Int) :
    m.storeInt (cellAddr 4 P.pcnt i) 4 v =⋆ Body P { s with count := upd s.count i v } fr := by
  rw [Body, bodyC_focus _ _ _ _ 8 (by decide), rest_count]
  exact CellsAt.store (body_get h 8 (by decide)) hi v

theorem active_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.M) (x : BitVec 64) :
    m.storeInt (cellAddr 8 P.pact i) 8 x.toInt =⋆
      Body P { s with active := upd s.active i x } fr := by
  rw [Body, bodyC_focus _ _ _ _ 9 (by decide), rest_active]
  have := CellsAt.store (body_get h 9 (by decide)) hi x.toInt
  rw [upd_wd] at this; exact this

theorem ws_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.M) (x : BitVec 64) :
    m.storeInt (cellAddr 8 P.pS i) 8 x.toInt =⋆ Body P { s with ws := upd s.ws i x } fr := by
  rw [Body, bodyC_focus _ _ _ _ 10 (by decide), rest_ws]
  have := CellsAt.store (body_get h 10 (by decide)) hi x.toInt
  rw [upd_wd] at this; exact this

theorem wp_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n) (v : Int) :
    m.storeInt (cellAddr 4 P.pW i) 4 v =⋆ Body P { s with workperm := upd s.workperm i v } fr := by
  rw [Body, bodyC_focus _ _ _ _ 11 (by decide), rest_wp]
  exact CellsAt.store (body_get h 11 (by decide)) hi v

theorem bucket_store (h : m =⋆ Body P s fr) {i : Nat} (hi : i < P.n + 2) (v : Int) :
    m.storeInt (cellAddr 4 P.pB i) 4 v =⋆ Body P { s with bucket := upd s.bucket i v } fr := by
  rw [Body, bodyC_focus _ _ _ _ 12 (by decide), rest_bucket]
  exact CellsAt.store (body_get h 12 (by decide)) hi v

theorem fr_store (h : m =⋆ Body P s fr) (f : SF) (v : Int) :
    m.storeInt (P.r - 184#64 + BitVec.ofNat 64 f.off) 8 v =⋆ Body P s (setF fr f v) := by
  rw [Body, bodyC_focus _ _ _ _ 1 (by decide), rest_fr _ _ fr]
  exact (frameR P.r).store (body_get h 1 (by decide)) f v

/-- A store into frame slot `f` at `kstep`'s address `rsp + disp`. -/
theorem fr_store' (h : m =⋆ Body P s fr) {x : BitVec 64} (hx : x = P.r - 184#64) (f : SF)
    {k : Int64} (hk : k.toInt = (f.off : Int)) (v : Int) :
    m.storeInt (x + BitVec.ofInt 64 k.toInt) 8 v =⋆ Body P s (setF fr f v) :=
  slot_eq hx f hk ▸ fr_store h f v

/-- A store into frame slot `f` at any address equal to the slot's. -/
theorem fr_store_eq (h : m =⋆ Body P s fr) (f : SF) {a : BitVec 64}
    (ha : P.r - 184#64 + BitVec.ofNat 64 f.off = a) (v : Int) :
    m.storeInt a 8 v =⋆ Body P s (setF fr f v) :=
  ha ▸ fr_store h f v

/-- The final store of `*code`. -/
theorem code_store (h : m =⋆ Body P s fr) (v : Int) :
    m.storeInt P.pcode 4 v =⋆ BodyF P s fr v := by
  have h4 := body_get h 4 (by decide)
  obtain ⟨bs, hl, hm⟩ := Owned.elim h4
  have hs := Mem.storeInt_sep _ 4 _ _ m ⟨hm, hl⟩ v
  rw [BodyF, bodyC_focus _ _ _ _ 4 (by decide), rest_code _ _ _ (Owned 4 P.pcode)]
  exact hs

/-- Frame slot `f` of the final body. -/
theorem frF_load {code : Int} (h : m =⋆ BodyF P s fr code) (f : SF) :
    m =⋆ Eq ((Int.toBytes 8 (fr f)).At (P.r - 184#64 + BitVec.ofNat 64 f.off)) ⋆
      ((frameR P.r).rest fr f ⋆ rest P s fr (cell 4 P.pcode code) 1) := by
  rw [BodyF, bodyC_focus _ _ _ _ 1 (by decide)] at h
  exact (frameR P.r).load (b := fr) h f

/-- The return address in the final body. -/
theorem retF_load {code : Int} (h : m =⋆ BodyF P s fr code) :
    m =⋆ Eq ((Int.toBytes 8 P.ra.toBitVec.toInt).At P.r) ⋆ rest P s fr (cell 4 P.pcode code) 2 := by
  rw [BodyF, bodyC_focus _ _ _ _ 2 (by decide)] at h
  exact h

end Focus

/-- **Naming the memory** after a store: replace the data memory of the current state by a
variable `m` with `m =⋆ Body P s fr` (from a store lemma whose memory term unifies with the
state's). Use `refine gen_body _ _ (fr_store_eq hm .f (by ...) _) fun m1 hm1 => ?_`. -/
theorem gen_body {q : Program} [Kraken.WellFormedLayout q] {Q : MachineState → Prop}
    {P : TP} {s : St} {fr : SF → Int} (d : MachineData) (pc : Int64)
    (hP : d.dmem =⋆ Body P s fr)
    (h : ∀ m : Mem 64, (m =⋆ Body P s fr) →
      Eventually (step1 q.toExecutable) Q ⟨{ d with dmem := m }, pc⟩) :
    Eventually (step1 q.toExecutable) Q ⟨d, pc⟩ := h _ hP

/-! ## The machine at a program point -/

/-- The frame's constant slots (from the end of the prologue on): the saved registers, the
argument copies, `m` and `8 m`, and the three work-block pointers. -/
structure FrFix (t : MachineData) (P : TP) (fr : SF → Int) : Prop where
  pnc : fr .pnc = P.pnc.toInt
  m : fr .m = (P.M : Int)
  stride : fr .stride = (8 * P.M : Nat)
  ws : fr .ws = P.pS.toInt
  bucket : fr .bucket = P.pB.toInt
  wp : fr .wp = P.pW.toInt
  g : fr .g = P.g.toInt
  ptn : fr .ptn = P.pp.toInt
  lev : fr .lev = (P.level : Int)
  n : fr .n = (P.n : Int)
  r15 : fr .r15 = t.regs.r15.toBitVec.toInt
  r14 : fr .r14 = t.regs.r14.toBitVec.toInt
  r13 : fr .r13 = t.regs.r13.toBitVec.toInt
  r12 : fr .r12 = t.regs.r12.toBitVec.toInt
  rbp : fr .rbp = t.regs.rbp.toBitVec.toInt
  rbx : fr .rbx = t.regs.rbx.toBitVec.toInt

/-- The slots the body writes after the prologue (the locals and the nontrivial pass's
scratch). -/
def SF.var : SF → Bool
  | .lc | .hint | .maxpos | .cell1 | .next | .maxcell | .mode => true
  | _ => false

/-- Writing a variable slot keeps the constant slots. -/
theorem FrFix.set {t : MachineData} {P : TP} {fr : SF → Int} (h : FrFix t P fr) (f : SF)
    (hf : f.var = true) (v : Int) : FrFix t P (setF fr f v) := by
  cases f <;> simp [SF.var] at hf <;>
    exact ⟨h.pnc, h.m, h.stride, h.ws, h.bucket, h.wp, h.g, h.ptn, h.lev, h.n, h.r15, h.r14, h.r13,
      h.r12, h.rbp, h.rbx⟩

/-- The slots of the model's locals `longcode`, `hint`, `maxpos` hold `s`'s. -/
structure Loc (s : St) (fr : SF → Int) : Prop where
  lc : fr .lc = (s.longcode : Int)
  hint : fr .hint = s.hint
  maxpos : fr .maxpos = s.maxpos

/-- Everything at a program point of the body but the registers: `rsp` at the frame, `df`
clear, read-only memory unchanged, the body holding `s` and `fr`, the constant slots. -/
structure At (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) : Prop where
  rsp : d.regs.rsp.toBitVec = P.r - 184#64
  df : d.df = false
  rom : d.rom = t.rom
  mem : d.dmem =⋆ Body P s fr
  fix : FrFix t P fr

/-- A1's Map T (init, main loop, trivial pass, finish): `r12` lab, `r13` ptn, `r14` count,
`r15` level (zero-extended), `rbp` n. -/
structure MapT (P : TP) (d : MachineData) : Prop where
  r12 : d.regs.r12.toBitVec = P.pl
  r13 : d.regs.r13.toBitVec = P.pp
  r14 : d.regs.r14.toBitVec = P.pcnt
  r15 : d.regs.r15.toBitVec = BitVec.ofNat 64 P.level
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 P.n

/-- A1's counting-mode registers and `S_MODE` for the splitter `sp` (`ws` the workset):
pair mode, `v1`, `v2` in different words: `rbx = g + 8 (v1 >> 6)`, `r13 = bit v1`,
`r15 = g + 8 (v2 >> 6)`, `rbp = bit v2`, `S_MODE = 1`; window mode, `wn ≠ 1`:
`rbx = g + 8 (wlo + wn)`, `r13 = workset + 8 (wlo + wn)`, `r15 = -wn`, `rbp = 8 M` (the stride;
A4L), `S_MODE = 0`; single-word mode (iteration 12, `t3_rsel`), pair mode with `v1`, `v2` in
one word or window mode with `wn = 1`: `rbx = g + 8 w` (`w` that word), `r13` the mask
(`bit v1 ||| bit v2`, resp. `workset[wlo]`), `rbp = 8 M`, `S_MODE = 2`. -/
def ModeRegs (P : TP) (sp : Spl) (ws : Nat → BitVec 64) (fr : SF → Int) (d : MachineData) : Prop :=
  if sp.pair then
    if sp.v1 / 64 = sp.v2 / 64 then
      fr .mode = 2 ∧ d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * (sp.v1 / 64)) ∧
        d.regs.r13.toBitVec = bit sp.v1 ||| bit sp.v2 ∧
        d.regs.rbp.toBitVec = BitVec.ofNat 64 (8 * P.M)
    else
      fr .mode = 1 ∧ d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * (sp.v1 / 64)) ∧
        d.regs.r13.toBitVec = bit sp.v1 ∧
        d.regs.r15.toBitVec = P.g + BitVec.ofNat 64 (8 * (sp.v2 / 64)) ∧
        d.regs.rbp.toBitVec = bit sp.v2
  else if sp.wn = 1 then
    fr .mode = 2 ∧ d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * sp.wlo) ∧
      d.regs.r13.toBitVec = ws sp.wlo ∧
      d.regs.rbp.toBitVec = BitVec.ofNat 64 (8 * P.M)
  else
    (fr .mode = 0 ∨ fr .mode = 3) ∧ d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * (sp.wlo + sp.wn)) ∧
      d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (sp.wlo + sp.wn)) ∧
      d.regs.r15.toBitVec = -BitVec.ofNat 64 sp.wn ∧
      d.regs.rbp.toBitVec = BitVec.ofNat 64 (8 * P.M)

/-- A1's Map N (the nontrivial pass, `.Lnt_go` to `.Ln_done`): `r12` lab, `r14` count, the
mode registers. -/
structure MapN (P : TP) (sp : Spl) (ws : Nat → BitVec 64) (fr : SF → Int) (d : MachineData) : Prop where
  r12 : d.regs.r12.toBitVec = P.pl
  r14 : d.regs.r14.toBitVec = P.pcnt
  mode : ModeRegs P sp ws fr d

/-- The splitter's facts the count loop needs: `v1`, `v2` vertices, the window inside the
`m` words and nonempty in window mode. -/
structure SpOk (P : TP) (sp : Spl) : Prop where
  v1 : sp.v1 < P.n
  v2 : sp.v2 < P.n
  win : sp.wlo + sp.wn ≤ P.M
  wn : sp.pair = false → 0 < sp.wn

/-! ## Facts about the model state -/

/-- A 32-bit `int` value. -/
def I32 (x : Int) : Prop := -2147483648 ≤ x ∧ x < 2147483648

/-- The global facts about the model state the machine code needs (memory safety of the
reads through `lab`, `hint`, `maxpos`; `ptn` scans ending inside the array; `int`
compares). The fields are those of P2's `inv_glob` (`PureInv.lean`); they are not proved by
the segments: each segment assumes them of its input. `numcells < 2 n` (not `≤ n`: RefinePre's
`numcells` need not be the number of cells). -/
structure Glob (P : TP) (s : St) : Prop where
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  ptn : ∀ i < P.n, 0 ≤ s.ptn i ∧ s.ptn i < 2147483648
  ptnLast : s.ptn (P.n - 1) ≤ P.level
  nc : 0 ≤ s.numcells ∧ s.numcells < 2 * P.n
  hint : 0 ≤ s.hint ∧ s.hint < P.n
  maxpos : 0 ≤ s.maxpos ∧ s.maxpos < P.n

theorem Glob.ptn32 {P : TP} {s : St} (h : Glob P s) : ∀ i < P.n, I32 (s.ptn i) :=
  fun i hi => ⟨by have := (h.ptn i hi).1; omega, (h.ptn i hi).2⟩

/-- The facts about the scratch arrays and `longcode` (`int` values): local, each segment
proves them of its output. -/
structure Scr (P : TP) (s : St) : Prop where
  count : ∀ i < P.n, I32 (s.count i)
  bucket : ∀ i < P.n + 2, I32 (s.bucket i)
  workperm : ∀ i < P.n, I32 (s.workperm i)
  lc : s.longcode < 2147483648

/-- `Body` does not see the locals `hint`, `maxpos`, `longcode`. -/
theorem body_locals (P : TP) (s : St) (fr : SF → Int) (h mp : Int) (lc : Nat) :
    Body P { s with hint := h, maxpos := mp, longcode := lc } fr = Body P s fr := rfl

theorem MapT.congr {P : TP} {d d' : MachineData} (h : MapT P d)
    (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (h14 : d'.regs.r14 = d.regs.r14) (h15 : d'.regs.r15 = d.regs.r15)
    (hbp : d'.regs.rbp = d.regs.rbp) : MapT P d' :=
  ⟨h12 ▸ h.r12, h13 ▸ h.r13, h14 ▸ h.r14, h15 ▸ h.r15, hbp ▸ h.rbp⟩

/-- At a Map-T point with the locals in their slots (the main loop's interface). -/
def AtT (t : MachineData) (P : TP) (s : St) (d : MachineData) : Prop :=
  ∃ fr, At t P s fr d ∧ Loc s fr ∧ MapT P d

/-! ## `cellEnd` -/

/-- The scan `for (j' = j; ptn[j'] > level; ++j')`: with `ptn[n-1] ≤ level` it stops inside the
array, and everything it passed is `> level`. -/
theorem cellEnd_spec (ptn : Nat → Int) (level : Int) (n : Nat) (hlast : ptn (n - 1) ≤ level) :
    ∀ k j, j < n → n - j ≤ k →
      j ≤ cellEnd ptn level k j ∧ cellEnd ptn level k j < n ∧
      ptn (cellEnd ptn level k j) ≤ level ∧
      ∀ i, j ≤ i → i < cellEnd ptn level k j → level < ptn i
  | 0, j, hj, hk => by omega
  | k + 1, j, hj, hk => by
    rw [cellEnd]
    split
    · rename_i hgt
      have hj1 : j + 1 < n := by
        rcases Nat.lt_or_ge (j + 1) n with h | h
        · exact h
        · exfalso; rw [show j = n - 1 by omega] at hgt; omega
      obtain ⟨h1, h2, h3, h4⟩ := cellEnd_spec ptn level n hlast k (j + 1) hj1 (by omega)
      refine ⟨by omega, h2, h3, fun i hi1 hi2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hi1 with h | h
      · subst h; exact hgt
      · exact h4 i (by omega) hi2
    · rename_i hle
      exact ⟨Nat.le_refl _, hj, by omega, fun i hi1 hi2 => by omega⟩

end Track3.Refine
