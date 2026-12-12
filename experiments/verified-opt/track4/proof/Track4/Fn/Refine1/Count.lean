import Track4.Fn.Refine1.Common
import Track4.Fn.Refine1.CountPure

/-!
# One cell's counting phase in `refine1`'s nontrivial pass

From `NtCellIn` (index 134, `0x408a1a`) to `NtCounted` (`L408b6c`, index 220).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt pmin pmax pmult pmin_zero pmax_zero pmult_zero pmin_succ
  pmax_succ pmult_succ pmin_last pmax_last pmult_last pmult_out pmin_le le_pmax pmin_le_pmax pmax_le)
open Hex.GraphIso.Nauty (VSet RefineSt)
set_option maxRecDepth 100000

namespace Track4.Fn.Refine1.Count

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

/-- The whole memory while counting. -/
abbrev W {n : Nat} (E : Env n) (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64)
    (cnt bk : Nat → Int) : Mem 64 → Prop :=
  (frameR E.a).At b ⋆ (Above E ⋆ BodyS E st w (CntScratch E cnt bk))

theorem d8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide
theorem d12 : BitVec.ofInt 64 (Int64.toInt 12) = 12#64 := by decide
theorem d16 : BitVec.ofInt 64 (Int64.toInt 16) = 16#64 := by decide
theorem d24 : BitVec.ofInt 64 (Int64.toInt 24) = 24#64 := by decide
theorem d32 : BitVec.ofInt 64 (Int64.toInt 32) = 32#64 := by decide
theorem d40 : BitVec.ofInt 64 (Int64.toInt 40) = 40#64 := by decide
theorem d64 : BitVec.ofInt 64 (Int64.toInt 64) = 64#64 := by decide
theorem d72 : BitVec.ofInt 64 (Int64.toInt 72) = 72#64 := by decide
theorem d84 : BitVec.ofInt 64 (Int64.toInt 84) = 84#64 := by decide
theorem d100 : BitVec.ofInt 64 (Int64.toInt 100) = 100#64 := by decide
theorem d112 : BitVec.ofInt 64 (Int64.toInt 112) = 112#64 := by decide
theorem d120 : BitVec.ofInt 64 (Int64.toInt 120) = 120#64 := by decide
theorem d128 : BitVec.ofInt 64 (Int64.toInt 128) = 128#64 := by decide
theorem d140 : BitVec.ofInt 64 (Int64.toInt 140) = 140#64 := by decide
theorem d152 : BitVec.ofInt 64 (Int64.toInt 152) = 152#64 := by decide
theorem dm4 : BitVec.ofInt 64 (Int64.toInt (-4)) = -4#64 := by decide
theorem d4 : BitVec.ofInt 64 (Int64.toInt 4) = 4#64 := by decide

set_option hygiene false in
/-- A frame slot's address: `disp(%rsp)` with `rsp = E.a`. -/
macro "saddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [address_size,
  ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64,
  ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, hrsp, d8, d12, d16, d24, d32, d40, d64, d72,
  d84, d100, d112, d120, d128, d140, d152, FrameF.off]; try bv_omega))

theorem ofInt64_bytes (v : Int) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v)) = BitVec.ofInt 64 v :=
  ofInt_ofBytes_toBytes 64 8 rfl v

theorem ofInt32_bytes (v : Int) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v)) = BitVec.ofInt 32 v :=
  ofInt_ofBytes_toBytes 32 4 rfl v

/-- Normalise the values `kstep` leaves (with `zetaDelta`), and the extra facts. -/
syntax "vsimp" "[" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
  Lean.Parser.Tactic.simpLemma),* "]" : tactic
macro_rules
  | `(tactic| vsimp [$ts,*]) => `(tactic| simp (config := { zetaDelta := true }) only
      [FrameF.width, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat_toNat_u64,
       BitVec.ofInt_toInt, words, arrInt, BitVec.ofInt_natCast, setWidth_setWidth32,
       ofInt64_bytes, ofInt32_bytes, $ts,*])

/-! ## Memory -/

/-- The scratch with `bucket`'s cells `Bk` and the caller's memory `Rst`. -/
def Scr {n : Nat} (E : Env n) (cnt : Nat → Int) (Bk Rst : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 4 E.pcnt cnt n ⋆ (naugraphR.At E.nb ⋆ (Bk ⋆
    (DynBlock 4 (E.nb .workpermSz) (E.nb .workperm) ⋆
      (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ Rst)))))

/-- The whole memory with `bucket`'s cells `Bk` and the caller's memory `Rst`. -/
def WB {n : Nat} (E : Env n) (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64)
    (cnt : Nat → Int) (Bk Rst : Mem 64 → Prop) : Mem 64 → Prop :=
  (frameR E.a).At b ⋆ (Above E ⋆ BodyS E st w (Scr E cnt Bk Rst))

theorem W_eq {n : Nat} (E : Env n) (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64)
    (cnt bk : Nat → Int) : W E b st w cnt bk = WB E b st w cnt (CellsAt 4 E.bkp bk E.bkN) E.Rest :=
  rfl

theorem WB_pull {n : Nat} (E : Env n) (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64)
    (cnt : Nat → Int) (X Y Z V : Mem 64 → Prop) :
    WB E b st w cnt (X ⋆ Y) (Z ⋆ V) = X ⋆ (Z ⋆ WB E b st w cnt Y V) := by
  unfold WB BodyS Scr; ac_rfl

theorem W_bk {n : Nat} (E : Env n) (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64)
    (cnt bk : Nat → Int) :
    W E b st w cnt bk = CellsAt 4 E.bkp bk E.bkN ⋆ WB E b st w cnt emp E.Rest := by
  unfold W WB BodyS Scr CntScratch; ac_rfl

def Rc {n : Nat} (E : Env n) (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64)
    (bk : Nat → Int) : Mem 64 → Prop :=
  (frameR E.a).At b ⋆ (Above E ⋆ (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt st.lab) n ⋆
    (CellsAt 4 E.pp (arrInt st.ptn) n ⋆ (cell 4 E.pnc st.numcells ⋆ (cell 8 E.pact w.toInt ⋆
      (naugraphR.At E.nb ⋆ (CellsAt 4 E.bkp bk E.bkN ⋆
        (DynBlock 4 (E.nb .workpermSz) (E.nb .workperm) ⋆
          (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆ (Owned 4 E.pcode ⋆ E.Rest)))))))))))

theorem W_cnt {n : Nat} (E : Env n) (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64)
    (cnt bk : Nat → Int) : W E b st w cnt bk = CellsAt 4 E.pcnt cnt n ⋆ Rc E b st w bk := by
  unfold W Rc BodyS CntScratch; ac_rfl

theorem slot_st {m m' : Mem 64} {F : Mem 64 → Prop} {a x : BitVec 64} {b : FrameF → Int}
    {k : Nat} {v : Int} (hd : m.storeInt x k v = m') (h : m =⋆ (frameR a).At b ⋆ F) (f : FrameF)
    (hk : k = f.width) (hx : x = a + BitVec.ofNat 64 f.off) :
    m' =⋆ (frameR a).At (setF b f v) ⋆ F := by
  subst hd hk hx; exact frame_store h f v

theorem cnt_st {n : Nat} {E : Env n} {b : FrameF → Int} {st : RefineSt n} {w : BitVec 64}
    {cnt bk : Nat → Int} {m m' : Mem 64} {x : BitVec 64} {k : Nat} {v : Int} {i : Nat}
    (hd : m.storeInt x k v = m') (h : m =⋆ W E b st w cnt bk) (hk : k = 4)
    (hx : x = cellAddr 4 E.pcnt i) (hi : i < n) : m' =⋆ W E b st w (upd cnt i v) bk := by
  subst hd hk hx
  rw [W_cnt] at h ⊢
  exact CellsAt.store h hi v

theorem bk_st {n : Nat} {E : Env n} {b : FrameF → Int} {st : RefineSt n} {w : BitVec 64}
    {cnt bk : Nat → Int} {m m' : Mem 64} {x : BitVec 64} {k : Nat} {v : Int} {i : Nat}
    (hd : m.storeInt x k v = m') (h : m =⋆ W E b st w cnt bk) (hk : k = 4)
    (hx : x = cellAddr 4 E.bkp i) (hi : i < E.bkN) : m' =⋆ W E b st w cnt (upd bk i v) := by
  subst hd hk hx
  rw [W_bk] at h ⊢
  exact CellsAt.store h hi v

theorem bk_ld {n : Nat} {E : Env n} {b : FrameF → Int} {st : RefineSt n} {w : BitVec 64}
    {cnt bk : Nat → Int} {m : Mem 64} (h : m =⋆ W E b st w cnt bk) {i : Nat} (hi : i < E.bkN) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (bk i)).At (cellAddr 4 E.bkp i)) ⋆ F := by
  rw [W_bk] at h
  exact CellsAt.load h hi

theorem lab_ld {n : Nat} {E : Env n} {b : FrameF → Int} {st : RefineSt n} {w : BitVec 64}
    {cnt bk : Nat → Int} {m : Mem 64} (h : m =⋆ W E b st w cnt bk) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt st.lab i)).At (cellAddr 4 E.pl i)) ⋆ F := by
  unfold W BodyS at h
  rw [sep_comm_l (CellsAt 8 E.g (words E.gw) n), sep_comm_l (Above E),
    sep_comm_l ((frameR E.a).At b)] at h
  exact CellsAt.load h hi

theorem g_ld {n : Nat} {E : Env n} {b : FrameF → Int} {st : RefineSt n} {w : BitVec 64}
    {cnt bk : Nat → Int} {m : Mem 64} (h : m =⋆ W E b st w cnt bk) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words E.gw i)).At (cellAddr 8 E.g i)) ⋆ F := by
  unfold W BodyS at h
  rw [sep_comm_l (Above E), sep_comm_l ((frameR E.a).At b)] at h
  exact CellsAt.load h hi

theorem sib_nat (base : BitVec 64) (L k : Nat) :
    base + BitVec.ofNat 64 L * BitVec.ofInt 64 (k : Int) = cellAddr k base L := by
  rw [BitVec.ofInt_natCast, ← BitVec.ofNat_mul, cellAddr, Nat.mul_comm]

theorem abs_st {m m' : Mem 64} {x x' : BitVec 64} {k : Nat} {v : Int} {bs : List UInt8}
    {F : Mem 64 → Prop} {B : BitVec 64} {N : Nat} (hd : m.storeInt x k v = m')
    (habs : Absent B N m) (h : m =⋆ Eq (bs.At x') ⋆ F) (hl : bs.length = k) (hx : x = x') :
    Absent B N m' := by
  subst hd hx; exact habs.store h hl v

theorem cnt_ld {n : Nat} {E : Env n} {b : FrameF → Int} {st : RefineSt n} {w : BitVec 64}
    {cnt bk : Nat → Int} {m : Mem 64} (h : m =⋆ W E b st w cnt bk) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (cnt i)).At (cellAddr 4 E.pcnt i)) ⋆ F := by
  rw [W_cnt] at h
  exact CellsAt.load h hi

/-- The count of a vertex: `popcnt(workset0 & g[v])`. -/
theorem count_val {n : Nat} (E : Env n) (hok : E.Ok) {x : BitVec 64} {ws : VSet n}
    (hx : SetRep (fun _ => x) 1 ws) {v : Nat} (hv : v < n) :
    (x &&& E.gw v).cpop = BitVec.ofNat 64 (ws.cardInter E.ctx.g[v]!) := by
  have h2 : SetRep (fun _ => E.gw v) 1 E.ctx.g[v]! := by
    have := setRep_one (hok.rows v hv); simpa using this
  have hle := cardInter_le ws E.ctx.g[v]!
  have := hok.n64
  apply BitVec.eq_of_toNat_eq
  rw [cpop_and hx h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Forget the values of all `let`s in the context (`kstep` leaves large ones). -/
elab "clear_lets" : tactic => do
  let mut fuel := 1000
  while fuel > 0 do
    fuel := fuel - 1
    let g ← Lean.Elab.Tactic.getMainGoal
    let some f ← g.withContext do
        let lctx ← Lean.getLCtx
        return lctx.foldl (init := none) fun acc d =>
          if acc.isNone && d.isLet && !d.isImplementationDetail then some d.fvarId else acc
      | break
    let g' ← g.clearValue f
    Lean.Elab.Tactic.replaceMainGoal [g']

/-! ## Bucket windows -/

/-- `bk` with the cells `[lo, lo + M)` zeroed. -/
def zeroed (bk : Nat → Int) (lo M : Nat) : Nat → Int :=
  fun v => if lo ≤ v ∧ v < lo + M then 0 else bk v

theorem cells_split (a : BitVec 64) (bk : Nat → Int) {lo M N : Nat} (h : lo + M ≤ N) :
    CellsAt 4 a bk N = CellsAt 4 (cellAddr 4 a lo) (fun x => bk (lo + x)) M ⋆
      (CellsAt 4 a bk lo ⋆
        CellsAt 4 (cellAddr 4 a (lo + M)) (fun x => bk (lo + M + x)) (N - (lo + M))) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = lo + (M + r) := ⟨N - (lo + M), by omega⟩
  rw [show lo + (M + r) - (lo + M) = r by omega, CellsAt.append, CellsAt.append 4 _ _ M]
  have e2 : cellAddr 4 (cellAddr 4 a lo) M = cellAddr 4 a (lo + M) := by
    simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e2, sep_comm_l]
  simp only [Nat.add_assoc]

theorem cells_zeroed (a : BitVec 64) (bk : Nat → Int) {lo M N : Nat} (h : lo + M ≤ N) :
    CellsAt 4 (cellAddr 4 a lo) (fun _ => 0) M ⋆
      (CellsAt 4 a bk lo ⋆
        CellsAt 4 (cellAddr 4 a (lo + M)) (fun x => bk (lo + M + x)) (N - (lo + M))) =
      CellsAt 4 a (zeroed bk lo M) N := by
  rw [cells_split a (zeroed bk lo M) h,
    CellsAt.congr (n := M) (vs := fun x => zeroed bk lo M (lo + x)) (ws := fun _ => 0)
      (fun i hi => by simp only [zeroed]; rw [if_pos (by omega)]),
    CellsAt.congr (n := lo) (vs := zeroed bk lo M) (ws := bk)
      (fun i hi => by simp only [zeroed]; rw [if_neg (by omega)]),
    CellsAt.congr (n := N - (lo + M)) (vs := fun x => zeroed bk lo M (lo + M + x))
      (ws := fun x => bk (lo + M + x)) (fun i hi => by simp only [zeroed]; rw [if_neg (by omega)])]

/-- The memory at a `call memset` zeroing `bucket[lo, lo + M)`: the return address below the
frame (the 8 bytes `E.Rest` starts with), the cells, the rest. -/
def CallMem {n : Nat} (E : Env n) (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64)
    (cnt bk : Nat → Int) (X : Mem 64 → Prop) (lo M : Nat) (ra : Int64) : Mem 64 → Prop :=
  RetCell ra (E.a - 8#64) ⋆ (CellsAt 4 (cellAddr 4 E.bkp lo) (fun x => bk (lo + x)) M ⋆
    WB E b st w cnt (CellsAt 4 E.bkp bk lo ⋆
      CellsAt 4 (cellAddr 4 E.bkp (lo + M)) (fun x => bk (lo + M + x)) (E.bkN - (lo + M))) X)

theorem W_split {n : Nat} {E : Env n} {X : Mem 64 → Prop} (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X)
    (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64) (cnt bk : Nat → Int) {lo M : Nat}
    (h : lo + M ≤ E.bkN) :
    W E b st w cnt bk = Owned 8 (E.a - 8#64) ⋆
      (CellsAt 4 (cellAddr 4 E.bkp lo) (fun x => bk (lo + x)) M ⋆
        WB E b st w cnt (CellsAt 4 E.bkp bk lo ⋆
          CellsAt 4 (cellAddr 4 E.bkp (lo + M)) (fun x => bk (lo + M + x)) (E.bkN - (lo + M))) X) := by
  rw [W_eq, hR, cells_split _ _ h, WB_pull, sep_comm_l]

theorem W_join {n : Nat} {E : Env n} {X : Mem 64 → Prop} (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X)
    (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64) (cnt bk : Nat → Int) {lo M : Nat}
    (h : lo + M ≤ E.bkN) :
    Owned 8 (E.a - 8#64) ⋆ (CellsAt 4 (cellAddr 4 E.bkp lo) (fun _ => 0) M ⋆
        WB E b st w cnt (CellsAt 4 E.bkp bk lo ⋆
          CellsAt 4 (cellAddr 4 E.bkp (lo + M)) (fun x => bk (lo + M + x)) (E.bkN - (lo + M))) X) =
      W E b st w cnt (zeroed bk lo M) := by
  rw [W_eq, hR, ← cells_zeroed _ _ h, WB_pull, sep_comm_l]

/-- **`memset` of a window of `bucket`, in the dense image.** At `memset`'s entry, from a
`call` whose return address `ra` sits in the 8 bytes below the frame: back at `ra`, with
`bucket[lo, lo + M)` zeroed, the stack pointer back at the frame, `df`, read-only memory, an
`Absent` fact and the callee-saved registers kept. -/
theorem memset_window {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.a.toNat % 16 = 0)
    (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64) (cnt bk : Nat → Int) (lo M : Nat)
    (ra : Int64) (s : MachineData) (hlo : lo + M ≤ E.bkN)
    (hrsp : s.regs.rsp.toBitVec = E.a - 8#64) (hdf : s.df = false)
    (habs : Absent bitTbl 512 s.dmem) (hmem : s.dmem =⋆ CallMem E b st w cnt bk X lo M ra)
    (hrdi : s.regs.rdi.toBitVec = cellAddr 4 E.bkp lo)
    (hrsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8) (hrdx : s.regs.rdx.toBitVec.toNat = 4 * M) (hM : 4 * M ≤ 2 ^ 64) :
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = ra ∧ st'.data.regs.rsp.toBitVec = E.a ∧ st'.data.df = false ∧
        st'.data.rom = s.rom ∧ Absent bitTbl 512 st'.data.dmem ∧ SysV.SavedRegs s st'.data ∧
        st'.data.dmem =⋆ W E b st w cnt (zeroed bk lo M))
      ⟨s, (letI := chunk004_WF; chunk004.toExecutable.addrOf 0)⟩ := by
  have hcall : SysV.Call 0 (CellsAt 4 (cellAddr 4 E.bkp lo) (fun x => bk (lo + x)) M ⋆
      WB E b st w cnt (CellsAt 4 E.bkp bk lo ⋆
        CellsAt 4 (cellAddr 4 E.bkp (lo + M)) (fun x => bk (lo + M + x)) (E.bkN - (lo + M))) X)
      ra s := by
    refine ⟨?_, hdf, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hrsp]; bv_omega
    · simp only [Reserve, Owned.zero, emp_sep]; rw [hrsp]; exact hmem
  refine eventually_weaken _ _ _ _ ?_
    (memset_cells_dense 4 M _ _ _ ra s hcall hrdi hrsi hrdx hM bitTbl 512 habs)
  rintro ⟨d, pc⟩ ⟨hpc, ⟨hrsp', hdf', hsv, hm'⟩, _, hrom, hab⟩
  refine ⟨hpc, ?_, hdf', hrom, hab, hsv, ?_⟩
  · show d.regs.rsp.toBitVec = E.a
    rw [hrsp', hrsp]; bv_omega
  · simp only [Reserve, Owned.zero, emp_sep] at hm'
    rw [hrsp] at hm'
    show W E b st w cnt (zeroed bk lo M) d.dmem
    rw [← W_join hR b st w cnt bk hlo]; exact hm'

/-! ## The states of the counting loop -/

/-- The slot facts of `NtCellIn` (and the pure facts) that the count phase keeps. -/
structure Fix0 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat)
    (w : BitVec 64) (b : FrameF → Int) : Prop where
  slots : Slots E b
  scal : Scal b st
  act : SetRep (fun _ => w) 1 st.active
  cell : CellOk E st cell1 cell2
  level : BitVec.ofInt 32 (b .level) = BitVec.ofNat 32 E.level
  wperm : BitVec.ofInt 64 (b .wperm) = E.wpp
  ws0 : SetRep (fun _ => BitVec.ofInt 64 (b .ws0)) 1 ws
  c1 : BitVec.ofInt 32 (b .cell1) = BitVec.ofNat 32 cell1
  c1x : BitVec.ofInt 64 (b .cell1x) = BitVec.ofNat 64 cell1
  c1y : BitVec.ofInt 64 (b .cell1y) = BitVec.ofNat 64 cell1
  off4 : BitVec.ofInt 64 (b .off4) = BitVec.ofNat 64 (4 * cell1)
  c2 : BitVec.ofInt 32 (b .cell2) = BitVec.ofNat 32 (cell2 - 1)

/-- The slots `Fix0` reads. -/
def fix0Slots : List FrameF :=
  [.g, .lab, .ptn, .nc, .cnt, .lab8, .sRbx, .sRbp, .sR12, .sR13, .sR14, .sR15, .code, .hint,
   .maxpos, .level, .wperm, .ws0, .cell1, .cell1x, .cell1y, .off4, .cell2]

theorem Fix0.congr {n : Nat} {E : Env n} {ws : VSet n} {st : RefineSt n} {cell1 cell2 : Nat}
    {w : BitVec 64} {b b' : FrameF → Int} (h : Fix0 E ws st cell1 cell2 w b)
    (e : ∀ g ∈ fix0Slots, b' g = b g) : Fix0 E ws st cell1 cell2 w b' where
  slots := ⟨(by rw [e .g (by decide)]; exact h.slots.g), (by rw [e .lab (by decide)]; exact h.slots.lab), (by rw [e .ptn (by decide)]; exact h.slots.ptn), (by rw [e .nc (by decide)]; exact h.slots.nc), (by rw [e .cnt (by decide)]; exact h.slots.cnt), (by rw [e .lab8 (by decide)]; exact h.slots.lab8), (by rw [e .sRbx (by decide)]; exact h.slots.rbx), (by rw [e .sRbp (by decide)]; exact h.slots.rbp), (by rw [e .sR12 (by decide)]; exact h.slots.r12), (by rw [e .sR13 (by decide)]; exact h.slots.r13), (by rw [e .sR14 (by decide)]; exact h.slots.r14), (by rw [e .sR15 (by decide)]; exact h.slots.r15)⟩
  scal := ⟨(by rw [e .code (by decide)]; exact h.scal.code), (by rw [e .hint (by decide)]; exact h.scal.hint), (by rw [e .maxpos (by decide)]; exact h.scal.maxpos)⟩
  act := h.act
  cell := h.cell
  level := (by rw [e .level (by decide)]; exact h.level)
  wperm := (by rw [e .wperm (by decide)]; exact h.wperm)
  ws0 := (by rw [e .ws0 (by decide)]; exact h.ws0)
  c1 := (by rw [e .cell1 (by decide)]; exact h.c1)
  c1x := (by rw [e .cell1x (by decide)]; exact h.c1x)
  c1y := (by rw [e .cell1y (by decide)]; exact h.c1y)
  off4 := (by rw [e .off4 (by decide)]; exact h.off4)
  c2 := (by rw [e .cell2 (by decide)]; exact h.c2)

/-- Storing into a slot `Fix0` does not read. -/
theorem Fix0.set {n : Nat} {E : Env n} {ws : VSet n} {st : RefineSt n} {cell1 cell2 : Nat}
    {w : BitVec 64} {b : FrameF → Int} (h : Fix0 E ws st cell1 cell2 w b) (f : FrameF)
    (hf : f ∉ fix0Slots) (v : Int) : Fix0 E ws st cell1 cell2 w (setF b f v) :=
  h.congr fun g hg => setF_ne b v (by rintro rfl; exact hf hg)

/-- `Fix0` and the slots the count phase sets. -/
structure Fix {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat)
    (w : BitVec 64) (b : FrameF → Int) : Prop extends Fix0 E ws st cell1 cell2 w b where
  labc : BitVec.ofInt 64 (b .labc) = cellAddr 4 E.pl cell1
  off4p : BitVec.ofInt 64 (b .off4p) = BitVec.ofNat 64 (4 * cell1 + 4)
  diff : BitVec.ofInt 32 (b .diff) = BitVec.ofNat 32 (cell2 - 1 - cell1)
  sv13 : BitVec.ofInt 32 (b .sv13) = BitVec.ofNat 32 cell2
  endp : BitVec.ofInt 64 (b .endp) = cellAddr 4 E.pl (cell2 + 1)

theorem Fix.c8 {n : Nat} {E : Env n} {ws : VSet n} {st : RefineSt n} {cell1 cell2 : Nat}
    {w : BitVec 64} {b : FrameF → Int} (h : Fix E ws st cell1 cell2 w b) (v : Int) :
    Fix E ws st cell1 cell2 w (setF b .c8 v) :=
  { h.toFix0.set .c8 (by decide) v with
    labc := by rw [setF_ne b v (by decide)]; exact h.labc
    off4p := by rw [setF_ne b v (by decide)]; exact h.off4p
    diff := by rw [setF_ne b v (by decide)]; exact h.diff
    sv13 := by rw [setF_ne b v (by decide)]; exact h.sv13
    endp := by rw [setF_ne b v (by decide)]; exact h.endp }

/-- The counts of the cell. -/
abbrev CS {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat) : List Nat :=
  cellCounts E ws st cell1 cell2

/-- The loop head `L408aec` (index 185) at the member `i` (`k = i - cell1` counted): `r15`,
`r12` at `lab[i]`, `count[i]`; `ebx` the greatest count so far, `r13d` the least; `bucket` the
multiplicities between them. -/
structure LoopI {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData) : Prop where
  fix : Fix E ws st cell1 cell2 w b
  base : Base E s
  mem : s.dmem =⋆ W E b st w cnt bk
  r14 : s.regs.r14.toBitVec = E.bkp
  lo : cell1 < i
  hi : i ≤ cell2
  r15 : s.regs.r15.toBitVec = cellAddr 4 E.pl i
  r12 : s.regs.r12.toBitVec = cellAddr 4 E.pcnt i
  rbx : s.regs.rbx.toBitVec.setWidth 32 =
    BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (i - cell1 - 1))
  r13 : s.regs.r13.toBitVec.setWidth 32 =
    BitVec.ofNat 32 (pmin (CS E ws st cell1 cell2) (i - cell1 - 1))
  cnts : ∀ o < i - cell1, cnt (cell1 + o) = ((CS E ws st cell1 cell2)[o]! : Int)
  bks : ∀ v, pmin (CS E ws st cell1 cell2) (i - cell1 - 1) ≤ v →
    v ≤ pmax (CS E ws st cell1 cell2) (i - cell1 - 1) →
    bk v = (pmult (CS E ws st cell1 cell2) (i - cell1 - 1) v : Int)

def LoopAt {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (s : MachineData) : Prop :=
  ∃ w b cnt bk, LoopI E ws st cell1 cell2 i w b cnt bk s


/-- `L408b30` (index 204), the count `c` of `lab[i]` in `ebp` and `c8`, the window widened down
to `min bmin c` (`r13d`), `bucket` the multiplicities of the first `k = i - cell1` counts on it. -/
structure A204 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData) : Prop where
  fix : Fix E ws st cell1 cell2 w b
  base : Base E s
  mem : s.dmem =⋆ W E b st w cnt bk
  r14 : s.regs.r14.toBitVec = E.bkp
  lo : cell1 < i
  hi : i ≤ cell2
  r15 : s.regs.r15.toBitVec = cellAddr 4 E.pl i
  r12 : s.regs.r12.toBitVec = cellAddr 4 E.pcnt i
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (CS E ws st cell1 cell2)[i - cell1]!
  c8 : BitVec.ofInt 32 (b .c8) = BitVec.ofNat 32 (CS E ws st cell1 cell2)[i - cell1]!
  rbx : s.regs.rbx.toBitVec.setWidth 32 =
    BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (i - cell1 - 1))
  r13 : s.regs.r13.toBitVec.setWidth 32 =
    BitVec.ofNat 32 (min (pmin (CS E ws st cell1 cell2) (i - cell1 - 1))
      (CS E ws st cell1 cell2)[i - cell1]!)
  cnts : ∀ o < i - cell1, cnt (cell1 + o) = ((CS E ws st cell1 cell2)[o]! : Int)
  bks : ∀ v, min (pmin (CS E ws st cell1 cell2) (i - cell1 - 1))
      (CS E ws st cell1 cell2)[i - cell1]! ≤ v →
    v ≤ pmax (CS E ws st cell1 cell2) (i - cell1 - 1) →
    bk v = (pmult (CS E ws st cell1 cell2) (i - cell1 - 1) v : Int)

/-- At `memset`'s entry from index 203 (the count `c` below the window): `bucket[c, bmin)` to
be zeroed. -/
structure C203 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (X : Mem 64 → Prop) (ra : Int64)
    (s : MachineData) : Prop where
  fix : Fix E ws st cell1 cell2 w b
  rsp : s.regs.rsp.toBitVec = E.a - 8#64
  df : s.df = false
  rom : s.rom = denseImage.romMem
  absent : Absent bitTbl 512 s.dmem
  mem : s.dmem =⋆ CallMem E b st w cnt bk X (CS E ws st cell1 cell2)[i - cell1]!
    (pmin (CS E ws st cell1 cell2) (i - cell1 - 1) - (CS E ws st cell1 cell2)[i - cell1]!) ra
  rdi : s.regs.rdi.toBitVec = cellAddr 4 E.bkp (CS E ws st cell1 cell2)[i - cell1]!
  rsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8
  rdx : s.regs.rdx.toBitVec.toNat =
    4 * (pmin (CS E ws st cell1 cell2) (i - cell1 - 1) - (CS E ws st cell1 cell2)[i - cell1]!)
  r14 : s.regs.r14.toBitVec = E.bkp
  lo : cell1 < i
  hi : i ≤ cell2
  lt : (CS E ws st cell1 cell2)[i - cell1]! < pmin (CS E ws st cell1 cell2) (i - cell1 - 1)
  r15 : s.regs.r15.toBitVec = cellAddr 4 E.pl i
  r12 : s.regs.r12.toBitVec = cellAddr 4 E.pcnt i
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (CS E ws st cell1 cell2)[i - cell1]!
  c8 : BitVec.ofInt 32 (b .c8) = BitVec.ofNat 32 (CS E ws st cell1 cell2)[i - cell1]!
  rbx : s.regs.rbx.toBitVec.setWidth 32 =
    BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (i - cell1 - 1))
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (CS E ws st cell1 cell2)[i - cell1]!
  cnts : ∀ o < i - cell1, cnt (cell1 + o) = ((CS E ws st cell1 cell2)[o]! : Int)
  bks : ∀ v, pmin (CS E ws st cell1 cell2) (i - cell1 - 1) ≤ v →
    v ≤ pmax (CS E ws st cell1 cell2) (i - cell1 - 1) →
    bk v = (pmult (CS E ws st cell1 cell2) (i - cell1 - 1) v : Int)

theorem ofNat32_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Nat.mod_eq_of_lt ha]
  omega

/-- Normalise a register value built by `lea`/`add` from known registers. -/
syntax "rsimp" "[" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
  Lean.Parser.Tactic.simpLemma),* "]" : tactic
macro_rules
  | `(tactic| rsimp [$ts,*]) => `(tactic| simp only
      [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
       ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, d4, d8, dm4,
       Nat.shiftRight_zero, BitVec.ofNat_toNat, $ts,*])

theorem u32of64 {x : UInt64} {c : Nat} (h : x.toBitVec = BitVec.ofNat 64 c) :
    BitVec.ofNat 32 x.toNat = BitVec.ofNat 32 c := by
  rw [← UInt64.toNat_toBitVec, h, BitVec.toNat_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd c (by decide)

theorem toInt_c {c : Nat} (h : c < 2 ^ 31) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64 c).toNat).toNat).toInt = c := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  exact toInt_ofNat32 h

theorem u32 {x : UInt64} {y : BitVec 32} (h : x.toBitVec.setWidth 32 = y) :
    BitVec.ofNat 32 x.toNat = y := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, h]

theorem sw32_ofNat (c : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 c) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd c (by decide)

theorem o32 (c : Nat) : BitVec.ofNat 32 (BitVec.ofNat 64 c).toNat = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd c (by decide)

/-- The window of the first `k + 1` counts lies in `[0, n]`. -/
theorem win_le {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 k : Nat)
    (hk : k < cell2 + 1 - cell1) :
    pmin (CS E ws st cell1 cell2) k ≤ pmax (CS E ws st cell1 cell2) k ∧
      pmax (CS E ws st cell1 cell2) k ≤ n := by
  have hk' : k < (CS E ws st cell1 cell2).length := by rw [countsOf_length]; exact hk
  exact ⟨pmin_le_pmax hk', pmax_le (countsOf_le _ _ _ _ _) hk'⟩

section Blocks
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
/-- Indices 149–166: the dead `jg` (`cell1 > cell2 - 1`), the slots `sv13`, `diff`, `off4p`,
`endp`, and the registers of the loop head for `i = cell1 + 1`. -/
theorem entry2_spec {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 c0 : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData)
    (hok : E.Ok) (hf : Fix0 E ws st cell1 cell2 w b)
    (hlabc : BitVec.ofInt 64 (b .labc) = cellAddr 4 E.pl cell1)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false) (hrom : s.rom = denseImage.romMem)
    (habs : Absent bitTbl 512 s.dmem) (hmem : s.dmem =⋆ W E b st w cnt bk)
    (hr14 : s.regs.r14.toBitVec = E.bkp)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (cell2 - 1))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (cell2 - 1))
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 cell1)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2)
    (hrsi : s.regs.rsi.toBitVec = E.pl) (hrdx : s.regs.rdx.toBitVec = E.pcnt)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (4 * cell1))
    (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 cell1)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c0)
    (hc0 : c0 = (CS E ws st cell1 cell2)[0]!) (hcnt : cnt cell1 = c0) (hbk : bk c0 = 1) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => st'.pc = refine1Prog.toExecutable.addrOf 185 ∧
        LoopAt E ws st cell1 cell2 (cell1 + 1) st'.data)
      ⟨s, refine1Prog.toExecutable.addrOf 149⟩ := by
  have h2n := hf.cell.c2n
  have h12 := hf.cell.c12
  have hn64 := hok.n64
  have edi := u32 hrdi
  have ebx := u32 hrbx
  sym =>
  kstep 2
  tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 32 cell1 - BitVec.ofNat 32 (cell2 - 1) := by
    vsimp [hrdi, hrbx]
  clear_value vc; subst hvc
  have hcond := cond_g32 (BitVec.ofNat 32 cell1) (BitVec.ofNat 32 (cell2 - 1))
  try simp only [edi, ebx]
  simp only [hcond]
  rw [toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
  simp only [show ¬ ((cell2 - 1 : Nat) : Int) < (cell1 : Int) by omega, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  clear_lets
  clear hcond
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq (frame_load hmem .sv13) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vax _
  have hvax : vax = BitVec.ofNat 32 (cell2 - 1 - cell1) := by
    vsimp [hrax, hrdi]; exact ofNat32_sub (by omega) (by omega)
  clear_value vax; subst hvax
  generalize hd1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 := slot_st hd1 hmem .sv13 rfl (by saddr)
  have habs1 := abs_st hd1 habs (frame_load hmem .sv13) (Int.toBytes_length _ _) (by saddr)
  clear hd1 hmem habs
  rsimp [hr10]
  clear_lets
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq (frame_load hm1 .diff) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vsi _
  have hvsi : vsi = cellAddr 4 E.pl (cell1 + 1) := by
    vsimp [hrsi, cellAddr]; bv_omega
  clear_value vsi; subst hvsi
  generalize hd2 : Mem.storeInt dm1 _ 4 _ = dm2
  have hm2 := slot_st hd2 hm1 .diff rfl (by saddr)
  have habs2 := abs_st hd2 habs1 (frame_load hm1 .diff) (Int.toBytes_length _ _) (by saddr)
  clear hd2 hm1 habs1
  simp only [u32of64 hr8]
  clear_lets
  sym =>
  kstep 4
  case h_mem => tactic => exact sep_at_eq (frame_load hm2 .lab8) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm2 .off4p) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vax2 _ vdx _
  have hvax2 : vax2 = BitVec.ofNat 64 (cell2 - 1) := by
    vsimp [hr11]; bv_omega
  have hvdx : vdx = cellAddr 4 E.pcnt (cell1 + 1) := by
    vsimp [hrdx, cellAddr]; bv_omega
  clear_value vax2 vdx; subst hvax2 hvdx
  generalize hd3 : Mem.storeInt dm2 _ 8 _ = dm3
  have hm3 := slot_st hd3 hm2 .off4p rfl (by saddr)
  have habs3 := abs_st hd3 habs2 (frame_load hm2 .off4p) (Int.toBytes_length _ _) (by saddr)
  clear hd3 habs2
  have hl8 : BitVec.ofInt 64 (setF (setF b .sv13 (BitVec.ofNat 32 s.regs.r13.toNat).toInt) .diff
      (BitVec.ofNat 32 (BitVec.ofNat 64
        (BitVec.setWidth 64 (BitVec.ofNat 32 (cell2 - 1 - cell1))).toNat).toNat).toInt .lab8) =
      E.pl + 8#64 := by
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hf.slots.lab8
  simp only [FrameF.width, ofInt64_bytes, hl8]
  clear hm2 hl8
  clear_lets
  sym =>
  kstep 4
  case h_mem => tactic => exact sep_at_eq (frame_load hm3 .endp) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt dm3 _ 8 _ = dm4
  have hm4 := slot_st hd4 hm3 .endp rfl (by saddr)
  have habs4 := abs_st hd4 habs3 (frame_load hm3 .endp) (Int.toBytes_length _ _) (by saddr)
  clear hd4 hm3 habs3
  clear_lets
  sym =>
  kstep 1
  tactic =>
  have hlen : 0 < (CS E ws st cell1 cell2).length := by
    rw [countsOf_length]; omega
  have hk0 : cell1 + 1 - cell1 - 1 = 0 := by omega
  refine .done _ ?_
  simp only
  refine ⟨trivial, w, _, cnt, bk,
    ⟨?_, ⟨hrsp, hdf, hrom, habs4⟩, hm4, hr14, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine { ((((hf.set .sv13 (by decide) _).set .diff (by decide) _).set .off4p (by decide) _).set
        .endp (by decide) _) with labc := ?_, off4p := ?_, diff := ?_, sv13 := ?_, endp := ?_ }
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide),
        setF_ne _ _ (by decide)]; exact hlabc
    · rw [setF_ne _ _ (by decide), setF_self]
      simp only [BitVec.ofInt_toInt, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self]
      simp only [BitVec.ofInt_toInt, BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32]
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self]
      simp only [BitVec.ofInt_toInt, u32 hr13]
    · rw [setF_self]
      rsimp [cellAddr, BitVec.ofInt_natCast]
      bv_omega
  · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [u32of64 hr8, setWidth_setWidth32, hk0, pmax_zero hlen, ← hc0]
  · simp only [setWidth_setWidth32, hk0, pmin_zero hlen, ← hc0]
  · intro o ho
    rw [show o = 0 by omega, Nat.add_zero, hcnt, hc0]
  · intro v h1 h2
    rw [hk0, pmin_zero hlen, ← hc0] at h1
    rw [hk0, pmax_zero hlen, ← hc0] at h2
    rw [show v = c0 by omega, hbk, hk0, pmult_zero hlen, ← hc0, if_pos rfl]
    rfl

set_option maxHeartbeats 4000000 in
/-- Indices 134–148: `labc`, the count of `lab[cell1]` into `count[cell1]` and `bucket`, then
`entry2_spec`. -/
theorem entry1_spec {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData)
    (hok : E.Ok) (hf : Fix0 E ws st cell1 cell2 w b)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false) (hrom : s.rom = denseImage.romMem)
    (habs : Absent bitTbl 512 s.dmem) (hmem : s.dmem =⋆ W E b st w cnt bk)
    (hr14 : s.regs.r14.toBitVec = E.bkp)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (cell2 - 1))
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 cell1) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => st'.pc = refine1Prog.toExecutable.addrOf 185 ∧
        LoopAt E ws st cell1 cell2 (cell1 + 1) st'.data)
      ⟨s, refine1Prog.toExecutable.addrOf 134⟩ := by
  have h72 := frame_load hmem .lab
  have h64 := frame_load hmem .off4
  have h24 := frame_load hmem .g
  have h112 := frame_load hmem .cnt
  have h40 := frame_load hmem .cell1x
  have h16 := frame_load hmem .ws0
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h72 (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq h64 (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq h24 (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq h112 (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic => exact sep_at_eq h40 (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq h16 (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic => exact sep_at_eq (frame_load hmem .labc) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h72 h64 h24 h112 h40 h16
  rename_i vA _
  have hvA : vA = cellAddr 4 E.pl cell1 := by
    vsimp [hf.slots.lab, hf.off4, cellAddr]
    exact BitVec.add_comm _ _
  clear_value vA; subst hvA
  generalize hd1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := slot_st hd1 hmem .labc rfl (by saddr)
  have habs1 := abs_st hd1 habs (frame_load hmem .labc) (Int.toBytes_length _ _) (by saddr)
  clear hd1 hmem habs
  clear_lets
  have hc1n : cell1 < n := by have := hf.cell.c12; have := hf.cell.c2n; omega
  have hlabOk : ∀ i < n, st.lab[i]! < n := fun i hi =>
    hf.cell.inv.ok.labOk i (by rw [hf.cell.inv.ok.labSize]; exact hi)
  have hv0 := hlabOk cell1 hc1n
  have hv31 : st.lab[cell1]! < 2 ^ 31 := by have := hok.n64; omega
  obtain ⟨Fl, hl⟩ := lab_ld hm1 hc1n
  obtain ⟨Fg, hg⟩ := g_ld hm1 hv0
  simp only [FrameF.width, ofInt64_bytes, hf.slots.g, hf.slots.cnt, hf.slots.lab, hf.off4, hf.c1x]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hl (by kaddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hg ?_
    kaddr
    simp only [ofInt32_bytes, arrInt, BitVec.ofInt_natCast, signExtend_ofNat32' hv31]
    rw [cellAddr]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hl hg Fl Fg
  rename_i vand _
  have hvand : vand = BitVec.ofInt 64 (b .ws0) &&& E.gw st.lab[cell1]! := by
    vsimp []
  clear_value vand; subst hvand
  have hpop := count_val E hok hf.ws0 hv0
  simp only [ofInt32_bytes, arrInt, BitVec.ofInt_natCast, signExtend_ofNat32' hv31]
  clear_lets
  obtain ⟨Fc, hc⟩ := cnt_ld hm1 hc1n
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq hc (by kaddr; rw [sib_nat])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vp _
  have hvp : vp = BitVec.ofNat 64 (ws.cardInter E.ctx.g[st.lab[cell1]!]!) := by
    vsimp [hpop]
  clear_value vp; subst hvp
  have h12 := hf.cell.c12
  have hc0e : (CS E ws st cell1 cell2)[0]! = ws.cardInter E.ctx.g[st.lab[cell1]!]! := by
    rw [countsOf_get _ _ _ (by omega), Nat.add_zero]
  generalize hc0 : ws.cardInter E.ctx.g[st.lab[cell1]!]! = c0 at *
  clear hpop
  have hc0n : c0 ≤ n := hc0 ▸ cardInter_le _ _
  have hbkN : n + 2 ≤ E.bkN := by
    have := hok.bcap; show n + 2 ≤ (E.nb .bucketSz).toNat; omega
  generalize hd2 : Mem.storeInt dm1 _ 4 _ = dm2
  have hm2 := cnt_st hd2 hm1 rfl (by kaddr; rw [sib_nat]) hc1n
  have habs2 := abs_st hd2 habs1 hc (Int.toBytes_length _ _) (by kaddr; rw [sib_nat])
  clear hd2 hc hm1 habs1 Fc
  clear_lets
  obtain ⟨Fb, hbk⟩ := bk_ld hm2 (i := c0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hbk (by kaddr; rw [hr14, sib_nat])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ 4 _ = dm3
  have hm3 := bk_st hd3 hm2 rfl (by kaddr; rw [hr14, sib_nat])
    (Nat.lt_of_lt_of_le (by omega : c0 < n + 2) hbkN)
  have habs3 := abs_st hd3 habs2 hbk (Int.toBytes_length _ _) (by kaddr; rw [hr14, sib_nat])
  clear hd3 hbk hm2 habs2 Fb
  clear_lets
  have hc31 : c0 < 2 ^ 31 := by have := hok.n64; omega
  exact entry2_spec E ws st cell1 cell2 c0 w _ _ _ _ hok (hf.set .labc (by decide) _)
    (by rw [setF_self]; simp only [BitVec.ofInt_toInt, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    hrsp hdf hrom habs3 hm3 hr14 (by rw [setWidth_setWidth32, u32 hrbx]) hrbx hrdi hr13 rfl rfl
    rfl rfl rfl hc0e.symm (by simp only [upd, if_pos]; exact toInt_c hc31) (by simp [upd])

end Blocks

end Track4.Fn.Refine1.Count
