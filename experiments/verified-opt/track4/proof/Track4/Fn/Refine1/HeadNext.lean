import Track4.Fn.Refine1.HeadLoop

/-!
# The `nextelement` path of the loop test (`L408fa8`, indices 509 to 538)

`ISELEMENT(active, hint)` failed: `nextelement(active, 1, hint)`, then `nextelement(active, 1, -1)`,
each continuing at `L408fc2` (index 518, which reloads `active` and `bit[split1]`) when it
finds an element, the second one to the exit (index 538) when it finds none.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

namespace Track4.Fn.Refine1

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn

/-- Index 518 (`L408fc2`) for the splitter `v` (in `edi`). -/
structure Pre518 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (v : Nat) (t : MachineData) : Prop where
  at_ : At E st w b t
  lev : LevelR15 E t
  rdi : t.regs.rdi.toBitVec = BitVec.ofNat 64 v
  vn : v < n

/-- Index 521: `rcx = v`, `rdx` the `active` word. -/
structure Pre521 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (v : Nat) (t : MachineData) : Prop where
  at_ : At E st w b t
  lev : LevelR15 E t
  rdi : t.regs.rdi.toBitVec = BitVec.ofNat 64 v
  rcx : t.regs.rcx.toBitVec = BitVec.ofNat 64 v
  rdx : t.regs.rdx.toBitVec = w
  vn : v < n


/-- The memory beside `active` while `nextelement` runs. -/
def NFr {n : Nat} (E : Env n) (st : RefineSt n) (b : FrameF → Int) (R' : Mem 64 → Prop) :
    Mem 64 → Prop :=
  (frameR E.a).At b ⋆ (Above E ⋆ (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt st.lab) n ⋆
    (CellsAt 4 E.pp (arrInt st.ptn) n ⋆ (cell 4 E.pnc st.numcells ⋆
      (Owned (4 * n) E.pcnt ⋆ (WorkB E.nb ⋆ (Owned 4 E.pcode ⋆ R'))))))))

theorem wordsAt_one (p : BitVec 64) (w : BitVec 64) :
    WordsAt p (fun _ => w) 1 = cell 8 p w.toInt := by
  rw [wordsAt_eq]
  simp only [CellsAt, cellAddr, words, emp_sep, Nat.mul_zero, BitVec.ofNat_eq_ofNat,
    BitVec.add_zero]

theorem split_mem {n : Nat} {E : Env n} {st : RefineSt n} {w : BitVec 64} {b : FrameF → Int}
    {R' : Mem 64 → Prop} {s : MachineData} (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R'))
    (h : MemAt E b (Body E st w) s) :
    s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ (WordsAt E.pact (fun _ => w) 1 ⋆ NFr E st b R') := by
  unfold MemAt Body BodyS Scratch at h
  rw [hR] at h
  rw [wordsAt_one]
  unfold NFr
  ecancel

theorem join_mem {n : Nat} {E : Env n} {st : RefineSt n} {w : BitVec 64} {b : FrameF → Int}
    {R' : Mem 64 → Prop} {m : Mem 64} (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R'))
    (h : m =⋆ Owned 8 (E.a - 8#64) ⋆ (Reserve 0 (E.a - 8#64) ⋆
      (WordsAt E.pact (fun _ => w) 1 ⋆ NFr E st b R'))) :
    m =⋆ (frameR E.a).At b ⋆ (Above E ⋆ Body E st w) := by
  simp only [Reserve, Owned.zero, emp_sep, wordsAt_one] at h
  unfold Body BodyS Scratch
  rw [hR]
  unfold NFr at h
  ecancel

/-- At `nextelement`'s entry, called from `retA` with `pos`. -/
structure AtNext {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (R' : Mem 64 → Prop) (retA : Int64) (pos : Int) (t : MachineData) : Prop where
  call : SysV.Call 0 (WordsAt E.pact (fun _ => w) 1 ⋆ NFr E st b R') retA t
  rdi : t.regs.rdi.toBitVec = E.pact
  rsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 1
  rdx : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos
  rsp : t.regs.rsp.toBitVec = E.a - 8#64
  rom : t.rom = denseImage.romMem
  absent : Absent bitTbl 512 t.dmem
  lev : LevelR15 E t
  slots : Slots E b
  scal : Scal b st
  act : SetRep (fun _ => w) 1 st.active

section G
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 10000000 in
theorem blk518 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (v : Nat) (h : Pre518 E st w b v s) (hn : n ≤ 64) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 521 ∧ Pre521 E st w b v t.data)
      ⟨s, refine1Prog.toExecutable.addrOf 517⟩ := by
  obtain ⟨F1, h1⟩ := h.at_.mem.pactArg
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    simp only [Int64.reduceToInt]
    rw [h.at_.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  obtain ⟨F3, h3⟩ := h.at_.mem.act
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    kaddr
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine ckpt fun s' hs' => ?_
  have e : s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧ s'.dmem = s.dmem ∧
      s'.regs.rdi = s.regs.rdi ∧ s'.regs.r15 = s.regs.r15 := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hvn := h.vn
  have hrcx : s'.regs.rcx.toBitVec = BitVec.ofNat 64 v := by
    subst hs'
    show BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rdi.toNat) = _
    rw [← UInt64.toNat_toBitVec, h.rdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      signExtend_ofNat32 (by omega)]
  have hrdx : s'.regs.rdx.toBitVec = w := by
    subst hs'
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 w.toInt)) = _
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  clear hs'
  exact .done _ ⟨by first | trivial | rfl, h.at_.congr e.2.2.2.1 e.1 e.2.1 e.2.2.1,
    LevelR15.congr h.lev e.2.2.2.2.2, by rw [e.2.2.2.2.1]; exact h.rdi, hrcx, hrdx, h.vn⟩

set_option maxHeartbeats 10000000 in
/-- `nextelement(active, 1, hint)`: to the callee's entry. -/
theorem blk509 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (R' : Mem 64 → Prop) (s : MachineData) (p : Nat) (hat : At E st w b s) (hlev : LevelR15 E s)
    (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R')) (hal : E.r.toNat % 16 = 8)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p) (hp : p < 64) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 514 + -14028 ∧
        AtNext E st w b R' (refine1Prog.toExecutable.addrOf 514) p t.data)
      ⟨s, refine1Prog.toExecutable.addrOf 509⟩ := by
  obtain ⟨F1, h1⟩ := hat.mem.pactArg
  have hsp := split_mem hR hat.mem
  obtain ⟨bs, hbs, hm⟩ := Owned.elim hsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    simp only [Int64.reduceToInt]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hm (by simp (config := { zetaDelta := true }) only [hat.base.rsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr : r = E.a - 8#64 := by
    simp (config := { zetaDelta := true }) only [hat.base.rsp] <;> bv_omega
  clear_value r; subst hr
  refine ckpt fun s' hs' => ?_
  have e : s'.regs.rsp.toBitVec = E.a - 8#64 ∧ s'.df = s.df ∧ s'.rom = s.rom ∧
      s'.dmem = Mem.storeInt s.dmem (E.a - 8#64) 8
        (refine1Prog.toExecutable.addrOf 514).toBitVec.toInt ∧
      s'.regs.r15 = s.regs.r15 := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hrdi : s'.regs.rdi.toBitVec = E.pact := by
    subst hs'
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 _)) = _
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hrsi : s'.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 1 := by subst hs'; rfl
  have hrdx : s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (p : Int) := by
    subst hs'
    show (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rcx.toNat)).setWidth 32 = _
    rw [← UInt64.toNat_toBitVec, hrcx, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  clear hs'
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩
    (refine1Prog.toExecutable.addrOf 514).toBitVec.toInt
  have hab := hat.base.rom.2.store hm hbs (refine1Prog.toExecutable.addrOf 514).toBitVec.toInt
  rw [← e.2.2.2.1] at hst hab
  refine .done _ ⟨by first | trivial | rfl, ⟨?_, by rw [e.2.1]; exact hat.base.df, ?_⟩, hrdi, hrsi,
    hrdx, e.1, by rw [e.2.2.1]; exact hat.base.rom.1, hab, LevelR15.congr hlev e.2.2.2.2,
    hat.slots, hat.scal, hat.act⟩
  · show s'.regs.rsp.toBitVec.toNat % 16 = 8
    rw [e.1]
    have hrsp := hat.base.rsp
    have : E.r.toNat % 16 = 8 := hal
    simp only [Env.a] at *
    bv_omega
  · rw [e.1]
    simp only [Reserve, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, Owned.zero,
      emp_sep]
    exact hst

set_option maxHeartbeats 10000000 in
/-- `nextelement(active, 1, -1)`: to the callee's entry. -/
theorem blk528 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (R' : Mem 64 → Prop) (s : MachineData) (hat : At E st w b s) (hlev : LevelR15 E s)
    (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R')) (hal : E.r.toNat % 16 = 8)
 :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 533 + -14099 ∧
        AtNext E st w b R' (refine1Prog.toExecutable.addrOf 533) (-1) t.data)
      ⟨s, refine1Prog.toExecutable.addrOf 528⟩ := by
  obtain ⟨F1, h1⟩ := hat.mem.pactArg
  have hsp := split_mem hR hat.mem
  obtain ⟨bs, hbs, hm⟩ := Owned.elim hsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    simp only [Int64.reduceToInt]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hm (by simp (config := { zetaDelta := true }) only [hat.base.rsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr : r = E.a - 8#64 := by
    simp (config := { zetaDelta := true }) only [hat.base.rsp] <;> bv_omega
  clear_value r; subst hr
  refine ckpt fun s' hs' => ?_
  have e : s'.regs.rsp.toBitVec = E.a - 8#64 ∧ s'.df = s.df ∧ s'.rom = s.rom ∧
      s'.dmem = Mem.storeInt s.dmem (E.a - 8#64) 8
        (refine1Prog.toExecutable.addrOf 533).toBitVec.toInt ∧
      s'.regs.r15 = s.regs.r15 := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hrdi : s'.regs.rdi.toBitVec = E.pact := by
    subst hs'
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 _)) = _
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hrsi : s'.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 1 := by subst hs'; rfl
  have hrdx : s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) := by
    subst hs'
    show (4294967295#64).setWidth 32 = _
    decide
  clear hs'
  have hst := Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩
    (refine1Prog.toExecutable.addrOf 533).toBitVec.toInt
  have hab := hat.base.rom.2.store hm hbs (refine1Prog.toExecutable.addrOf 533).toBitVec.toInt
  rw [← e.2.2.2.1] at hst hab
  refine .done _ ⟨by first | trivial | rfl, ⟨?_, by rw [e.2.1]; exact hat.base.df, ?_⟩, hrdi, hrsi,
    hrdx, e.1, by rw [e.2.2.1]; exact hat.base.rom.1, hab, LevelR15.congr hlev e.2.2.2.2,
    hat.slots, hat.scal, hat.act⟩
  · show s'.regs.rsp.toBitVec.toNat % 16 = 8
    rw [e.1]
    have hrsp := hat.base.rsp
    have : E.r.toNat % 16 = 8 := hal
    simp only [Env.a] at *
    bv_omega
  · rw [e.1]
    simp only [Reserve, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, Owned.zero,
      emp_sep]
    exact hst

set_option maxHeartbeats 10000000 in
/-- After the first `nextelement`: found (`L408fc2`) or the second call. -/
theorem blk514 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (R' : Mem 64 → Prop) (s : MachineData) (r : Int) (hat : At E st w b s) (hlev : LevelR15 E s)
    (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R')) (hal : E.r.toNat % 16 = 8)
    (hr : (s.regs.rax.toBitVec.setWidth 32).toInt = r) (hr' : r = -1 ∨ ∃ v : Nat, r = v ∧ v < n)
    (hn : n ≤ 64) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => (∃ v : Nat, r = v ∧ t.pc = refine1Prog.toExecutable.addrOf 517 ∧
          Pre518 E st w b v t.data) ∨
        (r = -1 ∧ t.pc = refine1Prog.toExecutable.addrOf 528 ∧ At E st w b t.data ∧
          LevelR15 E t.data))
      ⟨s, refine1Prog.toExecutable.addrOf 514⟩ := by
  sym => kstep 2; tactic =>
  rename_i vd _
  have hx : BitVec.ofNat 32 s.regs.rax.toNat = s.regs.rax.toBitVec.setWidth 32 := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]
  have hmsb : vd.msb = decide (r < 0) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hx,
      BitVec.and_self]
    rw [← hr, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond]
    have := (s.regs.rax.toBitVec.setWidth 32).isLt
    by_cases h : 2 * (s.regs.rax.toBitVec.setWidth 32).toNat < 2 ^ 32
    · rw [if_pos h]; simp only [decide_eq_decide]; omega
    · rw [if_neg h]; simp only [decide_eq_decide]; omega
  clear_value vd
  refine ckpt fun s' hs' => ?_
  have e : s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧ s'.dmem = s.dmem ∧
      s'.regs.r15 = s.regs.r15 ∧ s'.regs.rcx = s.regs.rcx := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrdi : s'.regs.rdi.toBitVec = (s.regs.rax.toBitVec.setWidth 32).setWidth 64 := by
    subst hs'; show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat) = _; rw [hx]
  have hsf : s'.status.sf = decide (r < 0) := by subst hs'; exact hmsb
  clear hs' hmsb hx
  clear vd
  sym => kstep 1; tactic =>
  simp only [hsf]
  rcases hr' with hm1 | ⟨v, hv, hvn⟩
  · simp only [hm1, show decide ((-1 : Int) < 0) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨trivial, rfl, hat.congr e.2.2.2.1 e.1 e.2.1 e.2.2.1,
      LevelR15.congr hlev e.2.2.2.2.1⟩)
  · simp only [hv, show decide ((v : Int) < 0) = false from by simp, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have h32 : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v := by
      apply BitVec.eq_of_toInt_eq
      rw [hr, hv, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        if_pos (by omega)]
    refine .done _ (Or.inl ⟨v, rfl, rfl, ?_⟩)
    refine ⟨hat.congr e.2.2.2.1 e.1 e.2.1 e.2.2.1, LevelR15.congr hlev e.2.2.2.2.1, ?_, hvn⟩
    rw [hrdi, h32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 10000000 in
/-- After the second `nextelement`: found (`L408fc2`) or the exit with `*numcells`. -/
theorem blk533 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (R' : Mem 64 → Prop) (s : MachineData) (r : Int) (hat : At E st w b s) (hlev : LevelR15 E s)
    (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R')) (hal : E.r.toNat % 16 = 8)
    (hr : (s.regs.rax.toBitVec.setWidth 32).toInt = r) (hr' : r = -1 ∨ ∃ v : Nat, r = v ∧ v < n)
    (hn : n ≤ 64) (hnc : st.numcells < 2 ^ 31) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => (∃ v : Nat, r = v ∧ t.pc = refine1Prog.toExecutable.addrOf 517 ∧
          Pre518 E st w b v t.data) ∨
        (r = -1 ∧ t.pc = refine1Prog.toExecutable.addrOf 538 ∧ At E st w b t.data ∧
          LevelR15 E t.data ∧ t.data.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells))
      ⟨s, refine1Prog.toExecutable.addrOf 533⟩ := by
  sym => kstep 2; tactic =>
  rename_i vd _
  have hx : BitVec.ofNat 32 s.regs.rax.toNat = s.regs.rax.toBitVec.setWidth 32 := by
    rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]
  have hmsb : vd.msb = decide (r < 0) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hx,
      BitVec.and_self]
    rw [← hr, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond]
    have := (s.regs.rax.toBitVec.setWidth 32).isLt
    by_cases h : 2 * (s.regs.rax.toBitVec.setWidth 32).toNat < 2 ^ 32
    · rw [if_pos h]; simp only [decide_eq_decide]; omega
    · rw [if_neg h]; simp only [decide_eq_decide]; omega
  clear_value vd
  refine ckpt fun s' hs' => ?_
  have e : s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧ s'.dmem = s.dmem ∧
      s'.regs.r15 = s.regs.r15 ∧ s'.regs.rcx = s.regs.rcx := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrdi : s'.regs.rdi.toBitVec = (s.regs.rax.toBitVec.setWidth 32).setWidth 64 := by
    subst hs'; show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat) = _; rw [hx]
  have hsf : s'.status.sf = decide (r < 0) := by subst hs'; exact hmsb
  clear hs' hmsb hx
  clear vd
  sym => kstep 1; tactic =>
  simp only [hsf]
  rcases hr' with hm1 | ⟨v, hv, hvn⟩
  · simp only [hm1, show decide ((-1 : Int) < 0) = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hat' : At E st w b s' := hat.congr e.2.2.2.1 e.1 e.2.1 e.2.2.1
    obtain ⟨F1, h1⟩ := hat'.mem.slot .nc
    obtain ⟨F2, h2⟩ := hat'.mem.nc
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h1 ?_
      kaddr
      simp only [Int64.reduceToInt, FrameF.off]
      rw [hat'.base.rsp]; bv_omega
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h2 ?_
      kaddr
      simp only [FrameF.width]
      rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, hat'.slots.nc]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    refine .done _ (Or.inr ⟨trivial, rfl, hat'.congr rfl rfl rfl rfl, LevelR15.congr hlev e.2.2.2.2.1, ?_⟩)
    show BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (st.numcells : Int)))) = _
    rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, signExtend_ofNat32 hnc]
  · simp only [hv, show decide ((v : Int) < 0) = false from by simp, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    have h32 : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v := by
      apply BitVec.eq_of_toInt_eq
      rw [hr, hv, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        if_pos (by omega)]
    refine .done _ (Or.inl ⟨v, rfl, rfl, ?_⟩)
    refine ⟨hat.congr e.2.2.2.1 e.1 e.2.1 e.2.2.1, LevelR15.congr hlev e.2.2.2.2.1, ?_, hvn⟩
    rw [hrdi, h32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

end G
theorem bit_addr' {j : Nat} (hj : j < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4250528) = cellAddr 8 bitTbl j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4250528 = 4250528 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4250528 : Int) = 4250528#64 from rfl]
  bv_omega

section Bit
variable [WellFormedLayout refine1Prog]
use_load_rom

set_option maxHeartbeats 10000000 in
/-- `mov bit(,%rcx,8), %rax; jmp L4088da`. -/
theorem blk521 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (v : Nat) (h : Pre521 E st w b v s) (hn : n ≤ 64) (hok : E.Ok) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 54 ∧ At E st w b t.data ∧
        t.data.regs.r15 = s.regs.r15 ∧ PickR w v t.data)
      ⟨s, refine1Prog.toExecutable.addrOf 521⟩ := by
  have hv : v < 64 := by have := h.vn; omega
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', h.rcx, BitVec.setWidth_eq]
    rw [bit_addr' hv]
    exact loadInt_none (by decide) (h.at_.base.rom.2 (8 * v) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', h.rcx, BitVec.setWidth_eq]
    rw [bit_addr' hv, h.at_.base.rom.1]
    exact hok.rom v hv
  kstep 1
  tactic =>
  refine ckpt fun s' hs' => ?_
  have e : s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧ s'.dmem = s.dmem ∧
      s'.regs.rdi = s.regs.rdi ∧ s'.regs.rcx = s.regs.rcx ∧ s'.regs.rdx = s.regs.rdx ∧
      s'.regs.r15 = s.regs.r15 := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrax : s'.regs.rax.toBitVec = bitAt v := by
    subst hs'
    show BitVec.ofInt 64 (bitsU v) = _
    rw [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear hs'
  exact .done _ ⟨by first | trivial | rfl, h.at_.congr e.2.2.2.1 e.1 e.2.1 e.2.2.1, e.2.2.2.2.2.2.2,
    by rw [e.2.2.2.2.2.1]; exact h.rcx, by rw [e.2.2.2.2.1]; exact h.rdi, hrax,
    by rw [e.2.2.2.2.2.2.1]; exact h.rdx⟩

end Bit
end Track4.Fn.Refine1
