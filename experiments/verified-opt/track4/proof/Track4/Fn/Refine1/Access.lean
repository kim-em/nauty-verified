import Track4.Fn.Refine1.Common

/-!
# Loads and stores in `refine1`'s body

The cells of `MemAt E b (BodyS E st w S) s` a block reads or writes, each as a load lemma
(`∃ F, s.dmem =⋆ Eq (bytes.At addr) ⋆ F`) or a store lemma.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1

open Track4.NautyState Track4.Dense Track4.RefineC

variable {n : Nat} {E : Env n} {b : FrameF → Int} {st : RefineSt n} {w : BitVec 64}
  {S B : Mem 64 → Prop} {s : MachineData}

theorem MemAt.slot (h : MemAt E b B s) (f : FrameF) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes f.width (b f)).At (E.a + BitVec.ofNat 64 f.off)) ⋆ F :=
  ⟨_, frame_load h f⟩

theorem MemAt.setSlot (h : MemAt E b B s) (f : FrameF) (v : Int) :
    s.dmem.storeInt (E.a + BitVec.ofNat 64 f.off) f.width v =⋆
      (frameR E.a).At (setF b f v) ⋆ (Above E ⋆ B) :=
  frame_store h f v

theorem MemAt.pactArg (h : MemAt E b B s) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 (ptr E.pact)).At (E.r + 8)) ⋆ F := by
  unfold MemAt Above StackArgs at h
  unfold cell at h
  exact ⟨_, by ecancel⟩

theorem MemAt.pcodeArg (h : MemAt E b B s) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 (ptr E.pcode)).At (E.r + 16)) ⋆ F := by
  unfold MemAt Above StackArgs at h
  unfold cell at h
  exact ⟨_, by ecancel⟩

theorem MemAt.nArg (h : MemAt E b B s) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 (n : Int) ∧
      (s.dmem =⋆ Eq (bs.At (E.r + 32)) ⋆ F) := by
  unfold MemAt Above StackArgs at h
  have h' : s.dmem =⋆ StackInt (E.r + 32) (n : Int) ⋆ ((frameR E.a).At b ⋆ (RetCell E.ra E.r ⋆
      (cell 8 (E.r + 8) (ptr E.pact) ⋆ cell 8 (E.r + 16) (ptr E.pcode) ⋆
        StackInt (E.r + 24) ((1 : Nat) : Int)) ⋆ B)) := by ecancel
  exact StackInt.load h'

theorem MemAt.retCell (h : MemAt E b B s) : ∃ F, s.dmem =⋆ RetCell E.ra E.r ⋆ F := by
  unfold MemAt Above at h
  exact ⟨_, by ecancel⟩

theorem MemAt.act (h : MemAt E b (BodyS E st w S) s) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 w.toInt).At E.pact) ⋆ F := by
  unfold MemAt BodyS at h
  unfold cell at h
  exact ⟨_, by ecancel⟩

theorem MemAt.nc (h : MemAt E b (BodyS E st w S) s) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 (st.numcells : Int)).At E.pnc) ⋆ F := by
  unfold MemAt BodyS at h
  unfold cell at h
  exact ⟨_, by ecancel⟩

theorem MemAt.ptn (h : MemAt E b (BodyS E st w S) s) {i : Nat} (hi : i < n) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 (arrInt st.ptn i)).At (cellAddr 4 E.pp i)) ⋆ F := by
  unfold MemAt BodyS at h
  have h' : s.dmem =⋆ CellsAt 4 E.pp (arrInt st.ptn) n ⋆ ((frameR E.a).At b ⋆ (Above E ⋆
      (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt st.lab) n ⋆
        (cell 4 E.pnc st.numcells ⋆ (cell 8 E.pact w.toInt ⋆ S)))))) := by ecancel
  exact CellsAt.load h' hi

theorem MemAt.lab (h : MemAt E b (BodyS E st w S) s) {i : Nat} (hi : i < n) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 (arrInt st.lab i)).At (cellAddr 4 E.pl i)) ⋆ F := by
  unfold MemAt BodyS at h
  have h' : s.dmem =⋆ CellsAt 4 E.pl (arrInt st.lab) n ⋆ ((frameR E.a).At b ⋆ (Above E ⋆
      (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pp (arrInt st.ptn) n ⋆
        (cell 4 E.pnc st.numcells ⋆ (cell 8 E.pact w.toInt ⋆ S)))))) := by ecancel
  exact CellsAt.load h' hi

/-- Storing the `active` word. -/
theorem MemAt.setAct (h : MemAt E b (BodyS E st w S) s) (x : BitVec 64) :
    s.dmem.storeInt E.pact 8 x.toInt =⋆ (frameR E.a).At b ⋆ (Above E ⋆ BodyS E st x S) := by
  unfold MemAt BodyS at h
  unfold cell at h
  have h' : s.dmem =⋆ Eq ((Int.toBytes 8 w.toInt).At E.pact) ⋆ ((frameR E.a).At b ⋆ (Above E ⋆
      (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt st.lab) n ⋆
        (CellsAt 4 E.pp (arrInt st.ptn) n ⋆ (Eq ((Int.toBytes 4 (st.numcells : Int)).At E.pnc) ⋆
          S)))))) := by ecancel
  have hs := Mem.storeInt_sep _ 8 _ _ _ ⟨h', Int.toBytes_length _ _⟩ x.toInt
  have e : (frameR E.a).At b ⋆ (Above E ⋆ BodyS E st x S) =
      Eq ((Int.toBytes 8 x.toInt).At E.pact) ⋆ ((frameR E.a).At b ⋆ (Above E ⋆
      (CellsAt 8 E.g (words E.gw) n ⋆ (CellsAt 4 E.pl (arrInt st.lab) n ⋆
        (CellsAt 4 E.pp (arrInt st.ptn) n ⋆ (Eq ((Int.toBytes 4 (st.numcells : Int)).At E.pnc) ⋆
          S)))))) := by
    unfold BodyS cell; ecancel
  rw [e]; exact hs

/-- The slots of `Slots` are not `f`. -/
def NotSlot (f : FrameF) : Prop :=
  f ≠ .g ∧ f ≠ .lab ∧ f ≠ .ptn ∧ f ≠ .nc ∧ f ≠ .cnt ∧ f ≠ .lab8 ∧ f ≠ .sRbx ∧ f ≠ .sRbp ∧
    f ≠ .sR12 ∧ f ≠ .sR13 ∧ f ≠ .sR14 ∧ f ≠ .sR15

instance (f : FrameF) : Decidable (NotSlot f) := by unfold NotSlot; infer_instance

theorem Slots.set {f : FrameF} (h : Slots E b) (x : Int) (hf : NotSlot f) :
    Slots E (setF b f x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hf
  exact ⟨by rw [setF_ne _ _ (Ne.symm h1)]; exact h.g, by rw [setF_ne _ _ (Ne.symm h2)]; exact h.lab,
    by rw [setF_ne _ _ (Ne.symm h3)]; exact h.ptn, by rw [setF_ne _ _ (Ne.symm h4)]; exact h.nc,
    by rw [setF_ne _ _ (Ne.symm h5)]; exact h.cnt, by rw [setF_ne _ _ (Ne.symm h6)]; exact h.lab8,
    by rw [setF_ne _ _ (Ne.symm h7)]; exact h.rbx, by rw [setF_ne _ _ (Ne.symm h8)]; exact h.rbp,
    by rw [setF_ne _ _ (Ne.symm h9)]; exact h.r12, by rw [setF_ne _ _ (Ne.symm h10)]; exact h.r13,
    by rw [setF_ne _ _ (Ne.symm h11)]; exact h.r14, by rw [setF_ne _ _ (Ne.symm h12)]; exact h.r15⟩

/-- `Scal` after a store to a slot other than the three scalars. -/
theorem Scal.set {f : FrameF} {st' : RefineSt n} (h : Scal b st) (x : Int)
    (hf : f ≠ .code ∧ f ≠ .hint ∧ f ≠ .maxpos) (hc : st'.longcode = st.longcode)
    (hh : st'.hint = st.hint) (hm : st'.maxpos = st.maxpos) : Scal (setF b f x) st' :=
  ⟨by rw [setF_ne _ _ (Ne.symm hf.1), hc]; exact h.code, by rw [setF_ne _ _ (Ne.symm hf.2.1), hh]; exact h.hint,
    by rw [setF_ne _ _ (Ne.symm hf.2.2), hm]; exact h.maxpos⟩

/-- `Scal` after storing the code. -/
theorem Scal.setCode {st' : RefineSt n} (h : Scal b st) (x : BitVec 64)
    (hx : x = BitVec.ofNat 64 st'.longcode) (hh : st'.hint = st.hint)
    (hm : st'.maxpos = st.maxpos) : Scal (setF b .code x.toInt) st' :=
  ⟨by rw [setF_self, BitVec.ofInt_toInt, hx], by rw [setF_ne _ _ (by decide), hh]; exact h.hint,
    by rw [setF_ne _ _ (by decide), hm]; exact h.maxpos⟩

theorem At.mk' {w : BitVec 64} (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrom : s.rom = denseImage.romMem) (habs : Absent bitTbl 512 s.dmem) (hsl : Slots E b)
    (hsc : Scal b st) (hact : NautyVerified.Spec.SetRep (fun _ => w) 1 st.active)
    (hm : MemAt E b (Body E st w) s) : At E st w b s :=
  ⟨⟨hrsp, hdf, ⟨hrom, habs⟩⟩, hsl, hsc, hact, hm⟩

end Track4.Fn.Refine1
