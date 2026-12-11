import RecoverMachine
import HexGraphIso.Nauty.Search.State

namespace NautyVerified.Standalone

open Hex.GraphIso.Nauty

private def reopen (inf level : Nat) (p : Array Nat) (i : Nat) :=
  if level < p[i]! then p.set! i inf else p

private theorem recoverFold (inf level : Nat) (st : SearchState n κ) :
    (recoverPtn inf level st).ptn = (List.range' 0 n).foldl (reopen inf level) st.ptn := by
  have fold (xs : List Nat) (p : Array Nat) :
      (forIn xs p (fun i a => if a[i]! > level then pure (ForInStep.yield (a.set! i inf))
        else pure (ForInStep.yield a)) : Id (Array Nat)) = xs.foldl (reopen inf level) p := by
    induction xs generalizing p with
    | nil => rfl
    | cons i xs ih =>
      rw [List.forIn_cons, List.foldl_cons]
      unfold reopen
      split <;> exact ih _
  unfold recoverPtn
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, fold]
  rfl

private def Frame (orig mem : DataMem) (base : BitVec 64) (n : Nat) :=
  ∀ a w, OutsideLabels base n a w → Mem.loadInt mem a w = Mem.loadInt orig a w

private structure Image (orig : MachineData) (n : Nat) (s : MachineData)
    (p : Array Nat) (i : Nat) : Prop where
  regs : s.regs = {orig.regs with rax := .ofNat i}
  size : p.size = n
  values : ∀ j < n, p[j]! < 2^31
  labels : LabelsAt s.dmem orig.regs.rdi.toBitVec p
  frame : Frame orig.dmem s.dmem orig.regs.rdi.toBitVec n

private theorem chain {pc : Nat} {s : MachineData} {Q : MachineState → Prop}
    {P : MachineState → Prop}
    (run : RecoverAt pc s Q) (next : ∀ t, Q t → Eventually (step1 recoverExe) P t) :
    RecoverAt pc s P := eventually_trans _ _ _ _ run next

private theorem atPc {t : MachineState} {pc : Nat} {P : MachineState → Prop}
    (atTarget : t.pc = recoverExe.addrOf pc) (h : RecoverAt pc t.data P) :
    Eventually (step1 recoverExe) P t := by
  cases t
  simp only at atTarget
  subst_vars
  exact h

private theorem slotApart (base : BitVec 64) (j i : Nat) (jb : j < 2^32) (ib : i < 2^32)
    (ne : j ≠ i) : ByteDisjoint (labelSlot base j) 4 (labelSlot base i) 4 := by
  intro x hx y hy h
  unfold labelSlot at h
  rw [BitVec.add_assoc, BitVec.add_assoc] at h
  have h' : BitVec.ofNat 64 j * 4#64 + BitVec.ofNat 64 x = BitVec.ofNat 64 i * 4#64 + BitVec.ofNat 64 y := by bv_omega
  have e := congrArg BitVec.toNat h'
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at e
  change ((j % 2^64 * 4) % 2^64 + x % 2^64) % 2^64 =
    ((i % 2^64 * 4) % 2^64 + y % 2^64) % 2^64 at e
  omega

private theorem written {orig s : MachineData} {p : Array Nat} {n i inf : Nat}
    (im : Image orig n s p i) (valid : i < n) (fit : n < 2^32) (fi : inf < 2^31) :
    Image orig n {s with dmem := Mem.storeInt s.dmem (labelSlot orig.regs.rdi.toBitVec i) 4 inf}
      (p.set! i inf) i := by
  have hi : i < p.size := by have := im.size; omega
  refine ⟨im.regs, by simpa [Array.set!_eq_setIfInBounds] using im.size, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j < p.size := by have := im.size; omega
    by_cases eq : i = j
    · subst j
      simpa [Array.set!_eq_setIfInBounds, hi] using fi
    · simpa [Array.set!_eq_setIfInBounds, hi, hj', eq, Ne.symm eq, getElem!_def] using im.values j hj
  · intro j hj
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hj
    change Mem.loadInt (Mem.storeInt _ _ _ _) _ _ = _
    by_cases eq : i = j
    · subst j
      rw [load_store_same _ _ _ _ (by decide) (by omega) (by omega)]
      simp [Array.set!_eq_setIfInBounds, hi]
    · rw [load_store_other _ _ _ _ _ _ (slotApart _ _ _ (by have := im.size; omega) (by omega) (Ne.symm eq)), im.labels j hj]
      simp [Array.set!_eq_setIfInBounds, hj, eq]
  · intro a w sep
    change Mem.loadInt (Mem.storeInt _ _ _ _) _ _ = _
    rw [load_store_other _ _ _ _ _ _ (sep i valid), im.frame a w sep]

private theorem transportImage {orig s t : MachineData} {p : Array Nat} {n i : Nat}
    (im : Image orig n s p i) (regs : t.regs = s.regs) (mem : t.dmem = s.dmem) :
    Image orig n t p i := ⟨regs.trans im.regs, im.size, im.values, mem ▸ im.labels, mem ▸ im.frame⟩

private theorem recover_loop (orig : MachineData) (ra : Int64) (n inf level : Nat)
    (nb : n < 2^32) (lb : level < 2^31) (fb : inf < 2^31)
    (hn : BitVec.ofNat 32 orig.regs.rdx.toNat = BitVec.ofNat 32 n)
    (hl : BitVec.ofNat 32 orig.regs.rsi.toNat = BitVec.ofNat 32 level)
    (hf : BitVec.ofNat 32 orig.regs.rcx.toNat = BitVec.ofNat 32 inf)
    (ret : Mem.loadInt orig.dmem orig.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (apart : OutsideLabels orig.regs.rdi.toBitVec n orig.regs.rsp.toBitVec 8)
    (k i : Nat) (sum : i+k = n) (s : MachineData) (p : Array Nat) (im : Image orig n s p i) :
    RecoverAt 3 s fun t => t.pc = ra ∧
      t.data.regs = {orig.regs with rax := .ofNat n, rsp := orig.regs.rsp + 8} ∧
      LabelsAt t.data.dmem orig.regs.rdi.toBitVec ((List.range' i k).foldl (reopen inf level) p) ∧
      Frame orig.dmem t.data.dmem orig.regs.rdi.toBitVec n := by
  induction k generalizing i s p with
  | zero =>
    have eq : i = n := by omega
    subst i
    refine chain (recover_test s n n ?_ (by rw [im.regs]; exact hn) nb nb) ?_
    · rw [im.regs]
      simp [Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    intro t ht
    obtain ⟨pc, regs, mem⟩ := ht
    simp only [Nat.lt_irrefl, ite_false] at pc
    apply atPc pc
    refine chain (recover_return t.data ra ?_) ?_
    · rw [regs, im.regs, mem]
      exact (im.frame _ _ apart).trans ret
    intro u hu
    apply Eventually.done
    obtain ⟨atRa, r, m⟩ := hu
    rw [r, regs, im.regs, m, mem]
    exact ⟨atRa, rfl, im.labels, im.frame⟩
  | succ k ih =>
    have live : i < n := by omega
    have low {q : MachineData} (r : q.regs = {orig.regs with rax := .ofNat i}) :
        BitVec.ofNat 32 q.regs.rax.toNat = BitVec.ofNat 32 i := by
      rw [r]
      simp [Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    refine chain (recover_test s i n (low im.regs) (by rw [im.regs]; exact hn) (by omega) nb) ?_
    intro t ht
    obtain ⟨pc, regs, mem⟩ := ht
    simp only [live, ite_true] at pc
    apply atPc pc
    have it := transportImage im regs mem
    have read : Mem.loadInt t.data.dmem (labelSlot t.data.regs.rdi.toBitVec i) 4 = some (p[i]! : Int) := by
      rw [it.regs]
      exact it.labels i (by have := it.size; omega)
    refine chain (recover_value_test t.data i p[i]! level (by rw [it.regs]; rfl)
      (by rw [it.regs]; exact hl) read (it.values i live) lb) ?_
    intro u hu
    obtain ⟨upc, ur, um⟩ := hu
    have iu := transportImage it ur um
    have advance (v : MachineData) (a : Image orig n v (reopen inf level p i) i) :
        RecoverAt 9 v fun t => t.pc = ra ∧
          t.data.regs = {orig.regs with rax := .ofNat n, rsp := orig.regs.rsp + 8} ∧
          LabelsAt t.data.dmem orig.regs.rdi.toBitVec
            ((List.range' i (k+1)).foldl (reopen inf level) p) ∧
          Frame orig.dmem t.data.dmem orig.regs.rdi.toBitVec n := by
      refine chain (recover_increment v i (low a.regs) (by omega)) ?_
      intro q hq
      obtain ⟨back, qr, qm⟩ := hq
      apply atPc back
      apply ih (i+1) (by omega) q.data (reopen inf level p i)
      exact ⟨by rw [qr, a.regs], a.size, a.values, qm ▸ a.labels, qm ▸ a.frame⟩
    by_cases above : level < p[i]!
    · simp only [above, ite_true] at upc
      apply atPc upc
      refine chain (recover_store u.data i inf (by rw [iu.regs]; rfl)
        (by rw [iu.regs]; exact hf) ⟨_, by rw [ur, um]; exact read⟩ fb) ?_
      intro v hv
      obtain ⟨vpc, vr, vm⟩ := hv
      apply atPc vpc
      apply advance
      rw [reopen, ite_eq_left above]
      rw [iu.regs] at vm
      apply transportImage (written iu live nb fb) vr vm
    · simp only [above, ite_false] at upc
      apply atPc upc
      apply advance
      simpa [reopen, above] using iu

/-- The linked System V function returns the entire HexGraphIso recovered partition.
All registers other than RAX and RSP and every disjoint memory load are preserved. -/
theorem linked_recover_ptn_correct (s : MachineData) (st : SearchState n κ) (inf level : Nat)
    (ra : Int64) (size : st.ptn.size = n) (nb : n < 2^32) (lb : level < 2^31) (fb : inf < 2^31)
    (values : ∀ j < n, st.ptn[j]! < 2^31) (labels : LabelsAt s.dmem s.regs.rdi.toBitVec st.ptn)
    (hn : BitVec.ofNat 32 s.regs.rdx.toNat = BitVec.ofNat 32 n)
    (hl : BitVec.ofNat 32 s.regs.rsi.toNat = BitVec.ofNat 32 level)
    (hf : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 inf)
    (ret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (apart : OutsideLabels s.regs.rdi.toBitVec n s.regs.rsp.toBitVec 8) :
    RecoverAt 1 s fun t => t.pc = ra ∧
      t.data.regs = {s.regs with rax := .ofNat n, rsp := s.regs.rsp + 8} ∧
      LabelsAt t.data.dmem s.regs.rdi.toBitVec (recoverPtn inf level st).ptn ∧
      ∀ addr w, OutsideLabels s.regs.rdi.toBitVec n addr w →
        Mem.loadInt t.data.dmem addr w = Mem.loadInt s.dmem addr w := by
  rw [recoverFold]
  refine chain (recover_entry s) ?_
  intro t ht
  obtain ⟨pc, regs, mem⟩ := ht
  apply atPc pc
  apply recover_loop s ra n inf level nb lb fb hn hl hf ret apart n 0 (by omega)
  exact ⟨regs, size, values, mem ▸ labels, by intro a w _; rw [mem]⟩

end NautyVerified.Standalone
