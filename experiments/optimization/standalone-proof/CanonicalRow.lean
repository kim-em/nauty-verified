import CanonicalBits
import HexGraphIso.Nauty.Cert.CanonForm

namespace NautyVerified.Standalone.CanonCompare
open Kraken.X64.Parser LinkedSearch Hex.GraphIso.Nauty NautyVerified.Spec
local instance : Kraken.WellFormedLayout search := layout
set_option maxRecDepth 100000

private theorem mask_bit (k j : Nat) (hk : k < 64) (hj : j < 64) :
    (mask k).toBitVec.getLsbD j = decide (k=j) := by
  change (BitVec.ofNat 64 (2^k)).getLsbD j = _
  rw [BitVec.getLsbD_ofNat]
  simp [hj,Nat.testBit_two_pow,eq_comm]

private theorem added_bit (acc : UInt64) (k j : Nat) (hit : Bool) (hk : k < 64) (hj : j < 64) :
    (addEdge acc (mask k) hit).toBitVec.getLsbD j = (acc.toBitVec.getLsbD j || (hit && decide (k=j))) := by
  cases hit <;> simp [addEdge, UInt64.toBitVec_or,BitVec.getLsbD_or,mask_bit k j hk hj]

theorem collect_bit (n : Nat) (edge : Nat → Bool) (k c j : Nat) (acc : UInt64) (hk : k ≤ 64) (hj : j < 64) :
    (collect n edge k c acc).toBitVec.getLsbD j = (acc.toBitVec.getLsbD j ||
      (decide (j < k) && decide (c + (k-1-j) < n) && edge (c+(k-1-j)))) := by
  induction k generalizing c acc with
  | zero => simp [collect]
  | succ k ih =>
    rw [collect]
    by_cases cn : c < n
    · rw [if_pos cn, ih _ _ (by omega), added_bit _ k j _ (by omega) hj]
      by_cases b : j < k
      · have eq : c+1 + (k-1-j) = c+(k+1-1-j) := by omega
        simp [b,eq,show k ≠ j by omega,show j < k+1 by omega]
      · by_cases eq : j=k
        · subst j
          simp [cn]
        · simp [b,show k ≠ j by omega,show ¬ j < k+1 by omega]
    · simp [cn,show ¬c+(k-j)<n by omega]

/-- A permutation of the labels makes the candidate bit read from the
original graph equal to membership in the reference relabelled row. -/
theorem ordered_mem (ctx : Ctx n) (lab : Array Nat) (i c : Nat)
    (hinj : ∀ a b, a < n → b < n → lab[a]! = lab[b]! → a = b)
    (onto : ∀ v < n, ∃ a < n, lab[a]! = v)
    (bound : ∀ a < n, lab[a]! < n) (sz : lab.size = n) (hc : c < n) :
    (orderedRow ctx lab i).mem c = ctx.g[lab[i]!]!.mem lab[c]! := by
  have inv (a : Nat) (ha : a < n) : (invPerm lab)[lab[a]!]! = a := by
    apply getElem!_invPerm lab
    · simpa [sz] using hinj
    · simpa [sz] using ha
    · simpa [sz] using bound a ha
  rw [orderedRow,VSet.permset,VSet.mem_image,Bool.eq_iff_iff]
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv,⟨mem,pre⟩,inbounds⟩
    obtain ⟨a,ha,rfl⟩ := onto v hv
    rw [inv a ha] at pre
    simpa [pre] using mem
  · intro yes
    exact ⟨lab[c]!,bound c hc,⟨yes,inv c hc⟩,by simpa only [inv c hc] using hc⟩

theorem collect_dense (ctx : Ctx n) (lab : Array Nat) (i w : Nat)
    (hinj : ∀ a b, a < n → b < n → lab[a]! = lab[b]! → a = b)
    (onto : ∀ v < n, ∃ a < n, lab[a]! = v)
    (bound : ∀ a < n, lab[a]! < n) (sz : lab.size = n) :
    (collect n (fun c => ctx.g[lab[i]!]!.mem lab[c]!) 64 (64*w) 0).toBitVec =
      denseRowWord (orderedRow ctx lab i).toNat w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [collect_bit n _ 64 _ j _ (by omega) hj]
  have h := denseRowWord_mem (orderedRow ctx lab i) (64*w + (63-j))
  rw [show (64*w+(63-j))/64=w by omega, show (64*w+(63-j))%64=63-j by omega,
    BitVec.getMsbD_eq_getLsbD] at h
  simp only [show 63-j<64 by omega,decide_true,Bool.true_and,show 64-1-(63-j)=j by omega] at h
  rw [h]
  by_cases hc : 64*w+(63-j)<n
  · rw [ordered_mem ctx lab i _ hinj onto bound sz hc]
    simp [hc,hj]
  · rw [VSet.mem_of_ge (s := orderedRow ctx lab i) (v := 64*w+(63-j)) (by omega)]
    simp [hc,hj]

private theorem begin_word (s : MachineData) :
    Sweep.At search 396 s fun t => t.pc = executable.addrOf 399 ∧ t.data.regs =
      {s.regs with rbx := 0, r11 := mask 63} ∧ t.data.dmem = s.dmem := by
  have lbl : search[396]? = some (.label (Sweep.labelAt search 396)) := rfl
  have clear : search[397]? = some ⸨dir| xorl %ebx, %ebx ⸩ := rfl
  have init : search[398]? = some ⸨dir| movabsq $-9223372036854775808, %r11 ⸩ := rfl
  apply step_at lbl
  apply step_at clear
  sym => kstep 0; tactic =>
    apply step_at init
    sym => kstep 0; tactic =>
      apply Eventually.done
      simp (config := {zetaDelta := true}) [mask]
      rfl

private theorem modeCompare (s : MachineData) (mode : s.regs.rbp = 0) :
    Sweep.At search 414 s fun t => t.pc = executable.addrOf 419 ∧ t.data.regs = s.regs ∧ t.data.dmem = s.dmem := by
  have lbl : search[414]? = some (.label (Sweep.labelAt search 414)) := rfl
  have test : search[415]? = some ⸨dir| testl %ebp, %ebp ⸩ := rfl
  have je : search[416]? = some (.instr (.regular .W64 .W64 (.jcc .e (Sweep.labelAt search 419)))) := rfl
  have loc : search.findIdx? (·.isLabel (Sweep.labelAt search 419)) = some 419 := by decide +kernel
  apply step_at lbl
  apply step_at test
  sym => kstep 0; tactic =>
    apply Sweep.branch _ je loc
    simp (config := {zetaDelta := true}) [CondCode.interp,mode]
    exact Eventually.done _ ⟨rfl,rfl,rfl⟩

structure Labels (n : Nat) (lab : Array Nat) : Prop where
  inj : ∀ a b, a < n → b < n → lab[a]! = lab[b]! → a = b
  onto : ∀ v < n, ∃ a < n, lab[a]! = v
  bound : ∀ a < n, lab[a]! < n
  size : lab.size = n

def lab32 (lab : Array Nat) (j : Nat) := BitVec.ofNat 32 lab[j]!

/-- At any word boundary including the trailing partial word, execute the native
row builder to the actual compare instruction. The register contains the dense
word of HexGraphIso's permuted candidate row. -/
theorem candidate_word (s : MachineData) (ctx : Ctx n) (lab : Array Nat) (i w : Nat)
    (nb : n < 2^31) (start : 64*w < n) (col : s.regs.r10 = .ofNat (64*w))
    (perm : Labels n lab) (mode : s.regs.rbp = 0)
    (μ : RowMemory s.dmem (region s) n (lab32 lab) ctx.g[lab[i]!]!) :
    Sweep.At search 396 s fun t => t.pc = executable.addrOf 419 ∧
      t.data.regs.rbx.toBitVec = denseRowWord (orderedRow ctx lab i).toNat w ∧
      t.data.regs.r10 = .ofNat (min (64*w + 64) n) ∧ region t.data = region s ∧ t.data.dmem = s.dmem := by
  apply eventually_trans _ _ _ _ (begin_word s)
  rintro ⟨d,pc⟩ ⟨loc,rg,dm⟩
  change pc = _ at loc
  subst pc
  change d.regs = _ at rg
  change d.dmem = s.dmem at dm
  have r : region d = region s := by simp [region,rg]
  apply eventually_trans _ _ _ _ (collect_loop d n (64*w) 63 _ _ nb (by omega) (by decide)
    (by simpa [rg] using col) (by simp [rg]) (by simpa only [r,dm] using μ))
  rintro ⟨e,pc⟩ ⟨done_,bits,ix,r',dm'⟩
  change pc = _ at done_
  subst pc
  change region e = _ at r'
  change e.regs.rbx = _ at bits
  change e.dmem = _ at dm'
  have rr := r'.trans r
  apply eventually_weaken _ _ _ _ _ (modeCompare e ((congrArg Region.mode rr).trans mode))
  rintro t ⟨target,regs,mem⟩
  refine ⟨target,?_,?_,by simp [region,regs] at rr ⊢; exact rr,mem.trans (dm'.trans dm)⟩
  rotate_left
  · rw [regs]
    simpa only [Nat.max_eq_left (Nat.le_of_lt start), Nat.add_assoc] using ix
  rw [regs,bits,rg]
  have ext (k c : Nat) (acc : UInt64) :
      collect n (fun c => ctx.g[lab[i]!]!.mem (lab32 lab c).toNat) k c acc =
      collect n (fun c => ctx.g[lab[i]!]!.mem lab[c]!) k c acc := by
    induction k generalizing c acc with
    | zero => rfl
    | succ k ih =>
      rw [collect,collect]
      by_cases h : c < n
      · have v := perm.bound c h
        simp [h,lab32, Nat.mod_eq_of_lt (show lab[c]! < 4294967296 by omega)]
        exact ih _ _
      · simp [h]
  rw [ext]
  exact collect_dense ctx lab i w perm.inj perm.onto perm.bound perm.size

/-- On the first word which distinguishes the candidate and incumbent, the
linked block reads real label and graph memory, constructs the candidate
word, compares it, returns and writes the reference classification. -/
theorem candidate_classification (s : MachineData) (ctx : Ctx n) (st : Search n) (level i j m : Nat)
    (offPath : st.eqlevFirst ≠ level) (tie : st.compCanon = 0) (depth : st.canonlevel ≤ level)
    (nb : n < 2^31) (start : 64*j < n) (rowBound : i < n) (wordBound : j < m) (width : n ≤ 64*m)
    (rows : ∀ k < i, (orderedRow ctx st.lab k).rowCmp (updated ctx st)[k]! = .eq)
    (equalWords : ∀ k < j, denseRowWord (orderedRow ctx st.lab i).toNat k = denseRowWord (updated ctx st)[i]!.toNat k)
    (diff : denseRowWord (orderedRow ctx st.lab i).toNat j ≠ denseRowWord (updated ctx st)[i]!.toNat j)
    (col : s.regs.r10 = .ofNat (64*j)) (perm : Labels n st.lab) (mode : s.regs.rbp = 0)
    (μ : RowMemory s.dmem (region s) n (lab32 st.lab) ctx.g[st.lab[i]!]!)
    (stored : Mem.loadInt s.dmem s.regs.rdi.toBitVec 8 = some ((denseRowWord (updated ctx st)[i]!.toNat j).toNat : Int))
    (v15 bp bx : UInt64) (frame : Frame s v15 bp bx (executable.addrOf 211))
    (slot : ∃ u, Mem.loadInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 = some u) :
    let less := (denseRowWord (orderedRow ctx st.lab i).toNat j).toNat < (denseRowWord (updated ctx st)[i]!.toNat j).toNat
    let sign : Int := if less then -1 else 1
    let leaf := if less then Generic.Leaf.bad else Generic.Leaf.better i
    Sweep.At search 396 s fun t => t.pc = executable.addrOf (if less then 249 else 245) ∧
      t.data.dmem = Mem.storeInt s.dmem (s.regs.r14.toBitVec + 124#64) 4 sign ∧
      classify ctx level n st = (leaf, {st with canong := updated ctx st, samerows := n, compCanon := sign}) := by
  apply eventually_trans _ _ _ _ (candidate_word s ctx st.lab i j nb start col perm mode μ)
  rintro ⟨d,pc⟩ ⟨at_,got,next,rg,dm⟩
  change pc = _ at at_
  subst pc
  change d.regs.rbx.toBitVec = _ at got
  change region d = region s at rg
  change d.dmem = s.dmem at dm
  have rdi : d.regs.rdi = s.regs.rdi := congrArg Region.output rg
  have rsp : d.regs.rsp = s.regs.rsp := congrArg Region.stack rg
  have r14 : d.regs.r14 = s.regs.r14 := congrArg Region.searchState rg
  have rep (v : VSet n) : SetRep (denseRowWord v.toNat) m v := ⟨width,fun x _ => denseRowWord_mem v x⟩
  apply eventually_weaken _ _ _ _ _ (mismatch_classification d ctx st level i j m offPath tie depth rowBound
    wordBound _ _ rows (rep _) (rep _) equalWords diff got (by simpa only [dm,rdi] using stored)
    v15 bp bx (by
      obtain ⟨a,b,c,h⟩ := frame
      exact ⟨by simpa only [dm,rsp] using a,by simpa only [dm,rsp] using b,
        by simpa only [dm,rsp] using c,by simpa only [dm,rsp] using h⟩)
    (by simpa only [dm,r14] using slot))
  intro t h
  simpa only [dm,r14] using h

end NautyVerified.Standalone.CanonCompare
