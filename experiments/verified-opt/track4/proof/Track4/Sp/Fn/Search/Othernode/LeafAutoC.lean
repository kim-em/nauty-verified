import Track4.Sp.Fn.Search.Othernode.LeafAutoB
import Track4.Sp.Fn.Search.Othernode.LeafAutoB1
import Track4.Sp.Fn.Search.Othernode.LeafAutoB2
import Track4.Sp.Fn.Search.Othernode.LeafAutoB3
import Track4.Sp.Fn.Search.Othernode.BetterCopy

/-!
# `othernode0`: the scatter loop of the automorphism leaves (`L402908`, 452, and `L402df0`, 748)

`workperm[ref[i]] := lab[i]` for `i < n` (HexGraphIso's `scatter`, through `firstlab` on the
`autoFirst` path and `canonlab` on the `autoCanon` path). `r12` is `lab`, `r9` the reference
labelling, `rdi` `workperm`, `rsi = n`, `rax` the counter.

* `OSc`: the loop's memory (`workperm`'s cells `W` with `W ref[j] = lab[j]` for `j < i`) and the
  registers it keeps.
* `osc_step` (one iteration at `k ∈ {452, 748}`), `osc_loop` (to `k + 7`).
* `osc_final`: through a permutation `ref`, the cells are `scatterW ref lab w n`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (fp_conv)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at)

/-- The scatter loop's memory after `i` iterations and the registers it keeps. -/
structure OSc (pL pR pW : BitVec 64) (lab ref : Array Nat) (K : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  mem : ∃ W : Nat → Int, (s.dmem =⋆ CellsAt 4 pL (arrInt lab) n ⋆ (CellsAt 4 pR (arrInt ref) n ⋆
    (CellsAt 4 pW W n ⋆ K))) ∧ ∀ j < i, W ref[j]! = arrInt lab j
  r12 : s.regs.r12 = s0.regs.r12
  r9 : s.regs.r9 = s0.regs.r9
  rdi : s.regs.rdi = s0.regs.rdi
  r8 : s.regs.r8 = s0.regs.r8
  rsp : s.regs.rsp = s0.regs.rsp
  rbx : s.regs.rbx = s0.regs.rbx
  rbp : s.regs.rbp = s0.regs.rbp
  r13 : s.regs.r13 = s0.regs.r13
  r14 : s.regs.r14 = s0.regs.r14
  r15 : s.regs.r15 = s0.regs.r15
  df : s.df = s0.df

theorem osc_upd {lab ref : Array Nat} {n i : Nat} {W : Nat → Int}
    (hinj : ∀ a b, a < n → b < n → ref[a]! = ref[b]! → a = b) (hi : i < n)
    (hW : ∀ j < i, W ref[j]! = arrInt lab j) :
    ∀ j < i + 1, upd W ref[i]! (arrInt lab i) ref[j]! = arrInt lab j := by
  intro j hj
  simp only [upd]
  by_cases he : ref[j]! = ref[i]!
  · rw [if_pos he, hinj j i (by omega) hi he]
  · rw [if_neg he]
    exact hW j (by
      rcases Nat.lt_or_ge j i with h | h
      · exact h
      · exact absurd (by rw [show j = i by omega]) he)

/-- Through a permutation `ref`, the scattered cells are `scatterW ref lab w n`. -/
theorem osc_final {lab ref w : Array Nat} {n : Nat} {W : Nat → Int} (hsz : w.size = n)
    (hr : ∀ i < n, ref[i]! < n) (hrs : ∀ u < n, ∃ i < n, ref[i]! = u)
    (hW : ∀ j < n, W ref[j]! = arrInt lab j) :
    ∀ q < n, W q = arrInt (NautyVerified.Spec.scatterW ref lab w n) q := by
  have hinj := NautyVerified.Spec.surj_inj (f := fun i => ref[i]!) (fun i hi => hr i hi)
    (fun v hv => let ⟨i, hi, he⟩ := hrs v hv; ⟨i, hi, he⟩)
  intro q hq
  obtain ⟨j, hj, rfl⟩ := hrs q hq
  rw [hW j hj]
  simp only [arrInt]
  rw [NautyVerified.Spec.scatterW_at hsz (fun i hi => hr i hi) hinj n (Nat.le_refl _) j hj]

theorem osc_sext (x : Nat) (hx : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (x : Int)))) =
      BitVec.ofNat 64 x := by
  rw [Track4.Sp.IO.ofInt_cell4]; exact signExtend_ofNat32' hx

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- One iteration of the scatter loop at `k` (452 or 748): `workperm[ref[i]] := lab[i]`. -/
theorem osc_step (k : Nat) (hk : k = 452 ∨ k = 748) (pL pR pW : BitVec 64) (lab ref : Array Nat)
    (K : Mem 64 → Prop) (n : Nat) (s0 : MachineData) (hr12 : s0.regs.r12.toBitVec = pL)
    (hr9 : s0.regs.r9.toBitVec = pR) (hrdi : s0.regs.rdi.toBitVec = pW)
    (hn : n < 2 ^ 31) (href : ∀ j < n, ref[j]! < n)
    (hinj : ∀ a b, a < n → b < n → ref[a]! = ref[b]! → a = b)
    (i : Nat) (hi : i < n) (s : MachineData) (h : OSc pL pR pW lab ref K n s0 i s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n) (Q : MachineState → Prop)
    (hk : ∀ s', OSc pL pR pW lab ref K n s0 (i + 1) s' →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1) → s'.regs.rsi = s.regs.rsi →
      Eventually (step1 chunk019.toExecutable) Q
        ⟨s', chunk019.toExecutable.addrOf (if i + 1 < n then k else k + 7)⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf k⟩ := by
  have hk' : Track4.Fn.Refine1.Place.Hd _ := hk
  clear hk
  have hr12' : s.regs.r12.toBitVec = pL := by rw [h.r12]; exact hr12
  have hr9' : s.regs.r9.toBitVec = pR := by rw [h.r9]; exact hr9
  have hrdi' : s.regs.rdi.toBitVec = pW := by rw [h.rdi]; exact hrdi
  obtain ⟨W, hmem, hW⟩ := h.mem
  obtain ⟨F1, h1⟩ := CellsAt.load hmem (i := i) hi
  have hm2 : s.dmem =⋆ CellsAt 4 pR (arrInt ref) n ⋆ (CellsAt 4 pL (arrInt lab) n ⋆
      (CellsAt 4 pW W n ⋆ K)) := fp_conv (by ac_rfl) hmem
  obtain ⟨F2, h2⟩ := CellsAt.load hm2 (i := i) hi
  have hm3 : s.dmem =⋆ CellsAt 4 pW W n ⋆ (CellsAt 4 pL (arrInt lab) n ⋆
      (CellsAt 4 pR (arrInt ref) n ⋆ K)) := fp_conv (by ac_rfl) hmem
  have hri := href i hi
  obtain ⟨F3, h3⟩ := CellsAt.load hm3 (i := ref[i]!) hri
  have hsx : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt ref i)))) =
      BitVec.ofNat 64 ref[i]! := osc_sext _ (by omega)
  rcases hk with rfl | rfl
  all_goals
    sym =>
    kstep 2
    case h_mem => tactic =>
      refine sep_at h1 ?_
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hr12', hrax, bsc1, bsc4]
      bcaddr
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at h2 ?_
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hr9', hrax, bsc1, bsc4]
      bcaddr
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [hsx]
    sym =>
    kstep 1
    tactic =>
    rename_i x _
    have hx : x = BitVec.ofNat 64 (i + 1) := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrax]
      bv_omega
    clear_value x; subst hx
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at h3 ?_
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', bsc1, bsc4]
      bcaddr
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    refine Track4.Fn.Refine1.Place.ckpt' fun s' hs => ?_
    have hm4 : s'.dmem =⋆ CellsAt 4 pL (arrInt lab) n ⋆ (CellsAt 4 pR (arrInt ref) n ⋆
        (CellsAt 4 pW (upd W ref[i]! (arrInt lab i)) n ⋆ K)) := by
      subst hs
      refine fp_conv (by ac_rfl) (store_at (a' := cellAddr 4 pW ref[i]!) ?_
        (store_bytes (v' := arrInt lab i) ?_ (CellsAt.store hm3 hri _)))
      · simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64,
          BitVec.ofInt_toInt, BitVec.setWidth_eq, hrdi', bsc1, bsc4]
        bcaddr
      · first | (rw [cp_val]; exact cp_bytes _) | exact cp_bytes _
    have hO : OSc pL pR pW lab ref K n s0 (i + 1) s' :=
      ⟨⟨_, hm4, osc_upd hinj hi hW⟩, by subst hs; exact h.r12, by subst hs; exact h.r9,
        by subst hs; exact h.rdi, by subst hs; exact h.r8, by subst hs; exact h.rsp,
        by subst hs; exact h.rbx, by subst hs; exact h.rbp, by subst hs; exact h.r13,
        by subst hs; exact h.r14, by subst hs; exact h.r15, by subst hs; exact h.df⟩
    have hra : s'.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1) := by subst hs; rfl
    have hrs : s'.regs.rsi = s.regs.rsi := by subst hs; rfl
    have hrs' : s'.regs.rsi.toBitVec = BitVec.ofNat 64 n := by rw [hrs]; exact hrsi
    clear hs hm4 hm3 hm2 h1 h2 h3 hmem
    sym =>
    kstep 1
    tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 64 n - BitVec.ofNat 64 (i + 1) := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrs', hra,
        Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear_value v; subst hv
    sym =>
    kstep 1
    tactic =>
    simp only [cond_z64, Track4.Fn.Refine1.Place.ofN64_inj (show n < 2 ^ 64 by omega)
      (show i + 1 < 2 ^ 64 by omega)]
    by_cases hlt : i + 1 < n
    · simp only [decide_eq_false (show ¬n = i + 1 by omega), Bool.not_false, ↓reduceIte]
      sym => kstep 0; tactic =>
      first
        | rw [show (452 : Nat) = if i + 1 < n then 452 else 452 + 7 from (if_pos hlt).symm]
        | rw [show (748 : Nat) = if i + 1 < n then 748 else 748 + 7 from (if_pos hlt).symm]
      exact hk' _ ⟨hO.mem, hO.r12, hO.r9, hO.rdi, hO.r8, hO.rsp, hO.rbx, hO.rbp, hO.r13, hO.r14,
        hO.r15, hO.df⟩ hra hrs
    · simp only [decide_eq_true (show n = i + 1 by omega), Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      first
        | rw [show chunk019.toExecutable.addrOf (if i + 1 < n then 452 else 452 + 7) =
            chunk019.toExecutable.addrOf 459 by rw [ite_eq_right_iff.2 (fun h => absurd h hlt)]] at hk'
        | rw [show chunk019.toExecutable.addrOf (if i + 1 < n then 748 else 748 + 7) =
            chunk019.toExecutable.addrOf 755 by rw [ite_eq_right_iff.2 (fun h => absurd h hlt)]] at hk'
      sym => kstep 0; tactic =>
      exact hk' _ ⟨hO.mem, hO.r12, hO.r9, hO.rdi, hO.r8, hO.rsp, hO.rbx, hO.rbp, hO.r13, hO.r14,
        hO.r15, hO.df⟩ hra hrs

/-- **The scatter loop** at `k` (452 or 748), from iteration `i` to its exit `k + 7`. -/
theorem osc_loop (k : Nat) (hk : k = 452 ∨ k = 748) (pL pR pW : BitVec 64) (lab ref : Array Nat)
    (K : Mem 64 → Prop) (n : Nat) (s0 : MachineData) (hr12 : s0.regs.r12.toBitVec = pL)
    (hr9 : s0.regs.r9.toBitVec = pR) (hrdi : s0.regs.rdi.toBitVec = pW)
    (hn : n < 2 ^ 31) (href : ∀ j < n, ref[j]! < n)
    (hinj : ∀ a b, a < n → b < n → ref[a]! = ref[b]! → a = b) (Q : MachineState → Prop) :
    ∀ (d i : Nat), n - i = d → i < n → ∀ (s : MachineData), OSc pL pR pW lab ref K n s0 i s →
      s.regs.rax.toBitVec = BitVec.ofNat 64 i → s.regs.rsi.toBitVec = BitVec.ofNat 64 n →
      (∀ s', OSc pL pR pW lab ref K n s0 n s' → s'.regs.rsi = s.regs.rsi →
        Eventually (step1 chunk019.toExecutable) Q ⟨s', chunk019.toExecutable.addrOf (k + 7)⟩) →
      Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf k⟩ := by
  intro d
  induction d with
  | zero => intro i hd hi; omega
  | succ d ih =>
    intro i hd hi s h hrax hrsi hkk
    refine osc_step k hk pL pR pW lab ref K n s0 hr12 hr9 hrdi hn href hinj i hi s h hrax hrsi Q ?_
    intro s' h' hrax' hrs'
    by_cases hlt : i + 1 < n
    · rw [if_pos hlt]
      exact ih (i + 1) (by omega) hlt s' h' hrax' (by rw [hrs']; exact hrsi)
        (fun s'' h'' hr'' => hkk s'' h'' (by rw [hr'', hrs']))
    · rw [ite_eq_right_iff.2 (fun h => absurd h hlt)]
      have he : i + 1 = n := by omega
      rw [he] at h'
      exact hkk s' h' hrs'

end C

end Track4.Sp.Search.Othernode
