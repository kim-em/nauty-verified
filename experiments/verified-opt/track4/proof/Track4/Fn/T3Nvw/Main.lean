import Track4.Fn.T3Nvw.Br

/-!
# `t3_nvw`: the whole body (any layout of `nvwProgK`)

`v_body`: from the entry, either `VDone` (returned, `decimal x ++ [10]` appended to `outbuf` and
`outlen` updated, for every signed 64-bit `x`) or `Old` (at the fallback jump's target, the old
`nv_write`, with the entry state up to scratch registers) when `outlen > 65504`.

The segments: `n_entry` (0..10) → `n_div` (10..37) → `s_lead` (37..58) → `v_lead` (58..70) →
`v_br` (70..73) → `c = 0`: `v_fin`; `c = 1`: `v_one`, `s_low`, `v_low`, `v_fin`;
`c = 2`: `s_mid`, `v_mid`, `v_one`, `s_low`, `v_low`, `v_fin`.
-/

namespace Track3.Nvw
open Kraken (WellFormedLayout Layout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (cell decimal)
open Track4.IO
open Track4.Fn (lsd ovw decimal_lsd)
open Track3.NvWrite (Hid Fx Old)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- An overwrite at the end of a known prefix. -/
theorem ovw_snoc (B D T : List UInt8) (P n : Nat) (hT : B.take P = T) (hn : D.length = n)
    (h : P + n ≤ B.length) :
    (ovw B P D).take (P + n) = T ++ D ∧ (ovw B P D).length = B.length := by
  subst hn
  refine ⟨?_, ovw_length B D P h⟩
  rw [ovw_take B D P D.length (Nat.le_refl _) h, hT, List.take_of_length_le (Nat.le_refl _)]

theorem lpad_rev_length (r : Nat) : (lpad 8 r).reverse.length = 8 := by
  rw [List.length_reverse, lpad_length]

/-- The digits after the lead chunk. -/
def Dc (c r2 r1 : Nat) : List UInt8 :=
  if c = 0 then [] else if c = 1 then (lpad 8 r1).reverse else (lpad 8 r2).reverse ++ (lpad 8 r1).reverse

theorem lsd_split (v : Nat) (h1 : 1 ≤ v / 100000000) :
    lsd v = lpad 8 (v % 100000000) ++ lsd (v / 100000000) := by
  have h8 : (10 : Nat) ^ 8 = 100000000 := by decide
  have hv : v = v / 100000000 * 10 ^ 8 + v % 100000000 := by rw [h8]; omega
  have h := lsd_append 8 (v / 100000000) (v % 100000000) h1 (by rw [h8]; omega)
  rw [← hv] at h
  exact h

theorem lsd_chunks (u c lead r2 r1 : Nat) (h : Ch u c lead r2 r1) (hl : 1 ≤ lead) :
    (lsd u).reverse = (lsd lead).reverse ++ Dc c r2 r1 := by
  obtain ⟨_, h⟩ := h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl, rfl⟩
  · simp [Dc]
  · rw [lsd_split u hl, List.reverse_append]
    simp [Dc]
  · rw [lsd_split u (by omega), lsd_split (u / 100000000) hl, List.reverse_append, List.reverse_append]
    simp [Dc]

/-- Returned, with `outbuf`'s first `n` bytes `T` and `outlen = n`. -/
def VPost (s : MachineData) (ra : Int64) (G : Mem 64 → Prop) (n : Nat) (T : List UInt8)
    (st : MachineState) : Prop :=
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧ SavedRegs s st.data ∧
    st.data.df = s.df ∧ st.data.rom = s.rom ∧
    (∃ B : List UInt8, B.length = 65536 ∧ B.take n = T ∧
      (st.data.dmem =⋆ cell 8 outlenA (n : Int) ⋆
        (Eq (B.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G)))) ∧
    SameKeys s.dmem st.data.dmem

/-- `t3_nvw`'s result: `decimal x ++ [10]` after the first `L` bytes. -/
def VDone (s : MachineData) (x : Int) (L : Nat) (buf : List UInt8) (ra : Int64) (G : Mem 64 → Prop)
    (st : MachineState) : Prop :=
  L + (decimal x).length + 1 ≤ 65536 ∧
    VPost s ra G (L + (decimal x).length + 1) (buf.take L ++ (decimal x ++ [10])) st

theorem buf1_take (buf : List UInt8) (hb : buf.length = 65536) (L : Nat) (hL : L + 1 ≤ 65536) (x : Int) :
    (buf1 buf L x).take (L + sg x) = buf.take L ++ (if x < 0 then [45] else []) ∧
      (buf1 buf L x).length = 65536 := by
  by_cases h : x < 0
  · simp only [buf1, sg, h, ↓reduceIte]
    obtain ⟨e1, e2⟩ := ovw_snoc buf [45] (buf.take L) L 1 rfl rfl (by omega)
    exact ⟨e1, e2.trans hb⟩
  · simp only [buf1, sg, h, ↓reduceIte, Nat.add_zero, List.append_nil]
    constructor <;> simp [hb]

section
variable {kq kh kt kc km kd kw kM kA kp kr : Int64}
  [WellFormedLayout (nvwProgK kq kh kt kc km kd kw kM kA kp kr)]
local notation "NP" => nvwProgK kq kh kt kc km kd kw kM kA kp kr
local notation "nA " k:max => nvA kq kh kt kc km kd kw kM kA kp kr k

theorem m_fin (s d : MachineData) (ra : Int64) (G : Mem 64 → Prop) (P L : Nat) (T B : List UInt8)
    (hf : Fk s d) (hk : SameKeys s.dmem d.dmem) (hP : P + 1 ≤ 65536)
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P) (hb : B.length = 65536)
    (hT : B.take P = T)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (B.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 (NP).toExecutable) (VPost s ra G (P + 1) (T ++ [10])) ⟨d, nA 122⟩ := by
  rw [← hf.rsp] at hm
  refine _root_.eventually_weaken _ _ _ _ (fun st h => ?_) (v_fin d P L hP hr9 B hb ra G hm)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h
  obtain ⟨e1, e2⟩ := ovw_snoc B [10] T P 1 hT rfl (by omega)
  rw [hf.rsp] at p6
  exact ⟨p1, by rw [p2, hf.rsp], Track3.NvWrite.saved_trans hf.saved p3, by rw [p4, hf.df],
    by rw [p5, hf.rom], ⟨_, by rw [e2, hb], e1, p6⟩, sameKeys_trans hk p7⟩

theorem m_low (s d : MachineData) (ra : Int64) (G : Mem 64 → Prop) (r1 P L : Nat) (T B : List UInt8)
    (hr1 : r1 < 100000000) {Kh Kt Kc Km Kd Kw KP KR : Nat}
    (hK : KS kh kt kc km kd kw kp kr Kh Kt Kc Km Kd Kw KP KR)
    (hf : Fk s d) (hk : SameKeys s.dmem d.dmem) (hP : P + 9 ≤ 65536)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 r1)
    (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 3472328296227680304)
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P) (hb : B.length = 65536)
    (hT : B.take P = T)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (B.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 (NP).toExecutable)
      (VPost s ra G (P + 8 + 1) (T ++ (lpad 8 r1).reverse ++ [10])) ⟨d, nA 99⟩ := by
  refine s_low d r1 hr1 hK hrsi _ ⟨fun d1 hf1 _ _ h11 _ hrsi1 => ?_⟩
  refine v_low d1 r1 P L 3472328296227680304 hr1 (by omega) rfl (by rw [h11]; exact hr11) hrsi1
    (by rw [hf1.r9]; exact hr9) B hb _ (by rw [hf1.dmem]; exact hm) _
    ⟨fun d2 hf2 _ _ _ hr92 hm2 hk2 => ?_⟩
  obtain ⟨e1, e2⟩ := ovw_snoc B _ T P 8 hT (lpad_rev_length r1) (by omega)
  exact m_fin s d2 ra G (P + 8) L _ _ (hf.trans (hf1.fk.trans hf2))
    (sameKeys_trans hk (by rw [← hf1.dmem]; exact hk2)) (by omega) hr92 (by rw [e2, hb]) e1 hm2

theorem m_one (s d : MachineData) (ra : Int64) (G : Mem 64 → Prop) (r1 P L : Nat) (T B : List UInt8)
    (hr1 : r1 < 100000000) {Kh Kt Kc Km Kd Kw KP KR : Nat}
    (hK : KS kh kt kc km kd kw kp kr Kh Kt Kc Km Kd Kw KP KR)
    (hf : Fk s d) (hk : SameKeys s.dmem d.dmem) (hP : P + 9 ≤ 65536)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 r1)
    (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 3472328296227680304)
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P) (hb : B.length = 65536)
    (hT : B.take P = T)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (B.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 (NP).toExecutable)
      (VPost s ra G (P + 8 + 1) (T ++ (lpad 8 r1).reverse ++ [10])) ⟨d, nA 97⟩ :=
  v_one d _ ⟨m_low s { d with regs := { d.regs with rsi := d.regs.r10 } } ra G r1 P L T B hr1 hK
    ⟨hf.rsp, hf.df, hf.rom, hf.saved⟩ hk hP hr10 hr11 hr9 hb hT hm⟩

theorem m_mid (s d : MachineData) (ra : Int64) (G : Mem 64 → Prop) (r2 r1 P L : Nat) (T B : List UInt8)
    (hr2 : r2 < 100000000) (hr1 : r1 < 100000000) {Kh Kt Kc Km Kd Kw KP KR : Nat}
    (hK : KS kh kt kc km kd kw kp kr Kh Kt Kc Km Kd Kw KP KR)
    (hf : Fk s d) (hk : SameKeys s.dmem d.dmem) (hP : P + 17 ≤ 65536)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 r2)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 r1)
    (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 3472328296227680304)
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P) (hb : B.length = 65536)
    (hT : B.take P = T)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (B.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 (NP).toExecutable)
      (VPost s ra G (P + 8 + 8 + 1) (T ++ (lpad 8 r2).reverse ++ (lpad 8 r1).reverse ++ [10]))
      ⟨d, nA 74⟩ := by
  refine s_mid d r2 hr2 hK hrsi _ ⟨fun d1 hf1 _ h10 h11 _ hrsi1 => ?_⟩
  refine v_mid d1 r2 P L 3472328296227680304 hr2 (by omega) rfl (by rw [h11]; exact hr11) hrsi1
    (by rw [hf1.r9]; exact hr9) B hb _ (by rw [hf1.dmem]; exact hm) _
    ⟨fun d2 hf2 _ h10' h11' hr92 hm2 hk2 => ?_⟩
  obtain ⟨e1, e2⟩ := ovw_snoc B _ T P 8 hT (lpad_rev_length r2) (by omega)
  exact m_one s d2 ra G r1 (P + 8) L _ _ hr1 hK (hf.trans (hf1.fk.trans hf2))
    (sameKeys_trans hk (by rw [← hf1.dmem]; exact hk2)) (by omega) (by rw [h10', h10]; exact hr10)
    (by rw [h11', h11]; exact hr11) hr92 (by rw [e2, hb]) e1 hm2

theorem m_br (s d : MachineData) (ra : Int64) (G : Mem 64 → Prop) (c r2 r1 P L : Nat) (T B : List UInt8)
    (hc : c ≤ 2) (hr2 : c = 2 → r2 < 100000000) (hr1 : 1 ≤ c → r1 < 100000000)
    {Kh Kt Kc Km Kd Kw KP KR : Nat} (hK : KS kh kt kc km kd kw kp kr Kh Kt Kc Km Kd Kw KP KR)
    (hf : Fk s d) (hk : SameKeys s.dmem d.dmem) (hP : P + 17 ≤ 65536)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 r2)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 r1)
    (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 3472328296227680304)
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P) (hb : B.length = 65536)
    (hT : B.take P = T)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (B.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 (NP).toExecutable)
      (VPost s ra G (P + 8 * c + 1) (T ++ Dc c r2 r1 ++ [10])) ⟨d, nA 70⟩ := by
  refine v_br d c hc hr8 _ ⟨fun st h0 => ?_⟩ ⟨fun st h1 => ?_⟩ ⟨fun st h2 => ?_⟩
  · subst h0
    rw [show P + 8 * 0 + 1 = P + 1 by omega, show Dc 0 r2 r1 = [] by simp [Dc], List.append_nil]
    exact m_fin s { d with status := st } ra G P L T B ⟨hf.rsp, hf.df, hf.rom, hf.saved⟩ hk (by omega)
      hr9 hb hT hm
  · subst h1
    rw [show P + 8 * 1 + 1 = P + 8 + 1 by omega, show Dc 1 r2 r1 = (lpad 8 r1).reverse by simp [Dc]]
    exact m_one s { d with status := st } ra G r1 P L T B (hr1 (by omega)) hK
      ⟨hf.rsp, hf.df, hf.rom, hf.saved⟩ hk (by omega) hr10 hr11 hr9 hb hT hm
  · subst h2
    rw [show P + 8 * 2 + 1 = P + 8 + 8 + 1 by omega,
      show Dc 2 r2 r1 = (lpad 8 r2).reverse ++ (lpad 8 r1).reverse by simp [Dc], ← List.append_assoc]
    exact m_mid s { d with status := st } ra G r2 r1 P L T B (hr2 rfl) (hr1 (by omega)) hK
      ⟨hf.rsp, hf.df, hf.rom, hf.saved⟩ hk hP hrsi hr10 hr11 hr9 hb hT hm

/-- **`t3_nvw`'s body**, for every signed 64-bit `x` (`x = 0` needs `outlen > 65504`, the
fallback). -/
theorem v_body (s : MachineData) (x : Int) (L : Nat) (buf : List UInt8) (ra : Int64) (G : Mem 64 → Prop)
    (hL : L ≤ 65536) (hb : buf.length = 65536) (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x)
    (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G)))
    (hx0 : x ≠ 0 ∨ 65504 < L)
    (hkq : kq = 100000000) (hkM : kM.toBitVec = BitVec.ofNat 64 12379400392853802749)
    {Kh Kt Kc Km Kd Kw KP KR : Nat} (hK : KS kh kt kc km kd kw kp kr Kh Kt Kc Km Kd Kw KP KR)
    (hkA : kA.toBitVec = BitVec.ofNat 64 3472328296227680304) :
    Eventually (step1 (NP).toExecutable)
      (fun st => VDone s x L buf ra G st ∨ Old s (nA 129 + -42340) st) ⟨s, nA 0⟩ := by
  refine n_entry s x L hL buf hb _ hrdi hx1 hx2 hm _ ⟨fun s1 hf1 hL1 hr91 hr101 hm1 hk1 => ?_⟩
    ⟨fun s1 hf1 _ => v_old _ _ (Or.inr ⟨rfl, hf1⟩)⟩
  have hxn : x ≠ 0 := by omega
  have hu1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hxn
  have hu : x.natAbs < 2 ^ 64 := by rcases Int.natAbs_eq x with h | h <;> omega
  refine n_div s1 x.natAbs hu hkq hkM hr101 _
    ⟨fun s2 c lead r2 r1 hf2 hch hrdi2 hr82 hrsi2 hr102 => ?_⟩
  have hch0 := hch
  obtain ⟨hl8, hch'⟩ := hch
  have hl1 : 1 ≤ lead := by rcases hch' with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  have hc2 : c ≤ 2 := by rcases hch' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hcr2 : c = 2 → r2 < 100000000 := by
    rcases hch' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _, h', _⟩ <;> intro hc <;> omega
  have hcr1 : 1 ≤ c → r1 < 100000000 := by
    rcases hch' with ⟨h, _⟩ | ⟨h, _, _, h'⟩ | ⟨h, _, _, _, h'⟩ <;> intro hc <;> omega
  refine s_lead s2 lead hl8 hK hrdi2 _ ⟨fun s3 hf3 h8 h10 h11 hsi hrdi3 => ?_⟩
  obtain ⟨t1, t2⟩ := buf1_take buf hb L (by omega) x
  have hsg : sg x ≤ 1 := by unfold sg; split <;> omega
  refine v_lead s3 lead (L + sg x) L 3472328296227680304 hl1 hl8 (by omega) rfl hkA hrdi3
    (by rw [hf3.r9, hf2.r9]; exact hr91) (buf1 buf L x) t2 _ (by rw [hf3.dmem, hf2.dmem]; exact hm1) _
    ⟨fun s4 hf4 h8' h10' hsi' h11' hr94 hm4 hk4 => ?_⟩
  obtain ⟨n1, n2, _, _⟩ := lsd_n lead hl1 hl8
  have hW : (Int.toBytes 8 (BitVec.ofNat 64 (AW lead / 2 ^ (8 * (8 - (lsd lead).length)))).toInt).length
      = 8 := Int.toBytes_length _ _
  have e1 := ovw_take (buf1 buf L x)
    (Int.toBytes 8 (BitVec.ofNat 64 (AW lead / 2 ^ (8 * (8 - (lsd lead).length)))).toInt) (L + sg x)
    (lsd lead).length (by rw [hW]; omega) (by rw [hW, t2]; omega)
  rw [t1, AW_lead lead hl1 hl8] at e1
  have e2 := ovw_length (buf1 buf L x)
    (Int.toBytes 8 (BitVec.ofNat 64 (AW lead / 2 ^ (8 * (8 - (lsd lead).length)))).toInt) (L + sg x)
    (by rw [hW, t2]; omega)
  have hf14 : Fk s s4 := hf1.trans (hf2.fk.trans (hf3.fk.trans hf4))
  have hk14 : SameKeys s.dmem s4.dmem := sameKeys_trans hk1 (by rw [← hf2.dmem, ← hf3.dmem]; exact hk4)
  refine _root_.eventually_weaken _ _ _ _ (fun st h => Or.inl ?_)
    (m_br s s4 ra G c r2 r1 _ L _ _ hc2 hcr2 hcr1 hK hf14 hk14 (by omega)
      (by rw [h8', h8]; exact hr82) (by rw [hsi', hsi]; exact hrsi2) (by rw [h10', h10]; exact hr102)
      h11' hr94 (by rw [e2, t2]) e1 hm4)
  have hdec : decimal x = (if x < 0 then [45] else []) ++ (lsd lead).reverse ++ Dc c r2 r1 := by
    rw [decimal_lsd, lsd_chunks _ _ _ _ _ hch0 hl1, List.append_assoc]
  have hlen : (decimal x).length = sg x + (lsd lead).length + 8 * c := by
    rw [hdec]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
      by_cases hx : x < 0 <;> simp [Dc, sg, hx, lpad_length] <;> omega
  have hn : L + sg x + (lsd lead).length + 8 * c + 1 = L + (decimal x).length + 1 := by omega
  refine ⟨by omega, ?_⟩
  rw [← hn, hdec]
  simpa only [List.append_assoc] using h

end
end Track3.Nvw
