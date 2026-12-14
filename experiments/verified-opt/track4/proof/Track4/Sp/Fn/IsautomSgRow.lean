import Track4.Sp.Fn.IsautomSgLoop

/-!
# `isautom_sg`: one row

The loop head (index 50), the marking and checking loops, and the end of a row (index 105).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.IsautomSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

attribute [local instance] chunk053_layout

section Row
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)

/-- The end of row `c` (index 105): the rows up to `c` pass. -/
def Nxt (c : Nat) (st : MachineState) : Prop :=
  st.pc = chunk053.toExecutable.addrOf 105 ∧ ∃ (vs : Nat → Int) (stp : Nat) (val0 : Nat) (mk : Nat → Int),
    LOk t G sg L perm b vs ∧
    HRegs t pp n L (BitVec.ofInt 64 (b .vmark1)) c stp val0 st.data ∧
    MOk (b .vmark1Sz).toNat stp mk ∧ 1 ≤ val0 ∧ val0 ≤ 32000 ∧ c < n ∧ RowsOk G perm (c + 1) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)

theorem sx4 {v : Nat} (h : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int)))) =
      BitVec.ofNat 64 v := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, signExtend_ofNat32 h]

theorem ofNat32_of64 (x : Nat) : BitVec.ofNat 32 (BitVec.ofNat 64 x).toNat = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem sub_beq_zero {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 c == BitVec.zero 32) = decide (a = c) := by
  by_cases h : a = c
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; apply h
    have := congrArg BitVec.toNat he
    simp [BitVec.toNat_sub] at this; omega

theorem deg_pairwise : ∀ (l : List Nat) (lo hi : Nat), l.Pairwise (· < ·) →
    (∀ x ∈ l, lo ≤ x ∧ x < hi) → l.length ≤ hi - lo
  | [], _, _, _, _ => Nat.zero_le _
  | a :: t, lo, hi, hp, hb => by
    rw [List.pairwise_cons] at hp
    have ha := hb a (List.mem_cons_self ..)
    have := deg_pairwise t (a + 1) hi hp.2 fun x hx =>
      ⟨hp.1 x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩
    simp only [List.length_cons]
    omega

/-- A row has at most `n` entries. -/
theorem deg_le {n : Nat} (G : Hex.SparseGraph n) {i : Nat} (hi : i < n) :
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i ≤ n := by
  have hd : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i = (G.nbrs ⟨i, hi⟩).size :=
    G.degree_eq_size ⟨i, hi⟩
  rw [hd]
  have hs := G.sorted ⟨i, hi⟩
  have hl := deg_pairwise ((G.nbrs ⟨i, hi⟩).toList.map Fin.val) 0 n
    (List.pairwise_map.2 hs) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨Nat.zero_le _, y.isLt⟩)
  simpa using hl

theorem ofNatW_of64 (w : Nat) (hw : w ≤ 64) (x : Nat) :
    BitVec.ofNat w (BitVec.ofNat 64 x).toNat = BitVec.ofNat w x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]

theorem jg_vg {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ 32000) :
    (BitVec.ofNat 16 x - 31999#16).toNat = (x + 33537) % 65536 := by
  simp [BitVec.toNat_sub]; omega

theorem jg_z {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ 32000) :
    (BitVec.ofNat 16 x - 31999#16 == BitVec.zero 16) = decide (x = 31999) := by
  by_cases h : x = 31999
  · subst h; decide
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; have := congrArg BitVec.toNat he
    rw [jg_vg h1 h2] at this; simp at this; omega

theorem jg_s {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ 32000) :
    (BitVec.ofNat 16 x - 31999#16).msb = decide (x < 31999) := by
  rw [BitVec.msb_eq_decide, jg_vg h1 h2]
  simp only [decide_eq_decide]; omega

theorem jg_o {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ 32000) :
    ((BitVec.ofNat 16 x - 31999#16).toInt != (BitVec.ofNat 16 x).toInt - 31999) = false := by
  simp only [bne_eq_false_iff_eq]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, jg_vg h1 h2, BitVec.toNat_ofNat]
  split <;> split <;> omega

theorem jg_false (z : Bool) : ((!z && (!z) == false) = true) = False := by
  cases z <;> decide

theorem mulc (c k : Nat) : BitVec.ofNat 64 c * BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 (k * c) := by
  rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_comm]

theorem st_store_gen {m m' : Mem 64} {r : BitVec 64} {vs : Nat → Int} {MK : Mem 64 → Prop} {v : Int}
    (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK (cell 2 vmark1ValA v) Z))
    {a : BitVec 64} {w w' : Int} (hm : m.storeInt a 2 w = m') (ha : a = vmark1ValA) (hw : w = w') :
    m' =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK (cell 2 vmark1ValA w') Z) := by
  subst ha hw hm; exact st_store h _

theorem body_mono {r : BitVec 64} {vs : Nat → Int} {X Y : Mem 64 → Prop} {m : Mem 64}
    (f : ∀ m, X m → Y m) (h : m =⋆ BodyMem r vs ra X) : m =⋆ BodyMem r vs ra Y := by
  unfold BodyMem Fr at *
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) f h) h) h) h

theorem toInt16 {x : Nat} (h : x < 2 ^ 15) : (BitVec.ofNat 16 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

set_option maxRecDepth 100000 in
theorem c53a92 : chunk053.toExecutable.addrOf 92 = 0x409bca := by decide

/-- Where the segments stop: returned with HexGraphIso's answer. -/
def Fin0 (st : MachineState) : Prop :=
  IsoDone t (XF G sg L pp perm Z b) ra
    (Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph G) perm) st

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409bc3`: store the stamp, return 0. -/
theorem st90_spec (Q : MachineState → Prop) (hQ : ∀ st, Fin0 t ra G sg L pp perm Z b st → Q st)
    (hres : Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph G) perm = false)
    (vs : Nat → Int) (hsv : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (stp val0 : Nat) (mk : Nat → Int) (hM : MOk (b .vmark1Sz).toNat stp mk)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 stp)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 90⟩ := by
  obtain ⟨F1, h1⟩ := st_load hmem
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    simp only [address_size, rip_addr, c53a92]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hV : Mem.storeInt _ _ _ _ = dm
  have hm := st_store_gen ra G sg L pp perm Z b hmem hV
    (by simp only [address_size, rip_addr, c53a92]; decide) (w' := stp)
    (by rw [← UInt64.toNat_toBitVec, hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hM.st2; omega), toInt16 (by have := hM.st2; omega)])
  clear hV h1 F1 hmem
  sym =>
  kstep 1
  tactic =>
  exact eventually_weaken _ _ _ _ hQ (exit0_spec t _ ra vs hsv _ hres _ hrsp hdf
    (body_mono ra (fun _ h => ⟨stp, mk, hM, h⟩) hm))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409c86`: store the stamp if `%sil` says it moved, return 0. -/
theorem e150_spec (Q : MachineState → Prop) (hQ : ∀ st, Fin0 t ra G sg L pp perm Z b st → Q st)
    (hres : Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph G) perm = false)
    (vs : Nat → Int) (hsv : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (stp val0 : Nat) (mk : Nat → Int) (hM : MOk (b .vmark1Sz).toNat stp mk)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 stp)
    (hflag : s.regs.rsi.toBitVec.setWidth 8 = 0#8 → (stp : Int) = val0)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 150⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = s.regs.rsi.toBitVec.setWidth 8 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.and_self, ofNat_toNat_u64]
    rw [BitVec.ofNat_toNat]
  clear_value vt
  subst hvt
  by_cases hsil : s.regs.rsi.toBitVec.setWidth 8 = 0#8
  · have hz : (s.regs.rsi.toBitVec.setWidth 8 == BitVec.zero 8) = true := by
      rw [hsil]; rfl
    simp only [hz, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 2
    tactic =>
    have hv : stp = val0 := by exact_mod_cast hflag hsil
    subst hv
    exact eventually_weaken _ _ _ _ hQ (exit0_spec t _ ra vs hsv _ hres _ hrsp hdf
      (body_mono ra (fun _ h => ⟨stp, mk, hM, h⟩) hmem))
  · have hz : (s.regs.rsi.toBitVec.setWidth 8 == BitVec.zero 8) = false := by
      simp only [beq_eq_false_iff_ne]; exact hsil
    simp only [hz, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    exact st90_spec t ra G sg L pp perm Z b Q hQ hres vs hsv _ hrsp hdf stp val0 mk hM hrdx hmem

open Hex.GraphIso.Nauty.Sparse (RowOk Image isautom_rows) in
theorem res_false {c : Nat} (hc : c < n) (hne : perm[c]! ≠ c)
    (hbad : ¬ RowOk (.ofGraph G) perm c) (hp : ∀ x < n, perm[x]! < n) :
    Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph G) perm = false := by
  cases h : Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph G) perm
  · rfl
  · exact absurd ((isautom_rows G perm hp).1 h c hc hne) hbad

/-- The registers through row `c`'s marking and checking. -/
structure RowR (c : Nat) (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  rbp : s.regs.rbp.toBitVec = pp
  r10 : s.regs.r10.toBitVec = L.d
  rcx : s.regs.rcx.toBitVec = L.e
  r9 : s.regs.r9.toBitVec = L.v
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 c
  r15 : s.regs.r15.toBitVec.setWidth 8 = 0#8
  r13 : s.regs.r13.toBitVec.setWidth 8 = 1#8
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)
  r14 : s.regs.r14.toBitVec = BitVec.ofNat 64 G.offsets[c]!
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 G.offsets[perm[c]!]!

/-- Row `c` with the facts its marking needs. -/
structure RowF (c : Nat) : Prop where
  cn : c < n
  ne : perm[c]! ≠ c
  deg : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree perm[c]! =
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c
  ok : RowsOk G perm c

/-- `L409b7a` (index 64): stamp `stn`, every mark below it. -/
def At64 (c : Nat) (st : MachineState) : Prop :=
  st.pc = chunk053.toExecutable.addrOf 64 ∧ ∃ (vs : Nat → Int) (stn : Nat) (val0 : Nat) (mk : Nat → Int),
    LOk t G sg L perm b vs ∧ RowR t G L pp perm c st.data ∧ RowF G perm c ∧
    st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 stn ∧ 1 ≤ stn ∧ stn ≤ 32000 ∧
    (∀ x < (b .vmark1Sz).toNat, 0 ≤ mk x ∧ mk x < stn) ∧ 1 ≤ val0 ∧ val0 ≤ 32000 ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)

/-- `L409c10` (index 122): the stamp is at 32000. -/
def At122 (c : Nat) (st : MachineState) : Prop :=
  st.pc = chunk053.toExecutable.addrOf 122 ∧ ∃ (vs : Nat → Int) (val0 : Nat) (mk : Nat → Int),
    LOk t G sg L perm b vs ∧ RowR t G L pp perm c st.data ∧ RowF G perm c ∧
    st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 32000 ∧ MOk (b .vmark1Sz).toNat 32000 mk ∧
    1 ≤ val0 ∧ val0 ≤ 32000 ∧ st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem head_spec (Q : MachineState → Prop) (c : Nat) (s : MachineData)
    (hQ : ∀ st, Fin0 t ra G sg L pp perm Z b st → Q st)
    (Kn : ∀ st, Nxt t ra G sg L pp perm Z b c st → Eventually (step1 chunk053.toExecutable) Q st)
    (K64 : ∀ st, At64 t ra G sg L pp perm Z b c st → Eventually (step1 chunk053.toExecutable) Q st)
    (K122 : ∀ st, At122 t ra G sg L pp perm Z b c st → Eventually (step1 chunk053.toExecutable) Q st)
    (h : Head t ra G sg L pp perm Z b c ⟨s, chunk053.toExecutable.addrOf 50⟩) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 50⟩ := by
  obtain ⟨-, vs, stp, val0, mk, hL, hR, hM, hv1, hv2, hcn, hok, hmem⟩ := h
  obtain ⟨F1, h1⟩ := p_load hmem hcn
  have hpc := hL.perm c hcn
  have hnl := hL.nlt
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq h1 (by saddr; rw [hR.rbp, hR.r12, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 3
  tactic =>
  rename_i v32 _ v8 _
  have hv32 : v32 = BitVec.ofNat 32 perm[c]! - BitVec.ofNat 32 c := by
    simp (config := { zetaDelta := true }) only [arrInt, sx4 (show perm[c]! < 2 ^ 31 by omega),
      Nat.shiftRight_zero, ofNat_toNat_bv, ofNat32_of64]
    rw [hR.r12, ofNat32_of64]
  have hv8 : v8 = BitVec.ofNat 8 (!v32 == BitVec.zero 32).toNat := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, setWidth_replaceLow _ _ (show 8 ≤ 64 by omega), hR.r15, BitVec.or_zero]
  have hz32 : (v32 == BitVec.zero 32) = decide (perm[c]! = c) := by
    rw [hv32]; exact sub_beq_zero (by omega) (by omega)
  clear_value v32 v8
  subst hv8
  rw [hz32]
  by_cases hpe : perm[c]! = c
  · simp only [hpe, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.toNat_false, show (BitVec.ofNat 8 0 == BitVec.zero 8) = true from rfl, ite_true]
    sym =>
    kstep 0
    tactic =>
    exact Kn _ ⟨rfl, vs, stp, val0, mk, hL, ⟨hR.df, hR.rsp, hR.rbp, hR.r10, hR.rcx, hR.r9, hR.rdi,
      hR.rdx, hR.r11, hR.r12, hR.r15, hR.flag⟩, hM, hv1, hv2, hcn,
      fun v hv hne => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
        · exact hok v hv hne
        · subst hv; exact absurd hpe hne, hmem⟩
  · simp only [hpe, decide_false, Bool.not_false, Bool.toNat_true,
      show (BitVec.ofNat 8 1 == BitVec.zero 8) = false from rfl]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_false]
    obtain ⟨F2, h2⟩ := d_load hmem hcn
    obtain ⟨F3, h3⟩ := d_load hmem hpc
    have hdc := deg_le G hcn
    have hdp := deg_le G hpc
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq h2 (by saddr; rw [hR.r10, hR.r12, mulc])
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [arrInt, sx4 (v := perm[c]!) (by omega),
      sx4 (v := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) (by omega)]
    sym =>
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq h3 (by
        saddr
        rw [hR.r10, mulc])
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i vd sd
    have hvd : vd = BitVec.ofNat 32 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree perm[c]!) -
        BitVec.ofNat 32 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) := by
      simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 32 4 rfl,
        BitVec.ofInt_natCast, UInt64.toNat_ofBitVec, ofNat32_of64]
    have hzd := hvd ▸ sub_beq_zero (a := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree perm[c]!)
      (c := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c) (by omega) (by omega)
    clear_value vd
    simp (config := { zetaDelta := true }) only [hzd]
    by_cases hde : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree perm[c]! =
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c
    · simp only [hde, decide_true, Bool.not_true]
      obtain ⟨F4, h4⟩ := v_load hmem hcn
      obtain ⟨F5, h5⟩ := v_load hmem hpc
      sym =>
      kstep 1
      tactic =>
      simp only [Bool.false_eq_true, ite_false]
      sym =>
      kstep 0
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq h4 (by saddr; rw [hR.r9, hR.r12, mulc])
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      kstep 1
      case h_mem => tactic =>
        exact sep_at_eq h5 (by saddr; rw [hR.r9, mulc])
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      kstep 1
      tactic =>
      rename_i vg _
      have hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 stp := hR.rdx
      have hvg : vg = BitVec.ofNat 16 stp - 31999#16 := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
        rw [hrdx, ofNatW_of64 16 (by omega)]
      have hst1 := hM.st1
      have hst2 := hM.st2
      have hz := hvg ▸ jg_z hst1 hst2
      have hs := hvg ▸ jg_s hst1 hst2
      have ho := hvg ▸ jg_o hst1 hst2
      clear_value vg
      simp (config := { zetaDelta := true }) only [hz, hs, ho, Nat.shiftRight_zero, ofNat_toNat_bv,
        hrdx, ofNatW_of64 16 (by omega), ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
      by_cases h32 : stp = 32000
      · subst h32
        simp only [show decide (32000 = 31999) = false from rfl,
          show decide (32000 < 31999) = false from rfl]
        sym =>
        kstep 1
        tactic =>
        simp only [ite_true]
        sym =>
        kstep 0
        tactic =>
        exact K122 _ ⟨rfl, vs, val0, mk, hL, ⟨hR.df, hR.rsp, hR.rbp, hR.r10, hR.rcx, hR.r9, hR.r11,
          hR.r12, hR.r15, setWidth_replaceLow _ _ (by omega), rfl, rfl, rfl⟩, ⟨hcn, hpe, hde, hok⟩,
          hR.rdi, hrdx, hM, hv1, hv2, hmem⟩
      · have hsf : decide (stp < 31999) = !decide (stp = 31999) := by
          by_cases h' : stp = 31999
          · simp [h']
          · simp only [h', decide_false, Bool.not_false, decide_eq_true_eq]; omega
        rw [hsf]
        sym =>
        kstep 1
        tactic =>
        simp only [jg_false, ite_false]
        sym =>
        kstep 0
        kstep 1
        tactic =>
        have hlt : stp < 32000 := by omega
        refine K64 _ ⟨rfl, vs, stp + 1, val0, mk, hL, ⟨hR.df, hR.rsp, hR.rbp, hR.r10, hR.rcx, hR.r9,
          hR.r11, hR.r12, hR.r15, setWidth_replaceLow _ _ (by omega), rfl, rfl, rfl⟩,
          ⟨hcn, hpe, hde, hok⟩, hR.rdi, ?_, by omega, by omega,
          fun x hx => ⟨(hM.bd x hx).1, by have := (hM.bd x hx).2; omega⟩, hv1, hv2, hmem⟩
        rename_i va _
        have hva : va.toNat = stp + 1 := by
          simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
          rw [hrdx, ofNatW_of64 32 (by omega)]
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        show BitVec.setWidth 64 va = _
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hva, BitVec.toNat_ofNat]
    · simp only [hde, decide_false, Bool.not_false]
      sym =>
      kstep 1
      tactic =>
      simp only [ite_true]
      sym =>
      kstep 0
      tactic =>
      exact e150_spec t ra G sg L pp perm Z b Q hQ
        (res_false G perm hcn hpe (fun h => hde h.1) hL.perm) vs hL.sv _ hR.rsp hR.df stp val0 mk
        hM hR.rdx hR.flag hmem

theorem sub64_beq_zero {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 c == BitVec.zero 64) = decide (a = c) := by
  by_cases h : a = c
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; apply h
    have := congrArg BitVec.toNat he
    simp [BitVec.toNat_sub] at this; omega

set_option maxRecDepth 100000 in
theorem c53a112 : chunk053.toExecutable.addrOf 112 = 0x409bfc := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 109: store the stamp if `%sil` says it moved, return 1. -/
theorem e109_spec (Q : MachineState → Prop) (hQ : ∀ st, Fin0 t ra G sg L pp perm Z b st → Q st)
    (hres : Hex.GraphIso.Nauty.Sparse.isautom (.ofGraph G) perm = true)
    (vs : Nat → Int) (hsv : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (stp val0 : Nat) (mk : Nat → Int) (hM : MOk (b .vmark1Sz).toNat stp mk)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 stp)
    (hflag : s.regs.rsi.toBitVec.setWidth 8 = 0#8 → (stp : Int) = val0)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 109⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = s.regs.rsi.toBitVec.setWidth 8 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.and_self, ofNat_toNat_u64]
    rw [BitVec.ofNat_toNat]
  clear_value vt
  subst hvt
  by_cases hsil : s.regs.rsi.toBitVec.setWidth 8 = 0#8
  · have hz : (s.regs.rsi.toBitVec.setWidth 8 == BitVec.zero 8) = true := by
      rw [hsil]; rfl
    simp only [hz]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 1
    tactic =>
    have hv : stp = val0 := by exact_mod_cast hflag hsil
    subst hv
    exact eventually_weaken _ _ _ _ hQ (exit1_spec t _ ra vs hsv _ hres _ hrsp hdf
      (body_mono ra (fun _ h => ⟨stp, mk, hM, h⟩) hmem))
  · have hz : (s.regs.rsi.toBitVec.setWidth 8 == BitVec.zero 8) = false := by
      simp only [beq_eq_false_iff_ne]; exact hsil
    simp only [hz]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨F1, h1⟩ := st_load hmem
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h1 ?_
      simp only [address_size, rip_addr, c53a112]; decide
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hV : Mem.storeInt _ _ _ _ = dm
    have hm := st_store_gen ra G sg L pp perm Z b hmem hV
      (by simp only [address_size, rip_addr, c53a112]; decide) (w' := stp)
      (by rw [← UInt64.toNat_toBitVec, hrdx, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hM.st2; omega), toInt16 (by have := hM.st2; omega)])
    clear hV h1 F1 hmem
    sym =>
    kstep 1
    tactic =>
    exact eventually_weaken _ _ _ _ hQ (exit1_spec t _ ra vs hsv _ hres _ hrsp hdf
      (body_mono ra (fun _ h => ⟨stp, mk, hM, h⟩) hm))

open Hex.GraphIso.Nauty.Sparse (RowOk Image isautom_rows) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409be3`: the next row, or return 1 (storing the stamp if it moved). -/
theorem next_spec (Q : MachineState → Prop) (c : Nat) (s : MachineData)
    (hQ : ∀ st, Fin0 t ra G sg L pp perm Z b st → Q st)
    (KH : ∀ st, Head t ra G sg L pp perm Z b (c + 1) st → Eventually (step1 chunk053.toExecutable) Q st)
    (h : Nxt t ra G sg L pp perm Z b c ⟨s, chunk053.toExecutable.addrOf 105⟩) :
    Eventually (step1 chunk053.toExecutable) Q ⟨s, chunk053.toExecutable.addrOf 105⟩ := by
  obtain ⟨-, vs, stp, val0, mk, hL, hR, hM, hv1, hv2, hcn, hok, hmem⟩ := h
  have hnl := hL.nlt
  sym =>
  kstep 3
  tactic =>
  rename_i v1 _ v2 _
  have hv1 : v1 = BitVec.ofNat 64 (c + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, ofNat_toNat_u64]
    rw [hR.r12, BitVec.ofNat_add, BitVec.add_comm]
  have hz : (v2 == BitVec.zero 64) = decide (n = c + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, ofNat_toNat_u64]
    rw [hR.r11, hR.r12, BitVec.add_comm, ← BitVec.ofNat_add]
    exact sub64_beq_zero (by omega) (by omega)
  clear_value v2 v1
  subst hv1
  simp (config := { zetaDelta := true }) only [hz]
  by_cases hc1 : n = c + 1
  · simp only [hc1, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    tactic =>
    exact e109_spec t ra G sg L pp perm Z b Q hQ
      ((isautom_rows G perm hL.perm).2 fun i hi hne => hok i (by omega) hne) vs hL.sv _ hR.rsp
      hR.df stp val0 mk hM hR.rdx hR.flag hmem
  · simp only [hc1, decide_false, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    exact KH _ ⟨rfl, vs, stp, val0, mk, hL, ⟨hR.df, hR.rsp, hR.rbp, hR.r10, hR.rcx, hR.r9, hR.rdi,
      hR.rdx, hR.r11, rfl, hR.r15, hR.flag⟩, hM, hv1, hv2, by omega, hok, hmem⟩

end Row
end Track4.Sp.Fn.IsautomSg
