import BsLoops
import BsHits

/-!
# The run-length neighbour loop of `bestcell_sg_core`

The neighbour loop after the first hit (`.Lnb`, heads 115 and 126, unrolled by 2) keeps the
hits of the current cell `cur` in a register: memory holds `W`, the model's `HITS` is
`M = upd W cur (W cur + run)` (`NB`). `step_nb`: one neighbour from either head, to the
head's post-point (123 or 133), following one step of `hitPass` (`hp_skip`, `hp_inc`,
`hp_push`), with `HInv` kept.
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (upd i32)

set_option linter.deprecated false

theorem add32 (q : Nat) (x : Int) : BitVec.ofNat 32 q + BitVec.ofInt 32 x = BitVec.ofInt 32 (x + q) := by
  rw [BitVec.ofInt_add, BitVec.add_comm, ofInt_nat32]

theorem ofInt32_eq0 (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) : BitVec.ofInt 32 x = 0#32 ↔ x = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toInt e
    rw [toInt_ofInt32 _ (by omega) h1] at this
    simpa using this
  · rintro rfl; rfl

theorem addr_off (W : BitVec 64) (a o : Nat) :
    W + BitVec.ofNat 64 a + BitVec.ofNat 64 o = W + BitVec.ofNat 64 (a + o) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The neighbour loop's registers. -/
def nbR (r1 : Reg64s) (ax : UInt64) (rem : Nat) (si : BitVec 64) (hc cur run : Nat) : Reg64s :=
  { r1 with
      rax := ax, rdx := .ofBitVec (BitVec.ofNat 64 rem), rsi := .ofBitVec si, rbx := .ofBitVec (BitVec.ofNat 64 hc),
      rbp := .ofBitVec (BitVec.ofNat 64 cur), rdi := .ofBitVec (BitVec.ofNat 64 run) }

/-- The run-length state after `q` neighbours: memory `W`, the model's counts
    `upd W cur (W cur + run)`. -/
structure NB (P : Par) (nnt q : Nat) (W : Nat → Int) (hc cur run : Nat) : Prop where
  inv : HInv P nnt q (upd W cur (W cur + run)) hc
  run1 : 1 ≤ run
  wcur : 0 ≤ W cur
  cur : cur < nnt

theorem upd_upd_same {α : Type} (f : Nat → α) (i : Nat) (x y : α) : upd (upd f i x) i y = upd f i y := by
  funext j; simp only [upd]; split <;> rfl

section nb
variable [Kraken.WellFormedLayout bs]
variable {E : Ctx} (h : E.Ok) (hD : Dom E.P) (r1 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
  (s : St) (nnt : Nat) (hF : Facts E.P nnt s) (hnnt : 0 < nnt)
  (hr8 : r1.r8.toBitVec = E.w2) (hr9 : r1.r9.toBitVec = E.w3)
  (hr10 : r1.r10.toBitVec = E.w3 + BitVec.ofNat 64 (4 * (E.P.n / 2)))
  (hrcx : r1.rcx.toBitVec = BitVec.ofNat 64 E.P.n)
include h hD hF hnnt hr8 hr9 hr10 hrcx

/-- The `NNTCELL` value of a neighbour, as read. -/
theorem nb_read (W : Nat → Int) (m : DataMem) (himg : E.Img { s with w3 := W } m) (k j : Nat) (hk : k < E.P.n)
    (hj : j < (E.P.d k).toNat) :
    (E.P.e (E.P.v k + j)).toNat < E.P.n ∧
      Mem.loadInt m (E.e + BitVec.ofNat 64 (4 * (E.P.v k + j))) 4 =
        some ((BitVec.ofNat 32 (E.P.e (E.P.v k + j)).toNat).toNat : Int) ∧
      Mem.loadInt m (E.w2 + BitVec.ofNat 64 (4 * (E.P.e (E.P.v k + j)).toNat)) 4 =
        some ((BitVec.ofNat 32 (s.w2 (E.P.e (E.P.v k + j)).toNat).toNat).toNat : Int) ∧
      (s.w2 (E.P.e (E.P.v k + j)).toNat = E.P.n ∨
        (0 ≤ s.w2 (E.P.e (E.P.v k + j)).toNat ∧ s.w2 (E.P.e (E.P.v k + j)).toNat < nnt)) := by
  generalize hp : E.P.v k + j = p
  generalize hx' : (E.P.e p).toNat = x
  obtain ⟨e0, e1⟩ := hD.e k hk j hj
  rw [hp] at e0 e1
  have hdeg := (hD.deg k hk).2
  have hx : x < E.P.n := by omega
  have hg := hF.gd x hx
  have hc0 : 0 ≤ s.w2 x := by rcases hg with hg | hg <;> omega
  refine ⟨hx, ?_, ?_, hg⟩
  · rw [h.load_e himg p (by omega), ofInt_eq_ofNat32 _ e0, hx']
  · rw [h.load_w2 himg x hx, ofInt_eq_ofNat32 _ hc0]

/-- One neighbour of the run-length loop from head `K` (115, or its second copy 126 reading
    `ep[1]`) to the post-point `Y` (123 or 133), following one step of `hitPass`. -/
theorem step_nb (K o Y K2 K3 K4 K5 : Nat)
    (hK : (K = 115 ∧ o = 0 ∧ Y = 123 ∧ K2 = 120 ∧ K3 = 122 ∧ K4 = 138 ∧ K5 = 144) ∨
      (K = 126 ∧ o = 4 ∧ Y = 133 ∧ K2 = 130 ∧ K3 = 132 ∧ K4 = 147 ∧ K5 = 153))
    (k q r : Nat) (hk : k < E.P.n) (hqr : q + r = (E.P.d k).toNat) (hr : 1 ≤ r)
    (W : Nat → Int) (hc cur run : Nat) (hnb : NB E.P nnt q W hc cur run)
    (si : BitVec 64) (hsi : si + BitVec.ofNat 64 o = E.e + BitVec.ofNat 64 (4 * (E.P.v k + q)))
    (ax : UInt64) (d : MachineData) (hd : d.regs = nbR r1 ax r si hc cur run) (hz : d.zmms = z)
    (hdf : d.df = df) (himg : E.Img { s with w3 := W } d.dmem)
    (cont : ∀ (d' : MachineData) (ax' : UInt64) (W' : Nat → Int) (hc' cur' run' : Nat),
      d'.regs = nbR r1 ax' r si hc' cur' run' → d'.zmms = z → d'.df = df →
      E.Img { s with w3 := W' } d'.dmem → NB E.P nnt (q + 1) W' hc' cur' run' →
      hitPass E.P s.w2 (r - 1) (E.P.v k + q + 1) (upd W' cur' (W' cur' + run'), hc') =
        hitPass E.P s.w2 r (E.P.v k + q) (upd W cur (W cur + run), hc) →
      At Y d' Q) :
    At K d Q := by
  have hn := h.n_lt
  have ht2 := hF.t2
  have hq : q < (E.P.d k).toNat := by omega
  have hdk := (h.dI k).2
  have hq31 : q < 2 ^ 31 := by omega
  obtain ⟨hx, he, hw, hg⟩ := nb_read h hD r1 s nnt hF hnnt hr8 hr9 hr10 hrcx W d.dmem himg k q hk hq
  generalize hxdef : (E.P.e (E.P.v k + q)).toNat = x at hx he hw hg
  generalize hcdef : s.w2 x = c at hw hg
  have hc0 : 0 ≤ c := by rcases hg with hg | hg <;> omega
  obtain ⟨cn, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  rw [Int.toNat_natCast] at hw
  have hcn : cn < 2 ^ 31 := by rcases hg with hg | hg <;> omega
  have hcur := hnb.cur
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at cont
  have hK1 : (K = 115 ∧ o = 0 ∧ Y = 123 ∧ K2 = 120) ∨ (K = 126 ∧ o = 4 ∧ Y = 133 ∧ K2 = 130) := by
    rcases hK with ⟨a, b, c, d, -⟩ | ⟨a, b, c, d, -⟩
    · exact .inl ⟨a, b, c, d⟩
    · exact .inr ⟨a, b, c, d⟩
  have hK2 : (K2 = 120 ∧ K3 = 122 ∧ K4 = 138) ∨ (K2 = 130 ∧ K3 = 132 ∧ K4 = 147) := by
    rcases hK with ⟨-, -, -, a, b, c, -⟩ | ⟨-, -, -, a, b, c, -⟩
    · exact .inl ⟨a, b, c⟩
    · exact .inr ⟨a, b, c⟩
  have hK3 : K3 = 122 ∨ K3 = 132 := by rcases hK with ⟨-, -, -, -, a, -⟩ | ⟨-, -, -, -, a, -⟩ <;> omega
  have hY3 : Y = K3 + 1 := by rcases hK with ⟨-, -, a, -, b, -⟩ | ⟨-, -, a, -, b, -⟩ <;> omega
  have hK4 : (K4 = 138 ∧ Y = 123 ∧ K5 = 144) ∨ (K4 = 147 ∧ Y = 133 ∧ K5 = 153) := by
    rcases hK with ⟨-, -, a, -, -, b, c⟩ | ⟨-, -, a, -, -, b, c⟩
    · exact .inl ⟨b, a, c⟩
    · exact .inr ⟨b, a, c⟩
  have hK5 : (K5 = 144 ∧ Y = 123) ∨ (K5 = 153 ∧ Y = 133) := by
    rcases hK with ⟨-, -, a, -, -, -, c⟩ | ⟨-, -, a, -, -, -, c⟩
    · exact .inl ⟨c, a⟩
    · exact .inr ⟨c, a⟩
  refine At.seq (blk_nbk K o Y K2 hK1 d si E.w2 x cn E.P.n (by omega) hcn hn (by rw [hd]<;> rfl)
    (by rw [hd]; exact hr8) (by rw [hd]; exact hrcx) (by rw [hsi]; exact he) hw) ?_
  intro d1 hr1' hz1 hm1 hdf1
  rw [← hm1] at himg
  have hM := hnb.inv
  generalize hMdef : upd W cur (W cur + (run : Int)) = M at hM cont
  have hMcur : M cur = W cur + run := by rw [← hMdef, upd_eq_self]
  have hMne : ∀ j, j ≠ cur → M j = W j := fun j hj => by rw [← hMdef, upd_ne _ _ hj]
  by_cases hcN : cn = E.P.n
  · -- a singleton neighbour
    rw [if_pos hcN]
    refine cont d1 _ W hc cur run (by rw [hr1', hd]<;> rfl) (by rw [hz1, hz]) (by rw [hdf1, hdf]) himg
      ⟨by rw [hMdef]; exact hM.mono, hnb.run1, hnb.wcur, hnb.cur⟩ ?_
    rw [hMdef, hp_skip _ _ _ _ _ _ (by rw [hxdef, hcdef, hcN])]
  rw [if_neg hcN]
  have hcl : cn < nnt := by rcases hg with hg | hg <;> omega
  have hw2 : s.w2 (E.P.e (E.P.v k + q)).toNat ≠ E.P.n := by rw [hxdef, hcdef]; exact_mod_cast hcN
  have hb := hM.bnd cn hcl
  refine At.seq (blk_cur K2 K3 K4 hK2 d1 cn cur hcn (by omega) (by rw [hr1'] <;> rfl) (by rw [hr1', hd] <;> rfl)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  rw [← hm2] at himg
  by_cases hcc : cn = cur
  · -- a repeated hit of `cur`
    subst hcc
    rw [if_pos rfl]
    have := hMcur; have := hnb.wcur; have := hnb.run1
    have hrun : run + 1 < 2 ^ 32 := by have := hnb.wcur; have := hM.bnd cn hcl; omega
    refine At.seq (blk_inc K3 hK3 d2 run hrun (by rw [hr2, hr1', hd]<;> rfl)) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [← hm3] at himg
    rw [hY3] at cont
    have e1 : upd W cn (W cn + ((run + 1 : Nat) : Int)) = upd M cn (M cn + 1) := by
      rw [← hMdef]; funext j; simp only [upd]; split <;> push_cast <;> omega
    refine cont d3 _ W hc cn (run + 1) (by rw [hr3, hr2, hr1', hd]<;> rfl) (by rw [hz3, hz2, hz1, hz])
      (by rw [hdf3, hdf2, hdf1, hdf]) himg ⟨by rw [e1]; exact hM.inc ht2 cn hcl (by omega), by omega, hnb.wcur, hcl⟩ ?_
    rw [e1, hp_inc _ _ _ _ _ _ hw2 (by rw [hxdef, hcdef]; simp; omega)]
    simp only [hxdef, hcdef, Int.toNat_natCast]
    rw [i32_id _ (by omega) (by omega)]
  · -- a new cell: flush `cur`
    rw [if_neg hcc]
    have := hM.bnd cur hcur; have := hnb.wcur
    have himgM := h.store_w3 himg cur (by omega) (W cur + run)
    simp only [hMdef] at himgM
    have hy := h.load_w3 himg cur (by omega)
    have hzl := h.load_w3 himgM cn (by omega)
    simp only at hy hzl
    rw [← add32] at himgM hzl
    refine At.seq (blk_new K4 Y K5 hK4 d2 E.w3 (BitVec.ofInt 32 (W cur)) (BitVec.ofInt 32 (M cn)) cn cur run
      (by omega) (by rw [hr2, hr1', hd]; exact hr9) (by rw [hr2, hr1']<;> rfl) (by rw [hr2, hr1', hd]<;> rfl)
      (by rw [hr2, hr1', hd]<;> rfl) hy hzl) ?_
    intro d3 hr3 hz3 hm3 hdf3
    rw [← hm3] at himgM
    by_cases h0 : M cn = 0
    · -- the first hit of cell `cn`: push it
      rw [if_pos ((ofInt32_eq0 _ (by omega) (by omega)).mpr h0)]
      obtain ⟨hI', hlt⟩ := hM.push ht2 cn hcl h0
      have hm := h.mapped_w3 himgM (E.P.n / 2 + hc) (by omega)
      rw [← addr4, ← hr10] at hm
      refine At.seq (blk_push K5 Y hK5 d3 (r1.r10.toBitVec) cn hc (by omega) (by rw [hr3, hr2, hr1', hd]<;> rfl)
        (by rw [hr3, hr2, hr1']<;> rfl) (by rw [hr3, hr2, hr1', hd]<;> rfl) hm) ?_
      intro d4 hr4 hz4 hm4 hdf4
      have himg4 := h.store_w3 himgM (E.P.n / 2 + hc) (by omega) (cn : Int)
      rw [ofInt_nat32, ← addr4, ← hr10, ← hm4] at himg4
      simp only at himg4
      have hW0 : upd M (E.P.n / 2 + hc) (cn : Int) cn = 0 := by rw [upd_ne _ _ (by omega)]; exact h0
      refine cont d4 _ _ (hc + 1) cn 1 (by rw [hr4, hr3, hr2, hr1', hd]<;> rfl) (by rw [hz4, hz3, hz2, hz1, hz])
        (by rw [hdf4, hdf3, hdf2, hdf1, hdf]) himg4 ⟨by rw [hW0]; simpa using hI', Nat.le_refl _, by omega, hcl⟩ ?_
      rw [hp_push _ _ _ _ _ _ hw2 (by rw [hxdef, hcdef]; simpa using h0)]
      simp only [hxdef, hcdef, Int.toNat_natCast, hW0]
      rfl
    · -- a repeated hit of cell `cn`
      rw [if_neg (fun e => h0 ((ofInt32_eq0 _ (by omega) (by omega)).mp e))]
      refine cont d3 _ M hc cn 1 (by rw [hr3, hr2, hr1', hd]<;> rfl) (by rw [hz3, hz2, hz1, hz])
        (by rw [hdf3, hdf2, hdf1, hdf]) himgM ⟨by simpa using hM.inc ht2 cn hcl h0, Nat.le_refl _, by omega, hcl⟩ ?_
      rw [hp_inc _ _ _ _ _ _ hw2 (by rw [hxdef, hcdef]; simpa using h0)]
      simp only [hxdef, hcdef, Int.toNat_natCast]
      rw [i32_id _ (by omega) (by omega)]
      simp

/-- The flush (156): `HITS[cur] += run`, the struct pointer back into `rdi`; memory now holds the
    model's counts. -/
theorem nb_flush (hz6 : z.zmm6 = vx E.A) (k : Nat) (W : Nat → Int) (hc cur run : Nat)
    (hnb : NB E.P nnt (E.P.d k).toNat W hc cur run) (ax : UInt64) (si : BitVec 64) (d : MachineData)
    (hd : d.regs = nbR r1 ax 0 si hc cur run) (hz : d.zmms = z) (hdf : d.df = df)
    (himg : E.Img { s with w3 := W } d.dmem)
    (cont : ∀ d' : MachineData, d'.regs = { nbR r1 ax 0 si hc cur run with rdi := .ofBitVec E.A } →
      d'.zmms = z → d'.df = df → E.Img { s with w3 := upd W cur (W cur + run) } d'.dmem →
      HInv E.P nnt (E.P.d k).toNat (upd W cur (W cur + run)) hc → At 159 d' Q) :
    At 156 d Q := by
  have hn := h.n_lt
  have ht2 := hF.t2
  have hcur := hnb.cur
  have himgM := h.store_w3 himg cur (by omega) (W cur + run)
  have hy := h.load_w3 himg cur (by omega)
  simp only at hy himgM
  rw [← add32] at himgM
  refine At.seq (blk_flush d E.w3 E.A (BitVec.ofInt 32 (W cur)) cur run (by rw [hd]; exact hr9) (by rw [hd] <;> rfl)
    (by rw [hd] <;> rfl) (by rw [hz]; exact hz6) hy) ?_
  intro d1 hr1' hz1 hm1 hdf1
  exact cont d1 (by rw [hr1', hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himgM) hnb.inv

/-- The run-length loop's heads (115, and 126 reading `ep[1]`) with `r` neighbours left. -/
def NbHead [Kraken.WellFormedLayout bs] (E : Ctx) (r1 : Reg64s) (z : RegZmms) (df : Bool)
    (Q : MachineState → Prop) (s : St) (nnt k : Nat) (res : (Nat → Int) × Nat) (r : Nat) : Prop :=
  ∀ K o q (W : Nat → Int) (hc cur run : Nat) (si : BitVec 64) (ax : UInt64) (d : MachineData),
    (K = 115 ∧ o = 0) ∨ (K = 126 ∧ o = 4) → q + r = (E.P.d k).toNat → 1 ≤ r →
    NB E.P nnt q W hc cur run → si + BitVec.ofNat 64 o = E.e + BitVec.ofNat 64 (4 * (E.P.v k + q)) →
    d.regs = nbR r1 ax r si hc cur run → d.zmms = z → d.df = df → E.Img { s with w3 := W } d.dmem →
    hitPass E.P s.w2 r (E.P.v k + q) (upd W cur (W cur + run), hc) = res → At K d Q

/-- The run-length loop from either head to the stack loop (159), following `hitPass`. -/
theorem loop_nb (hz6 : z.zmm6 = vx E.A) (k : Nat) (hk : k < E.P.n) (res : (Nat → Int) × Nat)
    (cont : ∀ (d' : MachineData) (ax : UInt64) (si : BitVec 64) (cur run : Nat),
      d'.regs = { nbR r1 ax 0 si res.2 cur run with rdi := .ofBitVec E.A } →
      d'.zmms = z → d'.df = df → E.Img { s with w3 := res.1 } d'.dmem →
      HInv E.P nnt (E.P.d k).toNat res.1 res.2 → At 159 d' Q) :
    ∀ r, NbHead E r1 z df Q s nnt k res r := by
  have hdk := (h.dI k).2
  intro r
  induction r with
  | zero => intro K o q W hc cur run si ax d _ _ hr; omega
  | succ r ih =>
    intro K o q W hc cur run si ax d hK hqr _ hnb hsi hd hz hdf himg hres
    -- the flush once no neighbour is left
    have fin : ∀ (d' : MachineData) (ax' : UInt64) (si' : BitVec 64) (W' : Nat → Int) (hc' cur' run' : Nat),
        r = 0 → d'.regs = nbR r1 ax' 0 si' hc' cur' run' → d'.zmms = z → d'.df = df →
        E.Img { s with w3 := W' } d'.dmem → NB E.P nnt (q + 1) W' hc' cur' run' →
        hitPass E.P s.w2 r (E.P.v k + q + 1) (upd W' cur' (W' cur' + run'), hc') = res → At 156 d' Q := by
      intro d' ax' si' W' hc' cur' run' hr0 hd' hz' hdf' himg' hnb' hres'
      subst hr0
      have hq : q + 1 = (E.P.d k).toNat := by omega
      rw [hq] at hnb'
      simp only [hitPass] at hres'
      subst hres'
      exact nb_flush h hD r1 z df Q s nnt hF hnnt hr8 hr9 hr10 hrcx hz6 k W' hc' cur' run' hnb' ax' si' d' hd' hz' hdf'
        himg' (fun d'' h1 h2 h3 h4 h5 => cont d'' ax' si' cur' run' h1 h2 h3 h4 h5)
    rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- head 115
      refine step_nb h hD r1 z df Q s nnt hF hnnt hr8 hr9 hr10 hrcx 115 0 123 120 122 138 144 (.inl ⟨rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩) k q (r + 1) hk hqr (by omega) W hc cur run hnb si hsi ax d hd hz hdf himg ?_
      intro d1 ax1 W1 hc1 cur1 run1 hd1 hz1 hdf1 himg1 hnb1 hp1
      rw [hres, Nat.add_sub_cancel] at hp1
      refine At.seq (blk_dec 123 126 156 (.inr (.inr ⟨rfl, rfl, rfl⟩)) d1 (r + 1) (by omega) (by omega)
        (by rw [hd1] <;> rfl)) ?_
      intro d2 hr2 hz2 hm2 hdf2
      rw [← hm2] at himg1
      rw [Nat.add_sub_cancel]
      by_cases hr0 : r = 0
      · rw [if_pos hr0]
        exact fin d2 ax1 si W1 hc1 cur1 run1 hr0 (by rw [hr2, hd1, hr0] <;> rfl) (by rw [hz2, hz1])
          (by rw [hdf2, hdf1]) himg1 hnb1 hp1
      · rw [if_neg hr0]
        exact ih 126 4 (q + 1) W1 hc1 cur1 run1 si ax1 d2 (.inr ⟨rfl, rfl⟩) (by omega) (by omega) hnb1
          (by rw [← BitVec.add_zero si, hsi, addr_off, show 4 * (E.P.v k + q) + 4 = 4 * (E.P.v k + (q + 1)) by omega]) (by rw [hr2, hd1] <;> rfl)
          (by rw [hz2, hz1]) (by rw [hdf2, hdf1]) himg1 hp1
    · -- head 126
      refine step_nb h hD r1 z df Q s nnt hF hnnt hr8 hr9 hr10 hrcx 126 4 133 130 132 147 153 (.inr ⟨rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩) k q (r + 1) hk hqr (by omega) W hc cur run hnb si hsi ax d hd hz hdf himg ?_
      intro d1 ax1 W1 hc1 cur1 run1 hd1 hz1 hdf1 himg1 hnb1 hp1
      rw [hres, Nat.add_sub_cancel] at hp1
      refine At.seq (blk_decB d1 (r + 1) (by omega) (by omega) (by rw [hd1] <;> rfl)) ?_
      intro d2 hr2 hz2 hm2 hdf2
      rw [← hm2] at himg1
      rw [Nat.add_sub_cancel]
      have hsi8 : d1.regs.rsi.toBitVec + 8#64 = si + 8#64 := by rw [hd1] <;> rfl
      by_cases hr0 : r = 0
      · rw [if_pos hr0]
        refine At.seq (blk_jmp 137 156 (.inr (.inr (.inl ⟨rfl, rfl⟩))) d2) ?_
        intro d3 hr3 hz3 hm3 hdf3
        rw [← hm3] at himg1
        exact fin d3 ax1 (si + 8#64) W1 hc1 cur1 run1 hr0 (by rw [hr3, hr2, hsi8, hd1, hr0] <;> rfl)
          (by rw [hz3, hz2, hz1]) (by rw [hdf3, hdf2, hdf1]) himg1 hnb1 hp1
      · rw [if_neg hr0]
        refine ih 115 0 (q + 1) W1 hc1 cur1 run1 (si + 8#64) ax1 d2 (.inl ⟨rfl, rfl⟩) (by omega) (by omega) hnb1
          ?_ (by rw [hr2, hsi8, hd1] <;> rfl) (by rw [hz2, hz1]) (by rw [hdf2, hdf1]) himg1 hp1
        rw [BitVec.add_zero, show (8#64) = BitVec.ofNat 64 4 + BitVec.ofNat 64 4 by rfl, ← BitVec.add_assoc, hsi,
          addr_off, show 4 * (E.P.v k + q) + 4 = 4 * (E.P.v k + (q + 1)) by omega]

end nb

end NautyVerified.Hybrid.BsAsm
