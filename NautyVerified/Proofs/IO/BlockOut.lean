import NautyVerified.Proofs.IO.Block

/-!
# Output traces

Facts about the traces of `nv_put`, `nv_put_ints` and `nv_flush` (`Appends`)
that the harness proofs and the final composition use:

* `Emits ob t P bs P'`: the second half of `Appends`, without `OutOnly`, so
  that it also covers traces mixing output with input (`emits_neutral`:
  volatile loads and `nv_sysread` into another buffer change no output and
  keep `ob`'s pending bytes). `Emits` composes (`Emits.append`), and so does
  `Appends` (`Appends.append`).
* A trace that `Emits` from nothing pending to nothing pending writes its
  bytes from any state (`Emits.out_eq`), so `writes (t₀ ++ t) = writes t₀ ++ bs`
  (`Emits.writes_append`).
* `OutOnly` traces pass `inRunS`, changing only `ob`'s cells
  (`OutOnly.inRunS`), and satisfy `SysOK ib ob` (`OutOnly.sysOK`).
* `Wrote`: the invariant the proofs of `nv_io.c` carry while storing bytes.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Statement (InState OutState Cells offsetOf longOf nvCap inStep outStep)

theorem nameSyswrite_ne_sysread : Statement.nameSyswrite ≠ Statement.nameSysread := by
  decide +kernel

/-! ## Running traces -/

theorem outRun_nil (s : OutState) : outRun s ([] : trace) = s := rfl

theorem outRun_append (s : OutState) (t1 t2 : trace) :
    outRun s (t1 ++ t2) = outRun (outRun s t1) t2 :=
  List.foldl_append ..

theorem outRun_cons (s : OutState) (e : event) (t : List event) :
    outRun s (show trace from e :: t) = outRun (outStep s e) (show trace from t) := rfl

theorem outRun_single (s : OutState) (e : event) :
    outRun s (show trace from [e]) = outStep s e := rfl

theorem writes_eq (t : trace) : Statement.writes t = (outRun ⟨Cells.none, []⟩ t).out := rfl

theorem inRunS_nil (σ : InState) : inRunS σ ([] : trace) = some σ := rfl

theorem inRunS_append (σ : InState) (t1 t2 : trace) :
    inRunS σ (t1 ++ t2) = (inRunS σ t1).bind (inRunS · t2) :=
  List.foldlM_append ..

theorem OutOnly.append {ob : ident} {t1 t2 : trace} (h1 : OutOnly ob t1) (h2 : OutOnly ob t2) :
    OutOnly ob (t1 ++ t2) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact h1 e h
  · exact h2 e h

theorem OutOnly.nil (ob : ident) : OutOnly ob [] := fun _ h => absurd h (List.not_mem_nil)

/-! ## `Emits` -/

/-- From any state with `P` pending, `t` writes `F` and leaves `P'` pending,
where `F ++ P' = P ++ bs` (`Appends` without `OutOnly`). -/
def Emits (ob : ident) (t : trace) (P bs P' : List Nat) : Prop :=
  ∀ s, Pending ob s P → ∃ F, (outRun s t).out = s.out ++ F ∧
    Pending ob (outRun s t) P' ∧ F ++ P' = P ++ bs

theorem Appends.emits {ob : ident} {t : trace} {P bs P' : List Nat} (h : Appends ob t P bs P') :
    Emits ob t P bs P' := h.2

theorem Emits.append {ob : ident} {t1 t2 : trace} {P bs1 P1 bs2 P2 : List Nat}
    (h1 : Emits ob t1 P bs1 P1) (h2 : Emits ob t2 P1 bs2 P2) :
    Emits ob (t1 ++ t2) P (bs1 ++ bs2) P2 := by
  intro s hs
  obtain ⟨F1, ho1, hp1, he1⟩ := h1 s hs
  obtain ⟨F2, ho2, hp2, he2⟩ := h2 _ hp1
  refine ⟨F1 ++ F2, ?_, ?_, ?_⟩
  · rw [outRun_append, ho2, ho1, List.append_assoc]
  · rw [outRun_append]; exact hp2
  · rw [List.append_assoc, he2, ← List.append_assoc, he1, List.append_assoc]

theorem Appends.append {ob : ident} {t1 t2 : trace} {P bs1 P1 bs2 P2 : List Nat}
    (h1 : Appends ob t1 P bs1 P1) (h2 : Appends ob t2 P1 bs2 P2) :
    Appends ob (t1 ++ t2) P (bs1 ++ bs2) P2 :=
  ⟨h1.1.append h2.1, Emits.append h1.2 h2.2⟩

theorem Emits.nil (ob : ident) (P : List Nat) : Emits ob [] P [] P :=
  fun s hs => ⟨[], by simp [outRun_nil], hs, by simp⟩

theorem Appends.nil (ob : ident) (P : List Nat) : Appends ob [] P [] P :=
  ⟨OutOnly.nil ob, Emits.nil ob P⟩

theorem pending_nil (ob : ident) (s : OutState) : Pending ob s [] :=
  ⟨Nat.zero_le _, fun i h => absurd h (Nat.not_lt_zero i)⟩

/-- A trace that starts and ends with nothing pending writes its bytes from
any state. -/
theorem Emits.out_eq {ob : ident} {t : trace} {bs : List Nat} (h : Emits ob t [] bs [])
    (s : OutState) : (outRun s t).out = s.out ++ bs := by
  obtain ⟨F, ho, -, he⟩ := h s (pending_nil ob s)
  simp only [List.append_nil, List.nil_append] at he
  rw [ho, he]

theorem Emits.writes_append {ob : ident} {t : trace} {bs : List Nat} (h : Emits ob t [] bs [])
    (t₀ : trace) : Statement.writes (t₀ ++ t) = Statement.writes t₀ ++ bs := by
  rw [writes_eq, writes_eq, outRun_append, h.out_eq]

theorem Emits.writes {ob : ident} {t : trace} {bs : List Nat} (h : Emits ob t [] bs []) :
    Statement.writes t = bs := by
  rw [writes_eq, h.out_eq]; rfl

/-- What is left pending is bytes when what was pending and what was appended are. -/
theorem Emits.bytes {ob : ident} {t : trace} {P bs P' : List Nat} (h : Emits ob t P bs P')
    (hPl : P.length ≤ nvCap) (hP : ∀ c ∈ P, c < 256) (hbs : ∀ c ∈ bs, c < 256) :
    ∀ c ∈ P', c < 256 := by
  obtain ⟨F, -, -, he⟩ := h ⟨fun _ o => some P[o.toNat]!, []⟩ ⟨hPl, fun i _ => rfl⟩
  intro c hc
  have : c ∈ P ++ bs := he ▸ List.mem_append_right F hc
  rcases List.mem_append.1 this with h | h
  · exact hP c h
  · exact hbs c h

theorem flatMap_lineD_lt (xs : List Int) : ∀ c ∈ xs.flatMap lineD, c < 256 := by
  intro c hc
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 hc
  exact lineD_lt x c hx

/-! ## Events that change no output -/

/-- An event that writes nothing and keeps `ob`'s cells: a volatile load, or
`nv_sysread` into a buffer other than `ob`. -/
def Neutral (ob : ident) (e : event) : Prop :=
  (∃ chunk id ofs ev, e = .Event_vload chunk id ofs ev) ∨
  (∃ id ofs cap r, e = .Event_syscall Statement.nameSysread [.EVptr_global id ofs, .EVlong cap] r ∧
    id ≠ ob)

theorem outStep_neutral {ob : ident} {e : event} (h : Neutral ob e) (s : OutState) :
    (outStep s e).out = s.out ∧ ∀ o, (outStep s e).cells ob o = s.cells ob o := by
  rcases h with ⟨chunk, id, ofs, ev, rfl⟩ | ⟨id, ofs, cap, r, rfl, hne⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · have e : outStep s (.Event_syscall Statement.nameSysread [.EVptr_global id ofs, .EVlong cap] r) =
        { s with cells := s.cells.forget id (offsetOf ofs) (longOf cap) } := by
      simp only [outStep, nameSyswrite_ne_sysread.symm, ite_false, ite_true]
    rw [e]
    refine ⟨rfl, fun o => ?_⟩
    simp only [Cells.forget]
    rw [ite_eq_right (fun h => hne h.1.symm)]

theorem outRun_neutral {ob : ident} : ∀ {t : List event}, (∀ e ∈ t, Neutral ob e) →
    ∀ s : OutState, (outRun s (show trace from t)).out = s.out ∧
      ∀ o, (outRun s (show trace from t)).cells ob o = s.cells ob o
  | [], _, s => ⟨rfl, fun _ => rfl⟩
  | e :: t, h, s => by
    rw [outRun_cons]
    obtain ⟨h1, h2⟩ := outStep_neutral (h e (List.mem_cons_self ..)) s
    obtain ⟨h3, h4⟩ := outRun_neutral (t := t) (fun e he => h e (List.mem_cons_of_mem _ he)) (outStep s e)
    exact ⟨h3.trans h1, fun o => (h4 o).trans (h2 o)⟩

/-- Input events keep the output and what is pending. -/
theorem emits_neutral {ob : ident} {t : trace} (h : ∀ e ∈ (show List event from t), Neutral ob e)
    (P : List Nat) : Emits ob t P [] P := by
  intro s hs
  obtain ⟨h1, h2⟩ := outRun_neutral h s
  refine ⟨[], by rw [h1, List.append_nil], ⟨hs.1, fun i hi => by rw [h2]; exact hs.2 i hi⟩, by simp⟩

/-! ## Output traces against the input -/

theorem inStepS_outOnly {ob : ident} {e : event}
    (h : (∃ o v, e = .Event_vstore .Mint8unsigned ob o (.EVint v) ∧ offsetOf o < nvCap) ∨
      (∃ len r, e = .Event_syscall Statement.nameSyswrite [.EVptr_global ob Ptrofs.zero, .EVlong len]
        (.EVint r) ∧ 0 ≤ longOf len ∧ longOf len ≤ nvCap)) (σ : InState) :
    ∃ σ', inStepS σ e = some σ' ∧ σ'.rest = σ.rest ∧ ∀ id, id ≠ ob → ∀ o, σ'.cells id o = σ.cells id o := by
  rcases h with ⟨o, v, rfl, -⟩ | ⟨len, r, rfl, -⟩
  · refine ⟨{ σ with cells := σ.cells.set ob (offsetOf o) [some ((intOfZ (Lib.Integers.Int.unsigned v)).toNat % 256)] }, rfl, rfl, fun id hid o' => ?_⟩
    simp only [Cells.set]
    rw [ite_eq_right (fun h => hid h.1)]
  · refine ⟨σ, ?_, rfl, fun _ _ _ => rfl⟩
    simp only [inStepS, inStep, ite_eq_right nameSyswrite_ne_sysread]

/-- An output trace passes `inRunS`, changing only `ob`'s cells. -/
theorem OutOnly.inRunS {ob : ident} : ∀ {t : List event}, OutOnly ob (show trace from t) →
    ∀ σ : InState, ∃ σ', inRunS σ (show trace from t) = some σ' ∧ σ'.rest = σ.rest ∧
      ∀ id, id ≠ ob → ∀ o, σ'.cells id o = σ.cells id o
  | [], _, σ => ⟨σ, rfl, rfl, fun _ _ _ => rfl⟩
  | e :: t, h, σ => by
    obtain ⟨σ1, h1, r1, c1⟩ := inStepS_outOnly (h e (List.mem_cons_self ..)) σ
    obtain ⟨σ2, h2, r2, c2⟩ := OutOnly.inRunS (t := t) (fun e he => h e (List.mem_cons_of_mem _ he)) σ1
    refine ⟨σ2, ?_, r2.trans r1, fun id hid o => (c2 id hid o).trans (c1 id hid o)⟩
    show List.foldlM inStepS σ (e :: t) = _
    rw [List.foldlM_cons, h1]
    exact h2

/-- An output trace makes only the shim calls it accepts. -/
theorem OutOnly.sysOK {ob : ident} {t : trace} (h : OutOnly ob t) (ib : ident) : SysOK ib ob t := by
  intro e he name args res hrfl
  subst hrfl
  rcases h _ he with ⟨o, v, he', -⟩ | ⟨len, r, he', h0, h1⟩
  · cases he'
  · cases he'
    exact ⟨fun h => absurd h nameSyswrite_ne_sysread, fun _ => ⟨len, rfl, h0, h1⟩⟩

theorem SysOK.append {ib ob : ident} {t1 t2 : trace} (h1 : SysOK ib ob t1) (h2 : SysOK ib ob t2) :
    SysOK ib ob (t1 ++ t2) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact h1 e h
  · exact h2 e h

/-! ## Storing bytes -/

/-- The invariant while storing: `t` is output only, and from any state with
`P` pending it writes `F` and leaves `nv_outbuf[i] = W i` for each `i` in `K`. -/
def Wrote (ob : ident) (t : trace) (P F : List Nat) (K : Nat → Prop) (W : Nat → Nat) : Prop :=
  OutOnly ob t ∧ ∀ s, Pending ob s P →
    (outRun s t).out = s.out ++ F ∧ ∀ i, K i → (outRun s t).cells ob (i : Int) = some (W i)

theorem Wrote.start (ob : ident) (P : List Nat) :
    Wrote ob [] P [] (· < P.length) (fun i => P[i]!) :=
  ⟨OutOnly.nil ob, fun s hs => ⟨by simp [outRun_nil], fun i hi => hs.2 i hi⟩⟩

theorem Wrote.mono {ob : ident} {t : trace} {P F : List Nat} {K K' : Nat → Prop} {W W' : Nat → Nat}
    (h : Wrote ob t P F K W) (hK : ∀ i, K' i → K i ∧ W i = W' i) : Wrote ob t P F K' W' :=
  ⟨h.1, fun s hs => ⟨(h.2 s hs).1, fun i hi => by
    rw [(h.2 s hs).2 i (hK i hi).1, (hK i hi).2]⟩⟩

theorem toNat_longOf_lr {n : Nat} (h : n ≤ nvCap) : longOf (lr n) = n := by
  unfold longOf nvCap at *
  rw [intOfZ_Int64_signed, bv64_repr, intOfZ_zOfInt, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> omega

theorem offsetOf_zero : offsetOf Ptrofs.zero = 0 := rfl

theorem range_cells {ob : ident} {s : OutState} {P : List Nat} (hs : Pending ob s P) :
    (List.range P.length).map (fun (i : Nat) => (s.cells ob (i : Int)).getD Statement.junk) = P := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [hs.2 i h2, Option.getD_some, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

/-- The event of `nv_syswrite(nv_outbuf, n)`. -/
abbrev swEv (ob : ident) (n : Nat) (r : Lib.Integers.int) : event :=
  .Event_syscall Statement.nameSyswrite [.EVptr_global ob Ptrofs.zero, .EVlong (lr n)] (.EVint r)

theorem outStep_sw {ob : ident} {s : OutState} {P : List Nat} (hs : Pending ob s P)
    (r : Lib.Integers.int) :
    outStep s (swEv ob P.length r) = { s with out := s.out ++ P } := by
  have hl := toNat_longOf_lr hs.1
  have := hs.1
  simp only [outStep, ite_true, offsetOf_zero, hl]
  rw [ite_eq_left ⟨trivial, by omega, by omega⟩]
  simp only [Int.toNat_natCast, range_cells hs]

/-- Writing out what is pending. -/
theorem Wrote.flush (ob : ident) {P : List Nat} (hP : P.length ≤ nvCap) (r : Lib.Integers.int)
    (W : Nat → Nat) : Wrote ob [swEv ob P.length r] P P (fun _ => False) W := by
  refine ⟨?_, fun s hs => ⟨?_, fun _ h => h.elim⟩⟩
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    have := toNat_longOf_lr hP
    exact .inr ⟨_, r, rfl, by omega, by omega⟩
  · show (outStep s (swEv ob P.length r)).out = _
    rw [outStep_sw hs]

theorem unsigned_ir_byte {b : Nat} (hb : b < 256) :
    (intOfZ (Lib.Integers.Int.unsigned (ir b))).toNat % 256 = b := by
  rw [intOfZ_Int_unsigned, toNat_ir (by omega) (by omega)]
  simp only [Int.toNat_natCast]
  exact Nat.mod_eq_of_lt hb

/-- Storing the byte `b` at offset `j`. -/
theorem Wrote.store {ob : ident} {t : trace} {P F : List Nat} {K : Nat → Prop} {W : Nat → Nat}
    (h : Wrote ob t P F K W) {o : ptrofs} {j : Nat} (ho : offsetOf o = j) (hj : j < nvCap)
    {b : Nat} (hb : b < 256) :
    Wrote ob (t ++ (show trace from [.Event_vstore .Mint8unsigned ob o (.EVint (ir b))])) P F
      (fun i => K i ∨ i = j) (fun i => if i = j then b else W i) := by
  refine ⟨h.1.append ?_, fun s hs => ?_⟩
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    exact .inl ⟨o, _, rfl, by omega⟩
  obtain ⟨h1, h2⟩ := h.2 s hs
  have hst : ∀ s' : OutState, outStep s' (.Event_vstore .Mint8unsigned ob o (.EVint (ir b))) =
      { s' with cells := s'.cells.set ob j [some b] } := by
    intro s'
    simp only [outStep, ho, ite_eq_left (show (j : Int) < nvCap by omega), unsigned_ir_byte hb]
  rw [outRun_append, outRun_single, hst]
  refine ⟨h1, fun i hi => ?_⟩
  simp only [Cells.set, List.length_singleton]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left ⟨trivial, by omega, by omega⟩, ite_eq_left rfl]
    simp
  · rw [ite_eq_right (fun h' => hij (by omega)), ite_eq_right hij]
    exact h2 i (hi.resolve_right hij)

/-- The invariant gives `Appends` once `K` covers the pending bytes `P'`. -/
theorem Wrote.appends {ob : ident} {t : trace} {P F : List Nat} {K : Nat → Prop} {W : Nat → Nat}
    (h : Wrote ob t P F K W) {bs P' : List Nat} (hK : ∀ i < P'.length, K i ∧ W i = P'[i]!)
    (hP' : P'.length ≤ nvCap) (he : F ++ P' = P ++ bs) : Appends ob t P bs P' := by
  refine ⟨h.1, fun s hs => ⟨F, (h.2 s hs).1, ⟨hP', fun i hi => ?_⟩, he⟩⟩
  rw [(h.2 s hs).2 i (hK i hi).1, (hK i hi).2]

end NautyVerified.Proofs.IO
