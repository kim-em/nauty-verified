import Track4.Dense.LayoutOpen
import Kraken.X64.Monotonicity

/-!
# Transfer from a shadow program (route M, trap plus shadow)

A piece `p` of the whole program may jump into another piece (it is *open*). Its proofs are kept
on a *shadow* `q`: `p` with a *trap* (a data word of the same size, `trap n`) at each such jump
and possibly different zero-size labels, placed at the same address under its own sizes.

* `isTrap`, `trap`: a data word of positive size; executing it is `unimplemented`, so a step at a
  trap is `False` (`not_step1_trap`), and a run of `q` never executes one.
* `shadowWalk qd pd`: the positive-size directives of `qd` and `pd` correspond in order with the
  same sizes and the same directive, except that `qd` may have a trap where `pd` has anything of
  that size. Zero-size directives are skipped on either side.
* `labelsAgree qd pd`: every label used by a non-trap directive of `qd` is defined in `qd`, at the
  same offset as in `pd` (so at the same address when both are placed at the same start).
* `eventually_shadow`, `eventually_chunk_shadow`: a run of `q` is a run of the whole program.
* `step_embedded`, `step_jcc_*`, `step_jmp`, `chunk_step_*`: one step of the whole program at a
  directive of a piece, a `jcc`/`jmp label` whose label is resolved in (another) piece.
* `eventually_jcc_detour`, `eventually_jmp_back`: the glue that ends a segment at a jump.
-/

namespace Track4.Dense

open Kraken (Layout WellFormedLayout)

/-! ## Traps -/

/-- A trap of `n` bytes: a data word that a run never executes. -/
def trap (n : Nat) : Directive := .word n (.int64 0)

/-- A directive whose execution is `unimplemented`: a data word of positive size. -/
def isTrap : Directive → Bool
  | .word (_ + 1) _ => true
  | _ => false

theorem isTrap_trap (n : Nat) : isTrap (trap (n + 1)) = true := rfl

theorem trap_sizeOk (n : Nat) : SizeOk (trap n, n) = true := by simp [trap, SizeOk]

theorem trap_sizeOk_6 : SizeOk (trap 6, 6) = true := trap_sizeOk 6
theorem trap_sizeOk_5 : SizeOk (trap 5, 5) = true := trap_sizeOk 5

theorem trap_usedLabels (n : Nat) : (trap n).usedLabels = [] := rfl

theorem interp_trap_all {L : Kraken.Labels} {d : Directive} (hd : isTrap d = true)
    (s : MachineData) (r : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop) :
    ¬ (@Directive.interp L d s r next jmp).All post := by
  cases d with
  | word n e =>
    cases n with
    | zero => simp [isTrap] at hd
    | succ n => exact fun h => h
  | _ => exact absurd hd (by simp [isTrap])

/-- No step at a trap. -/
theorem not_step1_trap {p : Program} [l : WellFormedLayout p] {k : Nat} {d : Directive}
    (hd : p[k]? = some d) (ht : isTrap d = true) (s : MachineData) (P : MachineState → Prop) :
    ¬ step1 p.toExecutable ⟨s, p.toExecutable.addrOf k⟩ P := by
  intro h
  have hpos : 0 < l.size k := by
    cases d with
    | word n e =>
      cases n with
      | zero => simp [isTrap] at ht
      | succ n => simp only [Kraken.Layout.size, hd]; omega
    | _ => exact absurd ht (by simp [isTrap])
  unfold step1 Executable.step at h
  dsimp only at h
  letI := p.toExecutable.labels
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf p hd hpos)] at h
  exact interp_trap_all ht _ _ _ _ _ h

/-! ## The walk -/

/-- Drop the leading zero-size directives. -/
def dropZero : List (Directive × Nat) → List (Directive × Nat)
  | (_, 0) :: ps => dropZero ps
  | ps => ps

/-- The positive-size directives of `qs` and `ps` correspond in order, with the same sizes and the
same directives, except that `qs` may have a trap where `ps` has anything. -/
def shadowWalk : List (Directive × Nat) → List (Directive × Nat) → Bool
  | [], ps => (dropZero ps).isEmpty
  | (_, 0) :: qs, ps => shadowWalk qs ps
  | (d, n + 1) :: qs, ps =>
    match dropZero ps with
    | (e, m) :: ps' => m == n + 1 && (isTrap d || decide (d = e)) && shadowWalk qs ps'
    | [] => false

theorem dropZero_spec : ∀ ps : List (Directive × Nat),
    ∃ pre, (∀ x ∈ pre, x.2 = 0) ∧ ps = pre ++ dropZero ps
  | [] => ⟨[], by simp, rfl⟩
  | (d, 0) :: ps =>
    let ⟨pre, h1, h2⟩ := dropZero_spec ps
    ⟨(d, 0) :: pre, by simpa using h1, by simp only [dropZero, List.cons_append]; rw [← h2]⟩
  | (d, n + 1) :: ps => ⟨[], by simp, by simp [dropZero]⟩

theorem sum_snd_zero {l : List (Directive × Nat)} (h : ∀ x ∈ l, x.2 = 0) :
    (l.map Prod.snd).sum = 0 :=
  List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h y hy

/-- What the walk gives: each positive-size non-trap directive of `qs` is in `ps`, after the same
total size. -/
theorem shadowWalk_spec : ∀ (qs ps : List (Directive × Nat)), shadowWalk qs ps = true →
    ∀ k (hk : k < qs.length), 0 < qs[k].2 → isTrap qs[k].1 = false →
    ∃ k', ps[k']? = some qs[k] ∧
      ((qs.take k).map Prod.snd).sum = ((ps.take k').map Prod.snd).sum
  | [], _, _, _, hk, _, _ => absurd hk (by simp)
  | (_, 0) :: _, _, _, 0, _, hpos, _ => absurd hpos (by simp)
  | (_, 0) :: qs, ps, h, k + 1, hk, hpos, ht => by
    obtain ⟨k', h1, h2⟩ := shadowWalk_spec qs ps (by simpa [shadowWalk] using h) k
      (by simpa using hk) (by simpa using hpos) (by simpa using ht)
    exact ⟨k', by simpa using h1, by simpa using h2⟩
  | (d, n + 1) :: qs, ps, h, k, hk, hpos, ht => by
    obtain ⟨pre, hz, hps⟩ := dropZero_spec ps
    simp only [shadowWalk] at h
    revert h
    generalize dropZero ps = r at hps
    subst hps
    intro h
    match r, h with
    | (e, m) :: ps', h =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, hde⟩, hw⟩ := h
      have hpre := sum_snd_zero hz
      match k, hk, hpos, ht with
      | 0, _, _, ht =>
        have : d = e := hde.resolve_left (by simpa using ht)
        subst this
        refine ⟨pre.length, by simp, ?_⟩
        simp [hpre]
      | k + 1, hk, hpos, ht =>
        obtain ⟨k', h1, h2⟩ := shadowWalk_spec qs ps' hw k (by simpa using hk)
          (by simpa using hpos) (by simpa using ht)
        refine ⟨pre.length + (k' + 1), ?_, ?_⟩
        · rw [List.getElem?_append_right (by omega)]
          simpa using h1
        · have hl : (List.take (pre.length + (k' + 1)) (List.map Prod.snd pre)).sum = 0 := by
            rw [List.take_of_length_le (by simp)]; exact hpre
          have hk1 : pre.length + (k' + 1) - pre.length = k' + 1 := by omega
          simp only [List.take_append, List.take_succ_cons, List.map_append,
            List.map_cons, List.sum_append, List.sum_cons, List.map_take, hk1] at h2 ⊢
          rw [hl, h2]; omega

/-! ## Executables of sized directives -/

/-- `ds` placed at `a` with their sizes. -/
abbrev placedExe (a : Int64) (ds : List (Directive × Nat)) : Executable :=
  { startAddr := a, program := ds.map fun (d, n) => ⟨d, n⟩ }

theorem placedExe_addrOf (a : Int64) (ds : List (Directive × Nat)) (k : Nat) :
    (placedExe a ds).addrOf k = a + Int64.ofNat ((ds.take k).map Prod.snd).sum := by
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore, List.map_take, List.map_map]
  rfl

/-- The address of the first `.label x` of `ds` placed at `a` (a structural computation, which the
kernel evaluates; `Executable.labels` is by well-founded recursion). -/
def labelAddr (a : Int64) (ds : List (Directive × Nat)) (x : Kraken.Label) : Option Int64 :=
  (ds.findIdx? fun c => c.1.isLabel x).map fun m => a + Int64.ofNat ((ds.take m).map Prod.snd).sum

theorem label?_placed {a : Int64} {ds : List (Directive × Nat)} {x : Kraken.Label} {b : Int64}
    (h : labelAddr a ds x = some b) :
    (Kraken.Executable.labels (placedExe a ds)).label? x = some b := by
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm' : (ds.map fun (d, n) => (⟨d, n⟩ : Kraken.Sized Directive)).findIdx?
      (·.directive.isLabel x) = some m := by
    rw [List.findIdx?_map]; exact hm
  have := Kraken.Executable.withAddresses_findSome?_label_mk _ a x m hm'
  rw [← placedExe_addrOf]
  exact this

/-- The labels of `ds` with their offsets (sizes before them, plus `acc`), in order. -/
def labelOffs : Nat → List (Directive × Nat) → List (Kraken.Label × Nat)
  | _, [] => []
  | acc, (d, n) :: ds =>
    match d with
    | .label x => (x, acc) :: labelOffs (acc + n) ds
    | _ => labelOffs (acc + n) ds

theorem lookup_labelOffs (x : Kraken.Label) : ∀ (acc : Nat) (ds : List (Directive × Nat)),
    (labelOffs acc ds).lookup x =
      (ds.findIdx? fun c => c.1.isLabel x).map fun m => acc + ((ds.take m).map Prod.snd).sum
  | _, [] => by simp [labelOffs]
  | acc, (d, n) :: ds => by
    have ih := lookup_labelOffs x (acc + n) ds
    have hmap : ((ds.findIdx? fun c => c.1.isLabel x).map fun m => acc + n +
        ((ds.take m).map Prod.snd).sum) =
        (((ds.findIdx? fun c => c.1.isLabel x).map (· + 1)).map fun m =>
          acc + ((((d, n) :: ds).take m).map Prod.snd).sum) := by
      rw [Option.map_map]
      congr 1
      funext m
      simp only [Function.comp, List.take_succ_cons, List.map_cons, List.sum_cons]
      omega
    cases d with
    | label y =>
      by_cases hxy : x = y
      · subst hxy
        simp [labelOffs, List.findIdx?_cons, Kraken.Directive.isLabel]
      · have hb : (x == y) = false := by simpa using hxy
        simp only [labelOffs, List.lookup, hb]
        have hl : Kraken.Directive.isLabel x (Kraken.Directive.label (Instr := Instr)
            (Const := ConstExpr) y) = false := by
          cases h : Kraken.Directive.isLabel x (Kraken.Directive.label (Instr := Instr)
            (Const := ConstExpr) y)
          · rfl
          · exact absurd (Kraken.Directive.isLabel_iff.mp h) (fun e => hxy (by cases e; rfl))
        simp only [List.findIdx?_cons, hl, Bool.false_eq_true, ↓reduceIte]
        exact ih.trans hmap
    | instr i =>
      simp only [List.findIdx?_cons, Kraken.Directive.isLabel, Bool.false_eq_true, ↓reduceIte]
      exact ih.trans hmap
    | byteArray arr =>
      simp only [List.findIdx?_cons, Kraken.Directive.isLabel, Bool.false_eq_true, ↓reduceIte]
      exact ih.trans hmap
    | word w e =>
      simp only [List.findIdx?_cons, Kraken.Directive.isLabel, Bool.false_eq_true, ↓reduceIte]
      exact ih.trans hmap

theorem labelAddr_eq (a : Int64) (ds : List (Directive × Nat)) (x : Kraken.Label) :
    labelAddr a ds x = ((labelOffs 0 ds).lookup x).map fun o => a + Int64.ofNat o := by
  rw [lookup_labelOffs, Option.map_map, labelAddr]
  congr 1
  funext m
  simp

/-- `labelsAgreeT tq tp qd`: every label used by a non-trap directive of `qd` is in the table `tq`,
with the same offset as in `tp`. -/
def labelsAgreeT (tq tp : List (Kraken.Label × Nat)) (qd : List (Directive × Nat)) : Bool :=
  qd.all fun c => isTrap c.1 || c.1.usedLabels.all fun x =>
    match tq.lookup x with
    | some o => decide (tp.lookup x = some o)
    | none => false

/-- `labelsAgree qd pd`: every label used by a non-trap directive of `qd` is defined in `qd`, at
the same offset as in `pd`. -/
def labelsAgree (qd pd : List (Directive × Nat)) : Bool :=
  labelsAgreeT (labelOffs 0 qd) (labelOffs 0 pd) qd

theorem labelsAgree_spec {a : Int64} {qd pd : List (Directive × Nat)}
    (h : labelsAgree qd pd = true) {c : Directive × Nat} (hc : c ∈ qd) (ht : isTrap c.1 = false)
    {x : Kraken.Label} (hx : x ∈ c.1.usedLabels) :
    ∃ b, (Kraken.Executable.labels (placedExe a qd)).label? x = some b ∧
      (Kraken.Executable.labels (placedExe a pd)).label? x = some b := by
  have h1 := List.all_eq_true.mp h c hc
  simp only [ht, Bool.false_or, List.all_eq_true] at h1
  have h2 := h1 x hx
  cases ho : (labelOffs 0 qd).lookup x with
  | none => rw [ho] at h2; cases h2
  | some o =>
    rw [ho] at h2
    have he : (labelOffs 0 pd).lookup x = some o := of_decide_eq_true h2
    refine ⟨a + Int64.ofNat o, label?_placed ?_, label?_placed ?_⟩
    · rw [labelAddr_eq, ho]; rfl
    · rw [labelAddr_eq, he]; rfl

/-- An executable is `ds` placed at `a` when its start and its sized directives are (a form that
`decide +kernel` checks). -/
theorem exe_eq_placed {e : Executable} {a : Int64} {ds : List (Directive × Nat)}
    (hs : e.startAddr = a) (hp : e.program.map (fun c => (c.directive, c.size)) = ds) :
    e = placedExe a ds := by
  obtain ⟨st, prog⟩ := e
  subst hs hp
  simp only [placedExe, List.map_map]
  congr 1
  conv => lhs; rw [← List.map_id prog]
  rfl

theorem placedExe_getElem? {a : Int64} {ds : List (Directive × Nat)} {k : Nat}
    {c : Kraken.Sized Directive} (h : (placedExe a ds).program[k]? = some c) :
    ds[k]? = some (c.directive, c.size) := by
  rw [List.getElem?_map] at h
  cases hh : ds[k]? with
  | none => rw [hh] at h; cases h
  | some x => rw [hh] at h; cases h; rfl

/-! ## The shadow theorem -/

/-- `L` restricted to the labels `ls`. -/
@[instance_reducible]
def restrictLabels (L : Kraken.Labels) (ls : List Kraken.Label) : Kraken.Labels :=
  ⟨fun x => if x ∈ ls then L.label? x else none⟩

theorem restrictLabels_label? (L : Kraken.Labels) (ls : List Kraken.Label) (x : Kraken.Label) :
    (restrictLabels L ls).label? x = if x ∈ ls then L.label? x else none := rfl

theorem restrictLabels_subset (L : Kraken.Labels) (ls : List Kraken.Label) :
    restrictLabels L ls ⊆ L := by
  intro x b hx
  rw [restrictLabels_label?] at hx
  split at hx
  · exact hx
  · cases hx

/-- A run of the shadow `q` is a run of `Q`, when `p` sits inside `Q` and `q`, `p` placed at the
same address correspond by `shadowWalk` and `labelsAgree`. -/
theorem eventually_shadow {q p Q : Program} [Lq : WellFormedLayout q] [Lp : WellFormedLayout p]
    [LQ : Layout Q] (he : Embeds p Q) (a : Int64) (qd pd : List (Directive × Nat))
    (hq : q.toExecutable = placedExe a qd) (hp : p.toExecutable = placedExe a pd)
    (hw : shadowWalk qd pd = true) (hl : labelsAgree qd pd = true)
    {post : MachineState → Prop} {init : MachineState}
    (hev : Eventually (step1 q.toExecutable) post init) :
    Eventually (step1 Q.toExecutable) post init := by
  refine Eventually.sim (fun ⟨sd, spc⟩ P hstep => ?_) hev
  by_cases hpos : ∃ c ∈ q.toExecutable.directivesAtAddress spc, 0 < c.size
  · obtain ⟨c, hc, hcpos⟩ := hpos
    obtain ⟨i, rfl, hia⟩ := Kraken.Program.mem_directivesAtAddress q hc
    have hcpos' : 0 < Lq.size i := hcpos
    have hqi : qd[i.1]? = some (q[i], Lq.size i) := by
      have h1 := Kraken.Layout.apply_getElem? q i.1
      rw [List.getElem?_eq_getElem i.isLt, Option.map_some] at h1
      have h2 := (congrArg (fun e : Executable => e.program[i.1]?) hq).symm.trans h1
      exact placedExe_getElem? h2
    have hilt : i.1 < qd.length := (List.getElem?_eq_some_iff.mp hqi).1
    have hqi' : qd[i.1] = (q[i], Lq.size i) := (List.getElem?_eq_some_iff.mp hqi).2
    have hz := Kraken.Program.directivesAtAddress_addrOf q (k := i.1)
      (List.getElem?_eq_getElem i.isLt) hcpos'
    unfold step1 Executable.step at hstep
    dsimp only at hstep
    subst hia
    letI := q.toExecutable.labels
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hz] at hstep
    cases ht : isTrap q[i]
    case true =>
      simp only [Directives.interp] at hstep
      exact absurd hstep (interp_trap_all ht _ _ _ _ _)
    case false =>
    obtain ⟨k', hk', hsum⟩ := shadowWalk_spec qd pd hw i.1 hilt (by rw [hqi']; exact hcpos')
      (by rw [hqi']; exact ht)
    rw [hqi'] at hk'
    have hpk : p[k']? = some q[i] ∧ Lp.size k' = Lq.size i := by
      have h1 := Kraken.Layout.apply_getElem? p k'
      have h2 : (placedExe a pd).program[k']? = p[k']?.map fun d => ⟨d, Lp.size k'⟩ := by
        rw [← hp]; exact h1
      rw [List.getElem?_map, hk'] at h2
      cases hh : p[k']? with
      | none => rw [hh] at h2; cases h2
      | some x =>
        rw [hh] at h2
        simp only [Option.map_some, Option.some.injEq, Kraken.Sized.mk.injEq] at h2
        exact ⟨by rw [h2.1], h2.2.symm⟩
    have haddr : p.toExecutable.addrOf k' = q.toExecutable.addrOf i := by
      rw [hp, hq, placedExe_addrOf, placedExe_addrOf, hsum]
    have hzp := Kraken.Program.directivesAtAddress_addrOf p hpk.1 (by rw [hpk.2]; exact hcpos')
    rw [haddr, hpk.2] at hzp
    have hcont : Kraken.Program.ContainsAddr p (q.toExecutable.addrOf i) := by
      obtain ⟨pre, hpre, -⟩ := hzp
      exact Kraken.Program.containsAddr_of_mem_directivesAtAddress p (c := ⟨q[i], Lq.size i⟩)
        (by rw [hpre]; simp) hcpos'
    have hQ := zeroSizePrefix_trans (he.dirs _ hcont) hzp
    left
    unfold step1 Executable.step
    dsimp only
    letI := Q.toExecutable.labels
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hQ]
    -- the labels `q[i]` uses agree
    have hlab : ∀ x ∈ q[i].usedLabels, ∃ b, (Kraken.Executable.labels q.toExecutable).label? x = some b ∧
        (Kraken.Executable.labels p.toExecutable).label? x = some b := by
      intro x hx
      rw [hq, hp]
      exact labelsAgree_spec hl (List.getElem_mem hilt) (by rw [hqi']; exact ht) (by rw [hqi']; exact hx)
    have hRq := restrictLabels_subset (Kraken.Executable.labels q.toExecutable) q[i].usedLabels
    have hRQ : restrictLabels (Kraken.Executable.labels q.toExecutable) q[i].usedLabels ⊆
        Kraken.Executable.labels Q.toExecutable := by
      intro x b hx
      rw [restrictLabels_label?] at hx
      split at hx
      · rename_i hm
        obtain ⟨b', hb1, hb2⟩ := hlab x hm
        rw [hb1] at hx
        exact he.labels x b ((Option.some.inj hx) ▸ hb2)
      · cases hx
    have hb : ∀ x ∈ q[i].usedLabels,
        ((restrictLabels (Kraken.Executable.labels q.toExecutable) q[i].usedLabels).label? x).isSome := by
      intro x hx
      obtain ⟨b, hb1, -⟩ := hlab x hx
      rw [restrictLabels_label?, ite_eq_left hx, hb1]; rfl
    have hb' : ∀ c ∈ [(⟨q[i], Lq.size i⟩ : Kraken.Sized Directive)], ∀ x ∈ c.directive.usedLabels,
        ((restrictLabels (Kraken.Executable.labels q.toExecutable) q[i].usedLabels).label? x).isSome := by
      intro c hc
      rw [List.mem_singleton] at hc
      subst hc
      exact hb
    rw [← Directives.interp_mono hRQ _ hb', Directives.interp_mono hRq _ hb']
    exact hstep
  · have hall0 : Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress spc) [] :=
      ⟨q.toExecutable.directivesAtAddress spc, by simp,
        fun c hc => Classical.byContradiction fun hz => hpos ⟨c, hc, Nat.pos_of_ne_zero hz⟩⟩
    unfold step1 Executable.step at hstep
    dsimp only at hstep
    letI := q.toExecutable.labels
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0,
      Directives.interp, Kraken.Effects.All] at hstep
    exact .inr hstep

/-- `sizedLayout` of directives with the right sizes, a total size below `2 ^ 64` and distinct
labels, is well formed. -/
@[instance_reducible]
def sizedWF (a : Int64) (qd : List (Directive × Nat)) (hok : qd.all SizeOk = true)
    (hsz : (qd.map Prod.snd).sum < 2 ^ 64) (hnd : (Kraken.Program.labels (qd.map Prod.fst)).Nodup) :
    WellFormedLayout (qd.map Prod.fst) :=
  @WellFormedLayout.mk _ _ _ (sizedLayout a (qd.map Prod.fst) (qd.map Prod.snd))
    (by rw [size_sizedLayout (p := qd.map Prod.fst) rfl rfl hok]; exact hsz) hnd

theorem sizedWF_apply (a : Int64) (qd : List (Directive × Nat)) (hok : qd.all SizeOk = true)
    (hsz : (qd.map Prod.snd).sum < 2 ^ 64) (hnd : (Kraken.Program.labels (qd.map Prod.fst)).Nodup) :
    (sizedWF a qd hok hsz hnd).toLayout.apply (qd.map Prod.fst) = placedExe a qd :=
  (placed_eq_sized a qd hok).symm

/-- `eventually_of_interp` for directives placed with their sizes. -/
theorem placed_eventually_of_interp (a : Int64) (qd : List (Directive × Nat))
    (hok : qd.all SizeOk = true) (hsz : (qd.map Prod.snd).sum < 2 ^ 64)
    (hnd : (Kraken.Program.labels (qd.map Prod.fst)).Nodup) {k : Nat} {d : Directive}
    (hd : (qd.map Prod.fst)[k]? = some d) {post : MachineState → Prop} {s : MachineData}
    (h : (@Directive.interp (Kraken.Executable.labels (placedExe a qd)) d s
        ⟨(placedExe a qd).addrOf k, (placedExe a qd).addrOf (k + 1)⟩
        (fun s' => .done ⟨s', (placedExe a qd).addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (step1 (placedExe a qd)) post ⟨s, (placedExe a qd).addrOf k⟩ := by
  have e : @List.toExecutable _ _ (qd.map Prod.fst) (sizedWF a qd hok hsz hnd).toLayout =
      placedExe a qd := sizedWF_apply a qd hok hsz hnd
  have := @eventually_of_interp _ (sizedWF a qd hok hsz hnd) k d hd post s
    (by rw [e]; exact h)
  rw [e] at this
  exact this

/-- **Shadow transfer** to a chunk of `catAll cs`: a run of `qd` placed at `a` is a run of the whole
program, when the chunk placed by the whole program's layout is `pd` at `a`, and `qd`, `pd`
correspond by `shadowWalk` and `labelsAgree`. The chunk need not be closed. -/
theorem eventually_chunk_shadow (cs : List Program) (l : WellFormedLayout (catAll cs)) (i : Nat)
    (h : i < cs.length) (a : Int64) (qd pd : List (Directive × Nat))
    (hp : (chunkWF cs l i h).toLayout.apply cs[i] = placedExe a pd)
    (hqok : qd.all SizeOk = true) (hqsz : (qd.map Prod.snd).sum < 2 ^ 64)
    (hqnd : (Kraken.Program.labels (qd.map Prod.fst)).Nodup)
    (hw : shadowWalk qd pd = true) (hl : labelsAgree qd pd = true)
    {post : MachineState → Prop} {init : MachineState}
    (hev : Eventually (step1 (placedExe a qd)) post init) :
    Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post init :=
  @eventually_shadow (qd.map Prod.fst) cs[i] (catAll cs) (sizedWF a qd hqok hqsz hqnd)
    (chunkWF cs l i h) l.toLayout (embeds_chunk cs l i h) a qd pd
    (sizedWF_apply a qd hqok hqsz hqnd) hp hw hl post init
    (Eq.mpr (congrArg (fun e => Eventually (step1 e) post init) (sizedWF_apply a qd hqok hqsz hqnd)) hev)

/-! ## One step of the whole program at a directive of a piece -/

/-- One step of `Q` at a positive-size directive `d` of a piece `p` inside `Q`, at `p`'s address. -/
theorem step_embedded {p Q : Program} [Lp : WellFormedLayout p] [LQ : Layout Q] (he : Embeds p Q)
    {k : Nat} {d : Directive} (hd : p[k]? = some d) (hpos : 0 < Lp.size k)
    {post : MachineState → Prop} {s : MachineData}
    (h : (@Directive.interp (Kraken.Executable.labels Q.toExecutable) d s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All
        (Eventually (step1 Q.toExecutable) post)) :
    Eventually (step1 Q.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hzp := Kraken.Program.directivesAtAddress_addrOf p hd hpos
  have hcont : Kraken.Program.ContainsAddr p (p.toExecutable.addrOf k) := by
    obtain ⟨pre, hpre, -⟩ := hzp
    exact Kraken.Program.containsAddr_of_mem_directivesAtAddress p (c := ⟨d, Lp.size k⟩)
      (by rw [hpre]; simp) hpos
  have hQ := zeroSizePrefix_trans (he.dirs _ hcont) hzp
  have hc : p.toExecutable.program[k]? = some ⟨d, Lp.size k⟩ := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  refine .step _ _ ?_ fun _ h => h
  generalize Eventually (step1 Q.toExecutable) post = E at h ⊢
  unfold step1 Executable.step
  dsimp only
  letI := Q.toExecutable.labels
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hQ]
  simpa [Directives.interp, hsucc] using h

theorem size_instr_pos {p : Program} [Lp : Layout p] {k : Nat} {i : Instr}
    (hd : p[k]? = some (.instr i)) : 0 < Lp.size k := by
  simp only [Kraken.Layout.size, hd]
  exact Lp.instrSize_pos k

/-- A `jcc` of a piece `p` inside `Q`, whose label `Q` resolves to `b`. -/
theorem step_jcc {p Q : Program} [Lp : WellFormedLayout p] [LQ : Layout Q] (he : Embeds p Q)
    {k : Nat} {aw : Width} {ow : Width} {cc : CondCode} {lbl : Kraken.Label}
    (hd : p[k]? = some (.instr (.regular aw ow (.jcc cc lbl)))) {b : Int64}
    (hlab : (Kraken.Executable.labels Q.toExecutable).label? lbl = some b)
    {post : MachineState → Prop} {s : MachineData}
    (h : if cc.interp s.status then Eventually (step1 Q.toExecutable) post ⟨s, b⟩
      else Eventually (step1 Q.toExecutable) post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 Q.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_embedded he hd (size_instr_pos hd) ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  cases hc : cc.interp s.status
  · simpa [hc, Kraken.Effects.All] using h
  · simpa [hc, Kraken.Labels.label!_of_label? hlab, Kraken.Effects.All] using h

theorem step_jcc_taken {p Q : Program} [Lp : WellFormedLayout p] [LQ : Layout Q] (he : Embeds p Q)
    {k : Nat} {aw : Width} {ow : Width} {cc : CondCode} {lbl : Kraken.Label}
    (hd : p[k]? = some (.instr (.regular aw ow (.jcc cc lbl)))) {b : Int64}
    (hlab : (Kraken.Executable.labels Q.toExecutable).label? lbl = some b)
    {post : MachineState → Prop} {s : MachineData} (hc : cc.interp s.status = true)
    (h : Eventually (step1 Q.toExecutable) post ⟨s, b⟩) :
    Eventually (step1 Q.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_jcc he hd hlab (by simpa [hc] using h)

theorem step_jcc_not_taken {p Q : Program} [Lp : WellFormedLayout p] [LQ : Layout Q]
    (he : Embeds p Q) {k : Nat} {aw : Width} {ow : Width} {cc : CondCode} {lbl : Kraken.Label}
    (hd : p[k]? = some (.instr (.regular aw ow (.jcc cc lbl)))) {b : Int64}
    (hlab : (Kraken.Executable.labels Q.toExecutable).label? lbl = some b)
    {post : MachineState → Prop} {s : MachineData} (hc : cc.interp s.status = false)
    (h : Eventually (step1 Q.toExecutable) post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 Q.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ :=
  step_jcc he hd hlab (by simpa [hc] using h)

/-- `jmp label` (`rel32`/`rel8` form) of a piece `p` inside `Q`, whose label `Q` resolves to `b`. -/
theorem step_jmp {p Q : Program} [Lp : WellFormedLayout p] [LQ : Layout Q] (he : Embeds p Q)
    {k : Nat} {aw : Width} {ow : Width} {lbl : Kraken.Label}
    (hd : p[k]? = some (.instr (.regular aw ow
      (.jmp (.rel (.sub (.label lbl) .after_current_instruction)))))) {b : Int64}
    (hlab : (Kraken.Executable.labels Q.toExecutable).label? lbl = some b)
    {post : MachineState → Prop} {s : MachineData}
    (h : Eventually (step1 Q.toExecutable) post ⟨s, b⟩) :
    Eventually (step1 Q.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_embedded he hd (size_instr_pos hd) ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, Kraken.Labels.label!_of_label? hlab, Kraken.Effects.All]
  have e : ∀ x y : Int64, x + (y - x) = y := by intro x y; grind
  simpa [Kraken.Effects.All, e] using h

/-! ## Glue: a segment that ends at a jump -/

/-- A run that ends at a `jcc` of `p` (inside `Q`) with `R` holding, continued on both branches. -/
theorem eventually_jcc_detour {p Q : Program} [Lp : WellFormedLayout p] [LQ : Layout Q]
    (he : Embeds p Q) {k : Nat} {aw : Width} {ow : Width} {cc : CondCode} {lbl : Kraken.Label}
    (hd : p[k]? = some (.instr (.regular aw ow (.jcc cc lbl)))) {b : Int64}
    (hlab : (Kraken.Executable.labels Q.toExecutable).label? lbl = some b)
    {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (hseg : Eventually (step1 Q.toExecutable)
      (fun s => s.pc = p.toExecutable.addrOf k ∧ R s.data) init)
    (htaken : ∀ s, R s → cc.interp s.status = true → Eventually (step1 Q.toExecutable) post ⟨s, b⟩)
    (hnot : ∀ s, R s → cc.interp s.status = false →
      Eventually (step1 Q.toExecutable) post ⟨s, p.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 Q.toExecutable) post init :=
  eventually_trans _ _ _ _ hseg fun ⟨sd, spc⟩ ⟨hpc, hR⟩ => by
    dsimp only at hpc hR
    subst hpc
    cases hc : cc.interp sd.status
    · exact step_jcc_not_taken he hd hlab hc (hnot sd hR hc)
    · exact step_jcc_taken he hd hlab hc (htaken sd hR hc)

/-- A run that ends at a `jmp label` of `p` (inside `Q`) with `R` holding, continued at the label. -/
theorem eventually_jmp_back {p Q : Program} [Lp : WellFormedLayout p] [LQ : Layout Q]
    (he : Embeds p Q) {k : Nat} {aw : Width} {ow : Width} {lbl : Kraken.Label}
    (hd : p[k]? = some (.instr (.regular aw ow
      (.jmp (.rel (.sub (.label lbl) .after_current_instruction)))))) {b : Int64}
    (hlab : (Kraken.Executable.labels Q.toExecutable).label? lbl = some b)
    {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (hrun : Eventually (step1 Q.toExecutable)
      (fun s => s.pc = p.toExecutable.addrOf k ∧ R s.data) init)
    (hk : ∀ s, R s → Eventually (step1 Q.toExecutable) post ⟨s, b⟩) :
    Eventually (step1 Q.toExecutable) post init :=
  eventually_trans _ _ _ _ hrun fun ⟨sd, spc⟩ ⟨hpc, hR⟩ => by
    dsimp only at hpc hR
    subst hpc
    exact step_jmp he hd hlab (hk sd hR)

/-! ## The same for the chunks of `catAll cs` -/

/-- A label of the `j`-th chunk (under the layout the whole program induces on it) is resolved to
the same address by the whole program. -/
theorem chunk_label (cs : List Program) (l : WellFormedLayout (catAll cs)) (j : Nat)
    (hj : j < cs.length) {lbl : Kraken.Label} {b : Int64}
    (hlab : (Kraken.Executable.labels
      (@Kraken.Program.toExecutable _ _ cs[j] (chunkWF cs l j hj).toLayout)).label? lbl = some b) :
    (Kraken.Executable.labels
      (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)).label? lbl = some b :=
  @Embeds.labels _ (chunkWF cs l j hj).toLayout _ l.toLayout (embeds_chunk cs l j hj) lbl b hlab

/-- The whole program resolves a label of the `j`-th chunk, first defined at its index `m`, to the
address of directive `m` of the chunk. -/
theorem chunk_label_addrOf (cs : List Program) (l : WellFormedLayout (catAll cs)) (j : Nat)
    (hj : j < cs.length) {lbl : Kraken.Label} {m : Nat}
    (hm : cs[j].findIdx? (·.isLabel lbl) = some m) :
    (Kraken.Executable.labels
      (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)).label? lbl =
      some ((@Kraken.Program.toExecutable _ _ cs[j] (chunkWF cs l j hj).toLayout).addrOf m) :=
  chunk_label cs l j hj (@Kraken.label?_eq_some_addrOf _ _ cs[j] (chunkWF cs l j hj).toLayout _ _ hm)

/-- `eventually_jcc_detour` for a `jcc` of the `i`-th chunk. -/
theorem chunk_jcc_detour (cs : List Program) (l : WellFormedLayout (catAll cs)) (i : Nat)
    (hi : i < cs.length) {k : Nat} {aw : Width} {ow : Width} {cc : CondCode} {lbl : Kraken.Label}
    (hd : cs[i][k]? = some (.instr (.regular aw ow (.jcc cc lbl)))) {b : Int64}
    (hlab : (Kraken.Executable.labels
      (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)).label? lbl = some b)
    {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (hseg : Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout))
      (fun s => s.pc =
        (@Kraken.Program.toExecutable _ _ cs[i] (chunkWF cs l i hi).toLayout).addrOf k ∧ R s.data)
      init)
    (htaken : ∀ s, R s → cc.interp s.status = true →
      Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post ⟨s, b⟩)
    (hnot : ∀ s, R s → cc.interp s.status = false →
      Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post
        ⟨s, (@Kraken.Program.toExecutable _ _ cs[i] (chunkWF cs l i hi).toLayout).addrOf (k + 1)⟩) :
    Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post init :=
  @eventually_jcc_detour cs[i] (catAll cs) (chunkWF cs l i hi) l.toLayout (embeds_chunk cs l i hi)
    k aw ow cc lbl hd b hlab R post init hseg htaken hnot

/-- `eventually_jmp_back` for a `jmp label` of the `i`-th chunk. -/
theorem chunk_jmp_back (cs : List Program) (l : WellFormedLayout (catAll cs)) (i : Nat)
    (hi : i < cs.length) {k : Nat} {aw : Width} {ow : Width} {lbl : Kraken.Label}
    (hd : cs[i][k]? = some (.instr (.regular aw ow
      (.jmp (.rel (.sub (.label lbl) .after_current_instruction)))))) {b : Int64}
    (hlab : (Kraken.Executable.labels
      (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)).label? lbl = some b)
    {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (hrun : Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout))
      (fun s => s.pc =
        (@Kraken.Program.toExecutable _ _ cs[i] (chunkWF cs l i hi).toLayout).addrOf k ∧ R s.data)
      init)
    (hk : ∀ s, R s →
      Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post ⟨s, b⟩) :
    Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post init :=
  @eventually_jmp_back cs[i] (catAll cs) (chunkWF cs l i hi) l.toLayout (embeds_chunk cs l i hi)
    k aw ow lbl hd b hlab R post init hrun hk

end Track4.Dense
