import NautyVerified.Statement.Compose
import NautyVerified.Program.Dense
import NautyVerified.Logic.Call

/-!
# The end-to-end theorem for dense nauty, from `main`'s specification

`densenauty_binary_correct_of` proves `densenauty_binary_correct`'s statement
(`Statement/Final.lean`) from `MainOK ib ob`, the specification the proof of
`main` provides, for `ib` and `ob` the program's identifiers of the shim's
buffers `nv_inbuf` and `nv_outbuf`.

- `mainSpecB ib ob G cs`: from the program's initial memory, `main` returns
  0, its trace passes the strict input check `inRunS` from
  `⟨Cells.none, cs⟩`, makes only shim calls the shim accepts (`SysOK ib ob`),
  and writes `render (expected G)`. `MainOK ib ob`: `main` meets it for every
  graph within the bounds, every encoding `ins` of it, every input text of
  `ins` and every chunking `cs` of that text.
- `init_mem_some`: the linked program has an initial memory. CompCert's
  `init_mem_exists` asks for every global's initialiser to be aligned and to
  take addresses of known symbols only; `initOk` checks both and the kernel
  evaluates it on the program (`initOk_prog`).
- `exec_of_main`: a specification `main` satisfies from the initial memory
  gives an execution of the program from its initial state to a return from
  `main`, whose trace, result and final memory satisfy the postcondition.
- `refRuns_of_main`: `MainOK` gives `binary_of_execution`'s reference
  executions; `densenauty_binary_correct_of`, `densenauty_shim_calls_ok_of`
  (every consistent behaviour calls the shim only as it accepts) and
  `densenauty_reference_exists_of` (non-vacuity: for every input text and
  chunking, the reference execution is a behaviour of the binary consistent
  with the input) follow.
-/

namespace NautyVerified.Statement

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Behaviors
open CompCert4Lean.Common.Smallstep CompCert4Lean.Common.Values CompCert4Lean.Common.AST
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Memory
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic
open NautyVerified.Proofs.IO (inRunS SysOK)
open Hex.GraphIso

/-! ## The initial memory exists -/

/-- `init_data_list_aligned p l`, decided. -/
def alignedB : Z → List init_data → Bool
  | _, [] => true
  | p, i :: rest => decide (intOfZ (Genv.init_data_alignment i) ∣ intOfZ p) &&
      alignedB (ZArith.BinInt.Z.add p (init_data_size i)) rest

theorem aligned_of : ∀ (p : Z) (l : List init_data), alignedB p l = true →
    Genv.init_data_list_aligned p l
  | _, [], _ => trivial
  | p, i :: rest, h => by
    simp only [alignedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨c, hc⟩, h2⟩ := h
    refine ⟨⟨zOfInt c, ?_⟩, aligned_of _ rest h2⟩
    apply intOfZ_injective
    show intOfZ p = intOfZ (zOfInt (intOfZ (Genv.init_data_alignment i) * intOfZ (zOfInt c)))
    rw [intOfZ_zOfInt, intOfZ_zOfInt, hc]

/-- Every `Init_addrof` in `l` names a symbol of `ge`. -/
def addrsB {F V : Type} (ge : Genv.t F V) (l : List init_data) : Bool :=
  l.all fun d => match d with
    | .Init_addrof i _ => (Genv.find_symbol ge i).isSome
    | _ => true

theorem addrs_of {F V : Type} {ge : Genv.t F V} {l : List init_data} (h : addrsB ge l = true) :
    ∀ i o, Init_addrof i o ∈ l → ∃ b, Genv.find_symbol ge i = some b := by
  intro i o hm
  have := List.all_eq_true.1 h _ hm
  simp only at this
  exact Option.isSome_iff_exists.1 this

/-- The hypothesis of `init_mem_exists`, decided. -/
def initOk {F V : Type} (p : program F V) : Bool :=
  p.prog_defs.all fun d => match d.2 with
    | .Gvar v => alignedB ZArith.BinInt.Z.Z0 v.gvar_init && addrsB (Genv.globalenv p) v.gvar_init
    | .Gfun _ => true

theorem init_mem_of {F V : Type} {p : program F V} (h : initOk p = true) :
    ∃ m, Genv.init_mem p = some m := by
  refine Genv.init_mem_exists F V p fun id v hm => ?_
  have := List.all_eq_true.1 h _ hm
  simp only [Bool.and_eq_true] at this
  exact ⟨aligned_of _ _ this.1, addrs_of this.2⟩

/-- The linked dense program, as `Genv.init_mem` takes it. -/
abbrev denseProg := Cfrontend.Ctypes.program_of_program Source.dense.locals

kernel_rfl initOk_prog : initOk denseProg = true

/-- The linked program has an initial memory. -/
theorem init_mem_some : ∃ m, Genv.init_mem denseProg = some m := init_mem_of initOk_prog

/-! ## An execution from a specification of `main` -/

kernel_rfl prog_main_eq : Source.dense.locals.prog_main = Source.dense.id.main

kernel_rfl main_lookup :
  (Genv.find_symbol Program.ge.genv_genv Source.dense.id.main).bind
    (Genv.find_funct_ptr Program.ge.genv_genv) = some (.Internal Source.dense.fn.main)

kernel_rfl ge_eq : Program.ge.genv_genv = Genv.globalenv denseProg

theorem type_main :
    type_of_fundef (.Internal Source.dense.fn.main : fundef) =
      .Tfunction [] Cfrontend.Ctypes.type_int32s cc_default := rfl

theorem star_of_steps {s s' : state} {t : trace} (h : Steps xi Program.ge s t s') : LStar s t s' := by
  exact h.toStar

/-- The initial state of the linked program: a call of `main` in the initial memory. -/
theorem initial_main {m₀ : mem} (hm : Genv.init_mem denseProg = some m₀) :
    L.initial_state (.Callstate (.Internal Source.dense.fn.main) [] .Kstop m₀) := by
  obtain ⟨b, hb, hf⟩ := Option.bind_eq_some_iff.1 main_lookup
  refine .intro b _ m₀ hm ?_ ?_ type_main
  · rw [prog_main_eq, ← ge_eq]; exact hb
  · rw [← ge_eq]; exact hf

/-- A specification that `main` satisfies from the initial memory describes an
execution of the program from its initial state to `main`'s return. -/
theorem exec_of_main {S : FunSpec}
    (h : Satisfies xi Program.ge (.Internal Source.dense.fn.main) S)
    (hpre : ∀ m, Genv.init_mem denseProg = some m → S.pre [] m) :
    ∃ m₀ t v m', L.initial_state (.Callstate (.Internal Source.dense.fn.main) [] .Kstop m₀) ∧
      LStar (.Callstate (.Internal Source.dense.fn.main) [] .Kstop m₀) t (.Returnstate v .Kstop m') ∧
      S.post [] m₀ t v m' := by
  obtain ⟨m₀, hm⟩ := init_mem_some
  obtain ⟨t, v, m', hs, hq⟩ := h [] m₀ (hpre m₀ hm) .Kstop trivial
  exact ⟨m₀, t, v, m', initial_main hm, star_of_steps hs, hq⟩

/-! ## What the proof of `main` provides -/

/-- `main` from the program's initial memory, the input delivered in the
chunks `cs`: it returns 0, its trace passes the strict input check from
`⟨Cells.none, cs⟩`, calls the shim only as it accepts, and writes
`render (expected G)`. -/
def mainSpecB (ib ob : ident) {n k : Nat} (G : Colored n k) (cs : List (List Nat)) : FunSpec where
  pre args m := args = [] ∧ Genv.init_mem denseProg = some m
  post _ _ t v _ := v = .Vint (Lib.Integers.Int.repr .Z0) ∧ (∃ σ, inRunS ⟨Cells.none, cs⟩ t = some σ) ∧
    SysOK ib ob t ∧ writes t = render (expected G)

/-- The interface to the proof of `main`: for every graph `G` within the
bounds, every encoding `ins` of it, every input text `s` of `ins` and every
chunking `cs` of `s`, `main` meets `mainSpecB ib ob G cs`. -/
def MainOK (ib ob : ident) : Prop :=
  ∀ {n k : Nat} (G : Colored n k) (ins : List Int) (s : List Nat) (cs : List (List Nat)),
    Encodes G ins → 0 < n → n ≤ maxN → k ≤ maxN → InputText ins s → Chunks s cs →
      Satisfies xi Program.ge (.Internal Source.dense.fn.main) (mainSpecB ib ob G cs)

/-- `MainOK` gives the reference executions. -/
theorem refRuns_of_main {ib ob : ident} (hmain : MainOK ib ob) {n k : Nat} (G : Colored n k)
    (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int} (hins : Encodes G ins) :
    RefRuns L ib ob ins (Lib.Integers.Int.repr .Z0) (render (expected G)) := by
  intro s cs hs hc
  obtain ⟨m₀, t, v, m', hinit, hstar, hv, ⟨σ, hσ⟩, hok, hw⟩ :=
    exec_of_main (hmain G ins s cs hins hn hmax hk hs hc) fun _ hm => ⟨rfl, hm⟩
  subst hv
  exact ⟨_, _, t, hinit, hstar, .intro _ m', by rw [hσ]; rfl, hok, hw⟩

/-! ## The end-to-end theorems -/

/-- `densenauty_binary_correct`, from `MainOK`. -/
theorem densenauty_binary_correct_of {ib ob : ident} (hmain : MainOK ib ob) {n k : Nat}
    (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int}
    (hins : Encodes G ins) {tp : X86.Asm.program} (hc : Compiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) := by
  intro beh hbeh hcons
  obtain ⟨t, h1, h2, -⟩ := binary_of_execution G hc (refRuns_of_main hmain G hn hmax hk hins) beh hbeh hcons
  exact ⟨t, h1, h2⟩

/-- `densenauty_shim_calls_ok`, from `MainOK`: every behaviour of the binary
consistent with the input calls `nv_sysread` only as `nv_sysread(nv_inbuf,
NV_CAP)` and `nv_syswrite` only as `nv_syswrite(nv_outbuf, len)` with
`0 ≤ len ≤ NV_CAP`. -/
theorem densenauty_shim_calls_ok_of {ib ob : ident} (hmain : MainOK ib ob) {n k : Nat}
    (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int}
    (hins : Encodes G ins) {tp : X86.Asm.program} (hc : Compiled tp) :
    ∀ beh, program_behaves (X86.Asm.semantics Build.config xi tp) beh → Consistent ins beh →
      ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ SysOK ib ob t := by
  intro beh hbeh hcons
  obtain ⟨t, h1, -, h3⟩ := binary_of_execution G hc (refRuns_of_main hmain G hn hmax hk hins) beh hbeh hcons
  exact ⟨t, h1, h3⟩

/-- `densenauty_reference_exists`, from `MainOK` (non-vacuity): for every input
text `s` of `ins` and every chunking `cs` of it, the binary has a behaviour
that terminates with 0, whose trace passes `inRun` from `⟨Cells.none, cs⟩`
(so it is consistent with `ins`), and that writes `render (expected G)`. -/
theorem densenauty_reference_exists_of {ib ob : ident} (hmain : MainOK ib ob) {n k : Nat}
    (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN) {ins : List Int}
    (hins : Encodes G ins) {tp : X86.Asm.program} (hc : Compiled tp) :
    ∀ s cs, InputText ins s → Chunks s cs → ∃ t,
      program_behaves (X86.Asm.semantics Build.config xi tp) (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      (inRun ⟨Cells.none, cs⟩ t).isSome ∧
      Consistent ins (.Terminates t (Lib.Integers.Int.repr .Z0)) ∧
      writes t = render (expected G) := by
  intro s cs hs hc'
  obtain ⟨t, h1, h2, h3, -, h5⟩ :=
    reference_behaves (dense_forward tp hc) (refRuns_of_main hmain G hn hmax hk hins) s cs hs hc'
  exact ⟨t, h1, h2, h3, h5⟩

end NautyVerified.Statement
