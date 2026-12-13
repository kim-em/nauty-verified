import NautyVerified.Proofs.IO.BlockOut
import NautyVerified.Proofs.IO.Token

/-!
# `main`'s trace: input, search, output

`main`'s trace is the input `nv_read`s (`SysIn`), then the search (volatile
`int` loads of 0, of `nauty_kill_request`, and the generators' output events),
then the final output (`OutOnly`). `main_trace_ok`: such a trace passes the
strict input check from where the input left it, calls the shim only as it
accepts, and writes the search's bytes followed by the final output's.

`consumesL_append`: the `nv_read`s of `xs ++ ys` are those of `xs`, then those
of `ys`.
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.AST CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Word
open NautyVerified.Statement (InState Cells)

theorem consumesL_append : ∀ (xs ys : List Int) (r r'' : List Nat),
    ConsumesL (xs ++ ys) r r'' ↔ ∃ r', ConsumesL xs r r' ∧ ConsumesL ys r' r''
  | [], ys, r, r'' => ⟨fun h => ⟨r, rfl, h⟩, fun ⟨_, h1, h2⟩ => by
      simp only [ConsumesL] at h1; subst h1; exact h2⟩
  | x :: xs, ys, r, r'' => by
    show (∃ a, Consumes x r a ∧ ConsumesL (xs ++ ys) a r'') ↔
      ∃ r', (∃ a, Consumes x r a ∧ ConsumesL xs a r') ∧ ConsumesL ys r' r''
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨r', h1, h2⟩ := (consumesL_append xs ys a r'').1 h
      exact ⟨r', ⟨a, ha, h1⟩, h2⟩
    · rintro ⟨r', ⟨a, ha, h1⟩, h2⟩
      exact ⟨a, ha, (consumesL_append xs ys a r'').2 ⟨r', h1, h2⟩⟩

theorem consumesL_singleton {x : Int} {r r' : List Nat} :
    ConsumesL [x] r r' ↔ Consumes x r r' :=
  ⟨fun ⟨a, ha, h⟩ => by simp only [ConsumesL] at h; subst h; exact ha,
    fun h => ⟨r', h, rfl⟩⟩

/-- Input events keep the output and what is pending. -/
theorem SysIn.emits {ib ob : ident} {t : trace} (h : SysIn ib t) (hne : ib ≠ ob) (P : List Nat) :
    Emits ob t P [] P :=
  emits_neutral (fun e he => by
    rcases h.2 e he with ⟨c, i, o, v, rfl⟩ | ⟨args, r, rfl⟩
    · exact .inl ⟨_, _, _, _, rfl⟩
    · have ha := (h.1 _ he _ _ _ rfl).1 rfl
      subst ha
      exact .inr ⟨_, _, _, _, rfl, hne⟩) P

/-- Input events call the shim only as it accepts, whatever the output buffer. -/
theorem SysIn.sysOK {ib : ident} {t : trace} (h : SysIn ib t) (ob : ident) : SysOK ib ob t := by
  intro e he name args res hev
  refine ⟨(h.1 e he name args res hev).1, fun hn => ?_⟩
  rcases h.2 e he with ⟨c, i, o, v, rfl⟩ | ⟨a, r, rfl⟩
  · cases hev
  · simp only [event.Event_syscall.injEq] at hev
    exact absurd (hev.1 ▸ hn) nameSyswrite_ne_sysread.symm

/-- An event of the search: a volatile `int` load of 0 or an output event. -/
def SearchEv (ob : ident) (e : event) : Prop :=
  (∃ id ofs, e = .Event_vload .Mint32 id ofs (.EVint Int.zero)) ∨ OutOnly ob [e]

/-- A search trace passes `inRunS` and calls the shim as it accepts. -/
theorem searchEv_ok {ob : ident} : ∀ {t : List event}, (∀ e ∈ t, SearchEv ob e) →
    ∀ (ib : ident) (σ : InState), (∃ σ', inRunS σ (show trace from t) = some σ') ∧
      SysOK ib ob (show trace from t)
  | [], _, ib, σ => ⟨⟨σ, rfl⟩, SysOK.nil ib ob⟩
  | e :: t, h, ib, σ => by
    have he := h e (List.mem_cons_self ..)
    have ht := searchEv_ok (t := t) (fun e' h' => h e' (List.mem_cons_of_mem _ h'))
    have hsplit : (show trace from e :: t) = (show trace from [e]) ++ (show trace from t) := rfl
    have hsys1 : SysOK ib ob (show trace from [e]) := by
      rcases he with ⟨id, ofs, rfl⟩ | ho
      · intro e' he' name args res hev
        rw [List.mem_singleton] at he'; subst he'; cases hev
      · exact ho.sysOK ib
    obtain ⟨σ1, h1⟩ : ∃ σ1, inRunS σ (show trace from [e]) = some σ1 := by
      rcases he with ⟨id, ofs, rfl⟩ | ho
      · exact ⟨σ, rfl⟩
      · obtain ⟨σ1, h1, -⟩ := ho.inRunS σ
        exact ⟨σ1, h1⟩
    obtain ⟨⟨σ2, h2⟩, hs2⟩ := ht ib σ1
    rw [hsplit]
    exact ⟨⟨σ2, inRunS_append_of h1 h2⟩, hsys1.append hs2⟩

/-- `main`'s trace: input from `σ`, then a search writing `g`, then output
writing `o`. -/
theorem main_trace_ok {ib ob : ident} (hne : ib ≠ ob) {σ σ1 : InState} {tin ts tout : trace}
    {g o : List Nat} (hin : inRunS σ tin = some σ1) (hino : SysIn ib tin)
    (hs : ∀ e ∈ (show List event from ts), SearchEv ob e) (hse : Emits ob ts [] g [])
    (hout : Appends ob tout [] o []) :
    (∃ σ', inRunS σ (tin ++ ts ++ tout) = some σ') ∧ SysOK ib ob (tin ++ ts ++ tout) ∧
      Statement.writes (tin ++ ts ++ tout) = g ++ o := by
  obtain ⟨⟨σ2, h2⟩, hs2⟩ := searchEv_ok hs ib σ1
  obtain ⟨σ3, h3, -⟩ := hout.1.inRunS σ2
  refine ⟨⟨σ3, inRunS_append_of (inRunS_append_of hin h2) h3⟩,
    ((hino.sysOK ob).append hs2).append (hout.1.sysOK ib), ?_⟩
  have hall : Emits ob (tin ++ ts ++ tout) [] ([] ++ g ++ o) [] :=
    ((hino.emits hne []).append hse).append hout.2
  rw [hall.writes]; rfl

end NautyVerified.Proofs.IO
