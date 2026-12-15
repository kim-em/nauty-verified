import Track4.Dense.LayoutShadow
import Track4.Sp.Fn.T3Triv.Layout
import Track4.Sp.Fn.T3Triv.Stamp
import Track4.Sp.Fn.T3Triv.Head2
import Track4.Sp.Fn.T3Triv.Loop
import Track4.Sp.Fn.T3Triv.Tail
import Track4.Sp.Fn.T3Triv.Ret
import Track4.Sp.Fn.T3Triv.Sort3
import Track4.Sp.Fn.T3Triv.BSpl

/-!
# TPMC glue: the segments in the whole sparse program

`tpA k` = directive `k` of `tpProg` at its own sized layout (`placedExe 0x40de80 tpSized`), which
is its address in the whole program. `TPGlue` collects the whole-program facts the composition
needs (the shadow transfer of a `tpProg` run, `tpLayout`'s executable, and the four exits of
piece 084 stepped in the whole program: the two stamp `jg`s at 26 / 31 to gcc's overflow blocks
1180 / 1165, the two `jmp`s at 395 / 398 to `refine_sg`'s 683 / 686); `GlueW.lean` proves it.
`tp_run` moves a segment (any layout) to `sparseProg`; `tail_run` (781's state at 32 to 683 /
686 / `t3s_sortints`) and `ret_run` (276 to 683) compose the segments of both halves.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg
open Track4.Dense (placedExe)

/-- `tpProg`'s directive `k` in the whole program. -/
noncomputable abbrev tpA (k : Nat) : Int64 := (placedExe 0x40de80 tpSized).addrOf k

local notation "SP" => step1 sparseProg.toExecutable

/-- The whole-program facts of the composition. -/
structure TPGlue : Prop where
  shadow : ∀ {post : MachineState → Prop} {init : MachineState},
    Eventually (step1 (placedExe 0x40de80 tpSized)) post init → Eventually SP post init
  exe : (letI := tpLayout; tpProg.toExecutable) = placedExe 0x40de80 tpSized
  j26 : ∀ {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState},
    Eventually SP (fun m => m.pc = tpA 26 ∧ R m.data) init →
    (∀ s, R s → CondCode.g.interp s.status = true → Eventually SP post ⟨s, sA 1180⟩) →
    (∀ s, R s → CondCode.g.interp s.status = false → Eventually SP post ⟨s, tpA 27⟩) →
    Eventually SP post init
  j31 : ∀ {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState},
    Eventually SP (fun m => m.pc = tpA 31 ∧ R m.data) init →
    (∀ s, R s → CondCode.g.interp s.status = true → Eventually SP post ⟨s, sA 1165⟩) →
    (∀ s, R s → CondCode.g.interp s.status = false → Eventually SP post ⟨s, tpA 32⟩) →
    Eventually SP post init
  j213 : ∀ {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState},
    Eventually SP (fun m => m.pc = tpA 395 ∧ R m.data) init →
    (∀ s, R s → Eventually SP post ⟨s, sA 683⟩) → Eventually SP post init
  j216 : ∀ {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState},
    Eventually SP (fun m => m.pc = tpA 398 ∧ R m.data) init →
    (∀ s, R s → Eventually SP post ⟨s, sA 686⟩) → Eventually SP post init

theorem tg_bind {e : Executable} {P Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 e) P s) (k : ∀ m, P m → Eventually (step1 e) Q m) :
    Eventually (step1 e) Q s :=
  eventually_trans _ _ _ _ h k

theorem tg_post {e : Executable} {P Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 e) P s) (k : ∀ m, P m → Q m) : Eventually (step1 e) Q s :=
  eventually_trans _ _ _ _ h fun m hm => .done _ (k m hm)

/-- **A segment in the whole program**: instantiate the layout with `tpLayout`, then shadow. -/
theorem tp_run (G : TPGlue) (F : (Nat → Int64) → MachineState → Prop) (i : Nat) (s : MachineData)
    (h : ∀ [WellFormedLayout tpProg], Eventually (step1 tpProg.toExecutable)
      (F fun j => tpProg.toExecutable.addrOf j) ⟨s, tpProg.toExecutable.addrOf i⟩) :
    Eventually SP (F tpA) ⟨s, tpA i⟩ := by
  have h1 := @h tpLayout
  rw [G.exe] at h1
  exact G.shadow h1

/-- The post of the pass's tail: `PassEnd` at 683, `BotIn` at 686, or the call of `sortints`. -/
abbrev TailPost (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (m : MachineState) : Prop :=
  (m.pc = sA 683 ∧ ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) ∨
  (m.pc = sA 686 ∧ ∃ V', BotIn t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) ∨
  (m.pc = tpA 276 + -2247 ∧ 1 < (tT P st split).size ∧ ∃ V', TK3 t P st split V' (tpA 276) m.data)

section
variable (G : TPGlue) {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat}
  (W : Nat → Int) (hPF : PF t P st split)
include G hPF

/-- The cell loop (280) and its exit `jmp` (395) to 683. -/
theorem cells_run {V : BV} {s : MachineData} (hS : TSP t P st split V (sortCells (tT P st split)) s) :
    Eventually SP (fun m => m.pc = sA 683 ∧
      ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data)
      ⟨s, tpA 280⟩ :=
  G.j213 (R := fun d => ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' d)
    (tp_run G (fun A m => m.pc = A 395 ∧
        ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) 280 s
      fun {_} => seg_cells t P st split V W s hPF hS)
    fun _ h => .done _ ⟨rfl, h⟩

/-- Back from `sortints` (276): the return, the cell loop, the exit to 683. -/
theorem ret_run {V : BV} {s : MachineData} (hR : TR3 t P st split V s) :
    Eventually SP (fun m => m.pc = sA 683 ∧
      ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data)
      ⟨s, tpA 276⟩ := by
  refine tg_bind (tp_run G (fun A m => m.pc = A 280 ∧
      ∃ V', TSP t P st split V' (sortCells (tT P st split)) m.data) 276 s
    fun {_} => seg_sort_ret t P st split V s hR) ?_
  rintro ⟨d, pc⟩ ⟨hpc, V', hS⟩
  obtain rfl : pc = _ := hpc
  exact cells_run G W hPF hS

/-- After the scan (263): no touched cell, one, or the call. -/
theorem scan_tail_run {V : BV} {s : MachineData} (hS : TS3 t P st split V (tdi P st split) s) :
    Eventually SP (TailPost t P st split W) ⟨s, tpA 263⟩ := by
  refine tg_bind (tp_run G (fun A m =>
      (m.pc = A 395 ∧ (tT P st split).size = 0 ∧
        ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) ∨
      (m.pc = A 280 ∧ (tT P st split).size = 1 ∧
        ∃ V', TSP t P st split V' (sortCells (tT P st split)) m.data) ∨
      (m.pc = A 276 + -2247 ∧ 1 < (tT P st split).size ∧
        ∃ V', TK3 t P st split V' (A 276) m.data)) 263 s
    fun {_} => seg_scan_tail t P st split V W s hPF hS) ?_
  rintro ⟨d, pc⟩ (⟨hpc, -, V', hE⟩ | ⟨hpc, -, V', hT⟩ | ⟨hpc, h1, V', hK⟩)
  · obtain rfl : pc = _ := hpc
    exact G.j213 (R := fun d => ∃ V', PassEnd t P (splitSingleton P.g P.level split
      (withScrX st W)) V' d) (.done _ ⟨rfl, V', hE⟩) fun _ h => .done _ (Or.inl ⟨rfl, h⟩)
  · obtain rfl : pc = _ := hpc
    exact tg_post (cells_run G W hPF hT) fun _ h => Or.inl h
  · obtain rfl : pc = _ := hpc
    exact .done _ (Or.inr (Or.inr ⟨rfl, h1, V', hK⟩))

/-- **The pass's tail** from gcc's 781 state at 32: the scan's set-up, the loop, the tail. -/
theorem tail_run {V : BV} {s : MachineData} (hT : T781 t P st split V s)
    (hs40 : BitVec.ofInt 64 (V.fr .s40) = P.p2) :
    Eventually SP (TailPost t P st split W) ⟨s, tpA 32⟩ := by
  refine tg_bind (tp_run G (fun A m =>
      (m.pc = A 398 ∧ tdi P st split = 0 ∧
        ∃ V', BotIn t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) ∨
      (m.pc = A 62 ∧ ∃ V', TSA t P st split V' 0 m.data) ∨
      (m.pc = A 70 ∧ ∃ V', TSB t P st split V' 0 m.data)) 32 s
    fun {_} => seg_scan_head t P st split V W s hPF hT hs40) ?_
  rintro ⟨d, pc⟩ (⟨hpc, -, V', hB⟩ | ⟨hpc, V', hA⟩ | ⟨hpc, V', hB⟩)
  · obtain rfl : pc = _ := hpc
    exact G.j216 (R := fun d => ∃ V', BotIn t P (splitSingleton P.g P.level split
      (withScrX st W)) V' d) (.done _ ⟨rfl, V', hB⟩) fun _ h => .done _ (Or.inr (Or.inl ⟨rfl, h⟩))
  · obtain rfl : pc = _ := hpc
    refine tg_bind (tp_run G (fun A m => m.pc = A 263 ∧
        ∃ V', TS3 t P st split V' (tdi P st split) m.data) 62 d
      fun {_} => seg_scan_loop t P st split V' 0 d 62 hPF (Or.inl ⟨rfl, hA⟩)) ?_
    rintro ⟨d', pc'⟩ ⟨hpc', V'', hS⟩
    obtain rfl : pc' = _ := hpc'
    exact scan_tail_run G W hPF hS
  · obtain rfl : pc = _ := hpc
    refine tg_bind (tp_run G (fun A m => m.pc = A 263 ∧
        ∃ V', TS3 t P st split V' (tdi P st split) m.data) 70 d
      fun {_} => seg_scan_loop t P st split V' 0 d 70 hPF (Or.inr ⟨rfl, hB⟩)) ?_
    rintro ⟨d', pc'⟩ ⟨hpc', V'', hS⟩
    obtain rfl : pc' = _ := hpc'
    exact scan_tail_run G W hPF hS

end

end Track4.Sp.Fn.T3Triv
