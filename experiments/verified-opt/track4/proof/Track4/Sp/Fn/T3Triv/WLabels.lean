import Track4.Sp.Fn.T3NtCount.Labels
import Track4.Sp.Fn.RefineSg.Addr
import Track4.Dense.LayoutShadow2

/-!
# TPMC: pieces 082-084 and the labels around them in the whole sparse program

* `sparse_window_tp`, `tp_window_shadow`: the sparse program is `DX ++ (tpPieces ++ tpAfter)`
  placed at `0x401000`, with `tpPieces = chunk082 ++ chunk083 ++ chunk084` at `0x40de80`; a run
  of a shadow of `tpPieces` placed at `0x40de80` is a run of `sparseProg`
  (`eventually_window_shadow`).
* `sparse_label_L40de80` / `_L40de83` / `_L40deda` (the TPMC entries, pieces 082 / 083 / 084),
  `_L40bc72` / `_L40bc33` (gcc's `memset` blocks, piece 060's 1176 / 1161; `refineSgProg`'s 1180 / 1165), `_L40b4fa` /
  `_L40b505` (`refine_sg`'s `PassEnd` 682 / `BotIn` 685 (piece 060)).
* The four exits of piece 084 (its indices 4, 9, 373, 376 = `tpProg`'s 26, 31, 395, 398):
  `tp_jg26`, `tp_jg31` (`jcc` steps), `tp_jmp213`, `tp_jmp216` (`jmp` steps), at their
  whole-program addresses.
* `sA_1180` etc.: those targets as `refineSgProg` addresses.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Track4.Dense
open Track4.Sparse
open Track4.Sp.Fn.T3NtCount (chunk060_placed')
open Track4.Sp.Fn.RefineSg (sgA sgA_eq)

set_option maxRecDepth 100000

/-! ## The window of pieces 082-084 -/

/-- Pieces 082, 083, 084 (`t3s_tp963`, `t3s_tp887`, `t3s_tp950`): what `tpProg` shadows. -/
noncomputable abbrev tpPieces : List (Directive × Nat) :=
  chunk082_expected ++ (chunk083_expected ++ chunk084_expected)

/-- The pieces after the window: 085 (`t3s_pad6`), 086 (`t3s_ntc4`), 087 (`t3s_pad7`), 088
(`t3s_nv_read_e`), 089 (`t3s_pad8`), 090 (`t3s_isautom`), 091 (`t3s_pad9`), 092 (`t3s_cheapautom2`),
093 (`t3s_pad10`), 094 (`t3s_distvals`), 095 (`t3s_pad11`), 096 (`t3s_cs`), 097 (`t3s_free`). -/
noncomputable abbrev tpAfter : List (Directive × Nat) :=
  chunk085_expected ++ (chunk086_expected ++ (chunk087_expected ++ (chunk088_expected ++
    (chunk089_expected ++ (chunk090_expected ++ (chunk091_expected ++ (chunk092_expected ++
    (chunk093_expected ++ (chunk094_expected ++ (chunk095_expected ++ (chunk096_expected ++
    chunk097_expected)))))))))))

theorem sparseDss_split :
    sparseDss = sparseDss.take 82 ++
      [chunk082_expected, chunk083_expected, chunk084_expected, chunk085_expected,
        chunk086_expected, chunk087_expected, chunk088_expected, chunk089_expected,
        chunk090_expected, chunk091_expected, chunk092_expected, chunk093_expected,
        chunk094_expected, chunk095_expected, chunk096_expected, chunk097_expected] :=
  (List.take_append_drop 82 sparseDss).symm.trans (congrArg _ rfl)

theorem sparseDecoded_split :
    sparseDecoded = (sparseDss.take 82).flatten ++ (tpPieces ++ tpAfter) := by
  rw [sparseDecoded_eq, catAll_eq_flatten, congrArg List.flatten sparseDss_split]
  simp only [tpPieces, tpAfter, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

/-- The sparse program is the window `tpPieces` between the pieces before and pieces 085-097 (`tpAfter`). -/
theorem sparse_window_tp :
    sparseProg.toExecutable = placedExe (Int64.ofNat 0x401000)
      ((sparseDss.take 82).flatten ++ (tpPieces ++ tpAfter)) := by
  rw [← sparseImage_exe, ← sparseDecoded_split]
  rfl

theorem tp_window_start :
    Int64.ofNat 0x401000 + Int64.ofNat (((sparseDss.take 82).flatten.map Prod.snd).sum) =
      0x40de80 := by
  rw [List.map_flatten, ← catAll_eq_flatten, sum_catAll, List.map_take, ← sparseSizeLists_eq,
    chunk082_presize]
  decide

/-- **Shadow transfer to pieces 082-084**: a run of a shadow `qd` of `tpPieces`, placed at
`0x40de80`, is a run of the whole sparse program. -/
theorem tp_window_shadow (qd : List (Directive × Nat)) (hqok : qd.all SizeOk = true)
    (hqsz : (qd.map Prod.snd).sum < 2 ^ 64)
    (hqnd : (Kraken.Program.labels (qd.map Prod.fst)).Nodup)
    (hw : shadowWalk qd tpPieces = true) (hl : labelsAgree qd tpPieces = true)
    {post : MachineState → Prop} {init : MachineState}
    (hev : Eventually (step1 (placedExe 0x40de80 qd)) post init) :
    Eventually (step1 sparseProg.toExecutable) post init :=
  eventually_window_shadow sparse_window_tp qd hqok hqsz hqnd hw hl
    (by rw [tp_window_start]; exact hev)

/-! ## Pieces 082-084 placed by the whole layout -/

theorem chunk082_placed' :
    (@Kraken.Program.toExecutable _ _ sparseProgs[82]
      (chunkWF sparseProgs sparseLayoutCat 82 (by decide)).toLayout) =
      placedExe 0x40de80 chunk082_expected :=
  (sparse_chunk_exe 82 (by decide) _ chunk082_start).trans
    (placed_eq_sized 0x40de80 chunk082_expected chunk082_sizeOk).symm

theorem chunk083_placed' :
    (@Kraken.Program.toExecutable _ _ sparseProgs[83]
      (chunkWF sparseProgs sparseLayoutCat 83 (by decide)).toLayout) =
      placedExe 0x40de83 chunk083_expected :=
  (sparse_chunk_exe 83 (by decide) _ chunk083_start).trans
    (placed_eq_sized 0x40de83 chunk083_expected chunk083_sizeOk).symm

theorem chunk084_placed' :
    (@Kraken.Program.toExecutable _ _ sparseProgs[84]
      (chunkWF sparseProgs sparseLayoutCat 84 (by decide)).toLayout) =
      placedExe 0x40deda chunk084_expected :=
  (sparse_chunk_exe 84 (by decide) _ chunk084_start).trans
    (placed_eq_sized 0x40deda chunk084_expected chunk084_sizeOk).symm

/-! ## Labels -/

theorem sparse_label_L40de80 :
    (Kraken.Executable.labels sparseProg.toExecutable).label? "L40de80" = some 0x40de80 := by
  have h := chunk_label_addrOf sparseProgs sparseLayoutCat 82 (by decide) (lbl := "L40de80")
    (m := 0) (by decide +kernel)
  rw [chunk082_placed'] at h
  exact h.trans (by decide +kernel)

theorem sparse_label_L40de83 :
    (Kraken.Executable.labels sparseProg.toExecutable).label? "L40de83" = some 0x40de83 := by
  have h := chunk_label_addrOf sparseProgs sparseLayoutCat 83 (by decide) (lbl := "L40de83")
    (m := 0) (by decide +kernel)
  rw [chunk083_placed'] at h
  exact h.trans (by decide +kernel)

theorem sparse_label_L40deda :
    (Kraken.Executable.labels sparseProg.toExecutable).label? "L40deda" = some 0x40deda := by
  have h := chunk_label_addrOf sparseProgs sparseLayoutCat 84 (by decide) (lbl := "L40deda")
    (m := 0) (by decide +kernel)
  rw [chunk084_placed'] at h
  exact h.trans (by decide +kernel)

/-- gcc's first `memset` block (piece 060's 1176, `refineSgProg`'s 1180). -/
theorem sparse_label_L40bc72 :
    (Kraken.Executable.labels sparseProg.toExecutable).label? "L40bc72" = some 0x40bc72 := by
  have h := chunk_label_addrOf sparseProgs sparseLayoutCat 60 (by decide) (lbl := "L40bc72")
    (m := 1176) (by decide +kernel)
  rw [chunk060_placed'] at h
  exact h.trans (by decide +kernel)

/-- gcc's second `memset` block (piece 060's 1161, `refineSgProg`'s 1165). -/
theorem sparse_label_L40bc33 :
    (Kraken.Executable.labels sparseProg.toExecutable).label? "L40bc33" = some 0x40bc33 := by
  have h := chunk_label_addrOf sparseProgs sparseLayoutCat 60 (by decide) (lbl := "L40bc33")
    (m := 1161) (by decide +kernel)
  rw [chunk060_placed'] at h
  exact h.trans (by decide +kernel)

/-- `refine_sg`'s `PassEnd` (piece 060's 682). -/
theorem sparse_label_L40b4fa :
    (Kraken.Executable.labels sparseProg.toExecutable).label? "L40b4fa" = some 0x40b4fa := by
  have h := chunk_label_addrOf sparseProgs sparseLayoutCat 60 (by decide) (lbl := "L40b4fa")
    (m := 682) (by decide +kernel)
  rw [chunk060_placed'] at h
  exact h.trans (by decide +kernel)

/-- `refine_sg`'s `BotIn` (piece 060's 685). -/
theorem sparse_label_L40b505 :
    (Kraken.Executable.labels sparseProg.toExecutable).label? "L40b505" = some 0x40b505 := by
  have h := chunk_label_addrOf sparseProgs sparseLayoutCat 60 (by decide) (lbl := "L40b505")
    (m := 685) (by decide +kernel)
  rw [chunk060_placed'] at h
  exact h.trans (by decide +kernel)

/-! ## The targets as `refineSgProg` addresses -/

theorem sA_1180 : sgA 1180 = 0x40bc72 := by simp only [sgA_eq]; decide
theorem sA_1165 : sgA 1165 = 0x40bc33 := by simp only [sgA_eq]; decide
theorem sA_683 : sgA 683 = 0x40b4fa := by simp only [sgA_eq]; decide
theorem sA_686 : sgA 686 = 0x40b505 := by simp only [sgA_eq]; decide

/-! ## The four exits of piece 084 (`tpProg`'s 26, 31, 395, 398 = piece 084's 4, 9, 373, 376) -/

theorem chunk084_d4 : (sparseProgs[84]'(by decide))[4]? =
    some (.instr (.regular .W64 .W64 (.jcc .g "L40bc72"))) := by decide +kernel
theorem chunk084_d9 : (sparseProgs[84]'(by decide))[9]? =
    some (.instr (.regular .W64 .W64 (.jcc .g "L40bc33"))) := by decide +kernel
theorem chunk084_d373 : (sparseProgs[84]'(by decide))[373]? =
    some (.instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label "L40b4fa") .after_current_instruction))))) := by decide +kernel
theorem chunk084_d376 : (sparseProgs[84]'(by decide))[376]? =
    some (.instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label "L40b505") .after_current_instruction))))) := by decide +kernel

private theorem a84 (k : Nat) :
    (@Kraken.Program.toExecutable _ _ sparseProgs[84]
      (chunkWF sparseProgs sparseLayoutCat 84 (by decide)).toLayout).addrOf k =
      (placedExe 0x40deda chunk084_expected).addrOf k := by
  rw [chunk084_placed']

/-- The first stamp overflow `jg` (`tpProg`'s 26, `0x40dee9`) to gcc's block `0x40bc72`. -/
theorem tp_jg26 {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (hseg : Eventually (step1 sparseProg.toExecutable)
      (fun s => s.pc = 0x40dee9 ∧ R s.data) init)
    (htaken : ∀ s, R s → CondCode.g.interp s.status = true →
      Eventually (step1 sparseProg.toExecutable) post ⟨s, 0x40bc72⟩)
    (hnot : ∀ s, R s → CondCode.g.interp s.status = false →
      Eventually (step1 sparseProg.toExecutable) post ⟨s, 0x40deef⟩) :
    Eventually (step1 sparseProg.toExecutable) post init := by
  have h4 : (placedExe 0x40deda chunk084_expected).addrOf 4 = 0x40dee9 := by decide +kernel
  have h5 : (placedExe 0x40deda chunk084_expected).addrOf 5 = 0x40deef := by decide +kernel
  refine chunk_jcc_detour sparseProgs sparseLayoutCat 84 (by decide) (k := 4) chunk084_d4
    sparse_label_L40bc72 (R := R) ?_ htaken ?_
  · rw [a84, h4]; exact hseg
  · rw [a84, h5]; exact hnot

/-- The second stamp overflow `jg` (`tpProg`'s 31, `0x40df08`) to gcc's block `0x40bc33`. -/
theorem tp_jg31 {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (hseg : Eventually (step1 sparseProg.toExecutable)
      (fun s => s.pc = 0x40df08 ∧ R s.data) init)
    (htaken : ∀ s, R s → CondCode.g.interp s.status = true →
      Eventually (step1 sparseProg.toExecutable) post ⟨s, 0x40bc33⟩)
    (hnot : ∀ s, R s → CondCode.g.interp s.status = false →
      Eventually (step1 sparseProg.toExecutable) post ⟨s, 0x40df0e⟩) :
    Eventually (step1 sparseProg.toExecutable) post init := by
  have h9 : (placedExe 0x40deda chunk084_expected).addrOf 9 = 0x40df08 := by decide +kernel
  have h10 : (placedExe 0x40deda chunk084_expected).addrOf 10 = 0x40df0e := by decide +kernel
  refine chunk_jcc_detour sparseProgs sparseLayoutCat 84 (by decide) (k := 9) chunk084_d9
    sparse_label_L40bc33 (R := R) ?_ htaken ?_
  · rw [a84, h9]; exact hseg
  · rw [a84, h10]; exact hnot

/-- The `PassEnd` exit `jmp` (`tpProg`'s 395, `0x40e437`) to `0x40b4fa`. -/
theorem tp_jmp213 {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (hrun : Eventually (step1 sparseProg.toExecutable)
      (fun s => s.pc = 0x40e437 ∧ R s.data) init)
    (hk : ∀ s, R s → Eventually (step1 sparseProg.toExecutable) post ⟨s, 0x40b4fa⟩) :
    Eventually (step1 sparseProg.toExecutable) post init := by
  have h : (placedExe 0x40deda chunk084_expected).addrOf 373 = 0x40e437 := by decide +kernel
  refine chunk_jmp_back sparseProgs sparseLayoutCat 84 (by decide) (k := 373) chunk084_d373
    sparse_label_L40b4fa (R := R) ?_ hk
  rw [a84, h]; exact hrun

/-- The `BotIn` exit `jmp` (`tpProg`'s 398, `0x40e441`) to `0x40b505`. -/
theorem tp_jmp216 {R : MachineData → Prop} {post : MachineState → Prop} {init : MachineState}
    (hrun : Eventually (step1 sparseProg.toExecutable)
      (fun s => s.pc = 0x40e441 ∧ R s.data) init)
    (hk : ∀ s, R s → Eventually (step1 sparseProg.toExecutable) post ⟨s, 0x40b505⟩) :
    Eventually (step1 sparseProg.toExecutable) post init := by
  have h : (placedExe 0x40deda chunk084_expected).addrOf 376 = 0x40e441 := by decide +kernel
  refine chunk_jmp_back sparseProgs sparseLayoutCat 84 (by decide) (k := 376) chunk084_d376
    sparse_label_L40b505 (R := R) ?_ hk
  rw [a84, h]; exact hrun

end Track4.Sp.Fn.T3Triv
