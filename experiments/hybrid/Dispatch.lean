import LinkedDataImage

namespace NautyVerified.Hybrid.NativeGlobals

open CompCert4Lean Common.AST Common.Globalenvs Common.Values Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Integers Common.Memdata NautyVerified.Word

set_option maxRecDepth 100000

private def dispatchId := Source.dense.id.dispatch_graph
private abbrev ge := Genv.globalenv externalTarget
private def members : List ident := [Source.dense.id.isautom, Source.dense.id.testcanlab,
  Source.dense.id.updatecan, Source.dense.id.refine, Source.dense.id.refine1,
  Source.dense.id.cheapautom, Source.dense.id.targetcell, Source.dense.id.naugraph_freedyn,
  Source.dense.id.naugraph_check]

private def entries : List init_data :=
  members.map (fun id => .Init_addrof id Ptrofs.zero) ++
    [.Init_int64 Int64.zero, .Init_int64 Int64.zero]

set_option maxRecDepth 100000 in
kernel_rfl descriptor : (globalVar dispatchId).map (fun v => (v.gvar_volatile, v.gvar_init)) =
  some (false, entries)

private theorem ptr_at {m b} (ids : List ident) (tail : List init_data) (p : Z)
    (h : Genv.load_store_init_data ge m b p
      (ids.map (fun id => init_data.Init_addrof id Ptrofs.zero) ++ tail)) (i : Nat)
    (within : i < ids.length) :
    ∃ dest, Genv.find_symbol ge ids[i] = some dest ∧
      Common.Memory.Mem.load Mptr m b (zOfInt (intOfZ p + 8 * (i : _root_.Int))) =
        some (.Vptr dest Ptrofs.zero) := by
  induction ids generalizing i p with
  | nil => simp at within
  | cons head rest ih =>
    change (_ ∧ Genv.load_store_init_data ge m b _ _) at h
    cases i with
    | zero => simpa [zOfInt_intOfZ] using h.1
    | succ i =>
      have inRest : i < rest.length := by simpa using within
      obtain ⟨dest, sym, load⟩ := ih _ h.2 i inRest
      refine ⟨dest, sym, ?_⟩
      have off : intOfZ (ZArith.BinInt.Z.add p (size_chunk Mptr)) =
          intOfZ p + 8 := by rw [intOfZ_add]; rfl
      simpa [off, Int.mul_add, Int.add_assoc, Int.add_comm, Int.add_left_comm] using load

private abbrev tableBase := (address dispatchId).getD 0
private abbrev entryAddr (i : Fin members.length) := (address members[i]).getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_layout : ∀ i : Fin members.length,
    address dispatchId = some tableBase ∧ address members[i] = some (entryAddr i) ∧
    dataStart ≤ tableBase + 8*i.val ∧ tableBase + 8*i.val + 8 ≤ dataStart + linkedData.size ∧
    Int.ofBytes ((linkedData.extract (tableBase+8*i.val-dataStart)
      (tableBase+8*i.val-dataStart+8)).toList) = (entryAddr i : _root_.Int) := by decide +kernel

/-- Reading any of the nine function pointers used for dense dispatch gives
    the same target symbol in the CompCert and linked initial memories. -/
theorem linked_dispatch {m : Common.Memory.mem} (init : Genv.init_mem externalTarget = some m)
    (prior : DataMem) {b : block} (symbol : Genv.find_symbol ge dispatchId = some b)
    (i : Fin members.length) :
    ∃ target base entry, address dispatchId = some base ∧ address members[i] = some entry ∧
      Genv.find_symbol ge members[i] = some target ∧
      Common.Memory.Mem.load Mptr m b (zOfInt (8 * (i.val : _root_.Int))) =
        some (.Vptr target Ptrofs.zero) ∧
      _root_.Mem.loadInt (_root_.Mem.storeBytes prior (BitVec.ofNat 64 dataStart) linkedData.toList)
        (BitVec.ofNat 64 (base + 8*i.val)) 8 = some (entry : _root_.Int) := by
  have desc := descriptor
  cases h : globalVar dispatchId with
  | none => rw [h] at desc; contradiction
  | some gv =>
    obtain ⟨nv, inits⟩ : gv.gvar_volatile = false ∧ gv.gvar_init = entries := by simpa [h] using desc
    have actual := initial_loads init symbol h nv
    rw [inits] at actual
    obtain ⟨target, sym, read⟩ := ptr_at members _ .Z0 actual i i.isLt
    obtain ⟨table, dest, lo, hi, decoded⟩ := table_layout i
    refine ⟨target, tableBase, entryAddr i, table, dest, sym, ?_, ?_⟩
    · simpa using read
    · unfold _root_.Mem.loadInt
      rw [load_data prior linkedData dataStart _ 8 (by decide +kernel) lo hi]
      exact congrArg some decoded

end NautyVerified.Hybrid.NativeGlobals
