import Track4.Fn.IOInit
import Track4.Lib.RomInv
import Track4.Lib.Memset
import Track4.Fn.Harness.Densenauty

/-!
# `main`'s `bit[]` table (`0x40d080`)

The harness's copy of nauty.h's `bit[]` (the `ADDONEEDGE` loads at `0x40117c` and `0x401197`),
in the dense image's read-only memory.

* `mainBitA`, `mainBit_bytes`, `dense_mainBit`: `RomCells 8 mainBitA bitU 64 denseImage.romMem`.
* `dense_mainBit_inRom`: so `RomInv denseImage.romMem mainBitA 512` is kept by every execution.
* `mainBit_addr`: the address `kstep` computes for `0x40d080(,%rdx,8)`.
* `carry_ri`: compose a process-level segment with its continuation, carrying `RomInv`.
* `lift_tt_ri`: `DN.lift_tt`, also carrying `RomInv … mainBitA 512`.
-/

namespace Track4.Fn.Harness.MainBit

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
open Track4 Track4.Dense Track4.IO Track4.Fn

/-- The harness's `bit[]` table, in `.rodata`. -/
abbrev mainBitA : BitVec 64 := 0x40d080#64

theorem mainBit_bytes : ∀ i < 64,
    Int.ofBytes ((densePiece_d000.drop (0x080 + 8 * i)).take 8) = bitU i := by
  decide +kernel

private theorem loadBytes_of_get_m {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ i (hi : i < bs.length), m.get? (a + BitVec.ofNat 64 i) = some bs[i]) :
    m.loadBytes a bs.length = some bs := by
  rw [Mem.loadBytes]
  rw [show (List.range bs.length).map (fun i => m.get? (a + BitVec.ofNat 64 i)) = bs.map some by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]; exact h i h1]
  simpa using List.mapM_pure (m := Option) (f := id) (l := bs)

/-- The harness's `bit[]` is in the dense image's read-only memory. -/
theorem dense_mainBit : RomCells 8 mainBitA bitU 64 denseImage.romMem := by
  intro i hi
  have hl := densePiece_d000_length
  have hL : ((densePiece_d000.drop (0x080 + 8 * i)).take 8).length = 8 := by
    simp [hl]; omega
  have key := loadBytes_of_get_m (m := ((∅ : Mem 64).storeBytes (BitVec.ofNat 64 0x400000)
      densePiece_0000).storeBytes (BitVec.ofNat 64 0x40d000)
      (densePiece_d000 ++ (densePiece_e000 ++ densePiece_f000)))
    (a := cellAddr 8 mainBitA i) (bs := (densePiece_d000.drop (0x080 + 8 * i)).take 8) (by
      intro j hj
      have hj' : j < 8 := by omega
      have ha : cellAddr 8 mainBitA i + BitVec.ofNat 64 j =
          BitVec.ofNat 64 0x40d000 + BitVec.ofNat 64 (0x080 + 8 * i + j) := by
        rw [cellAddr, BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega
      rw [ha, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union, ← Std.ExtHashMap.get?_eq_getElem?,
        get?_At_idx _ _ _ (by omega) (by simp [hl, densePiece_e000_length, densePiece_f000_length])]
      rw [List.getElem?_append_left (by omega)]
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem?_eq_getElem (by omega : 0x080 + 8 * i + j < densePiece_d000.length)]
      rfl)
  rw [hL] at key
  rw [Mem.loadInt, dense_romMem, key, Option.map_some, mainBit_bytes i hi]

theorem dense_mainBit_inRom : InRom denseImage.romMem mainBitA 512 :=
  RomCells.inRom dense_mainBit

/-- The address of `0x40d080(,%rdx,8)` (`base` none), for `rdx = j < 64`. -/
theorem mainBit_addr {j : Nat} (hj : j < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4247680) = cellAddr 8 mainBitA j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4247680 = 4247680 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4247680 : Int) = 4247680#64 from rfl]
  bv_omega

/-- A process-level segment `h` (reaching `Q`) followed by a continuation that may assume
`RomInv` of a read-only table, from a state where it holds. -/
theorem carry_ri {img : Image} {r : DataMem} {b : BitVec 64} {nb : Nat} (hb : InRom r b nb)
    {Q P : Proc → Prop} {σ : Proc} (h : Eventually (Proc.step img) Q σ) (hs : RomInv r b nb σ.m.data)
    (hk : ∀ σ', Q σ' → RomInv r b nb σ'.m.data → Eventually (Proc.step img) P σ') :
    Eventually (Proc.step img) P σ :=
  eventually_trans _ _ _ _ (eventually_romInv hb h hs) fun σ' ⟨hq, hr⟩ => hk σ' hq hr

/-- `DN.lift_tt`, also carrying `RomInv denseImage.romMem mainBitA 512`. -/
theorem lift_tt_ri {Q : MachineState → Prop} {P : Proc → Prop} {m : MachineState} {os : OS}
    (h : Eventually (step1 denseImage.exe) Q m) (ht : Harness.DN.TT m.data)
    (hr : RomInv denseImage.romMem mainBitA 512 m.data)
    (hQ : ∀ m', Q m' → Harness.DN.TT m'.data → RomInv denseImage.romMem mainBitA 512 m'.data →
      Eventually (Proc.step denseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨m, os, none⟩ := by
  have h1 := eventually_romInv dense_mainBit_inRom
    (Harness.DN.eventually_tt (P := fun σ => σ = ⟨σ.m, os, none⟩ ∧ Q σ.m)
      (lift h (fun m' hm' => .done _ ⟨rfl, hm'⟩)) ht) hr
  exact eventually_trans _ _ _ _ h1 (fun σ ⟨⟨⟨he, hq⟩, htt⟩, hri⟩ => by
    rw [he]; exact hQ _ hq htt hri)

end Track4.Fn.Harness.MainBit
