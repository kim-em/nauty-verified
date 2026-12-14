import Track4.Sp.Fn.Harness.SparsenautyDefs
import Track4.Sp.Fn.Calloc

/-!
# `sparsenauty`'s addresses (chunk 69)

The entry, the two call targets (`nauty_zalloc` at directive 67, `nauty()` at directive 87) and
the three RIP-relative accesses to nausparse.c's `snwork_sz`/`snwork` (directives 55, 66, 71;
RIP is the next directive's address).
-/

set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.SN
open Track4.Sparse Track4.Sp.Fn Track4.Sp.NautyTop
open Track4.SparseDispatch (NausparseF nausparseR)
attribute [local instance] chunk069_layout

theorem entry69 : chunk069.toExecutable.addrOf 0 = sparseSparsenauty := by
  rw [sparseSparsenauty]; exact chunk069_addrOf' 0 (by decide)

set_option maxRecDepth 100000 in
theorem zalloc_target69 : chunk069.toExecutable.addrOf 68 + -46576 = sparseNautyZalloc := by
  rw [sparseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]; decide

set_option maxRecDepth 100000 in
theorem nauty_target69 : chunk069.toExecutable.addrOf 88 + -39090 = sparseNauty := by
  rw [sparseNauty, ← chunk025_addrOf' 0 (by decide)]; decide

set_option maxRecDepth 100000 in
theorem rip56 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk069.toExecutable.addrOf 56).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 159107)) = nausparseR.addr .snworkSz := by
  rw [Track4.Sp.IO.rip_addr]; decide

set_option maxRecDepth 100000 in
theorem rip67 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk069.toExecutable.addrOf 67).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 159061)) = nausparseR.addr .snworkSz := by
  rw [Track4.Sp.IO.rip_addr]; decide

set_option maxRecDepth 100000 in
theorem rip72 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk069.toExecutable.addrOf 72).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 159045)) = nausparseR.addr .snwork := by
  rw [Track4.Sp.IO.rip_addr]; decide

end Track4.Sp.Fn.Harness.SN
