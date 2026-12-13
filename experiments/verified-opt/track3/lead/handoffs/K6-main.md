# K6: main loop head, guard, contract composition — interim

## Status (in progress)
- PROVED (Tier A, no sorry, axioms = propext/Classical.choice/Quot.sound):
  - `seg_head : SegHead` (`P/Track4/Fn/T3Refine/MainHead.lean`)
  - `seg_ret1 : SegRet1`, `seg_ret2 : SegRet2` (`MainRet.lean`)
  - helpers `MainLib.lean` (low4/low4_val: 4-byte load of an 8-byte cell, ushr6_ofNat, bit_eq,
    setWidth_ofInt64, lea8', isElt_zf).
  `seg_head` only uses `Glob.nc` through `0 ≤ nc < 2^31` (robust to the pending `< 2n` change)
  and `Glob.hint`.
- Next: Guard.lean (real guard), then Contract*.lean composition.

## Pitfall found
- A `jcc` on a flag whose value is a literal `BitVec.msb w` (status a structure literal) makes
  `kstep` time out in whnf even with `w` opaque. Fix: end the lemma before the jcc and state the
  jcc as its own lemma on an opaque state `q` with `hsf : q.status.sf = decide (...)`.
- `exact lemma _ ⟨ha.rsp, ...⟩ ...` can assign the state metavariable from `ha`'s type (wrong
  state); use `refine lemma _ ?_ ...` and close the `At` goals after.
