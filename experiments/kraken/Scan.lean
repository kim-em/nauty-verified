import NautyVerified.Proofs.Nextelement.Spec

namespace KrakenPilot

open NautyVerified.Proofs.Nextelement

/-- The two edges out of the assembly's word-test block. The fuel counts
    words including the current (possibly masked) word. -/
def scan (ws : Nat → BitVec 64) (w : Nat) (x : BitVec 64) : Nat → Int
  | 0 => -1
  | fuel + 1 =>
    if x = 0 then scan ws (w+1) (ws (w+1)) fuel
    else (64*w + x.clz.toNat : Nat)

def scanFrom (ws : Nat → BitVec 64) (m : Nat) (pos : Int) : Int :=
  if pos < 0 then scan ws 0 (ws 0) m
  else
    let i := pos.toNat
    let w := i/64
    scan ws w (ws w &&& (0x7fffffffffffffff#64 >>> (i%64))) (m-w)

theorem clz_lead (x : BitVec 64) (hx : x ≠ 0) : LeadBit x x.clz.toNat := by
  apply lead_of_bounds
  · have := BitVec.clz_lt_iff_ne_zero.mpr hx
    exact this
  · exact BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hx
  · exact BitVec.toNat_lt_two_pow_sub_clz

private theorem scan_correct (ws : Nat → BitVec 64) (m : Nat) (pos : Int)
    (fuel w : Nat) (x : BitVec 64) (endAt : w + fuel = m)
    (inv : Good ws m pos w x) (hw : w < m) :
    NextSpec ws m pos (scan ws w x fuel) := by
  induction fuel generalizing w x with
  | zero => omega
  | succ k ih =>
    rw [scan]
    split
    · rename_i hx
      subst x
      have passed := good_zero inv
      cases k with
      | zero => exact spec_none (fun v hv hm => passed v hv (by omega))
      | succ k => exact ih (w+1) _ (by omega) (good_next inv.1 passed) (by omega)
    · exact spec_found inv hw (clz_lead x (by assumption))

theorem scanFrom_correct (ws : Nat → BitVec 64) (m : Nat) (pos : Int)
    (hm : 0 < m) (lo : -1 ≤ pos) (hi : pos < 64*m) : NextSpec ws m pos (scanFrom ws m pos) := by
  unfold scanFrom
  split
  · have : pos = -1 := by omega
    subst pos
    exact scan_correct _ _ _ _ _ _ (by omega) good_start_neg hm
  · have hp : 0 ≤ pos := by omega
    have h := Int.toNat_of_nonneg hp
    apply scan_correct
    · omega
    · simpa [h] using good_start (ws := ws) (n := m) pos.toNat
    · omega

end KrakenPilot
