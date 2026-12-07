import GrowLean.Arith
/-! Wrong on purpose: `halfDeg_bounds` with `p - 1` in place of `p - 2`. False for every even
p (p = 4: halfDeg 4 = 1 and 2 < 3). Same proof. Expected: omega fails. -/
open RK9 RK9Lower RK9Growth RK9Growth.Basic
theorem w11 (p : ℕ) (hp : 1 ≤ p) : p ≤ 2 * halfDeg p + 1 := by
  unfold halfDeg; omega
