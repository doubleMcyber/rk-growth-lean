import GrowLean.Controls
/-! Wrong on purpose: with leading constant 6 the p = 9 right side is 6·8 - 5 = 43 > 0, so it does
not hold for every s. Same proof as `lowerFinite_nine`. Expected: linarith fails. -/
open RK9 RK9Lower RK9Growth RK9Growth.Basic RK9Growth.Controls
theorem w5 (s : ℕ) : 6 * (halfDeg 9 : ℝ) ^ ((3 : ℝ) / 2) - 5 * (halfDeg 9 : ℝ) / 4 ≤ (s : ℝ) := by
  have hd : halfDeg 9 = 4 := rfl
  rw [hd, show ((4 : ℕ) : ℝ) = 4 by norm_num, four_rpow]
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  linarith
