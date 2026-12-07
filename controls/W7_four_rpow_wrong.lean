import GrowLean.Basic
/-! Wrong on purpose: 4^(3/2) = 4 (true value 8). Same proof script as
`RK9Growth.Controls.four_rpow`. Expected: the final `norm_num` fails on 2^2 * 2 = 4. -/
open RK9Growth.Basic
theorem w7 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 4 := by
  rw [rpow_threeHalves (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num
