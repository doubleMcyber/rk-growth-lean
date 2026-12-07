import GrowLean.Arith
/-! Wrong on purpose: `sqrt_le_of_local` with `g + 1` in place of `g + 5/4`. False at g = 0,
j = 11 (√12 > √8). Same proof. Expected: nlinarith fails on the squared bound. -/
open RK9Growth.Arith
theorem w12 (j g : ℕ) (h : j + 1 ≤ 4 * (2 * g + 3) * (g + 1)) :
    ((j : ℝ) + 1) ≤ 8 * ((g : ℝ) + 1) ^ 2 := by
  have : ((j + 1 : ℕ) : ℝ) ≤ ((4 * (2 * g + 3) * (g + 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  nlinarith
