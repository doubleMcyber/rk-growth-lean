import GrowLean.Arith
/-! Wrong on purpose: `sum_sqrt_ge` with coefficient 1 in place of 2/3. False at d = 2
(1 + √2 ≈ 2.414 < 2√2 ≈ 2.828). Same proof as `sqrt_step`. Expected: nlinarith fails. -/
open RK9Growth.Arith
theorem w10 (n : ℕ) :
    (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤
      ((n : ℝ) * Real.sqrt n) + Real.sqrt ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x := Real.sqrt (n : ℝ) with hx
  set y := Real.sqrt ((n : ℝ) + 1) with hy
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = n := Real.sq_sqrt hn
  have hy2 : y ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
  nlinarith
