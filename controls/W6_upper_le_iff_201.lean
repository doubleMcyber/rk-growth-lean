import GrowLean.Basic
/-! Wrong on purpose: the natural-number form with 201 in place of 201^2. Same proof as
`upper_le_iff`. Expected: the final cast step fails. -/
open RK9 RK9Lower RK9Growth RK9Growth.Basic
theorem w6 (s p : ℕ) :
    (s : ℝ) ≤ 201 * (p : ℝ) ^ ((3 : ℝ) / 2) ↔ s ^ 2 ≤ 201 * p ^ 3 := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [rpow_threeHalves hp]
  have hR : (0 : ℝ) ≤ 201 * ((p : ℝ) * Real.sqrt p) := by positivity
  have e : (201 * ((p : ℝ) * Real.sqrt p)) ^ 2 = 201 ^ 2 * (p : ℝ) ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp]
    ring
  rw [← sq_le_sq₀ (Nat.cast_nonneg s) hR, e]
  norm_cast
