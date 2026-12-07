import GrowLean.Pivot
/-! Wrong on purpose: `GrowthLowerFiniteClaim` with `+ 2` on the left. False for explicit Euler
(p = 1, s = 1): `halfDeg 1 = 0`, so the claim reads `2 ≤ 1`. Proof from the proved finite form.
Expected: linarith fails. -/
open RK9Growth RK9Lower
theorem w23 : ∀ p s : ℕ, s ∈ OrderStages p →
    2 / (3 * Real.sqrt 8) * (halfDeg p : ℝ) ^ ((3 : ℝ) / 2) - 5 * (halfDeg p : ℝ) / 4 + 2 ≤ (s : ℝ) := by
  intro p s hs
  have h := RK9Growth.Pivot.growthLowerFinite p s hs
  linarith
