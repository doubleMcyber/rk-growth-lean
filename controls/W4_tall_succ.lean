import GrowLean.Basic
/-! Wrong on purpose: the tall-tree argument with the bound p + 1 ≤ s (false: RK4 has s = p = 4).
Same proof as `le_of_mem_orderStages`. Expected: omega fails. -/
open RK9 RK9Lower RK9Growth RK9Growth.Basic
theorem w4 {p s : ℕ} (h : s ∈ OrderStages p) : p + 1 ≤ s := by
  obtain ⟨A, b, hA, hO⟩ := h
  by_contra hlt
  have ht := hO (tall s) (by rw [order_tall]; omega)
  have hz : elementaryWeight A b (tall s) = 0 := by
    unfold elementaryWeight
    exact Finset.sum_eq_zero fun i _ => by rw [stageWeight_tall_eq_zero hA s i i.isLt, mul_zero]
  have hd : (0 : ℝ) < ((tall s).density : ℝ) := by exact_mod_cast density_tall_pos s
  rw [hz] at ht
  have : (0 : ℝ) < 1 / ((tall s).density : ℝ) := one_div_pos.mpr hd
  linarith
