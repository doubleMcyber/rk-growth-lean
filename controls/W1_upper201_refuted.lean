import GrowLean.Controls
/-! Wrong on purpose: the argument that refutes constant 1/4 at p = 9 must not refute the real
constant 201 (s ≥ 9 is consistent with s ≤ 201 · 27). Expected: linarith fails. -/
open RK9 RK9Lower RK9Growth RK9Growth.Basic RK9Growth.Controls
theorem w1 : ¬ UpperWith 201 := by
  intro h
  obtain ⟨s, hs, hle⟩ := h 9 (by norm_num)
  have h9 : (9 : ℝ) ≤ s := by exact_mod_cast le_of_mem_orderStages hs
  rw [nine_rpow] at hle
  linarith
