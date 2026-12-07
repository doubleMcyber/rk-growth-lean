import GrowLean.Small
/-! Wrong on purpose: Kutta's tableau with the weights 2/3 and 1/6 swapped is not of order 3
(b·c = 1/6·1/2 + 2/3 = 3/4 ≠ 1/2). Same proof script as `kutta3_order`. Expected: unsolved goals. -/
open RK9 RK9.Check RK9Lower RK9Growth RK9Growth.Small
noncomputable def badb : Fin 3 → ℝ := ![1/6, 1/6, 2/3]
theorem w2 : HasOrder kutta3A badb 3 := by
  refine hasOrder_of_take8 _ _ 3 (by norm_num) ?_
  intro k hk hkp
  rw [RK9.Sanity.keys_take8] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert hkp; decide)
    | (exfalso; simp [T0.order, T0.orderList] at hkp; done)
    | (simp [elementaryWeight, stageWeight, stageWeightList, ofT0, ofT0L, T0.density,
        T0.densityList, T0.orderList, T0.order, Fin.sum_univ_three, kutta3A, badb] <;>
        norm_num)
