import GrowLean.Small
/-! Wrong on purpose: Euler's method is not of order 2 (b·c = 0 ≠ 1/2). Same proof script as
`euler_order`. Expected: unsolved goals. -/
open RK9 RK9.Check RK9Lower RK9Growth RK9Growth.Small
theorem w3 : HasOrder eulerA eulerb 2 := by
  refine hasOrder_of_take8 _ _ 2 (by norm_num) ?_
  intro k hk hkp
  rw [RK9.Sanity.keys_take8] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert hkp; decide)
    | (exfalso; simp [T0.order, T0.orderList] at hkp; done)
    | (simp [elementaryWeight, stageWeight, stageWeightList, ofT0, ofT0L, T0.density,
        T0.densityList, T0.orderList, T0.order, Fin.sum_univ_one, Fin.sum_univ_succ, eulerA, eulerb] <;> norm_num)
