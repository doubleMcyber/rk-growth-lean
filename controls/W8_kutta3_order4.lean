import GrowLean.Small
/-! Wrong on purpose: Kutta's third-order method is not of order 4 (b A A c = 0, not 1/24).
Same proof script as `kutta3_order` with `p = 4`. Expected: unsolved goals on an order-4 tree. -/
open RK9 RK9.Check RK9Lower RK9Growth RK9Growth.Small
theorem w8 : HasOrder kutta3A kutta3b 4 := by
  refine hasOrder_of_take8 _ _ 4 (by norm_num) ?_
  intro k hk hkp
  rw [RK9.Sanity.keys_take8] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert hkp; decide)
    | (exfalso; simp [T0.order, T0.orderList] at hkp; done)
    | (simp [elementaryWeight, stageWeight, stageWeightList, ofT0, ofT0L, T0.density,
        T0.densityList, T0.orderList, T0.order, Fin.sum_univ_three, kutta3A, kutta3b] <;>
        norm_num)
